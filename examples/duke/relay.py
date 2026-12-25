"""Several machines playing together: getting them to meet, and carrying what each
player does to the rest.

One of them is the host. The others join it, everybody is told who is there and
what is to be played, and from then on all that is sent is packets, 72 bytes
for each tick of each player. The host passes on what it is sent. What is in a
packet is the game's business, `wire.hew`, and it believes nothing it is told.

A tick is handed over when everybody's part of it is there. Somebody who goes is
said to have gone at the tick after the last they were heard from, which is the
same one everywhere, for the host says when.

Nothing is kept secret, and nobody is asked who they are: play with friends."""
import queue
import socket
import struct
import threading
import zlib

PORT = 23513
PACKET, SEATS = 72, 8
HELLO = b"HEW DUKE 1\n"
GONE = 255
LEFT = bytes([128] * 4) + struct.pack("<IBBBB", 0, 4, GONE, 0, 0) + bytes(PACKET - 12)
NOBODY = bytes([128] * 4) + bytes(PACKET - 4)
MOST = 1 << 26


class Refused(Exception):
    pass


def exactly(s, n):
    b = b""
    while len(b) < n:
        more = s.recv(min(n - len(b), 1 << 16))
        if not more:
            raise ConnectionError("gone")
        b += more
    return b


def tidy(s):
    s.setsockopt(socket.IPPROTO_TCP, socket.TCP_NODELAY, 1)
    # so that somebody whose machine has stopped does not stop the rest
    s.setsockopt(socket.SOL_SOCKET, socket.SO_SNDTIMEO, struct.pack("ll", 5, 0))


class Table:
    """Who is there, and what has come from each that has not yet been used."""

    def __init__(self, me, players):
        self.me, self.players = me, players
        self.came = [queue.SimpleQueue() for _ in range(players)]
        self.next = [None] * players
        self.here = [True] * players
        self.links = {}                               # by player, for the host; by 0, for the rest
        self.locks = {}

    def link(self, n, s):
        self.links[n], self.locks[n] = s, threading.Lock()

    def send(self, n, b):
        try:
            with self.locks[n]:
                self.links[n].sendall(b)
        except OSError:
            self.links[n].close()

    def told(self, n, b, but=None):
        """Something of player n's, for here and, from the host, for the others."""
        self.came[n].put(b)
        if self.me == 0:
            for k in self.links:
                if k not in (n, but):
                    self.send(k, bytes([n]) + b)

    def listen(self, n):
        """The host, to player n."""
        try:
            while True:
                b = exactly(self.links[n], PACKET)
                if b[9] == GONE:
                    break
                self.told(n, b)
        except OSError:
            pass
        self.links[n].close()
        self.told(n, LEFT)

    def follow(self):
        """Anybody else, to the host. If it goes, so has everybody."""
        try:
            while True:
                b = exactly(self.links[0], PACKET + 1)
                if b[0] < self.players and b[0] != self.me:
                    self.came[b[0]].put(b[1:])
        except OSError:
            pass
        for n in range(self.players):
            if n != self.me:
                self.came[n].put(LEFT)

    def start(self):
        for n in self.links:
            threading.Thread(target=self.follow if self.me else self.listen, args=() if self.me else (n,), daemon=True).start()

    def mine(self, b):
        """So many ticks of this machine's own."""
        for at in range(0, len(b) - PACKET + 1, PACKET):
            p = b[at:at + PACKET]
            if self.me == 0:
                self.told(0, p)
            else:
                self.came[self.me].put(p)
                self.send(0, p)

    def ticks(self, most=8):
        """What there is all of, a tick at a time."""
        out = []
        while len(out) < most:
            for n in range(self.players):
                if self.here[n] and self.next[n] is None:
                    try:
                        self.next[n] = self.came[n].get_nowait()
                    except queue.Empty:
                        return struct.pack("<I", len(out)) + b"".join(out)
            row = [self.next[n] if self.here[n] else NOBODY for n in range(self.players)]
            for n in range(self.players):
                if row[n][9] == GONE:
                    self.here[n] = False
                self.next[n] = None
            out.append(b"".join(row) + NOBODY * (SEATS - self.players))
        return struct.pack("<I", len(out)) + b"".join(out)

    def close(self):
        for s in self.links.values():
            try:
                s.shutdown(socket.SHUT_RDWR)
            except OSError:
                pass
            s.close()


def called(name):
    return name.encode("ascii", "replace")[:10].ljust(12, b"\0")


def host(players, name, what, grp, port=PORT, say=print):
    """Wait for the others, and tell them all `what`. The Table, and their names."""
    door = socket.create_server(("", port), backlog=SEATS)
    table, names = Table(0, players), [called(name)]
    say(f"waiting for {players - 1} more on port {port}")
    try:
        while len(names) < players:
            s, where = door.accept()
            s.settimeout(10)
            try:
                got = exactly(s, len(HELLO) + 16)
                if got[:len(HELLO)] != HELLO:
                    raise Refused("another version of the game")
                if got[len(HELLO):len(HELLO) + 4] != struct.pack("<I", zlib.crc32(grp)):
                    raise Refused("not the same GRP")
            except (OSError, Refused) as e:
                say(f"{where[0]} was turned away: {e}")
                if isinstance(e, Refused):
                    try:
                        s.sendall(b"NO " + str(e).encode().ljust(61, b" "))
                    except OSError:
                        pass
                s.close()
                continue
            s.settimeout(None)
            tidy(s)
            table.link(len(names), s)
            names.append(got[-12:])
            say(f"{names[-1].rstrip(bytes(1)).decode('ascii', 'replace') or where[0]} is here: {len(names)} of {players}")
    finally:
        door.close()
    for n in table.links:
        table.send(n, b"YES".ljust(64, b" ") + struct.pack("<3I", players, n, len(what)) + b"".join(names).ljust(96, b"\0") + what)
    return table, names


def join(address, name, grp, port=PORT, say=print):
    """The Table, their names, and what is to be played."""
    where, _, other = address.partition(":")
    s = socket.create_connection((where, int(other or port)), timeout=10)
    s.sendall(HELLO + struct.pack("<I", zlib.crc32(grp)) + called(name))
    say("waiting for the rest")
    s.settimeout(None)
    try:
        said = exactly(s, 64)
        if said[:3] != b"YES":
            raise Refused(said[3:].strip().decode("ascii", "replace"))
        players, me, size = struct.unpack("<3I", exactly(s, 12))
        names = exactly(s, 96)
        if not (2 <= players <= SEATS and 1 <= me < players and size <= MOST):
            raise Refused("that is not the game")
        what = exactly(s, size)
    except ConnectionError:
        raise Refused("it would not have us") from None
    tidy(s)
    table = Table(me, players)
    table.link(0, s)
    return table, [names[12 * k:12 * k + 12] for k in range(players)], what
