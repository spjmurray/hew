"""Several copies of the game, playing each other as they would over a network.

    netcheck.py DUKE GRP [MAP] [SKILL] [TICKS]

PLAYERS is how many, 2 unless it says. They are carried by `relay.py` as ever, but
what each sends is changed on its way for the wishes of somebody wild, with SEED.
Every one says what its world came to at every tick, and all must be the same. COOP
and FFIRE are as `duke.py` has them. GONE=500 has the last of them leave after so
many ticks, SPOIL=500 that one is told something else then, which must show, and SAY=1 has things said, shouted, saved and loaded, and the game
stopped and started, as they play. It wants a screen."""
import os
import random
import struct
import subprocess
import sys
import tempfile
import threading
import time

import duke
import relay


def wild(r, was, armed):
    """A wish, not too unlike the last: running about, and everything that can be pressed."""
    ahead, aside, turn, look, keys = was
    if r.random() < .06:
        ahead, aside = r.choice((90, 90, 40, 0, -80)), r.choice((0, 0, 80, -80))
    if r.random() < .15:
        turn, look = r.choice((0, 0, r.randrange(-60, 61))), r.choice((0, r.randrange(-20, 21)))
    if r.random() < .2:
        # jumping, ducking, firing and running, and now and then anything else
        keys = sum(1 << k for k in (0, 1, 2, 2, 5) if r.random() < .3) & 0x27
        if r.random() < .4:
            keys |= 1 << r.choice((12, 16, 18, 19, 22, 24, 25, 27, 29, 29, 29, 30))
        if r.random() < .3:
            keys |= r.randrange(1, 11) << 8
    return ahead, aside, turn, look, keys


class Player:
    def __init__(self, exe, data, table, folder, n, ticks, seed):
        self.table, self.n, self.ticks, self.folder = table, n, ticks, folder
        self.r, self.was, self.sent, self.sums, self.rows = random.Random(seed * 100 + n), (0,) * 5, 0, {}, 0
        self.leaves = int(os.environ.get("GONE", 0)) if n == table.players - 1 else 0
        self.p = subprocess.Popen([exe], stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=subprocess.PIPE)
        threading.Thread(target=duke.feed, args=(self.p.stdin, data, True), daemon=True).start()
        self.t = threading.Thread(target=self.go, daemon=True)
        self.t.start()

    def other(self, p):
        """Something besides playing."""
        r = self.r.random()
        if r < .3:
            return bytes([1, 255, 6]), 0, b"HELLO!"
        if r < .5:
            return bytes([2, 255, 0]), self.r.randrange(10), b""
        if r < .6:
            return bytes([9, 255, 0]), 0, b""
        if r < .8:
            return bytes([5, 255, 5]), self.r.randrange(2), b"SAVED"
        return bytes([6, 255, 0]), self.r.randrange(2), b""

    def changed(self, p):
        self.sent += 1
        self.was = wild(self.r, self.was, False)
        done, total = struct.unpack_from("<2I", p, 16)
        self.sums[done] = total
        head = bytes(v + 128 for v in self.was[:4]) + struct.pack("<I", self.was[4]) + p[8:9]
        if p[9] or not os.environ.get("SAY") or self.r.random() > .01:
            return head + p[9:]
        what, n, text = self.other(p)
        return head + what + struct.pack("<I", n) + p[16:28] + text.ljust(44, b"\0")

    def go(self):
        while head := duke.exactly(self.p.stdout, 8):
            spot, size = struct.unpack("<2I", head)
            b = duke.exactly(self.p.stdout, size)
            if spot != 13:
                continue
            self.table.mine(b"".join(self.changed(b[k:k + 72]) for k in range(0, size, 72)))
            row = self.table.ticks()
            if self.n == 1 and self.rows <= int(os.environ.get("SPOIL", -1)) < self.rows + row[0]:
                row = row[:4] + bytes([row[4] ^ 64]) + row[5:]
            self.rows += row[0]
            if self.rows >= self.ticks or self.leaves and self.rows >= self.leaves:
                break
            try:
                self.p.stdin.write(row)
                self.p.stdin.flush()
            except BrokenPipeError:
                break
        self.table.close()
        self.p.kill()


def main():
    exe, grp = sys.argv[1:3]
    name = sys.argv[3] if len(sys.argv) > 3 else "E1L1.MAP"
    skill = int(sys.argv[4]) if len(sys.argv) > 4 else 2
    ticks = int(sys.argv[5]) if len(sys.argv) > 5 else 3000
    many, kind, hurts, seed = (int(os.environ.get(k, d)) for k, d in (("PLAYERS", 2), ("COOP", 0), ("FFIRE", 0), ("SEED", 1)))
    skill += 16 * (many - 1) + 512 * kind + 2048 * hurts
    beside = os.path.dirname(os.path.abspath(grp))
    grp = open(grp, "rb").read()
    port = 24000 + os.getpid() % 1000
    tables = [None] * many

    def joins(n):
        time.sleep(.2 * n)
        tables[n] = relay.join("127.0.0.1", f"WILD {n}", grp, port, say=lambda *a: None)

    for n in range(1, many):
        threading.Thread(target=joins, args=(n,), daemon=True).start()
    tables[0] = relay.host(many, "WILD 0", b"", grp, port, say=lambda *a: None)
    while None in tables:
        time.sleep(.01)
    with tempfile.TemporaryDirectory() as folder:
        players = []
        for t in tables:
            data = duke.given(grp, folder, beside, t[1], 256 + t[0].me, None, None, 0, name, skill, 0, "")
            t[0].start()
            players.append(Player(exe, data, t[0], folder, t[0].me, ticks, seed))
        for p in players:
            p.t.join()
    seen = {}
    for p in players:
        for d, total in p.sums.items():
            seen.setdefault(d, []).append(total)
    bad = sorted(d for d, v in seen.items() if len(set(v)) > 1)
    both = sum(len(v) > 1 and any(v) for v in seen.values())
    print(f"{name}: {[p.rows for p in players]} ticks, {both} worlds compared, "
          + (f"NOT the same from {bad[0]}, {len(bad)} times" if bad else "all the same" if both else "nothing to go by"))
    raise SystemExit(bool(bad) or both < 100)


if __name__ == "__main__":
    main()
