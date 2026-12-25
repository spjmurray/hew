#!/usr/bin/env python3
"""The exchange of SPEC.md as CHANGE.md has it, plainly: what the entrants are judged by.

    python3 model.py < INPUT > OUTPUT
"""
import bisect
import struct
import sys
from collections import OrderedDict

TOP = 2 ** 64 - 1
SIZE = {1: 18, 2: 9, 3: 17, 4: 18, 5: 22}


def run(data, out):
    book = ({}, {})             # side -> price -> id -> [shown, hidden, show], oldest first
    #                             where a show of 0 is no iceberg
    prices = ([], [])           # side -> the prices held, ascending
    total = ({}, {})            # side -> price -> all left there
    where = {}                  # id -> side, price
    trades = volume = value = 0

    def rest(side, id, price, qty, show):
        if price not in book[side]:
            book[side][price] = OrderedDict()
            total[side][price] = 0
            bisect.insort(prices[side], price)
        shown = min(show, qty) if show else qty
        book[side][price][id] = [shown, qty - shown, show]
        total[side][price] += qty
        where[id] = side, price

    def remove(id):
        side, price = where.pop(id)
        level = book[side][price]
        it = level.pop(id)
        total[side][price] -= it[0] + it[1]
        if not level:
            del book[side][price], total[side][price]
            del prices[side][bisect.bisect_left(prices[side], price)]

    def enter(side, id, price, qty, show):
        nonlocal trades, volume, value
        other = 1 - side
        while qty and prices[other]:
            best = prices[other][0 if side == 0 else -1]
            if best > price if side == 0 else best < price:
                break
            level = book[other][best]
            maker = next(iter(level))
            it = level[maker]
            n = min(qty, it[0])
            out(f"T {id} {maker} {best} {n}\n")
            trades, volume, value = trades + 1, volume + n, value + best * n
            qty -= n
            it[0] -= n
            total[other][best] -= n
            if not it[0] and it[1]:
                it[0] = min(it[2], it[1])
                it[1] -= it[0]
                level.move_to_end(maker)
            elif not it[0]:
                remove(maker)
        if qty:
            rest(side, id, price, qty, show)

    def within_reach(side, price, qty):
        """Could an order on this side at this price trade this much?"""
        other = 1 - side
        for p in prices[other] if side == 0 else reversed(prices[other]):
            if p > price if side == 0 else p < price:
                return False
            qty -= total[other][p]
            if qty <= 0:
                return True
        return False

    end, at = "ok", 4
    if len(data) < 4:
        end, limit, at = "cut", 0, len(data)
    else:
        limit, = struct.unpack_from("<I", data)
    while at < len(data):
        kind = data[at]
        if kind not in SIZE:
            end = "bad"
            break
        if at + SIZE[kind] > len(data):
            end = "cut"
            break
        if kind in (1, 4, 5):
            _, side, id, price, qty = struct.unpack_from("<BBQII", data, at)
            show = 0
            if kind == 5:
                show, = struct.unpack_from("<I", data, at + 18)
            why = ("side" if side > 1 else "zero" if not price or not qty
                   or kind == 5 and not show else
                   "thin" if kind == 5 and show * 1000 < qty else
                   "duplicate" if id in where else
                   "busy" if kind != 4 and len(where) >= limit else
                   "unfilled" if kind == 4
                   and not within_reach(side, price, qty) else None)
            if why:
                out(f"R {id} {why}\n")
            else:
                enter(side, id, price, qty, show)
        elif kind == 2:
            _, id = struct.unpack_from("<BQ", data, at)
            if id in where:
                remove(id)
            else:
                out(f"R {id} unknown\n")
        else:
            _, id, price, qty = struct.unpack_from("<BQII", data, at)
            if not price or not qty:
                out(f"R {id} zero\n")
            elif id not in where:
                out(f"R {id} unknown\n")
            else:
                side, was = where[id]
                it = book[side][was][id]
                if it[2] and it[2] * 1000 < qty:
                    out(f"R {id} thin\n")
                elif price == was and qty <= it[0] + it[1]:
                    total[side][was] -= it[0] + it[1] - qty
                    it[0] = min(it[0], qty)
                    it[1] = qty - it[0]
                else:
                    remove(id)
                    enter(side, id, price, qty, it[2])
        at += SIZE[kind]
    for side, name, order in (0, "B", -1), (1, "S", 1):
        for p in prices[side][::order]:
            level = book[side][p]
            shown = sum(it[0] for it in level.values())
            hidden = sum(it[1] for it in level.values())
            out(f"{name} {p} {len(level)} {shown} {hidden}\n")
    out(f"E {min(trades, TOP)} {min(volume, TOP)} {min(value, TOP)} {end}\n")


if __name__ == "__main__":
    run(sys.stdin.buffer.read(), sys.stdout.write)
