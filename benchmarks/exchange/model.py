#!/usr/bin/env python3
"""The exchange of SPEC.md, plainly: what the entrants are judged by.

    python3 model.py < INPUT > OUTPUT
"""
import bisect
import struct
import sys
from collections import OrderedDict

TOP = 2 ** 64 - 1
SIZE = {1: 18, 2: 9, 3: 17}


def run(data, out):
    book = ({}, {})             # side -> price -> id -> quantity, oldest first
    prices = ([], [])           # side -> the prices held, ascending
    where = {}                  # id -> side, price
    trades = volume = value = 0

    def rest(side, id, price, qty):
        if price not in book[side]:
            book[side][price] = OrderedDict()
            bisect.insort(prices[side], price)
        book[side][price][id] = qty
        where[id] = side, price

    def remove(id):
        side, price = where.pop(id)
        level = book[side][price]
        del level[id]
        if not level:
            del book[side][price]
            del prices[side][bisect.bisect_left(prices[side], price)]

    def enter(side, id, price, qty):
        nonlocal trades, volume, value
        other = 1 - side
        while qty and prices[other]:
            best = prices[other][0 if side == 0 else -1]
            if best > price if side == 0 else best < price:
                break
            level = book[other][best]
            maker = next(iter(level))
            n = min(qty, level[maker])
            out(f"T {id} {maker} {best} {n}\n")
            trades, volume, value = trades + 1, volume + n, value + best * n
            qty -= n
            level[maker] -= n
            if not level[maker]:
                remove(maker)
        if qty:
            rest(side, id, price, qty)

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
        if kind == 1:
            _, side, id, price, qty = struct.unpack_from("<BBQII", data, at)
            why = ("side" if side > 1 else "zero" if not price or not qty else
                   "duplicate" if id in where else
                   "busy" if len(where) >= limit else None)
            if why:
                out(f"R {id} {why}\n")
            else:
                enter(side, id, price, qty)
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
                if price == was and qty <= book[side][was][id]:
                    book[side][was][id] = qty
                else:
                    remove(id)
                    enter(side, id, price, qty)
        at += SIZE[kind]
    for side, name, order in (0, "B", -1), (1, "S", 1):
        for p in prices[side][::order]:
            level = book[side][p]
            out(f"{name} {p} {len(level)} {sum(level.values())}\n")
    out(f"E {min(trades, TOP)} {min(volume, TOP)} {min(value, TOP)} {end}\n")


if __name__ == "__main__":
    run(sys.stdin.buffer.read(), sys.stdout.write)
