# A change to the exchange

`SPEC.md` still holds but for what is said here. There are two new kinds of
message, and the lines for the book at the end have one more field.

| kind | then |
|---|---|
| 4, fill or kill | side (1 byte), id (8), price (4), quantity (4) |
| 5, iceberg | side (1), id (8), price (4), quantity (4), show (4) |

`bad` is now for a kind other than 1 to 5.

## Fill or kill

An order that trades in full at once, or not at all. The checks, in order:

1. side is 0 or 1, else `side`
2. price and quantity are both at least 1, else `zero`
3. no open order has this id, else `duplicate`
4. the open orders it could trade with have, between them, at least its
   quantity left, shown and hidden, else `unfilled`

Then it trades as a new order does. It never rests, so it is never `busy`.

It may take longer when there are more prices that it could trade at, but not
when there are more orders at them.

## Iceberg

An order that shows only part of what it has. The checks, in order:

1. side is 0 or 1, else `side`
2. price, quantity and show are all at least 1, else `zero`
3. show times 1000 is at least the quantity, else `thin`
4. no open order has this id, else `duplicate`
5. fewer than `limit` orders are open, else `busy`

On arrival it trades with its whole quantity, as a new order does. What is left
rests, and is in two parts: it **shows** the smaller of `show` and what is left,
and the rest is **hidden**.

A resting iceberg trades only what it shows. When that is used up and some is
still hidden, it shows the smaller of `show` and what is hidden, which is hidden
no longer, and goes behind every other order at its price. The incoming order
carries on, and may come round to it again: each time is a trade of its own,
with its own line. The iceberg is filled when nothing is left, shown or hidden.

It is one open order, however many times it shows more.

## Amending an iceberg

The quantity is what it should now have left, shown and hidden together. Its
`show` stays what it was. After the two checks that there are, a third:

3. if it is an iceberg, its show times 1000 is at least the new quantity, else
   `thin`

If the price is unchanged and the quantity is no more than what is left, it
keeps its place. It then shows the smaller of what it shows now and the new
quantity, and the rest of the new quantity is hidden. Otherwise it leaves the
book and comes in again, as an iceberg with the same `show`.

## The book at the end

    B <price> <orders> <shown> <hidden>
    S <price> <orders> <shown> <hidden>

`shown` is the sum of what the orders at that price show, and `hidden` the sum
of what they hide. An order that is not an iceberg shows all it has.
