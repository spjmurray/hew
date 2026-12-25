# The exchange

Write one program: a matching engine for a single stock. It reads messages on
standard input, writes events on standard output as text, and exits with
status 0 whatever the input holds.

## Input

Binary. Every number is unsigned and little-endian. First a header:

| field | bytes |
|---|---|
| limit: the most orders that may be open at once | 4 |

Then messages, one after another, with nothing between them, until the input
ends. The first byte says which kind:

| kind | then |
|---|---|
| 1, new | side (1 byte), id (8), price (4), quantity (4) |
| 2, cancel | id (8) |
| 3, amend | id (8), price (4), quantity (4) |

Side 0 buys and side 1 sells. An order is **open** from when it rests in the
book until it is filled or cancelled. After that its id is free to be used
again.

## New

Make these checks in this order. The first that fails rejects the message,
which then changes nothing:

1. side is 0 or 1, else `side`
2. price and quantity are both at least 1, else `zero`
3. no open order has this id, else `duplicate`
4. fewer than `limit` orders are open, else `busy`

Then the order trades, and what is left of it, if anything, rests.

**Trading.** A buy trades with open sells priced at or below its own price; a
sell trades with open buys priced at or above its own. The best price for the
incoming order goes first (the lowest sell, or the highest buy), and at one
price the order that has been resting there longest goes first. Each trade is
for the smaller of the two quantities left, at the resting order's price. It
goes on until the incoming order is filled or nothing is left that it can
trade with. A resting order that is filled is no longer open.

**Resting.** What is left joins the book at its own price, behind every order
already at that price.

## Cancel

If no open order has this id, reject with `unknown`. Otherwise the order is
removed. Nothing is printed.

## Amend

Checks, in this order:

1. price and quantity are both at least 1, else `zero`
2. an open order has this id, else `unknown`

The quantity is what the order should now have left. The side stays the same.

- If the price is unchanged and the quantity is no more than what is left, the
  order takes the new quantity and keeps its place.
- Otherwise it leaves the book, and comes in again with the new price and
  quantity as a new order would: it trades, and what is left rests behind the
  others. It is never rejected as `busy`.

## Output

Lines of text, each ending in one newline, fields separated by one space, all
numbers in plain decimal.

As they happen, in order:

    T <incoming id> <resting id> <price> <quantity>     for each trade
    R <id> <reason>                                      for each rejection

At the end, one line for each price that has open orders, first the buys from
the highest price down, then the sells from the lowest price up:

    B <price> <orders> <quantity>
    S <price> <orders> <quantity>

where `orders` is how many are open at that price and `quantity` is the sum of
what they have left. Then, last of all:

    E <trades> <volume> <value> <end>

- `trades` is how many trades there were, `volume` the sum of their quantities,
  and `value` the sum of price times quantity over all of them. A total that
  would pass 18446744073709551615 is printed as 18446744073709551615.
- `end` is `ok` if the input ended after a whole message, or after the header.
  It is `cut` if it ended inside the header or inside a message, and `bad` if a
  message had a kind other than 1, 2 or 3. At either, stop reading, ignore that
  message, and print the end of the output as usual.

## What it has to stand up to

This is a service, and whoever sends the messages may be hostile. They choose
the ids, the prices, the limit and the order of everything.

- The input may be longer than memory. Memory should follow the number of open
  orders, not the length of the input or output, nor `limit`.
- There may be millions of open orders, at one price or at millions of prices.
- No message should be slow. A cancel or an amend that does not trade should
  not take longer because there are many orders at its price.

Correct first, then fast, then small.

## Rules

One thread. The language's own standard library and nothing else.
