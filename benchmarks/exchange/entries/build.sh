#!/bin/sh
# Every entry but hew's, built into DIR as record.py wants them: build.sh DIR
set -e
cd "$(dirname "$0")"
for e in c-1 c-2 c-changed; do
    cc -O3 -march=native -std=gnu11 $e/engine.c -o "$1/exchange_$e"
done
for e in rust-1 rust-2 rust-changed; do
    "${RUSTC:-rustc}" --edition 2024 -C opt-level=3 -C target-cpu=native \
        $e/engine.rs -o "$1/exchange_$e"
done
for e in go-1 go-2 go-changed; do
    GOAMD64=v3 go build -o "$1/exchange_$e" $e/engine.go
done
