# fork cost

```
gcc -O2 -o forkbench forkbench.c && ./forkbench
```

Measures `fork()` + `_exit()` + `wait()` against the parent's resident size,
the copy-on-write cost when the child writes to shared pages, and a
bump-allocated arena reset for comparison.

The result that decides the design: fork cost is O(address space), because it
copies page tables. A service gets slower to fork as it grows. See DESIGN §10.
