import sys
def reverse(p, top):
    lo, hi = 0, top
    while lo < hi:
        t = p[lo]; p[lo] = p[hi]; p[hi] = t
        lo += 1; hi -= 1
def rotate(p, r):
    first = p[0]; i = 0
    while i < r:
        p[i] = p[i + 1]; i += 1
    p[r] = first
def flips(p):
    n = 0; first = p[0]
    while first != 0 and n < 1000:
        reverse(p, first); first = p[0]; n += 1
    return n
def step(p, c, n):
    r = 1; go = True
    while go and r < n:
        rotate(p, r)
        if c[r] < r: c[r] += 1; go = False
        else: c[r] = 0
        r += 1
n = int(sys.argv[1]); total = 1
for i in range(2, n + 1): total *= i
p = list(range(12)); c = [0] * 12; even = odd = mx = k = 0
while k < total:
    q = p[:]; f = flips(q)
    if f > mx: mx = f
    if k % 2 == 0: even += f
    else: odd += f
    step(p, c, n); k += 1
print(even - odd, "max", mx)
