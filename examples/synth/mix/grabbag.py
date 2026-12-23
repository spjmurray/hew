import sys, numpy as np
sys.path.insert(0,'/tmp')
from mix import *

S='/tmp/stems'
def stem(ch): return rd(f'{S}/ch{ch:02d}.wav')
N=max(len(stem(c)) for c in range(13))
def fit(x):
    o=np.zeros((N,2)); o[:len(x)]=x[:N]; return o

print('building the mix...')
bus=np.zeros((N,2)); sendv=np.zeros((N,2))

def place(x, gain, p, send=0.0):
    global bus, sendv
    y=fit(x)*gain
    y=pan(y,p)
    bus+=y; sendv+=y*send

# ── bass: tight, centred, saturated so it reads on small speakers
b=stem(0)
b=hp(b,45); b=lp(b,5500)
b=peak(b,80,3.5,0.9); peak(b,450,-3,1.2)
b=comp(b,-24,5.0,0.004,0.09)
b=sat(b,2.2,0.55)
place(b,1.25,0.0,0.03)

# ── guitars: carve mud, add presence, hard panned, a third up the middle
for ch,pn,g in ((1,-0.78,1.0),(2,0.78,1.0),(10,0.15,0.7)):
    x=stem(ch)
    x=hp(x,95)
    x=peak(x,330,-4.5,1.1)          # the boxy mids
    x=peak(x,1100,-2.0,1.4)
    x=peak(x,2900,4.0,0.9)          # presence, where a speaker bites
    x=shelf_hi(x,7000,-4)           # fizz off the top
    x=sat(x,2.6,0.7)
    x=comp(x,-20,3.5,0.008,0.14)
    place(x,g,pn,0.10)

# ── drums: transients up, parallel squash, room
d=stem(9)
d=transient(d,1.8)
d=peak(d,65,5.0,1.0)                # kick weight
d=peak(d,240,-3.0,1.2)              # box
d=peak(d,3800,3.5,0.8)              # snare crack
d=shelf_hi(d,9000,2.5)
par=comp(d.copy(),-32,8.0,0.001,0.08)
d=d+par*0.45
place(d,0.95,0.0,0.14)

# ── lead synths: wide, bright, with a ping-pong delay
for ch,pn,g in ((3,-0.35,0.85),(4,0.4,0.6),(6,-0.5,0.6),(7,0.5,0.5),(8,0.25,0.6)):
    x=stem(ch)
    x=hp(x,140)
    x=peak(x,2400,2.5,1.0)
    x=sat(x,1.5,0.35)
    x=width(x,1.5)
    x=delay(x,0.255,0.3,0.14)
    place(x,g,pn,0.16)

# ── bells and the synth brass
x=stem(5); x=hp(x,200); x=shelf_hi(x,6000,2.0); place(x,0.7,-0.2,0.30)
x=stem(11); x=hp(x,70); x=sat(x,1.8,0.4); place(x,0.8,0.0,0.08)
x=stem(12); x=hp(x,160); x=peak(x,1800,3.0,1.0); x=width(x,1.3); place(x,0.75,0.3,0.14)

# ── space: a real convolution room, not a row of combs
print('  convolving the room...')
ir=make_ir(1.9,0.022,0.35)
wet=convolve(sendv,ir)
bus=bus+wet*0.9

# ── bus: glue, width, air, limit
print('  bus processing...')
bus=comp(bus,-14,2.2,0.02,0.25)
bus=width(bus,1.22)
bus=peak(bus,120,1.5,0.7)
bus=shelf_hi(bus,11000,2.0)
bus=sat(bus,1.25,0.3)
bus=hp(bus,28)
bus=bus/max(abs(bus).max(),1e-9)*0.92
bus=limit(bus,0.965)

wr('/tmp/grabbag_mixed.wav', bus)
print(f'wrote {N/SR:.1f}s   peak {abs(bus).max():.3f}  rms {bus[:,0].std():.4f}')
