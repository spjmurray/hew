import struct, os
raw=open('/tmp/grabbag/GrabbagOriginalVer_GM1.1.mid','rb').read()
ntrk=struct.unpack('>H',raw[10:12])[0]; div=raw[12:14]
pos=14; trks=[]
for _ in range(ntrk):
    size=struct.unpack('>I',raw[pos+4:pos+8])[0]; trks.append(raw[pos:pos+8+size]); pos+=8+size
def vlq(b,i):
    v=0
    while True:
        c=b[i]; i+=1; v=(v<<7)|(c&0x7f)
        if not c&0x80: return v,i
def enc(n):
    o=bytearray([n&0x7F]); n>>=7
    while n: o.append((n&0x7F)|0x80); n>>=7
    return bytes(reversed(o))
# which channels each track touches
def chans(t):
    p=8; end=len(t); st=0; out=set()
    while p<end:
        try: d,p=vlq(t,p)
        except Exception: break
        if p>=end: break
        if t[p]&0x80: st=t[p]; p+=1
        if st==0xFF:
            if p>=end: break
            k=t[p]; p+=1; ln,p=vlq(t,p); p+=ln
            if k==0x2F: break
        elif st in (0xF0,0xF7):
            ln,p=vlq(t,p); p+=ln
        else:
            out.add(st&15); p += 1 if 0xC0<=st<=0xDF else 2
    return out
groups={}
for i,t in enumerate(trks):
    for c in chans(t): groups.setdefault(c,[]).append(i)
# the conductor track: no channel events
cond=[i for i,t in enumerate(trks) if not chans(t)]
head=lambda n: b"MThd"+struct.pack(">IHH",6,1,n)+div
made=[]
for ch,idxs in sorted(groups.items()):
    sel=[trks[i] for i in cond]+[trks[i] for i in idxs]
    open(f'/tmp/stems/ch{ch:02d}.mid','wb').write(head(len(sel))+b"".join(sel))
    made.append(ch)
print('channels:', made)
