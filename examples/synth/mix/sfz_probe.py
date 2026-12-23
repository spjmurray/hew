#!/usr/bin/env python3
"""A throwaway SFZ renderer, to hear whether a library is worth building for.

NOT the hew renderer. This exists only to answer "do these samples sound
like a real instrument", before anyone spends hours proving a program
that plays them.
"""
import os, re, struct, sys, wave
import numpy as np

SR = 44100
INC = re.compile(r'^\s*#include\s+"([^"]+)"', re.M)


def inline(path, depth=0):
    text = open(path, errors="replace").read()
    base = os.path.dirname(path)
    def sub(m):
        p = os.path.join(base, m.group(1).replace("\\", "/"))
        return inline(p, depth+1) if os.path.exists(p) and depth < 16 else ""
    return INC.sub(sub, text)


def parse(text):
    """Flatten to regions, with <global>/<master>/<group> inherited."""
    text = re.sub(r'//[^\n]*', '', text)
    toks = re.split(r'<(\w+)>', text)
    ctx = {'global': {}, 'master': {}, 'group': {}}
    regions, cur = [], None
    def opcodes(s):
        d = {}
        for m in re.finditer(r'(\w+)=([^\s]+(?:\s+[^\s=]+)*?)(?=\s+\w+=|\s*$)', s):
            d[m.group(1)] = m.group(2).strip()
        return d
    for i in range(1, len(toks), 2):
        head, body = toks[i], toks[i+1] if i+1 < len(toks) else ''
        ops = opcodes(body)
        if head == 'region':
            r = {}
            for lvl in ('global', 'master', 'group'):
                r.update(ctx[lvl])
            r.update(ops)
            regions.append(r)
        elif head in ctx:
            ctx[head] = ops
            if head == 'global': ctx['master'] = {}; ctx['group'] = {}
            if head == 'master': ctx['group'] = {}
    return regions


def via_ffmpeg(p):
    import subprocess
    r = subprocess.run(['ffmpeg','-v','error','-i',p,'-f','f32le','-ac','1','-ar',str(SR),'-'],
                       capture_output=True)
    if r.returncode != 0 or not r.stdout: return None
    return np.frombuffer(r.stdout, dtype='<f4').copy()


def load_wav(path):
    for p in (path, os.path.splitext(path)[0]+'.wav', os.path.splitext(path)[0]+'.flac'):
        if not os.path.exists(p): continue
        try:
            w = wave.open(p)
        except Exception:
            # WAVE_FORMAT_EXTENSIBLE and friends: let ffmpeg do it
            return via_ffmpeg(p)
        if True:
            n = w.getnframes(); sw = w.getsampwidth(); ch = w.getnchannels()
            raw = w.readframes(n)
            if sw == 2:
                x = np.frombuffer(raw, dtype='<i2').astype(np.float32)/32768
            elif sw == 3:
                a = np.frombuffer(raw, dtype=np.uint8).reshape(-1,3).astype(np.int32)
                v = (a[:,0] | (a[:,1]<<8) | (a[:,2]<<16))
                v = np.where(v & 0x800000, v - (1<<24), v)
                x = v.astype(np.float32)/8388608
            else:
                x = np.frombuffer(raw, dtype='<i4').astype(np.float32)/2147483648
            if ch > 1: x = x.reshape(-1,ch).mean(1)
            return x
    return None


def notes_of(midi, want_ch):
    raw = open(midi,'rb').read()
    def vlq(b,i):
        v=0
        while True:
            c=b[i]; i+=1; v=(v<<7)|(c&0x7f)
            if not c&0x80: return v,i
    ntrk=struct.unpack('>H',raw[10:12])[0]; div=struct.unpack('>H',raw[12:14])[0]
    pos=14; out=[]; tempos=[(0,500000)]
    for _ in range(ntrk):
        size=struct.unpack('>I',raw[pos+4:pos+8])[0]; p=pos+8; end=p+size
        tick=0; st=0; open_={}
        while p<end:
            d,p=vlq(raw,p); tick+=d
            if raw[p]&0x80: st=raw[p]; p+=1
            if st==0xFF:
                k=raw[p]; p+=1; ln,p=vlq(raw,p)
                if k==0x51: tempos.append((tick,int.from_bytes(raw[p:p+3],'big')))
                p+=ln
                if k==0x2F: break
            elif st in (0xF0,0xF7):
                ln,p=vlq(raw,p); p+=ln
            else:
                hi,ch=st>>4,st&15; nb=1 if 0xC0<=st<=0xDF else 2
                d1=raw[p]; d2=raw[p+1] if nb>1 else 0
                if ch==want_ch:
                    if hi==9 and d2>0: open_[d1]=(tick,d2)
                    elif hi in (8,9) and d1 in open_:
                        t0,v=open_.pop(d1); out.append((t0,tick,d1,v))
                p+=nb
        pos=end
    tempos.sort()
    def sec(t):
        s=0.0; last=0; us=500000
        for tt,uu in tempos:
            if tt>=t: break
            s += (tt-last)*us/1e6/div; last=tt; us=uu
        return s + (t-last)*us/1e6/div
    return [(sec(a),sec(b),k,v) for a,b,k,v in out]


def main():
    sfz, midi, chan, out = sys.argv[1], sys.argv[2], int(sys.argv[3]), sys.argv[4]
    regions = parse(inline(sfz))
    root = os.path.dirname(sfz)
    print(f"{len(regions)} regions", file=sys.stderr)

    ns = notes_of(midi, chan)
    print(f"{len(ns)} notes on channel {chan}", file=sys.stderr)
    if not ns: return 1
    total = int((max(b for _,b,_,_ in ns)+3)*SR)
    buf = np.zeros(total, dtype=np.float32)

    def pick(key, vel, seq):
        best=[]
        for r in regions:
            lo=int(r.get('lokey', r.get('key', -1))); hi=int(r.get('hikey', r.get('key', 128)))
            if 'key' in r: lo=hi=int(r['key'])
            if not (lo<=key<=hi): continue
            if not (int(r.get('lovel',0))<=vel<=int(r.get('hivel',127))): continue
            best.append(r)
        if not best: return None
        sl=[r for r in best if 'seq_position' in r]
        if sl:
            n=max(int(r.get('seq_length',1)) for r in sl)
            want=(seq % n)+1
            s2=[r for r in sl if int(r.get('seq_position',1))==want]
            if s2: return s2[0]
        return best[0]

    cache={}; seqn=0; played=0
    for t0,t1,key,vel in ns:
        r=pick(key,vel,seqn); seqn+=1
        if r is None or 'sample' not in r: continue
        rel=r['sample'].replace('\\','/')
        full=os.path.normpath(os.path.join(root,rel))
        if full not in cache: cache[full]=load_wav(full)
        x=cache[full]
        if x is None or len(x)==0: continue
        kc=int(r.get('pitch_keycenter', r.get('lokey', key)))
        ratio=2**((key-kc)/12)
        dur=min(len(x)/ratio, (t1-t0+1.5)*SR)
        n=int(dur)
        if n<2: continue
        idx=np.arange(n)*ratio
        i0=idx.astype(np.int32); fr=idx-i0
        i0=np.clip(i0,0,len(x)-2)
        y=x[i0]*(1-fr)+x[i0+1]*fr
        # short fade out so nothing clicks
        f=min(2000,n//4)
        if f>0: y[-f:] *= np.linspace(1,0,f)
        g=(vel/127)**1.2 * float(10**(float(r.get('volume',0))/20))
        a=int(t0*SR)
        if a+n<=total: buf[a:a+n]+=y*g; played+=1
    print(f"{played} notes sounded", file=sys.stderr)
    buf/=max(abs(buf).max(),1e-9); buf*=0.89
    w=wave.open(out,'wb'); w.setnchannels(1); w.setsampwidth(2); w.setframerate(SR)
    w.writeframes((buf*32767).astype('<i2').tobytes()); w.close()
    print(f"wrote {out}", file=sys.stderr)
    return 0

sys.exit(main())
