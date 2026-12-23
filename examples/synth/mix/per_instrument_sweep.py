import numpy as np, subprocess, glob, os, wave
SR=44100
def dec(p):
    r=subprocess.run(['ffmpeg','-v','error','-i',p,'-f','f32le','-ac','1','-ar','44100','-'],capture_output=True)
    return np.frombuffer(r.stdout,dtype='<f4')
def tone(x,label):
    n=min(40000,len(x))
    if n<1000: print(f'  {label}: too short'); return
    seg=x[2000:2000+n] if len(x)>n+2000 else x[:n]
    S=np.abs(np.fft.rfft(seg*np.hanning(len(seg))))**2+1e-20
    fr=np.fft.rfftfreq(len(seg),1/SR)
    f0=fr[S[(fr>50)&(fr<2000)].argmax()+np.searchsorted(fr,50)]
    print(f'  {label:42s} rms {x.std():.3f}  f0 {f0:7.1f}Hz  flat {np.exp(np.log(S).mean())/S.mean():.4f}')
print('a few guitar samples, straight off disk:')
for p in sorted(glob.glob('/tmp/lib_black-and-green-guitars/Samples/**/*.wav', recursive=True))[:1]:
    tone(dec(p), os.path.basename(p))
import random
random.seed(3)
alls=sorted(glob.glob('/tmp/lib_black-and-green-guitars/Samples/**/*.wav', recursive=True))
print(f'  ({len(alls)} samples total; sampling 5 at random)')
for p in random.sample(alls,5): tone(dec(p), os.path.basename(p))
print('\nbass samples:')
allb=sorted(glob.glob('/tmp/lib_black-and-blue-basses/Samples/**/*.wav', recursive=True))
for p in random.sample(allb,3): tone(dec(p), os.path.basename(p))
print('\nthe final mix, window by window:')
w=wave.open('/tmp/grabbag_real_samples.wav'); x=np.frombuffer(w.readframes(w.getnframes()),dtype='<i2').reshape(-1,2)[:,0].astype(float)/32768
for t in (5,20,40,60,80,100):
    seg=x[t*SR:(t+2)*SR]
    S=np.abs(np.fft.rfft(seg*np.hanning(len(seg))))**2+1e-20
    print(f'  t={t:3d}s  rms {seg.std():.3f}  flatness {np.exp(np.log(S).mean())/S.mean():.4f}')
