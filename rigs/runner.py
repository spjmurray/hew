import multiprocessing as mp, resource, sys

def _child(q, fn, mem_mb, *a):
    resource.setrlimit(resource.RLIMIT_AS, (mem_mb*1024*1024,)*2)
    try:
        q.put(fn(*a))
    except Exception as e:
        q.put("ERROR:" + type(e).__name__)

def guarded(fn, *a, secs=20, mem_mb=2000):
    """Run fn in a sandboxed child. Returns its result, or TIMEOUT/OOM."""
    q = mp.Queue()
    p = mp.Process(target=_child, args=(q, fn, mem_mb) + a)
    p.start(); p.join(secs)
    if p.is_alive():
        p.terminate(); p.join()
        return "TIMEOUT"
    return q.get() if not q.empty() else "OOM/CRASH"
