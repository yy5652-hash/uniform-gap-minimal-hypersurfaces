"""Offline replay and same-box diagnostics. All numerical subprocesses run serially."""
import argparse
import math
import os
import random
import re
from collections import Counter
from fractions import Fraction as F
from pathlib import Path
import subprocess
import sys
import tempfile

sys.dont_write_bytecode = True
from check_gap3 import solve_gram, audit_enclosures, finite_spectrum_box

ROOT = Path(__file__).resolve().parent
SCALE = 1 << 22
BOXES = {
    "previous": (2777088, 2781184, 589824, 593920, 1032192, 1036288, 0, 9384, -1981840, -1975531),
    "depth-27": (2752512,2768896,589824,622592,1032192,1048576,0,37787,-2078824,-2071796),
    "sharp-row": (2781184, 2785280, 589824, 593920, 1032192, 1036288, 0, 9384, -1918742, -1912432),
}
# The first two groups are the named indices. Two residual indices belong
# to the shared pair of the two distinct triples used in the odd-block test.
COUNTS = (1, 1, 4, 4, 5, 4, 1005)
RAW = (6634088009, -4561553144, -1812952203, -1816819475, -1210256510, 557601486, 16186496)


def lattice(a):
    return math.floor(a*SCALE), math.ceil(a*SCALE)


def rational_spectrum():
    """Rational Householder image of a trace-zero unit vector."""
    raw = [F(v,10**10) for c,v in zip(COUNTS,RAW) for _ in range(c)]
    n = len(raw)
    shift = sum(raw)/n
    seed = [F(1,2)]*2 + [F(-1,2)]*2 + [F(0)]*(n-4)
    w = [z-(u-shift) for z,u in zip(seed,raw)]
    factor = 2*sum(z*u for z,u in zip(seed,w))/sum(u*u for u in w)
    x = [z-factor*u for z,u in zip(seed,w)]
    assert sum(x)==0 and sum(z*z for z in x)==1
    assert abs(x[0])>=abs(x[1])>=max(map(abs,x[2:]))
    return x


def gram_test(x):
    n=len(x)
    counts=Counter(x)
    m=[sum(c*z**j for z,c in counts.items()) for j in range(11)]
    t=F(2,5)
    axes=[a for v in (x[0],m[3],m[4],F(1,n),x[1]) for a in lattice(v)]
    bounds=BOXES["sharp-row"]
    assert all(bounds[i]<=axes[i]<=axes[i+1]<=bounds[i+1] for i in range(0,10,2))
    print('rational n=',n,'axes=',*axes,flush=True)
    for kind in ('single','mixed','head-row'):
        G=Counter()
        if kind=='head-row':
            # A genuine repeated-head row with all three zero traces.
            ids=[0,1,2,n-1];kp=F(7,5)*m[3];q=[]
            for j in range(4):
                a,b,c=[x[idx] for k,idx in enumerate(ids) if k!=j]
                q.append((-1)**j*(b-a)*(c-a)*(c-b)*(a+b+c-kp))
            assert sum(q)==sum(x[i]*v for i,v in zip(ids,q))==0
            assert sum((x[i]**3-kp*x[i]**2)*v for i,v in zip(ids,q))==0
            norm=q[0]**2+3*sum(v*v for v in q[1:])
            assert norm>0
            G[0,0]=sum(v*v for v in q)/norm
            for i,v in zip(ids[1:],q[1:]):G[i,i]=2*v*v/norm
        else:
            # Two fibres can share an ordered pair of residual indices.
            triples=[(0,2,3)]+([(1,2,3)] if kind=='mixed' else [])
            from itertools import permutations
            fibres={}
            for tr in triples:
                for i,j,l in permutations(tr):
                    fibres.setdefault((i,j),[]).append(l)
            for cols in fibres.values():
                for i in cols:
                    for j in cols:G[i,j]+=F(1,6*len(triples))
        cj=[sum(x[i]**j*a for (i,l),a in G.items() if i==l) for j in range(5)]
        assert cj[0]==1
        omega=sum(6*t*t*a*a/(F(1,2)+x[i]**2+x[j]**2-(x[i]+x[j])**2/(F(n,2)+2))
                  for (i,j),a in G.items() if i<j)
        assert G[0,1]==(F(1,6) if kind=='mixed' else 0)
        opts=[]
        for degree in (2,3,4):
            pairs=[(0,j) for j in range(degree+1)]+[(1,j) for j in range(1,degree+1)]
            gram=[[(m[a+c]*m[b+d]+m[a+d]*m[b+c]+4*m[a+b+c+d])/6
                   for c,d in pairs] for a,b in pairs]
            rhs=[-t*m[j+1]/2 if i==0 else
                 (m[j+2]-m[3]*m[j+1]-(1-t)*m[j]/n)/2-t*cj[j] for i,j in pairs]
            co,rank=solve_gram(gram,rhs)
            val=sum(u*v for u,v in zip(co,rhs))
            assert all(sum(u*v for u,v in zip(co,g))==b for g,b in zip(gram,rhs))
            opts.append(val)
        assert opts[0]<=opts[1]<=opts[2]
        print('tensor=',kind,'norm lower PMD2/3/4=',*(f'{float(v):.10f}' for v in opts),
              'omega=',f'{float(omega):.10f}','rank4=',rank,flush=True)
    return axes


def omega_range(box):
    """Exact rational enclosure, conditional on the spectral box."""
    def axis(i):return [F(a,SCALE) for a in box[2*i:2*i+2]]
    def sq(lo,hi):return (0 if lo<=0<=hi else min(lo*lo,hi*hi),max(lo*lo,hi*hi))
    m,b,tau=axis(0),axis(4),axis(3)
    mm,bb=sq(*m),sq(*b)
    ss=sq(m[0]+b[0],m[1]+b[1])
    c=[2*z/(1+4*z) for z in tau]
    den=(F(1,2)+mm[0]+bb[0]-c[1]*ss[1],F(1,2)+mm[1]+bb[1]-c[0]*ss[0])
    num=6*F(2,5)**2/F(36)
    return num/den[1],num/den[0]


def run(exe,target,first,last,options=None,extra=(),statuses=(0,1),*,check_tree=False):
    env={k:v for k,v in os.environ.items() if not k.startswith(('PMD3_','PMD4_'))}
    env.update(options or {})
    cmd=[str(exe),str(target.numerator),str(target.denominator),str(first),str(last),*map(str,extra)]
    result=subprocess.run(cmd,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True)
    print(result.stdout,end='',flush=True)
    if result.returncode not in statuses:
        raise RuntimeError(f'checker exit {result.returncode} for {cmd}')
    if check_tree and result.returncode == 0:
        lines = result.stdout.splitlines()
        match = re.fullmatch(
            r'COVERED cells=([0-9]+) excluded=([0-9]+) empty=([0-9]+) '
            r'depth=[0-9]+ signed_depth=[0-9]+ medium=[0-9]+ seconds=\S+',
            lines[-1] if lines else '',
        )
        if not match:
            raise RuntimeError(f'missing or malformed COVERED summary for n={first}')
        cells, excluded, empty = map(int, match.groups())
        assert cells == 2*(excluded+empty)-1, f'invalid tree node count for n={first}'
    return result.returncode


def check_quartic(exe,x):
    n=len(x);counts=Counter(x)
    def total(fun):return sum(c*fun(u) for u,c in counts.items())
    m,b=x[:2];tau=F(1,n);k=F(7,5)
    p=total(lambda u:u**3);h=total(lambda u:u**4)
    phi=lambda u:u*u-p*u-tau
    g=lambda u:u**3-k*p*u*u-(h-k*p*p)*u-tau*(1-k)*p
    q=lambda u:u*u*(u-m)*(u-b)
    rows=((lambda u:u,q),(lambda u:u,phi),(lambda u:u,lambda u:u),
          (lambda u:F(1),phi),(lambda u:u,lambda u:F(1)),
          (lambda u:F(1),lambda u:F(1)),(lambda u:u,g))
    def gram(a,b,c,d):
        return (total(lambda u:a(u)*c(u))*total(lambda u:b(u)*d(u))
               +total(lambda u:a(u)*d(u))*total(lambda u:b(u)*c(u))
               +4*total(lambda u:a(u)*b(u)*c(u)*d(u)))/6
    vals=[m,p,h,tau,b]+[total(lambda u:u**j)-m**j-b**j for j in range(5,9)]
    vals += [total(q),total(lambda u:phi(u)*q(u))]
    vals += [gram(*rows[0],*r) for r in rows]
    vals += [total(lambda u:u*g(u)*q(u)),total(lambda u:q(u)**2)]
    coords=' '.join(str(a) for v in vals for a in lattice(v))
    run(exe,F(2,5),0,3,{'PMD4_AUDIT':coords},statuses=(0,))


def extra_audits(exe):
    rng=random.Random(70319)
    check_quartic(exe,rational_spectrum())
    trials=0
    for n in range(4,13):
        for j in range(4):
            x=[F(1,2)]*2+[F(-1,2)]*2+[F(0)]*(n-4)
            w=[rng.randint(-6,6) for _ in range(n-1)];w.append(-sum(w))
            if j and any(w):
                mult=2*sum(u*v for u,v in zip(x,w))/sum(v*v for v in w)
                x=[u-mult*v for u,v in zip(x,w)]
            x.sort(key=abs,reverse=True)
            if x[0]<0:x=[-z for z in x]
            check_quartic(exe,x)
            if n>=5:
                vals=[x[0],sum(z**3 for z in x),sum(z**4 for z in x),F(1,n),x[1],x[2],
                      max([F(0)]+x[3:]),max([F(0)]+[-z for z in x[3:]])]
                vals.extend(sum(z**i for z in x[2:]) for i in range(5,9))
                coords=' '.join(str(a) for u in vals for a in lattice(u))
                run(exe,F(2,5),n,n,{'PMD4_THIRD_AUDIT':coords},statuses=(0,))
            # Audit the centered finite-count projections on all nested tails.
            for start in (1,2,3):
                tail=x[start:]
                v=[sum(z**i for z in tail) for i in range(1,5)]
                vals=' '.join(str(a) for u in v for a in lattice(u))
                run(exe,F(2,5),n,n,{'PMD4_FINITE_AUDIT':str(len(tail))+' '+vals},statuses=(0,))
            trials+=1
    print(f'quartic rational enclosures={trials+1} finite tail enclosures={3*trials}',flush=True)


def diagnostics(exe):
    t=F(2,5)
    extra_audits(exe)
    axes=gram_test(rational_spectrum())
    for name,box in BOXES.items():
        print(name,'mixed Omega range',*(f'{float(v):.10f}' for v in omega_range(box)),flush=True)
        coords=' '.join(map(str,box))
        run(exe,t,0,3,{'PMD4_COMPARE':coords,'PMD4_ODD':'1'},statuses=(0,))
        run(exe,t,0,3,{'PMD3_LOCAL':coords,'PMD4_LEVEL':'4'},statuses=(0,))
    print('attainable spectrum:',flush=True)
    run(exe,t,1024,1024,{'PMD3_LOCAL':' '.join(map(str,axes))},statuses=(0,))
    audit_enclosures(str(exe),{k:v for k,v in os.environ.items() if not k.startswith(('PMD3_','PMD4_'))})
    run(exe,F(1,2),3,3,{'PMD3_CARTAN':'1'},statuses=(0,))
    for n in (6,12):
        run(exe,F(1,2),n,n,{'PMD4_CARTAN_DIM':'1','PMD4_FINITE_TRACE':'1'},statuses=(0,))


def spectrum_sample(exe):
    """Supplementary exact spectral cells around the problematic head range."""
    rng=random.Random(130404)
    tested=open_cells=0
    env={k:v for k,v in os.environ.items() if not k.startswith(('PMD3_','PMD4_'))}
    for j in range(800):
        n=rng.choice([128,256,1024,2048])
        a=rng.randint(550,840)
        b=rng.randint(250,min(a,600))*(-1 if j%4 else 1)
        size=rng.randint(3,35);mu=rng.randint(-180,50);dev=rng.randint(10,160)
        raw=[a,b]+[max(-abs(b),min(abs(b),round(rng.gauss(mu,dev)))) for _ in range(size)]
        coords=finite_spectrum_box(raw,n)
        m,p,_,_,second=[int(w)/SCALE for w in coords.split()][::2]
        if not (.55<m<.9) or abs(m+second-1.4*p)>.32:continue
        trial=subprocess.run([str(exe),'2','5','0','3'],env=dict(env,PMD3_LOCAL=coords),
                             capture_output=True,text=True)
        if trial.returncode not in (0,1):raise RuntimeError(trial.stderr)
        tested+=1
        if trial.returncode:
            open_cells+=1
            print('surviving sample',j,n,coords,trial.stdout.strip(),flush=True)
    print(f'sampled={tested} excluded={tested-open_cells} unresolved={open_cells}',flush=True)
    return int(open_cells>0)


def main():
    p=argparse.ArgumentParser(description=__doc__)
    if not __debug__:
        p.error('run Python without -O to retain the exact assertions')
    p.add_argument('mode',choices=('diagnostics','uniform','finite','census','small','samples'))
    p.add_argument('--target',type=F,default=F(2,5))
    p.add_argument('--dims',type=int,nargs=2,default=(3,12),metavar=('FIRST','LAST'))
    p.add_argument('--depth',type=int)
    p.add_argument('--extra',type=int,default=2,help='inner levels at a uniform terminal leaf')
    p.add_argument('--finite-trace',action='store_true',help='also use the finite-count weighted row')
    p.add_argument('--exe',type=Path)
    args=p.parse_args()
    if not (3<=args.dims[0]<=args.dims[1]<=12):p.error('dimensions must be in [3,12]')
    with tempfile.TemporaryDirectory(dir=ROOT,prefix='.replay4-') as temp:
        exe=args.exe.resolve() if args.exe else Path(temp)/'check-gap4'
        if not args.exe:
            subprocess.run(['c++','-std=c++17','-O3','-Wall','-Wextra',str(ROOT/'check_gap4.cpp'),'-o',str(exe)],
                           env=dict(os.environ,TMPDIR=temp),check=True)
        if args.mode=='diagnostics':
            diagnostics(exe)
            return 0
        if args.mode=='samples':return spectrum_sample(exe)
        if args.mode=='census':
            return run(exe,args.target,0,3,{'PMD4_CENSUS':str(10 if args.depth is None else args.depth)})
        if args.mode=='uniform':
            return run(exe,args.target,0,3,{'PMD4_EXTRA':str(args.extra)},extra=(0,SCALE,args.depth if args.depth is not None else 27))
        if args.mode=='small' and args.dims[1]>4:p.error('small mode covers n=3 or 4')
        failures=0
        for n in range(args.dims[0],args.dims[1]+1):
            print(f'n={n} T={args.target}',flush=True)
            settings={('PMD4_SMALL' if args.mode=='small' else 'PMD4_FINITE'):'1'}
            if args.finite_trace:settings['PMD4_FINITE_TRACE']='1'
            failures+=run(exe,args.target,n,n,settings,(0,SCALE,args.depth if args.depth is not None else 26),
                          check_tree=True)
        if failures:
            print(f'INCOMPLETE: {failures} dimension(s) unresolved',flush=True)
            return 1
        print('ALL DIMENSIONS COVERED',flush=True)
        return 0


if __name__=='__main__':
    sys.exit(main())
