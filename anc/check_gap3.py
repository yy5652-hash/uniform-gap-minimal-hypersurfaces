"""Offline PMD(3) checks and exhaustive interval driver (standard library only)."""
import argparse
import hashlib
from collections import deque
from fractions import Fraction as F
from itertools import combinations_with_replacement, permutations, product
from pathlib import Path
from math import isqrt
import os
import random
import re
import subprocess
import tempfile
from contextlib import ExitStack
import time

ROOT = Path(__file__).resolve().parent
SCALE = 1 << 22


def dot(a, b):
    return sum(x*y for x, y in zip(a, b))


def solve_gram(gram, rhs):
    """Consistent rational Gram system with zero free coefficients."""
    mat=[list(row)+[b] for row,b in zip(gram,rhs)]
    pivots=[]
    for j in range(len(rhs)):
        r=len(pivots)
        pivot=next((i for i in range(r,len(mat)) if mat[i][j]),None)
        if pivot is None:
            continue
        mat[r],mat[pivot]=mat[pivot],mat[r]
        mat[r]=[v/mat[r][j] for v in mat[r]]
        for i in range(len(mat)):
            if i!=r:
                f=mat[i][j]
                mat[i]=[a-f*b for a,b in zip(mat[i],mat[r])]
        pivots.append(j)
    coeff=[F(0)]*len(rhs)
    for r,j in enumerate(pivots):
        coeff[j]=mat[r][-1]
    assert [dot(row,coeff) for row in gram]==rhs
    return coeff,len(pivots)


def exact_pmd():
    rng = random.Random(274031)
    positive_offdiag = False
    ranks=set()
    for case in range(12):
        n = 4 + case % 3
        tau, t = F(1, n), F(2, 5)
        x = [F(1, 2), F(1, 2), F(-1, 2), F(-1, 2)] + [F(0)]*(n-4)
        if case % 4:
            vec = [rng.randrange(-5, 6) for _ in range(n-1)]
            vec.append(-sum(vec))
            if dot(vec, vec):
                c = 2*dot(x, vec)/dot(vec, vec)
                x = [v-c*z for v, z in zip(x, vec)]
        assert sum(x) == 0 and dot(x, x) == 1
        moments = [sum(v**j for v in x) for j in range(9)]
        p, h = moments[3:5]
        phi = [v*v-p*v-tau for v in x]
        cubic = {}
        for key in combinations_with_replacement(range(n), 3):
            # Trace-free symmetric cubic. One distinct triple tests zero off-diagonal G.
            value = (int(key == (0, 1, 2)) if case % 4 == 0 else
                     (rng.randrange(-4, 5) if len(set(key)) == 3 else 0))
            for perm in set(permutations(key)):
                cubic[perm] = value
        if case % 4:
            for l in range(n):
                row=[F(rng.randrange(-4,5)) for _ in x]
                bias,slope=tau*sum(row),dot(x,row)
                for i in range(n):
                    for perm in set(permutations((i,i,l))):
                        cubic[perm]=row[i]-bias-slope*x[i]
        norm = sum(z*z for z in cubic.values())
        assert norm > 0
        G = [[F(sum(cubic[i,j,k]*cubic[i,j,l] for i,j in product(range(n), repeat=2)), norm)
              for l in range(n)] for k in range(n)]
        g = [G[i][i] for i in range(n)]
        assert sum(g) == 1
        if case % 4 == 0:
            assert all(G[i][j] == 0 for i in range(n) for j in range(i))
        else:
            positive_offdiag |= any(G[i][j] for i in range(n) for j in range(i))
        r = [-t*v/2 for v in x]
        s = [(v*v-p*v-(1-t)*tau)/2-t*gi for v, gi in zip(x,g)]
        assert dot(x,r) == sum(s)
        # Symmetric matrix K with K*1=r and K*x=s, completed on their complement.
        E = [[1, v] for v in x]
        L = [[tau, v] for v in x]
        R = list(zip(r,s))
        D = [[sum(E[i][a]*R[i][b] for i in range(n)) for b in range(2)] for a in range(2)]
        v = [F(rng.randrange(-3,4)) for _ in x]
        cv, xv = tau*sum(v), dot(x,v)
        v = [a-cv-xv*b for a,b in zip(v,x)]
        K = [[dot(R[i],L[j])+dot(L[i],R[j])+v[i]*v[j] -
              sum(L[i][a]*D[a][b]*L[j][b] for a,b in product(range(2),repeat=2))
              for j in range(n)] for i in range(n)]
        assert [sum(row) for row in K] == r and [dot(x,row) for row in K] == s

        # Complete the odd-parity components using both off-diagonal trace equations.
        off_coeff, omega = {}, F(0)
        for i in range(n):
            for j in range(i):
                m00,m01,m11=(F(n,2)+2)/6,(x[i]+x[j])/6,(F(1,2)+x[i]**2+x[j]**2)/6
                m11 -= m01*m01/m00
                slope=-t*G[i][j]/m11
                off_coeff[j,i]=(-slope*m01/m00,slope)
                omega+=m11*slope*slope

        # Enumerate all sorted Sym^4 components with exact ordered-index multiplicity.
        pairs = [(0,0),(0,1),(0,2),(1,1),(1,2),(0,3),(1,3)]
        coeff = [F(rng.randrange(-7,8),rng.randrange(1,6)) for _ in pairs]
        gram = [[F(0) for _ in pairs] for _ in pairs]
        rhs = [F(0) for _ in pairs]
        trace0=[[F(0) for _ in x] for _ in x]
        trace1=[[F(0) for _ in x] for _ in x]
        odd_norm=F(0)
        uu = residual = off0 = off1 = off2 = F(0)
        for key in combinations_with_replacement(range(n),4):
            perms = set(permutations(key))
            multiplicity = len(perms)
            U = K[key[0]][key[2]] if key[0]==key[1] and key[2]==key[3] else F(0)
            odd=tuple(i for i in set(key) if key.count(i)%2)
            if len(odd)==2:
                c0,c1=off_coeff[tuple(sorted(odd))]
                U=sum(c0+c1*x[i] for i,j,k,l in perms if i==j and {k,l}==set(odd))/F(2*multiplicity)
                odd_norm+=multiplicity*U*U
            for i,j,k,l in perms:
                if i==j:
                    trace0[k][l]+=U
                    trace1[k][l]+=x[i]*U
            rows = [sum(x[i]**a*x[k]**b for i,j,k,l in perms if i==j and k==l)/F(multiplicity)
                    for a,b in pairs]
            def off(a):
                return sum(x[i]**a for i,j,k,l in perms if i==j and {k,l}=={0,1})/F(2*multiplicity)
            t0,t1=off(0),off(1)
            off0+=multiplicity*t0*t0
            off1+=multiplicity*t0*t1
            off2+=multiplicity*t1*t1
            uu += multiplicity*U*U
            residual += multiplicity*(U-dot(coeff,rows))**2
            for i,ri in enumerate(rows):
                rhs[i] += multiplicity*U*ri
                for j,rj in enumerate(rows):
                    gram[i][j] += multiplicity*ri*rj
        expected = [0,-t/2,-t*p/2,-t*dot(x,g),
                    (h-p*p-tau+t*tau)/2-t*dot([u*u for u in x],g)]
        expected += [-t*h/2, (moments[5]-p*h-(1-t)*tau*p)/2
                     -t*dot([u**3 for u in x],g)]
        for i,j in product(range(n),repeat=2):
            assert trace0[i][j]==(r[i] if i==j else 0)
            assert trace1[i][j]==(s[i] if i==j else -t*G[i][j])
        optimum,rank=solve_gram(gram,rhs)
        ranks.add(rank)
        assert dot(rhs,optimum)+omega <= uu
        assert 2*dot(coeff,rhs)-dot(coeff,[dot(row,coeff) for row in gram])<=dot(rhs,optimum)
        assert odd_norm==omega
        assert rhs == expected
        for i,(a,b) in enumerate(pairs):
            for j,(c,d) in enumerate(pairs):
                assert 6*gram[i][j] == (moments[a+c]*moments[b+d]+moments[a+d]*moments[b+c]
                                         +4*moments[a+b+c+d])
        assert uu-(2*dot(coeff,rhs)-dot(coeff,[dot(row,coeff) for row in gram])) == residual >= 0
        assert (6*off0,6*off1,6*off2)==(F(n,2)+2,x[0]+x[1],F(1,2)+x[0]**2+x[1]**2)

        indices=sorted(range(n),key=lambda i:abs(x[i]),reverse=True)
        tail=[x[i] for i in indices[2:]]
        w=max(map(abs,tail))
        m=[sum(v**j for v in tail) for j in range(7)]
        for sign in (-1,1):
            assert (w*m[3]+sign*m[4])**2 <= (w*m[2]+sign*m[3])*(w*m[4]+sign*m[5])
        assert (w*w*m[3]-m[5])**2 <= (w*w*m[2]-m[4])*(w*w*m[4]-m[6])
        X,Y=x[indices[1]],x[indices[2]]
        u,vv=X+Y,X*X+Y*Y
        assert X**3+Y**3==u*(3*vv-u*u)/2
        assert X**4+Y**4==vv**2/2+u*u*(vv-u*u/2)

        # Cross terms of the additional constant and quadratic trace rows.
        z = [F(rng.randrange(-5,6),4) for _ in range(4)]
        l, N, Z, rr = z
        dual = [0, rr-l*tau-Z*p, Z, N-l*p, l]
        dual += [F(0),F(0)]
        dual[0] = -Z*tau
        # rr multiplies T(x,1); Z*T(1,phi) also contributes -Z*p*T(1,x).
        quad = dot(dual,[dot(row,dual) for row in gram])
        vphi=dot(phi,phi)
        W=dot([v*v for v in x],[v*v for v in phi])
        cross=F(2,3)*dot([v**3 for v in x],phi)
        cap=(l*l*(vphi+4*W)/6+N*N*(1+2*h)/3+Z*Z*(n+4)*vphi/6
             +2*l*N*cross+F(4,3)*Z*(l*dot(x,[v*v for v in phi])+N*vphi)
             +rr*rr*F(n+4,6)+F(4,3)*rr*(l*vphi+N*p))
        assert quad == cap
        # Check the projected cubic witness using the independently enumerated Gram.
        check_cubic_witness(x,g,t,gram,rhs,rng)
    assert positive_offdiag and min(ranks)<5 and max(ranks)==7


def check_cubic_witness(x, diag_g, t, gram, rhs, rng):
    n=len(x)
    tau, k=F(1,n), F(7,5)
    moments=[sum(a**j for a in x) for j in range(9)]
    p,h=moments[3:5]
    kp=k*p
    slope=h-k*p*p
    bias=tau*(1-k)*p
    phi=[a*a-p*a-tau for a in x]
    g=[a**3-kp*a*a-slope*a-bias for a in x]
    assert sum(g)==dot(g,x)==0
    g2=dot(phi,g)
    norm=dot(g,g)
    g3=norm+kp*g2
    g4=moments[7]-kp*moments[6]-slope*moments[5]-bias*h
    g5=moments[8]-kp*moments[7]-slope*moments[6]-bias*moments[5]
    cost=g5-kp*g4-slope*g3-bias*g2
    cross=g4-p*g3-tau*g2
    xg2=g4-kp*g3-slope*g2
    assert cost==sum(a*a*z*z for a,z in zip(x,g))
    assert cross==sum(a*a*v*z for a,v,z in zip(x,phi,g))
    assert xg2==sum(a*z*z for a,z in zip(x,g))
    L,N,zeta,K=[F(rng.randrange(-6,7),4) for _ in range(4)]
    Z=zeta*tau
    base=[-Z*tau,-L*tau-Z*p,Z,N-L*p,L,0,0]
    new=[0,-bias,0,-slope,-kp,0,1]  # T(x,g)
    aux=[-bias,-slope,-kp,0,0,1,0]  # T(1,g)
    def inner(a,b):
        return dot(a,[dot(row,b) for row in gram])
    D=[a+K*b for a,b in zip(base,new)]
    assert inner(new,new)==(norm+4*cost)/6
    assert inner(base,new)==L*(g2+4*cross)/6+N*2*g3/3+Z*2*(g3-p*g2)/3
    assert inner(D,aux)*6==4*(L*(g3-p*g2)+N*g2+K*xg2)+zeta*(1+4*tau)*g2
    assert inner(aux,aux)==(n+4)*norm/6 and dot(aux,rhs)==0
    assert dot(new,rhs)==g2/2-t*dot(diag_g,g)
    assert 6*inner(new,[0,1,0,0,0,0,0])==4*g2
    R=[0,1,0,0,0,0,0]
    def optimized_cost(vec, optimize_g):
        value=2*dot(vec,rhs)-inner(vec,vec)
        value+=(dot(R,rhs)-inner(vec,R))**2/inner(R,R)
        if optimize_g and norm:
            value+=inner(vec,aux)**2/inner(aux,aux)
        return value
    vphi=dot(phi,phi)
    change=K*g2
    inverse=K*(-g2+2*inner(base,new))+K*K*inner(new,new)
    inverse-=8*tau*change*(2*(L*vphi+N*p)+change)/(3*(1+4*tau))
    if norm:
        inverse-=inner(D,aux)**2/inner(aux,aux)
    computed=2*K*dot(diag_g,g)-4*tau*change/(1+4*tau)+inverse/t
    assert computed==(optimized_cost(base,False)-optimized_cost(D,True))/t
    # Both signs of the cubic and both orientations of the second atom.
    xs=sorted(x,key=abs,reverse=True)
    if xs[0]<0:
        xs=[-v for v in xs]
    m,b=xs[:2]
    cap=max(map(abs,xs[2:]))
    for K in (F(-3,2),F(5,4)):
        d=cap if (K>0)==(b>=0) else -cap
        assert all(2*K*(a-m)*(a-b)*(a-d)<=0 for a in xs)
    tail=xs[2:]
    A,B,C,fifth,sixth=[sum(a**j for a in tail) for j in range(2,7)]
    assert (A*fifth-B*C)**2<=(A*C-B*B)*(A*sixth-C*C)


def check_weighted():
    rng=random.Random(3792)
    for _ in range(60):
        xi,A,C,theta,kp=[F(rng.randint(-8,8),7) for _ in range(5)]
        beta,gamma=F(7,5),F(3,10)
        B=1-A*(kp-2*xi)
        for x in [F(rng.randrange(-10,11),11) for _ in range(8)]:
            z=x-xi
            r=A*z*z+B*z+C
            assert r == C-theta*z+z*(A*z+B+theta)
            assert r*r/(gamma+4*beta*z*z) <= (C-theta*z)**2/gamma+(A*z+B+theta)**2/(4*beta)
            # After multiplying by x, the x^3 and x^2 coefficients contract to d.
            assert A*kp+B-2*A*xi == 1

    # A nonzero row on the actual gradient and two trace constraints.
    x=[F(j,23) for j in (1,-9,11,3,-5)]
    kp=F(4,17)
    g=[u**3-kp*u*u for u in x]
    q=[]
    for j in range(4):
        a,b,c=[i for i in range(4) if i!=j]
        q.append((-1)**j*((x[b]-x[a])*(g[c]-g[a])-(x[c]-x[a])*(g[b]-g[a])))
    q.append(0)
    d=dot([u*u for u in x],q)
    assert d and sum(q)==dot(x,q)==dot(g,q)==0
    xi,A,C,theta=F(2,7),F(3,5),F(-2,9),F(1,6)
    B=1-A*(kp-2*xi)
    z=[u-xi for u in x]
    P=[u*(A*v*v+B*v+C) for u,v in zip(x,z)]
    assert dot(P,q)==d
    for l in (0,2,4):
        weights=[1 if i==l else 3 for i in range(len(x))]
        ell=[gamma+4*beta*v*v for v in z]
        exact=sum(3*val*val/(M*h) for val,M,h in zip(P,weights,ell))
        upper=F(0)
        for i,u in enumerate(x):
            if i in (0,1,l):
                upper+=3*P[i]*P[i]/(weights[i]*ell[i])
            else:
                upper+=u*u*((C-theta*z[i])**2/gamma+(A*z[i]+B+theta)**2/(4*beta))
        assert 3*d*d<=exact*sum(M*h*v*v for M,h,v in zip(weights,ell,q))
        assert exact<=upper


def finite_spectrum_box(raw, n):
    """Enclose normalized centered integer power sums using only integer division."""
    raw=list(raw)+[0]*(n-len(raw))
    total=sum(raw)
    z=[n*a-total for a in raw]
    z.sort(key=abs,reverse=True)
    if z[0]<0:
        z=[-a for a in z]
    q=sum(a*a for a in z)
    def radical(num, radicand):
        if num<0:
            low,high=radical(-num,radicand)
            return -high,-low
        low=isqrt(num*num//radicand)
        return low,low+int(low*low*radicand!=num*num)
    def ratio(num,den):
        return num//den,-((-num)//den)
    axes=[radical(SCALE*z[0],q),radical(SCALE*sum(a**3 for a in z),q**3),
          ratio(SCALE*sum(a**4 for a in z),q*q),ratio(SCALE,n),radical(SCALE*z[1],q)]
    return ' '.join(str(v) for axis in axes for v in axis)


def audit_enclosures(exe, env):
    rng=random.Random(60311)
    for i in range(60):
        n=(4,5,6,13,64,257)[i%6]
        x=[F(1,2),F(1,2),F(-1,2),F(-1,2)]+[F(0)]*(n-4)
        if i%7:
            v=[rng.randrange(-7,8) for _ in range(n-1)]
            v.append(-sum(v))
            if dot(v,v):
                factor=2*dot(x,v)/dot(v,v)
                x=[a-factor*b for a,b in zip(x,v)]
        x.sort(key=abs,reverse=True)
        if x[0]<0:
            x=[-a for a in x]
        tau,k=F(1,n),F(7,5)
        p,h=[sum(a**j for a in x) for j in (3,4)]
        phi=[a*a-p*a-tau for a in x]
        g=[a**3-k*p*a*a-(h-k*p*p)*a-tau*(1-k)*p for a in x]
        ref=[x[0],p,h,tau,x[1],dot(phi,g),dot(g,g),
             sum(a*a*z*u for a,z,u in zip(x,phi,g)),sum(a*a*u*u for a,u in zip(x,g)),
             sum(a*u*u for a,u in zip(x,g)),sum(a*a*z*z for a,z in zip(x,phi)),
             max([F(0)]+x[2:]),max([F(0)]+[-a for a in x[2:]]),dot(x[:3],x[:3])]
        axes=[(int(a*SCALE//1),int(-((-a*SCALE)//1))) for a in ref]
        pad=(0,16,2048)[i%3]
        for j in range(5):
            lo,hi=axes[j]
            axes[j]=(max(0 if j in (0,2,3) else -SCALE,lo-pad),min(SCALE,hi+pad))
        units=' '.join(str(z) for axis in axes for z in axis)
        result=subprocess.run([exe,'2','5','0','3'],env=dict(env,PMD3_AUDIT=units),
                              capture_output=True,text=True)
        if result.returncode:
            raise RuntimeError(f'exact spectrum {i}: {result.stderr.strip()}')
    print('RATIONAL ENCLOSURES spectra=60 passed',flush=True)


def diagnostics(exe, env):
    start=time.monotonic()
    audit_enclosures(exe,env)
    raw=[660,-460,104,-127,-190,25,-139,126,-113,-133,-106,-20,-212,
         26,-212,-17,90,-21,13,-54,-73,41,-178,-223,-151]
    for option,value,target in [('PMD3_CARTAN','1',F(1,2)),('PMD3_PROBES','1',F(2,5)),
                                ('PMD3_RECOVER','8',F(2,5))]:
        subprocess.run([exe,str(target.numerator),str(target.denominator),'0','3'],
                       env=dict(env,**{option:value}),check=True)
    axes=finite_spectrum_box(raw,1024)
    print('n=1024 lattice',axes,flush=True)
    for target in [F(2,5), F(41,100), F(21,50)]:
        trial=subprocess.run([exe,str(target.numerator),str(target.denominator),'0','3'],
                             env=dict(env,PMD3_LOCAL=axes),capture_output=True,text=True)
        if trial.returncode not in (0,1) or not trial.stdout.startswith(('EXCLUDED','UNRESOLVED')):
            raise RuntimeError(trial.stderr or trial.stdout)
        print(f't={target} {trial.stdout.strip()}')
    print(f'diagnostic_wall_seconds={time.monotonic()-start:.2f}')


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--target',type=F,default=F(193,500))
    parser.add_argument('--jobs',type=int,default=1,choices=range(1,4))
    parser.add_argument('--parts',type=int,default=128)
    parser.add_argument('--depth',type=int,default=48)
    parser.add_argument('--checks-only',action='store_true')
    parser.add_argument('--diagnostics',action='store_true')
    parser.add_argument('--uniform-386',action='store_true',
                        help='compile the frozen source of the complete 193/500 run')
    args=parser.parse_args()
    if not F(3,8)<=args.target<1 or not 1<=args.parts<=SCALE or not 0<=args.depth<=90:
        parser.error('invalid target, partition count or depth')
    if args.target.denominator>2**31-1:
        parser.error('target denominator exceeds the C++ integer input range')
    if args.uniform_386 and (args.target!=F(193,500) or args.diagnostics):
        parser.error('--uniform-386 reproduces the 193/500 endpoint; use the main verifier for diagnostics')
    if not __debug__:
        parser.error('run Python without -O to retain the exact assertions')
    exact_pmd()
    check_weighted()
    print('EXACT PMD3 spectra=12 projected_cubic=passed hankel=passed weighted_trials=60 offdiagonal=passed',flush=True)
    if args.checks_only and not args.uniform_386:
        return
    env=dict(os.environ,OMP_NUM_THREADS='1')
    for switch in ('GAP2_POLISH','PMD3_LOCAL','PMD3_AUDIT','PMD3_CARTAN','PMD3_RECOVER','PMD3_PROBES','PMD3_QUICK32'):
        env.pop(switch,None)
    with tempfile.TemporaryDirectory(prefix='.build-', dir=ROOT) as directory:
        exe=Path(directory)/'check-gap3'
        source=ROOT/'check_gap3.cpp'
        if args.uniform_386:
            source=ROOT/'check_gap3_uniform.cpp'
            digest=hashlib.sha256(source.read_bytes()).hexdigest()
            if digest!='5f6b1b58652b4c23d38b96c0ad760b6297dacc92ed8e7b13c1c0dc2565abeeab':
                raise RuntimeError('unexpected frozen verifier source digest')
        subprocess.run(['c++','-std=c++17','-O3','-Wall','-Wextra',str(source),'-o',str(exe)],
                       check=True,env=dict(env,TMPDIR=directory))
        if args.uniform_386 and args.checks_only:
            cmd=[exe,'193','500','0','3',str(SCALE*127//128),str(SCALE),'44']
            result=subprocess.run(cmd,check=True,env=env,capture_output=True,text=True)
            if not result.stdout.startswith('COVERED cells=85 excluded=20 empty=23 depth=20 seconds='):
                raise RuntimeError('frozen partition counts changed')
            print('FROZEN head_partition_index=127',result.stdout.strip())
            return
        if args.diagnostics:
            diagnostics(exe,env)
            return
        base=[str(exe),str(args.target.numerator),str(args.target.denominator),'0','3']
        start=time.monotonic()
        pending = deque()
        results = []
        def collect():
            part, process = pending.popleft()
            stdout, stderr = process.communicate()
            match = re.fullmatch(r'COVERED cells=(\d+) excluded=(\d+) empty=(\d+) depth=(\d+) seconds=\S+\n', stdout)
            if process.returncode or not match:
                results.append((None, f'part={part} rc={process.returncode} {stderr.strip()} {stdout.strip()}'))
                return
            cells, hits, empty, depth = map(int, match.groups())
            assert cells == 2*(hits+empty)-1
            results.append(((cells,hits,empty,depth), ''))
            print(f'part={part} {stdout.strip()}', flush=True)
        with ExitStack() as stack:
            for i in range(args.parts):
                if len(pending) == args.jobs:
                    collect()
                cmd = base+[str(SCALE*i//args.parts),str(SCALE*(i+1)//args.parts),str(args.depth)]
                process = stack.enter_context(subprocess.Popen(cmd, stdout=subprocess.PIPE,
                                               stderr=subprocess.PIPE, text=True, env=env))
                pending.append((i,process))
            while pending:
                collect()
        failures=[error for row,error in results if row is None]
        for error in failures:
            print(error)
        rows=[row for row,_ in results if row is not None]
        status='INCOMPLETE' if failures else 'COVERED'
        print(f'{status} t={args.target} parts={len(rows)}/{args.parts} cells={sum(r[0] for r in rows)} '
              f'excluded={sum(r[1] for r in rows)} empty={sum(r[2] for r in rows)} '
              f'depth={max((r[3] for r in rows), default=0)} wall_seconds={time.monotonic()-start:.2f}')
        if failures:
            raise SystemExit(1)


if __name__=='__main__':
    main()
