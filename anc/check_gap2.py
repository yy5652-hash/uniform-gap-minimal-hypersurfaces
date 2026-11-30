"""Offline PMD(2) checks and exhaustive interval driver (standard library only)."""
import argparse
from concurrent.futures import ThreadPoolExecutor
from fractions import Fraction as F
from itertools import combinations_with_replacement, permutations, product
from pathlib import Path
import os
import random
import re
import subprocess
import tempfile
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
        moments = [sum(v**j for v in x) for j in range(7)]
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
        pairs = [(0,0),(0,1),(0,2),(1,1),(1,2)]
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
    assert positive_offdiag and min(ranks)<5 and max(ranks)==5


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


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--target',type=F,default=F(77,200))
    parser.add_argument('--jobs',type=int,default=8,choices=range(1,13))
    parser.add_argument('--parts',type=int,default=128)
    parser.add_argument('--depth',type=int,default=48)
    parser.add_argument('--checks-only',action='store_true')
    args=parser.parse_args()
    if not F(3,8)<=args.target<1 or not 1<=args.parts<=SCALE or not 0<=args.depth<=90:
        parser.error('invalid target, partition count or depth')
    if not __debug__:
        parser.error('run Python without -O to retain the exact assertions')
    exact_pmd()
    check_weighted()
    print('EXACT PMD2 spectra=12 weighted_trials=60 offdiagonal=passed',flush=True)
    if args.checks_only:
        return
    env=dict(os.environ,OMP_NUM_THREADS='1')
    with tempfile.TemporaryDirectory(prefix='gap2-') as directory:
        exe=Path(directory)/'check-gap2'
        subprocess.run(['c++','-std=c++17','-O3','-Wall','-Wextra',str(ROOT/'check_gap2.cpp'),'-o',str(exe)],
                       check=True,env=env)
        base=[str(exe),str(args.target.numerator),str(args.target.denominator),'0','3']
        start=time.monotonic()
        def run(i):
            cmd=base+[str(SCALE*i//args.parts),str(SCALE*(i+1)//args.parts),str(args.depth)]
            result=subprocess.run(cmd,capture_output=True,text=True,env=env)
            match=re.fullmatch(r'COVERED cells=(\d+) excluded=(\d+) empty=(\d+) depth=(\d+) seconds=\S+\n',result.stdout)
            if result.returncode or not match:
                return None,f'part={i} rc={result.returncode} {result.stderr.strip()} {result.stdout.strip()}'
            cells,hits,empty,depth=map(int,match.groups())
            assert cells==2*(hits+empty)-1
            return (cells,hits,empty,depth),''
        with ThreadPoolExecutor(max_workers=args.jobs) as pool:
            results=list(pool.map(run,range(args.parts)))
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
