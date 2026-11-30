"""Offline reproduction of the pinching certificate. Python standard library only."""
from fractions import Fraction as F
from itertools import permutations, product
from pathlib import Path
import os
import subprocess
import tempfile


def check_contractions():
    # Rational unit spectrum and symmetric unit cubic with a nonzero D contraction.
    x = [F(1, 2), F(-1, 2), F(1, 2), F(-1, 2), F(0), F(0)]
    n = len(x)
    tau = F(1, n)
    p = sum(a**3 for a in x)
    phi = [a*a - p*a - tau for a in x]
    v = sum(a*a for a in phi)
    y = {}
    for i, value in enumerate([1, 1, 0, 0, -2, 0]):
        for key in set(permutations((i, i, 0))):
            y[key] = F(value, 4)
    assert sum(a*a for a in y.values()) == 1
    d = [sum(x[i]**2 * y.get((i, i, l), 0) for i in range(n)) for l in range(n)]
    assert d[0] == F(1, 8)
    k = F(7, 5)
    for l in range(n):
        row = [y.get((i, i, l), 0) for i in range(n)]
        for vector in [[1]*n, x, [a**3-k*p*a*a for a in x]]:
            assert sum(b*c for b, c in zip(row, vector)) == 0
        X = x[l]
        den = 1+2*tau+2*X*X
        V = v+2*phi[l]**2/den
        mass = sum((1 if i == l else 3)*b*b for i, b in enumerate(row))
        assert 3*d[l]**2 <= V*mass
        for shift in [F(-1), F(0), F(2, 5)]:
            znorm = sum((1 if i == l else 3)*(2*x[i]+X-shift)**2*b*b
                        for i, b in enumerate(row))
            residual = X+2*(k-1)*p-shift-4*X*phi[l]/den
            assert znorm*V >= 3*(4*(1+2*tau)*V/den+residual**2)*d[l]**2

    # Expand Sym^4 by all placements, independently of the closed Gram formulas.
    one = [1]*n
    j = sum((X*dl)**2 for X, dl in zip(x, d))
    rr = rt = tt = ry = ty = yy = F(0)
    perm = list(permutations(range(4)))
    for key in product(range(n), repeat=4):
        def diagonal_test(other):
            return sum(x[key[a]]*other[key[c]] for a,b,c,e in perm
                       if key[a] == key[b] and key[c] == key[e]) / F(24)
        r, t = diagonal_test(one), diagonal_test(phi)
        h = sum(y.get(tuple(key[i] for i in range(4) if i != l), 0)*x[key[l]]*d[key[l]]
                for l in range(4))/F(4)
        rr += r*r
        rt += r*t
        tt += t*t
        ry += r*h
        ty += t*h
        yy += h*h
    W = sum((a*b)**2 for a, b in zip(x, phi))
    assert (rr, rt, tt) == (F(n+4,6), 2*v/3, (v+4*W)/6)
    assert ry == 0 and ty == j/2 and yy <= j


def check_degree_two_matrix():
    x = [F(5,6), F(-1,2), F(-1,6), F(-1,6)]
    n = len(x)
    assert sum(x) == 0 and sum(b*b for b in x) == 1
    p,h,m5,m6 = [sum(v**j for v in x) for j in (3,4,5,6)]
    triangle = [
        [2*n*(n+2), 0, 2*n+4, 4, 4*p],
        [n+4, (n+4)*p, 4*p, 1+4*h],
        [(n+4)*h+1, 4*h, p+4*m5],
        [2+4*h, 2*p+4*m5],
        [h+p*p+4*m6],
    ]
    pairs = [(0,0),(0,1),(0,2),(1,1),(1,2)]
    perm = list(permutations(range(4)))
    rows = [[] for _ in pairs]
    for key in product(range(n), repeat=4):
        for row,(j,k) in zip(rows,pairs):
            value = sum(x[key[a]]**j*x[key[c]]**k for a,b,c,d in perm
                        if key[a] == key[b] and key[c] == key[d])
            row.append(value/F(24))
    for i,row in enumerate(rows):
        for j in range(i,len(rows)):
            assert 6*sum(a*b for a,b in zip(row,rows[j])) == triangle[i][j-i]


def check_expansion():
    # Nondegenerate values to check normalization, signs and trace-square expansion.
    t, tau, p, v, W = map(F, ["7/20", "1/9", "1/5", "1/7", "1/16"])
    a,b,c,d,j = map(F, ["1/3", "-1/11", "1/13", "1/15", "1/23"])
    k,L,alpha = map(F, ["7/5", "3/4", "19/5"])
    P = t*(2*t-1)+3*t*(a-2*b)-3*v/2-(3*t-3*t*t/2)*tau
    bound = (L*v-2*L*t*(a-p*c-tau)-L*L*(v+4*W)/6
             +6*tau*(t/2+2*L*v/3)**2/(1+4*tau)+(3+L)**2*j/4)
    lap = 2*a+b-2*k*p*c-3*k*d-v-tau+(k-1)*p*p
    beta, chi = 3+alpha/2, 6+2*L-3*alpha/2
    spectral = (alpha-(F(3,2)+L-L*L/6)/t)*v+2*L*L*W/(3*t)
    common = (2*t-1+alpha*(1-k)*p*p+spectral+(alpha-3-2*L)*tau
              +tau*(6*t*tau-4*L*v-8*(L*v)**2/(3*t))/(1+4*tau))
    rhs = common+chi*a+2*(alpha*k-L)*p*c-beta*(a+2*b)+3*alpha*k*d-(3+L)**2*j/(4*t)
    assert (P-bound)/t-alpha*lap == rhs

    N, Qc, h = F(-2,7), F(1,15), v+p*p+tau
    G = L*v+N*p
    extra = 2*L*N*Qc+N*N*(1+2*h)/3
    old_trace = 6*tau*(t/2+2*L*v/3)**2/(1+4*tau)
    new_trace = 6*tau*(t/2+2*G/3)**2/(1+4*tau)
    bound2 = bound-2*t*N*c-extra+new_trace-old_trace
    delta = extra/t-tau*N*p*(4+8*(2*L*v+N*p)/(3*t))/(1+4*tau)
    assert (P-bound2)/t-alpha*lap == rhs+2*N*c+delta

    # Repeated triple. Check the exact nonnegative secant slack discarded in the proof.
    m,w,X,u = F(4,5), F(3,5), F(-1,4), F(1,3)
    ssum = 2*u+X
    arow, crow, zrow = (2*u*u+X*X)/3, ssum/3, ssum**2/3
    lin = (alpha*k-L)*p+N
    for mix in [F(0), F(1,2), F(1)]:
        bb = beta-mix*chi/2
        center = (lin+chi*((1-mix)*(m-w)-mix*X)/2)/bb
        e = lambda value: (m-value)*(value+w)
        cost = bb*center**2/3+chi*((1-mix)*m*w+mix*X**2/2-(1-mix)*e(X)/3)
        diff = cost-bb*(ssum-center)**2/3-(chi*arow+2*lin*crow-beta*zrow)
        assert diff == chi*(1-mix)*2*e(u)/3


def check_gradient_projection():
    seed = [F(1,2), F(-1,2), F(1,2), F(-1,2), F(0), F(0)]
    direction = [1, -2, 3, -1, 2, -3]
    scale = 2*sum(a*b for a,b in zip(seed,direction))/sum(b*b for b in direction)
    x = [seed[i]-scale*direction[i] for i in (0,1,2,5,3,4)]
    k,tau = F(7,5),F(1,len(x))
    p,h,m5,m6 = [sum(a**j for a in x) for j in (3,4,5,6)]
    phi = [a*a-p*a-tau for a in x]
    v = h-p*p-tau
    g = [a**3-k*p*a*a-tau*(1-k)*p-(h-k*p*p)*a for a in x]
    norm = m6-2*k*p*m5+(k*p)**2*h-tau*((1-k)*p)**2-(h-k*p*p)**2
    cross = m5-p*(h+tau)-k*p*v
    assert norm == sum(b*b for b in g)
    assert cross == sum(b*c for b,c in zip(phi,g))
    # Four signed minors give a row annihilated by 1, x and the gradient.
    def minor(indices):
        a,b,c = indices
        return (x[b]-x[a])*(g[c]-g[a])-(x[c]-x[a])*(g[b]-g[a])
    q = [(-1)**i*minor([j for j in range(4) if j != i]) for i in range(4)]+[0,0]
    d = sum(a*b for a,b in zip(q,phi))
    assert d and sum(q) == sum(a*b for a,b in zip(q,x)) == sum(a*b for a,b in zip(q,g)) == 0
    for l,X in enumerate(x):
        den = 1+2*tau+2*X*X
        V = v+2*phi[l]**2/den
        B = norm+2*g[l]**2/den
        C = cross+2*phi[l]*g[l]/den
        N = sum((1 if i==l else 3)*b*b for i,b in enumerate(q))
        assert 3*d*d*B <= (V*B-C*C)*N


def check_cartan():
    # Cartan's n=3 minimal example: normalized spectrum (1/sqrt(2),0,-1/sqrt(2)).
    # Its symmetric cubic has mass one on the six permutations of the distinct triple.
    t,tau,a,b = F(1,2),F(1,3),F(1,3),F(-1,6)
    v = F(1,2)-tau
    P = t*(2*t-1)+3*t*(a-2*b)-3*v/2-(3*t-3*t*t/2)*tau
    assert 2*a+b-F(1,2) == 0
    rr,rt,tt = F(7,6),2*v/3,(v+4*v*v)/6
    r,z = -t/2,v/2-t*(a-tau)
    assert (tt*r*r-2*rt*r*z+rr*z*z)/(rr*tt-rt*rt) == P == F(3,8)


def main():
    check_contractions()
    check_degree_two_matrix()
    check_expansion()
    check_cartan()
    check_gradient_projection()
    print("Exact tensor contractions and scalar expansion passed.", flush=True)
    root = Path(__file__).resolve().parent
    env = dict(os.environ, OMP_NUM_THREADS="2")
    with tempfile.TemporaryDirectory(prefix=".gap-check-", dir=root) as directory:
        program = str(Path(directory)/"check-gap")
        subprocess.run(["c++", "-std=c++17", "-O3", "-Wall", "-Wextra",
                        str(root/"check_gap.cpp"), "-o", program], cwd=root, env=env, check=True)
        subprocess.run([program, "3", "8", "0", "3"], cwd=root, env=env, check=True)


if __name__ == "__main__":
    main()
