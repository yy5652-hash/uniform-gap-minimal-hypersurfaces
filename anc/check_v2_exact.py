"""Independent exact-arithmetic checks of the new v2 inequalities."""
from fractions import Fraction as F
from itertools import combinations, permutations, product
from math import prod
from random import Random

from check_gap3 import dot, solve_gram


def unit_spectrum(n, rng, reflect=True):
    x = [F(1, 2), F(1, 2), F(-1, 2), F(-1, 2)] + [F(0)] * (n - 4)
    if reflect:
        z = [rng.randrange(-5, 6) for _ in range(n - 1)]
        z.append(-sum(z))
        if dot(z, z):
            factor = 2 * dot(x, z) / dot(z, z)
            x = [a - factor * b for a, b in zip(x, z)]
    x.sort(key=abs, reverse=True)
    if x[0] < 0:
        x = [-a for a in x]
    assert sum(x) == 0 and dot(x, x) == 1
    return x


def ordered_row(a, b, slots):
    """Symmetrize over the six choices of slots for the two factors."""
    pairs = list(combinations(range(4), 2))
    return [
        sum(a[v[i]] * b[v[j]] for (i, k), (j, l) in zip(pairs, reversed(pairs))
            if v[i] == v[k] and v[j] == v[l]) / F(6)
        for v in slots
    ]


def row_null_vector(x, kp):
    out = []
    for a, b, c in combinations(range(4), 3):
        omitted = 6 - a - b - c
        u, v, w = x[a], x[b], x[c]
        p = lambda z: z**3 - kp * z*z
        minor = (v-u)*(p(w)-p(u)) - (w-u)*(p(v)-p(u))
        assert minor == (v-u)*(w-u)*(w-v)*(u+v+w-kp)
        out.append((omitted, (-1)**omitted * minor))
    return [v for _, v in sorted(out)]


def cubic_tensor(x, kp):
    n = len(x)
    row = row_null_vector(x, kp)
    row.extend([F(0)] * (n - 4))
    assert sum(row) == dot(x, row) == dot([a**3-kp*a*a for a in x], row) == 0
    y = dict.fromkeys(product(range(n), repeat=3), F(0))
    for i, a in enumerate(row):
        for key in set(permutations((i, i, 0))):
            y[key] = a
    for tri, coeff in [((0, 2, 3), 1), ((1, 2, 3), -2)]:
        for key in permutations(tri):
            y[key] = F(coeff)
    return y


def check_tensor_metric(x, q, y, L, Z, H, tau, t_lower):
    n = len(x)
    norm = dot(y.values(), y.values())
    metric = [[sum(y[a,b,i] * y[a,b,j] for a,b in product(range(n), repeat=2))/norm
               for j in range(n)] for i in range(n)]
    caps = [max(F(2, 3), 1/(1+2*(tau+a*a))) for a in x]
    assert all(metric[i][i] <= cap for i, cap in enumerate(caps))
    labels = range(n)
    for e in ([F(i-2, 5) for i in labels], [F(i == 0) for i in labels]):
        direct = sum(sum(e[v[i]] * y[tuple(v[j] for j in range(4) if i != j)]
                         for i in range(4))**2 / 16 for v in product(labels, repeat=4)) / norm
        ge = dot(e, [dot(row, e) for row in metric])
        assert direct == (dot(e, e) + 3*ge)/4
        assert ge <= F(n, n+2)*dot(e, e)
    phi = [a*a-dot(x, [z*z for z in x])*a-tau for a in x]
    for l, X in enumerate(x):
        values = [y[i,i,l] for i in labels]
        mass = sum((1 if i == l else 3)*a*a for i, a in enumerate(values))
        d, eq = dot([z*z for z in x], values), dot(q, values)
        V = dot(phi, phi) + 2*phi[l]**2/(1+2*(tau+X*X))
        assert 3*d*d <= V*mass
        assert 3*eq*eq <= (dot(q, q)+2*q[l]*q[l])*mass
        A, B = (3+L)*X+Z, H*X
        cross_loss = (A*B)**2 * V * (dot(q, q)+2*q[l]*q[l])*mass**2/(36*t_lower*t_lower)
        for t in (t_lower, F(2, 5), F(167, 400)):
            loss = max(F(0), ((A*d)**2-(A*d+B*eq)**2)/(4*t))
            assert loss**2 <= cross_loss
    return [metric[i][i] for i in labels]


def check_witness(x):
    n = len(x)
    tau, k = F(1, n), F(7, 5)
    moments = [sum(a**j for a in x) for j in range(11)]
    p, h = moments[3:5]
    phi = [a*a-p*a-tau for a in x]
    g = [a**3-k*p*a*a-(h-k*p*p)*a-tau*(1-k)*p for a in x]
    q = [a*a*(a-x[0])*(a-x[1]) for a in x]
    L, N, Z, K, H = map(F, ('5/4', '-2/5', '1/8', '-5/8', '3/4'))
    y = cubic_tensor(x, k*p)
    lower, upper = F(3, 8), F(167, 400)
    diag_g = check_tensor_metric(x, q, y, L, Z, H, tau, lower)

    slots = list(product(range(n), repeat=4))
    ones = [F(1)]*n
    pairs = [(0,j) for j in range(5)] + [(1,j) for j in range(1,5)]
    powers = [[a**j for a in x] for j in range(5)]
    rows = [ordered_row(powers[i], powers[j], slots) for i,j in pairs]
    gram = [[dot(a, b) for b in rows] for a in rows]
    for i, (a, b) in enumerate(pairs):
        for j, (c, d) in enumerate(pairs):
            assert 6*gram[i][j] == (moments[a+c]*moments[b+d]
                                    + moments[a+d]*moments[b+c] + 4*moments[a+b+c+d])
    assert solve_gram(gram, [dot(a, rows[-1]) for a in rows])[1] > 0

    test_pairs = [(x,phi), (x,x), (ones,phi), (x,g), (x,q),
                  (x,ones), (ones,ones), (ones,g)]
    test_rows = [ordered_row(a, b, slots) for a,b in test_pairs]
    cross = [[dot(a, b) for b in test_rows] for a in test_rows]
    q_stats = [dot(q, powers[j]) for j in range(3)]
    tail = x[2:]
    tail_power = [sum(a**j for a in tail) for j in range(11)]
    m, b = x[:2]
    q_moments = [tail_power[j+4]-(m+b)*tail_power[j+3]+m*b*tail_power[j+2]
                 for j in range(7)]
    assert q_moments == [dot(q,[a**j for a in x]) for j in range(7)]
    q0, q1, q2, q3, q4, q5, q6 = q_moments
    qq = q4-(m+b)*q3+m*b*q2
    xqq = q6-(m+b)*q5+m*b*q4
    a_g, b_g = h-k*p*p, tau*(1-k)*p
    assert qq == dot(q,q)
    assert xqq == dot(q,[a*a*z for a,z in zip(x,q)])
    assert 6*cross[4][4] == qq+q1*q1+4*xqq
    assert 6*cross[4][0] == q2-p*q1-tau*q0+4*(q4-p*q3-tau*q2)
    assert 6*cross[4][1] == 2*q1+4*q3
    assert 6*cross[4][2] == 4*(q3-p*q2-tau*q1)
    assert 6*cross[4][3] == q3-k*p*q2-a_g*q1-b_g*q0+4*(q5-k*p*q4-a_g*q3-b_g*q2)
    assert 6*cross[4][5] == q0+4*q2
    assert 6*cross[4][6] == 4*q1
    assert 6*cross[4][7] == 4*(q4-k*p*q3-a_g*q2-b_g*q1)
    assert all(cross[i][j] == 0 for i,j in combinations(range(5,8), 2))
    e_trial = [F(i-1, 3) for i in range(n)]
    y_sym = [sum(e_trial[v[i]]*y[tuple(v[j] for j in range(4) if i != j)]
                 for i in range(4))/4 for v in slots]
    d_trace = [sum(a*a*y[i,i,l] for i,a in enumerate(x)) for l in range(n)]
    q_trace = [sum(a*y[i,i,l] for i,a in enumerate(q)) for l in range(n)]
    assert dot(test_rows[0],y_sym) == sum(a*d*e for a,d,e in zip(x,d_trace,e_trial))/2
    assert dot(test_rows[2],y_sym) == dot(d_trace,e_trial)/2
    assert dot(test_rows[4],y_sym) == sum(a*d*e for a,d,e in zip(x,q_trace,e_trial))/2
    assert all(dot(test_rows[j],y_sym) == 0 for j in (1,3,5,6,7))
    plus, minus = max(F(0),*tail), max(F(0),*(-a for a in tail))
    for coefficient in (K, -K):
        edge = plus if (coefficient > 0) == (b >= 0) else -minus
        for a, g_a in zip(x,g):
            remainder = 2*coefficient*(a-m)*(a-b)*(a-edge)
            majorant = 2*coefficient*((m+b+edge-k*p)*a*a
                         -(m*b+(m+b)*edge+a_g)*a+m*b*edge-b_g)
            assert remainder <= 0 and 2*coefficient*g_a == majorant+remainder
    g2 = dot(phi,g)
    f0 = L*dot(phi,phi)+N*p
    r, e = H*cross[4][5], H*cross[4][6]
    coefficients = [L,N,Z,K,H,0,0,0]
    base = [L,N,Z,0,0,0,0,0]
    cubic_inverse = -K*g2 + 2*K*dot(base,cross[3]) + K*K*cross[3][3]
    cubic_inverse -= 8*tau*K*g2*(2*f0+K*g2)/(3*(1+4*tau))
    if cross[7][7]:
        cubic_inverse -= dot(coefficients,cross[7])**2/cross[7][7]
    quartic_inverse = -H*dot(phi,q) + 2*H*dot(coefficients[:4],cross[4][:4]) + H*H*cross[4][4]
    quartic_inverse -= tau*(8*(f0+K*g2)*r+6*r*r)/(1+4*tau)
    quartic_inverse -= tau*tau*(4*N*e+3*e*e)/(1+2*tau)
    constant = (-4*tau*K*g2/(1+4*tau) - H*tau*q_stats[0] - 6*tau*r/(1+4*tau)
                + 2*dot(diag_g, [K*a+H*b for a,b in zip(g,q)]))

    for t in (lower, F(2, 5), upper):
        trace0 = [-t*a/2 for a in x]
        trace1 = [(a+t*tau)/2-t*b for a,b in zip(phi,diag_g)]
        rhs = [dot(trace0 if a == ones else trace1, b) for a,b in test_pairs]

        def optimized(c, use_g):
            value = 2*dot(c,rhs) - dot(c,[dot(a,c) for a in cross])
            for j in range(5,8 if use_g else 7):
                if cross[j][j]:
                    value += (rhs[j]-dot(c,cross[j]))**2/cross[j][j]
            return value

        exact = (optimized(base, False)-optimized(coefficients, True))/t
        assert exact == constant+(cubic_inverse+quartic_inverse)/t
        assert exact <= (constant+(cubic_inverse+quartic_inverse)/upper
                         +(max(0,cubic_inverse)+max(0,quartic_inverse))*(1/lower-1/upper))


def check_moments(x):
    for removed in range(1, min(4, len(x))):
        tail = x[removed:]
        count = len(tail)
        power = [sum(a**j for a in tail) for j in range(11)]
        tau = F(1, len(x))
        center = sum(tail)/count
        centered = [a-center for a in tail]
        B, C = [sum(a**j for a in centered) for j in (3, 4)]
        V = dot(centered, centered)
        assert B == power[3]-center*(3*V+count*center*center)
        assert C == power[4]-4*center*B-center*center*(6*V+count*center*center)
        if count >= 2:
            assert B*B*count*(count-1) <= (count-2)**2*V**3
            assert C*V >= V**3/count+B*B
            assert C <= F(count-1,count)*V*V
        if count in (2,3):
            assert C == V*V/2
        for i,j in product(range(1,4), repeat=2):
            cols = [[a**d-power[d]/count for a in tail] for d in (i,j)]
            assert count*tau*dot(*cols) == (1-removed*tau)*power[i+j]-tau*power[i]*power[j]
        A, B, C, s5, s6 = power[2:7]
        assert (A*s5-B*C)**2 <= (A*C-B*B)*(A*s6-C*C)
        left, right = max(0, -min(tail)), max(0, max(tail))
        for r in (0,2,4):
            weight = [a**r*(a+left)*(right-a) for a in tail]
            def moment(j):
                return left*right*power[r+j]+(right-left)*power[r+j+1]-power[r+j+2]
            u, v, w = [moment(j) for j in range(3)]
            assert [u,v,w] == [dot(weight,[a**j for a in tail]) for j in range(3)]
            assert u*w >= v*v
        if count >= 2:
            for r in range(1,min(3,count-1)+1):
                u, v = sum(tail[:r]), dot(tail[:r],tail[:r])
                assert v <= (right-left)*u+r*left*right
                assert (count-r)*(A-v) >= (power[1]-u)**2


def check_weighted_and_cofactors(x):
    kp = F(7,5)*sum(a**3 for a in x)
    row = row_null_vector(x,kp) + [F(0)]*(len(x)-4)
    d = dot([a*a for a in x],row)
    assert abs(d) == abs(prod(x[j]-x[i] for i,j in combinations(range(4),2)))
    assert sum(row) == dot(x,row) == dot([a**3-kp*a*a for a in x],row) == 0
    for l, X in enumerate(x):
        M = [1 if i == l else 3 for i in range(len(x))]
        D = [1 + a*a + (2*a+X)**2 for a in x]
        for poly in ([a*(a+F(2,3)*(a*a-kp*a)-F(1,7)) for a in x],
                     [a*a+F(1,9)-a/3+F(5,7)*(a**3-kp*a*a) for a in x]):
            assert dot(poly,row) == d
            cost = sum(3*a*a/(m*v) for a,m,v in zip(poly,M,D))
            assert 3*d*d <= cost*sum(m*v*a*a for m,v,a in zip(M,D,row))


def main():
    if not __debug__:
        raise SystemExit("Run without -O so the exact assertions remain enabled.")
    rng = Random(307233)
    spectra = [unit_spectrum(n, rng, j != 0) for n in range(4, 13) for j in range(4)]
    for x in spectra:
        check_moments(x)
        check_weighted_and_cofactors(x)
    for x in spectra[:8]:
        check_witness(x)
    # Nonzero gradients in dimension three on a trace-zero test triple.
    x = [F(2,7), F(1,7), F(-3,7)]
    kp = F(7,5)*sum(a**3 for a in x)
    null = [x[(i+1)%3]-x[(i+2)%3] for i in range(3)]
    d = dot([a*a for a in x],null)
    assert d and abs(d) == abs(prod(x[j]-x[i] for i,j in combinations(range(3),2)))
    assert dot([a**3-kp*a*a for a in x],null) == -kp*d != 0
    print("EXACT V2 projected PMD(4)/tensor norm/endpoint=8 moment/cofactor/weighted spectra=36 n=3 rank=passed")


if __name__ == "__main__":
    main()
