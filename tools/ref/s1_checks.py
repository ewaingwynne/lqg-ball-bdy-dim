"""Source-audit S1 numeric checks (stdlib only).  Run:  python3 -I tools/ref/s1_checks.py selftest

d_gamma is a FREE parameter d in (2, oo) (the true value is unknown except d_{sqrt(8/3)} = 4).
xi = gamma/d, Q = 2/gamma + gamma/2.  Every check prints a one-line verdict; selftest raises on failure.
"""
import math, random, sys
from fractions import Fraction

def par(g, d):
    return g / d, 2 / g + g / 2

def e_eu(a, g, d):          # Euclidean formula 2 - xi(Q-a) - a^2/2
    xi, Q = par(g, d); return 2 - xi * (Q - a) - a * a / 2

def q_qu(a, g, d):          # quantum formula (2-a^2/2)/(xi(Q-a)) - 1   (a != Q)
    xi, Q = par(g, d); return (2 - a * a / 2) / (xi * (Q - a)) - 1

def ends(g, d):
    xi, Q = par(g, d); r = 4 - 2 * xi * Q + xi * xi
    return (xi - math.sqrt(r), xi + math.sqrt(r), r)

def grid(n_g=60, n_d=60, dmax=40.0):
    for i in range(1, n_g):
        g = 2.0 * i / n_g
        for j in range(n_d):
            d = 2.0 + 1e-3 + (dmax - 2.0) * (j / (n_d - 1)) ** 2
            yield g, d

def chk_sqrt83():
    # gamma^2 = 8/3, d = 4 exactly: xi^2 = g^2/d^2 = 1/6 ; xi*Q = (2 + g^2/2)/d = 5/6
    g2 = Fraction(8, 3); d = 4
    xi2 = g2 / d**2; xiQ = (2 + g2 / 2) / d
    assert xi2 == Fraction(1, 6) and xiQ == Fraction(5, 6)
    assert 2 - xiQ + xi2 / 2 == Fraction(5, 4)
    g = math.sqrt(8 / 3); xi, Q = par(g, 4)
    assert abs(xi - 1 / math.sqrt(6)) < 1e-12 and abs(Q - 5 / math.sqrt(6)) < 1e-12
    # Q = 5/sqrt6 <=> gamma = sqrt(8/3) given xi = 1/sqrt6: d = gamma*sqrt6 = 4 iff gamma^2 = 8/3
    lo, hi, r = ends(g, 4)
    # figure-1 caption interval 1/sqrt6 -/+ sqrt(5/2): r = 4 - 2*(5/6) + 1/6 = 5/2
    assert abs(r - 2.5) < 1e-12
    assert abs(q_qu(g, g, 4) - 3) < 1e-12           # d - 1 = 3
    return "sqrt(8/3), d=4: xi=1/sqrt6, Q=5/sqrt6, e(xi)=5/4, q(gamma)=3, radicand=5/2 (OK)"

def chk_interval():
    worst = []
    for g, d in grid():
        xi, Q = par(g, d); lo, hi, r = ends(g, d)
        if not r > 0: raise AssertionError(("radicand", g, d))
        # closed interval inside (2 xi - 2, 2) subset (-2, 2)
        assert lo > 2 * xi - 2 - 1e-12 and lo > -2 and hi < 2, (g, d, lo, hi)
        assert lo < xi < hi and lo < g < hi
        worst.append(2 - hi)
        # e > 0 exactly on the open interval, e = 0 at endpoints
        assert abs(e_eu(lo, g, d)) < 1e-9 and abs(e_eu(hi, g, d)) < 1e-9
        assert abs(q_qu(lo, g, d)) < 1e-9 and abs(q_qu(hi, g, d)) < 1e-9
        for k in range(1, 40):
            a = lo + (hi - lo) * k / 40
            assert e_eu(a, g, d) > 0 and q_qu(a, g, d) > 0
    return "radicand>0, [a-,a+] subset (2xi-2,2) subset (-2,2), xi and gamma inside, e=q=0 at endpoints (min gap 2-a+ = %.3g)" % min(worst)

def chk_maximizers():
    for g, d in grid():
        xi, Q = par(g, d); lo, hi, _ = ends(g, d)
        vals = [lo + (hi - lo) * k / 400 for k in range(401)]
        me = max(e_eu(a, g, d) for a in vals); mq = max(q_qu(a, g, d) for a in vals)
        assert me <= e_eu(xi, g, d) + 1e-9 and abs(e_eu(xi, g, d) - (2 - xi * Q + xi * xi / 2)) < 1e-12
        assert mq <= d - 1 + 1e-9 and abs(q_qu(g, g, d) - (d - 1)) < 1e-9
        # alpha = gamma is the critical point alpha^2/2 - alpha Q + 2 = 0 (smaller root)
        assert abs(g * g / 2 - g * Q + 2) < 1e-9
        # e = xi (Q-a) q identity
        a = 0.5 * (lo + hi); assert abs(e_eu(a, g, d) - xi * (Q - a) * q_qu(a, g, d)) < 1e-9
        assert e_eu(xi, g, d) < 2 and 0 < xi * Q < 2        # needs d > 1 + g^2/4 (true for d>2, g<2)
    return "max_a e = e(xi) = 2 - xi Q + xi^2/2 ; max_a q = q(gamma) = d-1 ; identity e = xi(Q-a) q (OK)"

def chk_quantum_positivity_beyond_Q():
    # remark after Thm 1.2: interval = set where RHS of (1.11) positive.  False for the quantum formula when a > Q.
    bad = 0; ex = None
    for g, d in grid(20, 20):
        xi, Q = par(g, d); lo, hi, _ = ends(g, d)
        a = Q + 1.0
        assert not (lo < a < hi)
        if q_qu(a, g, d) > 0:
            bad += 1; ex = ex or (g, d, a, q_qu(a, g, d))
    assert bad > 0
    return "quantum formula positive at a=Q+1 (outside interval) for %d grid cases, e.g. (gamma,d,a,q)=%s" % (bad, tuple(round(x, 4) for x in ex))

def chk_exponent_min_not_max():
    # (2.26)/(2.27): the paper says 'maximum over [-2,2] of xi(Q-a)+a^2/2 is attained at a=xi'.  It is the MINIMUM (convex).
    for g, d in grid(30, 30):
        xi, Q = par(g, d)
        f = lambda a: xi * (Q - a) + a * a / 2
        assert abs(f(xi) - (xi * Q - xi * xi / 2)) < 1e-12
        assert f(-2) > f(xi) and f(2) >= f(xi)
        for p in [0, 0.5, 1, d - 1, 2 / xi - 1]:
            h = lambda a: xi * (Q - a) * (p + 1) + a * a / 2
            a0 = (p + 1) * xi
            assert -2 <= a0 <= 2 + 1e-9           # iff p <= 2d/gamma - 1
            assert abs(h(a0) - ((p + 1) * xi * Q - (p + 1) ** 2 * xi * xi / 2)) < 1e-9
            assert h(-2) > h(a0) - 1e-12
        a0 = (2 / xi - 1 + 0.1 + 1) * xi        # p slightly above 2d/gamma - 1 leaves [-2,2]
        assert a0 > 2
    return "xi(Q-a)+a^2/2 is convex: a=xi is the MINIMUM (worst case for the probability bound), value at -2 is larger; range p<=2d/gamma-1 <=> (p+1)xi<=2 (OK)"

def chk_quantum_cover():
    for g, d in grid(40, 40):
        xi, Q = par(g, d)
        H = lambda p: xi * Q * (p + 1) - (p + 1) ** 2 * xi * xi / 2 - 2
        assert abs(H(d - 1)) < 1e-9                      # zero at p = d-1 (identity, independent of d)
        pm = Q / xi - 1
        assert abs(H(pm) - (Q * Q / 2 - 2)) < 1e-9 and Q * Q / 2 - 2 > 0 and pm > d - 1
        assert 2 / xi - 1 > d - 1                        # admissible moment range reaches d-1 (gamma<2)
        assert 2 / xi < Q / xi                            # so the admissible p-range ends before the vertex
        top = min(pm, 2 / xi - 1)
        for k in range(1, 20):
            p = d - 1 + (top - (d - 1)) * k / 20
            assert H(p) > 0
        assert abs(pm - ((2 / g ** 2 + 0.5) * d - 1)) < 1e-9
    return "H(p)=xi Q(p+1)-(p+1)^2 xi^2/2-2: H(d-1)=0, vertex p=Q/xi-1 value Q^2/2-2>0, admissible p in (d-1, 2d/gamma-1] has H>0 (OK)"

def chk_lemma23():
    for g, d in grid(30, 30):
        xi, Q = par(g, d)
        for a in [0, 0.3, 1, 2]:
            p = a / xi
            assert p < 4 * d / g ** 2 - 1e-12
            best = max(q * xi * a - xi * xi * q * q / 2 for q in [a / xi * (1 + t / 100.0) for t in range(-50, 51)])
            assert abs(best - a * a / 2) < 1e-9 + 1e-12
        # moment range reaches p = alpha/xi up to alpha = 2 with room (needed for alpha = 2 - zeta/xi etc)
        assert 2 / xi < 4 * d / g ** 2
    return "Lemma 2.3: p=alpha/xi < 4d/gamma^2 for alpha<=2 (iff gamma<2); max_p (p xi a - xi^2 p^2/2) = a^2/2 at p=a/xi (OK)"

def chk_discretization():
    rnd = random.Random(1)
    for g, d in grid(15, 15):
        xi, Q = par(g, d)
        for zeta in [0.5, 0.1, 0.01]:
            n = math.ceil(4 * xi / zeta)                    # mesh 4/n <= zeta/xi
            al = [-2 + 4 * j / n for j in range(n + 1)]
            assert max(al[j + 1] - al[j] for j in range(n)) <= zeta / xi + 1e-12
            for _ in range(200):
                e = rnd.uniform(xi * (Q - 2) - zeta, xi * (Q + 2) + zeta)   # exponent range given by H^eps
                assert any(abs(e - xi * (Q - a)) <= zeta + 1e-12 for a in al)
    # the paper's phrase 'cover [-2-zeta, 2+zeta]' is in the wrong variable: it is the exponent range that is covered
    g, d = 1.2, 5.0; xi, Q = par(g, d); zeta = 0.1
    centers = [xi * (Q - a) for a in (-2, 2)]
    assert -2 - zeta < min(c - zeta for c in centers)
    return "grid of mesh <= zeta/xi: exponent range [xi(Q-2)-zeta, xi(Q+2)+zeta] is covered; the printed target [-2-zeta,2+zeta] is a variable slip (OK)"

def chk_rates_uniform():
    # Prop 2.2: o_zeta(1) depends only on gamma.  Shift of alpha^2/2 under alpha -> alpha +- zeta/xi is uniform on |alpha|<=2.
    for g, d in grid(15, 15):
        xi, Q = par(g, d)
        for zeta in [0.2, 0.05]:
            sh = max(abs((a + s * zeta / xi) ** 2 / 2 - a * a / 2) for a in [-2 + 4 * k / 200 for k in range(201)] for s in (-1, 1))
            assert sh <= 2 * zeta / xi + zeta ** 2 / (2 * xi ** 2) + 1e-12
    return "alpha^2/2 shift under alpha -> alpha +- zeta/xi bounded by 2 zeta/xi + zeta^2/(2 xi^2), uniform in alpha (Prop 2.2 uniformity OK; Thm 2.9 hyp. (1) only gives alpha-dependent rates)"

def chk_holder_range():
    for g, d in grid(30, 30):
        xi, Q = par(g, d)
        assert Q > 2 and xi * (Q - 2) > 0
        lo, hi, _ = ends(g, d)
        # a.s. local Holder bounds give exponent in [xi(Q-2), xi(Q+2)], i.e. alpha in [-2,2]; interval inside
        assert -2 < lo and hi < 2
    return "Q>2, xi(Q-2)>0; T^alpha-hat empty for |alpha|>2 by Holder; interval inside (-2,2) (OK)"

def chk_lemma28_exponent():
    # Lemma 2.8 divides by xi(Q-a) - zeta, needs >0: a <= 2 and zeta < xi(Q-2)
    for g, d in grid(30, 30):
        xi, Q = par(g, d); assert xi * (Q - 2) > 0
    return "Lemma 2.8: xi(Q-a)-zeta>0 for a<=2, zeta<xi(Q-2) (OK); the proof itself is deterministic (no probability) once X^a(delta) is intersected with T-hat^a"

def chk_d_gt_one():
    # e(xi) = 2 - xi Q + xi^2/2 = (d-1)(2d - gamma^2/2)/d^2 : positive iff d > 1 (d>2 is DG's theorem; base has only 1 <= d, conditional)
    for g, d in grid(40, 40):
        xi, Q = par(g, d)
        assert abs(e_eu(xi, g, d) - (d - 1) * (2 * d - g * g / 2) / d ** 2) < 1e-9
        assert 2 * d - g * g / 2 > 0
    g = 1.3
    xi, Q = par(g, 1.0); assert abs(e_eu(xi, g, 1.0)) < 1e-12      # d = 1: e(xi) = 0, interval degenerates
    xi, Q = par(g, 0.9); assert e_eu(xi, g, 0.9) < 0                # d < 1: interval empty
    return "e(xi) = (d-1)(2d-gamma^2/2)/d^2: interval nonempty iff d_gamma > 1; e(xi)>1 (GM's xiQ-1-xi^2/2<0) is stronger and not used in S1 (OK)"

CHECKS = [chk_d_gt_one, chk_sqrt83, chk_interval, chk_maximizers, chk_quantum_positivity_beyond_Q, chk_exponent_min_not_max,
          chk_quantum_cover, chk_lemma23, chk_discretization, chk_rates_uniform, chk_holder_range, chk_lemma28_exponent]

def selftest():
    for c in CHECKS:
        print("PASS %-36s %s" % (c.__name__, c()))
    print("ALL %d CHECKS PASSED" % len(CHECKS))

if __name__ == "__main__":
    if len(sys.argv) > 1 and sys.argv[1] == "selftest":
        selftest()
    else:
        print(__doc__)
