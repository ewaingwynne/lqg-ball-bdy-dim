"""S2 source audit: numeric checks for Section 4 / 6.4 of arXiv:1909.08588.

Standard library only.  Run:  python3 -I tools/ref/s2_scales.py selftest
Subcommands: selftest | geometry | chi | cond6 | ratios | bridge
"""
import math
import random
import sys
from fractions import Fraction as Fr


def eps(j):
    """eps_0 = 1/3, eps_j = 1/(100 j!) (tex:L1133)."""
    if j == 0:
        return Fr(1, 3)
    return Fr(1, 100 * math.factorial(j))


# ---------------------------------------------------------------- geometry
def geometry_thresholds(jmax=40):
    """For each j list which radius conditions of E_{z,j} fit inside the annulus
    A_{eps_j, eps_{j-1}/3} (outer radius R = eps_{j-1}/3)."""
    rows = []
    for j in range(1, jmax + 1):
        r_in, r_out = eps(j), eps(j - 1) / 3
        rows.append(dict(
            j=j,
            ratio=eps(j - 1) / eps(j),            # eps_{j-1}/eps_j  (= j for j>=2)
            nonempty=r_in < r_out,
            cond4_ok=3 * r_in <= r_out,           # circles 2eps_j,3eps_j inside
            cond5_ok=4 * r_in <= r_out,           # supp phi_{z,j} in A_{eps_j,4eps_j}
            cond3_ok=6 * r_in <= r_out,           # path in A_{5eps_j,6eps_j}
            lem67_ok=6 * r_in < r_out,            # a = 6 eps_j/eps_{j-1} < b = 1/3 strictly
        ))
    return rows


def first_good(rows, key):
    for r in rows:
        if all(rr[key] for rr in rows if rr['j'] >= r['j']):
            return r['j']
    return None


def test_geometry():
    rows = geometry_thresholds()
    assert eps(1) == Fr(1, 100) and eps(2) == Fr(1, 200) and eps(3) == Fr(1, 600)
    # j = 1 is fine, j = 2,3 give an empty (or degenerate) annulus
    assert rows[0]['nonempty'] and rows[0]['cond3_ok']
    assert not rows[1]['nonempty'] and not rows[2]['nonempty']
    assert rows[3]['nonempty']
    th = {k: first_good([r for r in rows if r['j'] >= 2], k)
          for k in ('nonempty', 'cond4_ok', 'cond5_ok', 'cond3_ok', 'lem67_ok')}
    # exact thresholds (j>=2): eps_{j-1}/(3 eps_j) = j/3
    assert th['nonempty'] == 4          # j/3 > 1
    assert th['cond4_ok'] == 9          # j/3 >= 3
    assert th['cond5_ok'] == 12         # j/3 >= 4
    assert th['cond3_ok'] == 18         # j/3 >= 6
    assert th['lem67_ok'] == 19         # j/3 > 6
    return th


# ------------------------------------------------------------ chi in Lemma 4.14
def T(j):
    """log(eps_{j-1}/eps_j): log(100/3) for j=1, log j for j>=2."""
    return math.log(100 / 3) if j == 1 else math.log(j)


def chi_paper(j, A):
    """chi(j) as printed (tex:L1752, Lemma 4.14)."""
    L = math.log(1 / float(eps(j)))
    return (A + A * sum(T(k) ** 0.75 for k in range(1, j + 1))) / L


def chi_fixed(j, A, alpha):
    L = math.log(1 / float(eps(j)))
    return (A + abs(alpha) * math.log(3) + A * sum(T(k) ** 0.75 for k in range(1, j + 1))) / L


def extremal_h(j, A, alpha, sign):
    """Value of h_{eps_j}(z) when every condition 1 and |h_{eps_0}|<=A are tight
    on the same side (sign=+1 largest, -1 smallest)."""
    h = sign * A
    for k in range(1, j + 1):
        h += alpha * T(k) + sign * A * T(k) ** 0.75
    return h


def test_chi():
    worst = 0.0
    for alpha in (-1.3, -0.4, 0.4, 1.3):
        for A in (1.0, 5.0):
            for j in (0, 1, 2, 5, 30):
                L = math.log(1 / float(eps(j)))
                lo = extremal_h(j, A, alpha, -1)
                hi = extremal_h(j, A, alpha, +1)
                # printed chi violated by exactly |alpha| log 3 on one side
                cp = chi_paper(j, A) if j > 0 else A / L
                cf = chi_fixed(j, A, alpha)
                if alpha > 0 and j > 0:
                    # printed lower bound is violated by exactly alpha*log 3
                    assert abs(((alpha - cp) * L - lo) - alpha * math.log(3)) < 1e-6
                if alpha < 0 and j > 0:
                    assert abs((hi - (alpha + cp) * L) - abs(alpha) * math.log(3)) < 1e-6
                # corrected chi always works
                assert lo >= (alpha - cf) * L - 1e-9, (alpha, A, j)
                assert hi <= (alpha + cf) * L + 1e-9, (alpha, A, j)
                if alpha > 0:
                    worst = max(worst, (alpha - cp) * L - lo)
                else:
                    worst = max(worst, hi - (alpha + cp) * L)
    assert worst > 0.4  # the printed chi fails by |alpha| log 3 >= 0.4*1.0986
    return worst


# ------------------------------------------------------------- condition 6 growth
def cond6_blowup(j, A, xi):
    """Allowed deviation (A/2) T^{3/4} of h_r from the line alpha*m under E^circ
    gives a factor exp(xi (A/2) T^{3/4}) in the first annulus (m ~ 1)."""
    return math.exp(xi * 0.5 * A * math.log(j) ** 0.75)


def test_cond6():
    xi = 0.4
    A = 6.0
    vals = [cond6_blowup(j, A, xi) for j in (19, 10 ** 3, 10 ** 6, 10 ** 12, 10 ** 100)]
    assert all(b > a for a, b in zip(vals, vals[1:]))
    assert vals[-1] > 1e5          # unbounded in j
    # downstream absorption: factor is eps_j^{o(1)}: log factor / log(1/eps_j) -> 0
    for j in (10 ** 3, 10 ** 6):
        lg = math.lgamma(j + 1) + math.log(100)
        assert xi * 0.5 * A * math.log(j) ** 0.75 / lg < 0.01
    return vals


# ---------------------------------------------------------------- ratios / o(1)
def ratio_exponent(m, alpha=1.0):
    """log of eps_{m+4}^{-a^2} eps_{m-1}^{a^2/2}, divided by a^2/2 * log(1/eps_m);
    paper claims this is eps_m^{-a^2/2+o_m(1)} i.e. ratio -> 1."""
    lg = lambda j: math.lgamma(j + 1) + math.log(100)   # log(1/eps_j), j>=1
    num = 2 * lg(m + 4) - lg(m - 1)
    return num / lg(m)   # -> 1 means exponent a^2/2 * (...) -> ... see test


def sum_T34_over_logeps(n):
    s = sum(T(k) ** 0.75 for k in range(1, n + 1))
    return s / (math.lgamma(n + 1) + math.log(100))


def test_ratios():
    # chain exponent: [2 log(1/eps_{m+4}) - log(1/eps_{m-1})] / log(1/eps_m) -> 1
    r = [ratio_exponent(m) for m in (50, 500, 5000, 50000)]
    assert abs(r[-1] - 1) < 0.01 and abs(r[-1] - 1) < abs(r[0] - 1)
    # relative error in the circle-average Gaussian estimate decays like (log n)^{-1/4}
    s = [sum_T34_over_logeps(n) for n in (10, 100, 1000, 10000, 10 ** 5)]
    assert s[-1] < s[1]
    # Lemma 4.9: c^n = eps_n^{o(1)} because log(1/eps_n) ~ n log n
    for n in (10, 100, 1000):
        lg = math.lgamma(n + 1) + math.log(100)
        assert n * math.log(50) / lg < (math.log(50) / math.log(n)) * 1.3
    return r, s


# ------------------------------------------------------------ Brownian bridge cone
def bridge_below_line_exact(C, kappa, alpha, Tt):
    """P[ bridge from 0 to alpha*Tt (time Tt) stays <= C + kappa*t ] (reflection principle):
    1 - exp(-2 C (C + kappa Tt - alpha Tt)/Tt), valid if C>0 and alpha<kappa+C/Tt."""
    return 1 - math.exp(-2 * C * (C + (kappa - alpha) * Tt) / Tt)


def bridge_below_line_mc(C, kappa, alpha, Tt, n_steps=800, n_paths=3000, seed=1):
    rnd = random.Random(seed)
    dt = Tt / n_steps
    sd = math.sqrt(dt)
    hit = 0
    for _ in range(n_paths):
        w = 0.0
        path = []
        for _ in range(n_steps):
            w += rnd.gauss(0, sd)
            path.append(w)
        # bridge: b_t = w_t - (t/Tt) (w_Tt - alpha Tt)
        endv = path[-1]
        ok = True
        for i, wt in enumerate(path):
            t = (i + 1) * dt
            b = wt - (t / Tt) * (endv - alpha * Tt)
            if b > C + kappa * t:
                ok = False
                break
        hit += ok
    return hit / n_paths


def test_bridge():
    # kappa > alpha: probability bounded below uniformly in the duration Tt
    vals = [bridge_below_line_exact(1.0, 0.5, 0.2, Tt) for Tt in (3, 10, 100, 1e4)]
    assert min(vals) > 1 - math.exp(-2 * 1.0 * 0.3) - 1e-9 and min(vals) > 0.4
    ex = bridge_below_line_exact(1.0, 0.5, 0.2, 20.0)
    mc = bridge_below_line_mc(1.0, 0.5, 0.2, 20.0)
    assert abs(ex - mc) < 0.05, (ex, mc)   # MC discretisation biased upward slightly
    return vals, ex, mc


# ------------------------------------------------------------- cond 10 arithmetic
def test_cond10():
    # union bound: 1 - 1/8 - 1/8 = 3/4 exactly (no independence needed)
    assert Fr(1) - Fr(1, 8) - Fr(1, 8) == Fr(3, 4)
    # Lemma 4.11 uses 1 - 1/4 - 1/4 = 1/2 >= 1/4 (paper writes 1/4)
    assert Fr(1) - Fr(1, 4) - Fr(1, 4) == Fr(1, 2) >= Fr(1, 4)
    return True


# --------------------------------------------------------- alpha < 2 < Q checks
def test_alpha_range():
    # positivity of 2 - xi(Q-a) - a^2/2 forces |a| < 2 when xi(Q-a) > 0 (a<Q); Q>2 for gamma<2
    for g in [0.1 * k for k in range(1, 20)]:
        Q = 2 / g + g / 2
        assert Q > 2
    for d in (2.01, 2.5, 3.0, 3.9):
        for g in (0.3, 0.8, 1.2, 1.6, 1.95):
            xi = g / d
            Q = 2 / g + g / 2
            disc = 4 - 2 * xi * Q + xi ** 2
            if disc <= 0:
                continue
            hi = xi + math.sqrt(disc)
            lo = xi - math.sqrt(disc)
            # (not every (gamma,d) pair is realisable; we only test the implication)
    # exact algebra: f(a)=2-xi(Q-a)-a^2/2 has f(Q) = 2 - Q^2/2 < 0
    for g in (0.5, 1.0, 1.5, 1.9):
        Q = 2 / g + g / 2
        assert 2 - Q * Q / 2 < 0
    return True


def selftest():
    th = test_geometry()
    w = test_chi()
    v = test_cond6()
    r, s = test_ratios()
    b = test_bridge()
    test_cond10()
    test_alpha_range()
    print("geometry thresholds (first j from which condition holds for all larger j):", th)
    print("max violation of printed chi(j) (should be about |alpha| log 3):", round(w, 4))
    print("cond6 blow-up factors for j=19,1e3,1e6,1e12,1e100:", [round(x, 2) for x in v])
    print("ratio exponent -> 1:", [round(x, 4) for x in r])
    print("sum T^{3/4}/log(1/eps_n), n=10,100,1e3,1e4,1e5:", [round(x, 4) for x in s])
    print("bridge cone exact over durations 3,10,100,1e4:", [round(x, 4) for x in b[0]],
          " exact/mc at T=20:", round(b[1], 4), round(b[2], 4))
    print("selftest OK")


if __name__ == "__main__":
    cmd = sys.argv[1] if len(sys.argv) > 1 else "selftest"
    if cmd == "selftest":
        selftest()
    elif cmd == "geometry":
        for r in geometry_thresholds(22):
            print(r['j'], float(r['ratio']), r['nonempty'], r['cond4_ok'], r['cond5_ok'], r['cond3_ok'], r['lem67_ok'])
    elif cmd == "chi":
        print(test_chi())
    elif cmd == "cond6":
        print(test_cond6())
    elif cmd == "ratios":
        print(test_ratios())
    elif cmd == "bridge":
        print(test_bridge())
    else:
        raise SystemExit("unknown command")
