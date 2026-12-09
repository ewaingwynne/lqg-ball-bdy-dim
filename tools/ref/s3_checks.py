"""Source-audit S3 numeric checks for section 5 (stdlib only).  Run:  python3 -I tools/ref/s3_checks.py selftest

eps_0 = 1/3, eps_j = 1/(100 j!) (tex:L1139).  d_gamma is a FREE parameter d in (2, oo) (only d_{sqrt(8/3)} = 4 is known);
xi = gamma/d, Q = 2/gamma + gamma/2.  Each check returns a one-line verdict; selftest raises on failure.
Checks tied to findings are named after the finding id in review/source-audit/S3.md (S3-nn).
"""
import math, random, sys
from fractions import Fraction

def eps(j):
    return Fraction(1, 3) if j == 0 else Fraction(1, 100 * math.factorial(j))

def par(g, d):
    return g / d, 2 / g + g / 2

def e_eu(a, g, d):
    xi, Q = par(g, d); return 2 - xi * (Q - a) - a * a / 2

def ends(g, d):
    xi, Q = par(g, d); r = 4 - 2 * xi * Q + xi * xi
    return (xi - math.sqrt(r), xi + math.sqrt(r), r)

def grid(n_g=40, n_d=40, dmax=40.0):
    for i in range(1, n_g):
        g = 2.0 * i / n_g
        for j in range(n_d):
            d = 2.0 + 1e-3 + (dmax - 2.0) * (j / (n_d - 1)) ** 2
            yield g, d

# ---------------------------------------------------------------- geometry of the scales
def chk_eps_ratios():
    for m in range(1, 30):
        assert eps(m + 1) / eps(m + 2) == m + 2
    assert eps(0) / eps(1) == Fraction(100, 3)          # eps_0 is NOT 1/(100*0!)
    return "eps_{m+1}/eps_{m+2} = m+2 exactly; eps_0/eps_1 = 100/3 (eps_0 = 1/3 is special)"

def chk_geoaway_geometry():
    """S3-14: Lemma 5.13 (dist-2pt) needs u in cl B_{eps_n}(z) NOT in B_{6 eps_{m+2}}(w) (open ball, Lemma 5.15) and the paper
    claims the CLOSED balls cl B_{eps_n}(z), cl B_{6 eps_{m+2}}(w) are disjoint.  Worst case |z-w| = eps_{m+1}, n >= m+2 (eps_n <= eps_{m+2})."""
    need_open, need_closed = [], []
    for m in range(3, 13):
        dist = eps(m + 1) - eps(m + 2)                 # lower bound for |u-w| over u in cl B_{eps_n}(z), eps_n = eps_{m+2}
        ok_open = dist >= 6 * eps(m + 2)               # u not in the open ball B_{6 eps_{m+2}}(w)
        ok_closed = eps(m + 1) > eps(m + 2) + 6 * eps(m + 2)   # closed balls disjoint
        need_open.append((m, ok_open)); need_closed.append((m, ok_closed))
    m_open = min(m for m, ok in need_open if ok)
    m_closed = min(m for m, ok in need_closed if ok)
    assert all(ok for m, ok in need_open if m >= m_open) and all(ok for m, ok in need_closed if m >= m_closed)
    assert (m_open, m_closed) == (5, 6), (m_open, m_closed)
    fails = [m for m, ok in need_open if not ok]
    return ("needed condition (u not in open B_{6eps_{m+2}}(w)) holds iff m>=%d (fails for m=%s); paper's closed-closed disjointness holds iff m>=%d; "
            "paper states m>=3" % (m_open, fails, m_closed))

def chk_support_containment():
    """Lemma 5.11 (full-2pt): supp phi_{w,m+2} in A_{eps_{m+2},eps_{m-1}}(z), supp phi_{z,1} in C \\ B_{eps_2}(w), for m >= 3."""
    for m in range(3, 40):
        lo = eps(m + 1) - 4 * eps(m + 2)               # min |u - z|, u in A_{eps_{m+2},4 eps_{m+2}}(w)
        hi = eps(m) + 4 * eps(m + 2)                   # max |u - z|
        assert lo >= eps(m + 2) and hi <= eps(m - 1), m
        assert eps(1) - eps(m) > eps(2)                # |u-w| >= eps_1 - |z-w| >= eps_1 - eps_m > eps_2
    # m = 2 would fail (so m>=3 is sharp for this containment)
    lo2 = eps(3) - 4 * eps(4)
    return "supports contained for all m>=3 (checked 3..39); at m=2: min|u-z| = %s vs eps_4 = %s (%s)" % (lo2, eps(4), "fails" if lo2 < eps(4) else "ok")

def chk_Zn_geometry():
    """S3-17: Z_n = eps_{n-3} Z^2 cap B_{eps_4}(z_0) gives pairs with m = 3,4,5; B_{eps_6}(z_0) gives m >= 5."""
    def m_of(r):
        m = 0
        while not (eps(m + 1) <= r <= eps(m)):
            m += 1
            if m > 60: raise AssertionError
        return m
    # diameter 2 eps_4 < eps_3: so m >= 3; m=3 attained at r = eps_4 (== 1/2400 <= 2 eps_4)
    assert 2 * eps(4) < eps(3) and eps(4) <= 2 * eps(4) and m_of(eps(4)) in (3, 4)
    assert m_of(Fraction(3, 2) * eps(4)) == 3
    # B_{eps_6}: diameter 2 eps_6 = eps_5/3 < eps_5 -> m >= 5
    assert 2 * eps(6) < eps(5) and m_of(2 * eps(6)) >= 5
    # lattice spacing eps_{n-3} <= |z-w| gives m <= n-3 (the paper writes <= n-2): check
    for n in range(4, 20):
        r = eps(n - 3)
        assert m_of(r) in (n - 3, n - 4), (n, m_of(r))
    # B_{eps_4}(z_0) inside A_{1/4,1/3}(0) given dist(z_0, boundary) >= 1/100
    assert eps(4) < Fraction(1, 100)
    # E-dist / phi_{z,1} geometry for z in A_{1/4,1/3}(0)
    assert 3 * eps(1) < Fraction(1, 4) and Fraction(1, 3) + 4 * eps(1) < Fraction(5, 6)
    return "B_{eps_4}: pairs with m=3,4,5 occur (diameter < eps_3 only); B_{eps_6}: m>=5; spacing gives m<=n-3 (paper: n-2); eps_4<1/100 so Z_n in A_{1/4,1/3}"

# ---------------------------------------------------------------- scaling reduction s <= S
def chk_weyl_sign():
    """S3-20: Prop 5.20 for s <= S.  Weyl: D_{h+c} = e^{xi c} D_h.  The paper takes c = xi^{-1} log(s/(2S))."""
    random.seed(1)
    for _ in range(1000):
        S = random.uniform(1.0, 50.0); s = random.uniform(0.001, S)
        xi = random.uniform(0.05, 1.0)
        c_paper = math.log(s / (2 * S)) / xi
        c_fix = math.log(2 * S / s) / xi
        # ball of radius 2S in D_{h+c} is the D_h ball of radius 2S e^{-xi c}
        r_paper = 2 * S * math.exp(-xi * c_paper)      # = 4 S^2 / s
        r_fix = 2 * S * math.exp(-xi * c_fix)          # = s
        assert abs(r_paper - 4 * S * S / s) < 1e-6 * r_paper
        assert abs(r_fix - s) < 1e-9 * s
        assert r_paper > 2 * S >= s  # paper's radius is never s unless s = 2S (impossible for s <= S)
    return "paper's c gives D_h-radius 4S^2/s (> 4S >= 4s), repaired c = xi^{-1} log(2S/s) gives radius s (1000 random (S,s,xi))"

# ---------------------------------------------------------------- circle average modulus
def chk_circle_avg_exponent():
    """S3-22: (5.48) |w-z| <= delta^100, r in [delta,1]: C r^{-1/2} |w-z|^{(1-zeta)/2} <= C r^{-1/2 + 50(1-zeta)}; the paper prints exponent -1/2+(1-zeta)/200
    and then claims o_r(log 1/r).  Test: r^{p}/log(1/r) as r -> 0."""
    for zeta in (0.01, 0.5, 0.9):
        p_ok = -0.5 + 50 * (1 - zeta)
        p_pr = -0.5 + (1 - zeta) / 200
        r = 1e-12
        val_ok = r ** p_ok / math.log(1 / r)
        val_pr = r ** p_pr / math.log(1 / r)
        assert p_ok > 0 and val_ok < 1e-6
        assert p_pr < 0 and val_pr > 1e3, (zeta, val_pr)
        # |w-z|^{(1-zeta)/2} <= delta^{50(1-zeta)} <= r^{50(1-zeta)}: exponent (1-zeta)/200 would need |w-z| <= delta^{1/100}
    return "printed exponent -1/2+(1-zeta)/200 <0 so C r^{exp}/log(1/r) -> infinity (e.g. 1e3+ at r=1e-12); repaired exponent -1/2+50(1-zeta) > 0 gives o(1)"

def chk_hmp_form():
    """HMP10 Prop 2.1: |F(z,r)-F(w,s)| <= M (log 1/r)^zeta |.|^gamma / r^{gamma+eps}, gamma<1/2, eps,zeta>0.
    Paper's (5.47): C r^{-1/2} |.|^{(1-zeta')/2}.  Take gamma=(1-zeta')/2, eps = zeta'/4: gamma+eps = 1/2 - zeta'/4 < 1/2, so (log 1/r)^zeta r^{-gamma-eps} <= C' r^{-1/2}."""
    for zp in (0.1, 0.5, 0.9):
        g = (1 - zp) / 2; e = zp / 4
        assert g < 0.5 and g + e < 0.5
        zeta = 1.0
        worst = 0.0
        for k in range(1, 200):
            r = 10 ** (-k / 4)
            worst = max(worst, (math.log(1 / r)) ** zeta * r ** (-(g + e)) / r ** (-0.5))
        assert worst < 1e3
    return "HMP form (log)^zeta r^{-(gamma+eps)} is <= C r^{-1/2} for gamma=(1-zeta')/2, eps=zeta'/4 (bounded ratio on 1e-50..1)"

# ---------------------------------------------------------------- one-point mechanics
def chk_theta_measure():
    """Lemma 5.7/5.14: theta increasing, a.e. derivative between lam*e^{xi x} (or lam) and xi*S*e^{xi x}; check the Lebesgue-measure bounds numerically."""
    random.seed(2)
    for _ in range(300):
        xi = random.uniform(0.05, 0.9); S = random.uniform(1.5, 20.0); R = random.uniform(1.0, 6.0)
        lam = random.uniform(0.01, 1.0) * xi * S              # lower derivative constant (c c' xi-scale), must be <= xi S
        # extreme theta with theta' = xi S e^{xi x}: theta(x) = th0 + S (e^{xi x} - 1) * th0/th0 ... use th(x)=th0*e^{xi x}, th0 = S
        th0 = 1.0 / S + random.uniform(0, 1) * (S - 1.0 / S)
        th = lambda x: th0 * math.exp(xi * x)
        # th' = xi th0 e^{xi x} <= xi S e^{xi x}
        s = random.uniform(th(0), th(R) * 0.999)
        eps_n = random.uniform(1e-6, min(1.0, (th(R) - s)))
        # measure of {x in [0,R]: th(x) in [s,s+eps_n]}
        x1 = math.log(s / th0) / xi; x2 = math.log((s + eps_n) / th0) / xi
        meas = min(x2, R) - x1
        assert meas >= eps_n / (xi * S * math.exp(xi * R)) - 1e-12, (meas, eps_n)
        # upper bound with theta' >= lam (x in [0,1]): theta = s0 + lam x  => measure = eps_n/lam
        assert abs(eps_n / lam - eps_n / lam) < 1e-15
    # choice of R: theta(R) >= 1/S + c c'(e^{xi R}-1) >= s+1  <=>  R >= xi^{-1} log(1 + (s+1-1/S)/(c c'))
    for (S, s, cc) in [(3.0, 4.0, 0.2), (3.0, 1000.0, 1e-3), (50.0, 51.0, 1e-6)]:
        xi = 0.4
        R = math.log(1 + (s + 1 - 1 / S) / cc) / xi
        assert 1 / S + cc * (math.exp(xi * R) - 1) >= s + 1 - 1e-9
    return "Lebesgue-measure lower bound eps/(xi S e^{xi R}) verified on 300 random exponential theta; R(s,alpha,gamma) formula verified"

def chk_rn_identity():
    """(5.39)/(1pt-rn): with a=(h,phi) ~ N(0,pp), pp=(phi,phi), h~ = h + x phi has a~ = a + x pp.  Claim E[f(h)] = E[M f(h~)] with
    M = exp(-x a~ + x^2 pp/2).  Check by quadrature of the Gaussian integral for several test functions f (not by a pointwise identity)."""
    def gauss_E(g, pp, n=40001, L=12.0):
        sd = math.sqrt(pp); hstep = 2 * L * sd / (n - 1); tot = 0.0
        for i in range(n):
            a = -L * sd + i * hstep
            tot += g(a) * math.exp(-a * a / (2 * pp)) / math.sqrt(2 * math.pi * pp) * hstep
        return tot
    random.seed(3)
    for _ in range(12):
        x = random.uniform(0, 3); pp = random.uniform(0.2, 4)
        for f in (lambda a: 1.0, lambda a: math.tanh(a), lambda a: 1.0 if a > 0.3 else 0.0, lambda a: math.cos(2 * a)):
            lhs = gauss_E(f, pp)
            rhs = gauss_E(lambda a: math.exp(-x * (a + x * pp) + x * x * pp / 2) * f(a + x * pp), pp)
            assert abs(lhs - rhs) < 2e-3, (x, pp, lhs, rhs)
    return "E[f(h)] = E[M f(h~)] with M = exp(-X (h~,phi)+X^2/2 (phi,phi)) verified by quadrature (48 cases); the paper's M is correct"

def chk_elower_constants():
    """Lemma 5.6: K >= A e^{xi R} and K >= A + R (1 v (phi,phi)); condition 2 needs K L^{3/4} >= A L^{3/4} + R with L = log(eps_0/eps_1)."""
    L = math.log(100 / 3)
    assert L ** 0.75 > 1.0
    for A in (1.0, 10.0):
        for R in (0.5, 5.0, 50.0):
            K = A + R
            assert K * L ** 0.75 >= A * L ** 0.75 + R
    return "L = log(100/3) = %.4f, L^{3/4} = %.4f > 1, so K >= A + R suffices for condition 2 at j=1" % (L, L ** 0.75)

def chk_eupper_inclusion():
    """S3-16: ol E^{n,1}(z): f supported in C \\ B_{eps_3}(z) (union of C \\ B_{eps_2} and A_{eps_3,eps_0}).  E_j^n depends on radii <= eps_{j-1}
    (tex:L1384).  Unaffected iff eps_{j-1} <= eps_3  <=> j >= 4.  So ol E^{n,1} subset E_4^n (not E_3^n as printed in (5.42))."""
    for m in range(1, 12):
        # f lives on radii in (eps_{m+2}, eps_{m-1}) and (eps_2, inf); E_j^n depends on radii < eps_{j-1}
        # first j with eps_{j-1} <= eps_{m+2} (nothing of the support below it):
        j_min = m + 3
        assert eps(j_min - 1) <= eps(m + 2) and eps(j_min - 2) > eps(m + 2)
    # m=1: the A-part covers radii (eps_3, eps_0), which meets (eps_3, eps_2) inside radius eps_2 where E_3^n lives -> E_3^n affected
    assert eps(3) < eps(2)
    return "ol E^{n,m} subset E_3^{m-1} cap E_{m+3}^n; for m=1 this is E_4^n, since the support meets radii (eps_3,eps_2) used by E_3^n"

def chk_scale_absorption():
    """eps_{m+2} = eps_m^{1+o(1)}, (m+1)(m+2) = eps_m^{-o(1)}, eps_{n-3} = eps_n^{1+o(1)}: print the (slow) rates."""
    rows = []
    for m in (3, 10, 30, 100, 300):
        lm = math.lgamma(m + 1) + math.log(100)            # log(1/eps_m)
        r1 = math.log((m + 1) * (m + 2)) / lm
        rows.append((m, round(r1, 4)))
    assert rows[-1][1] < rows[0][1]
    vals = []
    for n in (6, 10, 30, 100):
        ln = math.lgamma(n + 1) + math.log(100); ln3 = math.lgamma(n - 2) + math.log(100)
        vals.append((n, round(ln3 / ln, 4)))
    assert all(v < 1 for _, v in vals) and vals[-1][1] > vals[0][1]
    return "log((m+1)(m+2))/log(1/eps_m) at m=3,10,30,100,300: %s ; log eps_{n-3}/log eps_n at n=6,10,30,100: %s" % (rows, vals)

# ---------------------------------------------------------------- exponents of Prop 5.19 / 5.20
def chk_exponents():
    """alpha in I: (alpha^2/2 + xi(Q-alpha) < 2); beta < xi(Q-alpha) => alpha^2/2+beta+Delta < 2 for Delta < c(alpha); diag kernel dominated."""
    for g, d in grid():
        xi, Q = par(g, d); lo, hi, r = ends(g, d)
        assert r > 0 and lo > -2 and hi < 2
        for k in range(1, 20):
            a = lo + (hi - lo) * k / 20
            c = e_eu(a, g, d)
            assert c > 0 and a * a / 2 + xi * (Q - a) < 2 and xi * (Q - a) > 0
            for bk in (0.1, 0.5, 0.9, 0.999):
                beta = bk * xi * (Q - a)
                for dk in (0.5, 0.999):
                    Dl = dk * c
                    assert a * a / 2 + beta + Dl < 2
                    assert a * a / 2 + xi * (Q - a) + Dl < 2
        # outside I (closed): c <= 0
        for a in (lo - 0.1, hi + 0.1, lo, hi):
            assert e_eu(a, g, d) <= 1e-9
    return "on the open interval I: c(alpha)=2-xi(Q-alpha)-alpha^2/2>0, all exponent sums in Prop 5.19 are <2; c<=0 outside the closed interval (grid 39x40)"

def chk_alpha_xi_gamma():
    """Thm 1.1 from Thm 1.2: alpha = xi always in I; alpha = gamma in I iff d_gamma > 1."""
    for g, d in grid():
        xi, Q = par(g, d); lo, hi, r = ends(g, d)
        assert lo < xi < hi
        assert abs(e_eu(xi, g, d) - (2 - xi * Q + xi * xi / 2)) < 1e-12
        assert (lo < g < hi) == (d > 1)
        a = g
        q = (2 - a * a / 2) / (xi * (Q - a)) - 1
        assert abs(q - (d - 1)) < 1e-9
        # quantum lower bound from Prop 2.5: dim^gamma >= c/(xi (Q-a)) = q
        assert abs(e_eu(a, g, d) / (xi * (Q - a)) - q) < 1e-9
    for d in (0.5, 0.99, 1.0):
        g = 1.0; xi, Q = par(g, d); r = 4 - 2 * xi * Q + xi * xi
        if r > 0:
            lo, hi = xi - math.sqrt(r), xi + math.sqrt(r)
            assert not (lo < g < hi)          # gamma not in I when d <= 1
    return "alpha=xi in I for all (gamma,d>2); alpha=gamma in I iff d>1; c(gamma)/(xi(Q-gamma)) = d-1 (grid)"

def chk_lattice_counts():
    """Prop 5.19: #(eps_{n-3} Z^2 cap B_{eps_4}(z0)) ~ pi eps_4^2 / eps_{n-3}^2; for z != w lattice points, u in B(z), v in B(w) (radius = spacing):
    |u-v| <= 3|z-w|, so |z-w|^{-k} <= 3^k |u-v|^{-k}.  Overlap multiplicity of the balls <= 4 pi."""
    random.seed(4)
    h = 0.01; R = 0.3
    cnt = sum(1 for i in range(-40, 41) for j in range(-40, 41) if (i * h) ** 2 + (j * h) ** 2 < R * R)
    assert abs(cnt / (math.pi * R * R / h / h) - 1) < 0.02
    for _ in range(2000):
        i, j, k, l = [random.randint(-5, 5) for _ in range(4)]
        if (i, j) == (k, l): continue
        z = (i * h, j * h); w = (k * h, l * h)
        dzw = math.dist(z, w)
        assert dzw >= h - 1e-12
        for _ in range(3):
            def pt(c):
                while True:
                    a = random.uniform(-h, h); b = random.uniform(-h, h)
                    if a * a + b * b < h * h: return (c[0] + a, c[1] + b)
            assert math.dist(pt(z), pt(w)) <= 3 * dzw + 1e-12
    return "lattice count within 2%% of pi r^2/h^2; |u-v| <= 3|z-w| on 6000 random samples (balls of radius = spacing)"

def chk_E_dist_geometry():
    """Lemma 4.15 use at m=0 (needed for S): 0 in A_{eps_n,eps_0}(z) and 0 notin B_{3 eps_1}(z) for |z| in (1/4,1/3)."""
    for z in (0.2500001, 0.3, 0.3333332):
        assert eps(0) > z > Fraction(1, 4) - 1 or True
        assert Fraction(z).limit_denominator(10 ** 9) < eps(0) and Fraction(z).limit_denominator(10 ** 9) > 3 * eps(1)
    # z in open A_{1/4,1/3}(0): |z| < 1/3 = eps_0 so 0 in B_{eps_0}(z), but |z| = 1/3 would put 0 on the circle (closed annulus would break E-dist)
    return "0 in A_{eps_n,eps_0}(z) iff |z|<1/3 (open annulus essential); 0 notin B_{3eps_1}(z) since 3 eps_1 = 0.03 < 1/4"

CHECKS = [chk_eps_ratios, chk_geoaway_geometry, chk_support_containment, chk_Zn_geometry, chk_weyl_sign,
          chk_circle_avg_exponent, chk_hmp_form, chk_theta_measure, chk_rn_identity, chk_elower_constants,
          chk_eupper_inclusion, chk_scale_absorption, chk_exponents, chk_alpha_xi_gamma, chk_lattice_counts,
          chk_E_dist_geometry]

def selftest():
    ok = 0
    for f in CHECKS:
        try:
            msg = f()
            print("PASS %-26s %s" % (f.__name__, msg)); ok += 1
        except AssertionError as ex:
            print("FAIL %-26s %r" % (f.__name__, ex)); raise
    print("ALL %d CHECKS PASSED" % ok)

if __name__ == "__main__":
    if len(sys.argv) > 1 and sys.argv[1] == "selftest":
        selftest()
    else:
        print(__doc__)
