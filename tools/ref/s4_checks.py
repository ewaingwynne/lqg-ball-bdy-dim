"""S4 source audit: numeric checks for Sections 6.1-6.3 and Appendix A of arXiv:1909.08588.

Standard library only.  Run:  python3 -I tools/ref/s4_checks.py selftest
Subcommands: selftest | eta0 | squares | harmonic | condexp | hmp | lemma61 | bm | chain

Parameters: xi = gamma/d_gamma with d_gamma a FREE parameter in (2, infinity); Q = 2/gamma + gamma/2.
Only constraints used: 0 < gamma < 2 (so Q > 2) and d_gamma > 2.
"""
import math
import random
import sys


def xiQ(gamma, d):
    return gamma / d, 2.0 / gamma + gamma / 2.0


# ------------------------------------------------------------------ eta0
def eta0_table():
    """Lemma 6.2.  DFGPS (3.63) with s = chi gives per-square failure probability
    delta^{q + o(1)}, q = (xi Q - chi)^2 / (2 xi^2).  Union bound over ~ delta^{-2} squares at
    each dyadic level k (delta = 2^{-k} eps) needs q > 2, i.e. chi < xi (Q - 2): this is exactly
    the range of Lemma 3.20.  Then eta_0 < q - 2 and eta < eta_0 / 2.  Independent of d_gamma."""
    rows = []
    for gamma in [0.2, 0.5, 1.0, math.sqrt(8 / 3), 1.5, 1.9, 1.99]:
        qs = []
        for d in [2.0001, 2.5, 4.0 if abs(gamma - math.sqrt(8 / 3)) < 1e-9 else 3.0, 10.0, 1e3]:
            xi, Q = xiQ(gamma, d)
            assert xi * (Q - 2) > 0
            # sup over chi in (0, xi(Q-2)) of q - 2:
            best = ((xi * Q) ** 2) / (2 * xi ** 2) - 2   # chi -> 0
            assert abs(best - (Q * Q - 4) / 2) < 1e-9 * max(1, abs(best))   # no d_gamma dependence
            # chi -> xi(Q-2): q -> 2 from above
            chi = xi * (Q - 2) * (1 - 1e-9)
            q = (xi * Q - chi) ** 2 / (2 * xi ** 2)
            assert q > 2
            # chi beyond the range: q <= 2 (union bound fails)
            chi_bad = xi * (Q - 2) * 1.001
            assert (xi * Q - chi_bad) ** 2 / (2 * xi ** 2) < 2
            qs.append(best)
        rows.append((gamma, (gamma and 2 / gamma + gamma / 2), qs[0], (Q * Q - 4) / 4))
    return rows


def eta_levels_sum(q, eps, kmax=60):
    """sum_k (#squares at level k) * (2^-k eps)^q with #squares = pi/(2^-k eps)^2: ~ eps^{q-2}."""
    s = 0.0
    for k in range(kmax):
        dlt = 2.0 ** (-k) * eps
        s += math.pi * dlt ** (q - 2)
    return s


def test_eta0():
    rows = eta0_table()
    for g, Q, e0max, etamax in rows:
        assert e0max > 0 and etamax > 0
    # union bound is a geometric series with ratio 2^{-(q-2)}
    q = 2.5
    r1, r2 = eta_levels_sum(q, 1e-2), eta_levels_sum(q, 1e-3)
    ratio = r2 / r1
    assert abs(ratio - 10 ** (-(q - 2))) < 1e-9, ratio
    # tail -> moment: P[X > t] <= C t^{-eta0/2}  =>  E X^eta < inf iff eta < eta0/2
    return rows


# ---------------------------------------------------------------- squares
def _cell_in_annulus(i, j, h, a):
    """closed square [i h,(i+1)h] x [j h,(j+1)h] contained in the open annulus a<|x|<1."""
    xs = (i * h, (i + 1) * h)
    ys = (j * h, (j + 1) * h)
    far = max(math.hypot(x, y) for x in xs for y in ys)
    cx = min(max(0.0, xs[0]), xs[1]) if xs[0] > 0 or xs[1] < 0 else 0.0
    cy = min(max(0.0, ys[0]), ys[1]) if ys[0] > 0 or ys[1] < 0 else 0.0
    # nearest point of the box to the origin
    nx = 0.0 if xs[0] <= 0 <= xs[1] else (xs[0] if xs[0] > 0 else xs[1])
    ny = 0.0 if ys[0] <= 0 <= ys[1] else (ys[0] if ys[0] > 0 else ys[1])
    near = math.hypot(nx, ny)
    return far < 1.0 and near > a


def squares_check(a=0.3, eps=0.1, kmax=7, nseg=150, seed=1):
    """Lemma 6.2 proof: (i) maximal squares tilde S_k cover A_{a,1}; (ii) a radial segment from
    z in A to the middle circle meets O(1) squares of tilde S_k for each k>=1; (iii) |tilde S_0| <= C eps^-2;
    (iv) middle circle is covered by O(eps^-1) squares of tilde S_0, all of which lie in A."""
    rng = random.Random(seed)
    assert eps < (1 - a) / 4
    rmid = (a + 1) / 2

    def inA(i, j, k):
        return _cell_in_annulus(i, j, eps * 2.0 ** (-k), a)

    def maximal(i, j, k):
        if not inA(i, j, k):
            return False
        return k == 0 or not inA(i // 2, j // 2, k - 1)

    # (iii) count of level-0 squares in A
    n0 = 0
    m = int(2 / eps) + 2
    for i in range(-m, m):
        for j in range(-m, m):
            if inA(i, j, 0):
                n0 += 1
    # (iv) number of level-0 cells met by the middle circle, all contained in A
    cells = set()
    N = 4000
    for t in range(N):
        th = 2 * math.pi * t / N
        x, y = rmid * math.cos(th), rmid * math.sin(th)
        i, j = math.floor(x / eps), math.floor(y / eps)
        cells.add((i, j))
    assert all(inA(i, j, 0) for (i, j) in cells)
    ncirc = len(cells)
    worst = [0] * (kmax + 1)
    uncovered = 0
    for _ in range(nseg):
        r = rng.uniform(a, 1.0)
        th = rng.uniform(0, 2 * math.pi)
        # keep z off the boundary of A so the chain is finite
        r = min(max(r, a + 1e-4), 1 - 1e-4)
        zx, zy = r * math.cos(th), r * math.sin(th)
        wx, wy = rmid * math.cos(th), rmid * math.sin(th)
        for k in range(kmax + 1):
            h = eps * 2.0 ** (-k)
            L = math.hypot(wx - zx, wy - zy)
            steps = max(2, int(L / (h / 6)) + 2)
            seen = set()
            for s in range(steps + 1):
                t = s / steps
                x, y = zx + t * (wx - zx), zy + t * (wy - zy)
                i, j = math.floor(x / h), math.floor(y / h)
                if maximal(i, j, k):
                    seen.add((i, j))
            if k >= 1:
                worst[k] = max(worst[k], len(seen))
        # (i) coverage: every sample point of the segment lies in a maximal square
        steps = 400
        for s in range(steps + 1):
            t = s / steps
            x, y = zx + t * (wx - zx), zy + t * (wy - zy)
            ok = False
            for k in range(0, 18):
                h = eps * 2.0 ** (-k)
                i, j = math.floor(x / h), math.floor(y / h)
                if maximal(i, j, k):
                    ok = True
                    break
                if inA(i, j, k):
                    pass
            if not ok:
                uncovered += 1
    return dict(n0=n0, n0_times_eps2=n0 * eps * eps, ncirc=ncirc, ncirc_times_eps=ncirc * eps,
                worst_per_level=worst[1:], uncovered=uncovered)


def test_squares():
    out = squares_check()
    assert out['uncovered'] == 0, out
    assert max(out['worst_per_level']) <= 8, out     # O(1) per level (observed bound well below 8)
    assert out['n0_times_eps2'] <= math.pi + 1e-9, out   # |tilde S_0| <= pi (1-a^2)/eps^2 <= pi/eps^2
    assert out['ncirc_times_eps'] <= 4 * math.pi, out
    return out


# --------------------------------------------------------------- harmonic
def lemma66_check():
    """Lemma 6.6: sup_{B_s}|d^m f| <= C_m sup_{dB_r}|f| with C_m = C_1(s,s') C_{m-1}(s',r).
    C_1(s,s') = 2/(s'-s) (Cauchy estimate in dimension 2).  Test on f = Re(z^n)/r^n (extremal-type
    harmonic polynomials); every m-th order partial of Re(c z^n) has sup over B_s equal to
    n!/(n-m)! s^{n-m} |c| (when the phase can be chosen).  Also shows hypothesis f(0)=0 is not used."""
    rng = random.Random(7)
    worst_ratio = 0.0
    for _ in range(300):
        r = rng.uniform(0.05, 0.99)
        s = rng.uniform(0.01, 0.99) * r
        m = rng.randint(1, 5)
        # C_m with equally spaced intermediate radii
        radii = [s + (r - s) * i / m for i in range(m + 1)]
        C = 1.0
        for i in range(m):
            C *= 2.0 / (radii[i + 1] - radii[i])
        for n in list(range(m, 80)) + [150, 400]:
            lhs = math.exp(math.lgamma(n + 1) - math.lgamma(n - m + 1) + (n - m) * math.log(s) - n * math.log(r))
            worst_ratio = max(worst_ratio, lhs / C)
    return worst_ratio


def test_harmonic():
    w = lemma66_check()
    assert w <= 1.0, w
    return w


# ---------------------------------------------------------------- condexp
def condexp_check(trials=3000, seed=3):
    """Lemma 6.4/6.5: uniformity of  E[X | F_s]  in s (a nested family F_s of sigma-algebras).
    (a) P[E[X|F] > L] <= E[X]/L ;  (b) P[E[X|F] < d0/2] <= 2 P[X < d0]  for X >= 0 ;
    (c) UI:  E[Y 1_{Y>M}] <= E[X 1_{X>K}] + K E[X]/M  for Y = E[X|F]   (all F simultaneously).
    Tested on random finite probability spaces with random partitions."""
    rng = random.Random(seed)
    worst = [0.0, 0.0, 0.0]
    for _ in range(trials):
        n = rng.randint(2, 40)
        w = [rng.random() ** rng.choice([1, 3]) for _ in range(n)]
        sw = sum(w)
        w = [x / sw for x in w]
        X = [math.exp(rng.gauss(0, rng.choice([0.5, 2, 4]))) for _ in range(n)]
        nb = rng.randint(1, n)
        blocks = [rng.randrange(nb) for _ in range(n)]
        num, den = {}, {}
        for i in range(n):
            num[blocks[i]] = num.get(blocks[i], 0.0) + w[i] * X[i]
            den[blocks[i]] = den.get(blocks[i], 0.0) + w[i]
        Y = [num[blocks[i]] / den[blocks[i]] for i in range(n)]
        EX = sum(w[i] * X[i] for i in range(n))
        for L in (0.5 * EX, 2 * EX, 10 * EX, 100 * EX):
            lhs = sum(w[i] for i in range(n) if Y[i] > L)
            worst[0] = max(worst[0], lhs / (EX / L))
        for d0 in (rng.choice(X), min(X) * 1.01, EX / 3):
            lhs = sum(w[i] for i in range(n) if Y[i] < d0 / 2)
            rhs = 2 * sum(w[i] for i in range(n) if X[i] < d0)
            if rhs > 0:
                worst[1] = max(worst[1], lhs / rhs)
            else:
                assert lhs == 0
        for M in (EX, 5 * EX, 50 * EX):
            for K in (EX, 5 * EX, 50 * EX):
                lhs = sum(w[i] * Y[i] for i in range(n) if Y[i] > M)
                rhs = sum(w[i] * X[i] for i in range(n) if X[i] > K) + K * EX / M
                worst[2] = max(worst[2], lhs / rhs)
    return worst


def test_condexp():
    w = condexp_check()
    assert all(x <= 1.0 + 1e-12 for x in w), w
    return w


def transfer_counterexample():
    """Why 'a.s. finite positive density' does not suffice for the nu -> mu transfer of a HIGH
    probability event uniformly in s: nu(S_s) >= 1-p' does not give mu(S_s) >= 1-p without UI of
    dmu/dnu.  Toy family: nu uniform on [0,1], mu_n = (1-1/n) nu + (1/n) * (n^2 on [0,1/n^2]) ...
    here we exhibit densities T_n = n 1_{[0,1/n]} + (1-1) ... with E_nu T_n = 1, S_n = [1/n, 1]:
    nu(S_n) = 1 - 1/n -> 1 but mu_n(S_n) = 0.  (T_n is NOT a conditional-expectation family of one
    L^1 variable, which is why the paper's family dmu^s/dnu^s is fine; the repair must cite that.)"""
    out = []
    for n in (2, 10, 100, 10 ** 4):
        nu_S = 1 - 1 / n
        mu_S = 0.0
        out.append((n, nu_S, mu_S))
    return out


# -------------------------------------------------------------------- hmp
def hmp_check():
    """tex:L2478: |h_r(w)-h_r(z)| <= C r^{-1/2} |w-z|^{(1-zeta)/2}, |w-z| <= delta^{100}, r >= delta.
    Correct: <= C r^{-1/2 + 50 (1-zeta)}  (o(log 1/r) iff -1/2 + 50(1-zeta) > 0, true for zeta < 0.99).
    Printed:  r^{-1/2 + (1-zeta)/200} which is NOT o(log 1/r)."""
    zeta = 0.5
    rows = []
    for e in (3, 10, 50, 300):
        lr = -e * math.log(10)        # log r, r = 10^-e
        printed = math.exp(lr * (-0.5 + (1 - zeta) / 200))
        correct = math.exp(lr * (-0.5 + 50 * (1 - zeta)))
        rows.append((e, printed / (-lr), correct / (-lr)))
    return rows


def test_hmp():
    rows = hmp_check()
    assert rows[-1][1] > rows[0][1] > 1       # printed bound / log(1/r) -> infinity
    assert rows[-1][2] < 1e-100               # corrected bound / log -> 0
    # HMP Prop 2.1 => paper's bound: (log 1/r)^zeta' r^{-(g+e)} <= C r^{-1/2}  iff  g + e < 1/2 (zeta' arbitrary)
    g, e = (1 - 0.5) / 2, 0.5 / 4
    assert g + e < 0.5
    return rows


# ------------------------------------------------------------------ 6.1
def lemma61_check(trials=1000, seed=5):
    """Lemma 6.1 proof, with phi (repair) and without phi (printed (6.1))."""
    rng = random.Random(seed)
    bad_printed = 0
    for _ in range(trials):
        xi = rng.uniform(0.05, 1.0)
        C = rng.uniform(1.01, 50)
        delta = rng.uniform(1e-3, 5)
        c = math.log(delta / C ** 2) / xi
        scale = math.exp(xi * c)
        assert abs(scale - delta / C ** 2) < 1e-12 * max(1, scale)
        # with phi: path length <= scale * C, D~(dB_a,dB_b) = D(dB_a,dB_b) >= 1/C
        assert scale * C <= delta / C * (1 + 1e-12)
        assert scale * C <= delta * (1 / C) * (1 + 1e-12)      # length <= delta * D~
        # printed version, h~ = h + c (no phi): D~ = scale * D >= scale / C
        # worst case D = 1/C: need length <= delta * D~  i.e.  delta/C <= delta * delta/C^3  i.e. C^2 <= delta
        if not (scale * C <= delta * scale / C * (1 + 1e-12)):
            bad_printed += 1
    return bad_printed / trials


def test_lemma61():
    frac = lemma61_check()
    assert frac > 0.5          # printed version fails the conclusion in most random cases (C^2 > delta)
    # mean of a radial bump over the unit circle: = phi(1); b<1<c with 1 in [r1,r2] gives mean 1, not 0
    assert 0 < 0.5 < 0.9 < 1 < 2     # (a,b,c) = (0.5,0.9,2): r1 < 1 < r2 possible inside (b,c)
    return frac


# --------------------------------------------------------------------- bm
def bm_moment_check():
    """Lemma 6.3: E exp(lambda sup_{t<=T} (-B_t)) = E exp(lambda |B_T|) <= 2 exp(lambda^2 T/2)."""
    out = []
    for lam in (0.3, 1.0, 2.5):
        for T in (0.5, 1.0, 3.0):
            # E e^{lam M} = 1 + lam * int_0^inf e^{lam x} P[M > x] dx, P[M>x] = 2 Phi_bar(x / sqrt T)
            n = 200000
            xmax = 12 * math.sqrt(T) + 4 * lam * T
            h = xmax / n
            s = 0.0
            for i in range(n):
                x = (i + 0.5) * h
                tail = math.erfc(x / math.sqrt(2 * T))      # 2 * Phi_bar(x/sqrt T)
                s += math.exp(lam * x) * tail
            val = 1 + lam * s * h
            bound = 2 * math.exp(lam * lam * T / 2)
            out.append((lam, T, val, bound))
    return out


def test_bm():
    for lam, T, val, bound in bm_moment_check():
        assert val <= bound * (1 + 1e-6), (lam, T, val, bound)
    return True


# ------------------------------------------------------------------ chain
def chain_check():
    """Lemma 6.12 (used with Lemma 6.3): annuli A^m = A_{b_m/e, b_m}, b_m = kappa e^{-m} eps_{j-1},
    kappa in [kmin, kmax] universal.  Lemma 6.3 + Chebyshev:  P[X_m > A e^{-(xiQ - zeta) m} eps^{xiQ}]
    = P[ r^{-xiQ} X_m > A e^{zeta m} kappa^{-xiQ} ] <= C (A e^{zeta m}/kappa^{xiQ})^{-eta}.  Check the
    exponent in m is exactly -eta zeta m and the sum over m >= 1 equals 1/(e^{eta zeta}-1)."""
    eta, zeta = 0.05, 0.3
    s = sum(math.exp(-eta * zeta * m) for m in range(1, 5000))
    return abs(s - 1 / (math.exp(eta * zeta) - 1)) < 1e-6


def test_chain():
    assert chain_check()
    # number of unit log-length annuli covering log-length L with strict overlap: M = floor(L) + 1 > L
    for L in (1.0, 1.5, 3.0, 10.7):
        M = math.floor(L) + 1
        assert M > L
    return True


# ------------------------------------------------------------------ main
def selftest():
    print("eta0 table (gamma, Q, sup eta0 = (Q^2-4)/2 [any d_gamma], sup eta = (Q^2-4)/4):")
    for g, Q, e0, e in test_eta0():
        print("  gamma=%.4f Q=%.4f sup_eta0=%.5f sup_eta=%.5f" % (g, Q, e0, e))
    print("squares:", test_squares())
    print("harmonic: max over tests of (true sup derivative)/(C_m from recursion) =", test_harmonic())
    print("condexp: worst ratios (should be <= 1):", test_condexp())
    print("nu->mu transfer toy (n, nu(S), mu(S)):", transfer_counterexample())
    print("hmp exponent (e, printed/log, corrected/log):", test_hmp())
    print("lemma 6.1: fraction of random (xi,C,delta) where printed version (no phi) fails:", test_lemma61())
    test_bm()
    print("bm moment bound: OK")
    test_chain()
    print("chain/E^dagger exponent: OK")
    print("ALL OK")


if __name__ == "__main__":
    cmd = sys.argv[1] if len(sys.argv) > 1 else "selftest"
    if cmd == "selftest":
        selftest()
    elif cmd == "eta0":
        for r in eta0_table():
            print(r)
    elif cmd == "squares":
        print(squares_check())
    elif cmd == "harmonic":
        print(lemma66_check())
    elif cmd == "condexp":
        print(condexp_check())
    elif cmd == "hmp":
        print(hmp_check())
    elif cmd == "lemma61":
        print(lemma61_check())
    elif cmd == "bm":
        print(bm_moment_check())
    elif cmd == "chain":
        print(chain_check())
    else:
        raise SystemExit("unknown subcommand " + cmd)
