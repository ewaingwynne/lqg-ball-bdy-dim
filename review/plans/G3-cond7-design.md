# G3 design note: simultaneous RN versions, Lemmas 6.4/6.5, condition 7

Status: implemented in `LQGBallBdyDim/Internal/Sec6/RN/`: Sandwich, Abstract65, PlaneAC, Lemma65, Lemma64,
Comparison (all compile, no sorry). Lemmas 6.4/6.5 are conditional on `GaussMajorant A` (Lemma65.lean);
proving `Nonempty (GaussMajorant A)` (section below) is the one remaining piece.

## Key decision: sandwich versions instead of kernels
No disintegration kernel (the field space `DistOn U` is not known to be standard Borel) and no
joint measurability in f. Work with measures on W = DistOn B_s only.
* rho_f := law((h0 + psi f)|B_s); rho := reference law (law of h0|B_s for Lemma 6.5, of X|B_s for 6.4).
* Fixed measurable V, U on field space with V <= Z_f <= U for all f in F, Z_f = cmDensityZB (psi f).
  rho_lo(S) := E[V 1_S(R h0)], rho_hi(S) := E[U 1_S(R h0)]; then rho_lo <= rho_f <= rho_hi.
* `sandVersion` = min hi (max lo (d rho_f/d rho)) is a version of d rho_f/d rho for every f and satisfies
  min lo hi <= M_f <= hi at EVERY point, for all f simultaneously (S4-05).
* Probability bound: `exists_L_measure_compl_le` (needs lo > 0, hi < infty a.e.).
* Lemma 6.4: rho = law(X|B_s); needs mutual a.c. of law(X|B_s) and law(h0|B_s) (Markov with V = open disc,
  disjoint from the circle, so `exists_markovDecomp` applies). No chain rule needed.
* cond7 A L := goodSet lo hi L (measurable), a measurable SUBEVENT of the paper's condition 7.
* Consumer comparison (4.17): for random f = frak h (outside-measurable, independent of h0),
  P[X|B_s in G' | outside] = rho_f(G') at f = frak h, = int_{G'} M_f d rho with M_f in [1/L, L] on
  G' subset cond7. Needs only measurability of f -> rho_f(G') (Fubini), not joint measurability of M.

## Remaining analytic input (not done): measurable Gaussian majorant kappa
Need measurable kappa with |x(cmTestOn(psi f))| <= kappa(x) for f in F and E exp kappa(h0) < infty, and
sup_F dirichletEnergy(psi f) < infty. Route: f(0)=0, Re F = f, Mathlib `Complex.borelCaratheodory_zero`
+ Cauchy give Taylor coefficients |c_n| <= C A r'^{-n}; partial sums converge in C^m on supp psi by
Lemma 6.6, so x(psi f) = sum of coefficients times Gaussian variables G_n, Var G_n <= C (rho/r')^{2n};
E exp(sum a_n |G_n|) < infty by Jensen with geometric weights. No Fernique/compactness. ~600-800 lines.
Plane step: X|D = h0' + frak h, mixture over independent frak h of mutually a.c. laws, ~150 lines.
Not done: transport to (z, eps); s-uniform form (consumers use only s = s0 = 1/3, r = 1/2).
