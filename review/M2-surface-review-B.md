# M2 statement-surface review, reviewer B

Candidate: `.lake/probes/surface/Surface.lean` (5 definitions, 25 theorems; elaborates, only `sorry` warnings).
Locators: `tex:Lx` = `source/arxiv-src/lqg-ball-bdy-final.tex`, `pt:Lx` = `source/paper.txt` (PDF numbering). PDF numbers:
(1.3) xi,Q; (1.4) Hausdorff content; **(1.5) esssup** (pt:L199, tex:L248); (1.9) T^alpha; (1.10) metric thick points
(pt:L318, tex:L305-L308); (1.11) Thm 1.2; Thm 2.9 = tex:L980-L1015 (pt:L1027).
Method: read the TeX, S1/S3, ERRATA R1-R4, the base layer, KPZ frozen defs/anchors, then probes (all deleted).
Probe results used below: (P1) `supDistBall` bounded above, `le_sup`, `0 < supDistBall` for eps>0, and `0 notin ballBdy D s`
(s>0) all PROVED in Lean; (P2) the R3 numbers and the maximiser identity PROVED in Lean; (P3) the Surface file plus
two `example`s that feed `thm_2_9_hyp_satisfiable` into `thm_2_9_full` / `thm_2_9_alpha` (this is what exposed finding F1).

## 0. Verdict summary

* REJECT: `thm_2_9_hyp_satisfiable` (F1: second conjunct silently typed with `eps0 : N`, `eps in Ioo 0 eps0` over N).
* REJECT (minor, mechanical, AUTO-eligible): the premise `hq : forall alpha, 0 <= q alpha` in `thm_2_9_alpha` and `thm_2_9_full`
  (F2: extra premise on q outside [-2,2]; replace by `forall alpha in Icc (-2) 2`).
* Everything else ACCEPT or ACCEPT-WITH-NOTE. Author-visible items: `thm_2_9_full` alpha-uniform rate (already known), `thm_1_5`
  scope (already S1-13b), and the "events are measurable field sets" reading of Thm 2.9 (S1-32, plus premise `hFm`).
* No formula, interval, constant, or quantifier-order error found in Thm 1.1 / 1.2 / R2 companions / R3. All formulas
  re-derived from tex:L253-L322.

## 1. Definitions

### `ballBdy D s := frontier {w | D.1 (0,w) < s}` : ACCEPT
Source: tex:L245 / pt:L194 "D_h-ball of radius s", notation tex:L454 ("open ball ... D(x,A) < r", A = {0}); the set is
the open ball, so `{D.1 (0,w) < s}` is right. D continuous and inducing the Euclidean topology, so Euclidean frontier = D-frontier =
paper's boundary. Junk: none for s > 0 (for s <= 0 the ball is empty, frontier empty). PROVED (P1): `0 notin ballBdy D s` for s > 0,
matching "Y_s subset boundary, 0 notin" (S1-29c). The a.s. identity frontier = sphere (S1-01) is a graph lemma, not needed in the statement.

### `supDistBall D z eps := sup_{u : ball z eps} sup_{v : ball z eps} D.1 (u,v)` (real iSup) : ACCEPT-WITH-NOTE
Source: tex:L305-L308, sup over u,v in B_eps(z) (open Euclidean ball, `Metric.ball`: correct).
Real-valued `iSup` is only meaningful if the family is bounded and the index nonempty. For eps > 0 both hold, PROVED in Lean (P1):
```
lemma bdd D z eps : exists M, forall u in ball z eps, forall v in ball z eps, D.1 (u,v) <= M   -- compactness of closedBall x closedBall + continuity
lemma le_sup  D z eps u v (hu : u in ball z eps) (hv : v in ball z eps) : D.1 (u,v) <= supDistBall D z eps
lemma sup_pos D z (h : 0 < eps) : 0 < supDistBall D z eps   -- z, z+eps/2 distinct, metric axioms
```
(inner and outer iSup are both bounded; `Nonempty (ball z eps)` needs eps>0, `haveI` from a point.) So no junk-0 branch is ever taken for
eps > 0. For eps <= 0 the ball is empty and the value is junk 0, but every use is on `nhds[>] 0` or has `0 < eps`. Note (not blocking): the
S1-06/S3 design used an `ENNReal` iSup; the real version is equivalent given the lemmas above and is simpler downstream. The three lemmas above
(finite, `<= M`, positive) should be graph/infra lemmas `supDistBall_pos`, `le_supDistBall` (proofs exist in my probe; the orchestrator may
ask for them, ~35 lines).

### `metricThickPts gamma D alpha := {z | Tendsto (log (supDistBall D z eps) / log eps) (nhds[>] 0) (nhds (xi (Q - alpha)))}` : ACCEPT
Matches (1.10) literally: limit over real eps->0, `Real.log` argument positive for eps>0 by `sup_pos`, `Real.log eps < 0` for eps in (0,1)
so no division by zero near 0. `Tendsto ... (nhds[>] 0)` is exactly "lim_{eps->0}". Scaling D by a constant C does not change the set
(log(C S)/log eps -> same limit), so the free multiplicative constant of the strong metric is harmless (S1-13.7).
Note: docstring is missing; add `(PDF (1.10), tex:L305-L308)`.

### `esssupP P X := sSup {x : R>=0inf | 0 < P {w | x <= X w}}` : ACCEPT-WITH-NOTE
Source (1.5) (NOT (1.4): docstring says "(1.4)", which is the Hausdorff content in the PDF; fix the docstring; pt:L199, tex:L248).
Paper: sup{x in R : P[X >= x] > 0}. For X >= 0 (dimensions) the set always contains 0, negative x add nothing, and x = infinity is
in the set iff P[X = infinity] > 0 iff the real-sup is infinity as well. P is applied as an outer measure (R2), also when `{w | x <= X w}`
is not measurable. Equivalence with the R2 companions (a.s. X <= c and exists measurable E, P E > 0, X >= Delta on E for all Delta < c):
checked both directions (for x > c the set sits in a null set so outer measure 0; for Delta < c, `{ofReal Delta <= X} contains E`). Fine.

### `genBdySet D s F f` (the set Y_s of Thm 2.9) : ACCEPT
tex:L990-L998: z in boundary and union_{eps>0} inter_{r in (0,eps) cap Q} inter_{w in B_r(z) cap Q^2} F^r(w) occurs.
Lean: `z in ballBdy D s and exists eps>0, forall r : Q, 0<r<eps -> forall w : Q x Q, ratPt w in ball z r -> f in F r (ratPt w)`.
`ratPt` is the base's rational point (`LQGMetric/Statement/Dimension.lean`), r is cast to R in `F`, ball open. Literal. The union is over
all real eps>0 (not only rational), which is what the paper writes. F is a function of the field `f = h w` (reading of S1-32: see section 3).

## 2. Theorems

Standing setting for every theorem except `thm_1_5`/`hypotheses_satisfiable`: gamma in (0,2) (`hgamma0`, `hgamma2`), `hD : IsStrongLQGMetric gamma D`,
`(Omega : Type)`, probability `P`, `hh : IsNormalizedWPGFF h P` (= whole-plane GFF with h_1(0)=0 a.s., tex:L167, pt:L186 "additive constant chosen
so that the circle average over the unit circle is zero"), `s > 0` (for each s: tex:L253). `Omega : Type` (not `Type*`) is forced by the base
`IsStrongLQGMetric`. Typing/standing premises only; no extra source-level premise in any of 1.1/1.2 anchors.

### `thm_1_5` : ACCEPT-WITH-NOTE (author, already S1-13b)
Literal copy of KPZ `thm_1_3` (checked line by line). Constant C is chosen before Omega,P,h (deterministic, as tex:L397-L400 requires);
a.s. simultaneously for all u,v. Scope is weaker than literal Thm 1.5 (only U = C, only dilation/translation coordinate change, GFF plus
continuous function as in GM19): tex:L402 itself says this is what GM prove. Keep a scope sentence in the docstring; one line to the author.
`xiGamma` is the base xi = gamma/dGamma with dGamma defined through the DZZ exponent; equality with the paper's d_gamma (Hausdorff
dimension of (C, D_h)) is KPZ `cor_1_7` (S1-13.8).

### `hypotheses_satisfiable` : ACCEPT-WITH-NOTE
Joint satisfiability of (strong D, normalized whole-plane GFF, circle-average version H) for each gamma in (0,2): meaningful (it is the
conjunction of `thm_1_5` existence, GFF existence and `exists_isCircleAvgVersion`), not trivial. It does not say that the alpha-interval
or the Delta-ranges in the anchors are nonempty; this gap is covered by the new item N1 in section 4.

### `thm_1_1_euclid`, `thm_1_1_quantum` : ACCEPT
tex:L253-L259: esssup dim^0 = 2 - xi Q + xi^2/2, esssup dim^gamma = d_gamma - 1. Lean: `esssupP P (dimH (ballBdy ..)) = ofReal (2 - xiQ + xi^2/2)`;
`esssupP P (dimQ (D (h w)) (ballBdy ..)) = ofReal (dGamma gamma - 1)`. `ofReal` is harmless because both values are > 0
(d_gamma > 2, KPZ `two_lt_dGamma`, Internal, available). `dimQ D X = dimH (D.pt '' X)` is dim^gamma. Quantifier order: s fixed, then P.
Constant C of D irrelevant (dimension and sphere family invariant).

### `thm_1_1_euclid_ae_le`, `_quantum_ae_le`, `_euclid_lower`, `_quantum_lower` : ACCEPT
Exactly R2: a.s. dim <= c; for every Delta < c, a MEASURABLE E with P E > 0 and `ofReal Delta <= dim` on E. For Delta <= 0 trivial
(`ofReal Delta = 0`), fine. No extra premises. (Non-strict `<=` in the event matches `x <= X` of esssupP.)

### Theorem 1.2 anchors (12 theorems) : ACCEPT (with notes)
Formulas re-derived from tex:L314-L322: interval (xi - sqrt(4 - 2 xi Q + xi^2), xi + sqrt(...)); Euclid `2 - xi(Q-alpha) - alpha^2/2`;
quantum `(2 - alpha^2/2)/(xi(Q-alpha)) - 1`; all six Lean copies carry the identical text (checked by diff of the expressions). Intervals:
equality and `_lower` anchors use the OPEN interval `Ioo` (literal); `_ae_le` use the CLOSED interval (S1-10, stronger, fine because at the endpoints
the bound is `ofReal 0 = 0` and `0 <= dim`); `thm_1_2_empty` uses `alpha notin Icc` (literal tex:L322). `ofReal` never clips on
`Icc` for the quantum formula (Q > 2 >= alpha there, denominator positive; the sign of numerator equals sign of the Euclid formula).
- `thm_1_2_euclid_metric/_ae_le/_lower`, `thm_1_2_quantum_metric/_ae_le/_lower`: no H; T-hat^alpha only. ACCEPT.
- `thm_1_2_euclid_both/_ae_le/_lower`, `thm_1_2_quantum_both/_ae_le/_lower`: KPZ AUTO-3 convention verified against KPZ
  `prop_2_5` / `thm_1_5_indep`: `{H} (hH : DFGPS.IsCircleAvgVersion h P H)` then `thickPts (fun eps z => H eps z w) alpha` with the same
  `thickPts` (`H eps z / Real.log eps^{-1}`, nhds[>] 0 = tex:L195 `h_eps(z)/log eps^{-1}`). The "forall H" form is equivalent to "exists H" up to null sets
  (versions agree a.s. for all (eps,z) by joint continuity, S1-05) and costs nothing under esssup/a.s. statements. Not weaker than the source. ACCEPT.
  The intersection order `boundary cap T cap That` is immaterial.
- `thm_1_2_empty` : ACCEPT. Holds for every alpha outside the closed interval, including |alpha| > 2 (proof via Holder, S1-07/S1-11, a graph node).
Note: no anchor states equality at the two endpoints (the source does not claim it); acceptable.

### `thm_1_1_sqrt83_of_dGamma` : ACCEPT
R3: conditional on `dGamma (sqrt(8/3)) = 4` under a distinct name, values 5/4 and 3. PROVED in Lean (P2) from the hypothesis alone:
`2 - xi Q + xi^2/2 = 5/4`, `dGamma - 1 = 3` and the radicand `4 - 2 xi Q + xi^2 = 5/2`. Matches tex:L275 ("5/4 (resp. 3)"). The junk branch of
`chiDZZ` (d = 4 if no DZZ exponent exists) cannot make this vacuous in a harmful way because the exponent exists (DZZ). The KPZ campaign
uses the same convention (`cor_1_10_sqrt83_of_dGamma`). Docstring should add: "d_{sqrt(8/3)} = 4 is Miller-Sheffield, not in the base".
The Fig. 1 interval 1/sqrt6 +- sqrt(5/2) and the numerical bounds 1.2584, 1.2343 are not results and are excluded (as S1-04). Both statements
are literal esssup forms; the companions follow from the general anchors, so no sqrt83 companions are needed.

### `thm_2_9_alpha` : REJECT-minor (F2), otherwise faithful
Compared with tex:L980-L1015 (PDF Thm 2.9, (2.43)) and S1-32/33/34/37:
* conclusion: `forall alpha, forall ae w, dimH (Y_s cap That^alpha) <= ofReal (max 0 (2 - xi(Q-alpha) - alpha^2/2 - q alpha))` and the dimQ bound with
  `(2 - alpha^2/2 - q alpha)/(xi(Q-alpha)) - 1`: literal (2.43); a.s. scope "for each alpha" = forall alpha forall ae (S1-33), as the paper's proof treats
  alpha as fixed. For alpha notin [-2,2], That^alpha = empty a.s. so the bound is trivial; division by xi(Q-alpha) = 0 at alpha = Q is junk 0 but
  irrelevant for the same reason.
* hypothesis (1): `forall alpha in Icc (-2) 2, exists r_zeta, Tendsto r_zeta nhds[>] 0 (nhds 0) and forall zeta in Ioo 0 1, forall V open bounded with 0 notin closure V,
  exists r_eps, Tendsto r_eps ..., forall z in V, forall eps > 0, P{h in F eps z and S_eps(z) in [eps^{xi(Q-alpha)+zeta}, eps^{xi(Q-alpha)-zeta}]} <= ofReal (eps^{alpha^2/2 + q alpha + r_zeta zeta + r_eps eps})`.
  Dependencies are exactly the paper's: o_zeta depends on alpha (and gamma, and D through its constant) only, before zeta and V; o_eps depends on
  V, alpha, zeta and is chosen BEFORE z (uniform over z in V). Band endpoints, exponent `alpha^2/2 + q_alpha`, bounded open V with
  closure avoiding 0: literal. Quantifying over ALL eps > 0 (not "small eps") is harmless: r_eps is an arbitrary function tending to 0 at 0+, so on
  eps >= eps_1 it may be chosen so large (eps > 1) / so negative (eps < 1) that the bound is >= 1; the hypothesis is equivalent to the small-eps
  one. `ofReal` + real `^` fine (eps > 0). P is applied to a measurable set (F measurable, h, D measurable), so outer measure issue does not arise.
* hypothesis (2): `exists U open, 0 in U, (exists delta > 0, forall u in U, v in V, delta <= dist u v) and exists eps0 > 0, forall eps in Ioo 0 eps0,
  forall z in V, AEEventIn P (fieldSigmaClosed h Ucomp) (h^{-1}' F eps z)`. "Positive distance from V" = delta, "contains zero", "small eps depending on V":
  literal. The paper states (2) inside "for any alpha, zeta, V" but (2) does not mention alpha, zeta, so no quantifier discrepancy. The reading of
  "a.s. determined by h|_{C minus U}" as a.s. equality with an event of `sigma(h|_K) = cap_eps sigma(h|_{B_eps(K)})`, K = U^c closed, is S1-32's reading.
  `fieldSigma` uses the genuine distribution (including the additive constant), which is the right/larger algebra: the proof only needs that h and h + X phi
  coincide as distributions near U^c (phi supported in a compact subset of U), and the paper's normalisation h_1(0)=0 is a function of the same data. Hence
  the Lean hypothesis (2) is no stronger than the paper's under any reasonable reading. ACCEPT-WITH-NOTE (author-visible reading, see section 3).
* premises not in the source: (a) `hFm : forall eps z, MeasurableSet (F eps z)` (typing/regularity: F^eps(z) "events"; needed so that h + X phi is
  meaningful; flagged S1-32); (b) `hq : forall alpha, 0 <= q alpha` for ALL real alpha. (b) is an EXTRA premise: the paper has q_alpha only for
  alpha in [-2,2] ("non-negative exponents {q_alpha}_{alpha in [-2,2]}"). It is removable since for alpha outside [-2,2] the conclusion is trivial
  (That^alpha empty a.s.) and the hypotheses never mention q outside [-2,2].
  **F2 replacement (compiles, tested in P3 together with `thm_2_9_full`):** `(hq : forall alpha in Icc (-2 : R) 2, 0 <= q alpha)`.
  S1-37 considered "extend q by 0" equivalent; but then the premise should not be stated at all. AUTO-eligible (strengthening of the theorem,
  nothing weaker), needs the emptiness lemma for |alpha| > 2 which is already a graph node.

### `thm_2_9_full` : REJECT-minor (F2) + ACCEPT-WITH-NOTE (author, already S1-34)
Conclusion: `dimH Y_s <= ofReal (max 0 (sup_{alpha : Icc (-2) 2} (2 - xi(Q-alpha) - alpha^2/2 - q alpha)))` and the dimQ analogue: literal (2.44), a.s. as stated.
The real `iSup` over `Icc (-2) 2` is genuine, not junk: with `0 <= q` on [-2,2] the Euclid family is bounded above by e(alpha) <= e(xi), the quantum family by
(2 - alpha^2/2)/(xi(Q-alpha)) - 1, continuous on compact [-2,2] (denominator positive since Q > 2 >= alpha). (So the replacement hq on Icc is still enough.)
Hypothesis (1) has `exists r_zeta` BEFORE `forall alpha`: alpha-uniform o_zeta. This is STRONGER than the paper's "depends only on alpha, gamma" and is
the S1-34 option (A) (needed: the grid points alpha_j(zeta) move with zeta, S1-34, no counterexample constructed). Author question as planned; flagged
here again because it is a strengthened hypothesis. Alternatives to put to the author: (B) delete `thm_2_9_full`, keep `thm_2_9_alpha` only.
The remaining hypotheses are identical to `thm_2_9_alpha`.

### `thm_2_9_hyp_satisfiable` : REJECT (F1)
Defect found by compiling an `example` that feeds it into `thm_2_9_full`: in the second conjunct the binder
`exists eps0 > 0, forall eps in Ioo 0 eps0, forall z in V, AEEventIn ... (h^{-1}' univ)` does not constrain the type of `eps` (F := univ no longer mentions
`F eps z`), so Lean elaborates `eps0 eps : N` (error text: expected `exists (eps0 : R)`, got `exists (eps0 : N)`). The lemma therefore proves a different, easier statement than
hypothesis (2) of `thm_2_9_full` and cannot be used for non-vacuity.
**Replacement** (second conjunct only; first conjunct is already typed in R):
```
    ( forall V : Set C, IsOpen V -> Bornology.IsBounded V -> (0 : C) notin closure V ->
      exists U : Set C, IsOpen U /\ (0 : C) in U /\ (exists delta > 0, forall u in U, forall v in V, delta <= dist u v) /\
        exists eps0 : R, eps0 > 0 /\ forall eps in Ioo (0:R) eps0, forall z in V,
          Blueprint.AEEventIn P (Blueprint.fieldSigmaClosed h Ucomp) (h^{-1}' (univ : Set DistC)))
```
With this replacement (P3) `thm_2_9_full ... (F := fun _ _ => univ) (q := fun _ => 0) (hq) (by simpa using h1) h2 hs` and the analogous `thm_2_9_alpha` call
type-check. Semantics otherwise fine and not trivially true: h1 says liminf_{eps->0} inf_z log P_eps(z)/log eps >= alpha^2/2 + (rate), which is
Lemma 2.3 (not cheap); the `eps > 0` quantification cannot be used to cheat (above). Suggest keeping this pair-of-conjuncts form but ALSO adding
the one-line `example`/lemma that instantiates `thm_2_9_full` with it, so that drift between the two hypothesis lists is caught by the compiler.

## 3. Items needing an AUTHOR ruling

1. `thm_2_9_full` alpha-uniform rate in hypothesis (1) (strengthened relative to tex:L990-L995). Options: (A) as in the candidate, (B) omit `thm_2_9_full`.
   Evidence it is needed: S1-34. Nothing weaker is offered.
2. `thm_1_5` scope: whole plane, translation/dilation only (S1-13b); recommend accept with the docstring sentence.
3. Theorem 2.9 reading of "events F^eps(z)": measurable subsets of the field space (`hFm`, `F : R -> C -> Set DistC`) and "a.s. determined by h|_{C minus U}" as
   a.s. equality with an event of `sigma(h|_{B_eps(U^c)})` for all eps (genuine distribution, not modulo constants). S1-32 said orchestrator-level; I would list it
   as a one-line confirmation in the packet since it is a reading, not a transcription.
(No other author-level issue found; R2/R3/R4 satisfied.)

## 4. Items the ORCHESTRATOR can fix (AUTO-eligible)

* F1 replace the second conjunct of `thm_2_9_hyp_satisfiable` (above); add the compile-checked instantiation.
* F2 replace `hq` by the `Icc` version in `thm_2_9_alpha` and `thm_2_9_full`.
* Docstrings: `esssupP` cite PDF (1.5)/tex:L248 not (1.4); add docstrings (with `pt:`/`tex:` locators) to `metricThickPts`, `thm_2_9_alpha`, `thm_2_9_full`,
  `thm_1_2_*` (cite PDF (1.11)); sqrt83 docstring: d = 4 is Miller-Sheffield, hypothesis is the DZZ-based `dGamma`.
* N1 (non-vacuity, recommended extra declaration, not a source result): the anchors `thm_1_2_*` and the `_lower` Delta ranges are only meaningful if the
  interval is nonempty and contains xi and gamma. Add
  `theorem xi_gamma_mem_interval (hgamma0 hgamma2) : xiGamma gamma in Ioo (xi - sqrt(4 - 2 xi Q + xi^2)) (xi + sqrt (...)) /\ gamma in Ioo (...) (...)`
  (i.e. `0 < 4 - 2 xi Q + xi^2` and `xi, gamma` inside). It follows from KPZ `LQGMetricKPZ.Internal.two_lt_dGamma` (unconditional, `Internal/Cor/Params.lean`), contrary to the
  conditional-only situation described in S1-41. Without it a reader cannot see that Thm 1.2 is not vacuous and that Thm 1.1 follows from Thm 1.2. Verified
  independently in P2: `(2 - gamma^2/2)/((gamma/d) (Q - gamma)) - 1 = d - 1` and the sqrt(8/3) numbers.
* The two lemmas `supDistBall` bounded/positive (P1 proofs) are prerequisites for measurability and for `metricThickPts` to be a real-valued definition; schedule as infra.
* Optional: factor the six repeated copies of the interval/formulas into abbreviations only if they stay transparent for the audit (not needed).
* Optional mechanical splits (no shared witness): the conjunctions in `thm_1_5`, `thm_1_1_sqrt83_of_dGamma` and `thm_2_9_*` (Euclid and quantum parts).

## 5. Missing results check

Numbered results of the paper (PDF): Thm 1.1 (6 declarations, incl. R2 companions), Thm 1.2 (12 + emptiness), Def 1.3/1.4 (base), Thm 1.5 (`thm_1_5`),
Thm 2.9 ((2.43) and (2.44), plus non-vacuity), sqrt(8/3) values (R3, one theorem). All lemmas/propositions of sections 2, 4-6 and appendix A are graph nodes (Prop 2.10,
Prop 5.20 etc.), not anchors, as planned. Not represented and intentionally excluded: Fig. 1 numerics (1.2584, 1.2343), the unproved remark
"dim^gamma That^alpha = (2 - alpha^2/2)/(xi(Q - alpha))" (tex:L331), the statement that the maximisers are alpha = xi and alpha = gamma (follows from the anchors
plus N1 and identities verified in P2). Nothing missing that the plan promised.

## 6. Cleanup

Transient probes `.lake/probes/review-B/P1.lean`, `P2.lean`, `P3.lean` deleted after writing this report. No other file was edited.
