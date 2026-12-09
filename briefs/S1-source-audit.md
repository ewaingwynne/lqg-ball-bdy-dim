# Source audit S1 — §1 (statements, definitions) and §2 (upper bounds, Thm 2.9), tex:L156–L1035

Read `briefs/_source_audit_common.md` first; it applies in full.

Range:
- §1: (1.3) ξ, Q; Hausdorff content/dimension vs Mathlib `dimH`; 𝓑_s and ∂𝓑_s (is ∂ the Euclidean
  frontier of the open ball? is ∂𝓑_s = {D_h(0,·) = s}? does anything in the paper need the closed ball or
  the sphere instead?); esssup (1.4) (what if the dimension is non-measurable? R2); Thm 1.1; the √(8/3)
  values (check ξ = 1/√6, Q = 5/√6 give 5/4 and 3 when d = 4); the bounds 1.2584/1.2343 (excluded — just
  note); thick points (1.9) (which circle-average version: KPZ uses continuous versions,
  `DFGPS.IsCircleAvgVersion`); metric thick points (1.10) (sup of D_h over B_ε(z) — open ball, real-valued
  and finite? limit as ε → 0⁺ of log(sup)/log ε); Thm 1.2 (check the interval endpoints: the formulas are
  positive exactly on the open interval; what happens at the endpoints — not covered by either clause?;
  the claimed maximizers α = ξ and α = γ); Def 1.3, Def 1.4 vs the base `IsStrongLQGMetric` (note every
  difference; the KPZ campaign's ruling R6 recorded that the base Axiom IV has positive dilations and
  translations only and locality is in measurability form — confirm nothing in this paper needs rotations
  or general conformal maps); Thm 1.5.
- §2: events E_α^ε(z) (2.1), Lemma 2.1, Prop 2.2 and its proof (Lemmas 2.3–2.6; every exponent; the
  bump φ, X uniform on [0,1] independent of h, the conditional probability given h in Lemma 2.4, the RN
  derivative bound via Lemma A.2), Lemma 2.5 (θ locally Lipschitz, the geodesic argument, a.e. derivative
  bound; "straightforward compactness argument" for geodesics = G?), the Hölder event 𝓗^ε (2.20) (survey
  S-A flagged it as false for u = v as printed — confirm and give the repair), Prop 2.7 (the
  discretization of α and both displays, the moment exponent range p ∈ [0, 2d_γ/γ − 1]), Lemma 2.8, the
  proofs of the upper bounds in Thms 1.1/1.2 (covering argument, Borel–Cantelli, which sets of ε, how
  "a.s. for every α" or for each α is achieved, the emptiness claim for α outside the closed interval),
  and §2.3: Thm 2.9 and Prop 2.10. For Thm 2.9 transcribe the hypotheses with full quantifier structure
  (the rate dependencies, "for each small enough ε depending on V", "a.s. determined by h|_{ℂ∖U}", the
  rational r and w in 𝓨_s, q_α defined only for α ∈ [−2,2] while the conclusion is "for each α ∈ ℝ") and
  check that "exactly the same argument" really works (G?).
