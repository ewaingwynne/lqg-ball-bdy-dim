# M2 statement-surface review A (fresh reviewer, refute-first)

Reviewer A. Candidate: `.lake/probes/surface/Surface.lean` (untouched; elaborates, 25 `sorry` warnings only).
Sources read: brief, CLAUDE.md, PLAN.md §5, ERRATA.md (R1-R4), S1.md (all), S3.md (R2 passages), TeX L156-L420, L460-L520, L975-L1040
(`tex:Lx` = `source/arxiv-src/lqg-ball-bdy-final.tex`), `source/paper.txt` (PDF numbering), base `Statement/{Field,GFF,Metric,LQGMetric,Dimension}.lean`,
`Blueprint/M2Defs.lean`, `DFGPS.IsCircleAvgVersion` (`Papers/DFGPS/L2_3Tail.lean:41`), KPZ `Frozen/Defs/{DimQ,ThickPts}.lean` and anchors
`thm_1_3`, `hypotheses_satisfiable`, `prop_2_5`, `cor_1_7`, `cor_1_10_sqrt83_of_dGamma`; KPZ ERRATA AUTO-3.

## 0. Lean probes run (all deleted afterwards; `lake env lean <file>`, no build)

All compiled with no `sorry` and no error (only style linter warnings):

1. `supDistBall` semantics. Proved: (a) for every `ε`, there is `M` bounding `D(u,v)` on `ball z ε × ball z ε` (compactness of `closedBall`, continuity of `D.1`);
   (b) `D.1 (u,v) ≤ supDistBall D z ε` for `u,v ∈ ball z ε` (so the nested real `⨆` is the genuine sup, no `sSup`-junk-0 branch for `ε > 0`);
   (c) `0 < supDistBall D z ε` for `ε > 0` (uses `eq_of_eq_zero`, `triangle`/`symm` for nonnegativity). So `Real.log (supDistBall ..)` is a genuine log for `ε > 0`.
   For `ε ≤ 0` the ball is empty and the value is junk 0, but every use has `ε > 0` or `𝓝[>] 0`.
2. `ballBdy D s ⊆ {w | D.1 (0,w) = s}` deterministically (open ball: `IsOpen.frontier_eq`, closure ⊆ `{≤ s}`), hence `0 ∉ ballBdy D s` for `s > 0`.
3. `esssup_of_companions`: for any measure `P`, `X : Ω → ℝ≥0∞`, `c : ℝ≥0∞`, `(∀ᵐ ω, X ω ≤ c)` and `(∀ Δ, ofReal Δ < c → ∃ E measurable, 0 < P E ∧ ∀ ω ∈ E, ofReal Δ ≤ X ω)`
   imply `esssupP P X = c` (about 15 lines, no probability assumption). So the R2 companions imply the literal esssup anchors, as R2 intends.
4. R3 arithmetic: from `dGamma (√(8/3)) = 4`: `2 - ξQ + ξ²/2 = 5/4` and `dGamma - 1 = 3` (field_simp/nlinarith). Matches the source values (tex:L267-L268).
5. `thm_1_5` is exactly `LQGMetricKPZ.thm_1_3 γ hγ0 hγ2` (term-mode `exact`, axioms `propext, Classical.choice, Quot.sound`). So the re-export is a character-level match of the KPZ sealed anchor.
6. Interval nonemptiness: with `2 < dGamma γ` (KPZ `Internal.Cor.two_lt_dGamma`, unconditional) and `γ < 2`: `0 < 4 - 2 ξ Q + ξ²`. So `ξ ∈ Ioo(...)` and the `Ioo` anchors are not vacuous.
   (Base alone has only the conditional `one_le_dGamma`; the KPZ module has the unconditional `2 < dGamma`.)

## 1. Definitions

**D1 `ballBdy`: ACCEPT.** `frontier {w | D.1 (0,w) < s}` = ∂𝓑_s of the open D_h-ball (tex:L245, notation tex:L454 "open ball"). D_h is a continuous metric so the D-topology
is the Euclidean one and `frontier` in ℂ is the paper's ∂. Side facts proved (probe 2). The a.s. equality with the sphere is a graph lemma, not needed in the statement.
Note: add a docstring (tex:L245, PDF Thm 1.1 context).

**D2 `supDistBall`: ACCEPT-WITH-NOTE.** Source: `sup_{u,v∈B_ε(z)} D_h(u,v)` (tex:L305-L308, PDF (1.10)). The real-valued nested `⨆` over subtypes has no junk branch for `ε > 0`
(finiteness, `le_sup`, positivity proved, probe 1). S1-06 had suggested an `ℝ≥0∞` `⨆`; the real version is acceptable and simpler *provided* the three lemmas
(`bdd`, `le_sup`, `pos`) are kept in the Internal provider; list them in the freeze packet. Note: `B_ε(z)` is the open Euclidean ball (tex:L447). Docstring should give `tex:L305-L308`.
Optional cosmetic: `ε ≤ 0` gives 0 (documented junk, unused).

**D3 `metricThickPts`: ACCEPT.** `{z | Tendsto (log S_ε(z) / log ε) (𝓝[>] 0) (𝓝 (ξ(Q-α)))}` vs tex:L305-L306 (`lim_{ε→0}` over real ε > 0; `ξ = xiGamma γ`, `Q = Q γ`, base (1.3), tex:L227).
For `ε ∈ (0,1)`, `log ε < 0` and `log S_ε` is a genuine log (probe 1c), so no junk matters near 0. No restriction on `α` (tex:L305 "for α ∈ ℝ"). Direction of the ratio, sign of the exponent: checked.

**D4 `esssupP`: ACCEPT-WITH-NOTE.** Source: `esssup X = sup{x ∈ ℝ : P[X ≥ x] > 0}` (tex:L248; PDF **(1.5)** (paper.txt:L199), not (1.4) as the docstrings say; PDF (1.4) is the Hausdorff content).
Lean takes `x ∈ ℝ≥0∞`, `X : Ω → ℝ≥0∞`, `P` as an outer measure on `{ω | x ≤ X ω}`. Equivalence with the source for `[0,∞]`-valued `X`: `0` is always in the set (so no empty-sup junk);
negative `x` are irrelevant; `x = ∞` in the set gives esssup `= ∞`, the same as the real-sup over x of a variable that is `+∞` with positive probability. Outer measure = R2. Fix docstring numbers: "(1.5) in the PDF (tex:L248, label eqn-esssup)".

**D5 `genBdySet`: ACCEPT-WITH-NOTE.** Source tex:L990-L1000: `Y_s = {z ∈ ∂𝓑_s : ⋃_{ε>0} ⋂_{r∈(0,ε)∩ℚ} ⋂_{w∈B_r(z)∩ℚ²} F^r(w) occurs}`. Lean: `∃ ε > 0, ∀ r : ℚ, 0 < r → r < ε → ∀ w : ℚ×ℚ, ratPt w ∈ ball z r → f ∈ F r (ratPt w)`.
`ratPt (a,b) = a + b i` (base `Statement/Dimension.lean:35`) is the embedding of ℚ² (not a junk map). `Metric.ball z r` is open as in the paper; `r` and `w` rational as written. The event "occurs" is `f ∈ F r (ratPt w)` (events as sets of fields, see item A3 below).
Add a docstring (it has one, but add the locator tex:L990-L1000).

## 2. Theorems

Standing-setting binders common to the Thm 1.1/1.2/2.9 anchors: `γ`, `hγ0 : 0<γ`, `hγ2 : γ<2`, `D`, `hD : IsStrongLQGMetric γ D`, `Ω`, `P` probability, `h`, `hh : IsNormalizedWPGFF h P`
(= whole-plane GFF with `h_1(0)=0`, tex:L237-L240 "Throughout this section ...", tex:L240 for §1), typing data `s`, `hs : 0 < s`. No extra premise in any of them. Checked each of the 25 declarations for extra explicit/implicit/instance binders: none apart from the items noted below.

**T1 `thm_1_5`: ACCEPT-WITH-NOTE (author line, S1-13b).** Equal to KPZ `thm_1_3` (probe 5). Existence `∃ D, IsStrongLQGMetric γ D`; uniqueness `∃ C > 0` *before* `∀ Ω P h`, `IsGFFPlusCont`, matching tex:L397-L400
("deterministic constant C ... whenever h is a GFF plus a continuous function, a.s. D̃_h = C D_h"). It is strictly weaker than the literal Thm 1.5/Def 1.4: whole plane only (no family over open U), Axiom IV only for dilations/translations (no rotations/conformal maps),
Axiom II only as "determined by h|_V" (S1-13). All downstream anchors quantify over every base-strong `D`, which is a *stronger* class of inputs than Def 1.4 metrics restricted to `U = ℂ`, so the downstream theorems are not weakened.
Docstring must state the scope. (`γ ∈ (0,2)` explicit: fine, it is in the source statement.)

**T2 `hypotheses_satisfiable`: ACCEPT.** `∃ D strong ∧ ∃ Ω P h, IsNormalizedWPGFF h P ∧ ∃ H, IsCircleAvgVersion h P H`. Meaningful: the base provides `GFFExist.exists_normalizedWPGFF`, `exists_isCircleAvgVersion`, and `IsStrongLQGMetric` cannot be witnessed by a trivial metric
(Weyl axiom with nonconstant `f`). Note it does not by itself assert non-degeneracy of the intervals; see M3 (missing, optional).

**T3 `thm_1_1_euclid` / `thm_1_1_quantum`: ACCEPT.** tex:L253-L257: `esssup dim⁰ ∂𝓑_s = 2 - ξQ + ξ²/2` and `esssup dim^γ ∂𝓑_s = d_γ - 1`. Quantifier order (∀ s > 0, then esssup over ω) correct.
`ENNReal.ofReal` on the right: both values are > 0 (needs `d_γ > 1`, `2 < dGamma` in KPZ), so truncation is not hit. `dGamma γ` for `d_γ`: the base's `2/chiDZZ`; KPZ `cor_1_7` (`dimQ ℂ = ofReal (dGamma γ)` a.s.) shows it is the Hausdorff dimension of `(ℂ,D_h)`, so it is the paper's `d_γ` (also used in `xiGamma`).
`dimQ (D (h ω)) X = dimH (D.pt '' X)` is the paper's `dim^γ_H` (KPZ AUTO-2/19). The literal anchors make no measurability claim, consistent with R2.

**T4 `thm_1_1_euclid_ae_le`, `thm_1_1_quantum_ae_le`: ACCEPT.** Exactly R2(a): `∀ᵐ ω, dim ≤ c`.

**T5 `thm_1_1_euclid_lower`, `thm_1_1_quantum_lower`: ACCEPT.** Exactly R2(b): `∀ Δ < c, ∃ E, MeasurableSet E ∧ 0 < P E ∧ ∀ ω ∈ E, ofReal Δ ≤ dim`. `Δ : ℝ` arbitrary; for `Δ ≤ 0` it is satisfied by `E = univ` (harmless). Probe 3 proves T4+T5 ⇒ T3 (the "few lines" claim is true and needs no extra hypothesis).

**T6 `thm_1_2_euclid_metric` / `_quantum_metric` (esssup, `Ioo`): ACCEPT.** tex:L314-L322, display (1.11): `α ∈ (ξ - √(4-2ξQ+ξ²), ξ + √(4-2ξQ+ξ²))` (open), formulas `2 - ξ(Q-α) - α²/2` and `(2-α²/2)/(ξ(Q-α)) - 1`, re-derived from tex:L316-L321 and compared character for character. `s`, `α` fixed before esssup. The `Ioo` is nonempty (probe 6) so not vacuous. `Real.sqrt` argument is positive, no junk.

**T7 `thm_1_2_euclid_both` / `_quantum_both` (esssup, `Ioo`): ACCEPT.** `∂𝓑_s ∩ T^α ∩ T̂^α` as `ballBdy ∩ thickPts (fun ε z => H ε z ω) α ∩ metricThickPts γ (D (h ω)) α` with `{H} (hH : DFGPS.IsCircleAvgVersion h P H)`: universal over every continuous
circle-average version, as in KPZ AUTO-3 / `prop_2_5` / `cor_1_7` (`{H} (hH)`). This is at least as strong as "∃ H" and, since two versions agree a.s. (S1-05), esssup is version-independent. Nothing weaker than the source.
`thickPts` is `Tendsto (H ε z / log ε⁻¹) (𝓝[>]0) (𝓝 α)`, tex:L297 (1.9). Only the `H` binder is extra and it is the standing KPZ convention.

**T8 closed-interval companions `thm_1_2_*_ae_le` (6 theorems: euclid/quantum × metric/both): ACCEPT.** `α ∈ Icc` (S1-10: endpoints are covered by the upper bound (2.37), value 0 there since `e = ξ(Q-α)·q` vanishes exactly at the endpoints),
a.s. `dim ≤ ofReal (formula)`. Both formulas are `≥ 0` on the closed interval and `Q > α` there, so the quantum formula has no division by 0. Redundancy note: the `both` `ae_le` follow from the `metric` ones by monotonicity of `dimH`/`dimQ`; harmless, keep for one-to-one correspondence with the equalities.

**T9 `thm_1_2_*_lower` (4 theorems; `Ioo`): ACCEPT.** R2(b) per α in the open interval; `Δ < formula`. In the `both` versions `E` may depend on `H` (it is chosen after `H`), which is fine because the statement is pointwise on `E` for that `H`.

**T10 `thm_1_2_empty`: ACCEPT.** tex:L322 "For each α ∉ [..], a.s. ∂𝓑_s ∩ T̂^α = ∅": `∀ α ∉ Icc, ∀ᵐ ω, ballBdy ∩ metricThickPts = ∅`, per-α a.s. as in the source ("for each α"). Includes |α| > 2.

**T11 `thm_1_1_sqrt83_of_dGamma`: ACCEPT-WITH-NOTE.** R3: hypothesis `hd : dGamma (√(8/3)) = 4`, distinct name; values `ofReal (5/4)` and `3` (tex:L267-L268; arithmetic proved in probe 4). `0<γ<2` omitted (implied). Conjunction of two literal esssup equalities (same shape as T3). Note: `hd` is mathematically true ([MS] d = 4) but not provable in the project (same as KPZ R3), so the theorem is conditional exactly as R3 says. The Fig. 1 caption interval and numerical bounds are excluded as agreed.

**T12 `thm_2_9_alpha`: REJECT (minor, orchestrator-fixable) + author item.** Compare with tex:L980-L1010 / S1 transcription.
 - Matches: events `F : ℝ → ℂ → Set DistC` measurable (S1-32), 𝓨_s via `genBdySet` (ok), hypothesis (1): quantifier order `∀ α ∈ Icc, ∃ rζ (→0) , ∀ ζ ∈ Ioo 0 1, ∀ V open bounded with 0 ∉ closure V, ∃ rε (→0), ∀ z ∈ V, ∀ ε > 0, P[F ∩ {S_ε ∈ [ε^{e+ζ}, ε^{e-ζ}]}] ≤ ofReal (ε^(α²/2 + q α + rζ ζ + rε ε))`
   is exactly "rate of o_ζ depends only on α,(γ); rate of o_ε depends on V,α,ζ (not on z)". `∀ ε > 0` with a free function `rε` is equivalent to "small ε" (for ε ≥ 1 or large `ε` take `rε` very negative resp. positive: the bound is then ≥ 1). Exponent band uses `Icc` (closed) as in tex:L989.
   Hypothesis (2): `∃ U` open, `0 ∈ U`, `∃ δ > 0, ∀ u ∈ U, v ∈ V, δ ≤ dist u v` (positive distance), then `∃ ε₀`, `∀ ε ∈ (0,ε₀), ∀ z ∈ V`, `AEEventIn P (fieldSigmaClosed h Uᶜ) (h⁻¹' F ε z)`. `U` is chosen before `ε₀` and does not depend on `ε` (source: U depends only on V). `fieldSigmaClosed h K = ⋂_ε σ(h|_{B_ε(K)})` is the base's germ σ-algebra for closed K (LM footnote), the only meaningful reading of "determined by h|_{ℂ∖U}"; `AEEventIn` = a.s. equal to a measurable event of that σ-algebra. The σ-algebra on `DistC` is the cylinder σ-algebra (Field.lean:40): not degenerate.
   Conclusion: both displays of (2.43) with `max 0`, formulas re-derived; `dimQ` of `genBdySet ∩ metricThickPts`. `α` and `s` fixed before `∀ᵐ ω`: see A1.
 - **Defect:** `(hq : ∀ α, 0 ≤ q α)` quantifies over all `α : ℝ`, but the source has `q_α` only for `α ∈ [-2,2]` ("non-negative exponents {q_α}_{α∈[-2,2]}"). This is an extra premise (harmless in effect, because for `|α| > 2` the set is a.s. empty, S1-07/S1-37, but the rule is to reject extra premises).
   **Replacement:** `(hq : ∀ α ∈ Icc (-2 : ℝ) 2, 0 ≤ q α)`. The conclusion for `α ∉ [-2,2]` still holds (a.s. `T̂^α = ∅`, dims `0 ≤ ofReal (max 0 _)`), and for `α ∈ [-2,2]` nothing changes. (If the proof team prefers, restrict to `α ∈ Icc` in the conclusion and keep a separate emptiness anchor; both are equivalent per S1-37.)
 - Docstring is missing: add tex:L980-L1010, paper.txt:L1027-L1070, and state the reading "∀ α, ∀ᵐ ω".

**T13 `thm_2_9_full`: REJECT (minor) + author item.** Same `hq` defect, same replacement. Other points:
 - h1 has `∃ rζ` *before* `∀ α ∈ Icc`: α-uniform o_ζ rate. This is **stronger than the paper's hypothesis** ("depends only on α, γ") and is exactly S1-34 option (A). It must go to the author (it is a strengthened hypothesis). It is natural, it is what the proof needs, and the non-vacuity theorem T15 proves it satisfiable for `F = univ, q = 0` with the uniform rate.
 - Conclusion: `⨆ α : Icc (-2) 2, (2 - ξ(Q-α) - α²/2 - q α)` is a real `⨆`; the family is bounded above (`q ≥ 0`, continuous on a compact interval) and the quantum one is bounded above by `(2)/(ξ(Q-2))` (`ξ>0`, `Q>2`, so `ξ(Q-α)>0`). No junk-0 branch matters; `max 0` is as in (2.44). Matches tex:L1004-L1008 (`sup_{α∈[-2,2]}` inside `max{0,·}`).
 - "a.s." single quantifier `∀ᵐ ω` (source: "Furthermore, a.s."): correct.

**T14 (none).**

**T15 `thm_2_9_hyp_satisfiable`: ACCEPT-WITH-NOTE.** Hypotheses (1),(2) of `thm_2_9_full` with `F := univ`, `q := 0`, textually identical (checked) modulo that substitution; (2) is trivial for `univ`, (1) is Lemma 2.3 (uniform rate, S1-38), so the statement is a real (not trivially true) satisfiability claim in the standing setting. Notes: (a) its hypotheses (`hq`,`hFm`) are trivially met for `univ`, `0`; (b) it exercises only the trivial σ-algebra clause, which is fine (the content is hypothesis (1)); (c) because it proves the α-uniform hypothesis, it also implies satisfiability of the `thm_2_9_alpha` package. The hypotheses are copied four times (alpha, full, hyp_sat ×2 conjuncts); to prevent drift, the orchestrator may factor them into two named `Prop`s (`GenUpperHyp1`, `GenUpperHyp2`) with this lemma as the required satisfiability witness (hard rule 3 satisfied by T15).

## 3. Checks requested in the brief, summary

- Quantifier order: Thm 1.1/1.2 `∀ s, ∀ α` then `esssup`/`∀ᵐ`; Thm 2.9 hypothesis chain `α → rζ → ζ → V → rε → z, ε`; `U`, `ε₀` after `V`. All correct.
- Constants/intervals/formulas: ξ, Q, radicand `4 - 2ξQ + ξ²`, `2 - ξ(Q-α) - α²/2`, `(2-α²/2)/(ξ(Q-α)) - 1`, `max 0`, band `Icc` with `ζ`, `Ioo 0 1`, `Icc (-2) 2`, open interval for equalities, closed for emptiness/upper: all re-derived from tex L314-L322, L989-L1008.
- R2: companions are exactly (a) `∀ᵐ ω, dim ≤ c` and (b) `∀ Δ < c` measurable `E`, `0 < P E`, `dim ≥ Δ` on `E`, and they imply the literal esssup (probe 3).
- R3: conditional, distinct name, values as source. R4: Thm 2.9 transcribed with explicit rates and stated dependencies.
- KPZ AUTO-3: every anchor containing `T^α` quantifies `{H} (hH : DFGPS.IsCircleAvgVersion h P H)`; `thickPts (fun ε z => H ε z ω) α`. Nothing weaker than the source without a flag, except the items in section 4.
- Non-vacuity theorems: T2 and T15 are meaningful (real witnesses exist in the dependencies; T15's first conjunct needs Lemma 2.3, not trivial).
- Numbered results in the paper (TeX `thm`/`prop`/`cor` environments): Theorem 1.1 (T3-T5, T11), Theorem 1.2 (T6-T10), Theorem 1.5 (T1), Theorem 2.9 = tex `thm-gen-upper` (T12-T13). Everything else is a Lemma/Proposition/Remark (graph nodes): Prop 2.2, 2.7, 2.10, Props 5.x, Lemmas 2.x-6.x, A.1, A.2. The √(8/3) values are T11. Nothing is missing. The Fig. 1 caption interval, numerical bounds 1.2584/1.2343 (tex:L268-L272), and the remark that `dim^γ T̂^α = (2-α²/2)/(ξ(Q-α))` (tex:L330, "it is not hard to show", not a theorem) are intentionally excluded.

## 4. Items needing an AUTHOR ruling

A1. **Thm 2.9 scope "a.s. for each α" (tex:L1001, S1-33).** The literal English reading is `∀ᵐ ω, ∀ α` (stronger). `thm_2_9_alpha` states `∀ α, ∀ᵐ ω`, which is what the proof gives (fixed α, rates and `q_α` arbitrary, no interpolation in α). This is *weaker than one reading of the source* and must be flagged to the author. Recommended: accept `∀ α ∀ᵐ`, with the docstring. (`thm_2_9_full` gives a single a.s. event but for the sup over α.)
A2. **(2.44) α-uniform `o_ζ` rate (S1-34).** `thm_2_9_full`'s h1 is a strengthened hypothesis (paper: rate depends on α). Author question: accept option (A), or restrict to (2.43) only. The literal (2.44) has a gap in the printed proof; no counterexample is known, so the literal statement can neither be proved nor refuted here.
A3. **Events `F^ε(z)` as measurable sets of fields (S1-32).** `F : ℝ → ℂ → Set DistC`. The paper says only "events"; the proof needs "F occurs with h + Xφ", so a function of the field (D_h is a function of h, so this includes metric events). Any event depending on extra randomness outside h is excluded; this is the intended reading but it is an interpretation. Also `fieldSigmaClosed` (germ σ-algebra) for "determined by h|_{ℂ∖U}". Recommend author OK as one line.
A4. **Thm 1.5 scope (S1-13b).** Whole-plane, dilation/translation axioms, weaker Axiom II, no family over U: weaker than the literal Thm 1.5. Recommend accept with scope docstring (as the paper's own remark tex:L402).

## 5. Items the orchestrator can fix (AUTO-eligible, mechanical)

M1. `hq` to `∀ α ∈ Icc (-2 : ℝ) 2, 0 ≤ q α` in `thm_2_9_alpha` and `thm_2_9_full` (T12/T13). The statements then match the source exactly; no change to proofs except that `α ∉ [-2,2]` uses the emptiness anchor.
M2. Docstring locators: esssup is PDF **(1.5)** (docstrings say (1.4)); add `tex:L` / `paper.txt:L` locators to `ballBdy`, `supDistBall`, `metricThickPts`, `thm_2_9_alpha`, `thm_2_9_full`, `thm_1_5` (scope sentence); `thm_2_9_*` have no docstring.
M3. Optional non-vacuity companion (not a source result): `xiGamma γ ∈ Ioo (ξ - √r, ξ + √r)` (probe 6, uses `LQGMetricKPZ.Internal.Cor.two_lt_dGamma`), so every `Ioo` anchor has a witness `α`. Not required by rule 3 but cheap.
M4. Optional: endpoint equality companions (esssup = 0 for `α ∈ Icc \ Ioo`, S1-10); follow from T8 plus `0 ≤ dim`, so not needed as anchors.
M5. Internal lemmas to record for the proof providers (not anchors): `supDistBall` bounded/`le_sup`/positive, `ballBdy ⊆ sphere`, `0 ∉ ballBdy`, `esssup_of_companions`, `ballBdy = sphere` a.s. (S1-01), `T̂^α = ∅` for `|α| > 2` a.s. (S1-07).
M6. Optionally factor the Thm 2.9 hypotheses into named `Prop`s (see T15) so that `thm_2_9_alpha`, `thm_2_9_full` and `thm_2_9_hyp_satisfiable` cannot drift.

## 6. Verdict table

| decl | verdict |
|---|---|
| ballBdy | ACCEPT |
| supDistBall | ACCEPT-WITH-NOTE (keep the 3 side lemmas) |
| metricThickPts | ACCEPT |
| esssupP | ACCEPT-WITH-NOTE (docstring (1.5)) |
| genBdySet | ACCEPT-WITH-NOTE (docstring) |
| thm_1_5 | ACCEPT-WITH-NOTE (A4) |
| hypotheses_satisfiable | ACCEPT |
| thm_1_1_euclid, _quantum, ae_le (2), lower (2) | ACCEPT (6) |
| thm_1_2 metric/both × euclid/quantum: esssup (4), ae_le (4), lower (4) | ACCEPT (12) |
| thm_1_2_empty | ACCEPT |
| thm_1_1_sqrt83_of_dGamma | ACCEPT-WITH-NOTE |
| thm_2_9_alpha | REJECT minor (M1) + A1, A3 |
| thm_2_9_full | REJECT minor (M1) + A2, A3 |
| thm_2_9_hyp_satisfiable | ACCEPT-WITH-NOTE (M6) |

(Counting: 5 defs + 25 theorems = 30 declarations reviewed.)
