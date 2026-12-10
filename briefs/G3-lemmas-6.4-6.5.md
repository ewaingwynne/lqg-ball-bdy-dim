# Packet G3: uniform Radon–Nikodym bounds (Lemmas 6.4, 6.5) and the Lean form of condition 7 of `E_{z,j}`

Project `~/lqg-ball-bdy-dim` (read `CLAUDE.md` and `briefs/_hard_rules.md` first; the hard rules there bind you).
Paper: Gwynne, arXiv:1909.08588, §6.3 (`source/paper.txt` L3244–L3377: Lemmas 6.4, 6.5, 6.6 and proofs); condition 7 of
`E_{z,j}` (L1365–L1372) and its purpose (L1426–L1430); its consumers: **Lemma 4.11** (L1705–~L1800, the conditional comparison
(4.17)) and **Lemma 6.11** condition a of `E^out` (L3577–L3582: Lemma 6.4 with r = 1/2, s = 1/3). Read the audit findings
**S4-04, S4-05, S4-G7, S4-G8** (`review/source-audit/S4.md`) and **S2-Q1, S2-G5, S2-G1(a)** (`review/source-audit/S2.md`):
`M^s_f` is an RN derivative defined only up to an f-dependent null set, so `inf_f`/`sup_f` over the uncountable family F needs
a fixed simultaneous version. Graph nodes in `DEPGRAPH.md`: `lem:6.4`, `lem:6.4#*`, `lem:6.5`, `lem:6.5#*`, `lem:6.6`, the
condition-7 part of `def:E-zj`, `lem:4.11` and its steps. Read `review/plans/M4-frontier-notes.md` (interface facts).

## Goal (this is design + implementation; there is no frozen anchor — everything is internal)
Produce, under `LQGBallBdyDim/Internal/Sec6/RN/` (≤ 1500 lines per file):
1. **A simultaneous version.** A jointly measurable `M : (f ∈ F) → (field on B_s) → ℝ≥0∞` (or ℝ) such that for each f ∈ F,
   `M f` is a version of `dLaw((h̊ + f)|_{B_s}) / dLaw(X|_{B_s})`, where X is the whole-plane field (normalized, or
   `h − h_1(0)`-type as the consumers need; at unit scale, `B_1` in place of `B_{ε_{j-1}}(z)`). Recommended construction
   (S2-G5/S4-05): `M f x = (∫ cmDensity_{ψf}(y) ν_x(dy)) · T x` with ν a regular conditional law of h̊ given h̊|_{B_s}
   (Mathlib `condExpKernel` / `ProbabilityTheory.condDistrib`) and `T` one fixed version of `dLaw(h̊|_{B_s})/dLaw(X|_{B_s})`;
   ψ a bump ≡ 1 on `B_{s₀}`, supported in `B_{(r+s₀)/2}`. You may choose a different construction if it is cleaner, provided
   (i) it is a version for each f and (ii) the inf/sup inequalities then hold pointwise for every x.
2. **Lemma 6.5 and Lemma 6.4** for that version: given A > 0, 0 < r < 1, s₀ ∈ (0, r), p ∈ (0,1), there is L with
   `P[∀ f ∈ F, L⁻¹ ≤ M f (X|_{B_s}) ≤ L] ≥ p` (6.10) (and the zero-boundary analog (6.11)). F = harmonic f on 𝔻 with
   `sup_{B_r} |f| ≤ A` (S4-04: the paper's `f(0)=0, sup_{∂B_r}` — state what the consumers use: condition 7 has
   `f(0) = 0` and `sup_{B_{1/2}}|f| ≤ A`). Uniformity in s ∈ (0, s₀] is in the source; consumers only use s = s₀ = 1/3,
   r = 1/2 (S2-G5). Prove the s-uniform form if it costs little; otherwise prove s = s₀ and record the restriction.
   Ingredients: Lemma 6.6 (landed, `Internal/Sec6/Lemma66.lean`: `lemma_6_6`, `lemma_6_6_multiIndex`, no `f(0)=0` needed),
   the zero-boundary Cameron–Martin formula (`Infrastructure/GFF/ZeroBoundaryCM.lean`: `cmDensityZB`, `map_add_eq_withDensity_zb`,
   restriction a.c. lemmas), continuity of `f ↦ (h̊, ψf)_∇` in the C^k topology plus a Borell–TIS / Gaussian-sup tail for
   `sup_{f∈F} |(h̊,ψf)_∇|` (or the cheaper route: F is compact in C^k on supp ψ, so `sup_f |(h̊,ψf)_∇|` is an a.s. finite
   random variable; finiteness + measurability suffice for "∃ L, P ≥ p"), Markov property (`Infrastructure/GFF/
   WholePlaneMarkov.lean`: `IsMarkovDecomp`, `exists_markovDecomp`, valid for V disjoint from ∂𝔻 — 𝔻 itself and small balls
   B_ε(z) ⊂ B_{1/3+1/100} are fine; a whole-plane field normalized on ∂𝔻 vs V = 𝔻 is the delicate case: check, and if
   needed work with `h − h_1(0)` normalization at unit scale and transport).
3. **The condition-7 predicate and its consumer lemma.** `cond7 A L : Set (field)` := `{x | ∀ f ∈ F_A, L⁻¹ ≤ M f x ≤ L}`
   (measurable), and the comparison used in Lemma 4.11 (4.17): for the Markov decomposition `X = h̊ + 𝔥` on the ball, and any
   measurable G of fields on B_s, on the event `𝔥 ∈ F_A`:
   `L⁻¹ · P[X|_{B_s} ∈ G ∩ cond7] ≤ P[X|_{B_s} ∈ G ∩ cond7 | outside σ-algebra] ≤ L · P[X|_{B_s} ∈ G ∩ cond7]` (a.s.;
   state it with `condExp`/`condexpKernel` or as integrals against the conditional law — whichever the §4 consumers can use;
   a version with an explicit kernel is preferred).
   State it at unit scale (ball 𝔻 / B_{1/2} / B_{1/3}) and, if cheap, transported to `(z, ε)` using
   `Internal/Sec6/Lemma63Transport.lean`, `Lemma63Version.lean` (affine pullback tools landed by M2).

Write a short design note first: `review/plans/G3-cond7-design.md` (the objects, their Lean types, the version, why the
consumer lemma follows); then implement. If a design question has no clean answer (e.g. the ∂𝔻 normalization in item 2),
record it there and in your report instead of guessing silently.

## Process
- `df -h ~` first. Compile with `lake env lean <file>`; build with `lake build <Module>`.
- Another worker (Thm 2.9, `Internal/Sec2/Thm29/`) builds in the same project; do not touch `Internal/Sec2/`, never
  `lake clean`. You may add files under `Internal/Sec6/RN/` and `Infrastructure/GFF/` (new files only; do not edit landed
  files except to append declarations if unavoidable — report it).
- Use the full budget; land 1 → 3. If something cannot be closed, land everything below it with exact statements and report
  the exact Lean statement of what remains.
- Report per hard rule 10: files, approach, exact commands and output, `#print axioms` for each new public theorem,
  base/KPZ theorems used (hard rule 13), and the design note's key decisions.
