# Packet D1: the second-moment / Frostman glue of Prop 5.19 (generic in the events)

Project `~/lqg-ball-bdy-dim` (read `CLAUDE.md` and `briefs/_hard_rules.md` first; the hard rules there bind you).
Paper §5.3 (`source/paper.txt` L2827–L3075: (5.43) Z_n, (5.44) perfect points 𝒫, Remark 5.17, (5.45), Prop 5.19 and its
proof (5.54)–(5.59)). Audit `review/source-audit/S3.md` **S3-13** (use Z_n ⊂ B_{ε_6}(z₀) and two-point estimates for m ≥ 5;
read the finding for the exact repair), **S3-17** (half-open square cells instead of overlapping balls; total-mass bound from
the energy; restrict centres), **S3-22, S3-23** (the in-situ re-proof of [MWW16, Prop 4.8]; the extra event F_C). Scales:
ruling AUTO-3 (`ERRATA.md`): ε₀ = 1/3, ε_j = 1/(100 (j+18)!). Graph nodes `DEPGRAPH.md`: `def:Z-n`, `def:perfect-pts`,
`def:nu-n`, `def:Gamma-n`, `eq:5.45`, `eq:5.54`, `prop:5.19` and `prop:5.19#*`, `ext:mp10-thm4.27`, `ext:mww16-prop4.8`.

## Goal (independent of the §4/§5 event definitions, which another worker is building — keep the events abstract)
Under `LQGBallBdyDim/Internal/Sec5/Frostman/` (≤ 1500 lines per file):
1. **Generic theorem** (the paper's argument with abstract events): Ω with a probability measure P; scales `e : ℕ → ℝ`
   (positive, → 0; instantiate later with ε_j of AUTO-3, so state what you need of e, e.g. `e (n+1) ≤ e n / 19` and
   `log e (n−3) / log e n → 1`); a finite lattice `Z n` (e(n−3)ℤ² ∩ a ball); measurable events `G n z : Set Ω` and `F : Set Ω`;
   hypotheses in the paper's form —
   (one-point) `P (G n z)⁻¹ ≤ e n ^ (−a − o(1))` uniformly in z ∈ Z n;
   (two-point) `P (G n z ∩ G n w) ≤ |z − w| ^ (−b − o(1)) P (G n z) P (G n w)` for distinct z, w ∈ Z n (the o(1) as |z−w| → 0,
   uniform in n), with `a < b` replaced by the paper's exponent conditions (a := α²/2 + β, b := α²/2 + ξ(Q−α), a ≤ b < 2 — check
   what is needed for the diagonal term, S3-22(ii));
   (first moment) `P (G n z ∩ F) ≥ c · P (G n z)`.
   Conclusion: for every Δ < 2 − b, `0 < P {ω | ω ∈ F ∧ Δ ≤ dimH (𝒫 ω)}` with 𝒫 ω := ⋂_N ⋃_{n≥N} ⋃_{z ∈ Z n, ω ∈ G n z} cell(n,z)
   closure-type set exactly as (5.44) (choose closed cells or closures so that "supp ν ⊆ 𝒫" holds; state the set you use and
   show it agrees with the paper's characterisation "limits of z_j ∈ Z'_{n_j}"), plus measurability of the event (or an
   explicit measurable sub-event of positive probability — the frozen lower-bound anchors need `∃ E measurable, 0 < P E`).
   Reuse the KPZ energy/Frostman layer: `.lake/packages/lqg-metric-kpz/LQGMetricKPZ/Infrastructure/Energy/{Basic,Limit,
   Measurability,Method,WeakLimit}.lean` (`paley_zygmund`, weak limits, `energy`, `rieszKernel`),
   `Infrastructure/Frostman/*` (`le_dimH_of_frostman`, energy ⇒ dimension), and the template
   `Internal/Thick/LowerPosAbs.lean` (`exists_event_perfect_measure`, whose `hpair` is the same two-point form).
2. **Lattice sums**: the bounds (5.57) and (5.58) from the hypotheses (sum over a lattice of |z−w|^{−κ} ≲ integral, κ < 2).
3. **Specialisation** `prop_5_19_of_estimates` in the paper's notation (z₀, Z_n per S3-13, ε_j per AUTO-3, F = F_C) with
   the one-/two-point/first-moment hypotheses as explicit `Prop` arguments (a conditional helper with a distinct name; the
   §5 packet will discharge them with Props 5.1, 5.2, 5.3).

## Process
- `df -h ~` first. Compile with `lake env lean <file>`; build with `lake build <Module>`.
- Another worker builds `Internal/Sec4/` in the same project: do not touch it; new files only; never `lake clean`.
- Measure a KPZ import's closure with `python3 -I tools/closure/clos.py <Module>` before relying on it.
- Use the full budget; land 1 → 3. Report per hard rule 10: files, approach, commands and output, `#print axioms` for each
  new public theorem, KPZ/base theorems used (hard rule 13), and the exact statements of 1 and 3.
