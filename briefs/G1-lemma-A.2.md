# Packet G1: Lemma A.2 (whole-plane Cameron–Martin on `DistC`) and the bump-shift toolkit

Project `~/lqg-ball-bdy-dim` (read `CLAUDE.md` and `briefs/_hard_rules.md` first; the hard rules there bind you).
Paper: Gwynne, arXiv:1909.08588, Appendix A, Lemma A.2 (`source/paper.txt` L3883–L3896; TeX near L3205–L3215).
Read `review/source-audit/S4.md` **S4-G10, S4-G11, S4-G12** and the survey `review/M0-survey-base-api.md` **§G2.1–G2.4**
(exact base names: `LQGMetric.lawPair0_addFun_eq_withDensity` `Field/CameronMartin.lean:137`, `lawPair0_addFun_ac`,
`lawPair0_ac_addFun`, `cmDensity`, `gradEnergy`, `cmTest0`, `GFFLaw.map_eq_of_normalized` `Field/GFFLaw.lean:135`,
`MQ.measure_pair0_eq_zero_of_shift_null` `Papers/MQ/ShiftNull.lean:37`, `MQ.map_tiltMeasure_cmSigma`, `MQ.mqLem4_1Gen`).
Graph nodes: `lem:A.2`, `lem:A.2#normalised`, `lem:A.2#zero-boundary` in `DEPGRAPH.md`; consumers `prop:2.2#rn-density`,
`prop:2.10#rn-transfer`, `lem:5.5*`, `lem:5.11*`, `lem:5.16*`, `prop:5.20#abs-cont`, `lem:6.1#bump-abscont`.

No frozen anchor is involved. New files under `LQGBallBdyDim/Infrastructure/GFF/` (source-independent), names in the
`LQGBallBdyDim` namespace (check clashes, hard rule 12).

## Scope decision (already taken; do not widen)
Every use in the paper is `f = x·φ` with `x ∈ ℝ` (often `x ∈ [0,1]` uniform, independent of `h`) and `φ` a **smooth
compactly supported** bump whose support avoids `∂𝔻` (or, AUTO-7, with zero mean on `∂𝔻`). So state Lemma A.2 for
`φ : TestC` (the base's `𝓓(ℂ,ℝ)`) with `Real.circleAverage φ 0 1 = 0` (or the stronger `support φ ∩ sphere 0 1 = ∅` if that
is all the transfer gives cleanly — say which). Continuous finite-energy `f` (S4-G10 (ii)) is **not** needed.

## Targets
1. **`DistC`-level Cameron–Martin for the normalized field.** For `IsNormalizedWPGFF h P` and `φ` as above, with
   `Φ := testCont φ` (or however the base embeds a test function as a `DistC` to add, cf. `addFun`):
   the law of `ω ↦ h ω + Φ` on `DistC` equals the law of `h` with density `exp((h, φ)_∇ − (φ,φ)_∇/2)` (expressed with the
   base's `cmDensity` / pairing), and mutual absolute continuity; the reverse density `exp(−(h+φ, φ)_∇ + (φ,φ)_∇/2)`
   (S4-G10 (iii): one-line algebra from the first with `−φ`). Use the `DistC` σ-algebra the base uses for laws of fields
   (find it; KPZ and the base push forward `P` by `h`). Route: base `lawPair0_addFun_eq_withDensity` on the mean-zero
   pairings, transferred to the normalized field (the normalization `h_1(0) = 0` is preserved because the circle average
   of φ over ∂𝔻 is 0; S4-G10 (i)), using that the law of a normalized field is determined by its mean-zero pairings
   (`GFFLaw.map_eq_of_normalized` pattern) — check how the base identifies `σ(pair0 ∘ h)` with the field σ-algebra.
2. **Moment of the RN derivative.** `∫ (dlaw(h+xφ)/dlaw(h))^p d law(h) = exp(p(p−1) x² (φ,φ)_∇ / 2)` (or the `≤` form), for
   `p ≥ 1`; the Hölder transfer used by Prop 2.2 (S1-24): for an event `E` of fields,
   `P[h + xφ ∈ E] ≤ P[h ∈ E]^{1−1/p} · exp((p−1) x² (φ,φ)_∇/2)` and symmetrically. State it in the form Prop 2.2 consumes.
3. **Random multiple (product space).** With `X` uniform on `[0,1]` independent of `h` (product `P ⊗ volume|[0,1]`), the
   law of `h + Xφ` is mutually absolutely continuous w.r.t. the law of `h`, with the transfer inequality of 2 uniformly in
   `x ∈ [0,1]`; and the Fubini form "an event `E` of fields with `P[h ∈ E] = 0` has, for a.e. ω, `volume {x ∈ [0,1] | h ω + xφ ∈ E} = 0`"
   and conversely (`MQ.measure_pair0_eq_zero_of_shift_null` is a template). This is what Lemma 2.4/Prop 2.2 and §5 use.
4. (If time) **zero-boundary analogue on a ball** (S4-G11) via `MQ.map_tiltMeasure_cmSigma` + restriction: state the
   interface Lemmas 6.4–6.5 will need, with the exact hypothesis types; prove it if the base pieces fit.

## Process
- Compile with `lake env lean <file>`; build with `lake build LQGBallBdyDim.Infrastructure.GFF.<File>`. `df -h ~` first.
  Measure any heavy new import with `python3 -I tools/closure/clos.py <Module>`.
- Use the full budget; land 1 → 2 → 3 (→ 4), each file compiling; do not stop after one helper.
- Report per hard rule 10: files changed, approach, exact commands and output, `#print axioms` for every new public theorem,
  and the exact Lean statement of anything left unproved.
