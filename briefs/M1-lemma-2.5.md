# Packet M1: Lemma 2.5 (θ-derivative, AUTO-5 near-minimizing route) and Lemma 2.4

Project `~/lqg-ball-bdy-dim` (read `CLAUDE.md` and `briefs/_hard_rules.md` first; the hard rules there bind you).
Paper: Gwynne, arXiv:1909.08588, Lemmas 2.4–2.5 (`source/paper.txt` L628–L714; TeX `source/arxiv-src/lqg-ball-bdy-final.tex`
roughly L600–L690). Read in full `review/source-audit/S1.md` **S1-17, S1-19, S1-20, S1-21, S1-22** and `ERRATA.md` AUTO-5.
Graph nodes (the target statements; read them in `DEPGRAPH.md`): `lem:2.5`, `lem:2.5#route-nearmin`,
`lem:2.5#nearmin-weighted-length`, `lem:2.5#nearmin-split`, `lem:2.5#nearmin-quotient`, `lem:2.5#weyl-monotone`,
`lem:2.5#limit-derivative`, `lem:2.4` and its `lem:2.4#*` steps, `def:bump-phi`. Surveys: `review/M0-survey-base-api.md`
(§G7: Weyl scaling `weylScale`, `weylScaleOn_eq_internal`, `dist_addFun_mem_Icc_of_weyl`, `weylScale_mono_of_le`,
`ae_dist_addConst`; length structure; `dfgpsLem3_8`), `review/M0-survey-kpz-mathlib.md`.

No frozen anchor is involved: these are internal lemmas consumed later by the upper bounds (Prop 2.2) and by §5
(Lemmas 5.8, 5.14). Put them in new files under `LQGBallBdyDim/Internal/Sec2/` (and reusable, source-independent
pieces such as a weighted-length API under `LQGBallBdyDim/Infrastructure/`). Names in the `LQGBallBdyDim` namespace
(check for clashes, hard rule 12).

## Targets

1. **Deterministic core of Lemma 2.5 (AUTO-5 route, S1-20 recommended route).** Work deterministically with a
   continuous length metric `d` on ℂ (whatever the base's Weyl-scaling statement requires) and its Weyl modifications
   `e^{ξ f} · d` for continuous `f`. With `A` the round closed annulus `{r ≤ |w − c| ≤ ρ}` (S1-19: A is round), compact
   `K₁` in the bounded and `K₂` in the unbounded component of ℂ \ A, `φ : ℂ → [0,1]` continuous, `φ = 1` on `A`,
   `θ(x) := (e^{ξ x φ}·d)(K₁, K₂)`: for `0 ≤ x ≤ y`,
   `θ(x) ≤ θ(y) − (1 − e^{−ξ(y−x)}) e^{ξ y} d(∂_in A, ∂_out A)` and `θ(y) ≤ e^{ξ(y−x)} θ(x)`.
   Via weighted lengths `L_f(P) = ∫ e^{ξ f(P)} d len_d` and a near-minimizing curve (no geodesics). If the base
   defines Weyl scaling as an infimum over paths (Axiom III, `(1.14)`), derive the needed weighted-length facts from
   that definition directly: the S1-20 route needs only (a) `L_{yφ}(P|_{[τ,σ]}) = e^{ξy} len(P|_{[τ,σ]})` where φ ≡ 1,
   (b) `L_{xφ} ≤ L_{yφ}` pointwise for x ≤ y (φ ≥ 0), (c) a piece of a curve crossing A from ∂_in to ∂_out has
   `d`-length ≥ `d(∂_in A, ∂_out A)`. Find the base's exact definition first and design the minimal API around it.
2. **Consequences:** θ strictly increasing (when `d(∂_in A, ∂_out A) > 0`), locally Lipschitz, and
   `θ'(x) ≥ ξ e^{ξx} d(∂_in A, ∂_out A)` for Lebesgue-a.e. `x ≥ 0` (Rademacher in 1-D / Lebesgue differentiation of a
   monotone function; Mathlib has `MonotoneOn.ae_differentiableWithinAt`, `LipschitzWith.ae_differentiableAt` etc.).
   Prefer a form directly usable for the Lemma 2.4 change of variables: e.g.
   `volume {x ∈ [0,1] | θ x ∈ Icc (s − δ) (s + δ)} ≤ ENNReal.ofReal (2 δ / (ξ · d(∂_in A, ∂_out A)))`, which follows
   from the difference inequality in 1 without derivatives (θ(y) − θ(x) ≥ ξ (y − x) d(∂_in, ∂_out) for x ≤ y in [0,1],
   since e^{ξy}(1 − e^{−ξ(y−x)}) ≥ ξ(y−x)) — if this suffices for every later consumer (Lemma 2.4; §5 Lemmas 5.8/5.14
   use θ and θ'), say so; land both forms if cheap.
3. **Probabilistic form (Lemma 2.5 as printed):** a.s. for `D (h ω)` with `IsStrongLQGMetric γ D`, `h` a normalized
   whole-plane GFF (or GFF plus continuous), simultaneously for every continuous `φ` (Axiom III is simultaneous in f,
   S1-17/S1-20): the statements of 1–2 for `θ_ω(x) = (D (h ω + x φ))(K₁, K₂)`, using the base's Weyl-scaling theorem
   to identify `D (h + xφ)` with `e^{ξxφ}·D h` (find how the base states adding a continuous function to a `DistC`;
   KPZ `Internal/Reduction/WeylDim.lean`, `Normalize.lean` use it). `d(∂_in A, ∂_out A) > 0` a.s. (D is a metric
   inducing the Euclidean topology; ∂_in, ∂_out disjoint compacts).
4. **Lemma 2.4** (graph `lem:2.4`, S1-21, S1-22): for bounded open `V` with `0 ∉ closure V`, the disc `O = B_ρ(0)`,
   bump `φ` as in S1-19 (`def:bump-phi`), every `z ∈ V`: a.s., for all `s, δ > 0`,
   `volume {x ∈ [0,1] | D(h + xφ)(0, z) ∈ Icc (s−δ) (s+δ)} ≤ (2/ξ) δ / D_h(0, ∂O)` (S1-21: take r = 1/n and
   D_h(∂B_{1/n}, ∂O) ↑ D_h(0, ∂O)). The conditional-probability phrasing of the paper is Fubini over the product
   space (S1-22); land the Lebesgue-measure form, and the product-space/Fubini form if you get there (state joint
   measurability as a lemma if needed).

## Process

- Compile each file with `lake env lean <file>`; build the modules with `lake build LQGBallBdyDim.Internal.Sec2.<File>`.
  Check `df -h ~` first. Probe axioms for each public theorem
  (`python3 -I tools/leanprobe.py axioms <Module> <Decl>`).
- Use the full budget; land pieces as you go (1 → 2 → 3 → 4), each file compiling; do not stop after one helper.
  If the base lacks a length-structure lemma, prove it in `Infrastructure/` with a clean statement.
- Report per hard rule 10: files changed, approach, exact commands and output, `#print axioms` for every new public
  theorem, and precisely what remains unproved (with the exact Lean statement of each missing piece).
