# Packet L1: §5 lemmas that do not need Prop 4.8 — Lemmas 5.6, 5.8, 5.15, 5.7, 5.14 (and 5.13 as far as it goes)

Project `~/lqg-ball-bdy-dim` (read `CLAUDE.md` and `briefs/_hard_rules.md` first; the hard rules there bind you).
Paper §5 (`source/paper.txt` L2193–L2826): set-up (5.1)–(5.6) (the events `G_{z,n}`, `𝒢^n(z) = E^n(z) ∩ G_{z,n}`, `F_C`,
β, s > S, Notation 5.4 `E^n(z; h + f)`), Lemmas 5.6 (L2329), 5.7 (L2360), 5.8 (L2370, θ mechanics), 5.13 (L2558), 5.14
(L2576), 5.15 (L2621–L2660). Audit `review/source-audit/S3.md`: **S3-02, S3-03** (statement hygiene, measurability of
`G_{z,n}`), **S3-04** (Lemma 5.6 condition by condition), **S3-05** (θ mechanics), **S3-08** (Lemma 5.14 hypothesis and
constants), **S3-11, S3-12** (Lemma 5.13 and the "remove one variable" identity), **S3-13** (geometry needs m ≥ 5),
**S3-14** (Lemma 5.15). Rulings `ERRATA.md`: AUTO-3, AUTO-4, **AUTO-11** (condition 3 = internal-diameter form; its use in
Lemma 5.15 (∗) is spelled out in AUTO-11), AUTO-8.

## Lean context
Events of packet S1 (`LQGBallBdyDim/Internal/Sec4/`: `Events.lean` `EvPar`, `Ezj`, `Ez0`, `Enm`, `En` — a field `f : DistC`
belongs to the event; Notation 5.4 is just `f + xφ` as a `DistC`; `Scales.lean` bump `φ` (`bumpPhi`?) and `φ_{z,j}`),
a.s. regularity (`AeGood.lean`, `AeLemmas.lean`: `ae_mem_goodSet`, `ae_lemma_4_14`, `ae_lemma_4_15`), Lemmas 4.14/4.15
(`Lemma414.lean`, `Lemma415*.lean`), Weyl scaling `IsStrongLQGMetric.weyl`, condition 7 still a parameter `c7`.
U2/U3/U4's random-shift tools for "X uniform on [0, R] independent of h": `Internal/Sec2/Lemma26.lean`,
`Infrastructure/GFF/CameronMartinRandomShift.lean` (`randomShift`, `measure_randomShift_le_rpow`), `Internal/Sec2/Prop22.lean`.

## Deliverables (new files under `LQGBallBdyDim/Internal/Sec5/`, ≤ 1500 lines each)
1. **Lemma 5.6** (deterministic: for K large in terms of R, α, γ, f ∈ E^n(z) ⇒ f + xφ_{z,1} ∈ E^n(z) for all x ∈ [0, R]) —
   state pointwise for fields in `goodSet`/with the a.s. regularity you need, then an a.s. version.
2. **Lemma 5.8** (θ(x) := D_{h+xφ_{z,m}}(0, B_{ε_n}(z)): monotonicity, the derivative bounds (5.12)–(5.17)/(5.29) on the event),
   pointwise.
3. **Lemma 5.15** (on `E^{m,m}(z)` there is δ > 0 such that no near-geodesic from u to v outside B_{6ε_m}(z) enters
   B_{4ε_m}(z)), with AUTO-11's internal-diameter condition 3 (crossing of ∂B_{11ε_m/2}(z) before τ and after σ).
4. **Lemma 5.7 and Lemma 5.14** (conditional probability given h, over X uniform, via the θ estimates + Fubini; the
   explicit Lebesgue-measure-of-a-level-set argument (5.29)–(5.30)).
5. **Lemma 5.13** as far as it goes without the Prop 4.8 / Lemma 4.10 inputs (S3-11/12/13); report what remains.

## Process
- `df -h ~` first. Compile with `lake env lean <file>`; build with `lake build <Module>`.
- A Fable worker writes `Internal/Sec6/Trace/`; do not touch it; never `lake clean`. Do not edit existing files outside
  `Internal/Sec5/` (if a Sec4 lemma is missing, add it in a new Sec5 file or report).
- Use the full budget; land 1 → 5. Report per hard rule 10 (`#print axioms` for every new public theorem; base/KPZ theorems
  used) and exact statements of anything left open.
