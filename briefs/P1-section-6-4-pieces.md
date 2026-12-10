# Packet P1: §6.4 pieces — Lemmas 6.8–6.13 (probability bounds of the four field-part events) and the inclusion (6.35)

Project `~/lqg-ball-bdy-dim` (read `CLAUDE.md` and `briefs/_hard_rules.md` first; the hard rules there bind you).
Paper §6.4 (`source/paper.txt` L3378–~L3760): the decomposition of `E_{z,j} ∩ H^{out}_{z,j−1} ∩ H^{in}_{z,j}` into events
depending on the four parts of Lemma 6.7, `E^3_{z,j}` (6.22), Lemma 6.8, `E^{in}` (6.23?) and Lemma 6.10, `E^{out}` (6.25) and
Lemma 6.11, the mean-zero part `E^†` (6.26)–(6.31) and Lemma 6.12, the radial part `E^∘` (6.32)–(6.33) and Lemma 6.13, then
(6.34)–(6.37) and the inclusion `Ẽ_{z,j}(A,L) ⊂ E_{z,j}(A',L) ∩ H^{out}_{z,j−1}(A) ∩ H^{in}_{z,j}(A)`.
Audits `review/source-audit/S2.md`: **S2-F1/AUTO-3** (scales), **S2-F2/AUTO-4** (condition 6; the inclusion at (6.35) is where
F2 bites — use the AUTO-4 weakened condition 6), **S2-G6** (Lemma 6.7 application: a = 6ε_j/ε_{j−1}, b = 1/3, needs j large),
**S2-G9**, **S2-G10** (Lemma 6.13 Brownian estimate with drift; correct target S2-T8), **S2-G11** (order of constants
p₀ → A → L(A) → A'), **S2-G12** (condition-10 thresholds, union bound 7/8 + 7/8 ⇒ 3/4). Graph nodes in `DEPGRAPH.md`:
`lem:6.8` … `lem:6.13` and their `#` steps, `eq:6.14` … `eq:6.37`.

## Scope (what to land now; the final independence assembly waits)
The final step `P[Ẽ_{z,j}] ≥ (product)` uses Lemma 6.7 independence, which needs condition 7 to be measurable w.r.t. the
outer field — that redesign (trace-determined condition 7) is pending (see `review/plans/M4-frontier-notes.md`, last
section). So this packet lands everything else:
1. **Lean definitions** of `E^3`, `E^{in}`, `E^{out}`, `E^†`, `E^∘` (sets of fields or events, consistent with the S1 Lean
   events `LQGBallBdyDim/Internal/Sec4/{Events,CircleConds,MetricConds,HarmConds}.lean`; condition 7 enters through the
   parameter `c7` of `EvPar`/`cond7Ev` — keep it a parameter so the redesign can be plugged in), with measurability.
2. **Probability lower bounds**: Lemma 6.8 (`P[E^3] ≥ p₀(γ)` via `Internal/Sec6/Lemma61.lean` `lemma_6_1` (AUTO-11/AUTO-12
   form, radii 4,5,11/2,6 in units of ε_j) + translation/scale invariance: `Internal/Sec6/Lemma63Transport.lean`,
   `Lemma63Version.lean`), Lemma 6.9, Lemma 6.10, Lemma 6.11 (condition a = condition 7 via `Internal/Sec6/RN/Final.lean`
   `lemma_6_4` with r = 1/2, s = 1/3; state it for the `c7 := RN.cond7 …` instance and note the dependence), Lemma 6.12,
   Lemma 6.13 (Brownian estimate; the radial process is a two-sided BM: `Internal/Sec6/Lemma67.lean`; base circle-average BM
   facts). Constants in the order of S2-G11.
3. **The deterministic inclusion** `Ẽ_{z,j}(A,L) ⊆ E_{z,j}(A',L) ∩ H^{out} ∩ H^{in}` (6.35 ff.), pointwise.
4. **Small fix in `Internal/Sec4/Events.lean`**: `Ez0` lacks the paper's condition `|h_{ε₀}(z)| ≤ A` (paper.txt L1594).
   Add that conjunct and repair `measurableSet_Ez0` and any downstream proof; then remove the extra hypothesis `h0` from
   `Lemma414.lean`/`Lemma415*.lean` if it becomes derivable (or add a derived lemma beside them). This is the one existing
   Sec4 file you may edit; report every change.

## Process
- `df -h ~` first. New files under `LQGBallBdyDim/Internal/Sec6/Sec64/` (≤ 1500 lines each).
- Another worker adds files under `Infrastructure/GFF/CircleModes/` (circle-mode traces); do not touch them; never
  `lake clean`.
- Use the full budget; land 4 → 1 → 2 → 3 (4 is small and unblocks S3's hypothesis). Report per hard rule 10 (`#print axioms`
  for every new public theorem; base/KPZ theorems used), and list every place where a statement depends on the `c7`
  parameter or on an a.s. regularity hypothesis.
