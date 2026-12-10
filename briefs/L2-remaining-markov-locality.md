# Packet L2: discharge `Prop48C10`, `Prop48HHLoc`, `Meas410`, `HoutHinMarkov`

Project `~/lqg-ball-bdy-dim` (read `CLAUDE.md` and `briefs/_hard_rules.md` first; the hard rules there bind you).

## State
- `Internal/Sec6/Sec64/Prop48Main.lean` (P4): `prop_4_8_of_cond10` gives `Prop48Lower` under three hypotheses:
  `Prop48DagLoc`, `Prop48HHLoc` and `Prop48C10`. Another worker (E1) is proving `Prop48DagLoc` in `Sec64/Dag*.lean`.
- `Internal/Sec6/Sec64/InclusionCond10Final.lean` (A2, commit 6df4af2) proves `cond10_ae` for `IsNormalizedWPGFF id μ`.
  The supporting files are `Internal/Sec6/Trace/Annulus*.lean`:
  - `lemma45_in`, `lemma45_out`, `hMin_of`, `hMout_of`;
  - `exists_condExp_eq_comp`;
  - `ae_identity_in/out`;
  - `AnnulusLemma46` (null-measurability of `Hin`/`Hout`);
  - `modeVar_centerAt`, which currently needs `IsNormalizedWPGFF`.
- `Internal/Sec4/Sec42/*` (Q1): the lower bounds of Lemmas 4.9–4.12 take two hypotheses.
  - `Meas410` (`Locality.lean`): (4.10), the locality of `Enm` in the field of the ε_{m−1}-centred field on
    `annulus z ε_n ε_{m−1}`, and of `En` in the field on `annulus z ε_n ε_0`.
  - `HoutHinMarkov` / `HoutHinMarkovAll` (`Lemma411.lean`, `Lemma410.lean`): the paper's steps (4.18)–(4.22).
  - `Prop48Consume.lean` (P4) feeds Prop 4.8 into them.
- Paper: §4.1 L1480–L1600 (Lemmas 4.5, 4.6), §4.2 proof of Lemma 4.11 (L1705–L1815).

## Deliverables (new files under `Internal/Sec6/Sec64/` or `Internal/Sec4/Sec42/`, ≤ 1500 lines each)
1. **`Prop48C10 γ Dm`.** It quantifies over any `h` with `IsWholePlaneGFF h P` and `μ = P.map h`, while `cond10_ae` needs
   `IsNormalizedWPGFF id μ`. Two routes:
   - (a) generalise: `modeVar_centerAt` and the chain may need only `IsWholePlaneGFF` (A2's guess: the `ModeFactsAt`
     lemmas need it only for the k = 0 mode), plus the transfer from `h` to `id` under `P.map h`;
   - (b) narrow: `prop_4_8_of_cond10` only ever applies `hC10`/`hHH` to normalized fields, because `Prop48Lower`
     quantifies over normalized h. Check this. If so, you may edit `Prop48Main.lean` (and `Prop48Consume.lean` if
     needed) to weaken `Prop48C10` and `Prop48HHLoc` to `IsNormalizedWPGFF`. Nobody else edits those two files.
   Choose (b) if (a) is not quick.
2. **`Prop48HHLoc`:** `h⁻¹'(Hout ∩ Hin)` at `j−1` is an a.s. event of `outSig h z j`, the ε_{j−1}-centred field on
   `A_{ε_{j−1}/3, ε_{j−1}}(z)`. This is Lemma 4.6.
   - Write the metric parts as functions of the centred field on the annulus, using metric locality with the
     continuous `harmOutExt`/`harmInExt`.
   - These are mode series of the circle traces, determined by the field on collars inside the closed annulus. Use
     GT1 collar locality, `Infrastructure/GFF/CircleModes/*`; the traces are on the annulus's boundary circles.
   - Write the circle-average conjuncts on rational radii as functions of that field.
   - Templates: `Internal/Sec4/Lemma43*.lean`, `Sec64/Prop48InMetric.lean`, `Sec64/Prop48OutBase.lean`.
3. **`Meas410`** for every normalized h with `c7 := Trace.c7can p.A L`, as a theorem `meas410 … : Meas410 p (P.map h) … P h`.
   - Use `Trace.lemma_4_3` (locality of each `Ezj`) and the locality of `Ez0`.
   - Recentring: a circle average at a radius inside the annulus is measurable for the field on the annulus.
   - Take finite intersections.
4. **`HoutHinMarkovAll`** for normalized h and `c7can`. These are (4.18)–(4.22): on `E_{z,m}`, the conditional probability
   of `H^out_{z,m} ∩ H^in_{z,m}` given the outside is ≥ 1/4.
   - Ingredients: condition 10, Lemma 4.5 (`lemma45_in/out`), and the locality of `E^n_{m+2}(z) ∩ E_{z,m+1}`.
   - Read Q1's `HoutHinMarkov` definition and the paper's proof of Lemma 4.11.
5. **Wrappers:** `prop_4_8_of_dag` (only `Prop48DagLoc` left), and `lemma_4_9_lower_of_dag`, `lemma_4_10_of_dag`
   (only `Prop48DagLoc` left, no `Meas410`/`HoutHinMarkov`).

## Process
- `df -h ~` first. Compile with `lake env lean <file>`; build with `lake build <Module>`.
- E1 is writing `Sec64/Dag*.lean`. Do not touch those.
- New files only, apart from the edit to `Prop48Main.lean`/`Prop48Consume.lean` allowed in 1(b). Never `lake clean`.
- Never put `sorry` in a file under `LQGBallBdyDim/`, even temporarily; drafts go in `.lake/probes/`.
- Land in the order 1, 2, 5 (partial: `prop_4_8_of_dag`), 3, 4, then the rest of 5. Report per hard rule 10: `#print axioms`
  for every new public theorem via `tools/leanprobe.py axioms`, and the base/KPZ theorems used. Give exact statements of
  anything left open.
