# Packet P4: Proposition 4.8 (the (6.34)/(6.35) assembly), proving `Prop48Lower`

Project `~/lqg-ball-bdy-dim` (read `CLAUDE.md` and `briefs/_hard_rules.md` first; the hard rules there bind you).
Read: paper §6.4 (`source/paper.txt` L3387–L3620: Lemma 6.7, the decomposition into `E^in`, `E^out`, `E^†`, `E^∘`, (6.34),
(6.35)), audit `review/source-audit/S2.md` (S2-F1, S2-G6, S2-G11, S2-G12), `review/plans/M4-frontier-notes.md` (the
Lemma 6.7 / `latSigma` interface note) and the landed Lean:
- **Target:** `Internal/Sec4/Sec42/Prop48Def.lean` `Prop48Lower p L`. Prove it for the right A and L. Prop 4.8 says
  A, L exist depending only on (α, γ) and the statement holds for every K ≥ A. So the theorem should read:
  `∃ A₀ L₀, ∀ p, p.γ = γ → p.D = Dm → p.A = A₀ → A₀ ≤ p.K → … Prop48Lower p L₀`, with the exact quantifier shape your
  choice as long as it is consumable by `lemma_4_9_lower_of_prop48`, `lemma_4_10`. Check those consumers.
- **Lemma 6.7:** `Internal/Sec6/Lemma67.lean` (`lemma_6_7`, `lemma_6_7_version`, `iIndep_four`). The lateral part is
  `latSigma`, so the `E^†` event must be shown `latSigma`-measurable.
- **The four events and their probabilities:** `Internal/Sec6/Sec64/*`.
  - `Defs.lean`: `Ein`, `Eout`, `Ecirc`, `EdagΩ`.
  - `lemma_6_10` (`Ein`), `lemma_6_11` (`Eout` with `c7can`, constants p₀ → A₀ → L₀(A)), `lemma_6_12` (`E^†`),
    `lemma_6_13` (`E^∘`, gives `(ε_j/ε_{j−1})^{α²/2+o(1)}`), and `lemma_6_8` (used for `E_{z,0}` and condition 3).
- **The inclusion (6.35):** `Inclusion.lean` (`incl_cond1`, `incl_cond2`, `cond4_mono`, …), `InclusionCond6.lean`
  (`incl_cond6_ae`), `InclusionCond10.lean` (`cond10_ae_of_markov`, with hypotheses `hMout`/`hMin`), `Edag.lean`,
  `Cover.lean`, `Lemma63Major.lean`.
  - Another worker (A2) is proving `hMout`/`hMin` in a new file `Sec64/InclusionCond10Final.lean` (`cond10_ae`).
  - Until it lands, carry them as explicit hypotheses of a conditional helper with a distinct name
    (`prop_4_8_of_cond10` or similar). Make the final step a one-line instantiation once `cond10_ae` exists.
  - If `InclusionCond10Final.lean` appears in the tree and builds while you work, use it and state the unconditional
    theorem as well.

## Deliverables (new files `Internal/Sec6/Sec64/Prop48*.lean`, ≤ 1500 lines each)
1. **Rescaling and independence.** Apply Lemma 6.7 to `h̃ = h(ε_{j−1}·+z) − h_{ε_{j−1}}(z)` (`isNormalizedWPGFF_rescaledField`)
   with `a = 6ε_j/ε_{j−1}` and `b = 1/3`. Show that `Ein`, `Eout`, `E^†` and `E^∘` are (a.s.) measurable for the four
   σ-algebras of Lemma 6.7, and hence `P[∩] = ∏ P`.
2. **The inclusion (6.35):** a.s. `Ein ∩ Eout ∩ E^† ∩ E^∘ ⊆ E_{z,j} ∩ H^out_{z,j−1} ∩ H^in_{z,j−1}`. This collects the
   P1 inclusion pieces condition by condition, uses `cond10_ae(_of_markov)`, and checks the parameter relations
   (`inclA2`, `p.K ≥ p.A`).
3. **The bound (4.11)** for all `j ≥ 1`, in the `Prop48Lower` shape with ζ-loss and the S2-F1 absorption of small j.
   Also `P[E_{z,0}] ≥ b`.
4. **The theorem** `prop_4_8` (or `prop_4_8_of_cond10` until `cond10_ae` exists), with constants in the order p₀ → A → L.
   Then feed it to `lemma_4_9_lower_of_prop48` and `lemma_4_10` to get versions without the `Prop48Lower` hypothesis.
   `Meas410` and `HoutHinMarkov` may still remain as hypotheses there; another packet discharges them.

## Process
- `df -h ~` first. Compile with `lake env lean <file>`; build with `lake build <Module>`.
- A2 is concurrently writing `Internal/Sec6/Trace/Annulus*.lean` and `Sec64/InclusionCond10Final.lean`. Do not touch
  them.
- Create new files only. If an existing file must change, report it instead. Never `lake clean`.
- Report per hard rule 10: `#print axioms` for every new public theorem via `tools/leanprobe.py axioms`, and the base/KPZ
  theorems used. Give exact statements of anything left open.
