# Packet F1 (Fable): Markov harmonic part = circle-mode series; trace-determined condition 7; Lemma 4.4

Project `~/lqg-ball-bdy-dim` (read `CLAUDE.md` and `briefs/_hard_rules.md` first; the hard rules there bind you).
This is the hardest open design point of the lower-bound proof; two Sonnet packets stopped short of it. Read first:
`review/plans/M4-frontier-notes.md` (last two sections), `review/plans/G3-cond7-design.md`, `review/plans/S1-events-design.md`
(final status), and paper Lemma 4.4 (`source/paper.txt` L1458–L1470), condition 7 (L1365–L1372, purpose L1426–L1430),
Lemma 4.11 (L1705–~L1800, (4.16)–(4.17)), Lemma 6.11 and (6.25) (L3560–L3582). Audits `review/source-audit/S2.md` S2-Q1,
S2-G1(a), S2-G2, S2-G4, S2-G5; `review/source-audit/S4.md` S4-05, S4-G7.

## The problem
Condition 7 of `E_{z,j}` must be (i) a measurable set of fields, (ii) of probability ≥ 1 − p₀/500 for L large (Lemma 6.11 via
Lemma 6.4), (iii) usable in the comparison (4.17): on it, for every f in the class F_A, the RN derivative of
Law((h̊ + f)|_{B_{1/3}}) w.r.t. Law(X|_{B_{1/3}}) at the field lies in [L⁻¹, L], and (iv) **determined a.s. by the field on an
outer collar of ∂B_{1/3}** (and on an inner collar) — (6.25) puts it into `E^out`, which must be measurable w.r.t. the field
outside B_{ε_{j−1}/3} for the Lemma 6.7 independence. The landed `RN.cond7 lo hi L` (G3, `Internal/Sec6/RN/`) satisfies
(i)–(iii) but not (iv): its sandwich bounds come from Gaussian majorants of pairings inside the ball. All at unit scale
(B_1 = 𝔻 for the zero-boundary field, s = 1/3, r = 1/2), then transported to (z, ε_{j−1}).

## Landed tools
- G3/GM1 `Internal/Sec6/RN/`: `Sandwich.lean` (`sandVersion`, `goodSet`, `exists_L_measure_compl_le`), `Abstract65.lean`
  (`lemma_6_5_abstract`, free base measure), `PlaneAC.lean` (`plane_mutually_ac`, `harmCut`, `shiftSub`), `Lemma65.lean`
  (`GaussMajorant`, `harmClass`), `Majorant*.lean`, `Comparison.lean` (`freezing`, `shiftKernel`, `comparison_4_17`),
  `Final.lean` (`lemma_6_4`, `lemma_6_5`, `comparison_4_17_final`).
- GT1 circle modes: `Infrastructure/GFF/CircleModes/*`, `Internal/Sec4/Modes/*` — `ae_tendsto_circlePairN`,
  `cov_cmode`/`var_cmode` (Var cmode_k = 1/k), `exists_continuous_circlePair`, `exists_measurable_circlePair_closed`
  (determined by the closed annulus field, either side), `ae_mode_growth`, `harmonicOnNhd_harmBall`.
- S1 `Internal/Sec4/HarmPart.lean` (`circlePair`, `cmode`, `smode`, `harmBall`), `Events.lean` (`cond7Ev` with parameter `c7`,
  `EvPar`), `Lemma43Ball.lean` (`aeEventIn_cond7_ball`).
- Markov: `Infrastructure/GFF/WholePlaneMarkov.lean` (`IsMarkovDecomp`, `exists_markovDecomp`, `indepFun`, `zeroBoundary`,
  `determined`), zero-boundary CM `Infrastructure/GFF/ZeroBoundaryCM.lean`; Lemma 6.7 `Internal/Sec6/Lemma67.lean`.

## Deliverables (new files under `LQGBallBdyDim/Internal/Sec6/Trace/`, ≤ 1500 lines each)
1. **Markov identification** (GT1's open target 5): for `IsMarkovDecomp P h (ball z ρ) hhar hz` (ball disjoint from ∂𝔻),
   a.s. `hhar ω = harmBall (h ω) z ρ` on `ball z ρ` (fix the k = 0 constant: mean value = circle average at radius ρ).
   Suggested route avoiding "no singular mass on the circle": for r < ρ, modes of h at radius r split into modes of hhar
   (= (r/ρ)^k·coefficient, harmonic) plus modes of hz; show the hz modes at radius r → 0 in L² as r ↑ ρ (zero-boundary
   covariance on the disc, or via Var(h-mode) = 1/k and independence), then continuity in r of the h-modes (GT1) gives the
   coefficients. Choose any correct route.
2. **Trace-determined condition 7.** A measurable `cond7T A L` (a set of fields on 𝔻 or on B_{1/2}, or of harmonic functions
   composed with `harmBall · 0 (1/3)`) with (ii), (iii), (iv). Natural design: by (1) and the Markov property on B_{1/3},
   Law((h̊+f)|_{B_{1/3}}) and Law(X|_{B_{1/3}}) are (harmonic part) ⊕ (independent zero-boundary GFF on B_{1/3}, same law), so the
   RN derivative is a function of the harmonic part `y = harmBall x 0 (1/3)`; redo the G3 sandwich at the level of the laws of
   harmonic parts (Gaussian majorant of the CM pairing as a function of the boundary trace / of the field on a collar), giving
   versions `M_f(y)` and `cond7T := {x | ∀ f ∈ F_A, L⁻¹ ≤ M_f(harmBall x) ≤ L}`. Prove (iv) from GT1 collar locality.
   Alternatively prove `RN.cond7` is a.e. equal to a trace-measurable event — any route meeting (i)–(iv).
3. **Lemma 4.4** in the form the consumers use (Ū ⊂ 𝔻, S2-F3; U = B_{1/3} suffices): the RN derivative of
   Law((h̊ + f)|_U) w.r.t. Law(h|_U) has a version that is a measurable function of the trace (harmonic part on U).
4. **Consumer interfaces**: (4.17) comparison for `cond7T` (as `comparison_4_17_final`), `P[cond7T A L] ≥ 1 − ε` for L large
   (as `lemma_6_4`), and the transport to (z, ε_{j−1}) (`Internal/Sec6/Lemma63Transport.lean`, `Lemma63Version.lean`).
If (2) needs a weaker form of (iv) (e.g. "a.s. equal to an outer-collar-measurable event"), that is fine — state exactly what.

## Process
- `df -h ~` first. Compile with `lake env lean <file>`; build with `lake build <Module>`.
- Another worker writes `Internal/Sec6/Sec64/` and may edit `Internal/Sec4/Events.lean`; do not touch those; new files only;
  never `lake clean`.
- Use the full budget. Write a short design note `review/plans/F1-trace-cond7-design.md` first. Report per hard rule 10:
  files, approach, commands and output, `#print axioms` for every new public theorem, base/KPZ theorems used (hard rule 13),
  exact statements of anything left open.
