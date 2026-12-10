# Packet A2: annulus Markov identification, Lemmas 4.5 and 4.6, discharge of hMout/hMin

Project `~/lqg-ball-bdy-dim` (read `CLAUDE.md` and `briefs/_hard_rules.md` first; the hard rules there bind you).
Read: paper §4.1 L1480–L1600 (the decompositions `h − h_{ε_j}(z) = h^out + 𝔥^out = h^in + 𝔥^in` on `A_{ε_j/3,ε_j}(z)`,
Lemmas 4.5 and 4.6, the events (4.6)), `review/plans/F1-trace-cond7-design.md`, `review/plans/M4-frontier-notes.md`, and
the landed Lean:
- `Internal/Sec4/HarmExt.lean` (`harmOutExt`, `harmInExt`: the Laurent mode series of 𝔥^out and 𝔥^in, including the
  `log` term), `Internal/Sec4/Modes/ModeSeries.lean` (`ae_harmOutExt_apply`, `ae_harmInExt_apply`),
  `Internal/Sec4/HarmConds.lean` (`fieldOut`, `fieldIn`, `Hout`, `Hin`).
- `Infrastructure/GFF/CircleModes/*` (GT1: circle modes, collar locality, continuous version).
- `Internal/Sec6/Trace/*`: this is the template. F1/P2 proved the ball case: `MarkovModes.lean`
  (`ae_traceIn_harm_eq_bdy_of_moments`, `ModeMoments`), `HarmBallIdent.lean` (`ae_harm_eq_harmBall`),
  `CentreMarkov.lean` (`ae_harm_eq_harmBall_at`), `MarkovAffine.lean` (`IsMarkovDecomp.affineComp`).
- `Internal/Sec6/Sec64/InclusionCond10.lean` (`cond10_ae_of_markov`, with hypotheses `hMout` and `hMin`),
  `Sec64/Defs.lean` (`outCircSigma`, `innerAnnSigma`), `Internal/Sec4/Events.lean` (`annTrace`, `annTraceSigma`).
- The base Markov decomposition `exists_markovDecomp` (`MarkovFinal.lmLem2_1`) for open sets V.

## Deliverables (new files only, under `Internal/Sec6/Trace/` and `Internal/Sec6/Sec64/`, ≤ 1500 lines each)
1. **Annulus identification.** Take `V = annulus z a b` with `0 < a < b` and an `IsMarkovDecomp` of the whole-plane GFF on
   V. Prove that a.s. the harmonic part on V equals `h_b(z) + 𝔥^out + 𝔥^in`, normalised as in HarmExt: the harmonic
   function whose circle traces on `∂B_a(z)` and `∂B_b(z)` are those of h.
   - Route as in F1. The zero-boundary part has vanishing circle modes at both boundary circles: collar argument at the
     inner circle and at the outer circle. A harmonic function on an annulus is determined by its modes at two radii
     (Laurent: `a_k r^k + b_k r^{−k}` and `a_0 + b_0 log r`), so the modes match.
   - Transport the centre to 0 with `IsMarkovDecomp.affineComp`, as P2 did.
2. **Lemma 4.5** at scale `ε = ε_j`, centre z.
   - Statement: `h^out_{z,j}|_{A_{ε/3,ε}}` is conditionally independent of `(h − h_ε(z))|_{ℂ∖A_{ε/3,ε}(z)}` given the trace on
     `∂B_{ε/3}(z)`; likewise `h^in` given the trace on `∂B_ε(z)`.
   - State it in the form that is consumed: for an event `G` measurable in `fieldOut z j` (resp. `fieldIn z j`), the
     conditional expectation given any σ-algebra between the trace σ-algebra and the outside σ-algebra equals the
     conditional expectation given the trace, a.e.
3. **Lemma 4.6.** `Hout p z j` and `Hin p z j` are determined, modulo null sets, by `(h − h_{ε_j}(z))|_{A_{ε_j/3,ε_j}(z)}`.
   Use the a.s. locality style of `Internal/Sec4/Lemma43*.lean` (`aeEventIn`).
4. **Discharge hMout and hMin.** Prove both, and then `cond10_ae` (the conclusion of `cond10_ae_of_markov` with the
   hypotheses removed), in a new file `Sec64/InclusionCond10Final.lean`.
   - `hMout` concerns `Hout p z (j−1)`: Lemma 4.5 at scale `ε_{j−1}`, with `outCircSigma z j` the inner trace and the
     ε_j-trace lying outside `A_{ε_{j−1}/3, ε_{j−1}}`.
   - `hMin` concerns `Hin p z j`: Lemma 4.5 at scale `ε_j`. `innerAnnSigma z j` is the field on `A_{ε_j, 6ε_j}`, which
     contains the ε_j-trace by collar locality and lies outside the annulus.
   - Mind the different centrings (`centerAt (epsJ j)` vs `centerAt (epsJ (j−1))`). They differ by a circle average that
     is measurable for both σ-algebras.

## Process
- `df -h ~` first. Compile with `lake env lean <file>`; build with `lake build <Module>`.
- Another worker (Q1) is writing new files in `Internal/Sec4/Sec42/`. Do not touch that directory.
- Create new files only. If an existing file must change, report it instead. Never `lake clean`.
- Land 1 → 4 in order. Report per hard rule 10: `#print axioms` for every new public theorem via `tools/leanprobe.py axioms`,
  and the base/KPZ theorems used. Give exact statements of anything left open.
