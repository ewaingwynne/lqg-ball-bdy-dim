# M4 frontier notes (orchestrator; interface facts later packets must respect)

- **Lemma A.1** (`Infrastructure/GFF/WholePlaneMarkov.lean`: `IsMarkovDecomp`, `exists_markovDecomp`,
  `exists_markovDecomp_circle`): only for open `V` disjoint from the normalisation circle ∂𝔻 (base `MarkovFinal.lmLem2_1`).
  No consumer checked so far needs `V ∩ ∂𝔻 ≠ ∅`; a packet that does must stop and report.
- **Lemma 6.7** (`Internal/Sec6/Lemma67.lean`: `lemma_6_7`, `lemma_6_7_version`, `iIndep_four`): the lateral part
  `h − h_{|·|}(0)` is encoded by `latSigma h` (pairings with test functions of zero mean on every circle about 0), not as a
  `DistC`-valued variable. Consumers (§6.4 `E^†`, `eq:6.23`, Lemma 6.13) must show their events are `latSigma`-measurable,
  or formalise `σ(h − h_{|·|}(0)) = latSigma h`.
- **Lemma 2.4** (`Internal/Sec2/Lemma24.lean`) is stated with `O = B_ρ(0)` and `φ = 1` on `closedBall 0 ρ` (S1-19).
- **Lemma A.2** (`Infrastructure/GFF/CameronMartin*.lean`) for `φ : TestC` with zero circle average on ∂𝔻.
- Probabilistic Lemma 2.5/2.4 take `IsGFFPlusCont`; convert with `GM.isGFFPlusCont_of_isWholePlaneGFF`.

## AUTO-11 (Lemma 6.1 / condition 3)
Condition 3 of `E_{z,j}` in Lean: `Blueprint.internalDiam (D (h ω)) (sphere z (11*ε_j/2)) (annulus z (5*ε_j) (6*ε_j))
≤ (1/100) * D_h(∂B_{4ε_j}(z), ∂B_{5ε_j}(z))`. Lemma 6.1 in Lean: `0<a<b<r<c`, `δ>0` ⇒ positive probability of
`internalDiam (D_h) (sphere 0 r) (annulus 0 b c) ≤ δ D_h(∂B_a, ∂B_b)`. No disconnecting paths anywhere.
