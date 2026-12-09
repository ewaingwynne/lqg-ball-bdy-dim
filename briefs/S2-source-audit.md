# Source audit S2 — §4 (short-range events) and §6.4 (probability of each condition), tex:L1128–L1825 and tex:L2896–L3144

Read `briefs/_source_audit_common.md` first; it applies in full.

Range: §4.1 the definitions (ε_j factorial sequence, every condition 1–… of E_{z,j}, H^in_{z,j},
H^out_{z,j}, 𝓔^n(z); Remarks 4.1, 4.2, 4.7 — do they state anything used later?), Lemma 4.3 (E_{z,j}
measurable w.r.t. σ((h − h_{ε_{j−1}}(z))|_{annulus}) — check every condition really depends only on that
field; circle averages at the outer radius; D_h-quantities via locality), Lemma 4.4 (harmonic functions on
a Jordan domain; exact hypotheses), Lemmas 4.5, 4.6 (the fields h^out, h^in, "viewed modulo additive
constant"), Prop 4.8 (constants A, L depending only on α, γ; check the quantifier order of parameters),
§4.2 Lemmas 4.9–4.13 (one-point and two-point estimates; the multiscale conditioning: which σ-algebras,
the Markov property at each scale, RN bounds from Lemma 6.4 with the family of harmonic functions;
products of conditional probabilities; the two-point case |z − w| ∈ [ε_{m+1}, ε_m] and the scales that
are shared or independent; whether centres must avoid the unit circle where h₁(0) = 0), §4.3 Lemmas 4.14,
4.15 (deterministic estimates on 𝓔^n(z): thickness h_r(z) = (α + o(1)) log r⁻¹ for all r ∈ [ε_n, ε_0],
the distance bounds; the functions χ, χ̃_K and their claimed properties), and §6.4 (proof of Prop 4.8:
Lemmas 6.8–6.13, the GFF split, each condition's probability; constants p₀, A).
Pay special attention to: the factorial rate of ε_n and every place where "ε_n/ε_{n−1} → 0 fast enough"
is used; whether o_j(1) errors are uniform in z; independence claims across annuli (Lemma 6.7 type) and
conditional-probability manipulations that a Lean proof must make with regular conditional laws or with
explicit Markov decompositions.
