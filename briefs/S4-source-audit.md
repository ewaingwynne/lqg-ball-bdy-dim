# Source audit S4 — §6.1–6.3, Appendix A, and the cited inputs, tex:L2655–L2895 and tex:L3145–L3232

Read `briefs/_source_audit_common.md` first; it applies in full.

Range: Lemma 6.1 (short disconnecting path with positive probability; "since D_h induces the Euclidean
topology there is C with P[E_C] > 0"; the shift h + ξ⁻¹ log(δ/C²) φ and mutual absolute continuity — is φ
of finite Dirichlet energy and mean zero on ∂𝔻 as Lemma A.2 requires?), Lemmas 6.2, 6.3 (internal
diameters of annuli from DFGPS square diameters; the dyadic chaining; the exponent η; the field
h − h_{|·−z|}(z) in Lemma 6.3), Lemmas 6.4, 6.5, 6.6 (uniform RN bounds over the harmonic family
F(A, r); the representation of M̊_f^s via (h̊, ψf)_∇; Borell–TIS/[AT07 Thm 2.1.1] for sup over f ∈ F —
is F compact in the needed sense, is the sup measurable?), Lemma 6.7 (radial/lateral independence via
[DMS14 Lemma 4.9]), Appendix A (circle-average facts, Lemma A.1 = [GMS19 Lemma 2.2], Lemma A.2 = [MS17
Prop 2.9]).
Cited inputs — for each, locate the exact statement in the pinned secondary source, compare with how the
paper uses it, and check hypotheses at every use: [DFG+19] Prop 3.1, Prop 3.9, Lemma 3.20, Thm 1.7;
[GP19b] Prop 2.5; [HMP10] Prop 2.1; [MWW16] Prop 4.8; [GMS19] Lemma 2.2; [MS17] Prop 2.9 and §2.2;
[DMS14] Lemma 4.9; [DS11] §3.1; [MP10] Thm 4.27 (book, not pinned: state the version used); [AT07]
Thm 2.1.1 (book: state the version used). For dependency-provided inputs give the base/KPZ name from the
surveys and any mismatch between the Lean form and the use.
