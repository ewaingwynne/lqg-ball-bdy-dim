# Source audit S3 — §5 (long-range events and the dimension lower bound), tex:L1826–L2654

Read `briefs/_source_audit_common.md` first; it applies in full.

Range: G_{z,n}, 𝓖^n(z), β; Props 5.1 (one-point), 5.2 (two-point), 5.3 (truncated one-point), with the
constants S = S_A(α,γ), s > S, K = K(s,α,γ), C, R and their order of choice (note: Thm 1.1/1.2 are for
EVERY s > 0, while §5 works with s > S — find where the reduction from general s to large s happens, e.g.
by scaling, and check it); §5.1 Lemmas 5.4–5.10 (the event F_C (5.6), θ(x) := D_{h+xφ_{z,1}}(0, B_{ε_n}(z)),
θ′ lower and upper bounds, the conditional probability given h with X uniform on [0,R], the R-shifted
parameters in 𝓔^n so that 𝓔^n(z) for h implies a variant for h + Xφ; the RN derivative between h and
h + Xφ); §5.2 Lemmas 5.11–5.15 (two bumps φ_{z,1}, φ_{w,m+2}, X_z, X_w; Lemma 5.12/5.13 geodesics from 0 to
B_{ε_n}(z) avoid the support of φ_{w,m+2}; the joint density of (D(0,z), D(0,w)); every case of m);
§5.3 perfect points, Z_n (Remark on its choice), Lemmas 5.16, 5.18 (perfect points lie in
∂𝓑_s ∩ T^α ∩ T̂^α — check the circle-average continuity input [HMP10 Prop 2.1] and the metric-thickness
input), Prop 5.19 (Frostman measure with positive probability via [MWW16 Prop 4.8]: transcribe exactly
what MWW16 Prop 4.8 states and check its hypotheses are verified, including the factorial ε_n and the
cells/balls structure; [MP10 Thm 4.27]), Prop 5.20 (the esssup lower bounds for every s > 0; the step to
dim^γ via [GP19b Prop 2.5]; α = ξ and α = γ for Thm 1.1). Under ruling R2 the lower bound must hold on a
MEASURABLE event of positive probability: check that the proof provides one (e.g. limsup of measurable
events) and say exactly which.
