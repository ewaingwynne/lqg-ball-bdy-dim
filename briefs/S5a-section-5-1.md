# Packet S5a: §5.1 — Lemma 5.6 uniform in z, Lemmas 5.5, 5.9, 5.10, Propositions 5.1 and 5.3

Project `~/lqg-ball-bdy-dim` (read `CLAUDE.md` and `briefs/_hard_rules.md` first; the hard rules there bind you).
Read: paper §5 preamble and §5.1 (`source/paper.txt` L2192–L2520). Audit `review/source-audit/S3.md`, items:
- S3-01: order of constants (α,γ) → A, L → S = S_A → s > S → R(s) → K(R) ≥ max{A, Ae^{ξR}, A + R(1 ∨ (φ,φ)_∇)}.
- S3-02: statement hygiene. C > 1 → C > 0 by monotonicity; rates `r n → 0`.
- S3-03: measurability.
- S3-04: Lemma 5.6.
- S3-05: Lemmas 5.7 and 5.8.
- S3-06: Lemma 5.5, the RN derivative `M_X = exp(−X(h̃,φ)_∇ + ½X²(φ,φ)_∇)` (only the lower bound `M_X ≥ e^{−RK}` is needed),
  and `F_C(h̃) = F_C(h)`.
- S3-07: uniformity of Lemma 5.10 in z ∈ A_{1/4,1/3}(0).

## Landed Lean to use
- `Internal/Sec5/*`:
  - `Basic.lean`: `Gzn`, `FC`, `shiftBy`, `lintegral_shift_eq`.
  - `lemma_5_7`, `lemma_5_8`, `lemma_5_14_det`, `lemma_5_15_det`.
  - `Lemma56*.lean`: `ae_lemma_5_6`, `lemma_5_6_det`, `dirSelf`.
  - The Cameron–Martin lemma A.2: `Infrastructure/GFF/CameronMartin*.lean`.
- `Internal/Sec4/Sec42/*`: `lemma_4_9_upper`, `lemma_4_9_lower_of_prop48`, `Prop48Def.lean`. P4's
  `Sec64/Prop48Consume.lean` has `lemma_4_9_lower_of_cond10`.
- `Internal/Sec4/Lemma415*.lean`, `AeLemmas.lean`: Lemma 4.15, giving `S_K`.
- Another worker (L2) is writing `prop_4_8_of_dag` and `lemma_4_9_lower_of_dag`, the Lemma 4.9 lower bound with only the
  E† hypothesis left. E† is now proved (`Sec64/DagMain.lean` `prop48DagLoc`). If L2's files exist and build when you need
  them, use them. Otherwise state your results conditional on the exact hypotheses of the best available Lemma 4.9 lower
  bound, with distinct `_of_…` names, so the final instantiation is one line.

## Deliverables (new files under `LQGBallBdyDim/Internal/Sec5/`, ≤ 1500 lines each)
1. **Lemma 5.6 uniform in z.** `ae_lemma_5_6` has the hypothesis `hK3 : p.A + R * |dirSelf z| ≤ p.K`, where `dirSelf z` is the
   Dirichlet self-pairing of `φ_{z,1}`.
   - Show `dirSelf z` does not depend on z, or bound it uniformly: `|dirSelf z| ≤ C₀` for all z.
   - `φ_{z,1}` is a translate of `φ_{0,1}`, and the Dirichlet pairing is translation invariant. Check `phiZJ`'s definition
     and `cmTest`.
   - Restate Lemma 5.6 with a z-independent `K₀(R)`.
2. **Lemmas 5.9 and 5.10.**
   - Lemma 5.10: `P[E^1(z) ∩ F_C] ≳ 1`, uniformly in z ∈ A_{1/4,1/3}(0), with `E^1` at K = A, per S3-07.
   - Lemma 5.9: `P[E^n(z) ∩ F_C] ≳ P[E^n(z)]`, approximate independence. This uses Lemma 4.11/4.12-type conditioning,
     from `Internal/Sec4/Sec42/Lemma411.lean`, `Lemma412.lean`.
3. **Lemma 5.5**, the one-point lower bound for the long-range event.
   - `P[G^n(z) ∩ F_C] ≥ ε_n^{α²/2+β+o(1)}` for s > S, K large depending on (s, α, γ).
   - Route: `h̃ = h + Xφ_{z,1}` with X ~ Unif[0,R], via Lemmas 5.6, 5.7, 5.8, the RN lower bound and `lintegral_shift_eq`.
4. **Propositions 5.1 and 5.3** in the shape needed downstream.
   - Prop 5.1 feeds `hone` of `prop_5_19_of_estimates` (`Internal/Sec5/Frostman/Prop519.lean`): `(P (G n z))⁻¹ ≤ ofReal (ε n ^ (−(α²/2+β) − r n))`
     on the Frostman lattice.
   - Prop 5.3 feeds `hfirst` (`c · P(G n z) ≤ P(G n z ∩ F)`).
   - Read that interface, and also Prop 5.20's use of Prop 5.3 (paper L3076 onward).

## Process
- `df -h ~` first. Compile with `lake env lean <file>`; build with `lake build <Module>`.
- L2 is writing in `Internal/Sec6/Sec64/` and `Internal/Sec4/Sec42/`, possibly also editing `Sec64/Prop48Main.lean` and
  `Prop48Consume.lean`. Do not touch those directories.
- Create new files only, in `Internal/Sec5/`. Never `lake clean`. Never put `sorry` in a file under `LQGBallBdyDim/`, even
  temporarily; drafts go in `.lake/probes/`.
- Land 1 → 4 in order. Report per hard rule 10: `#print axioms` for every new public theorem via `tools/leanprobe.py axioms`,
  and the base/KPZ theorems used. Give exact statements of anything left open.
