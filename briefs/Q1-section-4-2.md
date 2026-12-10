# Packet Q1: §4.2 Lemmas 4.11, 4.12, 4.9, 4.13, 4.10 (one-point and two-point estimates)

Project `~/lqg-ball-bdy-dim` (read `CLAUDE.md` and `briefs/_hard_rules.md` first; the hard rules there bind you).
Read: paper §4.2 (`source/paper.txt` L1636–L2000), audit `review/source-audit/S2.md`: S2-T4 (Lemma 4.11 conditions on
`h|_{C∖B_{ε_m}(z)}`, not `ε_{m−1}`; "on E_{z,m} ∩ E_{z,m+1}"), S2-G7 (ζ-diagonal in Lemma 4.9), S2-G8 (Lemma 4.13 as a joint
inequality; Markov property for two disjoint balls), S2-F1 (ε_j and j ≥ 19), the S2 note on Lemma 4.10 (the extra
separated case `|z−w| ≥ ε_1`), and the remark on K (K is a free parameter `K ≥ A`). Landed Lean to use:
- `Internal/Sec4/Events.lean`: `Ezj`, `Ez0`, `Enm`, cond8, cond10 via `annTraceSigma`.
- `Internal/Sec4/Lemma43*.lean` and `Trace/Canon7.lean`: `Trace.lemma_4_3` (locality of `Ezj` and `Enm`).
- `Internal/Sec6/Trace/Canon7.lean`, `ScaleComparison.lean`: `c7can`, `comparison_4_17_can_at` (the conditional law of
  the inner field given `σ(h|_{ℂ∖B_ε(z)})` is a kernel within `[L⁻¹, L]` times the marginal on `cond8At A z ε`). This is
  exactly the input for Lemma 4.11.
- The base Markov decomposition `exists_markovDecomp` (any open V; check whether it already covers a union of two disjoint
  balls, which S2-G8(ii) needs).
- `Internal/Sec4/Lemma414.lean`, `Lemma415*.lean` for the style of a.s. statements.

## Deliverables (new files under `LQGBallBdyDim/Internal/Sec4/Sec42/`, ≤ 1500 lines each)
Use `c7 := c7can p.A L` throughout, with the event parameters as in `EvPar`, and keep K a free parameter `K ≥ A`.
1. **Lemma 4.11 with S2-T4.** Both (4.14) and (4.15) are conditional-expectation inequalities a.e. on `E_{z,m}`, with
   constants depending only on (K, α, γ) through A and L, for `z ∈ B_{1/3}(0)`. State them as
   `P[Enm (m+1) ∩ G] ≍ P[Enm (m+2)] P[G]` for G in the outside σ-algebra, intersected with `Ezj m`, if that form is easier
   to consume. Explain the chosen form in the docstring.
2. **Lemma 4.12** ((4.24) and (4.25)).
3. **Lemma 4.9.**
   - The upper bound is unconditional (Brownian motion of circle averages and condition 1).
   - The lower bound depends on Prop 4.8, which is not yet proved. State it as `lemma_4_9_lower_of_prop48`, taking the
     Lean form of (4.11) as a hypothesis. Define that form as a named `Prop` (`Prop48Lower p` or similar) in its own file,
     faithful to the paper with the S2-F1 repair, so that the later Prop 4.8 packet can prove exactly it.
   - Follow S2-G7 for the diagonal in ζ.
4. **Lemma 4.13** as a joint inequality (S2-G8(i)), then **Lemma 4.10**: the printed case for m ∈ ℕ, plus the separated
   case `|z−w| ≥ ε_1` with constant C(K, α, γ), which is the S2 repair.
   - Check how Section 5 (`Internal/Sec5/`, `Frostman/Prop519.lean` `prop_5_19_of_estimates`) wants to consume these
     bounds, and state them in that shape where possible.
   - Lemma 4.9 lower is conditional on Prop 4.8, so a two-point upper bound written as a ratio to `P[E^n(z)]P[E^n(w)]` may
     also need the hypothesis. Keep every hypothesis explicit and named.

## Process
- `df -h ~` first. Compile with `lake env lean <file>`; build with `lake build <Module>`.
- Another worker (P3) is writing new files in `Internal/Sec6/Sec64/`. Do not touch that directory.
- Create new files only. If an existing file must change (for example a missing measurability lemma in `Events.lean`),
  put the lemma in your own new file instead. Never `lake clean`.
- Land 1 → 4 in order. Report per hard rule 10: `#print axioms` for every new public theorem via `tools/leanprobe.py axioms`,
  and the base/KPZ theorems used. Give exact statements of anything left open.
