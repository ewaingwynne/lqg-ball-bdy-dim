# Packet S5b: §5.2 — Lemmas 5.11, 5.12, 5.13 and Proposition 5.2 (two-point estimate)

Project `~/lqg-ball-bdy-dim` (read `CLAUDE.md` and `briefs/_hard_rules.md` first; the hard rules there bind you).
Read: paper §5 preamble and §5.2 (`source/paper.txt` L2192–L2310, L2518–L2805), audit `review/source-audit/S3.md`, items:
- S3-02(c),(d): rate `+ r m`. Prop 5.2 needs **m ≥ 5**, not m ≥ 3.
- S3-08: Lemma 5.14 constants.
- S3-09: the event `Ē^{n,m}(z)`, "∃ continuous f : ℂ → [−1,1] supported on … with E^n(z; h+f)", is an uncountable
  existential. Its measurability must be handled: replace it by a measurable sub/superset that works (for example a
  countable dense family, or the paper's skipped-scales event `E_3^{m−1}(z) ∩ E_{m+3}^n(z)` directly, see S3-10), and
  explain the choice.
- S3-10: the inclusion `Ē^{n,m}(z) ⊂ E_3^{m−1}(z) ∩ E_{m+3}^n(z)`.
- S3-11: Lemma 5.13, its second factor and the nesting.
- S3-12: the "remove one variable" identity (5.32).
- S3-13: the geometry is false for m = 3, 4. Use **m ≥ 5** throughout, and choose the Frostman points `Z_n ⊂ B_{ε_6}(z₀)`
  (already `frostmanLattice` with the S3-13 repair; check `Internal/Sec5/Frostman/Lattice.lean`).
- S3-15: Lemma 5.11 assembly and the support inclusion.

## Landed Lean to use
- `Internal/Sec6/Sec64/Prop48Final.lean`, `section4_package`: one choice of `A₀, L₀` with Prop 4.8, the Lemma 4.9 lower
  bound and Lemma 4.10 (second inequality of (4.13): the skipped-scales four-fold intersection ≤
  `ε_m^{−α²/2−ζ'} P[E^n z] P[E^n w]`).
  - `Internal/Sec4/Sec42/Lemma410.lean` also has `lemma_4_10_first` and the separated case `lemma_4_10_sep`.
  - `Lemma413.lean` has `lemma_4_13_core`.
- `Internal/Sec5/*`: `Basic.lean` (`Gzn`, `shiftBy`, `lintegral_shift_eq`), `Lemma514.lean` (`lemma_5_14_det`,
  `annulusGap_ge_of_shift_cond4`), `Lemma515.lean` (`lemma_5_15_det`, `geo_away_core`), `WeylCompare.lean`, and
  `Infrastructure/GFF/CameronMartin*.lean` (Lemma A.2, the RN derivative for shifts).
- **Target interface:** `htwo` of `prop_5_19_of_estimates` in `Internal/Sec5/Frostman/Prop519.lean`. For all large n and
  z ≠ w in `frostmanLattice ε z₀ n`:
  `P (G n z ∩ G n w) ≤ ofReal (dist z w ^ (−(α²/2 + ξ(Q−α)) − ρ (dist z w))) * (P (G n z) * P (G n w))`, with ρ → 0 at
  0⁺ and bounded.
  - Here `G n z` is the paper's `G^n(z) = E^n(z) ∩ G_{z,n}`. Coordinate the exact Lean `G` with the one S5a uses for
    Prop 5.1. S5a is writing `Internal/Sec5/Lemma55*.lean` etc.; read its files if present, but do not edit them.
  - The conversion from `ε_m` to `|z−w|` uses `ε_{m+1} ≤ |z−w| ≤ ε_m` and `ε_m/ε_{m+1} = m+20`, absorbed into ρ. For pairs
    with `|z−w|` large (m < 5) the lattice repair makes the case vacuous or use `lemma_4_10_sep`.

## Deliverables (new files under `LQGBallBdyDim/Internal/Sec5/TwoPt/`, ≤ 1500 lines each)
1. **Lemma 5.12**, with the measurable replacement of `Ē` (S3-09, S3-10).
2. **Lemma 5.13** (S3-11, S3-12): the conditional bound for the shifted field
   `h̃ = h + X_z φ_{z,1} + X_w φ_{w,m+2}`.
3. **Lemma 5.11** and **Proposition 5.2** for m ≥ 5.
4. **`htwo`**: Prop 5.2 in the exact `htwo` shape for the Frostman lattice, with an explicit ρ.

## Process
- `df -h ~` first. Compile with `lake env lean <file>`; build with `lake build <Module>`.
- S5a is concurrently writing new files directly in `Internal/Sec5/`. Do not touch them.
- Write only in `Internal/Sec5/TwoPt/`. Never `lake clean`. Never put `sorry` in a file under `LQGBallBdyDim/`, even
  temporarily; drafts go in `.lake/probes/`.
- Land 1 → 4 in order. Report per hard rule 10: `#print axioms` for every new public theorem via `tools/leanprobe.py axioms`,
  and the base/KPZ theorems used. Give exact statements of anything left open.
