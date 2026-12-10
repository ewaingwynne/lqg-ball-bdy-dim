# Packet S5c: Lemma 5.16, unconditional Props 5.1/5.3, Lemma 5.18 (perfect points ⊂ ∂𝓑_s ∩ T^α ∩ T̂^α)

Project `~/lqg-ball-bdy-dim` (read `CLAUDE.md` and `briefs/_hard_rules.md` first; the hard rules there bind you).
Read: paper L2800–L2930 (Lemma 5.16, the proof of Prop 5.3, §5.3, (5.43)–(5.52), Lemma 5.18). Audit
`review/source-audit/S3.md`, items:
- S3-17: `Z_n`, `𝒫`, `ν_n`.
- S3-18: `∂𝓑_s = {D_h(0,·) = s}`, needed for the first part of 5.18. See also S1-01(ii) in `review/source-audit/S1.md`.
- S3-19: **(5.48) is false as printed; use the repaired exponent.**
- S3-20: the input [HMP10 Prop 2.1]. A continuous modification of the circle-average process with a Hölder modulus. KPZ
  and the base have circle-average moduli; search `LQGMetricKPZ` and `DFGPS.IsCircleAvgVersion` before building.
- S3-21: third part.

## Landed Lean to use
- `Internal/Sec5/Prop51.lean` (S5a): `prop_5_1_of_prop48`, `prop_5_3_of_prop48` (with Lemma 5.16 as hypothesis
  `hupper`), `hone_of_one_point`. Also `Lemma55.lean`, `Lemma59.lean`, `Lemma56Unif.lean`.
- `Internal/Sec6/Sec64/Prop48Final.lean`: `prop_4_8`, `section4_package`. One choice of `A₀, L₀`.
  `Sec64/Meas410Proof.lean` (`meas410`) and `Sec64/HHMarkovFinal.lean` (`houtHinMarkovAll`) discharge `Meas410` and
  `HoutHinMarkovAll` for every normalized h and `c7can`.
- `Internal/Sec4/Sec42/Lemma412.lean` (Lemma 4.12), `Internal/Sec5/Lemma514.lean` (Lemma 5.14),
  `Internal/Sec4/Lemma414.lean`, `Lemma415*.lean`, `AeLemmas.lean` (Lemmas 4.14/4.15 a.s.).
- `Internal/Sec5/Frostman/Prop519.lean`: `frostmanPerfectPts`, `frostmanLattice`, `prop_5_19_of_estimates`.
- Frozen definitions: `Frozen/Defs/BallBdy.lean` `ballBdy`, `Frozen/Defs/MetricThickPts.lean` `metricThickPts`, KPZ
  `LQGMetricKPZ.thickPts`. Read-only.

## Deliverables (new files under `LQGBallBdyDim/Internal/Sec5/Final/`, ≤ 1500 lines each)
1. **Lemma 5.16**: `P[G^n(z)] ≲ ε_n^β P[E^n(z)]`, in exactly the `hupper` shape of `prop_5_3_of_prop48`.
2. **Unconditional Props 5.1 and 5.3.** Instantiate S5a's results with `section4_package` / `prop_4_8`, `meas410` and
   `houtHinMarkovAll`, for both `p` and `p.withK`. Check that `p.withK` still satisfies `A₀ ≤ K`.
   - Prop 5.1 goes in the `hone` shape and Prop 5.3 in the `hfirst` shape of `prop_5_19_of_estimates`, on
     `frostmanLattice ε z₀ n` with `ε := epsJ`. Identify `ε` with `epsJ`, and check `hε0`, `hεs` against `epsJ`'s definition.
   - Fix z₀ per S3-13/S3-17.
   - Keep the constants order (α,γ) → A₀, L₀ → S → s > S → R → K.
3. **Lemma 5.18**: for the `G` used in 2, a.s. `frostmanPerfectPts epsJ z₀ G ω ⊆ ballBdy (D (h ω)) s ∩ thickPts H α ∩ metricThickPts γ (D (h ω)) α`.
   - Prove it for `H` any circle-average version, as `DFGPS.IsCircleAvgVersion h P H`, matching the frozen anchors'
     binders.
   - Also prove the version without `thickPts`, which the `_metric` anchors use.
   - Read the exact definitions of `ballBdy` and `metricThickPts`, and `LQGMetricKPZ.thickPts`. Report any mismatch with
     the paper's (1.9) and (1.10) instead of working around it.

## Process
- `df -h ~` first. Compile with `lake env lean <file>`; build with `lake build <Module>`.
- S5b is concurrently writing `Internal/Sec5/TwoPt/`. Do not touch it.
- Write only in `Internal/Sec5/Final/`. Never `lake clean`. Never put `sorry` in a file under `LQGBallBdyDim/`, even
  temporarily; drafts go in `.lake/probes/`.
- Land 1 → 3 in order. Report per hard rule 10: `#print axioms` for every new public theorem via `tools/leanprobe.py axioms`,
  and the base/KPZ theorems used. Give exact statements of anything left open.
