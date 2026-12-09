## Common instructions for source audits S1–S4

Project: `~/lqg-ball-bdy-dim` (read `CLAUDE.md`, `PLAN.md` §§1–2 and §5, `ERRATA.md` (rulings R1–R4), and the
API surveys `review/M0-survey-base-api.md` and, if present, `review/M0-survey-kpz-mathlib.md`). Paper:
`source/arxiv-src/lqg-ball-bdy-final.tex` (authoritative for formulas; cite `tex:Lx`) and `source/paper.txt`
(PDF transcript; result NUMBERS follow the PDF — Thm 1.1, Thm 1.2, Def 1.3, Def 1.4, Thm 1.5, Lemma 2.1,
Prop 2.2, Lemmas 2.3–2.6, Prop 2.7, Lemma 2.8, Thm 2.9, Prop 2.10, Remarks 4.1–4.2, Lemmas 4.3–4.6, Remark
4.7, Prop 4.8, Lemmas 4.9–4.15, Props 5.1–5.3, Lemmas 5.4–5.18, Props 5.19–5.20, Lemmas 6.1–6.13, Lemmas
A.1–A.2; check numbering against `paper.txt`; cite `paper.txt:Lx`). Cited inputs in `source/secondary/`
(see PLAN.md §1): DFGPS 1905.00380 (`tex/`), GP19b 1905.11790, HMP10 0902.3842, MWW16 1401.0217, GMS19
1807.07511, MS17 1302.4738, DMS14 1409.7055, DS11 0808.1560.
Rulings: whole plane (U = ℂ, h a whole-plane GFF with h₁(0) = 0); R2 esssup literal + companions (a.s.
upper bound; positive-probability measurable event for the lower bound); R3 √(8/3) values conditional on
d_{√(8/3)} = 4; R4 Thm 2.9 in scope.

Posture: refute-first. For every definition and numbered statement in your range transcribe hypotheses,
quantifier order, conclusion and constant/rate dependence (the paper's o_ε(1), o_ζ(1), "depending only on"
clauses); check every derivation step a Lean proof will need (not just the idea), including all exponent
arithmetic and parameter choices (ζ, β, ε_n, A, L, K, R, S, C …: is each chosen before/after what it must
be, and are the claimed dependencies consistent?). Classify findings: T (typo), P (precision issue with a
unique repair), Q (needs an author/orchestrator reading), F (false as stated — give a counterexample or a
numeric witness), G (gap: a step asserted without proof that a Lean proof must supply; estimate its size).
Every "same as"/"similarly"/"immediate"/"standard"/"easy to see" claim is a potential G: say exactly what
has to be proved. Watch especially: a.s. scopes ("a.s. for every z" vs "for each z, a.s."); measurability
of events and of sets defined by uncountable unions; conditioning on h|_K and independence claims (which
σ-algebras, which annuli, centres inside/outside the unit disc under h₁(0) = 0 — the KPZ campaign found
such an error); degenerate/boundary parameter cases; ℝ≥0∞-valued dimensions.

Python checks (standard library only; run with `python3 -I`) go in `tools/ref/<name>.py` with a
`selftest` entry point (e.g. closed-form optimisations over α checked on a grid of γ with d_γ a free
parameter in (2, ∞) subject to known constraints such as ξQ − 1 − ξ²/2 < 0 if needed); report exact
commands and outputs.

Report: `review/source-audit/S<k>.md` — summary counts per class; one entry per finding (locator, quote,
problem, proposed reading/repair, evidence); a section "Lean-relevant conventions" (carriers, a.s. scopes,
measurability needs, degenerate cases the Lean statements must fix); a section "Proposed anchor list" for
your range (only S1: which results should be frozen theorem anchors; others: "none" unless something
is a stated theorem); and a section "Dependencies on other sections and cited inputs" (with locators, and
for dependency-provided inputs the base/KPZ name from the surveys).

Hard rules: read-only except your report and your `tools/ref/` files. No Lean work, no commits, no
subagents. Use the full budget; do not stop early; if a check is infeasible say so and move on. Stop when
the report is complete; reply with the path and a 15-line summary.
