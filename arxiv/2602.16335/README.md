# Inductive Satisfiability Certification for Universal Quantifiers and Uninterpreted Function Symbols

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the general satisfiability certificate framework, interval-based UFLIA satisfiability certification algorithm, relative completeness, finite-unsatisfiability termination, and compact propositional encoding from `arXiv:2602.16335`.

## Source & Attribution

- **Title**: *Inductive Satisfiability Certification for Universal Quantifiers and Uninterpreted Function Symbols*
- **Author(s)**: Stefan Ratschan, Anggha Nugraha, Mikoláš Janota, Marek Dančo
- **Copyright**: Copyright © 2026 Stefan Ratschan, Anggha Nugraha, Mikoláš Janota, Marek Dančo (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2602.16335 (`arXiv:2602.16335v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

All declarations live in `namespace Papers.arxiv_2602_16335` and are re-exported by [`Papers/arxiv_2602_16335.lean`](Papers/arxiv_2602_16335/).

| Module | Contents |
| :--- | :--- |
| [`Certificate.lean`](Papers/arxiv_2602_16335/Certificate.lean) | Section 5 two-sorted first-order framework, cells, cell interpretations, pre-satisfiability certificates, relevant cells, satisfiability certificates, recursive model evaluation `val`, Properties 1–2, and Theorem 1. |
| [`Uflia.lean`](Papers/arxiv_2602_16335/Uflia.lean) | Sections 3, 4, and 6 UFLIA fragment syntax/semantics, signs, integer intervals, `Φ^s_ext`, `Φ_prop` (repaired per-symbol and literal per-term), `Clash`, `Ψ^s`, and `ReqPivot` (joint and separate). |
| [`UfliaBridge.lean`](Papers/arxiv_2602_16335/UfliaBridge.lean) | Semantic embedding of the UFLIA fragment into the Section 5 framework, preserving groundness, constants, UF applications, and satisfiability. |
| [`IntervalCert.lean`](Papers/arxiv_2602_16335/IntervalCert.lean) | Explicit well-order on `ℤ` and finite Section 5 `SatCert` construction proving Theorem 2 through Theorem 1. |
| [`Algorithm.lean`](Papers/arxiv_2602_16335/Algorithm.lean) | Algorithm 1 (`intervalCheckRun`), soundness, Theorem 3 (relative completeness under joint `ReqPivot`), and Theorem 4 (termination on finitely unsatisfiable formulas). |
| [`Encoding.lean`](Papers/arxiv_2602_16335/Encoding.lean) | Section 7 propositional encoding `Ψ^{s,e}(B)`, at-most-one remark, and Property 3 (encoding correctness). |
| [`Examples.lean`](Papers/arxiv_2602_16335/Examples.lean) | Worked examples (Examples 1, 2, 4, 5, and `eq:exp1`), joint non-vacuity witnesses, and compiling counterexamples for the two statement discrepancies. |

## Paper-to-Lean Correspondence

All Lean identifiers below are in `namespace Papers.arxiv_2602_16335`.

| Paper item (`main.tex`) | Lean declaration(s) |
| :--- | :--- |
| Section 3: UFLIA fragment (`main.tex:283-295`) | `LinTerm`, `UfliaTerm`, `UfliaQF`, `UfliaProblem` (`Uflia.lean`) |
| Example 1 (`ex:formula`, `main.tex:297-301`) | `exampleFormula`, `exampleFormula_satisfies_jointReqPivot`, `exampleFormula_terminates_sat`, `exampleFormula_has_satCert` (`Examples.lean`) |
| Example 2 (`Invalid`, `main.tex:303-306`) | `invalidExampleBody`, `invalidExample_not_uniform` (`Examples.lean`) |
| Section 4: signs, intervals, `args`, `𝒯` (`main.tex:378-389`) | `Sign`, `Sign.mul`, `Sign.lt`, `Sign.le`, `Sign.ofCoeff`, `IntInterval`, `IntInterval.bound`, `UfliaQF.argsOf`, `UfliaProblem.terms` (`Uflia.lean`) |
| Definition 1: Cell (`def:cell`, `main.tex:402-404`) | `Cell`, `Cell.Val` (`Certificate.lean`) |
| Definition 2: Cell Interpretation (`main.tex:408-410`) | `CellInterp`, `CellInterp.dom`, `CellInterp.IsFinite`, `CellInterp.Compatible` (`Certificate.lean`) |
| Definition 3: Pre-satisfiability Certificate (`def:pre-sat-cert`, `main.tex:419-427`) | `PreSatCert` (`Certificate.lean`) |
| Definition 4: Relevant Cells (`main.tex:431-434`) | `relevantCells` (`Certificate.lean`) |
| Definition 5: Satisfiability Certificate (`def:certificate`, `main.tex:438-451`) | `SatCert` (`Certificate.lean`) |
| Theorem 1 (`thm:certThenSat`, `main.tex:494-496`) | `satCert_implies_satisfiable` (`Certificate.lean`) |
| Recursive model evaluator `val` (`main.tex:518-529`) | `ConstructiveSatCert`, `ConstructiveSatCert.val`, `ConstructiveSatCert.val_eq_of_mem_dom`, `ConstructiveSatCert.val_eq_default`, `ConstructiveSatCert.val_eq_propFn`, `ConstructiveSatCert.val_satisfies` (`Certificate.lean`) |
| Property 1 (`prop:recmonot`, `main.tex:531-534`, proof `1066-1073`) | `SatCert.inst_lt_of_mem_relevant`, `SatCert.inst_lt_of_mem_relevant_at` (`Certificate.lean`) |
| Property 2 (`main.tex:537-539`) | `SatCert.valCallRel`, `SatCert.valCallRel_wellFounded` (`Certificate.lean`) |
| Definition 6: `ReqPivot` Condition (`def:reqpivot-param`, `main.tex:559-581`) | `UfliaProblem.phiExt`, `UfliaProblem.phiProp` (repaired), `UfliaProblem.phiPropPerTerm` (literal), `UfliaProblem.phiProp_iff_phiPropPerTerm_of_atMostOne`, `UfliaProblem.SatisfiesReqPivotJoint` (repaired), `UfliaProblem.SatisfiesReqPivotSeparate` (literal) (`Uflia.lean`) |
| Example 4 (`ex:req-illustration`, `main.tex:583-636`) | `reqIllustration`, `reqIllustration_iff` (`Examples.lean`) |
| Definition 7: Interval Extension Formulas (`def:interval-extension-formulas-param`, `main.tex:640-650`) | `UfliaProblem.clashCond`, `UfliaProblem.psi` (repaired), `UfliaProblem.psiPerTerm` (literal) (`Uflia.lean`) |
| Theorem 2: Interval Satisfiability (`thm:interval-certificate-param`, `main.tex:656-665`, proof `1074-1163`) | `interval_sat_cert`, `interval_satisfiability` (`IntervalCert.lean`); literal per-term counterexample `perTermCounterexample_refutes_literal_thm2` (`Examples.lean`) |
| Algorithm 1 (`alg:interval-check-param-withBigvee`, `main.tex:676-696`) | `AlgResult`, `UfliaProblem.baseSat`, `UfliaProblem.extSat`, `intervalCheckRun`, `TerminatesWith`, `NonTerminating` (`Algorithm.lean`) |
| Soundness of Algorithm 1 (`main.tex:729`) | `intervalCheck_sound_sat`, `intervalCheck_sound_unsat` (`Algorithm.lean`) |
| Theorem 3: Relative Completeness (`thm:completeness-bigvee`, `main.tex:731-734`, proof `1164-1235`) | `intervalCheck_complete_of_jointReqPivot` (`Algorithm.lean`); literal separate-`ReqPivot` counterexample `separateReqCounterexample_refutes_literal_thm3` (`Examples.lean`) |
| Theorem 4: Termination for Finitely Unsatisfiable Formulas (`thm:finiteunsatThenUNSAT`, `main.tex:738-741`) | `intervalCheck_terminates_unsat_of_finUnsat` (`Algorithm.lean`) |
| Example 5: Formula Requiring Induction (`main.tex:746-752`) | `inductionExample`, `inductionExample_unsat`, `inductionExample_finSat`, `inductionExample_nonTerminating` (`Examples.lean`) |
| Definition 8: CNF Encoding (`def:interval-extension-formulas-CNF`, `main.tex:764-802`) | `UfliaProblem.phiExtEnc`, `UfliaProblem.phiPropEnc`, `UfliaProblem.clashEnc`, `UfliaProblem.psiEnc` (`Encoding.lean`) |
| At-most-one remark (`main.tex:804`) | `UfliaProblem.phiExtEnc_atMostOne_of_ground_inj` (`Encoding.lean`) |
| Property 3: Encoding Correctness (`lem:encoding-correctness`, `main.tex:806-810`) | `UfliaProblem.psiEnc_iff_psi_filter`, `UfliaProblem.exists_psiEnc_iff_exists_psi`, `UfliaProblem.psiEnc_sat_iff`, `UfliaProblem.extSat_iff_enc` (`Encoding.lean`) |
| Equation (`eq:exp1`, `main.tex:860-862`) | `exp1Problem`, `exp1Problem_terminates_sat`, `exp1Problem_unique_model` (`Examples.lean`) |

## Formalization Notes

During formalization of `arXiv:2602.16335` (`main.tex`), two localized discrepancies surfaced between the displayed formal definitions and the authors' prose and proofs. Both are cleanly repairable; we formalize both the literal counterexamples under standard Lean axioms and the full downstream theorems under the sharpened definitions.

### 1. Per-term versus per-symbol existential variables in `Φ_prop(S)` (`main.tex:573-577`, `656-665`, `779-785`)

- **Statement in source**: The introductory prose at `main.tex:557` states that all occurrences in `S` of the same function symbol receive the same value (*"Different function symbols may receive different values"*), which matches `Φ^s_ext(S)` forcing all `f(t₁), f(t₂) ∈ S` to evaluate to the same cell `f(n)` under `ρ`. However, the displayed formula for `Φ_prop(S)` in Definition 6 (`main.tex:573-577`) and its CNF counterpart `Φ^e_prop` in Definition 8 (`main.tex:784`) introduce a distinct existential variable `v_{f(t)}` for each *term* `f(t) ∈ S` rather than a single variable `v_f` per function symbol `f`.
- **Counterexample**: Consider the valid UFLIA fragment formula
  $$(c = 1) \land \forall x.\, (x \neq 0 \to f(x + c) = 0 \land f(x + 1) = 1)$$
  (`Papers.arxiv_2602_16335.perTermCounterexample`) with uniform nonzero coefficient `c_f = 1`, on the non-empty interval `B = [0, 0]`, with `S = S' = {f(x + c), f(x + 1)}` and `ρ(c) = 1`. Because `x + c` and `x + 1` agree at `x = 0`, `Φ^s_ext(S)` holds; because separate variables `v_{f(x+c)} = 0` and `v_{f(x+1)} = 1` are allowed under the literal per-term definition (`UfliaProblem.psiPerTerm`), the literal premise of Theorem 2 (`main.tex:656-665`) is satisfiable. Yet the formula is unsatisfiable (at `x = 1`, it requires `f(2) = 0 ∧ f(2) = 1`) and finitely unsatisfiable (`Z = {1}`). This is proved in `Papers.arxiv_2602_16335.perTermCounterexample_refutes_literal_thm2`.
- **Sharp repair**: Replacing each `f(t) ∈ S` by a per-symbol existential variable `v_f` (`UfliaProblem.phiProp` and `UfliaProblem.psi`), as described in the authors' prose at `main.tex:557`, makes Theorem 2 (`interval_sat_cert`, `interval_satisfiability`), Algorithm 1 soundness (`intervalCheck_sound_sat`), Theorem 3, Theorem 4, and Property 3 hold unconditionally, and causes Algorithm 1 to return `Unsat` on `perTermCounterexample` (`Papers.arxiv_2602_16335.perTermCounterexample_terminates_unsat`). Moreover, `UfliaProblem.phiProp_iff_phiPropPerTerm_of_atMostOne` proves that the per-symbol and per-term definitions coincide whenever `S` contains at most one term per function symbol.

### 2. Separate versus joint satisfiability in `ReqPivot` for Theorem 3 (`main.tex:579-580`, `731-734`, proof `1164-1235`)

- **Statement in source**: Definition 6 (`main.tex:579-580`) states that a formula satisfies `ReqPivot` if there exist subsets `S, S' ⊆ 𝒯` such that `Φ^+_ext(S)`, `Φ_prop(S)`, `Φ^-_ext(S')`, and `Φ_prop(S')` are each satisfiable, without requiring a single model `J` of `φ` that simultaneously satisfies all four formulas. In contrast, the proof of Theorem 3 (`main.tex:1167-1226`) assumes a single interpretation `J` satisfying `φ` together with `Φ^+_ext(S*)`, `Φ_prop(S*)`, `Φ^-_ext(S'*)`, and `Φ_prop(S'*)`.
- **Counterexample**: Consider the valid UFLIA fragment formula
  $$(c = 1) \land \forall x.\, 2 f(x + c) = f(x)$$
  (`Papers.arxiv_2602_16335.separateReqCounterexample`) with uniform nonzero coefficient `c_f = 1`. It is satisfiable (with `c = 1` and `f ≡ 0`), and it satisfies the literal separate `ReqPivot` condition (`UfliaProblem.SatisfiesReqPivotSeparate`) by taking `S = S' = {f(x + c), f(x)}` with `ρ(c) = 0`. However, every model of the formula fixes `ρ(c) = 1`, under which no subset `S ⊆ 𝒯` satisfies `Φ^+_ext(S) ∧ Φ_prop(S)` (selecting `{f(x+c), f(x)}` violates `Φ^+_ext`, selecting `{f(x)}` violates `Φ^+_ext`, and selecting `{f(x+c)}` or `∅` violates `Φ_prop` because `2 v = 1` has no integer solution). Consequently Algorithm 1 diverges and never returns `Sat`. This is proved in `Papers.arxiv_2602_16335.separateReqCounterexample_refutes_literal_thm3`.
- **Sharp repair**: Requiring joint satisfiability of `φ` together with `Φ^+_ext(S)`, `Φ_prop(S)`, `Φ^-_ext(S')`, and `Φ_prop(S')` under a single interpretation (`UfliaProblem.SatisfiesReqPivotJoint`), matching the proof at `main.tex:1167-1226`, makes Theorem 3 hold unconditionally (`intervalCheck_complete_of_jointReqPivot`).
