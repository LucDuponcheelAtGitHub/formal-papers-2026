# Revisiting Incremental Linearization for Nonlinear Integer Arithmetic (`arXiv:2608.04835`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical theory, linearization axiom schemas, purification
and normalization transformations, and incremental linearization CEGAR algorithm from Marek
Dančo, Karel Chvalovský, and Mikoláš Janota, *Revisiting Incremental Linearization for
Nonlinear Integer Arithmetic* (`arXiv:2608.04835`), verified under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero megatheorems.

## Source & Attribution

- **Title**: *Revisiting Incremental Linearization for Nonlinear Integer Arithmetic*
- **Author(s)**: Marek Dančo, Karel Chvalovský, Mikoláš Janota
- **Copyright**: Copyright © 2026 Marek Dančo, Karel Chvalovský, Mikoláš Janota (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.04835 (`arXiv:2608.04835v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all mathematical definitions, linearization axiom families, soundness
proofs, algorithms, and worked examples in Sections 1–4 of `arXiv:2608.04835` (`main.tex`):

- **Section 2**: QF_NIA and QF_LIA syntax over
  `{+, -, ·, div, mod, abs}` and `{<, ≤, ≈, ≥, >}`, standard integer semantics using SMT-LIB
  Euclidean `div`/`mod` (`Int.ediv`, `Int.emod`), simultaneous substitutions, variable
  coincidence lemmas, and monomials.
- **Section 3**: general bottom-up purification with equal-subterm
  sharing, monomial normalization into binary products of powers, implicant extraction and
  sufficiency, blaming of failing pure constants `R`, lazy congruence and sign-aware power
  monotonicity axioms, frontier bounding-box tangent envelopes, Algorithm `\ref{alg:checknia}`
  (`Check-Nia`), and Algorithm `\ref{alg:solve}` (`Qf-Nia-Solve`) with end-to-end `sat`/`unsat`
  soundness and strict exclusion of spurious models.
- **Section 4**: complete arithmetic soundness and syntactic QF_LIA
  encodings of every axiom in Tables `\ref{tab:pow-axioms}`–`\ref{tab:mul-tangent-axioms}`,
  Figure `\ref{fig:secant}` unit-interval secant enclosures and active-bound ordering, the
  two-step proof for mixed-product secant bounds, the non-converse counterexample for mixed
  products modulo 2, and Subsection 4.3 *Fix-divisor* and *Large-divisor* axioms for integer
  division and modulo.
- **Worked examples**: Example `\ref{ex:intro}` (`x^3 + y^3 + z^3 = 79` with witness
  `(-19, 35, -33)`) and the Subsection 4.1 two-iteration unsat example (`x^2 ≤ x ∧ x ≥ 2`),
  including an end-to-end two-iteration execution of `qfNiaSolve`.

Sections 5–7 of the paper report an empirical SMT-LIB benchmark evaluation of the C++ solver
`qfn2l` against Z3, cvc5, MathSAT5, and Yices 2, together with a qualitative comparison with
prior work and directions for future work; those empirical and narrative sections contain no
mathematical theorems to formalize.

## Modules

All declarations live in `namespace Papers.arxiv_2608_04835` and are re-exported by
`Papers/arxiv_2608_04835.lean`.

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv_2608_04835/Syntax.lean` | QF_NIA/QF_LIA syntax (`Term`, `RelOp`, `Atom`, `Literal`, `Formula`), linearity predicates, SMT-LIB integer semantics, substitutions, coincidence lemmas, and `Monomial`. |
| `Papers/arxiv_2608_04835/SecantAxioms.lean` | Integer soundness of all Section 4 axioms (Tables 4.1–4.6, Figure 1, Subsection 4.3 `div`/`mod`), McCormick frontier box bounds, congruence, and sign-aware power monotonicity. |
| `Papers/arxiv_2608_04835/Purification.lean` | General purification (`purifyFormula`), monomial normalization (`normalizeMonomialDefs`), normalized pure keys (`PureKey`, `ExtVar`, `niaLift`), and unsat transfer. |
| `Papers/arxiv_2608_04835/SyntacticAxioms.lean` | Syntactic QF_LIA axiom generators (`powAxioms`, `mulPowAxioms`, `divAxioms`, `modAxioms`, `congruenceAxioms`, `violatedAxiomsForPure`), QF_LIA linearity, NIA validity, and spurious-model refutation. |
| `Papers/arxiv_2608_04835/Algorithm.lean` | Implicant extraction (`extractImplicant`), failing-pure blaming (`failingPures`), `checkNia`, `qfNiaSolve`, end-to-end soundness, Examples 1–2, and non-vacuity witnesses. |

## Paper-to-Lean Correspondence

| Paper Reference (`main.tex`) | Lean Declaration(s) (`Papers.arxiv_2608_04835.*`) |
| :--- | :--- |
| Example `\ref{ex:intro}` (`main.tex:131-143`) | `sumOfThreeCubes79Formula`, `example_sumOfThreeCubes_79_arith`, `example_sumOfThreeCubes_79_sat`, `example_sumOfThreeCubes_79_satisfiable` |
| Section 2 syntax, QF_LIA, semantics, substitutions, monomials (`main.tex:167-208`) | `Term`, `Term.IsLinear`, `Formula`, `Formula.IsLinear`, `Term.eval_subst`, `Formula.eval_subst`, `Monomial`, `Monomial.eval_toTerm` |
| Section 3 normalization & purification (`main.tex:226-243`) | `purifyFormula`, `purifyFormula_isLinear`, `purifyFormula_eval`, `purifyFormula_unsat_sound`, `normalizeMonomialDefs`, `normalizeMonomial_equisatisfiable`, `Formula.Purifies`, `Formula.unsat_of_purified_unsat` |
| Algorithm `\ref{alg:solve}` (`Qf-Nia-Solve`, `main.tex:254-267`) | `SoundLiaSolver`, `qfNiaSolveLoop`, `qfNiaSolve`, `qfNiaSolve_sat_sound`, `qfNiaSolve_unsat_sound`, `qfNiaSolve_timeout_axioms_sound`, `qfNiaSolve_spurious_never_revisits` |
| Algorithm `\ref{alg:checknia}` (`Check-Nia`, `main.tex:269-295`) | `extractImplicant`, `extractImplicant_eval_self`, `extractImplicant_sufficient`, `extractImplicant_implies_eval`, `failingPures`, `failingPures_nonempty_of_spurious`, `checkNia`, `checkNia_sat_sound`, `checkNia_refine_isLinear`, `checkNia_refine_niaValid`, `checkNia_refine_excludes_spurious` |
| Section 3 lazy congruence & power monotonicity (`main.tex:311-316`) | `mulPow_congr`, `pow_mono_of_odd`, `pow_strictMono_of_odd`, `pow_mono_nonneg_of_even`, `pow_antitone_nonpos_of_even`, `congruenceAxioms`, `congruenceAxioms_isLinear`, `congruenceAxioms_niaValid`, `pairwiseCongruenceAxioms` |
| Section 3 frontier bounding-box strategy (`main.tex:317-321`) | `mul_mccormick_box_bounds`, `mccormick_box_witness` |
| Table `\ref{tab:pow-axioms}` (`x^k` axioms & mod-2 converse, `main.tex:329-378`) | `pow_nonneg_of_even`, `pow_pos_iff_of_odd`, `pow_eq_zero_iff_eq_zero`, `pow_eq_pow_iff_of_odd`, `pow_eq_pow_iff_of_even`, `pow_gap_of_odd`, `pow_gap_of_even`, `pow_linLB_*`, `pow_linUB_*`, `pow_modEq_of_modEq`, `pow_modEq_two_iff`, `powAxioms`, `powAxioms_isLinear`, `powAxioms_niaValid`, `powEqAxiom_refutes_spurious` |
| Figure `\ref{fig:secant}` unit-interval secant envelope (`main.tex:124-126, 380-427`) | `pow_secant_unitInterval`, `pow_secant_active_lower`, `pow_secant_active_upper` |
| Subsection 4.1 Example (`x^2 ≤ x ∧ x ≥ 2`, `main.tex:429-441`) | `exampleXSqFormula`, `exampleXSqPurified`, `exampleXSq_purifies`, `exampleXSq_iter1_spurious`, `exampleXSq_iter2_unsat`, `exampleXSqLiaSolver`, `exampleXSq_qfNiaSolve_unsat_two_steps`, `exampleXSq_unsat` |
| Table `\ref{tab:mul-axioms}` (`x^k y^l` basic axioms & mod-2 non-converse, `main.tex:445-473, 557-565`) | `mulPow_nonneg_of_even_even`, `mulPow_pos_iff_of_*`, `mulPow_eq_zero_of_*`, `mulPow_eq_of_*`, `mulPow_modEq_of_modEq`, `mulPow_modEq_two_not_converse`, `mulPowSignAxiom_*`, `mulPowEqLeftPureAxiom_*`, `mulPowEqRightPureAxiom_*`, `mulPowAxioms_*` |
| Table `\ref{tab:secant-conds}` & inequality chains (`main.tex:475-493, 583-610`) | `SecantDir`, `secantCond`, `secantCond_down_chain`, `secantCond_up_chain`, `pow_nonneg_of_secantCond_of_pos`, `pow_nonpos_of_secantCond_of_neg`, `secantCondFormula`, `secantCondFormula_isLinear`, `secantCondFormula_eval` |
| Tables `\ref{tab:mul-axioms-lb}`–`\ref{tab:mul-axioms-ub}` & proof (`main.tex:495-535, 592-618`) | `mulPow_linLB_*`, `mulPow_linUB_*`, `mulPow_linLB_symm_*`, `mulPow_linUB_symm_*`, `mulPowLinLBAxiom_*`, `mulPowLinUBAxiom_*`, `mixedProduct_secant_witness` |
| Table `\ref{tab:mul-tangent-axioms}` (`main.tex:537-554, 574-581`) | `tangent_plane_sub_eq`, `mul_tangent_gt_lt`, `mul_tangent_lt_gt`, `mul_tangent_lt_lt`, `mul_tangent_gt_gt`, `mulTangentAxioms`, `mulTangentAxioms_isLinear`, `mulTangentAxioms_niaValid` |
| Subsection 4.3 `div`/`mod` axioms (`main.tex:620-651`) | `ediv_fixDivisor`, `emod_fixDivisor`, `ediv_largeDivisor_nonneg`, `emod_largeDivisor_nonneg`, `ediv_largeDivisor_neg_pos`, `ediv_largeDivisor_neg_neg`, `ediv_largeDivisor_neg`, `emod_largeDivisor_neg_le`, `emod_largeDivisor_neg`, `divAxioms_*`, `modAxioms_*`, `divMod_neg_witness` |
