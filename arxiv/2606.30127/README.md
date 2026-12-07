# Beyond Absolute Positiveness for Universally Quantified Non-Linear Polynomial Constraints

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Carsten Fuhs, *Beyond Absolute Positiveness for Universally Quantified Non-Linear Polynomial Constraints* (`arXiv:2606.30127`, WST 2026 extended abstract).

All results in the paper are formalized unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s, using `Mathlib`'s multivariate polynomials (`MvPolynomial`) and first-order terms (`FirstOrder.Language.Term`) together with `Cslib`'s relation termination library (`Relation.Terminating`).

## Source & Attribution

- **Title**: *Beyond Absolute Positiveness for Universally Quantified Non-Linear Polynomial Constraints*
- **Author(s)**: Carsten Fuhs
- **Copyright**: \Copyright{Carsten Fuhs}
- **Source**: https://arxiv.org/abs/2606.30127 (`arXiv:2606.30127v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Modules

- `Papers/arxiv_2606_30127.lean`: Root export module for `Papers.arxiv_2606_30127`.
- `Papers/arxiv_2606_30127/AbsolutePositiveness.lean`: Evaluation of integer multivariate polynomials on `ℕ` (`evalNat`), strict and weak absolute positiveness (`IsAbsPosStrict`, `IsAbsPosWeak`) and their soundness, the threshold-`μ` case-split transformation (`CaseChoice`, `caseSplitPoly`), exact semantic equivalence (`isPosOnNat_iff_caseSplit`, `isNonnegOnNat_iff_caseSplit`), soundness and monotonicity in `μ` of `IsAbsPosFromStrict` / `IsAbsPosFromWeak`, the `(μ + 1)^n` branch-count identity, the strict hierarchy (`shiftedSquarePoly`, `threshold_one_insufficient`), and soundness on parametric polynomials (`parametric_caseSplit_sound_weak`, `parametric_caseSplit_sound_strict`).
- `Papers/arxiv_2606_30127/LinearLimitation.lean`: Section 4 limitation theorem characterizing positivity and non-negativity of linear integer polynomials over `ℕ` (`linearPoly_pos_iff`, `linearPoly_eval_pos_iff`, `linearPoly_nonneg_iff`, and coordinate-free degree-`≤ 1` theorems), plus the collapse of `IsAbsPosFromStrict μ` / `IsAbsPosFromWeak μ` to conventional absolute positiveness for linear polynomials.
- `Papers/arxiv_2606_30127/TermRewriting.lean`: Term rewrite rules and one-step rewriting (`RewriteRule`, `TRS`, `Rewrites`), reduction orders (`IsReductionOrder`) and termination (`IsReductionOrder.terminating_rewrites`), polynomial interpretations (`PolyInterpretation`, `IsWeaklyMonotonic`, `IsStrictlyMonotonic`, `evalTerm`, `gt`, `ge`), reduction-order induction (`PolyInterpretation.isReductionOrder_gt`), combined case-split termination (`PolyInterpretation.terminating_of_absPosFromStrict`), and the Section 3 Step 2 unary quadratic monotonicity criterion (`unaryQuadratic_wellDefined_and_strictMono`).
- `Papers/arxiv_2606_30127/IllustrativeExample.lean`: The Section 2 signature `ℱ = {a, s, g, c}`, rewrite rule `g(s(x), a) → c(s(s(x)), x, x, x, x, x)`, concrete strictly monotonic interpretation `𝒜`, polynomial derivations, failure of conventional absolute positiveness, success of the `μ = 1` case split, direct termination proof (`illustrativeTRS_terminating`), algebraic proof that no strictly monotonic degree-`≤ 2` `{0, 1}`-coefficient interpretation can certify the rule directly by conventional absolute positiveness (`no_deg_le_two_zero_one_absPos_interp`), and the Section 5 non-monotonicity observation (`illustrativeDiffPoly_eval_012`, `illustrativeDiffPoly_not_monotone`).

## Source-to-Lean Correspondence (`main.tex`, `arXiv:2606.30127`)

| Source item (`main.tex`) | Lean declaration(s) in `Papers.arxiv_2606_30127` |
| :--- | :--- |
| Section 1–2: Reduction orders & polynomial interpretations (L126–139, L175–205) | `RewriteRule`, `TRS`, `Rewrites`, `IsReductionOrder`, `PolyInterpretation`, `PolyInterpretation.evalTerm`, `PolyInterpretation.isReductionOrder_gt`, `IsReductionOrder.terminating_rewrites` |
| Section 2: Absolute positiveness & soundness (L227–240) | `IsAbsPosStrict`, `IsAbsPosWeak`, `IsAbsPosStrict.isPosOnNat`, `IsAbsPosWeak.isNonnegOnNat` |
| Section 2 Example: Rewrite rule & interpretation `𝒜` (`\label{illustrative:rule}`, L169–226) | `IllustrativeSym`, `illustrativeLang`, `illustrativeRule`, `illustrativeTRS`, `illustrativeInterp`, `illustrativeInterp_strictlyMonotonic`, `illustrativeInterp_evalTerm_s`, `illustrativeInterp_evalTerm_lhs`, `illustrativeInterp_evalTerm_rhs`, `illustrativeDiffPoly_eq` |
| Section 2 Example: Failure of conventional absolute positiveness (L241–247) | `not_isAbsPosStrict_illustrativeDiffPoly`, `not_isAbsPosWeak_illustrativeDiffPoly` |
| Section 2 Example: Case split at `μ = 1` & termination (`\label{illustrative:polt}`, L249–275) | `caseSplit_illustrativeDiffPoly_zero`, `caseSplit_illustrativeDiffPoly_shift`, `isAbsPosFromStrict_one_illustrativeDiffPoly`, `illustrativeInterp_orients_rule`, `illustrativeTRS_terminating` |
| Section 2 Example: No degree-`≤ 2` `{0, 1}`-coeff absolute-positiveness proof (L276–284) | `illustrativeInterp_totalDegree_le_two`, `illustrativeInterp_coeffs_zero_one`, `no_deg_le_two_zero_one_absPos_interp`, `no_deg_le_two_zero_one_absPosStrict_interp` |
| Section 3: Unary quadratic well-definedness & strict monotonicity (Step 2, L304–313) | `unaryQuadratic`, `unaryQuadratic_wellDefined_and_strictMono` |
| Section 3: Strict/weak equivalence & threshold-`μ` case split (eqs. (5)–(6), L315–363) | `isPosOnNat_iff_sub_one_nonneg`, `PolyInterpretation.gt_iff_ge_add_one`, `CaseChoice`, `caseSplitPoly`, `isNonnegOnNat_iff_caseSplit`, `isPosOnNat_iff_caseSplit`, `IsAbsPosFromStrict`, `IsAbsPosFromWeak`, `IsAbsPosFromStrict.isPosOnNat`, `IsAbsPosFromWeak.isNonnegOnNat`, `IsAbsPosFromStrict.mono`, `IsAbsPosFromWeak.mono`, `parametric_caseSplit_sound_weak`, `parametric_caseSplit_sound_strict` |
| Section 3: Insufficiency of `μ = 1` & `(μ + 1)^n` branch count (L350–351, L365–367) | `shiftedSquarePoly`, `isAbsPosFromStrict_shiftedSquarePoly`, `not_isAbsPosFromWeak_shiftedSquarePoly_of_lt`, `threshold_one_insufficient`, `card_caseSplitBranches` |
| Section 4 Theorem: Positivity of linear polynomials iff absolute positiveness (L385–413) | `linearPoly`, `linearPoly_pos_iff`, `linearPoly_eval_pos_iff`, `linearPoly_nonneg_iff`, `isPosOnNat_iff_isAbsPosStrict_of_totalDegree_le_one`, `isNonnegOnNat_iff_isAbsPosWeak_of_totalDegree_le_one` |
| Section 4: Equivalence of threshold-`μ` and conventional criteria on linear polynomials (L380–383) | `isAbsPosFromStrict_iff_isAbsPosStrict_of_totalDegree_le_one`, `isAbsPosFromWeak_iff_isAbsPosWeak_of_totalDegree_le_one` |
| Section 5: Non-monotonicity of `p(x) = 2 - 2 x + x²` (L441–444) | `illustrativeDiffPoly_eval_012`, `illustrativeDiffPoly_not_monotone` |

## Upstream Libraries Reused

- `Mathlib.Algebra.MvPolynomial.Eval`, `Mathlib.Algebra.MvPolynomial.Degrees` (`MvPolynomial`, `eval`, `aeval`, `map`, `coeff`, `totalDegree`).
- `Mathlib.ModelTheory.Syntax` (`FirstOrder.Language`, `FirstOrder.Language.Term`, `Term.subst`).
- `Cslib.Foundations.Relation.Termination` (`Relation.Terminating`, `Relation.Terminating.of_le`).
