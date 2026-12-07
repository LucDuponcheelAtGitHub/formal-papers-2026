# On the Approximate Non-Deterministic Degree of Total Boolean Functions

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete Lean 4 formalization of Samruddhi Pednekar and Supartha Podder,
*"On the Approximate Non-Deterministic Degree of Total Boolean Functions"* (`arXiv:2605.23336v1`),
verified unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`)
with zero `sorry`, zero `admit`, zero `native_decide`, and zero custom axioms.

## Source & Attribution

- **Title**: *On the Approximate Non-Deterministic Degree of Total Boolean Functions*
- **Author(s)**: Samruddhi Pednekar, Supartha Podder
- **Copyright**: Copyright © 2026 Samruddhi Pednekar, Supartha Podder (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2605.23336 (`arXiv:2605.23336v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview and Upstream Carriers

All definitions and theorems live in `namespace Papers.arxiv_2605_23336` and are built directly
on canonical upstream carriers from `Mathlib`, `Cslib`, and `CslibFrontier`:

- Boolean functions, bitstrings, weights, and sensitivity: `Cslib.BooleanFunction`,
  `Cslib.BitString`, `Cslib.BitString.{weight, flipBlock, sensitivity, sensitivityAt,
  sensitivityFor, IsSensitiveCoord, sensitiveCoords}`, `Cslib.BooleanFunction.IsSymmetric`,
  `Cslib.threshold`.
- Query complexity, polynomial degree, and decision trees:
  `Cslib.QueryComplexity.{blockSensitivity, blockSensitivityAt, blockSensitivityFor,
  certificateComplexity, certificateComplexityAt, certificateComplexityFor, IsSensitiveBlock,
  IsMinimalSensitiveBlock, IsSensitiveFamily, IsCertificate, degree, approxDegree}`,
  `Cslib.DecisionTree.complexity`.
- Boolean Fourier/low-degree space and symmetrization: `Cslib.lowDegree`,
  `Cslib.finrank_lowDegree`, `Cslib.exists_natDegree_le_eval_eq_layerAverage`, and Mathlib's
  Markov–Chebyshev derivative bound (`Polynomial.sub_mul_abs_eval_derivative_le`),
  Sauer–Shelah lemma (`Mathlib.Combinatorics.SetFamily.Shatter`), and `SimpleGraph` /
  `SimpleGraph.Iso` (`≃g`).
- Propositional DNF formulas: `Cslib.Logic.PL.{DNF, Term, Literal}`.

All asymptotic `O(·)` / `Ω(·)` / `Θ(·)` inequalities in the paper are proved with explicit
constants (and general error-parameter versions for every `ε ∈ (0, 1)` are proved via the
error amplification lemma `exists_amp_const`).

## Module Structure

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv_2605_23336/Defs.lean` | Core definitions (`ndeg`, `approxNdeg`, `approxNdegThird`, `maxApproxNdeg`, `maxApproxNdegThird`, `approxRationalDeg`, `signDegree`, `IsMonotoneBool`, `IsUnateBool`, `LiteralSubst`), error amplification, Lemma 5 (restrictions and projections), and Conjectures 1–3. |
| `Papers/arxiv_2605_23336/BasicResults.lean` | Fact 3, Lemma 4, Corollary 1 (almost all Boolean functions via Radon + Sauer–Shelah), and Lemma 6 (approximate rational degree bound). |
| `Papers/arxiv_2605_23336/MarkovNor.lean` | Univariate Markov–Chebyshev bound (Lemma 1), tight `Θ(√n)` bound for `NOR_n` and `AND_n` (Lemma 2), monotone sensitivity and certificate bounds (Lemma 7, Corollary 2), unate approximate degree bound (Lemma 8), and majority lower bound (Remark 1, Sec. 3.2). |
| `Papers/arxiv_2605_23336/Alternation.lean` | Monotone chains, alternation number (`alt`), zebra functions (`IsZebra`), Equation (2), Theorem 1, Corollary 3, and Corollary 4 (polylogarithmic-alternation zebra functions). |
| `Papers/arxiv_2605_23336/BoundedAlt.lean` | Theorem 2 and Corollary 5 for general functions with bounded alternation number (including the Appendix A double-counting argument). |
| `Papers/arxiv_2605_23336/SymmetricAndReadOnce.lean` | Symmetric functions (Lemma 9, Corollary 6, Lemma 10, Corollary 7) and read-once formulas with symmetric gates (Lemma 11, Lemma 12). |
| `Papers/arxiv_2605_23336/ReadKDNF.lean` | Minimal sensitive block bound (Lemma 13), Turán/Caro–Wei independent set theorem, Lemmas 14–17, and Theorem 3 (read-`k` DNF main theorem). |
| `Papers/arxiv_2605_23336/HypergraphProperties.lean` | Theorem 4 (`k`-uniform hypergraph properties), Corollary 8 (graph properties on `SimpleGraph`), and unconditional non-degenerate joint non-vacuity witnesses. |

## Source-to-Lean Correspondence

| Paper item (`main_arxiv.tex`) | Lean declaration(s) in `Papers.arxiv_2605_23336` | Notes |
| :--- | :--- | :--- |
| Conjectures 1–3 (Sec. 1) | `DeWolfNdegConjecture`, `ApproxNdegExactConjecture`, `ApproxNdegPolyConjecture` | Stated as `Prop` definitions (not axioms). |
| Defs. 2–6 (Sec. 2) | `ndeg`, `approxNdeg`, `approxNdegThird`, `maxApproxNdeg`, `maxApproxNdegThird`, `approxRationalDeg`, `rationalDeg`, `signDegree` | Built on `Cslib.lowDegree`; `approxNdeg_zero_eq_ndeg`, `approxNdegThird_le_two_mul_approxDegree`, `exists_amp_const`. |
| Lemma 1 (Sec. 2) | `markov_derivative_special_case`, `nat_le_two_mul_sq_of_eval_zero_eq` | Discrete Markov–Chebyshev bound (`n ≤ 2 * d² ∧ √(n / 2) ≤ d` for `d`-degree polynomials `p` with `|p(x)| ≤ h`, `p(0ⁿ) = h > 0`, and `p(x) * p(0ⁿ) ≤ 0` on `|x| = 1`, via univariate `n ≤ 2 * d²`). |
| Lemma 2 (Sec. 2) | `nor_approxNdegThird_lower`, `and_approxNdegThird_lower`, `nor_approxNdegThird_upper`, `nor_approxNdegThird_theta` | `n ≤ 8 * N(NOR_n)²`, `n ≤ 8 * N(AND_n)²`, and `N(NOR_n) ≤ 6 * √n`. |
| Fact 3 (Sec. 3.1) | `signDegree_le_two_mul_maxApproxNdeg` | `deg_±(f) ≤ 2 * M_ε(f)` for `0 < ε < 1`. |
| Lemma 4 (Sec. 3.1) | `complexity_le_of_signDegree_ge` | `D(f) ≤ (2 / c)^(1 / α) * M_ε(f)^(1 / α)` when `deg_±(f) ≥ c * n^α` (`c, α > 0`, `0 < ε < 1`). |
| Corollary 1 (Sec. 3.1) | `card_signDegree_le_le_sum_choose`, `fraction_signDegree_lt_half_le`, `almost_all_boolean_functions_satisfy_bound` | Counting bound via Radon + Sauer–Shelah; fraction of `n`-bit functions satisfying `D(f) ≤ 5 * M_ε(f)` tends to `1`. |
| Lemma 5 (Sec. 3.1) | `approxNdeg_comp_subst_le`, `maxApproxNdeg_comp_subst_le`, `approxNdeg_restrict_le`, `maxApproxNdeg_comp_not`, `maxApproxNdeg_comp_xor` | Monotonicity of `N_ε` and `M_ε` under restrictions, projections, permutations, and literal negations. |
| Lemma 6 & Remark 1 (Sec. 3.2) | `approxRationalDeg_le_two_mul_maxApproxNdeg`, `majority_approxNdegThird_lower` | `rdeg_ε(f) ≤ 2 * M_ε(f)` and `(n + 1) / 2 ≤ 8 * N(MAJ_n)²`, `n ≤ 16 * N(MAJ_n)²` (`N(MAJ_n) = Ω(√n)`). |
| Lemma 7, Corollary 2 (Sec. 3.3) | `sensitivityFor_false_le_of_monotone`, `sensitivityFor_true_le_of_monotone`, `sensitivity_le_eight_mul_maxApproxNdegThird_sq_of_monotone`, `monotone_approxDegree_and_certificate_bounds` | `s(f) ≤ 8 * M(f)²`, `bs(f) = C(f) ≤ 8 * M(f)²`, `adeg_{1/3}(f) ≤ 64 * M(f)⁴` for monotone `f`. |
| Lemma 8 (Sec. 3.3) | `unate_approxDegree_le_third`, `unate_approxDegree_bound` | `adeg_{1/3}(f) ≤ 64 * M(f)⁴` for unate `f`. |
| Eq. (2), Theorem 1, Corollaries 3–4 (Sec. 3.4.1) | `card_zerosSet_le_of_isMaxTerm`, `card_onesSet_le_of_isMinTerm`, `certificateComplexity_le_of_isZebra`, `complexity_le_of_isZebra`, `complexity_le_polylog_of_isZebra` | `C(f) ≤ 8 * alt(f) * M(f)²` and `D(f) ≤ 64 * alt(f)² * M(f)⁴` for zebra functions. |
| Theorem 2, Corollary 5 (Sec. 3.4.2, App. A) | `blockSensitivity_le_sixteen_mul_alt_mul_maxApproxNdegThird_sq`, `complexity_le_of_alt`, `complexity_le_of_alt_eps` | `bs(f) ≤ 16 * alt(f) * M(f)²` and `D(f) ≤ 4096 * alt(f)³ * M(f)⁶`. |
| Lemma 9, Corollary 6 (Sec. 3.5) | `alt_le_two_mul_approxNdegThird_of_isSymmetric`, `complexity_le_of_isSymmetric`, `linear_lower_bound_of_isSymmetric_not_isConst` | `alt(f) ≤ 2 * N(f)`, `D(f) ≤ 256 * M(f)⁶`, and `n + 1 ≤ 512 * M(f)⁶` for non-constant symmetric `f`. |
| Lemma 10, Corollary 7 (Sec. 3.5.1) | `card_le_thirty_two_mul_maxApproxNdegThird_sq_of_small_ell`, `improved_symm_lemma_const_counterexample`, `approxDegree_le_thirty_two_mul_maxApproxNdegThird_sq_of_small_ell` | `n ≤ 32 * M(f)²` (requiring `¬ Function.IsConst f`; see Formalization Notes) and `adeg_{1/3}(f) ≤ deg(f) ≤ 32 * M(f)²` (unconditional) when `min(ℓ₀, ℓ₁) < n / 5`. |
| Lemma 11, Lemma 12 (Sec. 3.6) | `maxApproxNdeg_readOnceComp_ge`, `degree_le_pow_depth_of_symReadOnce`, `maxApproxNdegThird_ge_rpow_of_symReadOnce` | `M(f ∘ (g₁, ..., g_k)) ≥ max(M(f), M(g_i))` and `deg(t) ≤ (512 * M(t)⁶)^d` for depth-`d` read-once symmetric-gate formulas. |
| Lemma 13 (Sec. 3.7) | `card_le_eight_mul_approxNdegThird_sq_of_isMinimalSensitiveBlock` | `|B| ≤ 8 * N(f)²` (resp. `8 * N(¬f)²`) for minimal sensitive blocks. |
| Lemmas 14–17, Theorem 3 (Sec. 3.7) | `dnfSize_le_eight_mul_readK_mul_width_mul_approxNdegThird_neg_sq`, `ndeg_alpha_const_counterexample`, `sensitivityFor_false_le_of_readK_dnf`, `sensitivityFor_true_le_of_readK_dnf`, `dnfMaxWidth_le_sensitivityFor_true_add_mul_false`, `dnfMaxWidth_le_approxNdegThird_of_readK_dnf`, `readK_dnf_main`, `readK_dnf_main_eps` | Complete self-contained proofs (including Turán/Caro–Wei and Bafna–Satya–Srinivasan sensitivity-width bound), giving `D(f) ≤ 2048 * k * (k + 1)² * (2k + 1)² * (N(f) * N(¬f))⁶`; Lemma 14 requires `¬ Function.IsConst f` (see Formalization Notes). |
| Theorem 4, Corollary 8 (Sec. 3.8, App. B) | `hypergraph_property_lower_bound`, `hypergraph_property_rpow_lower_bound`, `hypergraph_property_complexity_bound`, `hypergraph_property_lower_bound_eps`, `graph_property_lower_bound` | `n ≤ 1024 * k * M(P)⁶` and `D(P) ≤ (1024 * k)^k * M(P)^(6 * k)` for `k`-uniform hypergraph properties; `n ≤ 1024 * M(P)⁶` and `D(P) ≤ 1024² * M(P)¹²` for graph properties on `SimpleGraph (Fin n)`. |
| Non-vacuity witnesses | `nonvacuity_monotone_and_unate`, `nonvacuity_zebra`, `nonvacuity_readK_dnf`, `nonvacuity_symReadOnce`, `nonvacuity_graph_property` | Unconditional non-degenerate witnesses inhabiting all custom predicates. |

## Formalization Notes

- **Non-constancy in Lemma 10 (Section 3.5.1, `SymmetricAndReadOnce.lean`)**: The statement of Lemma 10 in `main_arxiv.tex` omits the assumption that `f` is non-constant, although its proof uses non-constancy when handling the `ℓ₀ = 0` boundary case. Indeed, for any `n ≥ 1`, the constant function `f ≡ false` (`D ≡ false`) is symmetric with `ℓ₀ = ℓ₁ = 0 < n / 5`, satisfies all interval-constancy and minimality conditions vacuously, and has `M(f) = 0`, contradicting `M(f) = Ω(√n)` (formalized at `n = 1` in `improved_symm_lemma_const_counterexample`, though the same construction holds for every `n ≥ 1`). The formalized theorem `card_le_thirty_two_mul_maxApproxNdegThird_sq_of_small_ell` therefore includes `¬ Function.IsConst f`, while the downstream Corollary 7 (`approxDegree_le_thirty_two_mul_maxApproxNdegThird_sq_of_small_ell`) is proved without `¬ Function.IsConst f` since `adeg(f) = deg(f) = 0` for constant functions.
- **Non-constancy in Lemma 14 (Section 3.7, `ReadKDNF.lean`)**: The statement of Lemma 14 in `main_arxiv.tex` omits the assumption that `f` is non-constant. However, the single empty-term DNF `φ = [[]]` on `n = 1` variable is a minimal read-`1` DNF computing the constant function `f ≡ true`, with size `α = 1`, maximum width `β = 0`, and `N(¬f) = 0`; this makes `α / (k * β)` degenerate and falsifies `α ≤ C * k * β * N(¬f)²` for every `C` (formalized in `ndeg_alpha_const_counterexample`). The formalized theorem `dnfSize_le_eight_mul_readK_mul_width_mul_approxNdegThird_neg_sq` therefore includes `¬ Function.IsConst f`, matching the downstream Theorem 3 (`readK_dnf_main`), which already states non-constancy in the source.
