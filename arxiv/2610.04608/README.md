# Unique Operator Space Structures on a Family of Two Dimensional Banach Spaces (`arXiv:2610.04608`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete Lean 4 formalization of Samya Kumar Ray, *Unique operator space structures on a family of two dimensional Banach spaces* (`arXiv:2610.04608`), constructing uncountably many mutually non-isometric two-dimensional complex Banach spaces $E_\theta$ ($0 < \theta < \pi$) with a unique operator space structure, none isometric to $\ell_1^2$ or $\ell_\infty^2$, giving a negative answer to a question of Pisier.

All theorems are proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with no external axioms or unproven pillars. Supporting operator-space and inner-product-space results (Ruan's representation theorem and the half-line operator-valued Riesz representation) are likewise proved unconditionally under standard Lean axioms in shared modules.

## Source & Attribution

- **Title**: *Unique operator space structures on a family of two dimensional Banach spaces*
- **Author(s)**: Samya Kumar Ray
- **Copyright**: Copyright © 2026 Samya Kumar Ray (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2610.04608 (`arXiv:2610.04608v1`); arXiv math.FA (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Map

Root export module: `Papers/arxiv_2610_04608.lean` (namespace `Papers.arxiv_2610_04608`).

1. `Papers/arxiv_2610_04608/ArcSpace.lean`
   - Closed circular arc $K_\theta$ (`arcSet`), coordinate function $z$ (`arcCoord`), complex subspace $E_\theta$ (`arcComplexSubspace`), real subspace $F_\theta$ (`arcRealSubspace`), dimension lemmas, and norm formulas $\|1 - t z\|^2 = 1 + t^2 - 2 t \cos\theta$ and $\|1 + \overline{\zeta} z\| = 2$.
2. `Papers/arxiv_2610_04608/ComplexRealification.lean`
   - Appendix A (`app:complexification`): complexification conjugation `complexificationConj`, `prop:complexification`, `prop:abs`, and $(P^{1/2})_{\mathbb{C}} = (P_{\mathbb{C}})^{1/2}$.
   - Appendix B (`app:realification`): `RealificationHilbert`, complex structure `complexJ`, `opRealify`, `complexSymmetrize`, `prop:realification`, and $(P^{1/2})_{\mathbb{R}} = (P_{\mathbb{R}})^{1/2}$.
3. `Papers/arxiv_2610_04608/OperatorSpaceStructure.lean`
   - Section 2 (`sec:operator-spaces`): abstract operator space axioms (`def:abstract-operator-space`), concrete operator spaces (`def:concrete-operator-space`), Ruan's representation theorem (`thm:ruan`, proved unconditionally via `PaperLib.Analysis.OperatorSpace.Ruan`), `MIN`/`MAX` quantizations, uniqueness criterion, and $S \le C(K, \mathbb{C}) \implies \mathrm{OS}(S) = \mathrm{MIN}(S)$.
4. `Papers/arxiv_2610_04608/NonIsometry.lean`
   - Section 4 (`sec:nonisometry`): real restriction lemma (`lem:real-restriction`), non-isometry of $F_\theta$ and $E_\theta$ with $\ell_1^2$ (`cor:not-ell1`), non-isometry of $E_\theta$ with $\ell_\infty^2$ (`prop:not-ellinfty`), and pairwise non-isometry $E_\theta \simeq E_\varphi \iff \theta = \varphi$ (`prop:pairwise-nonisometric`).
5. `Papers/arxiv_2610_04608/ConstrainedDilation.lean`
   - Unconditional proof of Choi–Li constrained unitary dilation (`exists_unitary_dilation_re_ge`): every contraction $T$ with $\mathrm{Re}\,T \ge c I$ ($c \in [-1, 1]$) dilates on $H \oplus H$ to a unitary $U$ with $\mathrm{Re}\,U \ge c I$.
6. `Papers/arxiv_2610_04608/OperatorCompletion.lean`
   - Section 3 (`sec:main-results`): half-line operator polynomial Riesz representation (`prop:operator Riesz type`, via `PaperLib.Analysis.InnerProductSpace.OperatorPolynomialRiesz`), positive-block factorization (`lem:positive-block`), real and complex quadratic operator pencil completion (`lem:completion`), and the Gram corollary (`cor:gram`).
7. `Papers/arxiv_2610_04608/ArcDilation.lean`
   - Section 2 equivalence (`unique_operatorSpace_tfae`), constrained arc dilation theorem (`thm:arc` / `arc_dilation_tfae`), complete contractivity and unique operator space structure on $E_\theta$ (`thm:unique-oss` / `isCompleteContraction_arcComplexSubspace_of_opNorm_le_one`, `subsingleton_operatorSpace_arcComplexSubspace`), and the negative answer to Pisier's question (`negative_answer_pisier_question`).

Reusable library modules added alongside this paper (proved under standard Lean axioms):
- `PaperLib.Analysis.InnerProductSpace.OperatorPolynomialRiesz`: Cayley-transform proof of the half-line $[0, \infty)$ operator-valued Riesz representation theorem for real Hilbert spaces.
- `PaperLib.Analysis.OperatorSpace.Ruan`: unconditional proof of Ruan's representation theorem for abstract complex operator spaces.

## Source Correspondence

| Source Item | Lean Declaration (`Papers.arxiv_2610_04608.*`) |
|:--- |:--- |
| Section 1 / Pisier's question | `negative_answer_pisier_question` |
| `thm:unique-oss` | `isCompleteContraction_arcComplexSubspace_of_opNorm_le_one`, `subsingleton_operatorSpace_arcComplexSubspace`, `minQuantization_eq_maxQuantization_arcComplexSubspace` |
| `def:abstract-operator-space` | `abstractOperatorSpace_axioms` |
| `def:concrete-operator-space`, `\eqref{eq:concrete-matrix-norm}` | `ConcreteOperatorSpace`, `ConcreteOperatorSpace.toOperatorSpace`, `ConcreteOperatorSpace.toOperatorSpace_matrixNorm`, `ConcreteOperatorSpace.isCompleteLinearIsometry_emb` |
| `thm:ruan`, `\eqref{eq:ruan-representation}` | `HasRuanRepresentation`, `hasRuanRepresentation` |
| `\eqref{eq:min-matrix-norm}`, `\eqref{eq:max-matrix-norm}`, §2 criterion | `concreteMaxNorm`, `concreteMaxNorm_le_maxQuantization`, `minQuantization_le_concreteMaxNorm`, `concreteMaxNorm_eq_maxQuantization`, `minQuantization_matrixNorm_le_and_le_maxQuantization`, `unique_operatorSpace_tfae`, `submodule_continuousMap_operatorSpace_eq_minQuantization`, `arcComplexSubspace_operatorSpace_eq_minQuantization` |
| `prop:operator Riesz type` | `operatorPolynomial_nonneg_iff_exists_sum_hermitianSquares` |
| `lem:positive-block` | `isPositive_blockOp_iff_exists_contraction_factor` |
| `lem:completion` | `pencil_nonneg_tfae_real`, `pencil_nonneg_tfae_complex` |
| `cor:gram` | `exists_contraction_re_ge_and_blockOp_ge_gram` |
| Choi–Li Theorem 2.1 | `exists_unitary_dilation_re_ge` |
| `thm:arc` | `arc_dilation_tfae` |
| `lem:real-restriction` | `exists_realLinearIsometry_ellOne_of_norm_add_eq` |
| `cor:not-ell1` | `isEmpty_arcRealSubspace_linearIsometryEquiv_ellOne`, `isEmpty_arcComplexSubspace_linearIsometryEquiv_ellOne` |
| `prop:not-ellinfty` | `isEmpty_arcComplexSubspace_linearIsometryEquiv_ellInfty` |
| `prop:pairwise-nonisometric` | `nonempty_arcComplexSubspace_linearIsometryEquiv_iff` |
| `app:complexification` (`prop:complexification`, `prop:abs`) | `complexificationConj`, `nonneg_complexifyL2_iff`, `complexifyL2_sqrt`, `complexifyL2_modulus` |
| `app:realification` (`prop:realification`) | `RealificationHilbert`, `complexJ`, `opRealify`, `complexSymmetrize`, `opRealify_sqrt` |

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2610_04608'
lake exe axioms --module 'Papers.arxiv_2610_04608'
```
