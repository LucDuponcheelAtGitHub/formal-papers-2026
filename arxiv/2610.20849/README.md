# Directional Coefficient Inequalities for Strongly Starlike Mappings in Complex Banach Spaces

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Pradip Das and Nabadwip Sarkar, *Directional Coefficient Inequalities for Strongly Starlike Mappings in Complex Banach Spaces* (`arXiv:2610.20849`), based on `main.tex`.

## Source & Attribution

- **Title**: *Directional Coefficient Inequalities for Strongly Starlike Mappings in Complex Banach Spaces*
- **Author(s)**: Pradip Das, Nabadwip Sarkar
- **Copyright**: Copyright © 2026 Pradip Das, Nabadwip Sarkar (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2610.20849 (`arXiv:2610.20849v1`); arXiv math.CV (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Verification Basis

Every mathematical definition, lemma, proposition, theorem, corollary, and sharpness claim compiled in `main.tex` (`arXiv:2610.20849`) is formalized and proved in Lean 4 under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and no additional axioms or megatheorems. All one-variable prerequisite bounds cited by the paper (Ma–Minda, Ma–Owa, Ali–Singh, Cho–Kowalczyk–Kwon–Lecko–Sim, and Kowalczyk–Lecko) are proved unconditionally from first principles in `PaperLib`. Consistent with Theorem 5.5 (`pra40`–`pra41`) and Remark 4.1 (`pra28`) of the source paper, the two estimates for $|A_5|$ apply on $0 < \alpha \le \alpha_1$ and $\alpha_2 \le \alpha \le 1$ respectively, leaving the open interval $(\alpha_1, \alpha_2)$ uncovered as stated in the paper.

## Module Map

### Paper Modules (`Papers/arxiv_2610_20849/`)
- [`Papers/arxiv_2610_20849.lean`](Papers/arxiv_2610_20849/) — root export module.
- [`Defs.lean`](Papers/arxiv_2610_20849/Defs.lean) — directional coefficients (`pra1`), span-independence of norming functionals (`pra2`), the scalar-profile strongly starlike class (`pra3`–`pra5`, `pra7`), slice/lifting operators, extremal maps (`pra43`–`pra44`), and directional logarithmic definitions (`pra45`–`pra50`).
- [`SliceReduction.lean`](Papers/arxiv_2610_20849/SliceReduction.lean) — inverse/eigenvalue analysis (`pra6`), derivative identity (`pra8`–`pra9`), inverse slice identity (`pra10`–`pra11`), slice reduction (`pra12`–`pra16`), lifting via Sherman–Morrison (`pra18`), and polynomial extremal supremum equality (`pra19`–`pra20`).
- [`ExtremalsAndInequalities.lean`](Papers/arxiv_2610_20849/ExtremalsAndInequalities.lean) — one-variable coefficient and Hankel bounds (`pra22`–`pra28`), explicit radial-integral extremals (`pra42`–`pra44`), and sharp directional coefficient inequalities (`pra29`–`pra41`).
- [`LogarithmicCoefficients.lean`](Papers/arxiv_2610_20849/LogarithmicCoefficients.lean) — local holomorphic logarithm existence/uniqueness (`pra45`–`pra46`), coefficient identities (`pra47`–`pra49`), and sharp second logarithmic Hankel determinant bound (`pra50`).

### Supporting One-Variable Modules (`PaperLib/Analysis/UnivalentFunctions/`)
- [`StronglyStarlikeExtremal.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/UnivalentFunctions/StronglyStarlikeExtremal.lean) — asymmetric/symmetric extremal realizations, fifth-order Taylor expansion for $z f'(z)/f(z) = p(z)^\alpha$, and threshold roots $\alpha_0, \alpha_1, \alpha_2$.
- [`StronglyStarlikeHankel.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/UnivalentFunctions/StronglyStarlikeHankel.lean) — sharp one-variable bounds for $|a_3 - a_2^2|$, $|a_2 a_4 - a_3^2|$, $|H_{2,1}^{\log}(f)|$, and $|a_4|$.
- [`StarlikeThirdHankel.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/UnivalentFunctions/StarlikeThirdHankel.lean) — sharp three-branch bound for $|a_2 a_3 - a_4|$ with explicit sharpness in every regime.
- [`StarlikeFifthCoeff.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/UnivalentFunctions/StarlikeFifthCoeff.lean) — Ali–Singh fifth-coefficient bounds on $0 < \alpha \le \alpha_1$ and $\alpha_2 \le \alpha \le 1$ with sharpness.

## Source Correspondence

| Source item | Label(s) | Lean module / declarations |
| :--- | :--- | :--- |
| Directional coefficients | `pra1` | `Defs.lean`: `directionalCoeff`, `directionalCoeff_one` |
| Norming states on spans | `pra2` | `Defs.lean`: `normingState_eq_on_span` |
| Class $\mathcal{S}^*_\alpha(\mathbb{B})$ & remarks | `pra3`–`pra7` | `Defs.lean` (`IsScalarProfileStronglyStarlike`, `IsScalarProfileMap.profile_zero`), `SliceReduction.lean` (`ringInverse_fderiv_profile_mul_id`, `isScalarProfileStronglyStarlike_complex_iff`) |
| Derivative formula | `pra8`–`pra9` | `SliceReduction.lean`: `IsScalarProfileMap.iteratedFDeriv_zero_eq` |
| Inverse slice identity | `pra10`–`pra11` | `SliceReduction.lean`: `IsScalarProfileMap.slice_inverse_eq` |
| Slice reduction & transfer | `pra12`–`pra17` | `SliceReduction.lean`: `isStronglyStarlikeOfOrder_slice`, `directionalCoeff_eq_slice_taylorCoeff`, `mvPolynomial_eval_directionalCoeff_eq` |
| Lifting & supremum equality | `pra18`–`pra20` | `SliceReduction.lean`: `liftedMapping_isScalarProfileStronglyStarlike`, `liftedMapping_directionalCoeff_eq`, `mvPolynomial_eval_range_eq`, `sSup_mvPolynomial_eval_directionalCoeff_eq` |
| One-variable ingredients | `pra22`–`pra28` | `ExtremalsAndInequalities.lean`: `oneVar_*` declarations |
| Parameterized Fekete–Szegő | `pra29`–`pra30` | `ExtremalsAndInequalities.lean`: `norm_directional_feketeSzego_le`, extremal attainments |
| Bound for $\lvert A_2 A_3 - A_4 \rvert$ | `pra31`–`pra33` | `ExtremalsAndInequalities.lean`: `norm_directional_thirdHankel_le`, all-branch sharpness, continuity |
| Bound for $\lvert A_2 A_4 - A_3^2 \rvert$ | `pra34`–`pra35` | `ExtremalsAndInequalities.lean`: `norm_directional_secondHankel_le`, symmetric sharpness |
| Bound for $\lvert A_3 - A_2^2 \rvert$ | `pra36`–`pra37` | `ExtremalsAndInequalities.lean`: `norm_directional_coeff_three_sub_sq_le`, symmetric sharpness |
| Bounds for $\lvert A_4 \rvert$ and $\lvert A_5 \rvert$ | `pra38`–`pra41` | `ExtremalsAndInequalities.lean`: `norm_directional_fourthCoeff_le`, `norm_directional_fifthCoeff_le_first`, `norm_directional_fifthCoeff_le_second`, attainments |
| Extremal mappings | `pra42`–`pra44` | `ExtremalsAndInequalities.lean`: `symExtremalMapping_*`, `asymExtremalMapping_*` |
| Directional logarithmic coeffs | `pra45`–`pra49` | `LogarithmicCoefficients.lean`: `existsUnique_local_log_of_isScalarProfileMap`, `directionalLogCoeff_eq_slice_logCoeff`, `directionalLogCoeff_one_two_three` |
| Second log Hankel determinant | `pra50` | `LogarithmicCoefficients.lean`: `norm_directionalLogHankelDet_le`, `norm_directionalLogHankelDet_symExtremalMapping` |

## Formalization Notes

Source checked: `main.tex` (`arXiv:2610.20849`, compiled text through `\end{document}`).
