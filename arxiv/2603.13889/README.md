# A Note on the Invariants of the $L$-Functions (`arXiv:2603.13889v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Jerzy Kaczorowski and Alberto Perelli**, *A note on the invariants of the $L$-functions*, `arXiv:2603.13889v1` (*Functiones et Approximatio Commentarii Mathematici* **73** (2025), no. 1, 91–96, DOI: `10.7169/facm/240908-15-9`).

## Mathematical Overview & Scope

Every function $F$ in the extended Selberg class $\mathcal{S}^\sharp$ satisfies a Riemann-type functional equation

$$\gamma(s) F(s) = \omega \overline{\gamma}(1 - s) \overline{F}(1 - s)$$

with $|\omega| = 1$ and archimedean Gamma factor $\gamma(s) = Q^s \prod_{j=1}^r \Gamma(\lambda_j s + \mu_j)$ ($Q > 0$, $\lambda_j > 0$, $\mathrm{Re}(\mu_j) \ge 0$). While Conrey and Ghosh (1993) proved that $\gamma(s)$ is uniquely determined by $F$ up to a nonzero scalar multiple, its parameter tuple $(\omega, Q, \boldsymbol{\lambda}, \boldsymbol{\mu})$ is not unique because of Euler's factorial formula $s\Gamma(s) = \Gamma(s + 1)$ and the Legendre–Gauss multiplication formula. Applying the factorial formula introduces a nonzero rational prefactor $R(s)\gamma(s)$ outside the pure Gamma-factor class.

Kaczorowski and Perelli resolve the precise meaning of stability under these functional equations by introducing **rational extensions** $I^*(R, \omega, Q, \boldsymbol{\lambda}, \boldsymbol{\mu})$ on products $R(s)\gamma(s)$ ($R \not\equiv 0$) that agree with $I(\omega, Q, \boldsymbol{\lambda}, \boldsymbol{\mu})$ whenever $R(s)$ is a nonzero constant rational function, and proving (**Theorem**, Section 1) that $I$ is an invariant if and only if it admits a rational extension $I^*$ stable under the multiplication formula and both expanding and contracting factorial formulae. In Section 2 they construct the rational extension $H^*(n; R\gamma)$ of the Bernoulli polynomial invariants $H_F(n)$ and prove its stability; in Section 3 they prove sufficiency via the Kaczorowski–Perelli (2000) transformation theorem and construct the general rational extension $\tilde{I}(\omega_F, q_F, (H^*(n; R\gamma))_{n=0}^\infty)$ via the Kaczorowski–Perelli (2002) classification of admissible Gamma factors by basic invariants.

Every definition, intermediate identity, special-case remark, cited external theorem (Conrey–Ghosh 1993; Kaczorowski–Perelli 2000 Theorem 1; Kaczorowski–Perelli 2002 Theorem 1), and main result of `arXiv:2603.13889v1` is formalized under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `megatheorem` axioms and zero unproved hypotheses.

## Module Map

### Paper Formalization (`namespace Papers.arxiv_2603_13889`)

- `Papers/arxiv_2603_13889.lean`: Top-level umbrella re-exporting all modules of the paper.
- `Papers/arxiv_2603_13889/Defs.lean`: Tuple-data constructor `gammaFactorOfData`, `BasicInvariants`, `FunctionalEquationEquiv`, invariance predicates (`IsInvariant`, `IsInvariantFor`, `IsSelbergInvariant`), `RationalGammaFactor` with `RatFunc ℂ` projection `toRatFunc` and constant-rational characterization `isConstant_iff_exists_toRatFunc_eq_const`, extended Bernoulli invariants `hStarInvariant` ($H^*(n; R\gamma)$), `RationalExtension`, elementary moves (`MultStep`, `FactExpandStep`, `FactContractStep`, `FormulaReachable`), and `IsStableUnderFormulae`.
- `Papers/arxiv_2603_13889/Stability.lean`: Admissibility preservation, Raabe's Bernoulli polynomial multiplication theorem (`aeval_bernoulli_natCast_mul`), Legendre–Gauss multiplication identities (`gamma_eq_multFormulaConst_mul_prod`, `gamma_scale_add_eq_multFormulaConst_mul_prod`), and stability of $H^*(n; R\gamma)$ and `basicInvariants` under `MultStep`, `FactExpandStep`, and `FactContractStep` (Section 2).
- `Papers/arxiv_2603_13889/PoleOrder.lean`: Well-definedness of $H^*(n; R\gamma)$ on `RatFunc ℂ` (`hStarInvariant_eq_of_toRatFunc_eq`), reduction of any admissible Gamma factor to a reduced Gamma factor ($0 \le \mathrm{Re}(\mu_j) < 1$) via expanding factorial moves (`exists_reduced_of_gammaFactor`), and exact zero multiplicity `poleCount` of $(g(s))^{-1}$ (`exists_tendsto_inv_eval_div_pow_ne_zero`, `poleCount_eq_of_eventually_ratio_ne_zero`).
- `Papers/arxiv_2603_13889/CommonFactors.lean`: Leading-coefficient scaling `scaleLead`, forward and symmetric multiplication-only reachability (`MultReachable`, `MultSymmReachable`), and parameter-multiset synchronization for reduced (`exists_common_factors_of_poleCount_eq`) and commensurable-scale (`exists_common_factors_of_commensurable`) Gamma factors.
- `Papers/arxiv_2603_13889/Transform.lean`: Asymptotic conductor matching, pure-multiplication transformation for reduced (`multSymmReachable_of_isReduced_functionalEquationEquiv`) and commensurable ($h_F = 1$, `multSymmReachable_of_commensurable_functionalEquationEquiv`) Gamma factors, and general constructive transformation (`formulaReachable_of_functionalEquationEquiv`).
- `Papers/arxiv_2603_13889/MainTheorem.lean`: Sufficiency (`isInvariant_of_stable_rationalExtension`), Section 1 reduced, commensurable ($h_F = 1$), and $\mathrm{Im}(\boldsymbol{\mu})$ special cases (`eq_of_isReduced_stable_mult`, `eq_of_commensurable_stable_mult`, `isInvariant_of_depends_on_im_stable_mult`), explicit canonical rational extension `canonicalRationalExtension` (Section 3), main equivalence theorems (`invariant_iff_exists_stable_rationalExtension`, `selbergInvariant_iff_exists_stable_rationalExtension`, `invariantFor_iff_exists_stable_rationalExtension`, `tupleInvariant_iff_exists_stable_rationalExtension`), concrete instantiations on $d_F$, $q_F$, $\omega_F$, $H_F(n)$, and $\zeta(s)$, and non-invariance witness `not_isInvariant_conductor`.

### Reusable Library Prerequisites (`PaperLib`)

- `PaperLib/NumberTheory/SelbergClass/ExtendedClass.lean`: Archimedean `SelbergClass.GammaFactor` (`IsAdmissible`, `IsReduced`, `degree`, `structuralConductor`, `invRootNumber`, `hInvariant`), strip functional equation `SelbergClass.HasFunctionalEquation`, and the extended Selberg class `SelbergClass.ExtendedSelbergFunction.IsExtendedSelbergClass` with bridges from `SelbergClass.SelbergLFunction`.
- `PaperLib/NumberTheory/SelbergClass/ConreyGhosh.lean`: Conrey–Ghosh (1993) uniqueness of admissible Gamma factors up to nonzero scalar multiples (`SelbergClass.HasFunctionalEquation.gammaFactor_eq_const_mul`).
- `PaperLib/NumberTheory/SelbergClass/BasicInvariants.lean`: Kaczorowski–Perelli (2002, Theorem 1) determination of admissible Gamma factors up to functional-equation equivalence from $(\omega^*, q, (H_n)_{n \in \mathbb{N}})$ (`SelbergClass.GammaFactor.eq_const_mul_of_invariants_eq`).

## Source & Attribution

- **Title:** *A note on the invariants of the $L$-functions*
- **Authors / Creators:** Jerzy Kaczorowski and Alberto Perelli
- **Source:** `arXiv:2603.13889v1` — <https://arxiv.org/abs/2603.13889>; published in *Functiones et Approximatio Commentarii Mathematici* **73** (2025), no. 1, 91–96, DOI: <https://doi.org/10.7169/facm/240908-15-9>
- **Copyright:** Copyright © 2026 Jerzy Kaczorowski and Alberto Perelli
- **License:** Creative Commons Attribution 4.0 International (`CC BY 4.0`) — <https://creativecommons.org/licenses/by/4.0/> (full legal code: <https://creativecommons.org/licenses/by/4.0/legalcode>)
- **Disclaimer of Warranties:** Consistently with Section 5 of `CC BY 4.0` (<https://creativecommons.org/licenses/by/4.0/legalcode>), the original work is provided "as-is" without representations or warranties of any kind.
- **Adaptation / Modification Notice:** This directory and `Papers/arxiv_2603_13889.lean` contain an AI-generated Lean 4 formalization and accompanying documentation adapted from the `arXiv:2603.13889v1` LaTeX preprint (`note-invar.tex`), translating its mathematical definitions, lemmas, and theorems into machine-checked Lean 4 code.
- **Non-Endorsement:** Nothing in this adaptation constitutes or implies endorsement by Jerzy Kaczorowski, Alberto Perelli, or any licensor of the original work.
