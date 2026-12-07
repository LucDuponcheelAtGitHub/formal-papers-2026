# Formalization of `arXiv:2610.21800v2`

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *A number field extension of Ramanujan's identity and its integral
representation via the generalized Riemann $\Xi$-function* by Diksha Rani Bansal
(`arXiv:2610.21800v2`).

## Scope

Every theorem, lemma, corollary, and remark in the compiled LaTeX source
`Number_field_extension_of_Ramanujan_id._Bansal.tex` (`arXiv:2610.21800v2`) is formalized inside
`namespace Papers.arxiv_2610_21800` with zero `sorry`s under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`). Two minor display/hypothesis discrepancies in the compiled
source are documented in [Formalization Notes](#formalization-notes), accompanied by formalized
counterexamples in `Papers/arxiv_2610_21800/ErrataCounterexamples.lean` and sharp statements
proved in `LambdaResidueSeries.lean` and `LaurentAndDirichlet.lean`.

## Module Map

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_2610_21800/Defs.lean` | Core definitions (built on `TauCeti.normFiber`, `_root_.verticalLineIntegral`, `Complex.steenV`, `NumberField.eulerKroneckerConstant`): `absDiscr`, `idealNormCount`, `idealDivisorCount`, `completedDedekindZetaOmega`, `dedekindZetaResidueH`, `eulerKroneckerConst`, `entireXi`, `generalizedRiemannXi`, `verticalLineIntegral`, `steenFunction`, `koshliakovZ`, `ramanujanLambda`, `numberFieldLambda`, `residueTermG`, `ramanujanG`, `numberFieldG`, `residueTermH`, `seriesTermH`, `numberFieldH`, `numberFieldHInt` ($= \mathcal{H}_{K, k}$), `jacobiThetaH1` ($= \mathcal{H}_1$), `ramanujanKoshliakovH2` ($= \mathcal{H}_2$) |
| `Papers/arxiv_2610_21800/ContourShift.lean` | Vertical contour-shift residue theorems (`vertical_contour_shift_pole`, `vertical_contour_shift_holomorphic`, `vertical_contour_shift_two_poles`) and `Complex.steenV` / `steenFunction` / `koshliakovZ` identities (`steenV_eq_verticalLineIntegral`, `steenV_ofReal_eq_verticalLineIntegral`, `steenFunction_eq_steenV`, `steenFunction_singleton_zero`, `koshliakovZ_zero_left`, `koshliakovZ_zero_right`) |
| `Papers/arxiv_2610_21800/SteenBessel.lean` | Vertical integrability, abscissa independence, and special-function specializations of `steenFunction` and `koshliakovZ` (`koshliakovZ_one_zero_eq_exp`, `steenFunction_pair_eq_besselK`, `koshliakovZ_two_zero_eq_besselK`) |
| `Papers/arxiv_2610_21800/FuncEqAndBounds.lean` | Functional equations of $\Omega_K$, $\xi_K$, $\Xi_K$, asymmetric functional equation of $\zeta_K$ (**Lemma 3.1**), vertical strip bounds, and $\delta$-independence of $\lambda_K$ |
| `Papers/arxiv_2610_21800/LambdaResidueSeries.lean` | Residue series of $\lambda_K(y)$ on $\mathrm{Re}(y) > 0, |y| < 1$ (**Lemma 3.2**) and $\mathbb{F} = \mathbb{Q}$ specialization $\lambda_{\mathbb{Q}}(y) = -\lambda(y)/\pi$ (**Remark 1**) |
| `Papers/arxiv_2610_21800/LaurentAndDirichlet.lean` | Dirichlet series for $\zeta_K^k$, number-field Titchmarsh integral (`titchmarsh_xi_integral`), Laurent expansions of $\Gamma^k(s)$, $\Gamma^k(s/2)$, and $\Omega_K(s)$ at $s = 1$ (bridging `eulerKroneckerConst` and `deriv_dedekindZetaMulSubOne_one_div_residue_eq` to `NumberField.eulerKroneckerConstant`), `eulerKroneckerConst_rat`, and exact residue evaluations `residueTermH_one`, `residueTermH_two`, `residueTermG_rat` |
| `Papers/arxiv_2610_21800/RamanujanIdentity.lean` | **Theorem 2.1** (`numberField_ramanujan_identity`) and **Corollary 2.2** (`ramanujan_lost_notebook_identity`) |
| `Papers/arxiv_2610_21800/ZetaPowerTransformation.lean` | **Theorem 2.3** (`zetaPower_integral_eq_numberFieldHInt`, `zetaPower_transformation`), **Corollary 2.4** (`numberField_jacobi_theta_transformation`), **Corollary 2.5** (`jacobi_theta_transformation_and_integral`), **Corollary 2.6** (`numberField_koshliakov_formula`), and **Corollary 2.7** (`dixit_extended_ramanujan_koshliakov`) |
| `Papers/arxiv_2610_21800/ErrataCounterexamples.lean` | Formal counterexamples to the two source notes listed in [Formalization Notes](#formalization-notes) |

## Statement Correspondence

| Paper Item | Lean Declaration (`Papers.arxiv_2610_21800.*`) |
|:--- |:--- |
| Theorem 2.1 (`...:301–315`) | `numberField_ramanujan_identity` |
| Corollary 2.2 (`...:317–319`) | `ramanujan_lost_notebook_identity` |
| Theorem 2.3 (`...:321–334`), Eq. (2.3) | `zetaPower_integral_eq_numberFieldHInt`, `zetaPower_transformation` |
| Corollary 2.4 (`...:336–345`) | `numberField_jacobi_theta_transformation`, `numberFieldHInt_one_eq` |
| Corollary 2.5 (`...:347–349`), Eq. (1.3) | `jacobi_theta_transformation_and_integral`, `numberFieldHInt_rat_one_eq` |
| Corollary 2.6 (`...:352–362`), Eq. (2.4) | `numberField_koshliakov_formula`, `numberFieldHInt_two_eq` |
| Corollary 2.7 (`...:365–367`), Eq. (1.4) | `dixit_extended_ramanujan_koshliakov`, `numberFieldHInt_rat_two_eq` |
| Lemma 3.1 (`...:381–387`) | `dedekindZetaCont_asymm_funcEq` |
| Lemma 3.2 (`...:415–427`) | `numberFieldLambda_hasSum_residues`, `numberFieldLambda_eq_residue_sum` (see [Formalization Notes](#formalization-notes)) |
| Remark 1 (`...:444–467`), Eqs. (3.5)–(3.6) | `numberFieldLambda_rat_residue_zero`, `numberFieldLambda_rat_residue_one`, `numberFieldLambda_rat_residue_neg_nat`, `numberFieldLambda_rat_eq` |
| Section 3 Titchmarsh integral, Eq. (3.7) (`...:484`) | `titchmarsh_xi_integral` |
| Section 3 Laurent expansions, Eqs. (3.9)–(3.12) (`...:494–509`) | `hasDerivAt_Gamma_pow_one`, `hasDerivAt_Gamma_half_pow_one`, `hasDerivAt_cpow_at_one`, `omegaMulSubOne_one`, `hasDerivAt_omegaMulSubOne_one` (see [Formalization Notes](#formalization-notes)) |
| Section 1 Steen/Koshliakov identities, Eqs. (1.17)–(1.20) (`...:243–258`) | `steenFunction_singleton_zero`, `steenFunction_pair_eq_besselK`, `koshliakovZ_zero_left`, `koshliakovZ_zero_right`, `koshliakovZ_one_zero_eq_exp`, `koshliakovZ_two_zero_eq_besselK` |

## Formalization Notes

The following two minor display and hypothesis discrepancies were identified in the compiled LaTeX
source `Number_field_extension_of_Ramanujan_id._Bansal.tex`
(`arXiv:2610.21800v2`). Each is repairable; both counterexamples below are formally verified solely
under standard Lean axioms in `Papers/arxiv_2610_21800/ErrataCounterexamples.lean`, and all sharp
statements and downstream results are proved in full.

1. **Eq. (3.8) vs. Eq. (3.12) — missing $H_{\mathbb{F}}$ factor**
   (`Number_field_extension_of_Ramanujan_id._Bansal.tex:489–493, 503–509`, `arXiv:2610.21800v2`).
   - **Note**: Eq. (3.8) writes
     $(s - 1)\zeta_{\mathbb{F}}(s) = H_{\mathbb{F}} + \gamma_{\mathbb{F}}(s - 1) + O((s - 1)^2)$,
     whereas Eq. (3.12) (and all downstream uses in Corollaries 2.6–2.7) uses Ihara's standard
     Euler–Kronecker normalization
     $(s - 1)\zeta_{\mathbb{F}}(s) = H_{\mathbb{F}} + H_{\mathbb{F}}\gamma_{\mathbb{F}}(s - 1) + O((s - 1)^2)$.
     On $\mathbb{F} = \mathbb{Q}(i) \cong \mathbb{Q}(\zeta_4)$, one has
     $H_{\mathbb{Q}(i)} = \pi / 4 < 1$ and $c_0(\mathbb{Q}(i)) > 0$, so
     $c_0(\mathbb{Q}(i)) \neq \gamma_{\mathbb{Q}(i)} = c_0(\mathbb{Q}(i)) / H_{\mathbb{Q}(i)}$.
   - **Formalized counterexample**:
     `Papers.arxiv_2610_21800.dedekindZetaResidueH_cyclotomicField_four`,
     `Papers.arxiv_2610_21800.zeta_around_one_omits_residue_factor`.
   - **Formalized statement**:
     `Papers.arxiv_2610_21800.eulerKroneckerConst` (`NumberField.eulerKroneckerConstant` from
     `PaperLib.NumberTheory.BhargavaFactorial.EulerKronecker`),
     `Papers.arxiv_2610_21800.eulerKroneckerConst_def`,
     `Papers.arxiv_2610_21800.deriv_dedekindZetaMulSubOne_one_div_residue_eq`, and
     `Papers.arxiv_2610_21800.hasDerivAt_omegaMulSubOne_one` use the consistent Ihara
     normalization $\gamma_K = c_0(K) / H_K$, under which Eq. (3.12) holds verbatim.

2. **Lemma 3.2 — missing $|y| < 1$ hypothesis**
   (`Number_field_extension_of_Ramanujan_id._Bansal.tex:415–427`, `arXiv:2610.21800v2`).
   - **Note**: Lemma 3.2 states the residue series expansion
     $\lambda_{\mathbb{F}}(y) = R_0^{(d+1)}(y) + R_1^{(r_2+1)}(y) + \sum_{k=1}^\infty R_{-k}^{(d)}(y)$
     under only $0 < \mathrm{Re}(y) < 1$. For $\mathbb{F} = \mathbb{Q}$ and $y = \frac{1}{2} + i$,
     we have $0 < \mathrm{Re}(y) < 1$ while $|y| = \sqrt{5}/2 > 1$, and the negative-integer
     residue series $\sum_{k=1}^\infty (-1)^k \zeta(1 + k) y^k / \pi$ diverges because its general
     term does not tend to $0$.
   - **Formalized counterexample**:
     `Papers.arxiv_2610_21800.lemma32_literal_not_summable`.
   - **Amended statements**:
     `Papers.arxiv_2610_21800.numberFieldLambda_hasSum_residues`,
     `Papers.arxiv_2610_21800.numberFieldLambda_eq_residue_sum` (adding the sharp condition
     $|y| < 1$ together with $\mathrm{Re}(y) > 0$; Remark 1 then extends
     $\lambda_{\mathbb{Q}}(y) = -\lambda(y)/\pi$ to the full right half-plane $\mathrm{Re}(y) > 0$
     by analytic continuation in `Papers.arxiv_2610_21800.numberFieldLambda_rat_eq`).

## Source & Attribution

- **Title**: *A number field extension of Ramanujan's identity and its integral representation via the generalized Riemann $\Xi$-function*
- **Author(s)**: Diksha Rani Bansal
- **Copyright**: Copyright © 2026 Diksha Rani Bansal (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2610.21800 (`arXiv:2610.21800v2`); arXiv math.NT (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
