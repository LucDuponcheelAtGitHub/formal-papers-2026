# The Domb Apéry-Limit and a Proof of the Ramanujan Machine Conjecture Z2 (`arXiv:2604.06239v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Alex Shvets**, *"The Domb Apéry-limit and a proof of the Ramanujan
Machine conjecture Z2"* (`arXiv:2604.06239v1`, submitted `2026-04-05`, updated `2026-04-09`),
exported by `Papers/arxiv_2604_06239.lean` inside `namespace Papers.arxiv_2604_06239`.

Every definition, lemma, proposition, theorem, corollary, and remark in the source paper is
formalized and proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`),
with no additional axioms, external megatheorems, or conditional hypotheses.

## Formalization Notes

Source: Alex Shvets, *"The Domb Apéry-limit and a proof of the Ramanujan Machine conjecture Z2"*,
`arXiv:2604.06239v1` (submitted `2026-04-05`, updated `2026-04-09`, `domb_apery_lim.tex`).

### 1. Inhomogeneous Right-Hand Side in Ordinary Differential Form (`domb_apery_lim.tex`, line 285)

- **Source location**: Section 3 (*Modular parametrization and the Eichler integral*),
  `domb_apery_lim.tex`, lines 276–285 (`arXiv:2604.06239v1`).
- **Statement in source**: After recording the inhomogeneous $\theta$-operator equation Eq. (13),
  $$\bigl[\theta^3 - 2z(2\theta + 1)(5\theta^2 + 5\theta + 2) + 64z^2(\theta + 1)^3\bigr]\mathcal{B} = z,$$
  lines 280–285 rewrite the operator in ordinary differential form Eq. (14),
  $$z^2(4z - 1)(16z - 1)y''' + 3z(128z^2 - 30z + 1)y'' + (448z^2 - 68z + 1)y' + 4(16z - 1)y = 0$$
  for $y = \mathcal{A}$, and state *"and the same equation with right-hand side $z$ for
  $y = \mathcal{B}$."*
- **Mathematical note**: Because $\theta = z\,\mathrm{d}/\mathrm{d}z$, the $\theta$-operator
  $L_\theta$ and the ordinary differential operator $L_{\mathrm{ord}}$ of Eq. (14) are related for
  analytic $y$ by the exact factorization
  $$L_\theta(y)(z) = z \cdot L_{\mathrm{ord}}(y)(z)$$
  (`Papers.arxiv_2604_06239.dombThetaOperator_eq_mul_dombOrdinaryOperator`). Dividing
  $L_\theta(\mathcal{B})(z) = z$ by $z$ therefore gives right-hand side $1$, not $z$:
  $$L_{\mathrm{ord}}(\mathcal{B})(z) = 1 \qquad (|z| < 1/16).$$
  Evaluating at $z = 0$ directly confirms this: since $\mathcal{B}(0) = B_0 = 0$ and
  $\mathcal{B}'(0) = B_1 = 1$,
  $$L_{\mathrm{ord}}(\mathcal{B})(0) = 0 + 0 + 1 \cdot \mathcal{B}'(0) - 4\mathcal{B}(0) = 1 \ne 0.$$
- **Formalization in Lean**:
  - Counterexample on the genuine generating series `dombCompanionGenSeries`:
    `Papers.arxiv_2604_06239.dombOrdinaryOperator_dombCompanionGenSeries_zero`,
    `Papers.arxiv_2604_06239.dombOrdinaryOperator_dombCompanionGenSeries_zero_ne`, and
    `Papers.arxiv_2604_06239.not_dombOrdinaryOperator_dombCompanionGenSeries_eq_id` in
    `Papers/arxiv_2604_06239/GeneratingSeries.lean`.
  - Amended statement:
    `Papers.arxiv_2604_06239.dombOrdinaryOperator_dombCompanionGenSeries` (for
    $z \in \mathrm{ball}(0, 1/16)$) and
    `Papers.arxiv_2604_06239.dombOrdinaryOperator_dombCompanionGenSeriesExt` (throughout
    `dombSlitDisc`).
- **Downstream impact**: None. In the proof of Proposition 3.1 (Eq. (24), `domb_apery_lim.tex`,
  line 354), dividing $L_{\mathrm{ord}}(\mathcal{B})(z) = 1$ by the leading coefficient
  $z^2(4z - 1)(16z - 1)$ and changing variable via $z = \xi(\tau)$ multiplies by
  $(D\xi)^3 = \xi^3 (D\xi / \xi)^3$, yielding $\xi^3 / \xi^2 = \xi$ in the numerator of
  $\Phi(\tau) = (D\xi / \xi)^3 \frac{\xi}{A(1 - 4\xi)(1 - 16\xi)}$, which matches Eq. (24)
  and all subsequent results verbatim.

## Source & Attribution

- **Title**: *The Domb Apéry-limit and a proof of the Ramanujan Machine conjecture Z2*
- **Author(s)**: Alex Shvets
- **Copyright**: Copyright © 2026 Alex Shvets (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2604.06239v1 (`arXiv:2604.06239v1`, submitted `2026-04-05`, updated `2026-04-09`); arXiv math.NT (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Main Theorems

All declarations reside in `namespace Papers.arxiv_2604_06239`:

1. **Theorem 1.1 — Domb Apéry-limit** (`tendsto_dombCompanion_div_dombNumber_real`,
   `tendsto_dombCompanion_div_dombNumber`, `tendsto_div_dombNumber_of_recurrence_real`,
   `tendsto_div_dombNumber_of_recurrence` in `MainTheorems.lean`):
   For the Domb numbers $D_n = \sum_{k=0}^n \binom{n}{k}^2 \binom{2k}{k} \binom{2(n-k)}{n-k}$
   (`dombNumber`) and the rational companion sequence $B_n$ (`dombCompanion`) satisfying
   $B_0 = 0$, $B_1 = 1$, and
   $(n+1)^3 u_{n+1} = 2(2n+1)(5n^2 + 5n + 2) u_n - 64 n^3 u_{n-1}$ for $n \ge 1$,
   $$\lim_{n \to \infty} \frac{B_n}{D_n} = \frac{7}{24}\zeta(3).$$
2. **Theorem 1.2 — Domb sum** (`hasSum_domb_series`, `tsum_domb_series`,
   `hasSum_domb_series_subtype`, `tsum_domb_series_subtype`, `hasSum_domb_series_complex`,
   `tsum_domb_series_complex` in `MainTheorems.lean`):
   $$\sum_{n \ge 1} \frac{64^n}{n^3 D_n D_{n-1}} = \frac{56}{3}\zeta(3).$$
3. **Theorem 1.3 — Ramanujan Machine continued-fraction conjecture Z2**
   (`tendsto_ramanujanZ2ContFract_convs`, `tendsto_ramanujanZ2ContFract_convs'`,
   `tendsto_ramanujanZ2ContFractRat_convs` in `MainTheorems.lean`):
   The generalized continued fraction `ramanujanZ2ContFract : GenContFract ℝ` with head $a_0 = 2$,
   partial denominators $a_n = (2n + 1)(5n^2 + 5n + 2)$, and partial numerators $b_n = -16 n^6$
   converges (under both continuant convergents `convs` and nested-fraction evaluation `convs'`)
   to
   $$\frac{12}{7\zeta(3)}.$$

## Module Structure

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_2604_06239/Recurrence.lean` | Domb numbers `dombNumber`, creative-telescoping recurrence (`dombNumber_recurrence`), companion sequence `dombCompanion`, discrete Wronskian (`dombWronskian_eq`), finite telescoping (`sum_domb_telescoping`), and continuant identities (`ramanujanZ2ContFract_nums`, `ramanujanZ2ContFract_dens`, `ramanujanZ2ContFract_convs`, `ramanujanZ2ContFract_convs_eq_convs'`). |
| `Papers/arxiv_2604_06239/GeneratingSeries.lean` | Generating functions `dombGenSeries` and `dombCompanionGenSeries`, third-order $\theta$-operator (`dombThetaOperator`) and ordinary operator (`dombOrdinaryOperator`), and radial ODE analytic continuation to `dombSlitDisc` (`dombGenSeriesExt`, `dombCompanionGenSeriesExt`). |
| `Papers/arxiv_2604_06239/LFunctions.lean` | Fourier coefficients `dombEisensteinCoeff`, Dirichlet series and $\zeta$-factorizations for `dombGLFunction` and `dombLStar`, special values at $s = 1, 2, 3, 4$, functional equation (`dombLStar_funcEq`, `dombCompletedLStar_funcEq`), residue limits at $s = 0, -1, -2$, and Phragmén–Lindelöf / Stirling vertical-strip decay bounds. |
| `Papers/arxiv_2604_06239/ModularParametrization.lean` | Level-$6$ Dedekind eta quotients `dombXi` and `dombA`, weight-$2$ and weight-$4$ Eisenstein combinations on $\Gamma_0(6)$ (`dombGModularForm`, `dombG`), and modular differential identities proved via Sturm bounds. |
| `Papers/arxiv_2604_06239/AtkinLehner.lean` | Determinant-$3$ Atkin–Lehner matrix `dombW`, slash operator `dombSlash`, transformation laws for $\xi$, $A$, $E_4(d\tau)$, and $g \mid_4 W = -g$ (`dombG_slash_dombW`), and Bol's identity (`bol_identity_dombW`, `bol_identity_dombW_coord`). |
| `Papers/arxiv_2604_06239/EllipticFixedPoint.lean` | Order-$2$ elliptic fixed point `dombTauStar`, $W$-invariant geodesic `dombGeodesic`, evaluation $\xi(\tau_*) = 1/16$ (`dombXi_dombTauStar`), ramification of order $2$ (`iteratedDeriv_two_dombXi_dombTauStar_ne_zero`), and fixed-point derivative $A'(\tau_*) = 2i\sqrt{3}\,A(\tau_*)$ (`deriv_dombA_dombTauStar`). |
| `Papers/arxiv_2604_06239/EichlerIntegral.lean` | Weight-$-2$ Eichler integral `dombEichler`, variation-of-constants expression `dombPhi` (`dombPhi_eq_neg_dombG`), $D^3 E = -g$ (`iterate_three_normalizedDerivOfComplex_dombEichler`), and global modular identities $A = \mathcal{A}(\xi)$ and $AE = \mathcal{B}(\xi)$ on `dombParamDomain`. |
| `Papers/arxiv_2604_06239/PeriodPolynomial.lean` | Period polynomial `dombPeriodPoly`, geodesic restriction `dombGeodesicEichler`, Mellin transform (`mellin_dombGeodesicEichler`) and Mellin inversion (`dombGeodesicEichler_eq_neg_mellinInv`), contour-shift functional equation (`dombGeodesicEichler_functional_eq`), Atkin–Lehner law (`dombEichler_atkinLehner`), and derivative relation `dombEichler_dombTauStar_add_deriv`. |
| `Papers/arxiv_2604_06239/LocalAsymptotics.lean` | Regular singular point $z_0 = 1/16$ and indicial polynomial `dombIndicialPoly` (`dombIndicialPoly_eq_zero_iff`, `dombOrdinaryOperator_frobenius`), local square-root expansions (`isBigO_dombGenSeriesExt_local`, `isBigO_dombCompanionGenSeriesExt_local`), derivative ratio (`dombBeta1_div_dombAlpha1`), and Flajolet–Odlyzko coefficient transfer (`isEquivalent_dombNumber`, `isEquivalent_dombCompanion`, `tendsto_dombCompanion_div_dombNumber_eq_ratio`). |
| `Papers/arxiv_2604_06239/MainTheorems.lean` | Branching ratio $\beta_1 / \alpha_1 = \frac{7}{24}\zeta(3)$ (`dombBeta1_div_dombAlpha1_eq_zeta`), proofs of Theorems 1.1, 1.2, and 1.3, punctured-neighborhood meromorphic $L^*$-symmetry (`dombLStar_funcEq_nhdsNE`), and Remark 6.2 (`dombEichler_dombTauStar_ne_neg_dombGLFunction_three`, `deriv_dombEichler_dombTauStar_ne_zero`). |

## Canonical Shared Carriers

The formalization states all results directly on standard upstream carriers:
- Generalized continued fractions `GenContFract ℝ` and `GenContFract ℚ` (`Mathlib.Algebra.ContinuedFractions.Basic`).
- Riemann zeta and Dirichlet series `riemannZeta`, `LSeries`, and `ArithmeticFunction.sigma 3` (`Mathlib.NumberTheory.LSeries.RiemannZeta`, `Mathlib.NumberTheory.ArithmeticFunction.Misc`).
- Upper half-plane $\mathbb{H}$, Dedekind eta `ModularForm.eta`, Eisenstein series `EisensteinSeries.E₄` and `TauCeti.EisensteinSeries.correctedE2`, Eichler integrals `TauCeti.eichlerIntegral`, and Bol's identity (`PaperLib.NumberTheory.ModularForms.BolIdentity`).
- Mellin transform `mellin` and `mellinInv` (`Mathlib.Analysis.MellinInversion`) and singularity-analysis $\Delta$-domains `Combinatorics.Analytic.rescaledDeltaDomain` (`PaperLib.Combinatorics.Analytic.DeltaTransfer`).
