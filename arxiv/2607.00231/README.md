# Formalization of `arXiv:2607.00231v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Roozbeh Gharakhloo and Nicholas S. Witte, *"The $2j-k$ and $j-2k$
Bi-orthogonal Polynomials on the Unit Circle: Further Properties and Riemann-Hilbert
Characterizations"*, `arXiv:2607.00231v1` (`GW2.tex`).

## Formalization Notes

The notes below record statement discrepancies encountered when formalizing Roozbeh Gharakhloo and
Nicholas S. Witte, *"The $2j-k$ and $j-2k$ Bi-orthogonal Polynomials on the Unit Circle: Further
Properties and Riemann-Hilbert Characterizations"*, `arXiv:2607.00231v1`
(`GW2.tex`). Both entries below are verified directly against the
compiled LaTeX source with compiling counterexamples on smooth, strictly nonvanishing weights on the
unit circle $\mathbb{T} = \{z \in \mathbb{C} : |z| = 1\}$ and corresponding sharp repaired
formulations proved under standard Lean axioms.

### 1. Missing Origin Nondegeneracy Conditions in Theorem 4

* **Source location (`arXiv:2607.00231v1`, `GW2.tex`)**: Section 1, Theorem 4 (lines 784–809), and Section 6.2 (lines 2700–3056).
* **Printed statement**: Assuming only that the $2j-k$ Riemann--Hilbert problem
  **RH**-$\boldsymbol{Y1}$--**RH**-$\boldsymbol{Y3}$ is solvable, Theorem 4
  concludes that $D_{2m}^{(r)} D_{2m-1}^{(r)} D_{2m-2}^{(r)} \neq 0$ and that
  $\boldsymbol{A}_m(r)\boldsymbol{Y}_m(z;r) = \boldsymbol{\Xi}_m(z;r)$.
* **Note**: **RH**-$\boldsymbol{Y1}$--**RH**-$\boldsymbol{Y3}$ alone do not exclude
  vanishing of the slanted moment determinant $D_{2m}^{(r)}$ (even for smooth, strictly
  nonvanishing Hölder weights on $\mathbb{T}$). In the proof in Section 6.2 (lines 2764–2774),
  the text assumes that replacing $F = P_{2m}$ by a second monic degree-$2m$ solution of the
  orthogonality equations produces a second solution $\widetilde{\boldsymbol{Y}}$ of
  **RH**-$\boldsymbol{Y1}$--**RH**-$\boldsymbol{Y3}$ using the *same* normalization matrix
  $\boldsymbol{A}_m(r)$, whereas changing the $(1, 3)$-entry $G_{2m}$ alters the leading
  normalization coefficient $\mathfrak{g}_{2m}^{(r)}$ or its compatibility with rows $2$ and $3$ at
  $z = 0$ unless the solution $\boldsymbol{Y}_m$ satisfies nondegeneracy at the origin (matching the
  rank-$3$ conditions explicitly imposed for the $j-2k$ problem in **RH**-$\boldsymbol{X3}$).
* **Formalized counterexample** (`Papers/arxiv_2607_00231/YRHPOriginAndErratum1.lean`,
  `thmYConverse_counterexample` / `erratum1Y_isYRHPSolution`):
  Take $m = 1$, $r = 0$, and the smooth, strictly nonvanishing weight $w(\zeta) = 2 + \zeta^{-2}$ on
  $\mathbb{T}$ (so $w_0 = 2$, $w_{-2} = 1$, and $w_\ell = 0$ otherwise, giving
  $1 \le |w(\zeta)| \le 3$ and $1/2$-Hölder continuity on $\mathbb{T}$). Here
  $$
  D_2^{(0)} = \det \begin{pmatrix} w_0 & w_{-1} \\ w_2 & w_1 \end{pmatrix} = \det \begin{pmatrix} 2 & 0 \\ 0 & 0 \end{pmatrix} = 0,
  $$
  yet the explicit $3 \times 3$ piecewise matrix
  $$
  \boldsymbol{Y}(z) = \begin{cases}
    \begin{pmatrix} z^2 & 0 & 4z^2 + 2 \\ z & 1 & 0 \\ -1/2 & 0 & -2 \end{pmatrix}, & |z| < 1, \\[14pt]
    \begin{pmatrix} z^2 & 0 & 0 \\ z & 1 & 0 \\ -1/2 & 0 & z^{-2} \end{pmatrix}, & |z| > 1
  \end{cases}
  $$
  is proved to satisfy every condition of `IsYRHPSolution erratum1Weight 1 0 erratum1Y`
  (**RH**-$\boldsymbol{Y1}$--**RH**-$\boldsymbol{Y3}$ with $\overset{\infty}{Y}_{2,31} = -1/2 \neq 0$).
  (For this solution, $Y_{23}(0) = Y_{23}''(0) = 0$, violating the origin determinant condition.)
* **Adjusted formulation** (`Papers/arxiv_2607_00231/YRHPConverse.lean`,
  `matrixY_converse_of_isYRHPSolution`; forward necessity checked in `YRHPOriginAndErratum1.lean`,
  `matrixY_origin_nondegeneracy`):
  Adding the two origin nondegeneracy hypotheses at $z = 0$,
  $$
  Y_{33}(0) \neq 0 \qquad \text{and} \qquad Y_{23}(0) \cdot \frac{Y_{33}''(0)}{2} - \frac{Y_{23}''(0)}{2} \cdot Y_{33}(0) \neq 0,
  $$
  both of which hold for the forward construction `matrixY w r m` under the hypotheses of
  Theorem 3, restores the full converse conclusion:
  $D_{2m}^{(r)} \neq 0$, $D_{2m-1}^{(r)} \neq 0$, $D_{2m-2}^{(r)} \neq 0$,
  $D_{2m-1}^{(r-2)} \neq 0$, $\mathfrak{g}_{2m-2}^{(r)} \neq 0$, $\boldsymbol{A}_m(r)$ is
  invertible, and $\boldsymbol{Y}(z) = \boldsymbol{Y}_m(z; r)$ on $\mathbb{C} \setminus \mathbb{T}$.

### 2. Degree Index Typographical Discrepancy in the Section 8 $\mathfrak{g}$-Ratio Equation (`g-ratio`)

* **Source location (`arXiv:2607.00231v1`, `GW2.tex`)**: Section 8, equation labeled `g-ratio` (lines 4513–4516).
* **Printed statement**:
  $$
  \frac{\mathfrak{g}_{2m-1}^{(r)}}{\mathfrak{g}_{2m-2}^{(r)}} = \delta_{2m}^{(r)} + \eta_{2m}^{(r-2)}.
  $$
* **Note**: In Eq. (65) (Section 2),
  $\mathfrak{g}_{n+1}^{(r)} / \mathfrak{g}_n^{(r)} = \delta_n^{(r)} + \eta_n^{(r-2)}$.
  Specializing to $n = 2m - 2$ gives index $2m - 2$ on the right-hand side, whereas
  the Section 8 equation labeled `g-ratio` prints index $2m$ (which corresponds to $m \mapsto m + 1$, used subsequently at line 4526).
* **Formalized counterexample** (`Papers/arxiv_2607_00231/WitnessAndErratum2.lean`,
  `erratum2_gRatio_counterexample` / `witnessWeight_erratum2_gRatio`):
  For $m = 1$, $r = 0$, and the smooth strictly nonvanishing ($|w(\zeta)| \ge 3$ on $\mathbb{T}$)
  Laurent-polynomial weight `witnessWeight` with moments
  `{-4 ↦ 2, -3 ↦ 1, -2 ↦ 3, -1 ↦ 1, 0 ↦ 16, 1 ↦ 2, 2 ↦ 1, 3 ↦ 1, 4 ↦ 1, 5 ↦ 1}`,
  all slanted determinants entering both the repaired and printed formulas are nonzero and
  `IsYRHPSolution witnessWeight 1 0 (matrixY witnessWeight 0 1)` holds, while
  $$
  \frac{\mathfrak{g}_1^{(0)}}{\mathfrak{g}_0^{(0)}} = \frac{13}{48} \neq \frac{5611}{17066} = \delta_2^{(0)} + \eta_2^{(-2)}.
  $$
* **Adjusted formulation** (`Papers/arxiv_2607_00231/RHPToRecurrence.lean`,
  `gCoeff_div_gCoeff_eq_delta_add_eta`, `gCoeff_div_gCoeff_two_mul_sub_two`):
  For $1 \le m$ (assuming the relevant `detD` denominators are nonzero),
  $$
  \frac{\mathfrak{g}_{2m-1}^{(r)}}{\mathfrak{g}_{2m-2}^{(r)}} = \delta_{2m-2}^{(r)} + \eta_{2m-2}^{(r-2)},
  $$
  which matches `polyP_pure_recurrence` term by term at $n = 2m - 2$ (`polyP_pure_recurrence_even_of_rhp`).

## Source & Attribution

- **Title**: *The $2j-k$ and $j-2k$ Bi-orthogonal Polynomials on the Unit Circle: Further Properties and Riemann-Hilbert Characterizations*
- **Author(s)**: Roozbeh Gharakhloo, Nicholas S. Witte
- **Copyright**: Copyright © 2026 Roozbeh Gharakhloo, Nicholas S. Witte (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.00231 (`arXiv:2607.00231v1`); arXiv math.CA (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All results in this formalization are proved in Lean 4 (`v4.36.0`) under **standard Lean
axioms** (`propext`, `Classical.choice`, `Quot.sound`), with no `sorry`, no custom axioms, and no
megatheorem axioms.

For analytic Riemann--Hilbert and Cauchy-jump results on the unit circle (`matrixY_isYRHPSolution`,
`matrixY_converse_of_isYRHPSolution`, `large_z_gives_P_orthogonality`, `matrixX_isXRHPSolution`,
`x_converse`, `xConverse_detE_ne_zero`, `xConverse_genericWeightDet_ne_zero`,
`xConverse_isUnit_matrixB_det`, `xConverse_matrixB_mul_eq_matrixPhi`, `xConverse_eq_matrixX`,
`large_z_gives_S_orthogonality`, `matrixY_succ_eq_matrixPsiPoly_mul`,
`matrixXi_succ_eq_mul_matrixPsiPoly`, `rhp_four_term_recurrence`, `rhp_aux_equation`, and
`polyP_pure_recurrence_even_of_rhp`), the weight $w : \mathbb{C} \to \mathbb{C}$ is explicitly
assumed to satisfy an $\alpha$-Hölder bound on $\mathbb{T} = \{z \in \mathbb{C} : |z| = 1\}$ with
$\alpha \in (0, 1)$, matching the standard Plemelj--Sokhotskii / Cauchy-transform setting on the
unit circle. In `IsYRHPSolutionCore`, `IsYRHPSolution`, `IsXRHPSolutionCore`, `IsXRHPSolution`,
and the Riemann--Hilbert Theorems 3--6 and Section 8 theorems, the degree parameter $m : \mathbb{N}$
is guarded by `1 ≤ m` so that $2m - 1$ and $2m - 2$ are genuine nonnegative polynomial degrees.

Two statement discrepancies discovered in `arXiv:2607.00231v1` are documented with explicit
counterexamples and sharp amended formulations in `## Formalization Notes`:
1. Theorem 4 omits origin nondegeneracy conditions at $z = 0$
   (`thmYConverse_counterexample`, repaired in `matrixY_converse_of_isYRHPSolution`).
2. The Section 8 equation labeled `g-ratio` prints index `2m` rather than `2m - 2` on the right-hand side
   (`erratum2_gRatio_counterexample`, repaired in `gCoeff_div_gCoeff_two_mul_sub_two`).

## Module Map

| Module | Contents | Source coverage |
|:--- |:--- |:--- |
| `SlantedMoments.lean` | $2j-k$ and $j-2k$ moment matrices `momentMatD`, `momentMatE`, bordered determinants `circDetD`, `hatDetE`, duality | Eqs. (3), (4), (37), Sec. 8 ($\overset{\circ}{D}_n^{(r)}$) |
| `Polynomials.lean` | Determinantal bi-orthogonal polynomials `polyP`, `polyQ`, `polyR`, `polyS`, norms `normH`, `normG`, `subLead*`, `recipPoly`, `oddPartQuot` | Eqs. (12)–(18), (26) |
| `PairingsAndTransforms.lean` | Algebraic and circle pairings, `circleMoment`, `reproducingKernel`, `mixedMomentIntegral`, `assocG`, `assocH`, `uCoeff`, `hHatCoeff` | Eqs. (6)–(7), (21)–(22), (50), (103) |
| `RecurrenceDefs.lean` | Recurrence coefficients `recCoeffDelta`/`Eta`/`Beta`/`Alpha`, multiplication action coefficients, `gCoeff`, `hCoeff`, `matrixA`, `matrixB`, `genericWeightDet` | Secs. 2–3, Eqs. (23)–(27), (35)–(38) |
| `RHPDefs.lean` | $3\times 3$ matrices `matrixXi`, `matrixY`, `matrixPhi`, `matrixX`, jump matrices, `matrixLambda`, `matrixL`, `matrixPsi`, `IsYRHPSolution`, `IsXRHPSolution` | Eqs. (25), (28)–(31), (34), (42)–(44), Sec. 8 |
| `BiOrthogonalExistence.lean` | Existence, uniqueness, bi-orthogonality, norms, zero-point evaluations/derivatives, `matrixB` determinant, Fourier identities, LDU decomposition | Theorems 1–2, Eqs. (36), (158) |
| `DodgsonCondensation.lean` | General Dodgson condensation (Eq. (20)), slanted reductions, bordered $\overset{\circ}{D}_n^{(r)}$ identity, five- and six-term Section 8 identities | Eqs. (20), (63), Sec. 8 |
| `PureRecurrences.lean` | Third-order four-term recurrences for `polyP`, `polyQ`, `recipPoly n (polyQ ...)`, subleading recurrences, $Q'_n(0; r)$ recurrence | Sec. 2 (Theorem 8, Proposition 2, Lemma 5), Sec. 8 |
| `MultiplicationAction.lean` | Monic basis inversion, multiplication by $z$ and $z^2$ in `polyP`/`polyQ` bases, mixed moment integral shift identities | Sec. 3 (Lemmas 6–7, Eq. (103)) |
| `MultipleIntegrals.lean` | Slanted multiple integrals, Andréief evaluation, bi-bordered $Q$- and $P$-determinants, `[GW]` Theorem 5.9 reductions | Sec. 4 (Lemmas 8–10, Eqs. (47)–(48), (174)) |
| `ChristoffelDarboux.lean` | Shifted Vandermonde lemma, gap-two $P$-determinant, mixed quadratic $P$--$Q$ and $3\times 3$ determinantal Christoffel--Darboux formulas | Sec. 5, Theorem 7 (Eq. (49)), Proposition 1 (Eq. (51)), Lemmas 11–12 |
| `YRHPForward.lean` | Cauchy representations, asymptotics, boundary jump of `assocG`, `matrixY_asymptotic_with_Y2`, forward RHP solution `matrixY_isYRHPSolution` | Sec. 6.1, Theorem 3 |
| `YRHPUniqueness.lean` | Determinant $1$ and uniqueness for `IsYRHPSolution`, column symmetry, large-$z$ extraction of $2j-k$ orthogonality | Lemmas 1, 2, 13 |
| `YRHPOriginAndErratum1.lean` | Explicit $m=1, r=0$ counterexample `thmYConverse_counterexample` to unguarded Theorem 4 and forward origin nondegeneracy | Note 1, Secs. 1 & 6.2 |
| `YRHPConverse.lean` | Sharp repaired converse `matrixY_converse_of_isYRHPSolution` | Repaired Theorem 4, Sec. 6.2 |
| `AssocHCauchy.lean` | Cauchy representations, holomorphy, $z \to 0$ limit $\widehat{H}_n(s)$, $O(z^{-2n-6})$ expansion, boundary jump of `assocH` | Sec. 7.1 (asymptotics and boundary jump of $H_n$) |
| `XRHPForward.lean` | Invertibility of `matrixB`, $O(z^{-2})$ and refined third-column asymptotics, rank-$3$ nondegeneracy, forward RHP solution `matrixX_isXRHPSolution` | Sec. 7.1, Theorem 5 |
| `XRHPUniqueness.lean` | Determinant $1$ and uniqueness for `IsXRHPSolution`, column symmetry, large-$z$ $j-2k$ orthogonality extraction, `assocHGen` | Lemmas 3, 4, 15 |
| `XRHPRowReconstruction.lean` | Taylor expansion of `X` column $0$ at $z = 0$, rank-$3$ equivalence with unique `L`, linear row relations, `IsUnit L.det` | Sec. 7.2, Lemma 14 |
| `XRHPConverse.lean` | Generalized `phiGen`/`bGen` construction, perturbation proof of $E_{2m}^{(s)} E_{2m-1}^{(s)} E_{2m-2}^{(s)} \neq 0$, generic condition, `x_converse` | Sec. 7.2, Theorem 6 |
| `RHPToRecurrence.lean` | Polynomial matrix `matrixPsiPoly`, RHP four-term recurrence, auxiliary equation, repaired Section 8 `g-ratio` identity, equivalence with `polyP_pure_recurrence`, $\overset{\circ}{D}_n^{(r)}$-to-$Q'_n(0)$ proof | Sec. 8 (`GW2.tex:4289--4623`) |
| `WitnessAndErratum2.lean` | Smooth strictly nonvanishing witness `witnessWeight`, `erratum2_gRatio_counterexample`, joint non-vacuity witness `joint_nonvacuity_witness` | Sec. 8 (Note 2), joint non-vacuity across Theorems 3, 5, and Sec. 8 |

## Upstream Reusable Components

Shared paper-independent machinery resides in `Mathlib`, `TauCeti`, two pre-existing `PaperLib`
leaves (`Condensation` and `CircularMorris`), and a reusable `PaperLib` leaf added alongside
this formalization (`CircleCauchyTransform`), all used via standard imports:

* `PaperLib.Analysis.Complex.CircleCauchyTransform` (added alongside this formalization; Cauchy
  integrals and Plemelj--Sokhotskii boundary theory on the unit circle for Hölder weights, and
  Morera/Painlevé piecewise-holomorphic glue across `Metric.sphere 0 1`).
* `PaperLib.LinearAlgebra.Determinant.Condensation` (`Matrix.interiorCore`,
  `Matrix.det_interiorCore_mul_det`, `Matrix.det_sylvesterBordered`).
* `PaperLib.Probability.RandomMatrix.CircularMorris` (`zeroTwoPiProbMeasure`,
  `andreief_integral_eq_det_measure_complex`, `integral_exp_I_mul_zeroTwoPi`).
