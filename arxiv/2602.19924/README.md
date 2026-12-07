# Recovery Problem of Parametrizations from Legendre Data (`arXiv:2602.19924`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of C. Muñoz-Cabello, T. Nishimura, and R. Oset Sinha, *Recovery problem of
parametrizations from Legendre data* (`arXiv:2602.19924`, submitted 2026-02-23, `math.DG`).

## Scope

This formalization covers all definitions, lemmas, propositions, theorems, remarks, and concrete
singular-surface examples from the compiled manuscript `_23022026_recovery.tex` (Sections 2–6),
proved with zero `sorry`s strictly under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`). Minor local discrepancies in auxiliary notes, spherical-chart domain/sign
conventions, and printed Section 6 example formulas are documented with formal counterexamples and
sharp repairs in [Formalization Notes](#formalization-notes).

### Key Modeling Notes

- **Canonical carriers**: Ambient Euclidean spaces are `EuclideanSpace ℝ (Fin n)` and
  `EuclideanSpace ℝ (Fin (n + 1))`, the unit sphere is `Metric.sphere 0 1`, real-analyticity is
  `AnalyticOnNhd ℝ`, and the smooth mapping space `C^∞(U_n, ℝ^{n+1})` is endowed with the weak
  Whitney `C^∞` (compact-open `C^∞`) topology via
  `TauCeti.Geometry.Manifold.ContMDiffMap.WeakWhitney.Open`, matching the paper's description of a
  smooth generalization of the compact-open topology (`_23022026_recovery.tex:1094–1098`).
- **Global Gauss-regularity determinant**: In the proof of Lemma 4.2, the paper's argument applies
  the Identity Theorem to `Reg(ν_{f_ℓ})` on `Reg(f_ℓ)`. Because `Reg(f_ℓ)` need not be connected
  even when `U_n` is connected, we formalize the global real-analytic determinant
  `gaussRegDet f x = det(N_f(x), ∂_1 N_f(x), ..., ∂_n N_f(x))` on `U_n` (`DensityPRFHelpers.lean`),
  whose non-vanishing on `Reg(f)` is equivalent to regularity of the canonical Gauss map `ν_f`.
- **Sublemma 4.2 domain**: The real-analytic diffeomorphism `φ(u) = (tan‖u‖ / ‖u‖) • u` relating
  normal coordinates at `e_{n+1}` to gnomonic projection is formalized on its natural maximal
  domain `Metric.ball 0 (Real.pi / 2) ⊂ T_{e_{n+1}} S^n` corresponding to the open upper
  hemisphere (`sublemma4_2_normal_coord_gnomonic`).

## Module Map

| Module | Contents |
| :--- | :--- |
| `Papers.arxiv_2602_19924` (`Papers/arxiv-2602.19924.lean`) | Top-level umbrella re-exporting all paper modules. |
| `Papers.arxiv_2602_19924.Defs` | Definitions 1–5 (frontals, envelopes, regular frontals, pseudo regular frontals, Legendre data), Jacobian minors `jacobianMinor`, cofactor normal `cofactorNormal`, `phiMap`, `gaussRegDet`, `recoverFromLegendreData`, and spaces `analyticMapSet`, `regularMapSet`, `pseudoRegularFrontalSet`. |
| `Papers.arxiv_2602_19924.SphereFrame` | Spherical parametrization `sphereParam` (`ν^n`), tangent frame `sphereDeriv`/`sphereUnitDeriv`, Lemma 3.1, Proposition 1, and Section 3 domain/sign counterexamples and repairs. |
| `Papers.arxiv_2602_19924.Recovery` | Fact 1 (coordinate-free envelope characterization and representation), Eq. (1), **Theorem 1**, **Theorem 2(1)**, Note 1 (with Note 1(2) counterexample and repair), and the Section 3 non-uniqueness remark. |
| `Papers.arxiv_2602_19924.DensityRM` | Fact 2 (Identity Theorem), Cauchy–Binet identity `gram_det_eq_phiMap`, Sublemma 4.1, weak Whitney `C^∞` convergence lemmas, and **Lemma 4.1**. |
| `Papers.arxiv_2602_19924.DensityPRFHelpers` | Canonical Gauss map `canonicalGaussMap`, global determinant `gaussRegDet` and identity `gaussRegDet_sq_eq`, gnomonic/exponential/logarithm maps on `S^n_+`, and **Sublemma 4.2**. |
| `Papers.arxiv_2602_19924.DensityPRFLocal` | Coordinate swap, local inverse of `F`, quadratic perturbations `quadPerturb`, **Sublemma `sublemma_powerseries`**, Hessian identity (4.5), and **Sublemma 4.3**. |
| `Papers.arxiv_2602_19924.DensityPRF` | **Lemma 4.2** and **Theorem 2(2)** (density of `PRF` in `RM` and in `A` for arbitrary open `U_n ⊆ ℝ^n`). |
| `Papers.arxiv_2602_19924.Theorem3` | **Theorem 3** (existence and double-limit recovery for arbitrary real-analytic mappings) and joint non-vacuity witness `nonvacuity_main_theorems`. |
| `Papers.arxiv_2602_19924.Examples` | Example 1 (`example0`) and Example 2 (`example1` (1)–(5): cusp, cuspidal edge and bent cuspidal edge, cuspidal cross-cap, swallowtail, cross-cap). |
| `Papers.arxiv_2602_19924.ExamplesSec6` | Section 6 Examples 1–3 (constant mapping and concentric spheres, cuspidal cross-cap, cross-cap) with exact Eq. (1) recovery and errata witnesses. |
| `Papers.arxiv_2602_19924.ExamplesSec6Approx` | Section 6 Examples 4–5 (cuspidal edge and swallowtail approximating families) with exact Eq. (1) recovery and errata witnesses. |
| `Papers.arxiv_2602_19924.ExamplesHighDim` | Section 6 Example 6 (`D_4^+` singularity in `ℝ^3 → ℝ^4`) with exact Eq. (1) recovery and errata witnesses. |

## Main Results Correspondence

| Paper Reference (`_23022026_recovery.tex`) | Lean Declaration(s) (`Papers.arxiv_2602_19924.*`) |
| :--- | :--- |
| Definition 1 (`L354`) & Definition 2 (`L414`) | `IsFrontal`, `IsGaussMap`, `IsEnvelope`, `isEnvelope_iff_isGaussMap_and_height`, `isEnvelope_iff_partial_derivs` |
| Example 1 (`L403`) | `example0_no_envelope`, `example0_no_frontal` |
| Fact 1 (`L490`) | `fact1_part1_envelope_iff`, `fact1_part2_envelope_representation` |
| Definition 3 (`L612`) & Definition 4 (`L630`) | `IsRegularFrontal`, `IsPseudoRegularFrontal`, `isOpen_regularSet` |
| Note 1 (`L658`) | `note1_part1_regular_imp_frontal`, `note1_part2_counterexample`, `note1_part2_repaired` |
| Example 2 (`L667`) | `cuspMap_isRegularFrontal`, `cuspidalEdgeMap_isFrontal`, `cuspidalEdgeMap_not_isRegularFrontal`, `bentCuspidalEdgeMap_isRegularFrontal`, `bentCuspidalEdgeMap_diffeo_equiv`, `cuspidalCrosscapMap_isRegularFrontal`, `swallowtailMap₂_isFrontal`, `swallowtailMap₂_not_isRegularFrontal`, `crosscapMap_not_isFrontal`, `crosscapMap_isPseudoRegularFrontal` |
| Definition 5 (`L729`) | `legendreData` |
| **Theorem 1** (`L747`) | `theorem1_regular_frontal_recovery`, `theorem1_regular_frontal_unique`, `eq1_spherical_frame_recovery` |
| **Theorem 2(1)** (`L776`) | `theorem2_part1_prf_recovery`, `theorem2_part1_prf_unique` |
| **Theorem 2(2)** (`L789`) | `theorem2_part2_prf_dense_in_analytic`, `exists_seq_prf_tendsto_of_mem_analyticMapSet` |
| **Theorem 3** (`L795`) | `theorem3_recovery_from_sequence`, `theorem3_complete` |
| Lemma 3.1 (`L851`) & Proposition 1 (`L919`) | `inner_sphereDeriv_eq_zero`, `norm_sphereDeriv`, `sphereDeriv_orthogonal_basis`, `proposition1_sphereFrame_orthonormal`, `proposition1_sphereFrame_basis`, `eq_sum_sphereFrame` |
| Section 3 Remark (`L1027`) | `remark_nonunique_recovery_non_prf` |
| Lemma 4.1 (`L1079`) & Sublemma 4.1 (`L1328`) | `lemma4_1_regularMapSet_dense`, `exists_seq_regularMapSet_tendsto`, `sublemma4_1_isClosed`, `sublemma4_1_measure_zero` |
| Fact 2 (`L1103`) | `fact2_identity_theorem` |
| Lemma 4.2 (`L1083`), Sublemmas `sublemma_powerseries`, 4.2, 4.3 (`L1618, L1793, L1863`) | `lemma4_2_prf_dense_in_rm`, `exists_seq_prf_tendsto_of_mem_regularMapSet`, `sublemma_powerseries`, `sublemma4_2_normal_coord_gnomonic`, `sublemma4_3_closed_and_measure_zero` |
| Section 6 Examples 1–6 (`L1955–2210`) | `constApprox_recovery`, `cuspidalCrosscap_recovery_eq1`, `crosscap_recovery`, `cuspidalEdgeApprox_recovery_eq1`, `swallowtailApprox_recovery_eq1`, `d4PlusApprox_recovery_eq1` |

## Source & Attribution

- **Title**: *Recovery problem of parametrizations from Legendre data*
- **Author(s)**: C. Muñoz-Cabello, T. Nishimura, R. Oset Sinha
- **Copyright**: Copyright © 2026 C. Muñoz-Cabello, T. Nishimura, R. Oset Sinha (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2602.19924v1 (`arXiv:2602.19924v1`); arXiv math.DG
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

Source: C. Muñoz-Cabello, T. Nishimura, R. Oset Sinha, *Recovery problem of parametrizations from
Legendre data*, `arXiv:2602.19924` (`_23022026_recovery.tex`, submitted 2026-02-23).

All main theorems (Theorems 1, 2, and 3) hold as stated. The items below document local
discrepancies in auxiliary notes, domain specifications, and explicit Section 6 example displays
where the literal compiled statement fails under the paper's definitions, together with formal
counterexamples and sharp repairs proved under standard Lean axioms.

### 1. Note 1(2) and Section 6 Example 1 (Constant Mapping)

- **Location**: `_23022026_recovery.tex:662–663` (Note 1(2)) and
  `_23022026_recovery.tex:1955–1960` (Section 6, Example 1).
- **Discrepancy**: Note 1(2) states that every regular frontal is a pseudo regular frontal, and
  Section 6 Example 1 states that the constant mapping $f(\mathbf{x}) = \mathbf{X}_0$ on
  $\mathbb{R}^n$ is a frontal but not a regular frontal. Under Definitions 1, 3, and 4, for any
  $n \ge 1$ and $\mathbf{X}_0 \in \mathbb{R}^{n+1}$, $df_{\mathbf{x}} \equiv 0$, so any
  real-analytic mapping $\nu : \mathbb{R}^n \to S^n$ with $\operatorname{Reg}(\nu)$ dense in
  $\mathbb{R}^n$ (such as the spherical parametrization $\nu^n$) is a Gauss mapping of $f$. Hence
  $f$ is a regular frontal while $\operatorname{Reg}(f) = \emptyset$ is not dense in
  $\mathbb{R}^n$, so $f$ is not a pseudo regular frontal.
- **Formal counterexamples**:
  `Papers.arxiv_2602_19924.note1_part2_counterexample`,
  `Papers.arxiv_2602_19924.constMap_isRegularFrontal`,
  `Papers.arxiv_2602_19924.constMap_isRegularFrontal_n1`, and
  `Papers.arxiv_2602_19924.constMap_not_isPseudoRegularFrontal`.
- **Repair**: Every regular frontal on an open set $U_n \subseteq \mathbb{R}^n$ whose regular
  locus $\operatorname{Reg}(f)$ is dense in $U_n$ (i.e., $f \in RM(U_n, \mathbb{R}^{n+1})$) is a
  pseudo regular frontal (`Papers.arxiv_2602_19924.note1_part2_repaired`). Theorem 1 holds
  without change for all regular frontals under Definition 3
  (`Papers.arxiv_2602_19924.theorem1_regular_frontal_recovery`).

### 2. Section 3 Spherical Parametrization Domain and Lemma 3.1 Norm Signs

- **Location**: `_23022026_recovery.tex:831–833` and `_23022026_recovery.tex:851–868` (Lemma 3.1).
- **Discrepancy**: On $W = (-\pi, \pi)^n$, the map $\nu^n : W \to S^n$ is stated to be a
  homeomorphism onto its image, and Lemma 3.1 states
  $|\tilde\mu_k(\boldsymbol{\theta})| = \cos\theta_1 \cdots \cos\theta_{k-1}$ for
  $\boldsymbol{\theta} \in \operatorname{Reg}(\nu^n)$. For $n \ge 2$, $\nu^n$ is not injective on
  $W$ (for instance $(\pi/2, 0, \dots)$ and $(\pi/2, 1, \dots)$ both map to $(0, \dots, 0, 1)$).
  Moreover, at $\boldsymbol{\theta} = (2\pi/3, 0) \in \operatorname{Reg}(\nu^2) \cap W$,
  $|\tilde\mu_2(\boldsymbol{\theta})| = 1/2 \neq -1/2 = \cos(2\pi/3)$.
- **Formal counterexamples**:
  `Papers.arxiv_2602_19924.sphereParam_not_injective_on_openCube` and
  `Papers.arxiv_2602_19924.norm_sphereDeriv_ne_prod_cos_on_openCube`.
- **Repair**: Globally on $\mathbb{R}^n$,
  $|\tilde\mu_k(\boldsymbol{\theta})| = \left|\prod_{j < k} \cos\theta_j\right|$
  (`Papers.arxiv_2602_19924.norm_sphereDeriv`). On the principal domain
  $W_0 = (-\pi/2, \pi/2)^{n-1} \times (-\pi, \pi) \subset W$, $\nu^n$ is injective
  (`Papers.arxiv_2602_19924.sphereParam_injOn_principalDomain`), every point is regular
  (`Papers.arxiv_2602_19924.principalDomain_subset_regularSet`), and
  $|\tilde\mu_k(\boldsymbol{\theta})| = \prod_{j < k} \cos\theta_j$ holds without absolute values
  (`Papers.arxiv_2602_19924.norm_sphereDeriv_on_principalDomain`).

### 3. Section 6 Example 1 (Regular Locus of Concentric Spheres)

- **Location**: `_23022026_recovery.tex:1962–1968` (Section 6, Example 1).
- **Discrepancy**: For $f_k(\mathbf{x}) = \mathbf{X}_0 + \frac{1}{k}\nu^n(\mathbf{x})$, the paper
  states $\operatorname{Reg}(f_k) = \mathbb{R}^n$ and $\operatorname{Reg}(\nu_k) = \mathbb{R}^n$.
  For $n \ge 2$, points with $\cos x_i = 0$ for some $i \in \{1, \dots, n - 1\}$ (such as
  $(\pi/2, 0)$ for $n = 2$) are singular for both $f_k$ and $\nu_k$.
- **Formal counterexample**:
  `Papers.arxiv_2602_19924.constApprox_not_regular_everywhere_n2`.
- **Repair**: $\operatorname{Reg}(f_k) = \operatorname{Reg}(\nu_k) = \{\mathbf{x} \in \mathbb{R}^n \mid \forall i < n - 1,\, \cos x_i \neq 0\}$ is open and dense in $\mathbb{R}^n$, so $f_k$
  remains a regular frontal (`Papers.arxiv_2602_19924.constApprox_isRegularFrontal`) and is
  recovered by Eq. (1) (`Papers.arxiv_2602_19924.constApprox_recovery`).

### 4. Section 6 Examples 2–6 (Gauss Regular Loci and Printed Frame/Recovery Displays)

- **Location**: `_23022026_recovery.tex:2010–2015` (Cuspidal cross-cap),
  `_23022026_recovery.tex:2022, 2047–2052` (Cross-cap),
  `_23022026_recovery.tex:2091–2096` (Cuspidal edge),
  `_23022026_recovery.tex:2105, 2110, 2135–2138` (Swallowtail), and
  `_23022026_recovery.tex:2151, 2197–2207` ($D_4^+$ singularity).
- **Discrepancies**:
  1. **Gauss regular loci**: For the cross-cap (L2022), $\operatorname{Reg}(f) = \mathbb{R}^2 \setminus \{(0, 0)\}$ whereas $\operatorname{Reg}(\nu) = \{(x, y) \mid y \neq 0\}$ because $\nu(x, 0) = (0, -\operatorname{sgn}(x), 0)$ is locally constant along the $x$-axis (`Papers.arxiv_2602_19924.crosscap_erratum_regNu_at_one_zero`). For the swallowtail approximation (L2105) and $D_4^+$ approximation (L2151), $\operatorname{Reg}(\nu_n)$ is all of $\mathbb{R}^2$ and $\mathbb{R}^3$ respectively, strictly larger than $\operatorname{Reg}(f_n)$ (`Papers.arxiv_2602_19924.swallowtailApprox_erratum_regNu`, `Papers.arxiv_2602_19924.d4PlusApprox_erratum_regNu`).
  2. **Sign typos in printed $\nu_n$, $\mu_1$, $\mu_2$ and omitted $|\tilde\mu_j|^{-1}$ factors from Eq. (1)**:
     - Cuspidal cross-cap (L2010, L2015): printed $\mu_1$ has an extra leading minus sign and L2015 omits $1/\cos\theta_1$ on $b_2$ (`Papers.arxiv_2602_19924.cuspidalCrosscap_erratum_printed_formula`; repaired in `Papers.arxiv_2602_19924.cuspidalCrosscap_recovery_eq1`).
     - Cross-cap (L2047, L2052): printed $\mu_1$ has an extra leading minus sign (`Papers.arxiv_2602_19924.crosscap_erratum_printed_formula`; repaired in `Papers.arxiv_2602_19924.crosscap_recovery`).
     - Cuspidal edge approximation (L2091, L2096): printed $\mu_1$ has an extra leading minus sign and L2096 omits $1/\cos\theta_1$ on $b_2$ (`Papers.arxiv_2602_19924.cuspidalEdgeApprox_erratum_printed_formula`; repaired in `Papers.arxiv_2602_19924.cuspidalEdgeApprox_recovery_eq1`).
     - Swallowtail approximation (L2110, L2135, L2138): printed $\nu_n$ has $+2ny$ instead of $-2ny$ in its second component (`Papers.arxiv_2602_19924.swallowtailApprox_erratum_printed_nu`), printed $\mu_2$ omits its third coordinate $0$, and L2138 omits $1/\cos\theta_1$ on $b_2$ (`Papers.arxiv_2602_19924.swallowtailApprox_erratum_printed_recovery`; repaired in `Papers.arxiv_2602_19924.swallowtailApprox_recovery_eq1`).
     - $D_4^+$ approximation (L2197, L2199, L2205): printed $\mu_1$ and $\mu_2$ have sign errors in coordinates 1 and 2 respectively (`Papers.arxiv_2602_19924.d4PlusApprox_erratum_printed_frame`), and L2205 omits $1/\cos\theta_1$ and $1/(\cos\theta_1 \cos\theta_2)$ (`Papers.arxiv_2602_19924.d4PlusApprox_erratum_printed_recovery`; repaired in `Papers.arxiv_2602_19924.d4PlusApprox_recovery_eq1`).
