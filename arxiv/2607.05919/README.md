# Distribution Solutions of a Static Dispersion Schrödinger Equation (`arXiv:2607.05919`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 (`namespace Papers.arxiv_2607_05919`, entry module [`Papers/arxiv_2607_05919.lean`](Papers/arxiv_2607_05919/)) of Tiantian Zhou and Yutian Lei, *Distribution solutions of a static dispersion Schrödinger equation*, `arXiv:2607.05919v1` (`20236.tex`), proved entirely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Scope & Main Results

Every compiled definition, lemma, proposition, and theorem in `20236.tex` — along with every mathematical remark carrying a formal claim (Remarks 1.1 and 1.5 are expository literature comparisons) — is formalized in `Papers/arxiv_2607_05919/`:

- **Core definitions & modified Coulomb kernel**:
  - [`Defs.lean`](Papers/arxiv_2607_05919/Defs.lean): `coulombKernel`, `IsIntegralSol`, `IsIntegralSolAE`, `IsIntegralSuperSol`, `IsIntegralSuperSolAE`, `IsScaledIntegralSolAE`, `IsAllenCahnSol`, `IsRadialDecreasingAbout`, `LocallyBoundedAE`.
  - [`CoulombKernel.lean`](Papers/arxiv_2607_05919/CoulombKernel.lean) & [`CoulombDistribution.lean`](Papers/arxiv_2607_05919/CoulombDistribution.lean): kernel/gradient/Laplacian estimates, $L^2(\mathbb{R}^3)$ membership of $\nabla \mathcal{K}_a$ and $\Delta \mathcal{K}_a$, weak gradient `hasWeakFDerivOn_coulombKernel`, fundamental solution identity `integral_coulombKernel_mul_neg_laplacian_add_biharmonic` (eq. (1.8)), and test-function pairing `testFunction_eq_coulombPairing`.
- **Sobolev space $\mathcal{D}$**:
  - [`Cutoff.lean`](Papers/arxiv_2607_05919/Cutoff.lean), [`SpaceDCore.lean`](Papers/arxiv_2607_05919/SpaceDCore.lean), [`SpaceDDensity.lean`](Papers/arxiv_2607_05919/SpaceDDensity.lean), [`SpaceD.lean`](Papers/arxiv_2607_05919/SpaceD.lean): Hilbert space $\mathcal{D} = \{u \in D^{1,2}(\mathbb{R}^3) : \Delta u \in L^2(\mathbb{R}^3)\}$ built on `TauCeti.D1p0`, smooth compactly supported density (`exists_seq_ofTestFunction_tendsto_normD`), continuous representative `SpaceD.contFun`, $L^p(\mathbb{R}^3)$ embeddings for $p \in [6, \infty]$, and weak PDE predicates `IsDistSol` and `IsDistSuperSol`.
- **Existence/nonexistence of supersolutions (§3, Theorem 1.3(i), Theorem 1.2(i), Theorems 3.1–3.2)**:
  - [`SuperSolutions.lean`](Papers/arxiv_2607_05919/SuperSolutions.lean): `tha1_scaled_ae`, `tha1`, `tha1_pointwise` (nonexistence of positive supersolutions for $0 < q \le 3$).
  - [`RadialSuperSolutions.lean`](Papers/arxiv_2607_05919/RadialSuperSolutions.lean): repaired fast and slow radial supersolutions (`tha2_fast_scaled`, `tha2_slow_scaled`), literal Theorem 3.2 disproofs (`tha2_fast_literal_false`, `tha2_slow_literal_false`), and sharp threshold `th1_i`, `th1_i_ae`.
- **Properties of distribution solutions (§2, Theorems 2.1–2.5, Theorem 1.2, Remark 1.2)**:
  - [`DistributionPohozaev.lean`](Papers/arxiv_2607_05919/DistributionPohozaev.lean): $L^{q+1}$ integrability (`th8_1`), energy identity `energy_identity_distSol`, $\mathcal{D}$-membership of $\mathcal{K}_a * \psi$ (`coulombConvTestSpaceD`), exact $4\pi$ pairing `pairing_coulombConvTestSpaceD`, repaired `rem2_2_sharp`, and `th_star_1_i` ($q > 3$ for supersolutions).
  - [`DistributionSolutions.lean`](Papers/arxiv_2607_05919/DistributionSolutions.lean): `th2_star_2`, repaired `th2_star_1_sharp` and `th2_star_1_pointwise_sharp`, `th2_star_3` ($q > 5$), `th_star_1`, `th8_2` ($u \in L^{3(q-1)/2}$), `rem2_3_sharp`, Sobolev inequality `zhao_sobolev_ineq` (eq. (1.6) with $\|\nabla u\|_{L^2} + a\|\Delta u\|_{L^2}$, plus Hilbert-norm `zhao_sobolev_ineq_normD`), and unrestricted non-attainment for all nonzero $u \in \mathcal{D}$ (`rem1_2_zhao` and `rem1_2_zhao_normD`).
- **Regularity, radial symmetry, and decay (§4, Theorems 1.4, 1.5, 4.1, 4.2, Lemma 4.3)**:
  - [`RegularityIntegrability.lean`](Papers/arxiv_2607_05919/RegularityIntegrability.lean): HLS regularity lifting (`memLp_of_isScaledIntegralSolAE`), global boundedness (`memLp_top_of_isScaledIntegralSolAE`), optimality of $s > 3$ (`th11_i`), decay at infinity (`th2_1`), and global Lipschitz continuity (`continuous_of_isIntegralSol`).
  - [`RegularityDiffSymDecay.lean`](Papers/arxiv_2607_05919/RegularityDiffSymDecay.lean): differentiability (`th6_1`), moving-plane integral identity (`lem_moving_plane_dir`, `lem_moving_plane`), radial symmetry and decrease (`th11_ii`), two-sided $\mathcal{K}_a$ decay (`th11_iii`), combined `th11`, and `isIntegralSol_rescaled`.
- **Equivalence & combined main results (§1, §5, Theorems 1.1, 1.4, 5.1, Remark 1.2)**:
  - [`EquivalencePart2.lean`](Papers/arxiv_2607_05919/EquivalencePart2.lean): Young's $L^2 * L^1 \to L^2$ convolution estimate, weak derivatives of $\mathcal{K}_a * u^q$, and repaired converse equivalence (`thD_scaled`, `thD_sharp`, `thD_unscaled`).
  - [`Equivalence.lean`](Papers/arxiv_2607_05919/Equivalence.lean): `th5`, `th11_of_distSol`, repaired `theq_i_sharp`, `theq_ii_sharp`, `theq_sharp`, `theq_rescaled`, and combined unrestricted `rem1_2`.
- **Integral Liouville theorem & Coulomb HLS inequality (§6, Theorem 1.3(ii), Theorem 6.1, eq. (1.11), Remark 1.2)**:
  - [`LiouvilleIntegral.lean`](Papers/arxiv_2607_05919/LiouvilleIntegral.lean): `th1_ii_scaled`, `th1_ii`, `th1`, `coulomb_hls_ineq`, and unrestricted non-attainment for all nonzero $f \in L^{6/5}(\mathbb{R}^3)$ (`rem1_2_xin`).
- **Allen–Cahn integral equation (§7, Theorems 7.1, 1.6, 1.7)**:
  - [`AllenCahnTail.lean`](Papers/arxiv_2607_05919/AllenCahnTail.lean): radial gradient estimates, $L^p$/asymptotic dichotomy (`th79`), boundary limit identification (`th77`), and constant-$1$ Liouville rigidity (`th78_ii`).
  - [`AllenCahn.lean`](Papers/arxiv_2607_05919/AllenCahn.lean): `coulomb_hasGradientAt`, unified cutoff integral Pohozaev identity `pohozaev_coulomb_integral`, constant-$0$ regime `th78_i` ($1 < q \le 6$), and combined `th78`.
- **Variational existence, non-vacuity, and literal statement disproofs**:
  - [`Existence.lean`](Papers/arxiv_2607_05919/Existence.lean): constructive variational proof via Gaussian mixture positive semidefiniteness and radial shell compactness of `exists_positive_scaledIntegralSol_one_seven` and `exists_positive_isIntegralSol_one_seven`.
  - [`Counterexamples.lean`](Papers/arxiv_2607_05919/Counterexamples.lean): non-vacuity witnesses (`nonvacuity_distSol`, `nonvacuity_distSuperSol`, `nonvacuity_integralSol`, `nonvacuity_allenCahnSol_zero_and_one`) and formal disproofs of the literal `4π`-less and unscaled statements (`th2_star_1_literal_false`, `theq_i_literal_false`, `theq_ii_literal_false`, `rem2_2_literal_false`, `thD_literal_false`, `tha2_literal_false_summary`).

All mathematical statements are proved directly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero external axioms. Two minor normalization omissions in the preprint statements (the missing $4\pi$ factor in Theorems 1.1, 2.5, 5.1, and Remark 2.1, and the missing positive scaling factor in Theorem 3.2) are documented in [Formalization Notes](#formalization-notes) with both formal disproofs and sharp repaired theorems.

## Verification

On the frozen commit, verify with:

```bash
lake build
lake exe runLinter --no-build
lake exe module-system Papers.arxiv_2607_05919
```

## Source & Attribution

- **Title**: *Distribution solutions of a static dispersion Schrödinger equation*
- **Author(s)**: Tiantian Zhou, Yutian Lei
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2607.05919 (`arXiv:2607.05919v1`); arXiv math.AP (2026)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

Source: Tiantian Zhou and Yutian Lei, *Distribution solutions of a static dispersion Schrödinger equation*, `arXiv:2607.05919v1` (`20236.tex`).

Both discrepancies below are local normalization omissions in the preprint statements (resolved cleanly by restoring the canonical scaling constants; all downstream conclusions remain valid under the sharp repaired statements).

### 1. Missing `4π` normalization factor in the PDE–integral equivalence

- **Locations**:
  - Theorem 1.1, parts (i) and (ii) (`20236.tex:283-291`)
  - Theorem 2.5 (`20236.tex:717-720`)
  - Remark 2.1 (`20236.tex:866-875`)
  - Theorem 5.1 (`20236.tex:1821-1824`)
- **Discrepancy**: Equation (1.8) (`20236.tex:212`) states $(-\Delta + a^2 \Delta^2) \mathcal{K}_a = 4\pi \delta_0$ in $\mathbb{R}^3$. Consequently, for $\Phi = \mathcal{K}_a * \psi$ (`20236.tex:821-829`), $(-\Delta + a^2 \Delta^2) \Phi = 4\pi \psi$ rather than $\psi$. Thus a positive distribution solution $u \in \mathcal{D}$ of $(-\Delta + a^2 \Delta^2) u = u^q$ satisfies the scaled integral equation
  $$u(x) = \frac{1}{4\pi} \int_{\mathbb{R}^3} \mathcal{K}_a(x - y) u(y)^q \, dy,$$
  and conversely a positive solution $u \in L^{3(q-1)/2}(\mathbb{R}^3)$ of the unscaled integral equation $u = \mathcal{K}_a * u^q$ satisfies $(-\Delta + a^2 \Delta^2) u = 4\pi u^q$ rather than $u^q$. By positive homogeneity, the rescaling $v = (4\pi)^{-1/(q-1)} u$ passes between solutions of $(-\Delta + a^2 \Delta^2) u = u^q$ and solutions of $v = \mathcal{K}_a * v^q$.
- **Formalized disproofs** (under standard Lean axioms):
  - `Papers.arxiv_2607_05919.th2_star_1_literal_false` (`Papers/arxiv_2607_05919/Counterexamples.lean`)
  - `Papers.arxiv_2607_05919.theq_i_literal_false` (`Papers/arxiv_2607_05919/Counterexamples.lean`)
  - `Papers.arxiv_2607_05919.rem2_2_literal_false` (`Papers/arxiv_2607_05919/Counterexamples.lean`)
  - `Papers.arxiv_2607_05919.theq_ii_literal_false` and `Papers.arxiv_2607_05919.thD_literal_false` (`Papers/arxiv_2607_05919/Counterexamples.lean`), built from the variational positive radial solution at $a = 1, q = 7$ in `Papers/arxiv_2607_05919/Existence.lean`.
- **Sharp repaired formalizations**:
  - `Papers.arxiv_2607_05919.rem2_2_sharp` (`Papers/arxiv_2607_05919/DistributionPohozaev.lean`)
  - `Papers.arxiv_2607_05919.th2_star_1_sharp` and `th2_star_1_pointwise_sharp` (`Papers/arxiv_2607_05919/DistributionSolutions.lean`)
  - `Papers.arxiv_2607_05919.thD_scaled`, `thD_sharp`, `thD_unscaled` (`Papers/arxiv_2607_05919/EquivalencePart2.lean`)
  - `Papers.arxiv_2607_05919.theq_i_sharp`, `theq_ii_sharp`, `theq_sharp`, `theq_rescaled` (`Papers/arxiv_2607_05919/Equivalence.lean`).

### 2. Missing positive scaling constant in the explicit radial supersolutions (Theorem 3.2)

- **Location**: Theorem 3.2 (`20236.tex:1006-1013`)
- **Discrepancy**: The theorem statement asserts literally that the unit-amplitude functions $u(x) = (1 + |x|^2)^{-1/2}$ and $u(x) = (1 + |x|^2)^{-1/(q-1)}$ are positive radial supersolutions of $u(x) \ge \int_{\mathbb{R}^3} \mathcal{K}_a(x - y) u(y)^q \, dy$ for all $q > 3$ and $a > 0$. The proof itself (`20236.tex:1092-1124`) rescales by small positive constants ($u_2 = \tilde{C}^{-1} u_1$ and $u_3 = C_3^{1/(q-1)} u_1$) so that $u(x) = c (1 + |x|^2)^{-\theta}$ is a global supersolution for sufficiently small $c > 0$. Without the small prefactor $c > 0$, the literal unit-amplitude functions fail at the origin when $a$ is small (e.g., $a = 1/100, q = 4$, where $u(0) = 1 < \int_{\mathbb{R}^3} \mathcal{K}_{1/100}(-y) u(y)^4 \, dy$).
- **Formalized disproofs** (under standard Lean axioms):
  - `Papers.arxiv_2607_05919.tha2_fast_literal_false` (`Papers/arxiv_2607_05919/RadialSuperSolutions.lean`)
  - `Papers.arxiv_2607_05919.tha2_slow_literal_false` (`Papers/arxiv_2607_05919/RadialSuperSolutions.lean`)
  - `Papers.arxiv_2607_05919.tha2_literal_false_summary` (`Papers/arxiv_2607_05919/Counterexamples.lean`).
- **Sharp repaired formalizations**:
  - `Papers.arxiv_2607_05919.tha2_scaled`, `tha2_fast_scaled`, `tha2_slow_scaled` (`Papers/arxiv_2607_05919/RadialSuperSolutions.lean`).
