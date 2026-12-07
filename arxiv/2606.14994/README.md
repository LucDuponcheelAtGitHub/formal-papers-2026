# Sobolev Spaces and Their Applications to Partial Differential Equations (`arXiv:2606.14994v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record mathematical discrepancies identified in Shihan Kanungo, *Sobolev Spaces and Their Applications to Partial Differential Equations* (`arXiv:2606.14994v1`, `main.tex`), together with the minimal amended statements formalized in Lean 4 and compiling counterexamples in `Papers/arxiv_2606_14994/Errata.lean`.

### 1. Non-positive Sobolev order in the $L^2$ Fourier definition of $H^m(\mathbb{R}^n)$ (`main.tex:279-282`)

- **Compiled statement (`main.tex:279-282`)**: Defines $H^m(\mathbb{R}^n)$ for arbitrary $m \in \mathbb{R}$ as $\{f \in L^2(\mathbb{R}^n) \mid (1 + |\xi|^2)^{m/2} \widehat{f}(\xi) \in L^2(\mathbb{R}^n)\}$.
- **Note**: Because $(1 + |\xi|^2)^{m/2} \le 1$ whenever $m \le 0$, the condition $(1 + |\xi|^2)^{m/2} \widehat{f}(\xi) \in L^2(\mathbb{R}^n)$ holds automatically for every $f \in L^2(\mathbb{R}^n)$, collapsing $H^m(\mathbb{R}^n)$ to $L^2(\mathbb{R}^n)$ for all $m \le 0$ and excluding tempered distributions of negative regularity such as the Dirac delta $\delta_0 \in H^m(\mathbb{R}^n)$ ($m < -n/2$).
- **Counterexamples (`Papers/arxiv_2606_14994/Errata.lean`)**:
  - `erratum_hm_l2_definition_collapses_for_neg`: proves $(1 + |\xi|^2)^{m/2} \widehat{f}(\xi) \in L^2(\mathbb{R}^n)$ for every $m \le 0$ and $f \in L^2(\mathbb{R}^n)$.
  - `erratum_delta_mem_neg_sobolev_not_lp`: proves $\delta_0 \in H^m(\mathbb{R}^n)$ for $m < -n/2$ while $\delta_0 \notin L^2(\mathbb{R}^n)$.
- **Formalization**: Define $H^s(\mathbb{R}^n)$ for general $s \in \mathbb{R}$ inside $\mathcal{S}'(\mathbb{R}^n)$ via Bessel potentials (`TemperedDistribution.MemSobolev s 2`), which coincides with the $L^2$ Fourier-weight definition when $s \ge 0$ and extends consistently to negative orders.

### 2. Dependence of the Sobolev embedding constant on $k$ (`main.tex:293-299`)

- **Compiled statement (`main.tex:293-299`)**: In the proof of the Sobolev Embedding Theorem ($m > k + n/2$), claims that $\|\widehat{\partial^\alpha f}\|_{L^1(\mathbb{R}^n)} \le C \|f\|_{H^m}$ with a constant $C$ depending only on $m - k$ (and $n$), independent of $k$.
- **Note**: Under the $2\pi$ Fourier convention $\mathcal{F}(\partial^\alpha f)(\xi) = (2\pi i \xi)^\alpha \widehat{f}(\xi)$ used in `main.tex:303`, $|\widehat{\partial^\alpha f}(\xi)| = (2\pi)^{|\alpha|} |\xi^\alpha| |\widehat{f}(\xi)|$, which introduces the $k$-dependent factor $(2\pi)^{|\alpha|}$ for $|\alpha| = k$. Fixing $n = 1$ and excess $m - k = 1 > 1/2$, no single constant $C$ independent of $k$ bounds $\|\widehat{\partial^\alpha f}\|_{L^1(\mathbb{R})} \le C \|f\|_{H^{k+1}}$ across all $k \in \mathbb{N}$.
- **Counterexample (`Papers/arxiv_2606_14994/Errata.lean`)**: `erratum_sobolev_embedding_const_depends_on_k`.
- **Repair (`Papers/arxiv_2606_14994/SobolevEmbedding.lean`)**: Allow the continuity constant of `sobolevEmbeddingCLM` to depend on $(n, k, m)$.

### 3. Unbound Sobolev order in the $H^s(\mathbb{R}^n)$ multiplier theorem (`main.tex:329-333`, `thm: multiply by smooth functions`)

- **Compiled statement (`main.tex:329-333`)**: States (without proof): "Suppose $\phi \in C_0$ and $\int (1+|\xi|^2)^{a/2} |\widehat{\phi}(\xi)| \, d\xi$ is finite, for some $a>0$. Then for all $|s|\le a$, the map $f\mapsto \phi f$ is a bounded, continuous operator on $H^m$."
- **Note**: In the conclusion, $m$ is an unbound typographical placeholder for $s$ (the Sobolev order constrained by $|s| \le a$). Because the hypothesis only bounds the $(1 + |\xi|^2)^{a/2}$-weighted $L^1$ norm of $\widehat{\phi}$, Peetre's inequality $(1 + |\xi|^2)^{s/2} \le 2^{|s|/2} (1 + |\xi - \eta|^2)^{s/2} (1 + |\eta|^2)^{|s|/2}$ controls multiplication on $H^s(\mathbb{R}^n)$ for $|s| \le a$, not for arbitrary $m > a$. Taking $a = 1$, $s = 0$ ($|s| \le a$), and $m = 3$ on $\mathbb{R}^1$ with $\widehat{\phi}(\xi) = (1 + |\xi|^2)^{-3/2}$ gives $\phi \in C_0(\mathbb{R})$ and $\int_{\mathbb{R}} (1 + |\xi|^2)^{1/2} |\widehat{\phi}(\xi)| \, d\xi < \infty$, yet $\phi f \notin H^3(\mathbb{R})$ for $f = \mathcal{F}^{-1} \chi \in \mathcal{S}(\mathbb{R}) \subseteq H^3(\mathbb{R})$.
- **Counterexample (`Papers/arxiv_2606_14994/Errata.lean`)**: `erratum_multiplier_fails_for_unbound_m`.
- **Repair (`Papers/arxiv_2606_14994/SobolevEmbedding.lean`)**: State `sobolevMultiplierCLM`, `norm_sobolevMultiplierCLM_le`, and `multiplier_bounded_on_Hs` with conclusion on $H^s(\mathbb{R}^n, \mathbb{C})$ for $|s| \le a$.

### 4. Exponent in the large-frequency heat-symbol inequality (`main.tex:531-533`)

- **Compiled statement (`main.tex:531-533`)**: Claims there exist $C, R > 0$ such that $|\xi| |(\xi, \tau)|^2 \le C |P(\xi, \tau)|$ for $|(\xi, \tau)| > R$, where $P(\xi, \tau) = i\tau + |\xi|^2$.
- **Note**: Along the spatial slice $\tau = 0$, the left-hand side equals $|\xi|^3$ whereas $|P(\xi, 0)| = |\xi|^2$, so $|\xi| |(\xi, 0)|^2 / |P(\xi, 0)| = |\xi| \to \infty$ as $|\xi| \to \infty$.
- **Counterexample (`Papers/arxiv_2606_14994/Errata.lean`)**: `erratum_heat_symbol_exponent_two_false`.
- **Repair (`Papers/arxiv_2606_14994/HeatRegularity.lean`)**: Replace the exponent-$2$ inequality with the two valid global bounds $(1 + |\xi|^2 + \tau^2)^{1/2} \le \sqrt{2}\,(1 + |P(\xi, \tau)|)$ (`heatSymbol_one_add_norm_sq_rpow_half_le`) and $(1 + |\xi|^2 + \tau^2)^{1/4} |\xi| \le \sqrt{2}\,(1 + |P(\xi, \tau)|)$ (`heatSymbol_spatial_gradient_le`), which suffice for Lemma `lem: regularity for heat all of Rd`.

### 5. Typographical $H^2$ hypothesis in global heat regularity (`main.tex:535-537`, `lem: regularity for heat all of Rd`)

- **Compiled statement (`main.tex:535-537`)**: Reads "If $u, P(\partial) u \in H^2$, then $u \in H^{s+1}$ and $\partial_i u \in H^{s+1/2}$ for $1 \le i \le n$."
- **Note**: Writing $H^2$ instead of $H^s$ in the hypothesis is a typographical slip (the proof immediately uses $(1 + |(\xi, \tau)|^2)^{s/2} \widehat{u} \in L^2$ and $(1 + |(\xi, \tau)|^2)^{s/2} P(\xi, \tau)\widehat{u} \in L^2$). For $s = 5$, taking $u = (1 - \Delta)^{-((n+1)/2 + 5)/2} \delta_0 \in H^4(\mathbb{R}^{n+1}) \subseteq H^2(\mathbb{R}^{n+1})$ gives $(\partial_t - \Delta_x) u \in H^2(\mathbb{R}^{n+1})$ while $u \notin H^6(\mathbb{R}^{n+1})$.
- **Counterexample (`Papers/arxiv_2606_14994/Errata.lean`)**: `erratum_heat_global_h2_false`.
- **Repair (`Papers/arxiv_2606_14994/HeatRegularity.lean`)**: State `heat_regularity_global` with $u \in H^s(\mathbb{R}^{n+1})$ and $(\partial_t - \Delta_x) u \in H^s(\mathbb{R}^{n+1})$.

## Source & Attribution

- **Title**: *Sobolev Spaces and Their Applications to Partial Differential Equations*
- **Author(s)**: Shihan Kanungo
- **Copyright**: Copyright © 2026 Shihan Kanungo (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.14994 (`arXiv:2606.14994v1`); arXiv math.HO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This directory contains a complete, `sorry`-free Lean 4 formalization of all definitions, examples, lemmas, propositions, theorems, and corollaries in Shihan Kanungo's *Sobolev Spaces and Their Applications to Partial Differential Equations* (`arXiv:2606.14994v1`), proven unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

The formalization is built directly on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers:
- Test functions $\mathcal{D}(\Omega)$ and distributions $\mathcal{D}'(\Omega)$ (`Mathlib.Analysis.Distribution.TestFunction`, `Mathlib.Analysis.Distribution.Distribution`, `TauCeti.Analysis.Distribution.*`).
- Schwartz functions $\mathcal{S}(\mathbb{R}^n)$ and tempered distributions $\mathcal{S}'(\mathbb{R}^n)$ (`Mathlib.Analysis.Distribution.SchwartzSpace`, `Mathlib.Analysis.Distribution.TemperedDistribution`).
- Bessel-potential Sobolev spaces $H^s(\mathbb{R}^n)$ (`Mathlib.Analysis.FunctionalSpaces.BesselPotentialSpace`, `TauCeti.Analysis.Sobolev.BesselPotential.*`) and localized Sobolev spaces $H^s_{\mathrm{loc}}(\Omega)$ (`PaperLib.Analysis.Sobolev.LocalBesselPotential`).
- Weak Sobolev spaces $W^{k,p}(\Omega)$, $W^{1,2}(\Omega)$, and $W^{1,2}_0(\Omega)$ (`TauCeti.Analysis.Sobolev.Wkp.Basic`, `TauCeti.Analysis.Sobolev.W1p.Basic`, `TauCeti.Analysis.PDE.DirichletProblem`).

Under Mathlib's $2\pi$ Fourier normalization $\mathcal{F}(\partial_{e_j} u)(\xi) = (2\pi i \xi_j)\widehat{u}(\xi)$, constant-coefficient differential operators $P(\partial) = \sum_{|\alpha| \le m} c_\alpha \partial^\alpha$ have Fourier multiplier $P(2\pi \xi) = \sum_{|\alpha| \le m} c_\alpha (2\pi i \xi)^\alpha$.

## Module Map

- **`Papers/arxiv_2606_14994.lean`**: Top-level import module re-exporting all seven leaf modules below.
- **`Papers/arxiv_2606_14994/Defs.lean`**: Multi-index arithmetic and partial derivatives on test functions, Schwartz functions, distributions, and tempered distributions; constant-coefficient differential operators (`ConstCoeffPDO`), symbols, principal symbols, and ellipticity; canonical PDE operators (`laplacianPDO`, `heatPDO`, `wavePDO`, `cauchyRiemannPDO`); the Banach space $C_0^k(\mathbb{R}^n, \mathbb{C})$ (`C0kSpace`); and the precompact local Sobolev predicate (`MemPrecompactLocalSobolev`).
- **`Papers/arxiv_2606_14994/BasicExamples.lean`** (Section 2):
  - `distribution_eq_on_iUnion`, `distribution_eq_on_iUnion_iff`: Proposition `prop: gluing of distributions` (gluing compatible local distributions along open covers).
  - `distribution_restrictCLM_eq_zero_iff_isVanishingOn`, `distribution_dsupport_compl_isGreatest_vanishing`: open support-complement and vanishing characterizations (`main.tex:225`).
  - `adjointExtendCLM`, `adjointExtendCLM_ofFun`, `partialDerivDistrCLM_eq_adjointExtendCLM`, `smulLeftCLM_eq_adjointExtendCLM`, `smulLeftCLM_ofFun`: extension of linear differential operators to $\mathcal{D}'(\Omega)$ via formal adjoints.
  - `deriv_abs_eq_signStepFun`, `exists_w12_abs`, `exists_w12_abs_wkp`, `second_deriv_abs_eq_two_delta`, `two_delta_not_regular`, `abs_not_mem_w22`: weak derivatives of $|x|$ on $(-1, 1)$, showing $|x| \in W^{1,2}(-1, 1)$, $\partial^2 |x| = 2\delta_0$, and $|x| \notin W^{2,2}(-1, 1)$.
  - `exists_poly_weight_equiv`, `memSobolev_natCast_iff_forall_multiIndex_memLp`, `real_lp_memSobolev_natCast_iff_exists_wkp`, `exists_wkp_value_eq_iff_forall_multiIndex_memLp`, `memSobolev_nonneg_iff_exists_lp`: polynomial-weight equivalence $(1 + |\xi|^2)^m \asymp \sum_{|\alpha| \le m} \xi^{2\alpha}$ and Fourier characterization $W^{m,2}(\mathbb{R}^n) \cong H^m(\mathbb{R}^n)$ for $m \in \mathbb{N}$.
- **`Papers/arxiv_2606_14994/SobolevEmbedding.lean`** (Sections 3 & 4):
  - `sobolevEmbeddingCLM`, `sobolevEmbeddingCLM_injective`, `sobolevEmbeddingCLM_represents`: Sobolev Embedding Theorem $H^m(\mathbb{R}^n) \hookrightarrow C_0^k(\mathbb{R}^n)$ for $m > k + n/2$.
  - `exists_contDiff_of_forall_memSobolev_paper`: Corollary `cor: infinite L2 differentiable implies Cinfty` ($H^\infty(\mathbb{R}^n) \subseteq C^\infty(\mathbb{R}^n)$).
  - `sobolevMultiplierCLM`, `norm_sobolevMultiplierCLM_le`, `multiplier_bounded_on_Hs`: Theorem `thm: multiply by smooth functions` (pointwise multiplication by $\phi \in C_0(\mathbb{R}^n)$ with $(1 + |\xi|^2)^{a/2} \widehat{\phi} \in L^1(\mathbb{R}^n)$ defines a bounded operator on $H^s(\mathbb{R}^n)$ for $|s| \le a$).
  - `rellich_compact_embedding`: Rellich's Compactness Theorem (`thm: Rellichs theorem`), extracting a single subsequence converging in $H^s_{\mathrm{loc}}(U)$ simultaneously for all $s < m$.
  - `memPrecompactLocalSobolev_iff_memLocalSobolev`: Proposition `prop: Hmloc equivalence` proving equivalence of the precompact-extension and test-cutoff definitions of $H^m_{\mathrm{loc}}(U)$.
- **`Papers/arxiv_2606_14994/PoissonWeak.lean`** (Section 5):
  - `dirichlet_poisson_well_posed`: existence and uniqueness of weak solutions $u \in W^{1,2}_0(\Omega)$ to the Dirichlet Poisson problem $-\Delta u = f$ via the Lax–Milgram theorem.
  - `neumann_poisson_compatibility`, `neumann_poisson_existsUnique_zeroMean_of_poincare`, `neumann_poisson_existsUnique_zeroMean_of_convex`, `neumann_poisson_existsUnique_zeroMean_of_isLipschitzDomainWith`, `neumann_poisson_unique_up_to_const`: necessity of $\int_\Omega f = 0$ and existence/uniqueness of weak solutions to the Neumann Poisson problem $-\Delta u = f$, $\partial_\nu u = 0$ via Lax–Milgram on $\{u \in W^{1,2}(\Omega) \mid \int_\Omega u = 0\}$.
- **`Papers/arxiv_2606_14994/EllipticRegularity.lean`** (Section 6):
  - `laplacianPDO_isElliptic`, `cauchyRiemannPDO_isElliptic`, `heatPDO_not_isElliptic`, `wavePDO_not_isElliptic`: principal symbols and ellipticity/non-ellipticity of the Laplacian, Cauchy–Riemann, heat, and wave operators.
  - `isElliptic_iff_exists_symbol_lower_bound`: Lemma `lem: elliptic symbols` ($P$ elliptic of order $m$ iff $|P(\xi)| \ge C |\xi|^m$ for $|\xi| \ge R$).
  - `elliptic_regularity_global`: Lemma `lem: regularity for all of R` ($u, P(\partial) u \in H^s(\mathbb{R}^n) \implies u \in H^{s+m}(\mathbb{R}^n)$).
  - `memSobolev_pdoCommutator`, `cutoffToTemperedCLM_applyDistr_eq_smul`: commutator regularity $[P(\partial), \zeta] : H^t \to H^{t-(m-1)}$ and support-localization identities.
  - `elliptic_regularity_local`: Theorem `thm: ellitic regularity` ($L u \in H^s_{\mathrm{loc}}(\Omega) \implies u \in H^{s+m}_{\mathrm{loc}}(\Omega)$).
  - `elliptic_regularity_smooth`, `harmonic_distribution_is_smooth`, `cauchyRiemann_distribution_is_smooth`: Corollary `cor: Lu = Cinfty implies u is Cinfty` and $C^\infty$ smoothness of harmonic ($\Delta u = 0$) and holomorphic ($(\partial_1 + i\partial_2) u = 0$) distributions.
- **`Papers/arxiv_2606_14994/HeatRegularity.lean`** (Section 7):
  - `heatSymbol_one_add_norm_sq_rpow_half_le`, `heatSymbol_spatial_gradient_le`: heat-symbol estimates $(1 + |\xi|^2 + \tau^2)^{1/2} \le \sqrt{2}(1 + |P(\xi, \tau)|)$ and $(1 + |\xi|^2 + \tau^2)^{1/4} |\xi| \le \sqrt{2}(1 + |P(\xi, \tau)|)$.
  - `heat_regularity_global`: Lemma `lem: regularity for heat all of Rd` ($u, (\partial_t - \Delta_x) u \in H^s(\mathbb{R}^{n+1}) \implies u \in H^{s+1}(\mathbb{R}^{n+1})$ and $\partial_{x_i} u \in H^{s+1/2}(\mathbb{R}^{n+1})$).
  - `heatPDO_commutator_eq`: explicit commutator identity $[\partial_t - \Delta_x, \zeta] v = (\partial_t \zeta - \Delta_x \zeta) v - 2 \sum_{i=1}^n (\partial_{x_i} \zeta)(\partial_{x_i} v)$.
  - `heat_regularity_local`: Regularity Theorem for the Heat Equation ($(\partial_t - \Delta_x) u \in H^s_{\mathrm{loc}}(\Omega) \implies u \in H^{s+1}_{\mathrm{loc}}(\Omega)$).
  - `heat_regularity_smooth`: $C^\infty$ smoothness corollary for distributional solutions with $(\partial_t - \Delta_x) u \in C^\infty(\Omega)$.
- **`Papers/arxiv_2606_14994/Errata.lean`**: Compiling counterexamples and intended-domain non-vacuity witnesses for the source discrepancies recorded in `## Formalization Notes`.

## Scope

- Every theorem and lemma in `Papers.arxiv_2606_14994` is proven unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
- Five minor mathematical slips and typos in `arXiv:2606.14994v1` are resolved with minimal necessary hypotheses and verified by compiling counterexamples; see `## Formalization Notes`.
