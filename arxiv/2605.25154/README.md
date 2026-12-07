# Eigenvalues and Eigenfunctions of Non-Local Dispersal with Neumann-Type Boundary Condition (`arXiv:2605.25154`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Maciej Tadej, *"Eigenvalues and eigenfunctions of the non-local dispersal with Neumann-type boundary condition and symmetric kernel"* (`arXiv:2605.25154`), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

Compiled source: `main.tex` (`arXiv:2605.25154`, Maciej Tadej, *Eigenvalues and eigenfunctions of the non-local dispersal with Neumann-type boundary condition and symmetric kernel*).

### 1. Missing Minus Sign in Theorem 1.1 (`main.tex:177`)

- **Compiled statement**: Equation `(1.7)` (`main.tex:177`) prints the lower bound on the first non-trivial eigenvalue $\beta_1$ as
  $$\max_{x \in \overline{\Omega}} b(x) \leq \beta_1 < 0,$$
  where $b(x) = \int_\Omega J(x-y)\,dy$.
- **Note**: For any kernel $J$ satisfying Assumption 1.1 (`KernelProperties J`, in particular $J \ge 0$ and $J(0) > 0$) and any bounded connected open domain $\Omega \subset \mathbb{R}^n$ ($n \ge 1$), the retained-mass potential $b(x) = \int_\Omega J(x-y)\,dy$ is strictly positive throughout $\overline{\Omega}$, so $\max_{x \in \overline{\Omega}} b(x) > 0$, whereas $\beta_1 < 0$.
- **Compiling counterexample**: Proved in full generality in `Papers.arxiv_2605_25154.not_max_localPotential_le_principalRayleighSup` (`Papers/arxiv_2605_25154/MainTheorems.lean`) and instantiated on $\Omega = (-1, 1) \subset \mathbb{R}$ with the exponential kernel $J(z) = C e^{-|z|}$ in `Papers.arxiv_2605_25154.erratum_line177_counterexample_exp1D`.
- **Formalized statement**: Since $\sigma_c(\mathcal{L}) = \{-b(x) : x \in \overline{\Omega}\}$ (`main.tex:275`), the intended lower bound is
  $$\max_{x \in \overline{\Omega}} (-b(x)) = -\min_{x \in \overline{\Omega}} b(x) = \sup \sigma_c \leq \beta_1 < 0,$$
  which matches Theorem 2.2 (`main.tex:291`) and is proved in `Papers.arxiv_2605_25154.beta1_bounds` and `Papers.arxiv_2605_25154.sSup_essentialSpectrum_nonlocalNeumannOp_eq_neg_minLocalPotential` (`Papers/arxiv_2605_25154/SpectrumBounds.lean`).

### 2. Uncentered Moment of Inertia in Assumption 1.3 (`main.tex:153-155`)

- **Compiled statement**: Assumption 1.3 (`main.tex:153-155`) writes
  $$\frac{1}{|\Omega|^{2/n}}\frac{m_2(J)}{2 \, I_{max}} < \min_{x \in \overline{\Omega}} \int_\Omega J(x-y) \, dy$$
  with $I_{max} = \max_{1 \leq i \leq n} \int_{\Omega_0} x_i^2\,dx$ on $\Omega_0 = |\Omega|^{-1/n}\Omega$.
- **Note**: Without subtracting the barycenter $\bar{x}_0 = |\Omega_0|^{-1}\int_{\Omega_0} x\,dx$, translating a small domain $\Omega_a = (a, a + 2L)$ far from the origin ($a \to \infty$) makes the uncentered integral $\int_{\Omega_0} x_i^2\,dx \to \infty$ while leaving $|\Omega_a|$, $b(x)$, $\sigma_c$, and $\beta_1$ invariant under translation.
- **Formalization note**: Following Lemma 2.1 (`main.tex:489`), `maxMomentOfInertia` in `Papers/arxiv_2605_25154/Defs.lean` is defined around the domain barycenter $\bar{x}_0$,
  $$I_{\max}(\Omega_0) = \max_{1 \leq i \leq n} \int_{\Omega_0} \bigl(x_i - (\bar{x}_0)_i\bigr)^2\,dx,$$
  making `DomainProperties2` translation-invariant and agreeing with `main.tex:155` whenever $\Omega$ is centered at the origin ($\int_\Omega x\,dx = 0$).

### 3. Eigenvalue Multiplicity Inequalities in Theorems 1.3 and 1.4 (`main.tex:205, 233`)

- **Compiled statements**: Theorem 1.3 (`main.tex:205`) and Theorem 1.4 (`main.tex:233`) print strict inequalities $\beta_k < \dots < \beta_1$ between consecutive non-trivial variational eigenvalues.
- **Formalization note**: As written in the paper's own proofs (`main.tex:224` and `main.tex:251`), the nested variational admissible sets $A_k \subset A_{k-1} \subset \dots \subset A_1$ imply non-strict monotonicity $\beta_k \leq \beta_{k-1} \leq \dots \leq \beta_1 < \beta_0 = 0$, permitting higher eigenvalues of multiplicity greater than one (for instance on domains with rotational or reflection symmetry in $\mathbb{R}^n$, $n \ge 2$). Both `spectral_gap_theorem` and `nonlocal_spectral_theorem` in `Papers/arxiv_2605_25154/MainTheorems.lean` formalize the sharp non-strict chain $\sup \sigma_c < \beta_k \leq \dots \leq \beta_1 < \beta_0 = 0$.

### 4. Equal-Measure and Measurability Conditions in Assumption 1.2 (`main.tex:141-146`)

- **Compiled statement**: Assumption 1.2 (`main.tex:141-146`) asks for $\Omega_1, \Omega_2 \subset \Omega$ with $\Omega_1 \cap \Omega_2 = \emptyset$, $\Omega_1 \cup \Omega_2 = \Omega$, and $\frac{4}{|\Omega|} \iint_{\Omega_1 \times \Omega_2} J(x-y)\,dx\,dy < \min_{x \in \overline{\Omega}} \int_\Omega J(x-y)\,dy$, without explicitly stating $|\Omega_1| = |\Omega_2|$ or measurability of $\Omega_1, \Omega_2$.
- **Formalization note**: Without $|\Omega_1| = |\Omega_2|$, taking $\Omega_1 = \emptyset$ and $\Omega_2 = \Omega$ would make the cross-integral zero and satisfy the inequality trivially for every $\Omega$ and $J$, whereas the proof of Proposition 2.1 (`main.tex:308`) explicitly uses $|\Omega_1| = |\Omega_2|$ so the two-step test function has zero mean ($\int_\Omega v = 0$). In `Papers/arxiv_2605_25154/Defs.lean`, `DomainProperties1` requires `MeasurableSet Ω₁`, `MeasurableSet Ω₂`, and `volume Ω₁ = volume Ω₂` alongside `Disjoint Ω₁ Ω₂` and `Ω₁ ∪ Ω₂ = Ω`, supporting `spectral_gap_of_domainProperties1` (`Papers/arxiv_2605_25154/SpectrumBounds.lean`).

### 5. Uniform Interior Sphere Condition and Hypothesis Refinement in Lemmas 2.1–2.2 (`main.tex:473-579`)

- **Compiled statements**: Lemma 2.1 (`main.tex:473-481`) and Lemma 2.2 (`main.tex:529-537`) state only that $\Omega_0 \subset \mathbb{R}^n$ is open and bounded (with Lemma 2.2 additionally assuming prior existence of $v_1, \dots, v_{k-1}$).
- **Formalization note**: The proofs of both Lemma 2.1 (`main.tex:519`) and Lemma 2.2 (`main.tex:574`) directly invoke Proposition 2.2 (`retained_mass_liminf_ge_half`, `main.tex:417-423`), which depends on the uniform interior sphere condition (`UniformInteriorSphereCondition Ω₀`) to prevent boundary cusp collapse of the minimum retained mass as $\lambda \to \infty$. Both `large_domain_gap` (Lemma 2.1) and `large_domain_gap_k` (Lemma 2.2) in `Papers/arxiv_2605_25154/ScalingAndExamples.lean` explicitly assume `UniformInteriorSphereCondition Ω₀` (together with `IsBoundedOpenDomain Ω₀` and `1 ≤ n`), and additionally deduce `DomainProperties2 J (lam • Ω₀)` and `DomainProperties3 J (lam • Ω₀) k` respectively. To avoid circularity prior to constructing the eigenfunctions, `large_domain_gap_k` quantifies uniformly over any $j$-tuple `prev : Fin j → Lp ℝ 2 (volume.restrict (lam • Ω₀))` with `1 ≤ j ≤ k`.

### 6. Spectral-Gap Hypothesis and Subsequential Convergence in Lemma 3.3 (`main.tex:690-696`)

- **Compiled statement**: Lemma 3.3 (`main.tex:690-696`) writes $v_1^N \to v_1$ as $N \to \infty$ without explicitly listing the spectral-gap hypothesis in its statement.
- **Formalization note**: Consistent with the proof in `main.tex:699, 753`, `exists_subseq_tendsto_principal_eigenfunction` (`Papers/arxiv_2605_25154/Galerkin.lean`) explicitly assumes `supContinuousSpectrum J Ω < principalRayleighSup J Ω` (needed for coercivity of $\beta_1 + b(x)$) and proves strong $L^2(\Omega)$ convergence along a strictly increasing subsequence $\psi : \mathbb{N} \to \mathbb{N}$ (since discrete maximizers $c^*$ are only unique up to sign and eigenspace multiplicity). Likewise, `exists_discrete_maximizer` (Proposition 3.1, `main.tex:649-656`) makes explicit the standing conditions `1 ≤ N` (`discreteConstraintSet 0 = ∅`) and `φ 0 = trivialEigenfunction Ω` carried from Lemma 3.1 (`main.tex:603`).

### 7. Standing Domain Connectivity (`IsConnected Ω`) and Dimension (`1 ≤ n`) Conventions

- Throughout `main.tex`, $\Omega \subset \mathbb{R}^n$ is referred to as a "bounded domain" without explicitly writing connectivity, nonemptiness, or $n \ge 1$.
- Following standard PDE conventions, `IsBoundedOpenDomain Ω` encodes open, bounded, and nonempty, while `IsConnected Ω` is assumed explicitly wherever connectivity is mathematically required: in Theorems 1.1 and 2.2 (`principalRayleighSup_lt_zero`, `beta1_bounds`, ruling out locally constant zero-energy test functions across disconnected components when $J$ is compactly supported), Theorem 1.2 (`exists_dirichlet_principal_eigenpair`, ensuring strict positivity of $v_0$ throughout $\overline{\Omega}$), Theorem 1.3 (`spectral_gap_theorem`), Theorem 1.4 (`nonlocal_spectral_theorem`), and `not_max_localPotential_le_principalRayleighSup`. Similarly, `1 ≤ n` is explicitly assumed in Theorems 1.1–1.4, Theorems 2.1–2.2, Lemmas 2.1–2.2, Lemma 3.4 (`inductive_eigenpair_step`, ensuring $L^2(\Omega)$ is infinite-dimensional), `DomainProperties2`, and `DomainProperties3`.

## Source & Attribution

- **Title**: *Eigenvalues and eigenfunctions of the non-local dispersal with Neumann-type boundary condition and symmetric kernel*
- **Author(s)**: Maciej Tadej
- **Copyright**: Copyright © 2026 Maciej Tadej (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2605.25154 (`arXiv:2605.25154v1`); arXiv math.SP (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- Every definition, assumption, remark, example, lemma, proposition, and theorem in `main.tex` (`arXiv:2605.25154`) is formalized inside `namespace Papers.arxiv_2605_25154` on `Lp ℝ 2 (volume.restrict Ω)` over `EuclideanSpace ℝ (Fin n)`.
- All proofs—including essential-spectrum characterization (Theorem 2.1), variational bounds on $\beta_1$ via a non-local Poincaré inequality (Theorems 1.1 and 2.2), existence and strict boundary positivity of the Dirichlet principal eigenfunction (Theorem 1.2), generalized exponential kernel asymptotics (Example 2.1), the uniform interior sphere retained-mass limit (Proposition 2.2), Galerkin convergence (Lemmas 3.3–3.4), and Theorems 1.3–1.4—are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
- Statement repairs and implicit domain/regularity conventions in `main.tex` (the sign omission in equation `(1.7)` at `main.tex:177` with a compiling counterexample, equal-measure measurability in Assumption 1.2, centered moment of inertia in Assumption 1.3, non-strict multiplicity inequalities in Theorems 1.3–1.4, `UniformInteriorSphereCondition` in Lemmas 2.1–2.2, spectral-gap coercivity and subsequential convergence in Lemma 3.3, and standing `IsConnected Ω` and `1 ≤ n` conventions) are documented in `## Formalization Notes`.

## Module Overview

- `Papers/arxiv_2605_25154.lean`: root export module importing all formalization components.
- `Papers/arxiv_2605_25154/Defs.lean`: domain and kernel assumptions (`IsBoundedOpenDomain`, `KernelProperties`), retained-mass potential (`localPotential`, `minLocalPotential`, `supContinuousSpectrum`), bounded self-adjoint operators on $L^2(\Omega)$ (`nonlocalKernelOp`, `nonlocalMultOp`, `nonlocalNeumannOp`, `nonlocalDirichletOp`), quadratic form symmetrization (`inner_nonlocalNeumannOp_eq_symm`), trivial eigenpair $(0, |\Omega|^{-1/2})$ (Remark 2.1), variational Rayleigh suprema, and geometric domain assumptions (`DomainProperties1`, `DomainProperties2`, `DomainProperties3`).
- `Papers/arxiv_2605_25154/SpectrumBounds.lean`: essential spectrum $\sigma_c(\mathcal{L}) = \{-b(x) : x \in \overline{\Omega}\}$ (`essentialSpectrum_nonlocalNeumannOp_eq`), bounds $\sup \sigma_c \leq \beta_1 < 0$ (`beta1_bounds`), Dirichlet principal eigenpair with positive continuous representative on $\overline{\Omega}$ (`exists_dirichlet_principal_eigenpair`), and the strict spectral gap under equal-measure domain partitions (`spectral_gap_of_domainProperties1`).
- `Papers/arxiv_2605_25154/ScalingAndExamples.lean`: generalized exponential dispersal kernels $J_p(z) = C_p e^{-\lambda |z|^p}$ on $(-L, L)$ for $0 < p \leq 1$ and $p > 1$ (`generalizedExp_domainProperties1_of_le_one`, `generalizedExp_domainProperties1_of_one_lt`), retained-mass asymptotic lower bound $\liminf_{\lambda \to \infty} \min_{x \in \overline{\Omega_\lambda}} \int_{\Omega_\lambda} J(x-y)\,dy \geq 1/2$ (`retained_mass_liminf_ge_half`), and large-domain scaling spectral gaps (`large_domain_gap`, `large_domain_gap_k`).
- `Papers/arxiv_2605_25154/Galerkin.lean`: Galerkin matrix projection (`galerkin_projection_iff`, `galerkin_constraint_iff`), finite-dimensional variational attainment (`exists_discrete_maximizer`), discrete eigenvalue monotonicity and convergence (`discretePrincipalEigenvalue_mono`, `tendsto_discrete_principal_eigenvalue`), weak-to-strong $L^2(\Omega)$ eigenfunction convergence (`exists_subseq_tendsto_principal_eigenfunction`), and the inductive orthogonal-complement eigenpair step (`inductive_eigenpair_step`).
- `Papers/arxiv_2605_25154/MainTheorems.lean`: direct spectral-gap criteria from Assumptions 1.3 and 1.4 (`spectral_gap_of_domainProperties2`, `spectral_gap_ortho_of_domainProperties3`), accumulation of infinite eigenvalues at $\sup \sigma_c$ (`tendsto_eigenvalues_supContinuousSpectrum_of_infinite`), Spectral Gap Theorem (`spectral_gap_theorem`, Theorem 1.3), Non-local Spectral Theorem (`nonlocal_spectral_theorem`, Theorem 1.4), and the Section 1.1 counterexample (`not_max_localPotential_le_principalRayleighSup`, `erratum_line177_counterexample_exp1D`).

## Source Correspondence

| Source (`main.tex`) | Lean Declaration(s) |
|:--- |:--- |
| Assumption 1.1 (`main.tex:129-137`) | `KernelProperties`, `secondMoment` |
| Assumption 1.2 (`main.tex:141-146`) | `DomainProperties1` |
| Assumption 1.3 (`main.tex:150-156`) | `DomainProperties2`, `maxMomentOfInertia` |
| Assumption 1.4 (`main.tex:160-166`) | `DomainProperties3`, `IsGeometricLipConst` |
| Theorems 1.1 & 2.2 (`main.tex:173-182`, `287-296`) | `supContinuousSpectrum_le_principalRayleighSup`, `principalRayleighSup_lt_zero`, `beta1_bounds` |
| Theorem 1.2 (`main.tex:184-190`) | `exists_dirichlet_principal_eigenpair` |
| Theorem 1.3 (`main.tex:201-225`) | `spectral_gap_theorem` |
| Theorem 1.4 (`main.tex:229-254`) | `nonlocal_spectral_theorem`, `tendsto_eigenvalues_supContinuousSpectrum_of_infinite` |
| Remark 2.1 (`main.tex:262-267`) | `trivialEigenfunction`, `nonlocalNeumannOp_trivialEigenfunction`, `trivialEigenpair_isNonlocalEigenpair` |
| Theorem 2.1 (`main.tex:271-280`) | `essentialSpectrum_nonlocalNeumannOp_eq`, `sSup_essentialSpectrum_nonlocalNeumannOp`, `sSup_essentialSpectrum_nonlocalNeumannOp_eq_neg_minLocalPotential` |
| Proposition 2.1 (`main.tex:300-317`) | `spectral_gap_of_domainProperties1` |
| Example 2.1 (`main.tex:320-413`) | `generalizedExpKernel`, `exists_generalizedExpKernel_normalized`, `generalizedExp_domainProperties1_of_le_one`, `generalizedExp_domainProperties1_of_one_lt` |
| Proposition 2.2 (`main.tex:417-471`) | `UniformInteriorSphereCondition`, `retained_mass_liminf_ge_half` |
| Lemma 2.1 (`main.tex:473-525`) | `large_domain_gap` |
| Lemma 2.2 (`main.tex:529-579`) | `exists_isGeometricLipConst`, `large_domain_gap_k` |
| Lemma 3.1 (`main.tex:594-646`) | `galerkinKernelMat`, `galerkinMultMat`, `galerkin_projection_iff`, `galerkin_constraint_iff` |
| Proposition 3.1 (`main.tex:649-664`) | `discreteConstraintSet`, `discretePrincipalEigenvalue`, `exists_discrete_maximizer` |
| Lemma 3.2 (`main.tex:668-686`) | `discretePrincipalEigenvalue_mono`, `tendsto_discrete_principal_eigenvalue` |
| Lemma 3.3 (`main.tex:690-797`) | `exists_subseq_tendsto_principal_eigenfunction` |
| Lemma 3.4 (`main.tex:807-872`) | `inductive_eigenpair_step` |
