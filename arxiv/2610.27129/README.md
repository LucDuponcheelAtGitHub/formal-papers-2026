# Supercritical Branching Random Walks on Nested Lattices (`arXiv:2610.27129`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

All source citations below refer to the compiled LaTeX in `Nestedlattices.tex` (`arXiv:2610.27129v1`, submitted 2026-10-19). Each discrepancy below is accompanied by a compiling Lean counterexample on genuine lattice transition rate matrices satisfying the paper's standing assumptions, together with the corresponding sharp amended statement proved under standard Lean axioms.

### 1. Finite Dimension Cutoff in Theorem 4

- **Source location**: `Nestedlattices.tex`, Section 5, Theorem 4 (lines 631–677).
- **Note**: Theorem 4 states that for an increasing nested lattice-consistent family of random walks satisfying either finite jump variance Eq. (5) or heavy tails Eq. (6) and a given $\beta > 0$, there exists a finite cutoff integer $d(\beta)$ such that $G_\lambda(d, 0) = \beta^{-1}$ admits a unique positive solution $\lambda_0(d, \beta) \in (0, \beta)$ for $d = 1, \dots, d(\beta)$ and no positive solution for $d > d(\beta)$. Without an additional hypothesis ensuring $\beta_c(1) < \beta$ and $\beta \le \beta_c(d)$ for some $d \ge 1$ (for example, $G_0(d, 0) \to 0$ as $d \to \infty$), a finite cutoff $d(\beta) \ge 1$ need not exist:
  1. When dimension $d = 1$ is transient and $0 < \beta \le \beta_c(1)$, no positive solution exists even for $d = 1$.
  2. When the holding rates $\lvert a_d(0) \rvert$ stay uniformly bounded in $d$, the universal bound $\beta_c(d) \le 2 \lvert a_d(0) \rvert$ implies that for large $\beta$, $G_\lambda(d, 0) = \beta^{-1}$ has a unique positive solution in every dimension $d \ge 1$.
- **Counterexample**: In [`ErrataCounterexamples.lean`](Papers/arxiv_2610_27129/ErrataCounterexamples.lean), `Papers.arxiv_2610_27129.dyadicNestedWalk` defines the symmetric nearest-neighbor family with coordinate jump rates $a_d(\pm e_k) = 2^{-(k+1)}$ ($0 \le k < d$) and holding rate $a_d(0) = -2(1 - 2^{-d})$. It satisfies all lattice rate matrix axioms $1^{(d)}$–$6^{(d)}$ including finite jump variance (`isLatticeRateMatrix_dyadicNestedWalk`, `hasFiniteJumpVariance_dyadicNestedWalk`) and exact nested lattice consistency Eq. (1) (`isNestedConsistent_dyadicNestedWalk`), yet $\beta_c(d) < 4$ for every $d \ge 1$ (`criticalIntensity_dyadicNestedWalk_lt_four`). Consequently, for every $\beta \ge 4$, $G_\lambda(d, 0) = \beta^{-1}$ has a unique positive solution in every dimension $d \ge 1$ (`erratum1_dyadicNestedWalk_all_dim_solution`), and no finite cutoff $d(\beta)$ exists (`erratum1_no_finite_cutoff_dyadicNestedWalk`).
- **Formalized statement**: In [`DimensionMonotonicity.lean`](Papers/arxiv_2610_27129/DimensionMonotonicity.lean):
  - `supercritical_dim_trichotomy` proves the exact three-way partition for any increasing nested lattice-consistent family and any $\beta \in \mathbb{R}$: either no dimension $d \ge 1$ is supercritical, or there is a unique finite cutoff $d_\beta \ge 1$, or every dimension $d \ge 1$ is supercritical.
  - `theorem_T6_finite_cutoff` establishes the unique finite cutoff $d_\beta \ge 1$ and the strict chain $0 < \lambda_0(d_\beta, \beta) < \dots < \lambda_0(1, \beta) < \beta$ under the sharp conditions $\beta_c(1) < \beta$ and $\exists d \ge 1,\, \beta \le \beta_c(d)$.
  - `theorem_T6_of_tendsto_greenFunctionAtZero_zero` deduces the finite cutoff whenever $G_0(d, 0) \to 0$ as $d \to \infty$ and $\beta_c(1) < \beta$, which is verified for the standard lattice Laplacian in [`StandardLaplacian.lean`](Papers/arxiv_2610_27129/StandardLaplacian.lean) (`tendsto_greenFunctionAtZero_standardLaplacian_zero`, `standardLaplacian_finite_cutoff`).

### 2. Joint Incompatibility of Increasing Nested Consistency Eq. (2) and Regular Heavy Tails Eq. (6)

- **Source location**: `Nestedlattices.tex`, Section 2 (Definition 1, Eq. (2), lines 191–197; heavy-tail condition Eq. (6), lines 355–364) and Section 5 (Theorem 4, lines 631–636).
- **Note**: Increasing nested lattice consistency $a_{d+1}(x_1, \dots, x_d, 0) \ge a_d(x_1, \dots, x_d)$ for $x \in \mathbb{Z}^d \setminus \{0\}$ cannot hold simultaneously with the regular heavy-tail asymptotic
  $$a_{d, \alpha}(x) \sim \frac{H_d(x / \lvert x \rvert)}{\lvert x \rvert^{d + \alpha}} \qquad (\lvert x \rvert \to \infty, \; H_d > 0 \text{ continuous on } \mathbb{S}^{d-1})$$
  in adjacent dimensions $d$ and $d + 1$ for any fixed $\alpha \in (0, 2)$ (more generally, whenever $\alpha_1 < \alpha_2 + 1$). Along the embedded axis ray $x_n = (n + 1) e_1 \in \mathbb{Z}^d$, the $d$-dimensional rate decays as $n^{-(d + \alpha_1)}$ whereas the $(d + 1)$-dimensional rate at $(x_n, 0)$ decays strictly faster as $n^{-(d + 1 + \alpha_2)}$, forcing $a_{d+1}(x_n, 0) < a_d(x_n)$ for all sufficiently large $n$.
- **Impossibility proof**: In [`ErrataCounterexamples.lean`](Papers/arxiv_2610_27129/ErrataCounterexamples.lean), `erratum2_not_increasingNestedConsistent_and_hasHeavyTail` proves `False` directly from `IsIncreasingNestedConsistent A`, `HasHeavyTail (A d) α₁ H₁`, `HasHeavyTail (A (d + 1)) α₂ H₂`, and `α₁ < α₂ + 1`.
- **Formalized statement**: All dimension-monotonicity and high-intensity results (`abs_reducedRate_zero_mono`, `fourierSymbol_antitone_dim`, `greenFunctionZero_strictAnti_dim`, `principalEigenvalue_strictAnti_dim`, `supercritical_dim_trichotomy`, `theorem_T6_finite_cutoff`, `theorem_T7_general`, `corollary_C3_dim_one`) are proved without assuming Eq. (6) (or Eq. (5)), requiring only `IsLatticeRateMatrix` and, where dimensions are compared, `IsIncreasingNestedConsistent`. In particular, infinite-variance nested lattice-consistent families satisfying axiom $5^{(d, \alpha)}$ (Eq. (7)) do exist and are witnessed by `axisHeavyTailWalk` ($a_d(m e_k) = \lvert m \rvert^{-(1+\alpha)}$ along coordinate axes; `isLatticeRateMatrix_axisHeavyTailWalk`, `hasInfiniteJumpVariance_axisHeavyTailWalk`, `isNestedConsistent_axisHeavyTailWalk` in [`ErrataCounterexamples.lean`](Papers/arxiv_2610_27129/ErrataCounterexamples.lean)). Fixed-dimension heavy-tail results under Eq. (6) remain valid and are witnessed by `heavyTailWalk1D`.

### 3. Swapped Parameter Range in Corollary 2

- **Source location**: `Nestedlattices.tex`, Section 5, Corollary 2 (lines 701–713).
- **Note**: The statement of Corollary 2 asserts that under condition Eq. (6), for dimension $d = 1$ and any fixed $\alpha \in [0, 1)$, Eq. (12) has a unique positive solution for every $\beta > 0$. This swaps the recurrent and transient one-dimensional heavy-tail regimes (and includes the endpoint $\alpha = 0 \notin (0, 2)$): as stated earlier in Section 3 (lines 440–444) and in the proof of Corollary 2 itself (lines 707–712), $G_\lambda(1, 0) \to \infty$ as $\lambda \to 0^+$ when $\alpha \in [1, 2)$, whereas $G_0(1, 0) < \infty$ (and hence $\beta_c > 0$) when $\alpha \in (0, 1)$.
- **Counterexample**: In [`ErrataCounterexamples.lean`](Papers/arxiv_2610_27129/ErrataCounterexamples.lean), `heavyTailWalk1D (1 / 2)` ($a_1(k) = \lvert k \rvert^{-3/2}$ for $k \in \mathbb{Z} \setminus \{0\}$) satisfies all lattice rate matrix axioms and regular heavy-tail decay Eq. (6) with $\alpha = 1/2 \in (0, 1)$ and constant $H \equiv 1$ (`isLatticeRateMatrix_heavyTailWalk1D`, `hasHeavyTail_heavyTailWalk1D`), yet $G_0(1, 0) < \infty$ (`greenFunctionAtZero_heavyTailWalk1D_half_lt_top`) and $\beta_c > 0$ (`criticalIntensity_heavyTailWalk1D_half_pos`). Consequently, `erratum3_corollary_C2_counterexample` exhibits $\beta = \beta_c / 2 > 0$ for which $G_\lambda(1, 0) = \beta^{-1}$ has no positive solution.
- **Formalized statement**: In [`DimensionMonotonicity.lean`](Papers/arxiv_2610_27129/DimensionMonotonicity.lean), `corollary_C2_recurrent` establishes existence and uniqueness of a positive solution for all $\beta > 0$ when $d = 1$ and $\alpha \in [1, 2)$ (witnessed by `heavyTailWalk1D_three_halves_all_beta`), while `corollary_C2_transient` proves $G_0(d, 0) < \infty$, $\beta_c > 0$, and the exact threshold equivalence $(\exists! \lambda > 0,\, G_\lambda(d, 0) = \beta^{-1}) \iff \beta^{-1} < G_0(d, 0) \iff (\exists \lambda > 0,\, \beta^{-1} < G_\lambda(d, 0))$ for $d = 1,\, \alpha \in (0, 1)$ and $d \ge 2,\, \alpha \in (0, 2)$.

## Source & Attribution

- **Title**: *Supercritical Branching Random Walks on Nested Lattices*
- **Author(s)**: Elena Yarovaya
- **Copyright**: Copyright © 2026 Elena Yarovaya (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2610.27129 (`arXiv:2610.27129v1`); arXiv math.PR (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Scope

This formalization covers every compiled definition, lemma, theorem, and corollary in `Nestedlattices.tex` (`arXiv:2610.27129v1`, submitted 2026-10-19). Every theorem is proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero custom axioms, inside `namespace Papers.arxiv_2610_27129`.

Three statement discrepancies identified during formalization (regarding an unconditioned finite cutoff dimension in Theorem 4, joint incompatibility of increasing nested consistency with fixed-exponent regular heavy-tail asymptotics across adjacent dimensions, and a swapped parameter interval in Corollary 2) are repaired with sharp statements in `DimensionMonotonicity.lean` and accompanied by compiling counterexamples on genuine lattice rate matrices in `ErrataCounterexamples.lean`; see `## Formalization Notes`. Background stochastic particle-count limit theorems from external monographs cited in Section 4 are not theorems proved in this paper; the formalization directly models and proves all deterministic analytic and spectral properties of the branching generating function, the evolution operator $\mathcal{H}_\beta = \mathcal{A}_d + \beta \mathcal{V}_0$ on $\ell^p(\mathbb{Z}^d)$, its self-adjointness and positive eigenvalues on $\ell^2(\mathbb{Z}^d)$, and the Green's function equation $G_\lambda(d, 0) = \beta^{-1}$.

## Module Structure

| Module | Paper Sections & Content |
|:--- |:--- |
| [`CubeIntegral.lean`](Papers/arxiv_2610_27129/CubeIntegral.lean) | Normalized integrals on $[-\pi, \pi]^d$, Fubini dimension reduction, Fourier cosine orthogonality, trigonometric bounds, and dyadic shell integrability/divergence of $\lvert\theta\rvert^{-s}$. |
| [`NestedWalk.lean`](Papers/arxiv_2610_27129/NestedWalk.lean) | Section 2: lattice rate matrix axioms $1^{(d)}$–$6^{(d)}$, finite/infinite jump variance and regular heavy-tail condition Eq. (6), nested lattice consistency (Definition 1), Fourier symbol $\phi_d(\theta)$, strict negativity Eq. (3), Lemma 1, Lemma 2, and quadratic small-frequency bounds. |
| [`HeavyTailSymbol.lean`](Papers/arxiv_2610_27129/HeavyTailSymbol.lean) | Sections 2–3: two-sided $\lvert\theta\rvert^\alpha$ small-frequency bounds on $-\phi_d(\theta)$ under regular heavy-tail decay Eq. (6). |
| [`GreenFunction.lean`](Papers/arxiv_2610_27129/GreenFunction.lean) | Sections 2–3 & 5: Fourier and Laplace representations of $G_\lambda(d, x)$, transition probabilities $p_d(t, x)$ and Kolmogorov backward equation Eq. (4), finite-variance recurrence ($d = 1, 2$) and transience ($d \ge 3$), and strict dimension monotonicity (Lemma 3). |
| [`BranchingOperator.lean`](Papers/arxiv_2610_27129/BranchingOperator.lean) | Section 4: branching generating function $f(u)$ and source intensity $\beta = f'(1)$, bounded evolution operator $\mathcal{H}_\beta = \mathcal{A}_d + \beta \mathcal{V}_0$ on $\ell^p(\mathbb{Z}^d)$ ($1 \le p \le \infty$), self-adjointness on $\ell^2(\mathbb{Z}^d)$, critical intensity $\beta_c$, exact spectral equivalence between positive eigenvalues of $\mathcal{H}_\beta$ and $G_\lambda(d, 0) = \beta^{-1}$, and the principal eigenvalue $\lambda_0(d, \beta)$. |
| [`DimensionMonotonicity.lean`](Papers/arxiv_2610_27129/DimensionMonotonicity.lean) | Sections 3 & 5 (Theorem 4, Corollary 1, Corollary 2): heavy-tail recurrence/transience criteria, strict monotonic decrease of $\lambda_0(d, \beta)$ in $d$, supercritical dimension trichotomy, sharp finite-cutoff characterization (amended Theorem 4), Corollary 1, and amended Corollary 2. |
| [`HighIntensityAsymptotics.lean`](Papers/arxiv_2610_27129/HighIntensityAsymptotics.lean) | Section 5 (Theorem 5, Corollary 3): rescaled Green's function $\tilde{F}(\gamma, \tau)$, cube average of $\phi_d$, partial derivatives, quantitative second-order remainder bounds, Theorem 5 ($\lambda_0(d, \beta) = \beta + a_d(0) + O(\beta^{-1})$ as $\beta \to \infty$), and Corollary 3. |
| [`StandardLaplacian.lean`](Papers/arxiv_2610_27129/StandardLaplacian.lean) | Weighted nearest-neighbor walks, standard $d$-dimensional lattice Laplacian with $G_0(d, 0) \to 0$ as $d \to \infty$, concrete birth-death branching witness, and intended-domain instantiations of the main theorems. |
| [`ErrataCounterexamples.lean`](Papers/arxiv_2610_27129/ErrataCounterexamples.lean) | Compiling counterexamples for the three statement discrepancies in `## Formalization Notes` (`dyadicNestedWalk`, nested/heavy-tail incompatibility, `heavyTailWalk1D`), plus infinite-variance nested and one-dimensional heavy-tail witnesses. |

## Verification

Build and check the complete formalization from the repository root:

```bash
lake build
lake exe runLinter --no-build
lake exe module-system Papers.arxiv_2610_27129
lake exe axioms --module Papers.arxiv_2610_27129
```
