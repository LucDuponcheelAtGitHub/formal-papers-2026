# The Critical Patch Size Problem in Random Graphs (`arXiv:2604.00624`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical results in *The Critical Patch Size Problem in Random Graphs* by Nicola Apollonio, Veronica Tora, and Davide Vergni (`arXiv:2604.00624v1`).

## Formalization Notes

1. **Upper-tail Chernoff range $\epsilon \le 1$ in Theorem 2(i) (Section 3, `arXiv:2604.00624v1`)**
   - **Source statement**: Theorem 2(i) states that for any $\epsilon > 0$, $\rho > 0$, $\delta \in (0, 1)$, and $s \ge 1$, setting $p_\epsilon = \rho / ((1 + \epsilon)s)$ and $\mu = s p_\epsilon$, whenever
     $$n \ge s + \frac{3\mu}{(\rho - \mu)^2}\log\frac{4}{\delta} \quad\text{and}\quad 1 \le m \le \min\left\{\binom{n}{2}, p_\epsilon\binom{n}{2}\right\},$$
     at least a $(1 - \delta)$ fraction of habitats in $\mathcal{H}_{n,m}^s$ are healthy ($\xi^{[s]}(G) \le \rho$).
   - **Note**: In the proof of Theorem 2(i), the upper-tail Chernoff bound
     $$\mathbb{P}\!\left(\operatorname{Bin}(\tilde{n} s, p_\epsilon) \ge (1 + \epsilon)\mu\tilde{n}\right) \le \exp\!\left(-\frac{\epsilon^2 \mu \tilde{n}}{3}\right)$$
     is applied for arbitrary $\epsilon > 0$, whereas the constant $1/3$ in the exponent holds for $0 < \epsilon \le 1$ (for large $\epsilon$, the upper tail decays like $\exp(-\Theta(\epsilon \log \epsilon) \mu \tilde{n})$ rather than $\exp(-\epsilon^2 \mu \tilde{n} / 3)$). Without $\epsilon \le 1$, the stated inequality can fail: at $s = 42$, $n = 43$, $m = 1$, $\rho = 99/100$, $\epsilon = 20$, and $\delta = 1/25$, we have
     $$p_\epsilon = \frac{11}{9800}, \quad \mu = \frac{33}{700}, \quad s + \frac{3\mu}{(\rho - \mu)^2}\log\frac{4}{\delta} = 42 + \frac{7}{44}\log 100 < 43 = n,$$
     and $1 = m < p_\epsilon \binom{43}{2} = \frac{9933}{9800}$, while only $\binom{42}{2} = 861$ of the $\binom{43}{2} = 903$ single-edge habitats in $\mathcal{H}_{43,1}^{42}$ are healthy (those whose single edge does not touch the unique non-sink vertex $42$), giving a healthy fraction of $\frac{861}{903} = \frac{41}{43} < \frac{24}{25} = 1 - \delta$.
   - **Formalization & counterexample**:
     - Counterexample: `Papers.arxiv_2604_00624.theorem_2_i_counterexample_large_eps` in [CriticalHabitatCounterexample.lean](Papers/arxiv_2604_00624/CriticalHabitatCounterexample.lean).
     - Amended theorem (with `hε1 : ε ≤ 1`): `Papers.arxiv_2604_00624.critical_habitat_size_uniform_edges` in [CriticalHabitatSize.lean](Papers/arxiv_2604_00624/CriticalHabitatSize.lean).

## Source & Attribution

- **Title**: *The Critical Patch Size Problem in Random Graphs*
- **Author(s)**: Nicola Apollonio, Veronica Tora, Davide Vergni
- **Copyright**: Copyright © 2026 Nicola Apollonio, Veronica Tora, Davide Vergni (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2604.00624 (`arXiv:2604.00624v1`); arXiv math.PR (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Scope & Amended Hypotheses**:
  - All theoretical results from Sections 2–4 (`Lemma 1`, `Remark 3`, `Lemma 2`, `Theorem 1(i)–(ii)`, `Remark 4`, `Remark 5`, and `Theorem 2(i)–(ii)`) are formalized on `SimpleGraph`, `Matrix`, `SimpleGraph.binomialRandom`, and `SimpleGraph.uniformRandom`.
  - In **Theorem 2(i)** (`critical_habitat_size_uniform_edges`), the formalization includes the upper bound $\epsilon \le 1$ required by the multiplicative Chernoff upper-tail bound $\mathbb{P}(\operatorname{Bin}(\tilde{n} s, p_\epsilon) \ge (1 + \epsilon)\mu\tilde{n}) \le \exp(-\epsilon^2 \mu \tilde{n} / 3)$. A compiling counterexample at $s = 42, n = 43, m = 1, \rho = 99/100, \epsilon = 20, \delta = 1/25$ showing that the bound can fail when $\epsilon > 1$ is formalized in `CriticalHabitatCounterexample.lean` and documented in `## Formalization Notes`.
  - In **Theorem 2(ii)** (`critical_habitat_size_uniform_half_healthy` and `critical_habitat_size_uniform_half_deadly`), the two subcritical and supercritical regimes $\rho > s / 2$ and $0 < \rho < s / 2$ around the threshold $s / 2$ are formalized separately, matching the source statement.

## Module Structure

| Source Section / Item | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Section 2 (Preliminaries & Dirichlet eigenvalue) | [DirichletLaplacian.lean](Papers/arxiv_2604_00624/DirichletLaplacian.lean) | `NonSink`, `standardSinks`, `sinkDegree`, `internalDegree`, `dirichletLapMatrix`, `dirichletEigenvalue`, `IsHealthy`, `IsDeadly` |
| Section 4, Lemma 1, Remark 3 & Remark 4 | [DirichletBounds.lean](Papers/arxiv_2604_00624/DirichletBounds.lean) | `minSinkDegree`, `avgSinkDegree`, `minSinkDegree_le_dirichletEigenvalue`, `dirichletEigenvalue_le_avgSinkDegree`, `exists_eq_minSinkDegree`, `exists_eq_avgSinkDegree`, `dirichletEigenvalue_pos_of_connected`, `dirichletEigenvalue_mono`, `minNonSinkDegree_sub_maxAdjEigenvalue_le_dirichletEigenvalue` |
| Section 4, Remark 5 (Expected Dirichlet Laplacian) | [ExpectedDirichlet.lean](Papers/arxiv_2604_00624/ExpectedDirichlet.lean) | `expectedDirichletLapMatrix`, `eigenvaluesInc_zero_expectedDirichletLapMatrix`, `eigenvaluesInc_zero_concave`, `integral_dirichletEigenvalue_le` |
| Section 4, Lemma 2 (Concentration of bounds) | [RandomHabitatConcentration.lean](Papers/arxiv_2604_00624/RandomHabitatConcentration.lean) | `hasLaw_boundaryEdgeCount_binomialRandom`, `hasLaw_sinkDegree_binomialRandom`, `RegimeA`, `RegimeB`, `tendsto_ae_avgSinkDegree_div`, `tendsto_ae_minSinkDegree_div` |
| Section 3, Theorem 1(i)–(ii) (Thresholds & a.s. asymptotics) | [ThresholdLaw.lean](Papers/arxiv_2604_00624/ThresholdLaw.lean) | `tendsto_binomialRandom_real_dirichletEigenvalue_pos_one`, `tendsto_binomialRandom_real_dirichletEigenvalue_pos_zero`, `tendsto_ae_dirichletEigenvalue_div`, `ae_limsup_dirichletEigenvalue_div_le_one`, `ae_eventually_isHealthy_of_regimeA`, `ae_eventually_isDeadly_of_regimeB` |
| Section 3–4, Theorem 2(i)–(ii) (Critical patch size) | [CriticalHabitatSize.lean](Papers/arxiv_2604_00624/CriticalHabitatSize.lean) | `Habitat`, `HabitatWithEdges`, `uniformRandom_real_le_four_mul_binomialRandom_of_isUpperSet`, `critical_habitat_size_uniform_edges`, `critical_habitat_size_uniform_half_healthy`, `critical_habitat_size_uniform_half_deadly` |
| Section 3–4, Theorem 2(i) ($\epsilon > 1$ counterexample) | [CriticalHabitatCounterexample.lean](Papers/arxiv_2604_00624/CriticalHabitatCounterexample.lean) | `theorem_2_i_counterexample_large_eps` |
