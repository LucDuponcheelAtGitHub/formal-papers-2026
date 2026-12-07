# A Parametric Theory of Vector Spaces with Applications to Fuzzy Vector Spaces (`arXiv:2607.20563v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

All references below are to the compiled source `FUZZY_VECTOR.tex` of Bayaz Daraby and Hasan Haddadzadeh, *A Parametric Theory of Vector Spaces with Applications to Fuzzy Vector Spaces* (`arXiv:2607.20563v1`).

### 1. Finite-Dimensionality and Interval Endpoints in `Proposition 4.1` (Section 4, lines 719–815)

- **Source location**: `FUZZY_VECTOR.tex`, Section 4, `Proposition 4.1` ("Dimension Profile", lines 719–783) and its proof (lines 784–815).
- **Note**:
  1. The statement of `Proposition 4.1` assumes only that the base subspace $X \subseteq V$ is finite-dimensional ($\dim(X) < \infty$, line 762), whereas the proof bounds $\delta(\alpha) = \dim(\widetilde{X}_\alpha) \in \{0, 1, \ldots, \dim(V)\}$ (lines 810–811). When $V$ is infinite-dimensional, $\widetilde{X}_\alpha$ can take infinitely many distinct dimensions even when $\dim(X) = 1$, and `Module.finrank` totalizes infinite-dimensional subspaces to $0$ (affecting items 1–2 as well).
  2. Item 3 asserts that $\delta$ is constant on each half-open interval $(\alpha_i, \alpha_{i-1}]$ and decreases at the critical levels $\alpha_1, \ldots, \alpha_m$ (lines 769–776). Because $\delta(\alpha) = \dim \operatorname{span}\{x_\beta : \beta \in [\alpha, 1], x \in X\}$ can jump either at the left or at the right of a critical level (e.g., $\delta(\alpha) = 1$ on $[1/2, 1]$ and $\delta(\alpha) = 2$ on $(0, 1/2)$), a partition into half-open intervals $(\alpha_i, \alpha_{i-1}]$ can fail to keep $\delta$ constant on every subinterval.
- **Lean counterexamples** (`Papers/arxiv_2607_20563/DimensionProfile.lean`):
  - `exists_counterexample_dimProfile_infinite_ambient`: constructs a fuzzy labeling on the $1$-dimensional subspace $X = \mathbb{R} \cdot 1 \subset \mathbb{R}[X]$ given by $\mu(\alpha, c \cdot 1) = c \cdot X^{\lfloor 1/\alpha \rfloor - 1}$, for which $\dim(\widetilde{X}_\alpha) = \lfloor 1/\alpha \rfloor$ takes every positive integer value.
  - `exists_counterexample_dimProfile_halfOpen_Ioc`: constructs a fuzzy labeling on a $1$-dimensional subspace of $\mathbb{R}^2$ whose dimension profile equals $1$ on $[1/2, 1]$ and $2$ on $(0, 1/2)$, proving that no finite partition of $(0, 1]$ into half-open intervals $(\alpha_i, \alpha_{i-1}]$ makes $\delta$ constant on each subinterval.
- **Amended formalization**: `FuzzyLabeling.exists_finite_stratification_dimensionProfile` (`Papers/arxiv_2607_20563/DimensionProfile.lean`) assumes `[FiniteDimensional 𝕜 V]` (matching line 811 of the proof) and partitions $(0, 1]$ by $1 = \alpha_0 > \alpha_1 > \cdots > \alpha_m > \alpha_{m+1} = 0$ so that $\delta$ is constant on every open subinterval $(\alpha_{i+1}, \alpha_i)$ and strictly decreases across each interior jump level $\alpha_1, \ldots, \alpha_m$.

### 2. Normalization Grade and Domain of $f$ in `Theorem 5.2` and `Example 5.3` (Section 5, lines 1440–1632)

- **Source location**: `FUZZY_VECTOR.tex`, Section 5, `Theorem 5.2` ("Representation of a Lubczonok Fuzzy Vector Space", lines 1440–1502), its proof (lines 1504–1545), and `Example 5.3` (lines 1546–1632).
- **Note**:
  1. Given a basis $\{e_1, \ldots, e_n\}$ with $1 > \nu(e_1) > \cdots > \nu(e_n) > 0$, `Theorem 5.2` chooses $x = \sum_{i=1}^n c_i e_i$ with $c_i \neq 0$ and defines $\mu : (0, 1] \times \{x\} \to V$ with $\mu(1, x) = x$ (lines 1453–1464). By `Definition 3.1` and `Definition 4.1`, setting $\mu(1, x) = x$ places $x \in \widetilde{X}_1 \subseteq \widetilde{X}_\alpha$ for every $\alpha \in (0, 1]$, forcing $\nu_\mu(x) = 1$. However, by `Proposition 2.1` (`Lubczonok 1990`, cited at line 1505), $\nu(x) = \min_{1 \le i \le n} \nu(e_i) = \nu(e_n) < 1$. Hence $\nu_\mu(x) = 1 \neq \nu(x)$ (in `Example 5.3`, where $\nu(e_1) = 0.8$, $\nu(e_2) = 0.4$, and $x = e_1 + e_2$, one has $\nu_\mu(x) = 1 \neq 0.4 = \nu(x)$).
  2. For $\alpha \notin \{1, \nu(e_1), \ldots, \nu(e_n)\}$, line 1473 sets $\mu(\alpha, x) = x_{f(\alpha)}$ where $f : (0, \nu(e_n)) \to (0, \nu(e_n))$ is a bijection (lines 1482–1487). For $\alpha \in [\nu(e_n), 1) \setminus \{\nu(e_1), \ldots, \nu(e_n)\}$, $\alpha$ lies outside the domain $(0, \nu(e_n))$ of $f$, and $x_{f(\alpha)}$ is self-referential unless concrete vectors in $V$ are assigned.
  3. Every fuzzy labeling induces a persistence function satisfying $\nu_\mu(0) = 1$ (`Proposition 4.3`, `FuzzyLabeling.inducedLubczonok_zero`), whereas `Definition 2.3` (`LubczonokFuzzyVectorSpace`) does not imply $\nu(0) = 1$. Accordingly, $\nu(0) = 1$ (`h0 : E 0 = 1`) is an additional normality hypothesis required for representation.
- **Lean counterexamples** (`Papers/arxiv_2607_20563/Representation.lean`):
  - `exists_counterexample_theorem52_general`: proves that for any basis $\{e_0, \ldots, e_m\}$ with $1 > \nu(e_0) > \cdots > \nu(e_m) > 0$ and any $x = \sum_{i=0}^m c_i e_i$ ($c_i \neq 0$), every fuzzy labeling $\mu$ on $\operatorname{span}\{x\}$ satisfies $\nu_\mu(x) = 1 \neq \nu(e_m) = \nu(x)$.
  - `exists_counterexample_example51_finTwo`: instantiates this discrepancy concretely on $\mathbb{R}^2$ with $\nu(e_1) = 4/5$, $\nu(e_2) = 2/5$, and $x = e_1 + e_2$.
  - `exists_counterexample_theorem52_not_normal`: exhibits a non-normal Lubczonok fuzzy vector space on $\mathbb{R}^2$ with $E(0) = 4/5 < 1$ and strictly decreasing basis grades $1 > 3/5 > 2/5 > 0$ that cannot be induced by any fuzzy labeling on any subspace $X \subseteq V$.
- **Amended formalization**: `reprLabelingOfBasis`, `reprLabelingOfBasis_inducedLubczonok`, `exists_ne_reprLabelingOfBasis_inducedLubczonok_eq`, and `infinite_reprLabelingOfBasis_inducedLubczonok_eq` (`Papers/arxiv_2607_20563/Representation.lean`, instantiated in `example51_distinct_labelings_same_lubczonok` and `example53_infinite_distinct_labelings_same_lubczonok` in `Papers/arxiv_2607_20563/ExamplesSection4And5.lean`) anchor the fuzzy labeling on the subspace $X = \{0\}$ (so $\mu(1, 0) = 0$, matching the additional normality hypothesis $\nu(0) = 1$, formalized as `h0 : E 0 = 1`), assign $\mu(\nu(e_i), 0) = e_i$, assign $0$ on $[\nu(e_m), 1) \setminus \{\nu(e_0), \ldots, \nu(e_m)\}$, and parameterize $(0, \nu(e_m))$ via an arbitrary bijection $f : (0, \nu(e_m)) \simeq (0, \nu(e_m))$, yielding $\nu_\mu = \nu$ everywhere on $V$, non-uniqueness across distinct bijections $f_1 \neq f_2$, and infinitely many (`Set.Infinite`) distinct inducing labelings.

### 3. Monotonicity Sign of $f(\alpha) = -\ln(\alpha)$ in `Example 3.5` (Section 3, line 650)

- **Source location**: `FUZZY_VECTOR.tex`, Section 3, `Example 3.5` (lines 650–664).
- **Note**: Line 650 describes the bijection $f : (0, 1] \to [0, \infty)$ defined by $f(\alpha) = -\ln(\alpha)$ as "strictly increasing". Because $\ln$ is strictly increasing on $(0, 1]$, $f(\alpha) = -\ln(\alpha)$ is strictly decreasing (`StrictAnti`): for example, $1/2 < 1$ while $f(1/2) = \ln 2 > 0 = f(1)$. Accordingly, `Theorem 3.4` (which assumes a strictly increasing reparameterization) applies with reversed parameter order ($p_1 < p_2 \iff e^{-p_2} < e^{-p_1}$), while all support and membership reconstruction formulas in `Example 3.5` hold verbatim.
- **Lean witness & companion theorem**: `example33LogEquiv_strictAnti` and `example33LogEquiv_not_strictMono` (`Papers/arxiv_2607_20563/ExamplesSection3.lean`) verify that $\alpha \mapsto -\ln(\alpha)$ is strictly antitone and not strictly monotone, and `FuzzyVector.changeLevelParameter_strictAnti` (`Papers/arxiv_2607_20563/ParametricVector.lean`) formalizes the order-reversing change-of-parameter theorem used in `example33_reparam_and_evaluations`.

### 4. Upper Endpoint $\alpha = 1$ in `Example 3.1` (Section 3, line 192)

- **Source location**: `FUZZY_VECTOR.tex`, Section 3, `Example 3.1` (lines 191–193).
- **Note**: Line 192 states that if $\alpha > \frac{1}{2}$, then $p(\beta) = 0$ for every $\beta \in [\alpha, 1]$ and hence $\widetilde{X}_\alpha = \operatorname{span}\{(1,0,0,0), (0,1,0,0), (0,0,0,1)\}$ (which has dimension $3$). While this holds for every $\alpha \in (\frac{1}{2}, 1)$, at the upper endpoint $\alpha = 1$ the tail interval $[\alpha, 1] = \{1\}$ consists only of $\beta = 1$, where $(1 - \beta)a_2 = 0$; consequently $\widetilde{X}_1 = X = \operatorname{span}\{(1,0,0,0), (0,1,0,0)\}$ has dimension $2$ rather than $3$.
- **Lean witness & amended formalization** (`Papers/arxiv_2607_20563/ExamplesSection3.lean`): `example31_tailSubspace_Ioo_half_one` assumes $\frac{1}{2} < \alpha < 1$ (`hα1 : α.1 < 1`) and proves $\widetilde{X}_\alpha = \operatorname{span}\{e_1, e_2, e_4\}$ ($\dim = 3$), while `example31_tailSubspace_one` proves $\widetilde{X}_1 = X$ ($\dim = 2 \neq 3$) and $\widetilde{X}_1 \neq \operatorname{span}\{e_1, e_2, e_4\}$.

## Source & Attribution

- **Title**: *A Parametric Theory of Vector Spaces with Applications to Fuzzy Vector Spaces*
- **Author(s)**: Bayaz Daraby, Hasan Haddadzadeh
- **Copyright**: Copyright © 2026 Bayaz Daraby, Hasan Haddadzadeh (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.20563 (`arXiv:2607.20563v1`); arXiv math.GM (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all definitions, propositions, lemmas, theorems, corollaries, worked examples, computational remarks, and the nested filtration diagram (`Figure 1`) of `arXiv:2607.20563v1` (Sections 2–5), including amended statements and compiling counterexamples for the four discrepancies documented in `## Formalization Notes`. All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero custom axioms.

## Module Map

| Paper Section / Item | Lean Module | Key Declarations |
| --- | --- | --- |
| Sec. 2: Defs 2.1–2.4; Sec. 3: Def. 3.1, Rem. 3.2; Sec. 4: Def. 4.1 | [`Defs.lean`](Papers/arxiv_2607_20563/Defs.lean) | `zadehAlphaCut`, `IsFuzzyNumber`, `fuzzyNumberLower`, `fuzzyNumberUpper`, `LubczonokFuzzyVectorSpace`, `IsSubspaceFiltration`, `IsExhaustiveSubspaceFiltration`, `FuzzyVector`, `FuzzyLabeling`, `FuzzyLabeling.dimensionProfile`, `FuzzyLabeling.inducedLubczonok` |
| Sec. 2: Prop. 2.1, fuzzy number & filtration lemmas | [`Lubczonok.lean`](Papers/arxiv_2607_20563/Lubczonok.lean) | `isFuzzyNumber_tentFuzzySet`, `IsLubczonokFuzzySubspace.apply_add_eq_min_of_ne`, `IsLubczonokFuzzySubspace.apply_sum_smul_eq_inf_support`, `isExhaustiveSubspaceFiltration_iff_iUnion_eq_univ`, `witnessLubczonokFinTwo` |
| Sec. 3: Rem. 3.1, Lem. 3.1, Prop. 3.1, Cor. 3.2, Rems. 3.3–3.5, Thm. 3.4 | [`ParametricVector.lean`](Papers/arxiv_2607_20563/ParametricVector.lean) | `FuzzyLabeling.tailSubspace_antitone`, `FuzzyVector.inducedMembership_apply_of_injective`, `FuzzyVector.injective_inducedMembership`, `FuzzyVector.eq_inducedMembership_of_zadehAlphaCut`, `FuzzyVector.inducedMembership_eq_iSup_cutIndicator`, `FuzzyVector.changeLevelParameter_strictMono`, `FuzzyVector.changeLevelParameter_strictAnti` |
| Sec. 4: Prop. 4.1 (repaired + counterexamples), Prop. 4.2, Cor. 4.1, Prop. 4.3, Thm. 4.2 | [`DimensionProfile.lean`](Papers/arxiv_2607_20563/DimensionProfile.lean) | `FuzzyLabeling.exists_finite_stratification_dimensionProfile`, `exists_counterexample_dimProfile_infinite_ambient`, `exists_counterexample_dimProfile_halfOpen_Ioc`, `FuzzyLabeling.tailSubspace_reparamOrderIso`, `FuzzyLabeling.dimensionProfile_reparamOrderIso`, `FuzzyLabeling.isJumpLevel_reparamOrderIso_iff`, `FuzzyLabeling.inducedLubczonok_smul_eq`, `FuzzyLabeling.dimensionProfile_eq_comp_of_tailSubspace_eq` |
| Sec. 5: Thm. 5.1, Thm. 5.2 (repaired + counterexamples) | [`Representation.lean`](Papers/arxiv_2607_20563/Representation.lean) | `FuzzyLabeling.isLubczonokFuzzySubspace_inducedLubczonok`, `FuzzyLabeling.canonicalInductionLubczonok`, `reprLabelingOfBasis`, `reprLabelingOfBasis_inducedLubczonok`, `exists_ne_reprLabelingOfBasis_inducedLubczonok_eq`, `infinite_reprLabelingOfBasis_inducedLubczonok_eq`, `exists_counterexample_theorem52_general`, `exists_counterexample_example51_finTwo`, `exists_counterexample_theorem52_not_normal` |
| Sec. 3: Exs. 3.1, 3.3, 3.5 | [`ExamplesSection3.lean`](Papers/arxiv_2607_20563/ExamplesSection3.lean) | `example31Labeling`, `example31_finrank_levelSubspace`, `example31_tailSubspace_Ioo_half_one`, `example31_tailSubspace_one`, `example31_tailSubspace_le_half`, `example32FuzzyVector`, `example32_zadehAlphaCut`, `example33FuzzyVector`, `example33LogEquiv_strictAnti` |
| Secs. 4–5: Ex. 4.3 & Fig. 1, Rem. 5.1, Ex. 5.3 | [`ExamplesSection4And5.lean`](Papers/arxiv_2607_20563/ExamplesSection4And5.lean) | `example41Labeling`, `example41_figure1_filtration`, `remark51Labeling`, `example51_distinct_labelings_same_lubczonok`, `example53_infinite_distinct_labelings_same_lubczonok` |
