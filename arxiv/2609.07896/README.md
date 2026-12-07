# Modularity in Planted Partition Model (`arXiv:2609.07896`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`, `module` system) formalization under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) of Mikhail Koshelev, *Modularity in planted partition model*
(`arXiv:2609.07896v1`, submitted 2026-09-07, updated 2026-09-09; journal version:
*Comput Manag Sci* 20, 34 (2023), compiled source `main.tex`). All formalization declarations live
inside `namespace Papers.arxiv_2609_07896` and are exported through
[`Papers/arxiv-2609.07896.lean`](Papers/arxiv_2609_07896/).

## Formalization Notes

Compiled source checked: `main.tex` (M. Koshelev, *Modularity in planted partition model*,
`arXiv:2609.07896v1`, deposited 2026-09-07 / updated 2026-09-09; corresponding to the journal
publication *Comput Manag Sci* 20, 34 (2023), DOI `10.1007/s10287-023-00466-y`).

### 1. Sub-logarithmic parameter sequences in Theorem 1.1 and Corollary 1.1

- **Compiled location**: `main.tex:129-142` (Theorem 1.1) and `main.tex:152-162` (Corollary 1.1).
- **Issue**: Both results state almost-sure $\liminf$ and $\limsup$ modularity bounds for a
  sequence of planted partition graphs $G(n_i, k_i, p_i, q_i)$ assuming only $n_i k_i \to \infty$
  (or $k_i \to \infty$), $p_i(n_i - 1) + q_i(n_i k_i - k_i) = \omega(\sqrt{n_i k_i})$, and
  (in Corollary 1.1) $(n_i - 2)p_i > n_i q_i$. Unlike Theorem 3.1, where the
  index $n$ is the vertex count itself so every vertex count appears at most once and exponential
  failure probabilities $\exp(-C n)$ are summable, a general sequence $(n_i, k_i)$ with
  $n_i k_i \to \infty$ can repeat small vertex counts sub-logarithmically often. On the independent
  product space $\mu = \bigotimes_{i \in \mathbb{N}} G(n_i, k_i, p_i, q_i)$, the exponential tail
  bound does not guarantee summability over $i$, and the empty graph $G_i = \bot$ can occur
  infinitely often almost surely by the second Borel–Cantelli lemma, making $\liminf_{i \to \infty}
  q^*(G_i) = 0$ almost surely even when the claimed lower bound tends to $1$.
- **Counterexample (`Papers.arxiv_2609_07896.counterexample_sublogarithmic_plantedPartition`)**:
  Set
  $$k_i = \lfloor \log_2 \lfloor \log_2 \lfloor \log_2 i \rfloor \rfloor \rfloor + 2, \quad
    n_i = (k_i + 1)^3, \quad p_i = \tfrac{1}{2}, \quad q_i = 0.$$
  In [`Counterexamples.lean`](Papers/arxiv_2609_07896/Counterexamples.lean), `counterexample_sublogarithmic_plantedPartition`
  proves under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) that this
  sequence satisfies $n_i \ge 1$, $k_i \ge 1$, $k_i \to \infty$, $n_i k_i \to \infty$,
  $D_{1,i} = \omega(\sqrt{n_i k_i})$, $(n_i - 2)p_i > n_i q_i$, and asymptotic lower bound $1$,
  yet for $E_i = \{G : G_i = \bot\}$ on `Measure.infinitePi`, eventually
  $(n_i k_i)^2 \le \log_2 i$, so $\mu(E_i) \ge 2^{-(n_i k_i)^2} \ge 1 / i$ and $\sum_i \mu(E_i) =
  \infty$; by the second Borel–Cantelli lemma (`ProbabilityTheory.measure_limsup_eq_one`),
  $\liminf_{i \to \infty} q^*(G_i) = 0$ $\mu$-almost surely, refuting
  $\forall^{\text{a.e.}} G, \; 1 \le \liminf_{i \to \infty} q^*(G_i)$.
- **Adjusted formulations (`Papers/arxiv-2609.07896/RandomModularity.lean`)**:
  1. **Summable exponential tail** (`∃ C > 0, Summable (fun i ↦ Real.exp (-C * (n i * k i : ℝ)))`):
     proved for arbitrary marginal couplings and `Measure.infinitePi` in
     `ae_liminf_limsup_graphModularity_plantedPartition`,
     `ae_liminf_limsup_graphModularity_plantedPartition_infinitePi`,
     `ae_limsup_liminf_graphModularity_plantedPartition_eq`, and
     `ae_limsup_liminf_graphModularity_plantedPartition_eq_infinitePi`.
  2. **Injective vertex counts** (`Function.Injective (fun i ↦ n i * k i)`, matching the
     single-parameter $N = n k$ convention of Section 3): proved in
     `ae_liminf_limsup_graphModularity_plantedPartition_of_injective`,
     `ae_liminf_limsup_graphModularity_plantedPartition_infinitePi_of_injective`,
     `ae_limsup_liminf_graphModularity_plantedPartition_eq_of_injective`, and
     `ae_limsup_liminf_graphModularity_plantedPartition_eq_infinitePi_of_injective`.
  3. **Convergence in probability without extra growth assumptions**: proved under the unmodified
     divergences $n_i k_i \to \infty$ and $k_i \to \infty$ in
     `tendsto_measureReal_plantedPartition_modularity_bounds` and
     `tendsto_measureReal_plantedPartition_abs_sub_sectionOne`.

### 2. Degenerate zero-degree cases in Theorem 4.2

- **Compiled location**: `main.tex:481-487` (Theorem 4.2).
- **Issue**: Theorem 4.2 assumes only positive integers $n, k \ge 1$ and $p, q \in [0, 1]$ with
  $p^2 + q^2 > 0$, and writes bounds with denominator $d = (n - 1)p + (nk - n)q$. When $n = 1$
  and $q = 0$ (with $p > 0$), or when $k = 1$ and $p = 0$ (with $q > 0$), $p^2 + q^2 > 0$ holds
  while $d = 0$.
- **Adjusted formulations (`Papers/arxiv-2609.07896/PlantedModularity.lean`)**:
  1. `modularity_plantedExpectedWeight_bounds` strengthens the cluster parameters to `2 ≤ n` and
     `2 ≤ k`, under which `p ^ 2 + q ^ 2 > 0` implies `0 < plantedExpectedDeg n k p q`
     (`plantedExpectedDeg_pos_of_sq_add_sq_pos`).
  2. `modularity_plantedExpectedWeight_bounds_of_deg_pos` and
     `modularity_plantedExpectedWeight_eq` retain `1 ≤ n` and `1 ≤ k` while explicitly assuming
     `0 < plantedExpectedDeg n k p q`.

## Source & Attribution

- **Title**: *Modularity in planted partition model*
- **Author(s)**: M. Koshelev
- **Copyright**: Copyright © 2026 M. Koshelev (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.07896 (`arXiv:2609.07896v1`, submitted 2026-09-07, updated 2026-09-09; journal version: Comput Manag Sci 20, 34 (2023), DOI: https://doi.org/10.1007/s10287-023-00466-y)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Compiled source coverage**: The formalization covers every definition, construction, lemma,
  theorem, and corollary in Sections 1–4 of `main.tex` (the source
  contains no figures).
- **Formalization note and adjusted formulations**: In `main.tex:129-142` (Theorem 1.1) and
  `main.tex:152-162` (Corollary 1.1), the divergence conditions $n_i k_i \to \infty$ and
  $k_i \to \infty$ alone permit sub-logarithmically growing sequences with empty-graph events
  occurring infinitely often almost surely; this counterexample is formalized in
  [`Counterexamples.lean`](Papers/arxiv_2609_07896/Counterexamples.lean) (`counterexample_sublogarithmic_plantedPartition`)
  and documented in `## Formalization Notes`. The repaired almost-sure theorems assume either
  `∃ C > 0, Summable (fun i : ℕ ↦ Real.exp (-C * ((n i * k i : ℕ) : ℝ)))` or
  `Function.Injective (fun i ↦ n i * k i)`, while convergence in probability holds under the
  unmodified hypotheses. Intended-domain joint non-vacuity is established by
  `exists_plantedPartition_seq_joint_hypotheses` and `exists_ndLambda_seq_joint_hypotheses`.

## Canonical Shared Carriers

- Vertex partitions: `Finpartition (Finset.univ : Finset V)` (`Mathlib.Order.Partition.Finpartition`).
- Simple graphs, degrees, and cuts: `SimpleGraph V`, `G.interedges`, `G.edgeSet`, `G.degree`
  (`Mathlib.Combinatorics.SimpleGraph.{Density,DegreeSum}`,
  `TauCeti.Combinatorics.SimpleGraph.Measurable`).
- Weighted graphs: `WeightedGraph.{IsSymmWeight,IsGraphWeight,IsRegularWeight,weightedDegree,simpleGraphWeight}`
  (`PaperLib.Combinatorics.WeightedGraph.Covering`).
- Hermitian spectra and Perron–Frobenius: `Matrix.IsHermitian.eigenvalues₀`, `Matrix.perronRoot`
  (`PaperLib.LinearAlgebra.Matrix.SymmetricPerron`).
- Inhomogeneous random graphs: `SimpleGraph.inhomogeneousRandomMeasure`
  (`PaperLib.Probability.Combinatorics.BinomialRandomGraph.Inhomogeneous`).
- Concentration, product measures, and Borel–Cantelli: `ProbabilityTheory.hasSubgaussianMGF_of_mem_Icc`,
  `MeasureTheory.Measure.infinitePi`, `ProbabilityTheory.measure_limsup_eq_one`, and
  `ProbabilityTheory.ae_eventually_notMem`.

## Module Map

| Module | Compiled Source Coverage | Key Declarations |
| --- | --- | --- |
| [`Papers/arxiv-2609.07896.lean`](Papers/arxiv_2609_07896/) | Root export umbrella | Public exports of all 11 formalization modules |
| [`Modularity.lean`](Papers/arxiv_2609_07896/Modularity.lean) | Section 1 weighted modularity (Defs 1.2–1.5) | `interWeight`, `subsetWeight`, `edgeContribution`, `degreeTax`, `partitionModularity`, `modularity`, `modularity_nonneg`, `modularity_le_one` |
| [`SimpleGraphModularity.lean`](Papers/arxiv_2609_07896/SimpleGraphModularity.lean) | Section 1 unweighted modularity and planted partition model (Def 1.1) | `subsetEdges`, `graphPartitionModularity`, `graphModularity`, `graphModularity_eq_weighted`, `plantedPartitionGen`, `plantedPartition` |
| [`RegularWeighted.lean`](Papers/arxiv_2609_07896/RegularWeighted.lean) | Section 2 ordered spectrum, `(n, d, λ)`-weighted graphs, Lemmas 2.1–2.2 | `weightMatrix`, `spectrum`, `secondEigenvalue`, `IsNDLambdaGraph`, `abs_interWeight_sub_le`, `modularity_le_div` |
| [`PartitionCoarsening.lean`](Papers/arxiv_2609_07896/PartitionCoarsening.lean) | Section 3 greedy coarsening construction (Construction 1) and part-size / squared-sum bounds | `coarsenParts`, `coarsenRemainder`, `coarsenBigParts`, `coarsenAbsorbPartition`, `sum_sq_coarsenAbsorbPartition_le` |
| [`RelativeStability.lean`](Papers/arxiv_2609_07896/RelativeStability.lean) | Section 3.3 coarsened modularity drop and relative concentration stability | `partitionModularity_coarsenAbsorbPartition_ge`, `modularity_le_graphModularity_add`, `graphModularity_le_modularity_add` |
| [`AdditiveStability.lean`](Papers/arxiv_2609_07896/AdditiveStability.lean) | Section 3.3 / 4 additive stability without spectral gap (closing `p = q` / `λ ≈ d`) | `abs_modularity_sub_graphModularity_le_of_interWeight_approx` |
| [`PlantedSpectrum.lean`](Papers/arxiv_2609_07896/PlantedSpectrum.lean) | Section 4 expected planted graph `H(n, k, p, q)` (Def 4.1) and Theorem 4.1 | `plantedExpectedDeg`, `plantedSectionOneDenom`, `plantedExpectedWeight`, `charpoly_plantedExpectedWeight`, `multiset_spectrum_plantedExpectedWeight`, `isNDLambdaGraph_plantedExpectedWeight` |
| [`PlantedModularity.lean`](Papers/arxiv_2609_07896/PlantedModularity.lean) | Section 4 canonical cluster partition, Theorem 4.2, exact `q*(H)`, Section 1 denominator comparisons | `plantedClusterPartition`, `modularity_plantedExpectedWeight_bounds`, `modularity_plantedExpectedWeight_eq`, `abs_modularity_plantedExpectedWeight_sub_sectionOne_le` |
| [`RandomGraphConcentration.lean`](Papers/arxiv_2609_07896/RandomGraphConcentration.lean) | Sections 3.1–3.2 corresponding random graph (Def 3.1), Hoeffding (Lemma 3.1), Borel–Cantelli (Lemma 3.2), Lemmas 3.3–3.5 | `correspondingRandomGraph`, `hoeffding_abs_sum_sub_integral_ge_le`, `measureReal_abs_edgeSet_ncard_sub_ge_le`, `measureReal_exists_abs_interedges_compl_sub_ge_le`, `measureReal_exists_abs_sum_degree_sub_ge_le`, `measureReal_exists_abs_interedges_sub_ge_le` |
| [`RandomModularity.lean`](Papers/arxiv_2609_07896/RandomModularity.lean) | Theorem 3.1, Theorem 1.1 (repaired + in-probability), Corollary 1.1 | `plantedPartition_eq_correspondingRandomGraph`, `ae_tendsto_abs_modularity_sub_graphModularity`, `ae_liminf_limsup_graphModularity_plantedPartition`, `tendsto_measureReal_plantedPartition_modularity_bounds`, `ae_limsup_liminf_graphModularity_plantedPartition_eq`, `tendsto_measureReal_plantedPartition_abs_sub_sectionOne` |
| [`Counterexamples.lean`](Papers/arxiv_2609_07896/Counterexamples.lean) | Sub-logarithmic Borel–Cantelli II counterexample and joint intended-domain non-vacuity witnesses | `counterexample_sublogarithmic_plantedPartition`, `exists_plantedPartition_seq_joint_hypotheses`, `isNDLambdaGraph_scaledCompleteWeight`, `exists_ndLambda_seq_joint_hypotheses` |
