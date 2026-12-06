module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Dick Maryopi, "Lossless Address Coding for
Quantum Networks", arXiv:2607.23510 (v1), https://arxiv.org/abs/2607.23510. Original paper
copyright (c) 2026 Dick Maryopi, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md.
-/

public import Papers.arxiv_2607_23510.HierarchicalCoding
public import Papers.arxiv_2607_23510.NetworkModel
public import Papers.arxiv_2607_23510.QuantumMessageSpace

import PaperLib.LinearAlgebra.QuantumInformation.Basic

/-!
# Numerical Example of Hierarchical Quantum Address Coding (`arXiv:2607.23510`, Section VI)

This module formalizes the 13-node, 3-cluster hierarchical quantum network benchmark example,
including Table I and Table II, from Section VI of Dick Maryopi,
*Lossless Address Coding for Quantum Networks* (`arXiv:2607.23510v1`).

## Main declarations

- `Papers.arxiv_2607_23510.espClusterProb`, `Papers.arxiv_2607_23510.clusterOneCondProb`,
  `Papers.arxiv_2607_23510.clusterTwoCondProb`, `Papers.arxiv_2607_23510.tableOneNodeProb`:
  tier-2 ESP cluster probabilities $(1/2, 3/10, 1/5)$, intra-cluster conditional probabilities for
  Cluster 1 (7 nodes) and Cluster 2 (5 nodes), and the global 13-node probability distribution of
  Table I together with positivity, normalization, and cluster-factorization theorems
  (`tableOneNodeProb_clusterOne`, `tableOneNodeProb_clusterTwo`, `tableOneNodeProb_clusterThree`,
  `sum_tableOneNodeProb_clusterFinset`).
- `Papers.arxiv_2607_23510.espState`, `Papers.arxiv_2607_23510.espVisibleSource`,
  `Papers.arxiv_2607_23510.espSourceDensity`, `Papers.arxiv_2607_23510.espEigenval₁`,
  `Papers.arxiv_2607_23510.espEigenval₂`, `Papers.arxiv_2607_23510.espEigenvec`,
  `Papers.arxiv_2607_23510.espPrefixEncoder`, `Papers.arxiv_2607_23510.espClusterPrefix`:
  tier-2 ESP quantum message states, exact $2 \times 2$ source density operator
  $\rho_{\mathrm{e}} = \begin{bmatrix} 3/5 & 1/10 \\ 1/10 & 2/5 \end{bmatrix}$, exact eigenvalues
  $\lambda_{1,2} = \frac{1}{2} \pm \frac{\sqrt{2}}{10}$ and orthonormal eigenvectors
  $\{|\omega_1\rangle, |\omega_2\rangle\}$, prefix encoding isometry
  $K = |0\rangle\langle\omega_1| + |1\rangle\langle\omega_2|$ with $\epsilon_{\mathrm{iso}}(K) = 0$,
  and encoded cluster prefix states $|\kappa_j\rangle = K|v_{\mathrm{e}, j}\rangle$ satisfying
  $\langle \kappa_1, \kappa_2 \rangle_{\mathbb{C}} = 0$.
- `Papers.arxiv_2607_23510.clusterOneState`, `Papers.arxiv_2607_23510.clusterOneVisibleSource`,
  `Papers.arxiv_2607_23510.clusterOneSourceDensity`, `Papers.arxiv_2607_23510.clusterOneEigenval`,
  `Papers.arxiv_2607_23510.clusterOneEigenval_antitone`,
  `Papers.arxiv_2607_23510.clusterOneEigenBasis`,
  `Papers.arxiv_2607_23510.clusterOneSuffixEncoder`:
  Cluster 1 node states in $\mathbb{C}^4$, exact $4 \times 4$ source density matrix $\rho_1$ with
  diagonal $(33/100, 22/100, 20/100, 25/100)$ and off-diagonal entries $3/100$ and $8/100$,
  descending-ordered eigenvalues `clusterOneEigenval` and orthonormal eigenbasis $\Phi_1$, and
  isometric Huffman suffix encoder $S_1$.
- `Papers.arxiv_2607_23510.clusterTwoState`, `Papers.arxiv_2607_23510.clusterTwoVisibleSource`,
  `Papers.arxiv_2607_23510.clusterTwoSourceDensity`, `Papers.arxiv_2607_23510.clusterTwoEigenval`,
  `Papers.arxiv_2607_23510.clusterTwoEigenvec`, `Papers.arxiv_2607_23510.huffmanFourCode`,
  `Papers.arxiv_2607_23510.clusterTwoSuffixEncoder`:
  Cluster 2 node states in $\mathbb{C}^4$, exact $4 \times 4$ source density matrix $\rho_2$,
  exact spectral decomposition with descending eigenvalues $(11/30, 4/15, 1/5, 1/6)$ and
  orthonormal eigenvector matrix $\Phi_2$, 4-symbol prefix-free Huffman code
  $(|1\rangle, |01\rangle, |000\rangle, |001\rangle)$ in `BoundedFockSpace 3`, and isometric suffix
  encoder $S_2$. (See `Papers.arxiv_2607_23510.ZefNumericalExample` for the ZEF fixed-length
  register instantiation in $\mathbb{C}^8$ and $\mathbb{C}^{16}$ matching Table II.)
- `Papers.arxiv_2607_23510.clusterOneHierarchicalEncoder`,
  `Papers.arxiv_2607_23510.clusterTwoHierarchicalEncoder`,
  `Papers.arxiv_2607_23510.twoClusterCombinedEncoder`,
  `Papers.arxiv_2607_23510.recoveryFidelity_clusterOneState`,
  `Papers.arxiv_2607_23510.recoveryFidelity_clusterTwoState`,
  `Papers.arxiv_2607_23510.recoveryFidelity_clusterThreeEsp`,
  `Papers.arxiv_2607_23510.inner_clusterOneHierarchicalEncoder_clusterTwoHierarchicalEncoder`,
  `Papers.arxiv_2607_23510.isometryError_twoClusterCombinedEncoder`:
  hierarchical cluster encoders $\widehat{C}_1, \widehat{C}_2$ and combined encoder $\widehat{C}$,
  exact unit recovery fidelity $F(v) = 1$ for every node in Table I, cross-cluster codeword
  orthogonality (even for identical source states across clusters), and exact zero isometry error
  for every encoder in Table II.

## Source correspondence

In `mainDoc.tex`:
- Section VI, lines 975–982 and Table I (lines 1022–1047):
  `espClusterProb`, `espClusterProb_pos`, `sum_espClusterProb_eq_one`, `clusterOneCondProb`,
  `clusterOneCondProb_pos`, `sum_clusterOneCondProb_eq_one`, `clusterTwoCondProb`,
  `clusterTwoCondProb_pos`, `sum_clusterTwoCondProb_eq_one`, `tableOneNodeProb`,
  `tableOneNodeProb_pos`, `sum_tableOneNodeProb_eq_one`, `tableOneNodeProb_clusterOne`,
  `tableOneNodeProb_clusterTwo`, `tableOneNodeProb_clusterThree`,
  `sum_tableOneNodeProb_clusterFinset`.
- Section VI "Prefix stage", lines 983–1020:
  `espState`, `isNormalizedState_espState`, `espVisibleSource`, `espSourceDensity`,
  `isDensityOperator_espSourceDensity`, `espSourceDensity_apply_zero`, `espSourceDensity_apply_one`,
  `espSourceDensity_entry_zero_zero`, `espSourceDensity_entry_zero_one`,
  `espSourceDensity_entry_one_zero`, `espSourceDensity_entry_one_one`, `espEigenval₁`,
  `espEigenval₂`, `espEigenval₁_add_espEigenval₂`, `espEigenval₂_pos`,
  `espEigenval₂_lt_espEigenval₁`, `espEigenvec`, `espSourceDensity_espEigenvec_zero`,
  `espSourceDensity_espEigenvec_one`, `orthonormal_espEigenvec`,
  `canonicalEigenProb_espSourceDensity_zero`, `canonicalEigenProb_espSourceDensity_one`,
  `espPrefixEncoder`, `adjoint_comp_espPrefixEncoder`, `isometryError_espPrefixEncoder`,
  `espClusterPrefix`, `isNormalizedState_espClusterPrefix`, `inner_espClusterPrefix_zero_one`.
- Section VI "Suffix stage (cluster 1)", lines 1050–1092:
  `clusterOneState`, `isNormalizedState_clusterOneState`, `clusterOneVisibleSource`,
  `clusterOneSourceDensity`, `isDensityOperator_clusterOneSourceDensity`,
  `clusterOneDensityMatrix`, `clusterOneSourceDensity_apply`, `clusterOneSourceDensity_entry`,
  `clusterOneEigenval`, `clusterOneEigenval_antitone`,
  `clusterOneSourceDensity_clusterOneEigenBasis`, `canonicalEigenProb_clusterOneSourceDensity`,
  `clusterOneEigenval_nonneg`, `three_twentyfifths_le_clusterOneEigenval`, `clusterOneEigenval_pos`,
  `sum_clusterOneEigenval_eq_one`, `clusterOneEigenBasis`, `clusterOneSuffixEncoder`,
  `adjoint_comp_clusterOneSuffixEncoder`, `isometryError_clusterOneSuffixEncoder`.
- Section VI "Suffix stage (cluster 2)", lines 1093–1123:
  `clusterTwoState`, `isNormalizedState_clusterTwoState`, `clusterTwoVisibleSource`,
  `clusterTwoSourceDensity`, `isDensityOperator_clusterTwoSourceDensity`,
  `clusterTwoDensityMatrix`, `clusterTwoSourceDensity_apply`, `clusterTwoSourceDensity_entry`,
  `clusterTwoEigenval`, `clusterTwoEigenval_pos`, `sum_clusterTwoEigenval_eq_one`,
  `clusterTwoEigenval_antitone`, `clusterTwoEigenvec`,
  `clusterTwoSourceDensity_clusterTwoEigenvec`, `orthonormal_clusterTwoEigenvec`,
  `canonicalEigenProb_clusterTwoSourceDensity`, `huffmanFourCode`,
  `isPrefixFreeCode_huffmanFourCode`, `huffmanFourCode_length_monotone`,
  `huffmanFourCode_kraft_sum`, `orthonormal_fockKet_huffmanFourCode`,
  `clusterTwoSuffixEncoder`, `adjoint_comp_clusterTwoSuffixEncoder`,
  `isometryError_clusterTwoSuffixEncoder`.
- Section VI "Hierarchical encoding" and "Decoding and Evaluation", lines 1124–1165, Table I and
  Table II:
  `clusterOneHierarchicalEncoder`, `clusterTwoHierarchicalEncoder`, `twoClusterPrefix`,
  `orthonormal_twoClusterPrefix`, `twoClusterSuffix`, `twoClusterCombinedEncoder`,
  `twoClusterDirectSumEncoder`, `recoveryFidelity_clusterOneState`,
  `recoveryFidelity_clusterTwoState`, `recoveryFidelity_clusterThreeEsp`,
  `inner_localClusterEncoder_espClusterPrefix_zero_one`,
  `inner_clusterOneHierarchicalEncoder_clusterTwoHierarchicalEncoder`,
  `inner_clusterOneHierarchicalEncoder_clusterTwoHierarchicalEncoder_self`,
  `clusterOneHierarchicalEncoder_ne_clusterTwoHierarchicalEncoder`,
  `isometryError_clusterOneHierarchicalEncoder`, `isometryError_clusterTwoHierarchicalEncoder`,
  `isometryError_twoClusterCombinedEncoder`, `isometryError_twoClusterDirectSumEncoder`.
-/

public section

noncomputable section

open scoped BigOperators ComplexConjugate InnerProductSpace

namespace Papers.arxiv_2607_23510

open QuantumInformation

/-! ### 1. 13-Node and Cluster Probability Distributions (Table I) -/

section ProbabilityDistributions

/-- Tier-2 ESP cluster probability distribution $p(v_{\mathrm{e}, j})$ for the 3 clusters in
Section VI: $(0.5, 0.3, 0.2) = (1/2, 3/10, 1/5)$. -/
@[expose, nolint defsWithUnderscore] def espClusterProb : Fin 3 → ℝ
  | 0 => 1 / 2
  | 1 => 3 / 10
  | 2 => 1 / 5

@[simp, grind =] lemma espClusterProb_zero : espClusterProb 0 = 1 / 2 := rfl
@[simp, grind =] lemma espClusterProb_one : espClusterProb 1 = 3 / 10 := rfl
@[simp, grind =] lemma espClusterProb_two : espClusterProb 2 = 1 / 5 := rfl

/-- Every ESP cluster probability is strictly positive. -/
theorem espClusterProb_pos (j : Fin 3) : 0 < espClusterProb j := by
  fin_cases j <;> norm_num [espClusterProb]

/-- Every ESP cluster probability is nonnegative. -/
theorem espClusterProb_nonneg (j : Fin 3) : 0 ≤ espClusterProb j :=
  le_of_lt (espClusterProb_pos j)

/-- The ESP cluster probabilities sum to $1$: $1/2 + 3/10 + 1/5 = 1$. -/
@[simp, grind =]
theorem sum_espClusterProb_eq_one : ∑ j : Fin 3, espClusterProb j = 1 := by
  rw [Fin.sum_univ_three]
  norm_num

/-- Conditional node probability distribution $p(v_{i, 1} \mid v_{\mathrm{e}, 1})$ within Cluster 1
(7 nodes: 1 ESP and 6 user nodes) from Table I:
$(0.30, 0.14, 0.12, 0.12, 0.10, 0.10, 0.12) = (3/10, 7/50, 3/25, 3/25, 1/10, 1/10, 3/25)$. -/
@[expose, nolint defsWithUnderscore] def clusterOneCondProb : Fin 7 → ℝ
  | 0 => 3 / 10
  | 1 => 7 / 50
  | 2 => 3 / 25
  | 3 => 3 / 25
  | 4 => 1 / 10
  | 5 => 1 / 10
  | 6 => 3 / 25

@[simp, grind =] lemma clusterOneCondProb_zero : clusterOneCondProb 0 = 3 / 10 := rfl
@[simp, grind =] lemma clusterOneCondProb_one : clusterOneCondProb 1 = 7 / 50 := rfl
@[simp, grind =] lemma clusterOneCondProb_two : clusterOneCondProb 2 = 3 / 25 := rfl
@[simp, grind =] lemma clusterOneCondProb_three : clusterOneCondProb 3 = 3 / 25 := rfl
@[simp, grind =] lemma clusterOneCondProb_four : clusterOneCondProb 4 = 1 / 10 := rfl
@[simp, grind =] lemma clusterOneCondProb_five : clusterOneCondProb 5 = 1 / 10 := rfl
@[simp, grind =] lemma clusterOneCondProb_six : clusterOneCondProb 6 = 3 / 25 := rfl

/-- Every Cluster 1 conditional probability is strictly positive. -/
theorem clusterOneCondProb_pos (i : Fin 7) : 0 < clusterOneCondProb i := by
  fin_cases i <;> norm_num [clusterOneCondProb]

/-- Every Cluster 1 conditional probability is nonnegative. -/
theorem clusterOneCondProb_nonneg (i : Fin 7) : 0 ≤ clusterOneCondProb i :=
  le_of_lt (clusterOneCondProb_pos i)

/-- The Cluster 1 conditional probabilities sum to $1$. -/
@[simp, grind =]
theorem sum_clusterOneCondProb_eq_one : ∑ i : Fin 7, clusterOneCondProb i = 1 := by
  simp only [Fin.sum_univ_seven]
  norm_num

/-- Conditional node probability distribution $p(v_{i, 2} \mid v_{\mathrm{e}, 2})$ within Cluster 2
(5 nodes: 1 ESP and 4 user nodes) from Table I:
$(4/15, 1/5, 1/6, 1/5, 1/6) \approx (0.267, 0.2, 0.167, 0.2, 0.167)$. -/
@[expose, nolint defsWithUnderscore] def clusterTwoCondProb : Fin 5 → ℝ
  | 0 => 4 / 15
  | 1 => 1 / 5
  | 2 => 1 / 6
  | 3 => 1 / 5
  | 4 => 1 / 6

@[simp, grind =] lemma clusterTwoCondProb_zero : clusterTwoCondProb 0 = 4 / 15 := rfl
@[simp, grind =] lemma clusterTwoCondProb_one : clusterTwoCondProb 1 = 1 / 5 := rfl
@[simp, grind =] lemma clusterTwoCondProb_two : clusterTwoCondProb 2 = 1 / 6 := rfl
@[simp, grind =] lemma clusterTwoCondProb_three : clusterTwoCondProb 3 = 1 / 5 := rfl
@[simp, grind =] lemma clusterTwoCondProb_four : clusterTwoCondProb 4 = 1 / 6 := rfl

/-- Every Cluster 2 conditional probability is strictly positive. -/
theorem clusterTwoCondProb_pos (i : Fin 5) : 0 < clusterTwoCondProb i := by
  fin_cases i <;> norm_num [clusterTwoCondProb]

/-- Every Cluster 2 conditional probability is nonnegative. -/
theorem clusterTwoCondProb_nonneg (i : Fin 5) : 0 ≤ clusterTwoCondProb i :=
  le_of_lt (clusterTwoCondProb_pos i)

/-- The Cluster 2 conditional probabilities sum to $1$. -/
@[simp, grind =]
theorem sum_clusterTwoCondProb_eq_one : ∑ i : Fin 5, clusterTwoCondProb i = 1 := by
  simp only [Fin.sum_univ_five]
  norm_num

/-- Global 13-node appearance probability distribution $p(v)$ from Table I:
- Cluster 1 (nodes `0..6`): $(0.15, 0.07, 0.06, 0.06, 0.05, 0.05, 0.06)$;
- Cluster 2 (nodes `7..11`): $(0.08, 0.06, 0.05, 0.06, 0.05)$;
- Cluster 3 (node `12`): $0.20$. -/
@[expose, nolint defsWithUnderscore] def tableOneNodeProb : Fin 13 → ℝ
  | 0 => 3 / 20
  | 1 => 7 / 100
  | 2 => 3 / 50
  | 3 => 3 / 50
  | 4 => 1 / 20
  | 5 => 1 / 20
  | 6 => 3 / 50
  | 7 => 2 / 25
  | 8 => 3 / 50
  | 9 => 1 / 20
  | 10 => 3 / 50
  | 11 => 1 / 20
  | 12 => 1 / 5

/-- Every node in Table I has strictly positive appearance probability $p(v) > 0$. -/
theorem tableOneNodeProb_pos (v : Fin 13) : 0 < tableOneNodeProb v := by
  fin_cases v <;> norm_num [tableOneNodeProb]

/-- Every node in Table I has nonnegative appearance probability $p(v) \ge 0$. -/
theorem tableOneNodeProb_nonneg (v : Fin 13) : 0 ≤ tableOneNodeProb v :=
  le_of_lt (tableOneNodeProb_pos v)

/-- The 13 node probabilities in Table I sum to $1$. -/
@[simp, grind =]
theorem sum_tableOneNodeProb_eq_one : ∑ v : Fin 13, tableOneNodeProb v = 1 := by
  simp only [Fin.sum_univ_succ]
  norm_num [tableOneNodeProb]

/-- Cluster 1 probability factorization: $p(v_{i, 1}) = p(v_{\mathrm{e}, 1})\,p(v_{i, 1} \mid 1)$
for all $i \in \mathrm{Fin}\,7$. -/
theorem tableOneNodeProb_clusterOne (i : Fin 7) :
    tableOneNodeProb ⟨i.1, by omega⟩ = espClusterProb 0 * clusterOneCondProb i := by
  fin_cases i <;> norm_num [tableOneNodeProb, espClusterProb, clusterOneCondProb]

/-- Cluster 2 probability factorization: $p(v_{i, 2}) = p(v_{\mathrm{e}, 2})\,p(v_{i, 2} \mid 2)$
for all $i \in \mathrm{Fin}\,5$. -/
theorem tableOneNodeProb_clusterTwo (i : Fin 5) :
    tableOneNodeProb ⟨i.1 + 7, by omega⟩ = espClusterProb 1 * clusterTwoCondProb i := by
  fin_cases i <;> norm_num [tableOneNodeProb, espClusterProb, clusterTwoCondProb]

/-- Cluster 3 probability factorization: $p(v_{1, 3}) = p(v_{\mathrm{e}, 3})$. -/
theorem tableOneNodeProb_clusterThree :
    tableOneNodeProb 12 = espClusterProb 2 :=
  rfl

/-- For each cluster $j \in \mathrm{Fin}\,3$ of `figOneNetwork`, the sum of `tableOneNodeProb` over
the cluster nodes `figOneNetwork.clusterFinset j` equals the ESP cluster probability
`espClusterProb j`. -/
theorem sum_tableOneNodeProb_clusterFinset (j : Fin 3) :
    ∑ v ∈ figOneNetwork.clusterFinset j, tableOneNodeProb v = espClusterProb j := by
  fin_cases j
  · change ∑ v ∈ figOneNetwork.clusterFinset 0, tableOneNodeProb v = espClusterProb 0
    have h0 : figOneNetwork.clusterFinset 0 = {0, 1, 2, 3, 4, 5, 6} := by decide
    rw [h0]
    norm_num [tableOneNodeProb, espClusterProb]
  · change ∑ v ∈ figOneNetwork.clusterFinset 1, tableOneNodeProb v = espClusterProb 1
    have h1 : figOneNetwork.clusterFinset 1 = {7, 8, 9, 10, 11} := by decide
    rw [h1]
    norm_num [tableOneNodeProb, espClusterProb]
  · change ∑ v ∈ figOneNetwork.clusterFinset 2, tableOneNodeProb v = espClusterProb 2
    have h2 : figOneNetwork.clusterFinset 2 = {12} := by decide
    rw [h2]
    norm_num [tableOneNodeProb, espClusterProb]

end ProbabilityDistributions

/-! ### 2. Prefix Stage: ESP Source Matrix, Spectral Decomposition, and Prefix Isometry $K$ -/

section PrefixStage

private lemma csqrt_two_mul_self :
    ((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) = 2 := by
  exact_mod_cast Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)

private lemma inv_csqrt_two_mul_self :
    ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = (2 : ℂ)⁻¹ := by
  rw [← mul_inv, csqrt_two_mul_self]

private lemma abs_sqrt_two : |Real.sqrt 2| = Real.sqrt 2 :=
  abs_of_pos (Real.sqrt_pos.mpr (by norm_num))

private lemma csqrt_two_sq : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
  exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)

private lemma inner_basisCodeIsometry_of_sum_inner {ι V_H A_H : Type*} [Fintype ι]
    [NormedAddCommGroup V_H] [InnerProductSpace ℂ V_H]
    [NormedAddCommGroup A_H] [InnerProductSpace ℂ A_H]
    {ω : ι → V_H} {c : ι → A_H} (hc : Orthonormal ℂ c)
    (hparseval : ∀ u v : V_H, ∑ k : ι, ⟪u, ω k⟫_ℂ * ⟪ω k, v⟫_ℂ = ⟪u, v⟫_ℂ)
    (u v : V_H) :
    ⟪basisCodeIsometry ω c u, basisCodeIsometry ω c v⟫_ℂ = ⟪u, v⟫_ℂ := by
  classical
  rw [basisCodeIsometry_apply, basisCodeIsometry_apply, sum_inner]
  simp_rw [inner_sum, inner_smul_left, inner_smul_right]
  have hsum :
      (∑ k : ι, ∑ m : ι, conj ⟪ω k, u⟫_ℂ * (⟪ω m, v⟫_ℂ * ⟪c k, c m⟫_ℂ)) =
        ∑ k : ι, ⟪u, ω k⟫_ℂ * ⟪ω k, v⟫_ℂ := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.sum_eq_single k]
    · rw [inner_self_eq_norm_sq_to_K, hc.1 k, inner_conj_symm]; simp
    · intro m _ hmk; rw [hc.2 (Ne.symm hmk), mul_zero, mul_zero]
    · intro hk; exact False.elim (hk (Finset.mem_univ k))
  rw [hsum, hparseval u v]

private lemma adjoint_comp_basisCodeIsometry_of_sum_inner {ι V_H A_H : Type*} [Fintype ι]
    [NormedAddCommGroup V_H] [InnerProductSpace ℂ V_H] [FiniteDimensional ℂ V_H]
    [NormedAddCommGroup A_H] [InnerProductSpace ℂ A_H] [FiniteDimensional ℂ A_H]
    {ω : ι → V_H} {c : ι → A_H} (hc : Orthonormal ℂ c)
    (hparseval : ∀ u v : V_H, ∑ k : ι, ⟪u, ω k⟫_ℂ * ⟪ω k, v⟫_ℂ = ⟪u, v⟫_ℂ) :
    (basisCodeIsometry ω c).adjoint ∘ₗ basisCodeIsometry ω c = LinearMap.id := by
  refine LinearMap.ext fun v ↦ ext_inner_left ℂ fun u ↦ ?_
  rw [LinearMap.comp_apply, LinearMap.adjoint_inner_right,
    inner_basisCodeIsometry_of_sum_inner hc hparseval, LinearMap.id_apply]

/-- Pure quantum states $|v_{\mathrm{e}, j}\rangle \in \mathbb{C}^2$ prepared for the three tier-2
ESP nodes:
- $|v_{\mathrm{e}, 1}\rangle = |0\rangle = (1, 0)$,
- $|v_{\mathrm{e}, 2}\rangle = |1\rangle = (0, 1)$,
- $|v_{\mathrm{e}, 3}\rangle = \frac{1}{\sqrt{2}}(|0\rangle + |1\rangle)$. -/
@[expose, nolint defsWithUnderscore] def espState : Fin 3 → EuclideanSpace ℂ (Fin 2)
  | 0 => WithLp.toLp 2 fun i ↦ if i = 0 then 1 else 0
  | 1 => WithLp.toLp 2 fun i ↦ if i = 0 then 0 else 1
  | 2 => WithLp.toLp 2 fun _ ↦ ((Real.sqrt 2 : ℝ) : ℂ)⁻¹

@[simp, grind =] lemma espState_zero_zero : (espState 0).ofLp 0 = 1 := rfl
@[simp, grind =] lemma espState_zero_one : (espState 0).ofLp 1 = 0 := rfl
@[simp, grind =] lemma espState_one_zero : (espState 1).ofLp 0 = 0 := rfl
@[simp, grind =] lemma espState_one_one : (espState 1).ofLp 1 = 1 := rfl
@[simp, grind =] lemma espState_two_apply (i : Fin 2) :
    (espState 2).ofLp i = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ := rfl

/-- Each of the three ESP states $|v_{\mathrm{e}, j}\rangle$ is a normalized quantum state. -/
theorem isNormalizedState_espState (j : Fin 3) : IsNormalizedState (espState j) := by
  rw [isNormalizedState_iff_inner_self_eq_one (𝕜 := ℂ), PiLp.inner_apply, Fin.sum_univ_two]
  fin_cases j
  · simp
  · simp
  · simp [abs_sqrt_two, csqrt_two_sq]
    norm_num

/-- Visible quantum source ensemble $\{p(v_{\mathrm{e}, j}), |v_{\mathrm{e}, j}\rangle\}_{j=1}^3$
for the tier-2 ESP layer. -/
def espVisibleSource : VisibleQuantumSource (Fin 3) (EuclideanSpace ℂ (Fin 2)) where
  prob := espClusterProb
  prob_pos := espClusterProb_pos
  sum_prob := sum_espClusterProb_eq_one
  message := espState
  message_normalized := isNormalizedState_espState

/-- Local tier-2 ESP source density operator
$\rho_{\mathrm{e}} = \sum_{j=1}^3 p(v_{\mathrm{e}, j}) |v_{\mathrm{e}, j}\rangle\langle
v_{\mathrm{e}, j}|$. -/
@[expose] def espSourceDensity : EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2) :=
  sourceEnsembleDensity espClusterProb espState

/-- Definitional expansion of `espSourceDensity`. -/
lemma espSourceDensity_def :
    espSourceDensity = sourceEnsembleDensity espClusterProb espState := rfl

/-- The local ESP source operator $\rho_{\mathrm{e}}$ is a valid quantum density operator
(positive semidefinite with unit trace). -/
theorem isDensityOperator_espSourceDensity : IsDensityOperator espSourceDensity :=
  isDensityOperator_sourceEnsembleDensity espClusterProb_nonneg sum_espClusterProb_eq_one
    isNormalizedState_espState

/-- First coordinate action of $\rho_{\mathrm{e}} = \begin{bmatrix} 3/5 & 1/10 \\ 1/10 & 2/5
\end{bmatrix}$ on any vector $x \in \mathbb{C}^2$. -/
@[simp, grind =]
theorem espSourceDensity_apply_zero (x : EuclideanSpace ℂ (Fin 2)) :
    (espSourceDensity x).ofLp 0 = (3 / 5 : ℂ) * x.ofLp 0 + (1 / 10 : ℂ) * x.ofLp 1 := by
  rw [espSourceDensity_def, sourceEnsembleDensity_apply]
  simp only [Fin.sum_univ_three, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.inner_apply,
    Fin.sum_univ_two, RCLike.inner_apply, espClusterProb_zero, espClusterProb_one,
    espClusterProb_two, espState_zero_zero, espState_zero_one, espState_one_zero,
    espState_one_one, espState_two_apply, map_one, map_zero, map_inv₀, Complex.conj_ofReal]
  push_cast
  linear_combination (norm := ring)
    (1 / 5 : ℂ) * (x.ofLp 0 + x.ofLp 1) * inv_csqrt_two_mul_self

/-- Second coordinate action of $\rho_{\mathrm{e}} = \begin{bmatrix} 3/5 & 1/10 \\ 1/10 & 2/5
\end{bmatrix}$ on any vector $x \in \mathbb{C}^2$. -/
@[simp, grind =]
theorem espSourceDensity_apply_one (x : EuclideanSpace ℂ (Fin 2)) :
    (espSourceDensity x).ofLp 1 = (1 / 10 : ℂ) * x.ofLp 0 + (2 / 5 : ℂ) * x.ofLp 1 := by
  rw [espSourceDensity_def, sourceEnsembleDensity_apply]
  simp only [Fin.sum_univ_three, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.inner_apply,
    Fin.sum_univ_two, RCLike.inner_apply, espClusterProb_zero, espClusterProb_one,
    espClusterProb_two, espState_zero_zero, espState_zero_one, espState_one_zero,
    espState_one_one, espState_two_apply, map_one, map_zero, map_inv₀, Complex.conj_ofReal]
  push_cast
  linear_combination (norm := ring)
    (1 / 5 : ℂ) * (x.ofLp 0 + x.ofLp 1) * inv_csqrt_two_mul_self

/-- Exact $(0, 0)$ matrix entry of $\rho_{\mathrm{e}}$: $(\rho_{\mathrm{e}})_{0,0} = 3/5 = 0.6$. -/
theorem espSourceDensity_entry_zero_zero :
    (espSourceDensity (EuclideanSpace.single 0 1)).ofLp 0 = 3 / 5 := by
  simp

/-- Exact $(0, 1)$ matrix entry of $\rho_{\mathrm{e}}$: $(\rho_{\mathrm{e}})_{0,1} = 1/10 = 0.1$. -/
theorem espSourceDensity_entry_zero_one :
    (espSourceDensity (EuclideanSpace.single 1 1)).ofLp 0 = 1 / 10 := by
  simp

/-- Exact $(1, 0)$ matrix entry of $\rho_{\mathrm{e}}$: $(\rho_{\mathrm{e}})_{1,0} = 1/10 = 0.1$. -/
theorem espSourceDensity_entry_one_zero :
    (espSourceDensity (EuclideanSpace.single 0 1)).ofLp 1 = 1 / 10 := by
  simp

/-- Exact $(1, 1)$ matrix entry of $\rho_{\mathrm{e}}$: $(\rho_{\mathrm{e}})_{1,1} = 2/5 = 0.4$. -/
theorem espSourceDensity_entry_one_one :
    (espSourceDensity (EuclideanSpace.single 1 1)).ofLp 1 = 2 / 5 := by
  simp

/-- Larger exact eigenvalue $\lambda_1 = \frac{1}{2} + \frac{\sqrt{2}}{10} \approx 0.6414$ of the
ESP source density matrix $\rho_{\mathrm{e}}$. -/
@[expose, nolint defsWithUnderscore] def espEigenval₁ : ℝ := 1 / 2 + Real.sqrt 2 / 10

/-- Smaller exact eigenvalue $\lambda_2 = \frac{1}{2} - \frac{\sqrt{2}}{10} \approx 0.3586$ of the
ESP source density matrix $\rho_{\mathrm{e}}$. -/
@[expose, nolint defsWithUnderscore] def espEigenval₂ : ℝ := 1 / 2 - Real.sqrt 2 / 10

/-- The two eigenvalues of $\rho_{\mathrm{e}}$ sum to $1$: $\lambda_1 + \lambda_2 = 1$. -/
@[simp, grind =]
theorem espEigenval₁_add_espEigenval₂ : espEigenval₁ + espEigenval₂ = 1 := by
  unfold espEigenval₁ espEigenval₂
  ring

/-- The smaller eigenvalue $\lambda_2 = \frac{1}{2} - \frac{\sqrt{2}}{10}$ is strictly positive. -/
theorem espEigenval₂_pos : 0 < espEigenval₂ := by
  unfold espEigenval₂
  have hlt : Real.sqrt 2 < 5 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 5)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  linarith

/-- Strict ordering of the ESP source eigenvalues: $\lambda_2 < \lambda_1$. -/
theorem espEigenval₂_lt_espEigenval₁ : espEigenval₂ < espEigenval₁ := by
  unfold espEigenval₁ espEigenval₂
  have hpos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  linarith

/-- The larger eigenvalue $\lambda_1 = \frac{1}{2} + \frac{\sqrt{2}}{10}$ is strictly positive. -/
theorem espEigenval₁_pos : 0 < espEigenval₁ :=
  espEigenval₂_pos.trans espEigenval₂_lt_espEigenval₁

/-- Normalization denominator $\sqrt{4 + 2\sqrt{2}}$ for the exact eigenvectors of
$\rho_{\mathrm{e}}$. -/
@[expose] def espEigenNorm : ℝ := Real.sqrt (4 + 2 * Real.sqrt 2)

private lemma four_add_two_sqrt_two_pos : 0 < 4 + 2 * Real.sqrt 2 := by
  positivity

private lemma espEigenNorm_pos : 0 < espEigenNorm :=
  Real.sqrt_pos.mpr four_add_two_sqrt_two_pos

private lemma espEigenNorm_ne_zero : (espEigenNorm : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (ne_of_gt espEigenNorm_pos)

private lemma espEigenNorm_sq :
    (espEigenNorm : ℂ) * (espEigenNorm : ℂ) = 4 + 2 * ((Real.sqrt 2 : ℝ) : ℂ) := by
  unfold espEigenNorm
  exact_mod_cast Real.mul_self_sqrt (le_of_lt four_add_two_sqrt_two_pos)

private lemma one_add_csqrt_two_sq_add_one :
    (1 + ((Real.sqrt 2 : ℝ) : ℂ)) * (1 + ((Real.sqrt 2 : ℝ) : ℂ)) + 1 =
      (espEigenNorm : ℂ) * (espEigenNorm : ℂ) := by
  rw [espEigenNorm_sq]
  calc
    (1 + ((Real.sqrt 2 : ℝ) : ℂ)) * (1 + ((Real.sqrt 2 : ℝ) : ℂ)) + 1
      = 2 + 2 * ((Real.sqrt 2 : ℝ) : ℂ) +
          ((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) := by ring
    _ = 4 + 2 * ((Real.sqrt 2 : ℝ) : ℂ) := by rw [csqrt_two_mul_self]; ring

/-- Exact normalized eigenvectors $|\omega_1\rangle, |\omega_2\rangle \in \mathbb{C}^2$ of
$\rho_{\mathrm{e}}$:
- $|\omega_1\rangle = \frac{1}{\sqrt{4 + 2\sqrt{2}}}\begin{bmatrix} 1 + \sqrt{2} \\ 1
  \end{bmatrix} \approx \begin{bmatrix} 0.9239 \\ 0.3827 \end{bmatrix}$,
- $|\omega_2\rangle = \frac{1}{\sqrt{4 + 2\sqrt{2}}}\begin{bmatrix} -1 \\ 1 + \sqrt{2}
  \end{bmatrix} \approx \begin{bmatrix} -0.3827 \\ 0.9239 \end{bmatrix}$. -/
@[expose] def espEigenvec : Fin 2 → EuclideanSpace ℂ (Fin 2)
  | 0 => WithLp.toLp 2 fun i ↦
      if i = 0 then (((1 + Real.sqrt 2) / espEigenNorm : ℝ) : ℂ)
      else ((1 / espEigenNorm : ℝ) : ℂ)
  | 1 => WithLp.toLp 2 fun i ↦
      if i = 0 then ((-1 / espEigenNorm : ℝ) : ℂ)
      else (((1 + Real.sqrt 2) / espEigenNorm : ℝ) : ℂ)

@[simp, grind =] lemma espEigenvec_zero_zero :
    (espEigenvec 0).ofLp 0 = (1 + ((Real.sqrt 2 : ℝ) : ℂ)) / (espEigenNorm : ℂ) := by
  simp [espEigenvec]

@[simp, grind =] lemma espEigenvec_zero_one :
    (espEigenvec 0).ofLp 1 = 1 / (espEigenNorm : ℂ) := by
  simp [espEigenvec]

@[simp, grind =] lemma espEigenvec_one_zero :
    (espEigenvec 1).ofLp 0 = -1 / (espEigenNorm : ℂ) := by
  simp [espEigenvec]

@[simp, grind =] lemma espEigenvec_one_one :
    (espEigenvec 1).ofLp 1 = (1 + ((Real.sqrt 2 : ℝ) : ℂ)) / (espEigenNorm : ℂ) := by
  simp [espEigenvec]

/-- Exact eigenvalue equation $\rho_{\mathrm{e}}|\omega_1\rangle = \lambda_1|\omega_1\rangle$. -/
theorem espSourceDensity_espEigenvec_zero :
    espSourceDensity (espEigenvec 0) = (espEigenval₁ : ℂ) • espEigenvec 0 := by
  ext i
  fin_cases i
  · simp only [Fin.zero_eta, espSourceDensity_apply_zero, espEigenvec_zero_zero,
      espEigenvec_zero_one, PiLp.smul_apply, smul_eq_mul, espEigenval₁]
    push_cast
    have hnum :
        (3 / 5 : ℂ) * (1 + ((Real.sqrt 2 : ℝ) : ℂ)) + 1 / 10 =
          (1 / 2 + ((Real.sqrt 2 : ℝ) : ℂ) / 10) * (1 + ((Real.sqrt 2 : ℝ) : ℂ)) := by
      calc
        (3 / 5 : ℂ) * (1 + ((Real.sqrt 2 : ℝ) : ℂ)) + 1 / 10
          = (1 / 2 + ((Real.sqrt 2 : ℝ) : ℂ) / 10) * (1 + ((Real.sqrt 2 : ℝ) : ℂ)) -
              (((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) - 2) / 10 := by ring
        _ = (1 / 2 + ((Real.sqrt 2 : ℝ) : ℂ) / 10) * (1 + ((Real.sqrt 2 : ℝ) : ℂ)) := by
          rw [csqrt_two_mul_self]; ring
    calc
      (3 / 5 : ℂ) * ((1 + ((Real.sqrt 2 : ℝ) : ℂ)) / (espEigenNorm : ℂ)) +
          (1 / 10 : ℂ) * (1 / (espEigenNorm : ℂ))
        = ((3 / 5 : ℂ) * (1 + ((Real.sqrt 2 : ℝ) : ℂ)) + 1 / 10) / (espEigenNorm : ℂ) := by ring
      _ = (1 / 2 + ((Real.sqrt 2 : ℝ) : ℂ) / 10) *
            ((1 + ((Real.sqrt 2 : ℝ) : ℂ)) / (espEigenNorm : ℂ)) := by
        rw [hnum, mul_div_assoc]
  · simp only [Fin.mk_one, espSourceDensity_apply_one, espEigenvec_zero_zero,
      espEigenvec_zero_one, PiLp.smul_apply, smul_eq_mul, espEigenval₁]
    push_cast
    ring

/-- Exact eigenvalue equation $\rho_{\mathrm{e}}|\omega_2\rangle = \lambda_2|\omega_2\rangle$. -/
theorem espSourceDensity_espEigenvec_one :
    espSourceDensity (espEigenvec 1) = (espEigenval₂ : ℂ) • espEigenvec 1 := by
  ext i
  fin_cases i
  · simp only [Fin.zero_eta, espSourceDensity_apply_zero, espEigenvec_one_zero,
      espEigenvec_one_one, PiLp.smul_apply, smul_eq_mul, espEigenval₂]
    push_cast
    ring
  · simp only [Fin.mk_one, espSourceDensity_apply_one, espEigenvec_one_zero,
      espEigenvec_one_one, PiLp.smul_apply, smul_eq_mul, espEigenval₂]
    push_cast
    have hnum :
        (1 / 10 : ℂ) * (-1) + (2 / 5 : ℂ) * (1 + ((Real.sqrt 2 : ℝ) : ℂ)) =
          (1 / 2 - ((Real.sqrt 2 : ℝ) : ℂ) / 10) * (1 + ((Real.sqrt 2 : ℝ) : ℂ)) := by
      calc
        (1 / 10 : ℂ) * (-1) + (2 / 5 : ℂ) * (1 + ((Real.sqrt 2 : ℝ) : ℂ))
          = (1 / 2 - ((Real.sqrt 2 : ℝ) : ℂ) / 10) * (1 + ((Real.sqrt 2 : ℝ) : ℂ)) +
              (((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) - 2) / 10 := by ring
        _ = (1 / 2 - ((Real.sqrt 2 : ℝ) : ℂ) / 10) * (1 + ((Real.sqrt 2 : ℝ) : ℂ)) := by
          rw [csqrt_two_mul_self]; ring
    calc
      (1 / 10 : ℂ) * (-1 / (espEigenNorm : ℂ)) +
          (2 / 5 : ℂ) * ((1 + ((Real.sqrt 2 : ℝ) : ℂ)) / (espEigenNorm : ℂ))
        = ((1 / 10 : ℂ) * (-1) + (2 / 5 : ℂ) * (1 + ((Real.sqrt 2 : ℝ) : ℂ))) /
            (espEigenNorm : ℂ) := by ring
      _ = (1 / 2 - ((Real.sqrt 2 : ℝ) : ℂ) / 10) *
            ((1 + ((Real.sqrt 2 : ℝ) : ℂ)) / (espEigenNorm : ℂ)) := by
        rw [hnum, mul_div_assoc]

private lemma inner_espEigenvec_self (k : Fin 2) :
    ⟪espEigenvec k, espEigenvec k⟫_ℂ = 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  have hne : (espEigenNorm : ℂ) * (espEigenNorm : ℂ) ≠ 0 :=
    mul_ne_zero espEigenNorm_ne_zero espEigenNorm_ne_zero
  fin_cases k
  · simp only [Fin.zero_eta, RCLike.inner_apply, espEigenvec_zero_zero, espEigenvec_zero_one,
      map_div₀, map_add, map_one, Complex.conj_ofReal]
    calc
      (1 + ((Real.sqrt 2 : ℝ) : ℂ)) / (espEigenNorm : ℂ) *
          ((1 + ((Real.sqrt 2 : ℝ) : ℂ)) / (espEigenNorm : ℂ)) +
          1 / (espEigenNorm : ℂ) * (1 / (espEigenNorm : ℂ))
        = ((1 + ((Real.sqrt 2 : ℝ) : ℂ)) * (1 + ((Real.sqrt 2 : ℝ) : ℂ)) + 1) /
            ((espEigenNorm : ℂ) * (espEigenNorm : ℂ)) := by ring
      _ = 1 := by rw [one_add_csqrt_two_sq_add_one, div_self hne]
  · simp only [Fin.mk_one, RCLike.inner_apply, espEigenvec_one_zero, espEigenvec_one_one,
      map_div₀, map_neg, map_add, map_one, Complex.conj_ofReal]
    calc
      -1 / (espEigenNorm : ℂ) * (-1 / (espEigenNorm : ℂ)) +
          (1 + ((Real.sqrt 2 : ℝ) : ℂ)) / (espEigenNorm : ℂ) *
            ((1 + ((Real.sqrt 2 : ℝ) : ℂ)) / (espEigenNorm : ℂ))
        = ((1 + ((Real.sqrt 2 : ℝ) : ℂ)) * (1 + ((Real.sqrt 2 : ℝ) : ℂ)) + 1) /
            ((espEigenNorm : ℂ) * (espEigenNorm : ℂ)) := by ring
      _ = 1 := by rw [one_add_csqrt_two_sq_add_one, div_self hne]

/-- Each eigenvector $|\omega_k\rangle$ of $\rho_{\mathrm{e}}$ is a normalized state. -/
theorem isNormalizedState_espEigenvec (k : Fin 2) :
    IsNormalizedState (espEigenvec k) :=
  (isNormalizedState_iff_inner_self_eq_one (𝕜 := ℂ) (espEigenvec k)).mpr
    (inner_espEigenvec_self k)

/-- The eigenvectors $\{|\omega_1\rangle, |\omega_2\rangle\}$ of $\rho_{\mathrm{e}}$ form an
orthonormal family in $\mathbb{C}^2$ ($\langle \omega_j, \omega_k \rangle = \delta_{jk}$). -/
theorem orthonormal_espEigenvec : Orthonormal ℂ espEigenvec := by
  refine ⟨fun k ↦ (isNormalizedState_iff (espEigenvec k)).mp (isNormalizedState_espEigenvec k), ?_⟩
  intro i j hij
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j
  · exact False.elim (hij rfl)
  · simp only [Fin.zero_eta, Fin.mk_one, RCLike.inner_apply, espEigenvec_zero_zero,
      espEigenvec_zero_one, espEigenvec_one_zero, espEigenvec_one_one, map_div₀, map_add,
      map_one, Complex.conj_ofReal]
    ring
  · simp only [Fin.mk_one, Fin.zero_eta, RCLike.inner_apply, espEigenvec_zero_zero,
      espEigenvec_zero_one, espEigenvec_one_zero, espEigenvec_one_one, map_div₀, map_neg,
      map_add, map_one, Complex.conj_ofReal]
    ring
  · exact False.elim (hij rfl)

private lemma sum_inner_mul_inner_espEigenvec (u v : EuclideanSpace ℂ (Fin 2)) :
    ∑ k : Fin 2, ⟪u, espEigenvec k⟫_ℂ * ⟪espEigenvec k, v⟫_ℂ = ⟪u, v⟫_ℂ := by
  have hne : (espEigenNorm : ℂ) * (espEigenNorm : ℂ) ≠ 0 :=
    mul_ne_zero espEigenNorm_ne_zero espEigenNorm_ne_zero
  simp only [Fin.sum_univ_two, PiLp.inner_apply, RCLike.inner_apply, espEigenvec_zero_zero,
    espEigenvec_zero_one, espEigenvec_one_zero, espEigenvec_one_one, map_div₀, map_neg, map_add,
    map_one, Complex.conj_ofReal]
  calc
    ((1 + ((Real.sqrt 2 : ℝ) : ℂ)) / (espEigenNorm : ℂ) * conj (u.ofLp 0) +
        1 / (espEigenNorm : ℂ) * conj (u.ofLp 1)) *
      (v.ofLp 0 * ((1 + ((Real.sqrt 2 : ℝ) : ℂ)) / (espEigenNorm : ℂ)) +
        v.ofLp 1 * (1 / (espEigenNorm : ℂ))) +
    (-1 / (espEigenNorm : ℂ) * conj (u.ofLp 0) +
        (1 + ((Real.sqrt 2 : ℝ) : ℂ)) / (espEigenNorm : ℂ) * conj (u.ofLp 1)) *
      (v.ofLp 0 * (-1 / (espEigenNorm : ℂ)) +
        v.ofLp 1 * ((1 + ((Real.sqrt 2 : ℝ) : ℂ)) / (espEigenNorm : ℂ)))
      = (((1 + ((Real.sqrt 2 : ℝ) : ℂ)) * (1 + ((Real.sqrt 2 : ℝ) : ℂ)) + 1) /
          ((espEigenNorm : ℂ) * (espEigenNorm : ℂ))) *
        (v.ofLp 0 * conj (u.ofLp 0) + v.ofLp 1 * conj (u.ofLp 1)) := by ring
    _ = v.ofLp 0 * conj (u.ofLp 0) + v.ofLp 1 * conj (u.ofLp 1) := by
      rw [one_add_csqrt_two_sq_add_one, div_self hne, one_mul]

/-- The canonical spectral probability `canonicalEigenProb espSourceDensity (espEigenvec 0)` equals
$\lambda_1 = \frac{1}{2} + \frac{\sqrt{2}}{10}$. -/
theorem canonicalEigenProb_espSourceDensity_zero :
    canonicalEigenProb espSourceDensity (espEigenvec 0) = espEigenval₁ :=
  canonicalEigenProb_of_eigenvector (isNormalizedState_espEigenvec 0)
    espSourceDensity_espEigenvec_zero

/-- The canonical spectral probability `canonicalEigenProb espSourceDensity (espEigenvec 1)` equals
$\lambda_2 = \frac{1}{2} - \frac{\sqrt{2}}{10}$. -/
theorem canonicalEigenProb_espSourceDensity_one :
    canonicalEigenProb espSourceDensity (espEigenvec 1) = espEigenval₂ :=
  canonicalEigenProb_of_eigenvector (isNormalizedState_espEigenvec 1)
    espSourceDensity_espEigenvec_one

/-- Concrete prefix encoding isometry $K = |0\rangle\langle\omega_1| + |1\rangle\langle\omega_2|$
mapping the ESP eigenbasis $\{|\omega_1\rangle, |\omega_2\rangle\}$ to the 1-qubit computational
basis $\{|0\rangle, |1\rangle\}$. -/
@[expose] def espPrefixEncoder : EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2) :=
  basisCodeIsometry espEigenvec (EuclideanSpace.basisFun (Fin 2) ℂ)

/-- Definitional expansion of `espPrefixEncoder`. -/
lemma espPrefixEncoder_def :
    espPrefixEncoder = basisCodeIsometry espEigenvec (EuclideanSpace.basisFun (Fin 2) ℂ) := rfl

/-- The prefix encoder $K$ is an exact isometry: $K^\dagger K = I_{\mathbb{C}^2}$. -/
@[simp, grind =]
theorem adjoint_comp_espPrefixEncoder :
    espPrefixEncoder.adjoint ∘ₗ espPrefixEncoder = LinearMap.id :=
  adjoint_comp_basisCodeIsometry_of_sum_inner
    (EuclideanSpace.basisFun (Fin 2) ℂ).orthonormal sum_inner_mul_inner_espEigenvec

/-- The prefix encoder $K$ preserves inner products on $\mathbb{C}^2$. -/
theorem inner_espPrefixEncoder (u v : EuclideanSpace ℂ (Fin 2)) :
    ⟪espPrefixEncoder u, espPrefixEncoder v⟫_ℂ = ⟪u, v⟫_ℂ :=
  inner_basisCodeIsometry_of_sum_inner
    (EuclideanSpace.basisFun (Fin 2) ℂ).orthonormal sum_inner_mul_inner_espEigenvec u v

/-- The prefix encoder $K$ has exact zero operator-norm isometry error
$\epsilon_{\mathrm{iso}}(K) = 0$ (Table II, row $K$). -/
@[simp, grind =]
theorem isometryError_espPrefixEncoder : isometryError espPrefixEncoder = 0 :=
  (isometryError_eq_zero_iff espPrefixEncoder).mpr adjoint_comp_espPrefixEncoder

/-- Encoded cluster prefix state $|\kappa_j\rangle := K|v_{\mathrm{e}, j}\rangle \in \mathbb{C}^2$
assigned to cluster $j \in \mathrm{Fin}\,3$. -/
@[expose, nolint defsWithUnderscore] def espClusterPrefix (j : Fin 3) : EuclideanSpace ℂ (Fin 2) :=
  espPrefixEncoder (espState j)

/-- Definitional expansion of `espClusterPrefix`. -/
lemma espClusterPrefix_def (j : Fin 3) :
    espClusterPrefix j = espPrefixEncoder (espState j) := rfl

/-- Inner products between encoded cluster prefix states agree with those of the ESP states:
$\langle \kappa_{j_1}, \kappa_{j_2} \rangle_{\mathbb{C}} =
\langle v_{\mathrm{e}, j_1}, v_{\mathrm{e}, j_2} \rangle_{\mathbb{C}}$. -/
theorem inner_espClusterPrefix (j₁ j₂ : Fin 3) :
    ⟪espClusterPrefix j₁, espClusterPrefix j₂⟫_ℂ = ⟪espState j₁, espState j₂⟫_ℂ :=
  inner_espPrefixEncoder (espState j₁) (espState j₂)

/-- Every encoded cluster prefix state $|\kappa_j\rangle$ is normalized ($\|\kappa_j\| = 1$). -/
theorem isNormalizedState_espClusterPrefix (j : Fin 3) :
    IsNormalizedState (espClusterPrefix j) := by
  rw [isNormalizedState_iff_inner_self_eq_one (𝕜 := ℂ), inner_espClusterPrefix]
  exact (isNormalizedState_espState j).inner_self_eq_one

/-- The encoded cluster prefixes $|\kappa_1\rangle = K|v_{\mathrm{e}, 1}\rangle$ and
$|\kappa_2\rangle = K|v_{\mathrm{e}, 2}\rangle$ of Clusters 1 and 2 are orthogonal:
$\langle \kappa_1, \kappa_2 \rangle_{\mathbb{C}} = 0$. -/
@[simp, grind =]
theorem inner_espClusterPrefix_zero_one :
    ⟪espClusterPrefix 0, espClusterPrefix 1⟫_ℂ = 0 := by
  rw [inner_espClusterPrefix, PiLp.inner_apply, Fin.sum_univ_two]
  simp

end PrefixStage

/-! ### 3. Suffix Stage: Cluster 1 and Cluster 2 Source Ensembles and Suffix Encoders -/

section SuffixStage

/-- Four-coordinate constructor for vectors in $\mathbb{C}^4 = \mathrm{EuclideanSpace}\,\mathbb{C}\,
(\mathrm{Fin}\,4)$. -/
@[expose, nolint defsWithUnderscore] def vecFour (a₀ a₁ a₂ a₃ : ℂ) : EuclideanSpace ℂ (Fin 4) :=
  WithLp.toLp 2 fun j : Fin 4 ↦
    match j with
    | 0 => a₀
    | 1 => a₁
    | 2 => a₂
    | 3 => a₃

@[simp, grind =] lemma vecFour_zero (a₀ a₁ a₂ a₃ : ℂ) : (vecFour a₀ a₁ a₂ a₃).ofLp 0 = a₀ := rfl
@[simp, grind =] lemma vecFour_one (a₀ a₁ a₂ a₃ : ℂ) : (vecFour a₀ a₁ a₂ a₃).ofLp 1 = a₁ := rfl
@[simp, grind =] lemma vecFour_two (a₀ a₁ a₂ a₃ : ℂ) : (vecFour a₀ a₁ a₂ a₃).ofLp 2 = a₂ := rfl
@[simp, grind =] lemma vecFour_three (a₀ a₁ a₂ a₃ : ℂ) : (vecFour a₀ a₁ a₂ a₃).ofLp 3 = a₃ := rfl

/-- Pure quantum states $|v_{i, 1}\rangle \in \mathbb{C}^4$ prepared for the 7 nodes of Cluster 1
in Table I, expressed in the computational basis $\{|00\rangle, |01\rangle, |10\rangle,
|11\rangle\}$:
- $|v_{11}\rangle = |00\rangle$,
- $|v_{21}\rangle = |01\rangle$,
- $|v_{31}\rangle = |10\rangle$,
- $|v_{41}\rangle = |11\rangle$,
- $|v_{51}\rangle = \frac{1}{\sqrt{2}}(|01\rangle + |11\rangle)$,
- $|v_{61}\rangle = \frac{1}{\sqrt{2}}(|10\rangle + |11\rangle)$,
- $|v_{71}\rangle = \frac{1}{2}(|00\rangle + |01\rangle + |10\rangle + |11\rangle)$. -/
@[expose] def clusterOneState : Fin 7 → EuclideanSpace ℂ (Fin 4)
  | 0 => vecFour 1 0 0 0
  | 1 => vecFour 0 1 0 0
  | 2 => vecFour 0 0 1 0
  | 3 => vecFour 0 0 0 1
  | 4 => vecFour 0 ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ 0 ((Real.sqrt 2 : ℝ) : ℂ)⁻¹
  | 5 => vecFour 0 0 ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ ((Real.sqrt 2 : ℝ) : ℂ)⁻¹
  | 6 => vecFour (1 / 2) (1 / 2) (1 / 2) (1 / 2)

/-- Every Cluster 1 node state $|v_{i, 1}\rangle$ is a normalized quantum state. -/
theorem isNormalizedState_clusterOneState (i : Fin 7) :
    IsNormalizedState (clusterOneState i) := by
  rw [isNormalizedState_iff_inner_self_eq_one (𝕜 := ℂ), PiLp.inner_apply, Fin.sum_univ_four]
  fin_cases i
  · simp [clusterOneState]
  · simp [clusterOneState]
  · simp [clusterOneState]
  · simp [clusterOneState]
  · simp [clusterOneState, abs_sqrt_two, csqrt_two_sq]
    norm_num
  · simp [clusterOneState, abs_sqrt_two, csqrt_two_sq]
    norm_num
  · simp [clusterOneState]
    norm_num

/-- Visible quantum source ensemble for Cluster 1 (7 nodes in $\mathbb{C}^4$). -/
def clusterOneVisibleSource : VisibleQuantumSource (Fin 7) (EuclideanSpace ℂ (Fin 4)) where
  prob := clusterOneCondProb
  prob_pos := clusterOneCondProb_pos
  sum_prob := sum_clusterOneCondProb_eq_one
  message := clusterOneState
  message_normalized := isNormalizedState_clusterOneState

/-- Local Cluster 1 source density operator
$\rho_1 = \sum_{i=1}^7 p(v_{i, 1} \mid v_{\mathrm{e}, 1}) |v_{i, 1}\rangle\langle v_{i, 1}|$. -/
@[expose] def clusterOneSourceDensity : EuclideanSpace ℂ (Fin 4) →ₗ[ℂ] EuclideanSpace ℂ (Fin 4) :=
  sourceEnsembleDensity clusterOneCondProb clusterOneState

/-- Definitional expansion of `clusterOneSourceDensity`. -/
lemma clusterOneSourceDensity_def :
    clusterOneSourceDensity = sourceEnsembleDensity clusterOneCondProb clusterOneState := rfl

/-- The Cluster 1 source operator $\rho_1$ is a symmetric operator. -/
theorem isSymmetric_clusterOneSourceDensity : clusterOneSourceDensity.IsSymmetric :=
  isSymmetric_sourceEnsembleDensity clusterOneCondProb clusterOneState

/-- The Cluster 1 source operator $\rho_1$ is a valid quantum density operator. -/
theorem isDensityOperator_clusterOneSourceDensity : IsDensityOperator clusterOneSourceDensity :=
  isDensityOperator_sourceEnsembleDensity clusterOneCondProb_nonneg sum_clusterOneCondProb_eq_one
    isNormalizedState_clusterOneState

/-- Exact $4 \times 4$ matrix representation of the Cluster 1 source density operator $\rho_1$:
$$\begin{bmatrix}
33/100 & 3/100 & 3/100 & 3/100 \\
3/100 & 22/100 & 3/100 & 8/100 \\
3/100 & 3/100 & 20/100 & 8/100 \\
3/100 & 8/100 & 8/100 & 25/100
\end{bmatrix}.$$ -/
@[expose] def clusterOneDensityMatrix : Fin 4 → Fin 4 → ℂ
  | 0, 0 => 33 / 100
  | 0, 1 => 3 / 100
  | 0, 2 => 3 / 100
  | 0, 3 => 3 / 100
  | 1, 0 => 3 / 100
  | 1, 1 => 22 / 100
  | 1, 2 => 3 / 100
  | 1, 3 => 8 / 100
  | 2, 0 => 3 / 100
  | 2, 1 => 3 / 100
  | 2, 2 => 20 / 100
  | 2, 3 => 8 / 100
  | 3, 0 => 3 / 100
  | 3, 1 => 8 / 100
  | 3, 2 => 8 / 100
  | 3, 3 => 25 / 100

/-- Action of `clusterOneSourceDensity` on any vector $x \in \mathbb{C}^4$ matches matrix-vector
multiplication by `clusterOneDensityMatrix`. -/
theorem clusterOneSourceDensity_apply (x : EuclideanSpace ℂ (Fin 4)) (i : Fin 4) :
    (clusterOneSourceDensity x).ofLp i = ∑ j : Fin 4, clusterOneDensityMatrix i j * x.ofLp j := by
  rw [clusterOneSourceDensity_def, sourceEnsembleDensity_apply]
  simp only [Fin.sum_univ_seven, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.inner_apply,
    Fin.sum_univ_four, RCLike.inner_apply]
  fin_cases i
  · simp only [Fin.isValue, clusterOneCondProb, clusterOneState, clusterOneDensityMatrix,
      vecFour, map_zero, map_one, map_div₀, map_inv₀, map_ofNat, Complex.conj_ofReal]
    push_cast
    ring
  · simp only [Fin.isValue, clusterOneCondProb, clusterOneState, clusterOneDensityMatrix,
      vecFour, map_zero, map_one, map_div₀, map_inv₀, map_ofNat, Complex.conj_ofReal]
    push_cast
    linear_combination (norm := ring)
      (1 / 10 : ℂ) * (x.ofLp 1 + x.ofLp 3) * inv_csqrt_two_mul_self
  · simp only [Fin.isValue, clusterOneCondProb, clusterOneState, clusterOneDensityMatrix,
      vecFour, map_zero, map_one, map_div₀, map_inv₀, map_ofNat, Complex.conj_ofReal]
    push_cast
    linear_combination (norm := ring)
      (1 / 10 : ℂ) * (x.ofLp 2 + x.ofLp 3) * inv_csqrt_two_mul_self
  · simp only [Fin.isValue, clusterOneCondProb, clusterOneState, clusterOneDensityMatrix,
      vecFour, map_zero, map_one, map_div₀, map_inv₀, map_ofNat, Complex.conj_ofReal]
    push_cast
    linear_combination (norm := ring)
      (1 / 10 : ℂ) * (x.ofLp 1 + x.ofLp 2 + 2 * x.ofLp 3) * inv_csqrt_two_mul_self

/-- Every $(i, j)$ matrix entry of `clusterOneSourceDensity` in the computational basis of
$\mathbb{C}^4$ equals `clusterOneDensityMatrix i j`. -/
theorem clusterOneSourceDensity_entry (i j : Fin 4) :
    (clusterOneSourceDensity (EuclideanSpace.single j 1)).ofLp i =
      clusterOneDensityMatrix i j := by
  rw [clusterOneSourceDensity_apply]
  simp

/-- Pure quantum states $|v_{i, 2}\rangle \in \mathbb{C}^4$ prepared for the 5 nodes of Cluster 2
in Table I, expressed in the computational basis $\{|00\rangle, |01\rangle, |10\rangle,
|11\rangle\}$:
- $|v_{12}\rangle = |00\rangle$,
- $|v_{22}\rangle = |01\rangle$,
- $|v_{32}\rangle = |10\rangle$,
- $|v_{42}\rangle = |11\rangle$,
- $|v_{52}\rangle = \frac{1}{\sqrt{2}}(|01\rangle + |11\rangle)$. -/
@[expose] def clusterTwoState : Fin 5 → EuclideanSpace ℂ (Fin 4)
  | 0 => vecFour 1 0 0 0
  | 1 => vecFour 0 1 0 0
  | 2 => vecFour 0 0 1 0
  | 3 => vecFour 0 0 0 1
  | 4 => vecFour 0 ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ 0 ((Real.sqrt 2 : ℝ) : ℂ)⁻¹

/-- Every Cluster 2 node state $|v_{i, 2}\rangle$ is a normalized quantum state. -/
theorem isNormalizedState_clusterTwoState (i : Fin 5) :
    IsNormalizedState (clusterTwoState i) := by
  rw [isNormalizedState_iff_inner_self_eq_one (𝕜 := ℂ), PiLp.inner_apply, Fin.sum_univ_four]
  fin_cases i
  · simp [clusterTwoState]
  · simp [clusterTwoState]
  · simp [clusterTwoState]
  · simp [clusterTwoState]
  · simp [clusterTwoState, abs_sqrt_two, csqrt_two_sq]
    norm_num

/-- Visible quantum source ensemble for Cluster 2 (5 nodes in $\mathbb{C}^4$). -/
def clusterTwoVisibleSource : VisibleQuantumSource (Fin 5) (EuclideanSpace ℂ (Fin 4)) where
  prob := clusterTwoCondProb
  prob_pos := clusterTwoCondProb_pos
  sum_prob := sum_clusterTwoCondProb_eq_one
  message := clusterTwoState
  message_normalized := isNormalizedState_clusterTwoState

/-- Local Cluster 2 source density operator
$\rho_2 = \sum_{i=1}^5 p(v_{i, 2} \mid v_{\mathrm{e}, 2}) |v_{i, 2}\rangle\langle v_{i, 2}|$. -/
@[expose] def clusterTwoSourceDensity : EuclideanSpace ℂ (Fin 4) →ₗ[ℂ] EuclideanSpace ℂ (Fin 4) :=
  sourceEnsembleDensity clusterTwoCondProb clusterTwoState

/-- Definitional expansion of `clusterTwoSourceDensity`. -/
lemma clusterTwoSourceDensity_def :
    clusterTwoSourceDensity = sourceEnsembleDensity clusterTwoCondProb clusterTwoState := rfl

/-- The Cluster 2 source operator $\rho_2$ is a valid quantum density operator. -/
theorem isDensityOperator_clusterTwoSourceDensity : IsDensityOperator clusterTwoSourceDensity :=
  isDensityOperator_sourceEnsembleDensity clusterTwoCondProb_nonneg sum_clusterTwoCondProb_eq_one
    isNormalizedState_clusterTwoState

/-- Exact $4 \times 4$ matrix representation of the Cluster 2 source density operator $\rho_2$:
$$\begin{bmatrix}
4/15 & 0 & 0 & 0 \\
0 & 17/60 & 0 & 1/12 \\
0 & 0 & 1/6 & 0 \\
0 & 1/12 & 0 & 17/60
\end{bmatrix}
\approx
\begin{bmatrix}
0.27 & 0 & 0 & 0 \\
0 & 0.28 & 0 & 0.08 \\
0 & 0 & 0.17 & 0 \\
0 & 0.08 & 0 & 0.28
\end{bmatrix}.$$ -/
@[expose] def clusterTwoDensityMatrix : Fin 4 → Fin 4 → ℂ
  | 0, 0 => 4 / 15
  | 1, 1 => 17 / 60
  | 1, 3 => 1 / 12
  | 2, 2 => 1 / 6
  | 3, 1 => 1 / 12
  | 3, 3 => 17 / 60
  | _, _ => 0

/-- Action of `clusterTwoSourceDensity` on any vector $x \in \mathbb{C}^4$ matches matrix-vector
multiplication by `clusterTwoDensityMatrix`. -/
theorem clusterTwoSourceDensity_apply (x : EuclideanSpace ℂ (Fin 4)) (i : Fin 4) :
    (clusterTwoSourceDensity x).ofLp i = ∑ j : Fin 4, clusterTwoDensityMatrix i j * x.ofLp j := by
  rw [clusterTwoSourceDensity_def, sourceEnsembleDensity_apply]
  simp only [Fin.sum_univ_five, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.inner_apply,
    Fin.sum_univ_four, RCLike.inner_apply]
  fin_cases i
  · simp only [Fin.isValue, clusterTwoCondProb, clusterTwoState, clusterTwoDensityMatrix,
      vecFour, map_zero, map_one, map_inv₀, Complex.conj_ofReal]
    push_cast
    ring
  · simp only [Fin.isValue, clusterTwoCondProb, clusterTwoState, clusterTwoDensityMatrix,
      vecFour, map_zero, map_one, map_inv₀, Complex.conj_ofReal]
    push_cast
    linear_combination (norm := ring)
      (1 / 6 : ℂ) * (x.ofLp 1 + x.ofLp 3) * inv_csqrt_two_mul_self
  · simp only [Fin.isValue, clusterTwoCondProb, clusterTwoState, clusterTwoDensityMatrix,
      vecFour, map_zero, map_one, map_inv₀, Complex.conj_ofReal]
    push_cast
    ring
  · simp only [Fin.isValue, clusterTwoCondProb, clusterTwoState, clusterTwoDensityMatrix,
      vecFour, map_zero, map_one, map_inv₀, Complex.conj_ofReal]
    push_cast
    linear_combination (norm := ring)
      (1 / 6 : ℂ) * (x.ofLp 1 + x.ofLp 3) * inv_csqrt_two_mul_self

/-- Every $(i, j)$ matrix entry of `clusterTwoSourceDensity` in the computational basis of
$\mathbb{C}^4$ equals `clusterTwoDensityMatrix i j`. -/
theorem clusterTwoSourceDensity_entry (i j : Fin 4) :
    (clusterTwoSourceDensity (EuclideanSpace.single j 1)).ofLp i =
      clusterTwoDensityMatrix i j := by
  rw [clusterTwoSourceDensity_apply]
  simp

/-- Exact eigenvalues $(\lambda_{1,2}, \lambda_{2,2}, \lambda_{3,2}, \lambda_{4,2}) =
(11/30, 4/15, 1/5, 1/6) \approx (0.37, 0.27, 0.20, 0.17)$ of the Cluster 2 source density matrix
$\rho_2$. -/
@[expose, nolint defsWithUnderscore] def clusterTwoEigenval : Fin 4 → ℝ
  | 0 => 11 / 30
  | 1 => 4 / 15
  | 2 => 1 / 5
  | 3 => 1 / 6

@[simp, grind =] lemma clusterTwoEigenval_zero : clusterTwoEigenval 0 = 11 / 30 := rfl
@[simp, grind =] lemma clusterTwoEigenval_one : clusterTwoEigenval 1 = 4 / 15 := rfl
@[simp, grind =] lemma clusterTwoEigenval_two : clusterTwoEigenval 2 = 1 / 5 := rfl
@[simp, grind =] lemma clusterTwoEigenval_three : clusterTwoEigenval 3 = 1 / 6 := rfl

/-- Every eigenvalue of $\rho_2$ is strictly positive. -/
theorem clusterTwoEigenval_pos (k : Fin 4) : 0 < clusterTwoEigenval k := by
  fin_cases k <;> norm_num [clusterTwoEigenval]

/-- The eigenvalues of $\rho_2$ sum to $1$: $11/30 + 4/15 + 1/5 + 1/6 = 1$. -/
@[simp, grind =]
theorem sum_clusterTwoEigenval_eq_one : ∑ k : Fin 4, clusterTwoEigenval k = 1 := by
  rw [Fin.sum_univ_four]
  norm_num

/-- The Cluster 2 eigenvalues $\lambda_{k, 2}$ are ordered in descending order:
$11/30 \ge 4/15 \ge 1/5 \ge 1/6$. -/
theorem clusterTwoEigenval_antitone : Antitone clusterTwoEigenval := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all [clusterTwoEigenval] <;> norm_num

/-- Exact orthonormal eigenvectors $|\varphi_{2, k}\rangle \in \mathbb{C}^4$ of $\rho_2$, matching
the columns of $\Phi_2$ in Section VI:
- $|\varphi_{2, 1}\rangle = \frac{1}{\sqrt{2}}(|01\rangle + |11\rangle)$,
- $|\varphi_{2, 2}\rangle = |00\rangle$,
- $|\varphi_{2, 3}\rangle = \frac{1}{\sqrt{2}}(|01\rangle - |11\rangle)$,
- $|\varphi_{2, 4}\rangle = -|10\rangle$. -/
@[expose] def clusterTwoEigenvec : Fin 4 → EuclideanSpace ℂ (Fin 4)
  | 0 => vecFour 0 ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ 0 ((Real.sqrt 2 : ℝ) : ℂ)⁻¹
  | 1 => vecFour 1 0 0 0
  | 2 => vecFour 0 ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ 0 (-((Real.sqrt 2 : ℝ) : ℂ)⁻¹)
  | 3 => vecFour 0 0 (-1) 0

/-- Exact spectral equation $\rho_2|\varphi_{2, k}\rangle = \lambda_{k, 2}|\varphi_{2, k}\rangle$
for all $k \in \mathrm{Fin}\,4$. -/
theorem clusterTwoSourceDensity_clusterTwoEigenvec (k : Fin 4) :
    clusterTwoSourceDensity (clusterTwoEigenvec k) =
      (clusterTwoEigenval k : ℂ) • clusterTwoEigenvec k := by
  ext i
  rw [clusterTwoSourceDensity_apply, Fin.sum_univ_four, PiLp.smul_apply, smul_eq_mul]
  fin_cases k <;> fin_cases i <;>
  · simp only [Fin.isValue, clusterTwoEigenvec, clusterTwoEigenval, clusterTwoDensityMatrix,
      vecFour]
    push_cast
    ring

/-- Each eigenvector $|\varphi_{2, k}\rangle$ of $\rho_2$ is a normalized state. -/
theorem isNormalizedState_clusterTwoEigenvec (k : Fin 4) :
    IsNormalizedState (clusterTwoEigenvec k) := by
  rw [isNormalizedState_iff_inner_self_eq_one (𝕜 := ℂ), PiLp.inner_apply, Fin.sum_univ_four]
  fin_cases k
  · simp [clusterTwoEigenvec, abs_sqrt_two, csqrt_two_sq]
    norm_num
  · simp [clusterTwoEigenvec]
  · simp [clusterTwoEigenvec, abs_sqrt_two, csqrt_two_sq]
    norm_num
  · simp [clusterTwoEigenvec]

/-- The columns $\{|\varphi_{2, k}\rangle\}_{k=1}^4$ of $\Phi_2$ form an orthonormal family in
$\mathbb{C}^4$. -/
theorem orthonormal_clusterTwoEigenvec : Orthonormal ℂ clusterTwoEigenvec := by
  refine ⟨fun k ↦ (isNormalizedState_iff _).mp (isNormalizedState_clusterTwoEigenvec k), ?_⟩
  intro i j hij
  rw [PiLp.inner_apply, Fin.sum_univ_four]
  fin_cases i <;> fin_cases j <;>
    first
    | exact False.elim (hij rfl)
    | (simp only [Fin.isValue, clusterTwoEigenvec, vecFour, RCLike.inner_apply,
         map_zero, map_one, map_neg, map_inv₀, Complex.conj_ofReal]; ring)

private lemma sum_inner_mul_inner_clusterTwoEigenvec (u v : EuclideanSpace ℂ (Fin 4)) :
    ∑ k : Fin 4, ⟪u, clusterTwoEigenvec k⟫_ℂ * ⟪clusterTwoEigenvec k, v⟫_ℂ = ⟪u, v⟫_ℂ := by
  simp only [Fin.sum_univ_four, PiLp.inner_apply, RCLike.inner_apply, Fin.isValue,
    clusterTwoEigenvec, vecFour_zero, vecFour_one, vecFour_two, vecFour_three, map_zero, map_one,
    map_neg, map_inv₀, Complex.conj_ofReal]
  linear_combination (norm := ring)
    2 * (v.ofLp 1 * conj (u.ofLp 1) + v.ofLp 3 * conj (u.ofLp 3)) * inv_csqrt_two_mul_self

/-- For each $k \in \mathrm{Fin}\,4$, the canonical spectral probability
`canonicalEigenProb clusterTwoSourceDensity (clusterTwoEigenvec k)` equals the eigenvalue
`clusterTwoEigenval k`. -/
theorem canonicalEigenProb_clusterTwoSourceDensity (k : Fin 4) :
    canonicalEigenProb clusterTwoSourceDensity (clusterTwoEigenvec k) = clusterTwoEigenval k :=
  canonicalEigenProb_of_eigenvector (isNormalizedState_clusterTwoEigenvec k)
    (clusterTwoSourceDensity_clusterTwoEigenvec k)

/-- Local 4-symbol Huffman prefix-free codeword assignment in `BoundedBitstring 3` from Section VI:
- $k = 0 \mapsto |1\rangle$ (`[true]`, length $1$),
- $k = 1 \mapsto |01\rangle$ (`[false, true]`, length $2$),
- $k = 2 \mapsto |000\rangle$ (`[false, false, false]`, length $3$),
- $k = 3 \mapsto |001\rangle$ (`[false, false, true]`, length $3$). -/
@[expose, nolint defsWithUnderscore] def huffmanFourCode : Fin 4 → BoundedBitstring 3
  | 0 => ⟨[true], by decide⟩
  | 1 => ⟨[false, true], by decide⟩
  | 2 => ⟨[false, false, false], by decide⟩
  | 3 => ⟨[false, false, true], by decide⟩

/-- The 4-symbol Huffman code $(|1\rangle, |01\rangle, |000\rangle, |001\rangle)$ is a prefix-free
code (`InformationTheory.IsPrefixFreeCode`). -/
theorem isPrefixFreeCode_huffmanFourCode :
    InformationTheory.IsPrefixFreeCode (fun k ↦ (huffmanFourCode k).1) :=
  InformationTheory.isPrefixFreeCode_iff_forall_prefix.mpr (by decide)

/-- The codeword lengths of `huffmanFourCode` are nondecreasing ($1 \le 2 \le 3 \le 3$), so
larger (earlier) eigenvalues receive shorter codewords. -/
theorem huffmanFourCode_length_monotone :
    Monotone (fun k ↦ (huffmanFourCode k).1.length) := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> revert hij <;> decide

/-- The 4-symbol Huffman code $(|1\rangle, |01\rangle, |000\rangle, |001\rangle)$ saturates the
Kraft inequality: $2^{-1} + 2^{-2} + 2^{-3} + 2^{-3} = 1$. -/
theorem huffmanFourCode_kraft_sum :
    ∑ k : Fin 4, (2 : ℝ) ^ (-(huffmanFourCode k).1.length : ℤ) = 1 := by
  rw [Fin.sum_univ_four]
  norm_num [huffmanFourCode]

/-- The quantum codeword kets $\{|h(k)\rangle\}_{k \in \mathrm{Fin}\,4}$ in `BoundedFockSpace 3`
form an orthonormal family. -/
theorem orthonormal_fockKet_huffmanFourCode :
    Orthonormal ℂ (fun k ↦ fockKet (huffmanFourCode k)) :=
  orthonormal_fockKet_of_isPrefixFreeCode isPrefixFreeCode_huffmanFourCode

/-- Descending-ordered eigenvalues
$\lambda_{1, 1} \ge \lambda_{2, 1} \ge \lambda_{3, 1} \ge \lambda_{4, 1}$ of the Cluster 1
source density operator $\rho_1 = \mathrm{clusterOneSourceDensity}$. Mathlib's
`IsSymmetric.eigenvalues` and `IsSymmetric.eigenvectorBasis` order the spectrum in descending
order via `Tuple.sortDesc`. -/
@[expose, nolint defsWithUnderscore] def clusterOneEigenval : Fin 4 → ℝ :=
  isSymmetric_clusterOneSourceDensity.eigenvalues (by simp)

/-- Orthonormal spectral eigenbasis $\Phi_1 = \{|\varphi_{1, k}\rangle\}_{k \in \mathrm{Fin}\,4}$
of the Cluster 1 source density operator $\rho_1 = \mathrm{clusterOneSourceDensity}$, ordered in
descending order of the eigenvalues `clusterOneEigenval`. -/
@[expose] def clusterOneEigenBasis : OrthonormalBasis (Fin 4) ℂ (EuclideanSpace ℂ (Fin 4)) :=
  isSymmetric_clusterOneSourceDensity.eigenvectorBasis (by simp)

/-- The Cluster 1 eigenvalues $\lambda_{k, 1}$ are sorted in descending order:
$\lambda_{1, 1} \ge \lambda_{2, 1} \ge \lambda_{3, 1} \ge \lambda_{4, 1}$. -/
theorem clusterOneEigenval_antitone : Antitone clusterOneEigenval :=
  isSymmetric_clusterOneSourceDensity.eigenvalues_antitone (by simp)

/-- Exact spectral equation
$\rho_1|\varphi_{1, k}\rangle = \lambda_{k, 1}|\varphi_{1, k}\rangle$ pairing
`clusterOneEigenBasis k` with its descending-ordered eigenvalue `clusterOneEigenval k`. -/
theorem clusterOneSourceDensity_clusterOneEigenBasis (k : Fin 4) :
    clusterOneSourceDensity (clusterOneEigenBasis k) =
      (clusterOneEigenval k : ℂ) • clusterOneEigenBasis k :=
  isSymmetric_clusterOneSourceDensity.apply_eigenvectorBasis (by simp) k

/-- For each $k \in \mathrm{Fin}\,4$, the canonical spectral probability
`canonicalEigenProb clusterOneSourceDensity (clusterOneEigenBasis k)` equals the
$k$-th descending eigenvalue `clusterOneEigenval k`. -/
theorem canonicalEigenProb_clusterOneSourceDensity (k : Fin 4) :
    canonicalEigenProb clusterOneSourceDensity (clusterOneEigenBasis k) = clusterOneEigenval k :=
  canonicalEigenProb_orthonormalBasis_of_eigenvector clusterOneEigenBasis k
    (clusterOneSourceDensity_clusterOneEigenBasis k)

/-- Every Cluster 1 eigenvalue $\lambda_{k, 1}$ is nonnegative. -/
theorem clusterOneEigenval_nonneg (k : Fin 4) : 0 ≤ clusterOneEigenval k := by
  rw [← canonicalEigenProb_clusterOneSourceDensity]
  exact canonicalEigenProb_nonneg isDensityOperator_clusterOneSourceDensity clusterOneEigenBasis k

/-- Every Cluster 1 eigenvalue $\lambda_{k, 1}$ satisfies $\lambda_{k, 1} \ge 3/25 > 0$, since
the first four node states in Cluster 1 form the computational basis with conditional probabilities
$\ge 3/25 = 0.12$. -/
theorem three_twentyfifths_le_clusterOneEigenval (k : Fin 4) :
    (3 / 25 : ℝ) ≤ clusterOneEigenval k := by
  rw [← canonicalEigenProb_clusterOneSourceDensity, canonicalEigenProb_apply,
    clusterOneSourceDensity_def, sourceEnsembleDensity_apply]
  have hre :
      (⟪clusterOneEigenBasis k,
        ∑ i : Fin 7, (clusterOneCondProb i : ℂ) •
          (⟪clusterOneState i, clusterOneEigenBasis k⟫_ℂ • clusterOneState i)⟫_ℂ).re =
        ∑ i : Fin 7,
          clusterOneCondProb i * ‖⟪clusterOneState i, clusterOneEigenBasis k⟫_ℂ‖ ^ 2 := by
    have hsum_c :
        ⟪clusterOneEigenBasis k,
          ∑ i : Fin 7, (clusterOneCondProb i : ℂ) •
            (⟪clusterOneState i, clusterOneEigenBasis k⟫_ℂ • clusterOneState i)⟫_ℂ =
          ((∑ i : Fin 7, clusterOneCondProb i *
            ‖⟪clusterOneState i, clusterOneEigenBasis k⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
      simp only [inner_sum, inner_smul_right, Complex.ofReal_sum, Complex.ofReal_mul,
        Complex.ofReal_pow]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      congr 1
      rw [mul_comm, ← inner_conj_symm (clusterOneState i) (clusterOneEigenBasis k),
        Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow, Complex.norm_conj]
    rw [hsum_c, Complex.ofReal_re]
  rw [hre, Fin.sum_univ_seven]
  have hnorm : ‖(clusterOneEigenBasis k).ofLp 0‖ ^ 2 + ‖(clusterOneEigenBasis k).ofLp 1‖ ^ 2 +
      ‖(clusterOneEigenBasis k).ofLp 2‖ ^ 2 + ‖(clusterOneEigenBasis k).ofLp 3‖ ^ 2 = 1 := by
    have h1 : ‖clusterOneEigenBasis k‖ ^ 2 = 1 := by
      rw [clusterOneEigenBasis.orthonormal.norm_eq_one, one_pow]
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four] at h1
    simpa [add_assoc] using h1
  have hc0 : ‖⟪clusterOneState 0, clusterOneEigenBasis k⟫_ℂ‖ ^ 2 =
      ‖(clusterOneEigenBasis k).ofLp 0‖ ^ 2 := by
    simp [clusterOneState, PiLp.inner_apply, Fin.sum_univ_four]
  have hc1 : ‖⟪clusterOneState 1, clusterOneEigenBasis k⟫_ℂ‖ ^ 2 =
      ‖(clusterOneEigenBasis k).ofLp 1‖ ^ 2 := by
    simp [clusterOneState, PiLp.inner_apply, Fin.sum_univ_four]
  have hc2 : ‖⟪clusterOneState 2, clusterOneEigenBasis k⟫_ℂ‖ ^ 2 =
      ‖(clusterOneEigenBasis k).ofLp 2‖ ^ 2 := by
    simp [clusterOneState, PiLp.inner_apply, Fin.sum_univ_four]
  have hc3 : ‖⟪clusterOneState 3, clusterOneEigenBasis k⟫_ℂ‖ ^ 2 =
      ‖(clusterOneEigenBasis k).ofLp 3‖ ^ 2 := by
    simp [clusterOneState, PiLp.inner_apply, Fin.sum_univ_four]
  have hp : ∀ j : Fin 7,
      0 ≤ clusterOneCondProb j * ‖⟪clusterOneState j, clusterOneEigenBasis k⟫_ℂ‖ ^ 2 :=
    fun j ↦ mul_nonneg (clusterOneCondProb_nonneg j) (sq_nonneg _)
  have h4 := hp 4; have h5 := hp 5; have h6 := hp 6
  rw [hc0, hc1, hc2, hc3]
  have hn : ∀ j : Fin 4, 0 ≤ ‖(clusterOneEigenBasis k).ofLp j‖ ^ 2 := fun _ ↦ sq_nonneg _
  have hn0 := hn 0; have hn1 := hn 1; have hn2 := hn 2; have hn3 := hn 3
  norm_num [clusterOneCondProb] at *
  nlinarith

/-- Every Cluster 1 eigenvalue $\lambda_{k, 1}$ is strictly positive. -/
theorem clusterOneEigenval_pos (k : Fin 4) : 0 < clusterOneEigenval k :=
  lt_of_lt_of_le (by norm_num) (three_twentyfifths_le_clusterOneEigenval k)

/-- The descending eigenvalues of $\rho_1$ sum to $1$: $\sum_{k=1}^4 \lambda_{k, 1} = 1$. -/
@[simp, grind =]
theorem sum_clusterOneEigenval_eq_one : ∑ k : Fin 4, clusterOneEigenval k = 1 := by
  simp_rw [← canonicalEigenProb_clusterOneSourceDensity]
  exact sum_canonicalEigenProb_eq_one isDensityOperator_clusterOneSourceDensity clusterOneEigenBasis

/-- Cluster 1 suffix encoding isometry
$S_1 = \sum_{k=1}^4 |h_1(\varphi_{1, k})\rangle\langle\varphi_{1, k}| :
\mathbb{C}^4 \to_{\mathbb{C}} \mathcal{H}^{\oplus 3}$. -/
@[expose] def clusterOneSuffixEncoder : EuclideanSpace ℂ (Fin 4) →ₗ[ℂ] BoundedFockSpace 3 :=
  basisCodeIsometry clusterOneEigenBasis (fun k ↦ fockKet (huffmanFourCode k))

/-- Definitional expansion of `clusterOneSuffixEncoder`. -/
lemma clusterOneSuffixEncoder_def :
    clusterOneSuffixEncoder =
      basisCodeIsometry clusterOneEigenBasis (fun k ↦ fockKet (huffmanFourCode k)) := rfl

/-- The Cluster 1 suffix encoder $S_1$ is an exact isometry:
$S_1^\dagger S_1 = I_{\mathbb{C}^4}$. -/
@[simp, grind =]
theorem adjoint_comp_clusterOneSuffixEncoder :
    clusterOneSuffixEncoder.adjoint ∘ₗ clusterOneSuffixEncoder = LinearMap.id :=
  adjoint_comp_basisCodeIsometry clusterOneEigenBasis orthonormal_fockKet_huffmanFourCode

/-- The Cluster 1 suffix encoder $S_1$ has exact zero isometry error
$\epsilon_{\mathrm{iso}}(S_1) = 0$ (Table II, row $S_1$). -/
@[simp, grind =]
theorem isometryError_clusterOneSuffixEncoder :
    isometryError clusterOneSuffixEncoder = 0 :=
  (isometryError_eq_zero_iff clusterOneSuffixEncoder).mpr adjoint_comp_clusterOneSuffixEncoder

/-- Cluster 2 suffix encoding isometry
$S_2 = \sum_{k=1}^4 |h_2(\varphi_{2, k})\rangle\langle\varphi_{2, k}| :
\mathbb{C}^4 \to_{\mathbb{C}} \mathcal{H}^{\oplus 3}$. -/
@[expose] def clusterTwoSuffixEncoder : EuclideanSpace ℂ (Fin 4) →ₗ[ℂ] BoundedFockSpace 3 :=
  basisCodeIsometry clusterTwoEigenvec (fun k ↦ fockKet (huffmanFourCode k))

/-- Definitional expansion of `clusterTwoSuffixEncoder`. -/
lemma clusterTwoSuffixEncoder_def :
    clusterTwoSuffixEncoder =
      basisCodeIsometry clusterTwoEigenvec (fun k ↦ fockKet (huffmanFourCode k)) := rfl

/-- The Cluster 2 suffix encoder $S_2$ is an exact isometry:
$S_2^\dagger S_2 = I_{\mathbb{C}^4}$. -/
@[simp, grind =]
theorem adjoint_comp_clusterTwoSuffixEncoder :
    clusterTwoSuffixEncoder.adjoint ∘ₗ clusterTwoSuffixEncoder = LinearMap.id :=
  adjoint_comp_basisCodeIsometry_of_sum_inner orthonormal_fockKet_huffmanFourCode
    sum_inner_mul_inner_clusterTwoEigenvec

/-- The Cluster 2 suffix encoder $S_2$ has exact zero isometry error
$\epsilon_{\mathrm{iso}}(S_2) = 0$ (Table II, row $S_2$). -/
@[simp, grind =]
theorem isometryError_clusterTwoSuffixEncoder :
    isometryError clusterTwoSuffixEncoder = 0 :=
  (isometryError_eq_zero_iff clusterTwoSuffixEncoder).mpr adjoint_comp_clusterTwoSuffixEncoder

end SuffixStage

/-! ### 4. Hierarchical Encoding, Decoding, Unit Fidelity, and Cross-Cluster Orthogonality -/

section HierarchicalEvaluation

/-- Local hierarchical encoder $\widehat{C}_1(|v\rangle) = |\kappa_1\rangle \otimes S_1|v\rangle$
for Cluster 1. -/
@[expose, nolint defsWithUnderscore] def clusterOneHierarchicalEncoder :
    EuclideanSpace ℂ (Fin 4) →ₗ[ℂ] PrefixSuffixSpace (Fin 2) (BoundedBitstring 3) :=
  localClusterEncoder (espClusterPrefix 0) clusterOneSuffixEncoder

/-- Definitional expansion of `clusterOneHierarchicalEncoder`. -/
lemma clusterOneHierarchicalEncoder_def :
    clusterOneHierarchicalEncoder =
      localClusterEncoder (espClusterPrefix 0) clusterOneSuffixEncoder := rfl

/-- Local hierarchical encoder $\widehat{C}_2(|v\rangle) = |\kappa_2\rangle \otimes S_2|v\rangle$
for Cluster 2. -/
@[expose, nolint defsWithUnderscore] def clusterTwoHierarchicalEncoder :
    EuclideanSpace ℂ (Fin 4) →ₗ[ℂ] PrefixSuffixSpace (Fin 2) (BoundedBitstring 3) :=
  localClusterEncoder (espClusterPrefix 1) clusterTwoSuffixEncoder

/-- Definitional expansion of `clusterTwoHierarchicalEncoder`. -/
lemma clusterTwoHierarchicalEncoder_def :
    clusterTwoHierarchicalEncoder =
      localClusterEncoder (espClusterPrefix 1) clusterTwoSuffixEncoder := rfl

/-- The Cluster 1 hierarchical encoder $\widehat{C}_1$ satisfies
$\widehat{C}_1^\dagger \widehat{C}_1 = I_{\mathbb{C}^4}$. -/
@[simp, grind =]
theorem adjoint_comp_clusterOneHierarchicalEncoder :
    clusterOneHierarchicalEncoder.adjoint ∘ₗ clusterOneHierarchicalEncoder = LinearMap.id :=
  localClusterDecoder_comp_localClusterEncoder (isNormalizedState_espClusterPrefix 0)
    adjoint_comp_clusterOneSuffixEncoder

/-- The Cluster 2 hierarchical encoder $\widehat{C}_2$ satisfies
$\widehat{C}_2^\dagger \widehat{C}_2 = I_{\mathbb{C}^4}$. -/
@[simp, grind =]
theorem adjoint_comp_clusterTwoHierarchicalEncoder :
    clusterTwoHierarchicalEncoder.adjoint ∘ₗ clusterTwoHierarchicalEncoder = LinearMap.id :=
  localClusterDecoder_comp_localClusterEncoder (isNormalizedState_espClusterPrefix 1)
    adjoint_comp_clusterTwoSuffixEncoder

/-- The Cluster 1 hierarchical encoder $\widehat{C}_1$ has exact zero isometry error
$\epsilon_{\mathrm{iso}}(\widehat{C}_1) = 0$ (Table II, row $\widehat{C}_1$). -/
@[simp, grind =]
theorem isometryError_clusterOneHierarchicalEncoder :
    isometryError clusterOneHierarchicalEncoder = 0 :=
  isometryError_localClusterEncoder_eq_zero (isNormalizedState_espClusterPrefix 0)
    adjoint_comp_clusterOneSuffixEncoder

/-- The Cluster 2 hierarchical encoder $\widehat{C}_2$ has exact zero isometry error
$\epsilon_{\mathrm{iso}}(\widehat{C}_2) = 0$ (Table II, row $\widehat{C}_2$). -/
@[simp, grind =]
theorem isometryError_clusterTwoHierarchicalEncoder :
    isometryError clusterTwoHierarchicalEncoder = 0 :=
  isometryError_localClusterEncoder_eq_zero (isNormalizedState_espClusterPrefix 1)
    adjoint_comp_clusterTwoSuffixEncoder

/-- Every Cluster 1 node state $|v_{i, 1}\rangle$ ($i \in \mathrm{Fin}\,7$) in Table I achieves unit
recovery fidelity $F(v_{i, 1}) = 1$ under $\widehat{C}_1$. -/
theorem recoveryFidelity_clusterOneState (i : Fin 7) :
    recoveryFidelity clusterOneHierarchicalEncoder (clusterOneState i) = 1 :=
  recoveryFidelity_localClusterEncoder_eq_one (isNormalizedState_espClusterPrefix 0)
    adjoint_comp_clusterOneSuffixEncoder (isNormalizedState_clusterOneState i)

/-- Every Cluster 2 node state $|v_{i, 2}\rangle$ ($i \in \mathrm{Fin}\,5$) in Table I achieves unit
recovery fidelity $F(v_{i, 2}) = 1$ under $\widehat{C}_2$. -/
theorem recoveryFidelity_clusterTwoState (i : Fin 5) :
    recoveryFidelity clusterTwoHierarchicalEncoder (clusterTwoState i) = 1 :=
  recoveryFidelity_localClusterEncoder_eq_one (isNormalizedState_espClusterPrefix 1)
    adjoint_comp_clusterTwoSuffixEncoder (isNormalizedState_clusterTwoState i)

/-- The Cluster 3 ESP state $|v_{13}\rangle = |v_{\mathrm{e}, 3}\rangle$ in Table I achieves unit
recovery fidelity $F(v_{13}) = 1$ under the prefix encoder $K$. -/
theorem recoveryFidelity_clusterThreeEsp :
    recoveryFidelity espPrefixEncoder (espState 2) = 1 :=
  recoveryFidelity_eq_one adjoint_comp_espPrefixEncoder (isNormalizedState_espState 2)

/-- **Cross-cluster codeword orthogonality**: for any suffix encoders $S_1, S_2$ and any source
states $u \in V_1, w \in V_2$, hierarchical encoding with the Cluster 1 prefix
`espClusterPrefix 0` and Cluster 2 prefix `espClusterPrefix 1` produces orthogonal address
codewords. -/
theorem inner_localClusterEncoder_espClusterPrefix_zero_one
    {I_s V₁ V₂ : Type*} [Fintype I_s]
    [NormedAddCommGroup V₁] [InnerProductSpace ℂ V₁]
    [NormedAddCommGroup V₂] [InnerProductSpace ℂ V₂]
    (S₁ : V₁ →ₗ[ℂ] EuclideanSpace ℂ I_s) (S₂ : V₂ →ₗ[ℂ] EuclideanSpace ℂ I_s)
    (u : V₁) (w : V₂) :
    ⟪localClusterEncoder (espClusterPrefix 0) S₁ u,
      localClusterEncoder (espClusterPrefix 1) S₂ w⟫_ℂ = 0 :=
  inner_localClusterEncoder_of_inner_eq_zero inner_espClusterPrefix_zero_one S₁ S₂ u w

/-- Any state $u \in \mathbb{C}^4$ encoded in Cluster 1 by $\widehat{C}_1$ and any state
$w \in \mathbb{C}^4$ encoded in Cluster 2 by $\widehat{C}_2$ are mutually orthogonal. -/
@[simp, grind =]
theorem inner_clusterOneHierarchicalEncoder_clusterTwoHierarchicalEncoder
    (u w : EuclideanSpace ℂ (Fin 4)) :
    ⟪clusterOneHierarchicalEncoder u, clusterTwoHierarchicalEncoder w⟫_ℂ = 0 :=
  inner_localClusterEncoder_espClusterPrefix_zero_one
    clusterOneSuffixEncoder clusterTwoSuffixEncoder u w

/-- Even when the exact same source state $|v\rangle \in \mathbb{C}^4$ is prepared in both Cluster 1
and Cluster 2 (such as $|00\rangle, |01\rangle, |10\rangle, |11\rangle$, or
$\frac{1}{\sqrt{2}}(|01\rangle + |11\rangle)$ in Table I), their hierarchical codewords
$\widehat{C}_1|v\rangle$ and $\widehat{C}_2|v\rangle$ are orthogonal. -/
theorem inner_clusterOneHierarchicalEncoder_clusterTwoHierarchicalEncoder_self
    (v : EuclideanSpace ℂ (Fin 4)) :
    ⟪clusterOneHierarchicalEncoder v, clusterTwoHierarchicalEncoder v⟫_ℂ = 0 :=
  inner_clusterOneHierarchicalEncoder_clusterTwoHierarchicalEncoder v v

/-- Any normalized source state $|v\rangle \in \mathbb{C}^4$ prepared in both Cluster 1 and
Cluster 2 is mapped to distinct hierarchical address codewords
$\widehat{C}_1|v\rangle \ne \widehat{C}_2|v\rangle$. -/
theorem clusterOneHierarchicalEncoder_ne_clusterTwoHierarchicalEncoder
    {v : EuclideanSpace ℂ (Fin 4)} (hv : IsNormalizedState v) :
    clusterOneHierarchicalEncoder v ≠ clusterTwoHierarchicalEncoder v := by
  intro heq
  have hinner : ⟪clusterOneHierarchicalEncoder v, clusterTwoHierarchicalEncoder v⟫_ℂ = 0 :=
    inner_clusterOneHierarchicalEncoder_clusterTwoHierarchicalEncoder_self v
  rw [← heq, clusterOneHierarchicalEncoder_def,
    inner_localClusterEncoder (isNormalizedState_espClusterPrefix 0)
      adjoint_comp_clusterOneSuffixEncoder, hv.inner_self_eq_one] at hinner
  exact one_ne_zero hinner

/-- Prefix assignment `Fin 2 → EuclideanSpace ℂ (Fin 2)` for the two multi-node clusters (Cluster 1
and Cluster 2) in Table II. -/
@[expose, nolint defsWithUnderscore] def twoClusterPrefix : Fin 2 → EuclideanSpace ℂ (Fin 2)
  | 0 => espClusterPrefix 0
  | 1 => espClusterPrefix 1

/-- The encoded cluster prefix states $\{|\kappa_1\rangle, |\kappa_2\rangle\}$ of Clusters 1 and 2
form an orthonormal family in $\mathbb{C}^2$. -/
theorem orthonormal_twoClusterPrefix : Orthonormal ℂ twoClusterPrefix := by
  refine ⟨fun j ↦ ?_, fun i j hij ↦ ?_⟩
  · fin_cases j
    · exact (isNormalizedState_iff _).mp (isNormalizedState_espClusterPrefix 0)
    · exact (isNormalizedState_iff _).mp (isNormalizedState_espClusterPrefix 1)
  · fin_cases i <;> fin_cases j
    · exact False.elim (hij rfl)
    · exact inner_espClusterPrefix_zero_one
    · rw [← inner_conj_symm]
      change conj ⟪espClusterPrefix 0, espClusterPrefix 1⟫_ℂ = 0
      rw [inner_espClusterPrefix_zero_one, map_zero]
    · exact False.elim (hij rfl)

/-- Suffix encoder family $(S_1, S_2)$ for Clusters 1 and 2. -/
@[expose] def twoClusterSuffix : (j : Fin 2) → EuclideanSpace ℂ (Fin 4) →ₗ[ℂ] BoundedFockSpace 3
  | 0 => clusterOneSuffixEncoder
  | 1 => clusterTwoSuffixEncoder

/-- Each suffix encoder in `twoClusterSuffix` satisfies $S_j^\dagger S_j = I_{\mathbb{C}^4}$. -/
theorem adjoint_comp_twoClusterSuffix (j : Fin 2) :
    (twoClusterSuffix j).adjoint ∘ₗ twoClusterSuffix j = LinearMap.id := by
  fin_cases j
  · exact adjoint_comp_clusterOneSuffixEncoder
  · exact adjoint_comp_clusterTwoSuffixEncoder

/-- Combined-space global hierarchical encoder $\widehat{C} = \widehat{C}_1 + \widehat{C}_2$
mapping $\mathcal{V}_1 \oplus \mathcal{V}_2 \cong \mathbb{C}^4 \oplus \mathbb{C}^4$ into the shared
prefix-suffix address space $\mathcal{A}_{\mathrm{e}} \otimes \mathcal{A}_{\mathrm{s}}$ (Table II,
row $\widehat{C}$). -/
@[expose, nolint defsWithUnderscore] def twoClusterCombinedEncoder :
    PiLp 2 (fun _ : Fin 2 ↦ EuclideanSpace ℂ (Fin 4)) →ₗ[ℂ]
      PrefixSuffixSpace (Fin 2) (BoundedBitstring 3) :=
  hierarchicalCombinedEncoder twoClusterPrefix twoClusterSuffix

/-- Direct-sum global hierarchical encoder $\widehat{C}_{\oplus} = \widehat{C}_1 \oplus
\widehat{C}_2$ for Clusters 1 and 2. -/
@[expose, nolint defsWithUnderscore] def twoClusterDirectSumEncoder :
    PiLp 2 (fun _ : Fin 2 ↦ EuclideanSpace ℂ (Fin 4)) →ₗ[ℂ]
      PiLp 2 (fun _ : Fin 2 ↦ PrefixSuffixSpace (Fin 2) (BoundedBitstring 3)) :=
  hierarchicalDirectSumEncoder twoClusterPrefix twoClusterSuffix

/-- The combined-space hierarchical encoder $\widehat{C}$ is an exact isometry:
$\widehat{C}^\dagger \widehat{C} = I_{\mathcal{V}_1 \oplus \mathcal{V}_2}$. -/
@[simp, grind =]
theorem adjoint_comp_twoClusterCombinedEncoder :
    twoClusterCombinedEncoder.adjoint ∘ₗ twoClusterCombinedEncoder = LinearMap.id :=
  hierarchicalCombinedDecoder_comp_hierarchicalCombinedEncoder
    orthonormal_twoClusterPrefix adjoint_comp_twoClusterSuffix

/-- The combined-space hierarchical encoder $\widehat{C}$ has exact zero isometry error
$\epsilon_{\mathrm{iso}}(\widehat{C}) = 0$ (Table II, row $\widehat{C}$). -/
@[simp, grind =]
theorem isometryError_twoClusterCombinedEncoder :
    isometryError twoClusterCombinedEncoder = 0 :=
  isometryError_hierarchicalCombinedEncoder_eq_zero
    orthonormal_twoClusterPrefix adjoint_comp_twoClusterSuffix

/-- The direct-sum hierarchical encoder $\widehat{C}_{\oplus} = \widehat{C}_1 \oplus \widehat{C}_2$
has exact zero isometry error $\epsilon_{\mathrm{iso}}(\widehat{C}_{\oplus}) = 0$. -/
@[simp, grind =]
theorem isometryError_twoClusterDirectSumEncoder :
    isometryError twoClusterDirectSumEncoder = 0 :=
  isometryError_hierarchicalDirectSumEncoder_eq_zero
    (fun j ↦ (isNormalizedState_iff _).mpr (orthonormal_twoClusterPrefix.1 j))
    adjoint_comp_twoClusterSuffix

end HierarchicalEvaluation

attribute [nolint defsWithUnderscore]
  espSourceDensity espVisibleSource espEigenNorm espEigenvec espPrefixEncoder clusterOneState
  clusterOneVisibleSource clusterOneSourceDensity clusterTwoState clusterOneDensityMatrix
  clusterTwoVisibleSource clusterTwoSourceDensity clusterTwoDensityMatrix clusterTwoEigenvec
  clusterOneEigenBasis clusterOneSuffixEncoder clusterTwoSuffixEncoder twoClusterSuffix

end Papers.arxiv_2607_23510

end
