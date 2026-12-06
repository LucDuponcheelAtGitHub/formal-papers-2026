module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vydhourie Thiyageswaran, Alex Kokot,
   Jennifer Brennan, Marina Meilă, Christina Lee Yu, Maryam Fazel, "Optimal Design under
   Interference, Homophily, and Robustness Trade-offs", arXiv:2601.17145 (v3),
   https://arxiv.org/abs/2601.17145. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_17145.GSWGuarantees
public import Papers.arxiv_2601_17145.MSEGeneralizations
public import Papers.arxiv_2601_17145.MinBisection
public import Papers.arxiv_2601_17145.StructuralIdentities

import Mathlib.Probability.Independence.Basic

/-!
# Non-Degenerate `Fin 4` Witnesses and Source Discrepancy Counterexamples

Provides explicit, non-degenerate `Fin 4` joint-satisfiability witnesses for the main theorems of
`arXiv:2601.17145v3`, necessity witnesses for key hypotheses, and compiling `Fin 4` counterexamples
for the source discrepancies documented in `README.md#formalization-notes`.

## Main declarations

* **Explicit `Fin 4` graph families**: `completeFin4Weight`, `disconnFin4Weight`,
  `starFin4Weight`, `isConnectedLaplacian_completeFin4`, `boolVecToBinary`.
* **Non-degenerate `Fin 4` joint-satisfiability witnesses**:
  `witness_mse_bound_general_HT`, `witness_mse_bound_general_DiM`,
  `witness_approximation_bound_of_sdpMin`, `witness_mse_bound_gsw_sqrt`,
  `witness_raghavendra_tan_minBisection_cut_guarantee`.
* **Hypothesis-necessity witnesses and `Fin 4` discrepancy counterexamples**:
  `counterexample_prop_X_norm_covariance_min` (Proposition 7 normalization necessity),
  `counterexample_lemma_robustness_bd` (Lemma 20 conjugate-exponent necessity),
  `counterexample_thm_mse_bound_general_projection` (Theorem 12),
  `counterexample_neighborhood_interference_scaling` (Section 3, Example 2),
  `counterexample_neighborhood_interference_asymm` (Section 3, Example 2),
  `counterexample_thm_gsw_delta` (Theorem 9 and Appendix K),
  `counterexample_quad_interference_decomp` (Appendix F.3, Example 12),
  `counterexample_sdp_min_bisection_factor` (Appendix I.1),
  `counterexample_thm_mse_bound_general_HT_network_kernels` (Theorem 11),
  `counterexample_multi_kernel_swap` (Appendix F.1, Example 8),
  `counterexample_thm_mse_bound_general_HT_abs` (Theorem 10 and Appendix J.2--J.3),
  `counterexample_quad_interference_bound_abs` (Appendix F.3, Example 12),
  `counterexample_alg_gramschmidt_lambda_and_deriv` (Algorithm 2, Appendix D.2), and
  `counterexample_section_dim_sign_and_caste_ones` (Appendix I sign and `1 1ᵀ` scaling).

## Source correspondence

* `README.md#formalization-notes` and `arXiv:2601.17145v3` (`main.tex` Sections 3, 4.2, 5.1, 6.2;
  Appendices B, C.2, D.2, F.1--F.3, I, J.2--J.3, K, and `content/real_data_simulations.tex`).
-/

public section

noncomputable section

open Matrix MeasureTheory ProbabilityTheory
open scoped ENNReal MatrixOrder RealInnerProductSpace

namespace Papers.arxiv_2601_17145

local instance instNonUnitalCFCCounterexamples {ι : Type*} [Fintype ι] :
    NonUnitalContinuousFunctionalCalculus ℝ (Matrix ι ι ℝ) IsSelfAdjoint := by
  classical
  infer_instance

private lemma binaryToRademacher_apply_local {ι : Type*} (z : ι → ℝ) (i : ι) :
    binaryToRademacher z i = 2 * z i - 1 := rfl

private lemma bernoulliDesignRademacher_apply_local {ι : Type*} (ω : ι → Bool) (i : ι) :
    bernoulliDesignRademacher ω i = if ω i then 1 else -1 := rfl

private lemma weightedDegree_apply_local {ι : Type*} [Fintype ι] (W : Matrix ι ι ℝ) (i : ι) :
    weightedDegree W i = ∑ j, W i j := rfl

private lemma supportGraph_adj_local {ι : Type*} (W : Matrix ι ι ℝ) (hW : IsWeightedGraph W)
    (i j : ι) :
    (supportGraph W hW).Adj i j ↔ 0 < W i j := Iff.rfl

private lemma weightedLaplacian_eq_local {ι : Type*} [DecidableEq ι] [Fintype ι]
    (W : Matrix ι ι ℝ) :
    weightedLaplacian W = Matrix.diagonal (weightedDegree W) - W := rfl

private lemma secondMomentMatrix_apply_local {Ω ι : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (x : Ω → ι → ℝ) (i j : ι) :
    secondMomentMatrix P x i j = ∫ ω, x ω i * x ω j ∂P := rfl

private lemma horvitzThompsonEst_eq_local {ι : Type*} [Fintype ι] (p : ℝ) (z Y : ι → ℝ) :
    horvitzThompsonEst p z Y = dotProduct Y (horvitzThompsonWeights p z) := rfl

private lemma normRWLaplacian_eq_local {ι : Type*} [DecidableEq ι] [Fintype ι]
    (W : Matrix ι ι ℝ) :
    normRWLaplacian W = 1 - Matrix.diagonal (fun i ↦ (weightedDegree W i)⁻¹) * W := rfl

private lemma diffInMeansEst_eq_local {ι : Type*} [Fintype ι] (n₁ n₀ : ℝ) (z Y : ι → ℝ) :
    diffInMeansEst n₁ n₀ z Y = dotProduct Y (fun i ↦ z i / n₁ - (1 - z i) / n₀) := rfl

private lemma potentialOutcome_apply_local {ι : Type*} (α φ : ι → ℝ) (s : (ι → ℝ) → ι → ℝ)
    (z : ι → ℝ) (i : ι) : potentialOutcome α φ s z i = α i + φ i * z i + s z i := rfl

private lemma gswOptimalLambda_eq_local (a b : ℝ) :
    gswOptimalLambda a b = Real.sqrt b / (Real.sqrt a + Real.sqrt b) := rfl

/-! ### 1. Explicit `Fin 4` Graph Families and Binary Conversion -/

section Fin4Graphs

/-- Convert a Boolean assignment `ω : ι → Bool` to a binary `{0, 1}` vector. -/
@[expose] def boolVecToBinary {ι : Type*} (ω : ι → Bool) : ι → ℝ :=
  fun i ↦ if ω i then 1 else 0

/-- Definitional unfolding of `boolVecToBinary`. -/
theorem boolVecToBinary_def {ι : Type*} (ω : ι → Bool) :
    boolVecToBinary ω = fun i ↦ if ω i then 1 else 0 := rfl

@[simp] theorem boolVecToBinary_apply {ι : Type*} (ω : ι → Bool) (i : ι) :
    boolVecToBinary ω i = if ω i then 1 else 0 := rfl

private lemma isBinaryVec_boolVecToBinary {ι : Type*} (ω : ι → Bool) :
    IsBinaryVec (boolVecToBinary ω) := by
  intro i
  cases ω i <;> simp

private lemma binaryToRademacher_boolVecToBinary {ι : Type*} (ω : ι → Bool) :
    binaryToRademacher (boolVecToBinary ω) = bernoulliDesignRademacher ω := by
  ext i
  rw [binaryToRademacher_apply_local, bernoulliDesignRademacher_apply_local]
  cases h : ω i
  · simp [h]
  · simp [h]; norm_num

/-- Unit-weight complete graph `K₄` on `Fin 4`. -/
@[expose] def completeFin4Weight : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j ↦ if i = j then 0 else 1

/-- Definitional unfolding of `completeFin4Weight`. -/
theorem completeFin4Weight_def :
    completeFin4Weight = Matrix.of fun i j : Fin 4 ↦ if i = j then 0 else 1 := rfl

@[simp] theorem completeFin4Weight_apply (i j : Fin 4) :
    completeFin4Weight i j = if i = j then 0 else 1 := rfl

/-- `completeFin4Weight` is a valid undirected weighted graph. -/
theorem isWeightedGraph_completeFin4 : IsWeightedGraph completeFin4Weight := by
  refine ⟨?_, fun i j ↦ ?_, fun i ↦ by simp⟩
  · ext i j
    simp [Matrix.transpose_apply, eq_comm]
  · simp only [completeFin4Weight_apply]
    split_ifs <;> norm_num

/-- Every vertex in `K₄` has weighted degree `3`. -/
theorem weightedDegree_completeFin4 (i : Fin 4) :
    weightedDegree completeFin4Weight i = 3 := by
  rw [weightedDegree_apply_local]
  fin_cases i <;> simp [Fin.sum_univ_four] <;> norm_num

/-- `K₄` has a connected graph Laplacian. -/
theorem isConnectedLaplacian_completeFin4 :
    IsConnectedLaplacian (weightedLaplacian completeFin4Weight) := by
  refine isConnectedLaplacian_of_connected isWeightedGraph_completeFin4 ?_
  refine SimpleGraph.Connected.mk fun i j ↦ ?_
  by_cases hij : i = j
  · subst hij; exact SimpleGraph.Reachable.refl i
  · exact SimpleGraph.Adj.reachable
      ((supportGraph_adj_local completeFin4Weight isWeightedGraph_completeFin4 i j).mpr
        (by simp [completeFin4Weight_apply, hij]))

/-- Disconnected 2-component graph `K₂ ⊔ K₂` on `Fin 4` with edges `{0, 1}` and `{2, 3}`. -/
@[expose] def disconnFin4Weight : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j ↦ if i.1 / 2 = j.1 / 2 ∧ i ≠ j then 1 else 0

/-- Definitional unfolding of `disconnFin4Weight`. -/
theorem disconnFin4Weight_def :
    disconnFin4Weight = Matrix.of fun i j : Fin 4 ↦ if i.1 / 2 = j.1 / 2 ∧ i ≠ j then 1 else 0 :=
  rfl

@[simp] theorem disconnFin4Weight_apply (i j : Fin 4) :
    disconnFin4Weight i j = if i.1 / 2 = j.1 / 2 ∧ i ≠ j then 1 else 0 := rfl

/-- `disconnFin4Weight` is a valid undirected weighted graph. -/
theorem isWeightedGraph_disconnFin4 : IsWeightedGraph disconnFin4Weight := by
  refine ⟨?_, fun i j ↦ ?_, fun i ↦ by simp⟩
  · ext i j
    simp only [Matrix.transpose_apply, disconnFin4Weight_apply]
    split_ifs with h1 h2 h2
    · rfl
    · exact absurd ⟨h1.1.symm, h1.2.symm⟩ h2
    · exact absurd ⟨h2.1.symm, h2.2.symm⟩ h1
    · rfl
  · simp only [disconnFin4Weight_apply]
    split_ifs <;> norm_num

/-- The first-component indicator vector `![1, 1, 0, 0]` lies in `ker(L(K₂ ⊔ K₂))`. -/
theorem weightedLaplacian_disconnFin4_mulVec_comp0 :
    weightedLaplacian disconnFin4Weight *ᵥ (![1, 1, 0, 0] : Fin 4 → ℝ) = 0 := by
  have hwd : weightedDegree disconnFin4Weight = fun _ : Fin 4 ↦ (1 : ℝ) := by
    ext j
    rw [weightedDegree_apply_local]
    fin_cases j <;> simp [-Finset.sum_boole, Fin.sum_univ_four]
  rw [weightedLaplacian_eq_local, hwd]
  ext i
  fin_cases i <;>
    simp [-Finset.sum_boole, Matrix.mulVec, dotProduct, Fin.sum_univ_four]

/-- `![1, 1, 0, 0]` also lies in `ker(L(K₂ ⊔ K₂)†)`. -/
theorem covariancePseudoInverse_disconnFin4_mulVec_comp0 :
    (weightedLaplacian disconnFin4Weight).covariancePseudoInverse *ᵥ
      (![1, 1, 0, 0] : Fin 4 → ℝ) = 0 :=
  (covariancePseudoInverse_mulVec_eq_zero_iff
    (posSemidef_weightedLaplacian isWeightedGraph_disconnFin4) _).mpr
    weightedLaplacian_disconnFin4_mulVec_comp0

/-- Star graph `K_{1,3}` on `Fin 4` centered at vertex `0`. -/
@[expose] def starFin4Weight : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j ↦ if (i = 0 ∧ j ≠ 0) ∨ (j = 0 ∧ i ≠ 0) then 1 else 0

/-- Definitional unfolding of `starFin4Weight`. -/
theorem starFin4Weight_def :
    starFin4Weight =
      Matrix.of fun i j : Fin 4 ↦ if (i = 0 ∧ j ≠ 0) ∨ (j = 0 ∧ i ≠ 0) then 1 else 0 := rfl

@[simp] theorem starFin4Weight_apply (i j : Fin 4) :
    starFin4Weight i j = if (i = 0 ∧ j ≠ 0) ∨ (j = 0 ∧ i ≠ 0) then 1 else 0 := rfl

/-- `starFin4Weight` is a valid undirected weighted graph. -/
theorem isWeightedGraph_starFin4 : IsWeightedGraph starFin4Weight := by
  refine ⟨?_, fun i j ↦ ?_, fun i ↦ by simp⟩
  · ext i j
    simp [Matrix.transpose_apply, or_comm]
  · simp only [starFin4Weight_apply]
    split_ifs <;> norm_num

/-- Every vertex in `K_{1,3}` has strictly positive weighted degree. -/
theorem weightedDegree_starFin4_pos (i : Fin 4) :
    0 < weightedDegree starFin4Weight i := by
  rw [weightedDegree_apply_local]
  fin_cases i
  · simp [Fin.sum_univ_four]; norm_num
  · simp
  · simp
  · simp

private lemma integral_prod_bernoulliDesign_half (hp : (1 / 2 : ℝ) ∈ Set.Icc 0 1)
    (S : Finset (Fin 4)) :
    ∫ ω : Fin 4 → Bool, (∏ i ∈ S, bernoulliDesignRademacher ω i)
      ∂(bernoulliDesignMeasure (ι := Fin 4) (1 / 2) hp) = if S = ∅ then 1 else 0 := by
  let g : Fin 4 → Bool → ℝ := fun i b ↦ if i ∈ S then (if b then 1 else -1) else 1
  have hprod : (fun ω : Fin 4 → Bool ↦ ∏ i ∈ S, bernoulliDesignRademacher ω i) =
      fun ω ↦ ∏ i : Fin 4, g i (ω i) := by
    ext ω
    rw [← Finset.prod_subset (Finset.subset_univ S) fun i _ hi ↦ by simp [g, hi]]
    exact Finset.prod_congr rfl fun i hi ↦ by
      rw [bernoulliDesignRademacher_apply_local]; simp [g, hi]
  rw [hprod, integral_prod_bernoulliDesignMeasure (1 / 2) hp g]
  by_cases hS : S = ∅
  · subst hS
    simp [g]
  · obtain ⟨i₀, hi₀⟩ := Finset.nonempty_iff_ne_empty.mpr hS
    have hite : (if S = ∅ then (1 : ℝ) else 0) = 0 := by simp [hS]
    rw [hite]
    refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
    simp [g, hi₀]
    norm_num

private lemma prod_bernoulliDesignRademacher_01 (ω : Fin 4 → Bool) :
    ∏ i ∈ ({0, 1} : Finset (Fin 4)), bernoulliDesignRademacher ω i =
      bernoulliDesignRademacher ω 0 * bernoulliDesignRademacher ω 1 := by
  simp [Finset.prod_insert]

private lemma prod_bernoulliDesignRademacher_23 (ω : Fin 4 → Bool) :
    ∏ i ∈ ({2, 3} : Finset (Fin 4)), bernoulliDesignRademacher ω i =
      bernoulliDesignRademacher ω 2 * bernoulliDesignRademacher ω 3 := by
  simp [Finset.prod_insert]

private lemma prod_bernoulliDesignRademacher_0123 (ω : Fin 4 → Bool) :
    ∏ i ∈ ({0, 1, 2, 3} : Finset (Fin 4)), bernoulliDesignRademacher ω i =
      bernoulliDesignRademacher ω 0 * bernoulliDesignRademacher ω 1 *
        bernoulliDesignRademacher ω 2 * bernoulliDesignRademacher ω 3 := by
  simp [Finset.prod_insert, mul_assoc]

private lemma integrable_prod_bernoulliDesign_half (hp : (1 / 2 : ℝ) ∈ Set.Icc 0 1)
    (S : Finset (Fin 4)) :
    Integrable (fun ω : Fin 4 → Bool ↦ ∏ i ∈ S, bernoulliDesignRademacher ω i)
      (bernoulliDesignMeasure (ι := Fin 4) (1 / 2) hp) := by
  have : IsProbabilityMeasure (bernoulliDesignMeasure (ι := Fin 4) (1 / 2) hp) :=
    isProbabilityMeasure_bernoulliDesignMeasure (1 / 2) hp
  have hprops := bernoulliDesignMeasure_properties (ι := Fin 4) (1 / 2) hp
  refine Integrable.of_bound (Measurable.of_discrete).aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_eq_abs]
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, abs_mul]
    have ha1 : |bernoulliDesignRademacher ω a| = 1 := by
      rcases hprops.1 ω a with h | h <;> simp [h]
    rw [ha1, one_mul]
    exact ih

private lemma integral_bernoulli_quarter_combo (hp : (1 / 2 : ℝ) ∈ Set.Icc 0 1)
    (c₁ c₂ c₃ : ℝ) :
    ∫ ω : Fin 4 → Bool,
        ((1 / 4 : ℝ) +
          c₁ * (∏ i ∈ ({0, 1} : Finset (Fin 4)), bernoulliDesignRademacher ω i) +
          c₂ * (∏ i ∈ ({2, 3} : Finset (Fin 4)), bernoulliDesignRademacher ω i) +
          c₃ * (∏ i ∈ ({0, 1, 2, 3} : Finset (Fin 4)), bernoulliDesignRademacher ω i))
      ∂(bernoulliDesignMeasure (ι := Fin 4) (1 / 2) hp) = 1 / 4 := by
  let P := bernoulliDesignMeasure (ι := Fin 4) (1 / 2) hp
  have : IsProbabilityMeasure P := isProbabilityMeasure_bernoulliDesignMeasure (1 / 2) hp
  have hi01 : Integrable (fun ω : Fin 4 → Bool ↦
      c₁ * ∏ i ∈ ({0, 1} : Finset (Fin 4)), bernoulliDesignRademacher ω i) P :=
    (integrable_prod_bernoulliDesign_half hp {0, 1}).const_mul c₁
  have hi23 : Integrable (fun ω : Fin 4 → Bool ↦
      c₂ * ∏ i ∈ ({2, 3} : Finset (Fin 4)), bernoulliDesignRademacher ω i) P :=
    (integrable_prod_bernoulliDesign_half hp {2, 3}).const_mul c₂
  have hi0123 : Integrable (fun ω : Fin 4 → Bool ↦
      c₃ * ∏ i ∈ ({0, 1, 2, 3} : Finset (Fin 4)), bernoulliDesignRademacher ω i) P :=
    (integrable_prod_bernoulliDesign_half hp {0, 1, 2, 3}).const_mul c₃
  have hs1 : Integrable (fun ω : Fin 4 → Bool ↦
      (1 / 4 : ℝ) + c₁ * ∏ i ∈ ({0, 1} : Finset (Fin 4)), bernoulliDesignRademacher ω i) P :=
    (integrable_const (1 / 4 : ℝ)).add hi01
  have hs2 : Integrable (fun ω : Fin 4 → Bool ↦
      (1 / 4 : ℝ) + c₁ * ∏ i ∈ ({0, 1} : Finset (Fin 4)), bernoulliDesignRademacher ω i +
      c₂ * ∏ i ∈ ({2, 3} : Finset (Fin 4)), bernoulliDesignRademacher ω i) P :=
    hs1.add hi23
  rw [integral_add hs2 hi0123, integral_add hs1 hi23,
    integral_add (integrable_const (1 / 4 : ℝ)) hi01, integral_const, probReal_univ, smul_eq_mul,
    one_mul, integral_const_mul, integral_prod_bernoulliDesign_half hp {0, 1},
    integral_const_mul, integral_prod_bernoulliDesign_half hp {2, 3},
    integral_const_mul, integral_prod_bernoulliDesign_half hp {0, 1, 2, 3}]
  norm_num

private lemma boolVecToBinary_eq_rademacher (ω : Fin 4 → Bool) (i : Fin 4) :
    boolVecToBinary ω i = (bernoulliDesignRademacher ω i + 1) / 2 := by
  rw [boolVecToBinary_apply, bernoulliDesignRademacher_apply_local]
  cases ω i <;> norm_num

private lemma horvitzThompsonEst_half_fin4 (ω : Fin 4 → Bool) (Y : Fin 4 → ℝ) :
    horvitzThompsonEst (1 / 2) (boolVecToBinary ω) Y =
      (1 / 2 : ℝ) * dotProduct Y (bernoulliDesignRademacher ω) := by
  have hw : horvitzThompsonWeights (1 / 2) (boolVecToBinary ω) =
      fun i ↦ (1 / 2 : ℝ) * bernoulliDesignRademacher ω i := by
    ext i
    change boolVecToBinary ω i / ((1 / 2 : ℝ) * 4) -
        (1 - boolVecToBinary ω i) / ((1 - 1 / 2 : ℝ) * 4) =
      (1 / 2 : ℝ) * bernoulliDesignRademacher ω i
    rw [boolVecToBinary_eq_rademacher ω i]
    ring
  rw [horvitzThompsonEst_eq_local, hw]
  simp only [dotProduct, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

end Fin4Graphs

/-! ### 2. Non-Degenerate `Fin 4` Joint-Satisfiability Witnesses -/

section JointSatisfiabilityWitnesses

/-- **Joint satisfiability witness for `mse_bound_general_HT` and `mse_bound_general_HT_short`**:
on `K₄` (`Fin 4`) with `p = 1 / 4`, `q = 2`, `η = 16`, `γ = 12`, `κ = 4`, `δ = 1`, non-zero
homophilous vectors `hα = hφ = ![1, -1, 0, 0]`, non-zero interference `s(z) = (z 0 - z 1) • L z`,
and independent Bernoulli(`1 / 4`) noise `εα, εφ`, every hypothesis holds simultaneously. -/
theorem witness_mse_bound_general_HT :
    let L := weightedLaplacian completeFin4Weight
    let hp : (1 / 4 : ℝ) ∈ Set.Icc 0 1 := ⟨by norm_num, by norm_num⟩
    let P_base := bernoulliDesignMeasure (ι := Fin 4) (1 / 4) hp
    let P := P_base.prod (P_base.prod P_base)
    let z : (Fin 4 → Bool) × (Fin 4 → Bool) × (Fin 4 → Bool) → Fin 4 → ℝ :=
      fun ω ↦ boolVecToBinary ω.1
    let hvec : Fin 4 → ℝ := ![1, -1, 0, 0]
    let εα : (Fin 4 → Bool) × (Fin 4 → Bool) × (Fin 4 → Bool) → Fin 4 → ℝ :=
      fun ω ↦ bernoulliDesignRademacher ω.2.1
    let εφ : (Fin 4 → Bool) × (Fin 4 → Bool) × (Fin 4 → Bool) → Fin 4 → ℝ :=
      fun ω ↦ bernoulliDesignRademacher ω.2.2
    let s : (Fin 4 → ℝ) → Fin 4 → ℝ := fun z' ↦ (z' 0 - z' 1) • (L *ᵥ z')
    IsConnectedLaplacian L ∧
    (∀ ω, IsBinaryVec (z ω)) ∧
    (∀ i, ∫ ω, z ω i ∂P = 1 / 4) ∧
    IsHomophilous L 16 hvec ∧
    dotProduct hvec (onesVec (Fin 4)) = 0 ∧
    matrixSchattenNorm 2 (secondMomentMatrix P εα) ≤ 4 ∧
    matrixSchattenNorm 2 (secondMomentMatrix P εφ) ≤ 4 ∧
    s 0 = 0 ∧ s (onesVec (Fin 4)) = 0 ∧ IsInterferent L 12 s ∧
    (∀ ω, |dotProduct (s (z ω)) ((1 / (Fintype.card (Fin 4) : ℝ)) • onesVec (Fin 4))| ≤
      Real.sqrt 1) := by
  intro L hp P_base P z hvec εα εφ s
  have : IsProbabilityMeasure P_base := isProbabilityMeasure_bernoulliDesignMeasure (1 / 4) hp
  have hprops := bernoulliDesignMeasure_properties (ι := Fin 4) (1 / 4) hp
  have hL : IsConnectedLaplacian L := isConnectedLaplacian_completeFin4
  have hz_bin : ∀ ω, IsBinaryVec (z ω) := fun ω ↦ isBinaryVec_boolVecToBinary ω.1
  have hz_mean : ∀ i : Fin 4, ∫ ω, z ω i ∂P = 1 / 4 := by
    intro i
    have hpt : (fun ω : (Fin 4 → Bool) × (Fin 4 → Bool) × (Fin 4 → Bool) ↦ z ω i) =
        fun ω ↦ (bernoulliDesignRademacher ω.1 i + 1) / 2 := by
      ext ω
      rw [bernoulliDesignRademacher_apply_local]
      cases h : ω.1 i <;> simp [z, h]
    have hint1 : Integrable (fun ω : Fin 4 → Bool ↦ bernoulliDesignRademacher ω i) P_base :=
      Integrable.of_bound (hprops.2.1 i).aestronglyMeasurable 1
        (Filter.Eventually.of_forall fun ω ↦ by
          rcases hprops.1 ω i with h | h <;> simp [h])
    rw [hpt, integral_fun_fst (fun ω₁ : Fin 4 → Bool ↦ (bernoulliDesignRademacher ω₁ i + 1) / 2),
      integral_div, integral_add hint1 (integrable_const 1), hprops.2.2.1 i, integral_const,
      probReal_univ, smul_eq_mul, one_mul]
    norm_num
  have hh_hom : IsHomophilous L 16 hvec := by
    have hwd : weightedDegree completeFin4Weight = fun _ : Fin 4 ↦ (3 : ℝ) :=
      funext weightedDegree_completeFin4
    change dotProduct hvec (L *ᵥ hvec) ≤ 16
    dsimp only [L]
    rw [weightedLaplacian_eq_local, hwd]
    simp [hvec, completeFin4Weight, dotProduct, Matrix.mulVec, Fin.sum_univ_four]
    norm_num
  have hh0 : dotProduct hvec (onesVec (Fin 4)) = 0 := by
    simp [hvec, dotProduct, onesVec_apply, Fin.sum_univ_four]
  have hsec_bound : ∀ {f : (Fin 4 → Bool) × (Fin 4 → Bool) × (Fin 4 → Bool) → Fin 4 → ℝ}
      (hf : ∀ ω, IsRademacherVec (f ω)) (hfm : ∀ i, Measurable (fun ω ↦ f ω i)),
      matrixSchattenNorm 2 (secondMomentMatrix P f) ≤ 4 := by
    intro f hf hfm
    have hflp : ∀ i, MemLp (fun ω ↦ f ω i) 2 P := fun i ↦
      MemLp.of_bound (hfm i).aestronglyMeasurable 1
        (Filter.Eventually.of_forall fun ω ↦ by rcases hf ω i with h | h <;> simp [h])
    have hpsd := posSemidef_secondMomentMatrix hflp
    have hsq := matrixSchattenNorm_two_sq_of_isHermitian hpsd.isHermitian
    have htr : (secondMomentMatrix P f * secondMomentMatrix P f).trace ≤ 16 := by
      have hentry : ∀ i j : Fin 4, |secondMomentMatrix P f i j| ≤ 1 := by
        intro i j
        rw [secondMomentMatrix_apply_local, ← Real.norm_eq_abs]
        calc ‖∫ ω, f ω i * f ω j ∂P‖
            ≤ ∫ ω, ‖f ω i * f ω j‖ ∂P := norm_integral_le_integral_norm _
          _ ≤ ∫ _, (1 : ℝ) ∂P := by
              refine integral_mono ((hflp i).integrable_mul (hflp j)).norm (integrable_const 1)
                fun ω ↦ ?_
              rw [Real.norm_eq_abs, abs_mul]
              have hi : |f ω i| ≤ 1 := by rcases hf ω i with h | h <;> simp [h]
              have hj : |f ω j| ≤ 1 := by rcases hf ω j with h | h <;> simp [h]
              nlinarith [abs_nonneg (f ω i), abs_nonneg (f ω j)]
          _ = 1 := by simp
      have hsq_le : ∀ a b : Fin 4,
          secondMomentMatrix P f a b * secondMomentMatrix P f b a ≤ 1 := by
        intro a b
        have hsym : secondMomentMatrix P f b a = secondMomentMatrix P f a b := by
          simpa [Matrix.IsHermitian] using congrFun (congrFun hpsd.isHermitian a) b
        rw [hsym, ← sq]
        nlinarith [abs_le.mp (hentry a b)]
      calc (secondMomentMatrix P f * secondMomentMatrix P f).trace
          = ∑ i : Fin 4, ∑ j : Fin 4, secondMomentMatrix P f i j * secondMomentMatrix P f j i := by
              simp [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
        _ ≤ ∑ _i : Fin 4, ∑ _j : Fin 4, (1 : ℝ) :=
              Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hsq_le i j
        _ = 16 := by norm_num
    have hnn := matrixSchattenNorm_nonneg 2 (secondMomentMatrix P f)
    nlinarith
  have hs0 : s 0 = 0 := by simp [s]
  have hs1 : s (onesVec (Fin 4)) = 0 := by simp [s, onesVec_apply]
  have hs_int : IsInterferent L 12 s := by
    intro z' hz'
    have hquad_eq : dotProduct (s z') (L.covariancePseudoInverse *ᵥ s z') =
        (z' 0 - z' 1) ^ 2 * dotProduct z' (L *ᵥ z') := by
      simp only [s, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]
      rw [laplacian_quad_interference hL.1 z']
      ring
    have hz01 : (z' 0 - z' 1) ^ 2 ≤ 1 := by
      rcases hz' 0 with h0 | h0 <;> rcases hz' 1 with h1 | h1 <;> rw [h0, h1] <;> norm_num
    have hzLz : dotProduct z' (L *ᵥ z') ≤ 12 := by
      rw [quadForm_weightedLaplacian isWeightedGraph_completeFin4.1 z']
      have hterm : ∀ i j : Fin 4, completeFin4Weight i j * (z' i - z' j) ^ 2 ≤ 2 := by
        intro i j
        have hij : (z' i - z' j) ^ 2 ≤ 1 := by
          rcases hz' i with hi | hi <;> rcases hz' j with hj | hj <;> rw [hi, hj] <;> norm_num
        simp only [completeFin4Weight_apply]
        split_ifs <;> linarith
      simp only [Fin.sum_univ_four]
      linarith [hterm 0 0, hterm 0 1, hterm 0 2, hterm 0 3,
        hterm 1 0, hterm 1 1, hterm 1 2, hterm 1 3,
        hterm 2 0, hterm 2 1, hterm 2 2, hterm 2 3,
        hterm 3 0, hterm 3 1, hterm 3 2, hterm 3 3]
    have hL_nn : 0 ≤ dotProduct z' (L *ᵥ z') := by
      simpa [star_trivial] using hL.1.dotProduct_mulVec_nonneg z'
    rw [hquad_eq]
    nlinarith [sq_nonneg (z' 0 - z' 1)]
  have hs_mean : ∀ ω,
      |dotProduct (s (z ω)) ((1 / (Fintype.card (Fin 4) : ℝ)) • onesVec (Fin 4))| ≤
        Real.sqrt 1 := by
    intro ω
    have hLT : Lᵀ = L := Matrix.isHermitian_iff_isSymm.mp hL.1.isHermitian
    have horth : dotProduct (s (z ω)) ((1 / (Fintype.card (Fin 4) : ℝ)) • onesVec (Fin 4)) = 0 := by
      dsimp only [s]
      rw [dotProduct_smul, smul_dotProduct, dotProduct_mulVec_left, hLT,
        weightedLaplacian_mulVec_one completeFin4Weight, dotProduct_zero, smul_zero, smul_zero]
    rw [horth, abs_zero]
    exact Real.sqrt_nonneg 1
  exact ⟨hL, hz_bin, hz_mean, hh_hom, hh0,
    hsec_bound (fun ω ↦ hprops.1 ω.2.1) (fun i ↦ (hprops.2.1 i).comp measurable_snd.fst),
    hsec_bound (fun ω ↦ hprops.1 ω.2.2) (fun i ↦ (hprops.2.1 i).comp measurable_snd.snd),
    hs0, hs1, hs_int, hs_mean⟩

/-- **Joint satisfiability witness for `mse_bound_general_DiM` and `mse_bound_dim_symmetric`**:
on `K₄` (`Fin 4`), `completeRandomizationMeasure (Fin 4)` satisfies fixed group sizes `n₁ = n₀ = 2`
(`∑ i, z ω i = 2`), binary assignments, and full integrability. -/
theorem witness_mse_bound_general_DiM :
    let P := completeRandomizationMeasure (Fin 4)
    let z : {ω : Fin 4 → Bool // ω ∈ balancedBoolFinset (Fin 4)} → Fin 4 → ℝ :=
      fun ω ↦ boolVecToBinary ω.1
    IsConnectedLaplacian (weightedLaplacian completeFin4Weight) ∧
    (0 : ℝ) < 2 ∧
    (2 : ℝ) + 2 = (Fintype.card (Fin 4) : ℝ) ∧
    (∀ ω, IsBinaryVec (z ω)) ∧
    (∀ ω, ∑ i, z ω i = 2) ∧
    (∀ i, MemLp (fun ω ↦ binaryToRademacher (z ω) i) 2 P) := by
  intro P z
  refine ⟨isConnectedLaplacian_completeFin4, by norm_num, by norm_num,
    fun ω ↦ isBinaryVec_boolVecToBinary ω.1, fun ω ↦ ?_, fun i ↦ ?_⟩
  · have hcard : (Finset.univ.filter fun i : Fin 4 ↦ ω.1 i = true).card = 2 := by
      simpa using (Finset.mem_filter.mp ω.2).2
    have hpt : ∀ i : Fin 4, z ω i = if ω.1 i = true then (1 : ℝ) else 0 := fun i ↦ by
      cases h : ω.1 i <;> simp [z, h]
    simp_rw [hpt, Finset.sum_boole, hcard]
    norm_num
  · have : IsProbabilityMeasure P := isProbabilityMeasure_completeRandomizationMeasure
    have hmeas_z : Measurable
        (fun ω : {ω : Fin 4 → Bool // ω ∈ balancedBoolFinset (Fin 4)} ↦
          binaryToRademacher (z ω) i) := by
      have hpt : (fun ω : {ω : Fin 4 → Bool // ω ∈ balancedBoolFinset (Fin 4)} ↦
          binaryToRademacher (z ω) i) = fun ω ↦ if ω.1 i = true then (1 : ℝ) else -1 := by
        ext ω
        rw [binaryToRademacher_apply_local]
        cases h : ω.1 i
        · simp [z, h]
        · simp [z, h]; norm_num
      rw [hpt]
      exact Measurable.ite
        (measurableSet_eq_fun ((measurable_pi_apply i).comp measurable_subtype_coe)
          measurable_const)
        measurable_const measurable_const
    exact MemLp.of_bound hmeas_z.aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun ω ↦ by
        rw [binaryToRademacher_boolVecToBinary, bernoulliDesignRademacher_apply_local]
        cases ω.1 i <;> simp)

/-- **Joint satisfiability witness for `approximation_bound_weighted_of_sdpMin`**:
on `K₄` (`Fin 4`) with `p = 1 / 4`, `q = 2`, `X_SDP = 1`, `δ = 1 / 2`, `α = 0`, weights
`(0, 0, 1, 0)`, and Bernoulli(`1 / 4`) design `r`, `X_SDP = 1` is non-degenerate, unit-diagonal,
and a genuine global SDP minimizer. -/
theorem witness_approximation_bound_of_sdpMin :
    let L := weightedLaplacian completeFin4Weight
    let hp : (1 / 4 : ℝ) ∈ Set.Icc 0 1 := ⟨by norm_num, by norm_num⟩
    let P' := bernoulliDesignMeasure (ι := Fin 4) (1 / 4) hp
    let r := bernoulliDesignRademacher (ι := Fin 4)
    let X_SDP : Matrix (Fin 4) (Fin 4) ℝ := 1
    L.PosSemidef ∧
    ((0 : ℝ) < 1 / 4 ∧ (1 / 4 : ℝ) ≤ 1 / 2) ∧
    X_SDP.PosSemidef ∧
    (∀ i, X_SDP i i = 1) ∧
    (0 : ℝ) < 1 / 2 ∧
    ((1 / 2 : ℝ) • (1 : Matrix (Fin 4) (Fin 4) ℝ) ≤ X_SDP) ∧
    (∀ i j, i ≠ j → |X_SDP i j| ≤ 0) ∧
    (∀ X' : Matrix (Fin 4) (Fin 4) ℝ, X'.PosSemidef → (∀ i, X' i i = 1) →
      (0 : ℝ) * (L * X_SDP).trace + 0 * (L.covariancePseudoInverse * X_SDP).trace +
        1 * matrixSchattenNorm 2 X_SDP + 0 * (onesMatrix (Fin 4) * X_SDP).trace ≤
      0 * (L * X').trace + 0 * (L.covariancePseudoInverse * X').trace +
        1 * matrixSchattenNorm 2 X' + 0 * (onesMatrix (Fin 4) * X').trace) ∧
    (∀ ω, IsRademacherVec (r ω)) ∧
    (∀ i, Measurable (fun ω ↦ r ω i)) ∧
    (∀ i, ∫ ω, r ω i ∂P' = 2 * (1 / 4 : ℝ) - 1) := by
  intro L hp P' r X_SDP
  have hprops := bernoulliDesignMeasure_properties (ι := Fin 4) (1 / 4) hp
  refine ⟨isConnectedLaplacian_completeFin4.1, ⟨by norm_num, by norm_num⟩,
    Matrix.PosSemidef.one, fun i ↦ by simp [X_SDP], by norm_num, ?_,
    fun i j hij ↦ by simp [X_SDP, Matrix.one_apply_ne hij],
    fun X' hX' hdiag' ↦ ?_, hprops.1, hprops.2.1, hprops.2.2.1⟩
  · rw [Matrix.le_iff]
    have hdiff : (1 : Matrix (Fin 4) (Fin 4) ℝ) - (1 / 2 : ℝ) • 1 = (1 / 2 : ℝ) • 1 := by
      ext i j; simp [Matrix.one_apply]; split_ifs <;> norm_num
    rw [hdiff]
    exact Matrix.PosSemidef.one.smul (by norm_num)
  · simp only [zero_mul, zero_add, add_zero, one_mul, X_SDP]
    exact schattenNorm_one_le_of_diag_one (by norm_num : (1 : ℝ≥0∞) < 2) hX' hdiag'

/-- **Joint satisfiability witness for `mse_bound_gsw_sqrt`, `mse_bound_gsw_sqrt_optimal`, and
`mse_bound_gsw_stacked`**: on `K₄` (`Fin 4`) with `p = 1 / 4`, `q = 2`, `η = γ = κ = δ = 1`,
`ξ = 1 + ∑ i, ‖gswCol A i‖ > 0`, and `lam = 1 / 2`, the column-norm bound `‖gswCol A i‖ ≤ ξ` and
all model hypotheses hold simultaneously. -/
theorem witness_mse_bound_gsw_sqrt :
    let L := weightedLaplacian completeFin4Weight
    let n : ℝ := (Fintype.card (Fin 4) : ℝ)
    let p : ℝ := 1 / 4
    let β₁ := 1 / (2 * n * p * (1 - p))
    let β₂ := 1 / (2 * n * p)
    let Δ := (0 * β₁ + 0 * β₂) ^ 2 + β₁ ^ 2 * 1
    let ηtilde := 1 * (β₁ ^ 2 + β₂ ^ 2)
    let γtilde := 1 * β₁ ^ 2
    let A := CFC.sqrt (ηtilde • L.covariancePseudoInverse + γtilde • L + Δ • onesMatrix (Fin 4))
    let ξ : ℝ := 1 + ∑ i : Fin 4, ‖gswCol A i‖
    (0 : ℝ) < ξ ∧ ((0 : ℝ) < 1 / 2 ∧ (1 / 2 : ℝ) < 1) ∧ (∀ i, ‖gswCol A i‖ ≤ ξ) := by
  intro L n p β₁ β₂ Δ ηtilde γtilde A ξ
  have hsum : 0 ≤ ∑ i : Fin 4, ‖gswCol A i‖ := Finset.sum_nonneg fun i _ ↦ norm_nonneg _
  refine ⟨by linarith, ⟨by norm_num, by norm_num⟩, fun i ↦ ?_⟩
  have hle : ‖gswCol A i‖ ≤ ∑ j : Fin 4, ‖gswCol A j‖ :=
    Finset.single_le_sum (fun j _ ↦ norm_nonneg (gswCol A j)) (Finset.mem_univ i)
  linarith

/-- **Joint satisfiability witness for `raghavendra_tan_minBisection_cut_guarantee`**:
on `K₄ = (⊤ : SimpleGraph (Fin 4))` (`6` edges), a balanced bisection cuts `4` edges
(`≤ (2 / 3) * 6`), witnessing every hypothesis of the Raghavendra--Tan cut bridge. -/
theorem witness_raghavendra_tan_minBisection_cut_guarantee :
    0 < (⊤ : SimpleGraph (Fin 4)).edgeFinset.card ∧
    ∃ A B : Finset (Fin 4),
      SimpleGraph.IsBisection A B ∧
      (1 / 4 : ℝ) * dotProduct (bisectionToRademacher A)
        (weightedLaplacian ((⊤ : SimpleGraph (Fin 4)).adjMatrix ℝ) *ᵥ
          bisectionToRademacher A) ≤
        (2 / 3 : ℝ) * ((⊤ : SimpleGraph (Fin 4)).edgeFinset.card : ℝ) := by
  refine ⟨by rw [PaperLib.Computability.card_edgeFinset_top_fin4]; norm_num, ?_⟩
  obtain ⟨A, B, hAB⟩ := SimpleGraph.exists_isBisection (V := Fin 4)
  refine ⟨A, B, hAB, ?_⟩
  rw [← graphLaplacian_def, ← (card_interedges_eq_quadForm (⊤ : SimpleGraph (Fin 4)) hAB).1]
  have hcut : (((⊤ : SimpleGraph (Fin 4)).interedges A B).card : ℝ) = 4 := by
    exact_mod_cast PaperLib.Computability.card_interedges_top_fin4_of_isBisection hAB
  have hedge : (((⊤ : SimpleGraph (Fin 4)).edgeFinset).card : ℝ) = 6 := by
    exact_mod_cast PaperLib.Computability.card_edgeFinset_top_fin4
  rw [hcut, hedge]
  norm_num

end JointSatisfiabilityWitnesses

/-! ### 3. Compiling `Fin 4` Counterexamples for Source Discrepancies -/

section DiscrepancyCounterexamples

/-- **Normalization necessity witness (Proposition 7, Section 4.2)**:
for Bernoulli(`p`) randomization with `p = 1 / 4 ≠ 1 / 2` on `Fin 4`, `Cov(r) = (3 / 4) I₄` has
diagonal entries `3 / 4 ≠ 1`, illustrating why the `1 / (4 p (1 - p))` normalization in
Proposition 7 of `arXiv:2601.17145v3` is necessary whenever `p ≠ 1 / 2`. -/
theorem counterexample_prop_X_norm_covariance_min :
    let hp : (1 / 4 : ℝ) ∈ Set.Icc 0 1 := ⟨by norm_num, by norm_num⟩
    let P := bernoulliDesignMeasure (ι := Fin 4) (1 / 4) hp
    let r := bernoulliDesignRademacher (ι := Fin 4)
    (∀ ω, IsRademacherVec (r ω)) ∧
    (∀ i, ∫ ω, r ω i ∂P = 2 * (1 / 4 : ℝ) - 1) ∧
    designCovMatrix P r 0 0 ≠ 1 := by
  intro hp P r
  have hprops := bernoulliDesignMeasure_properties (ι := Fin 4) (1 / 4) hp
  refine ⟨hprops.1, hprops.2.2.1, ?_⟩
  rw [hprops.2.2.2.2]
  simp

/-- **Conjugate-exponent necessity witness (Lemma 20, Appendix J.2)**:
on `Fin 4` with `q = ⊤` (`q* = 1`), `κ = 1`, and independent symmetric Rademacher vectors
`x, ε ∈ {-1, 1}⁴`, `Σ = 𝔼[ε εᵀ] = I₄` satisfies the primal norm bound `‖Σ‖_∞ ≤ 1`
(while `‖Σ‖₁ = 4 > 1`) and `‖X‖_∞ = 1`, yet `𝔼[⟨x, ε⟩²] = 4 > 1 = κ ‖X‖_∞`. -/
theorem counterexample_lemma_robustness_bd :
    let hp : (1 / 2 : ℝ) ∈ Set.Icc 0 1 := ⟨by norm_num, by norm_num⟩
    let P₀ := bernoulliDesignMeasure (ι := Fin 4) (1 / 2) hp
    let P := P₀.prod P₀
    let x : (Fin 4 → Bool) × (Fin 4 → Bool) → Fin 4 → ℝ := fun ω ↦ bernoulliDesignRademacher ω.1
    let ε : (Fin 4 → Bool) × (Fin 4 → Bool) → Fin 4 → ℝ := fun ω ↦ bernoulliDesignRademacher ω.2
    IndepFun x ε P ∧
    secondMomentMatrix P ε = 1 ∧
    matrixSchattenNorm ⊤ (secondMomentMatrix P ε) ≤ 1 ∧
    matrixSchattenNorm ⊤ (secondMomentMatrix P x) = 1 ∧
    (1 : ℝ) * matrixSchattenNorm ⊤ (secondMomentMatrix P x) <
      ∫ ω, (dotProduct (x ω) (ε ω)) ^ 2 ∂P := by
  intro hp P₀ P x ε
  have : IsProbabilityMeasure P₀ := isProbabilityMeasure_bernoulliDesignMeasure (1 / 2) hp
  have hprops := bernoulliDesignMeasure_properties (ι := Fin 4) (1 / 2) hp
  have hind : IndepFun x ε P :=
    indepFun_prod₀ (μ := P₀) (ν := P₀)
      (measurable_pi_iff.mpr hprops.2.1).aemeasurable
      (measurable_pi_iff.mpr hprops.2.1).aemeasurable
  have hcov0 : designCovMatrix P₀ bernoulliDesignRademacher = (1 : Matrix (Fin 4) (Fin 4) ℝ) := by
    rw [hprops.2.2.2.2]
    norm_num
  have hmean0 : ∀ i : Fin 4, ∫ ω, bernoulliDesignRademacher ω i ∂P₀ = 0 := fun i ↦ by
    rw [hprops.2.2.1 i]; norm_num
  have hflp0 : ∀ i, MemLp (fun ω ↦ bernoulliDesignRademacher ω i) 2 P₀ := fun i ↦
    MemLp.of_bound (hprops.2.1 i).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun ω ↦ by rcases hprops.1 ω i with h | h <;> simp [h])
  have hx_lp : ∀ i, MemLp (fun ω ↦ x ω i) 2 P := fun i ↦
    (hflp0 i).comp_measurePreserving measurePreserving_fst
  have hε_lp : ∀ i, MemLp (fun ω ↦ ε ω i) 2 P := fun i ↦
    (hflp0 i).comp_measurePreserving measurePreserving_snd
  have hmeas0 : Measurable (fun ω : Fin 4 → Bool ↦ WithLp.toLp 2 (bernoulliDesignRademacher ω)) :=
    (EuclideanSpace.equiv (Fin 4) ℝ).symm.continuous.measurable.comp
      (Measurable.of_eval hprops.2.1)
  have hcov_entry : ∀ i j : Fin 4,
      ∫ ω₁, bernoulliDesignRademacher ω₁ i * bernoulliDesignRademacher ω₁ j ∂P₀ =
        (1 : Matrix (Fin 4) (Fin 4) ℝ) i j := by
    intro i j
    have h1 := designCovMatrix_apply (P := P₀) hmeas0.aemeasurable i j
    rw [hcov0, covariance, hmean0 i, hmean0 j] at h1
    simpa using h1.symm
  have hX : secondMomentMatrix P x = 1 := by
    ext i j
    rw [secondMomentMatrix_apply_local]
    change ∫ ω : (Fin 4 → Bool) × (Fin 4 → Bool),
        bernoulliDesignRademacher ω.1 i * bernoulliDesignRademacher ω.1 j ∂(P₀.prod P₀) = _
    rw [integral_fun_fst (fun ω₁ ↦ bernoulliDesignRademacher ω₁ i * bernoulliDesignRademacher ω₁ j),
      probReal_univ, one_smul, hcov_entry i j]
  have hSigma : secondMomentMatrix P ε = 1 := by
    ext i j
    rw [secondMomentMatrix_apply_local]
    change ∫ ω : (Fin 4 → Bool) × (Fin 4 → Bool),
        bernoulliDesignRademacher ω.2 i * bernoulliDesignRademacher ω.2 j ∂(P₀.prod P₀) = _
    rw [integral_fun_snd (fun ω₂ ↦ bernoulliDesignRademacher ω₂ i * bernoulliDesignRademacher ω₂ j),
      probReal_univ, one_smul, hcov_entry i j]
  have hfac := indepFun_mul_secondMoment_factor hind hx_lp hε_lp
  have hint_ij : ∀ i j : Fin 4, Integrable (fun ω ↦ (x ω i * x ω j) * (ε ω i * ε ω j)) P := by
    intro i j
    have hm1 : Measurable (fun ω : (Fin 4 → Bool) × (Fin 4 → Bool) ↦ x ω i * x ω j) :=
      ((hprops.2.1 i).comp measurable_fst).mul ((hprops.2.1 j).comp measurable_fst)
    have hm2 : Measurable (fun ω : (Fin 4 → Bool) × (Fin 4 → Bool) ↦ ε ω i * ε ω j) :=
      ((hprops.2.1 i).comp measurable_snd).mul ((hprops.2.1 j).comp measurable_snd)
    refine Integrable.of_bound (hm1.mul hm2).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul]
    have h1 : |x ω i| = 1 := by rcases hprops.1 ω.1 i with h | h <;> simp [x, h]
    have h2 : |x ω j| = 1 := by rcases hprops.1 ω.1 j with h | h <;> simp [x, h]
    have h3 : |ε ω i| = 1 := by rcases hprops.1 ω.2 i with h | h <;> simp [ε, h]
    have h4 : |ε ω j| = 1 := by rcases hprops.1 ω.2 j with h | h <;> simp [ε, h]
    rw [h1, h2, h3, h4]
    norm_num
  have hpt_sq : (fun ω ↦ (dotProduct (x ω) (ε ω)) ^ 2) =
      fun ω ↦ ∑ i : Fin 4, ∑ j : Fin 4, (x ω i * x ω j) * (ε ω i * ε ω j) := by
    funext ω; simp only [sq, dotProduct, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  have hexp : ∫ ω, (dotProduct (x ω) (ε ω)) ^ 2 ∂P = 4 := by
    rw [hpt_sq, integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hint_ij i j]
    have hinner : ∀ i : Fin 4,
        (∫ ω, ∑ j : Fin 4, (x ω i * x ω j) * (ε ω i * ε ω j) ∂P) =
          ∑ j : Fin 4, (if i = j then (1 : ℝ) else 0) := by
      intro i
      rw [integral_finsetSum _ fun j _ ↦ hint_ij i j]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hfac.1 i j]
      have hxij : ∫ ω, x ω i * x ω j ∂P = (1 : Matrix (Fin 4) (Fin 4) ℝ) i j := by
        have h := congrFun (congrFun hX i) j
        rw [secondMomentMatrix_apply_local] at h
        exact h
      have hεij : ∫ ω, ε ω i * ε ω j ∂P = (1 : Matrix (Fin 4) (Fin 4) ℝ) i j := by
        have h := congrFun (congrFun hSigma i) j
        rw [secondMomentMatrix_apply_local] at h
        exact h
      rw [hxij, hεij, Matrix.one_apply]
      split_ifs <;> norm_num
    simp_rw [hinner]
    simp
  refine ⟨hind, hSigma, ?_, ?_, ?_⟩
  · rw [hSigma, matrixSchattenNorm_top_one_matrix]
  · rw [hX, matrixSchattenNorm_top_one_matrix]
  · rw [hX, matrixSchattenNorm_top_one_matrix, hexp]
    norm_num

/-- **Discrepancy counterexample (Theorem 12, Appendix F.2)**:
on the disconnected 4-vertex graph `K₂ ⊔ K₂` (`disconnFin4Weight`) with `p = 1 / 2`, `α = φ = 0`,
and `s(z) = (z 2 - z 3) • ![1, 1, 0, 0]`, we have `s(0) = s(1) = 0`, `IsInterferent L 0 s`,
`η = γ = κ = 0`, and `Π(β₁ α + β₂ φ) = 0`, so the stated 6-term bound in Theorem 12 equals `0`,
while the true Horvitz--Thompson MSE equals `1 / 4 > 0`. -/
theorem counterexample_thm_mse_bound_general_projection :
    let L := weightedLaplacian disconnFin4Weight
    let hp : (1 / 2 : ℝ) ∈ Set.Icc 0 1 := ⟨by norm_num, by norm_num⟩
    let P := bernoulliDesignMeasure (ι := Fin 4) (1 / 2) hp
    let z : (Fin 4 → Bool) → Fin 4 → ℝ := boolVecToBinary
    let s : (Fin 4 → ℝ) → Fin 4 → ℝ := fun z' ↦ (z' 2 - z' 3) • (![1, 1, 0, 0] : Fin 4 → ℝ)
    let β₁ : ℝ := 1 / (2 * (Fintype.card (Fin 4) : ℝ) * (1 / 2) * (1 - 1 / 2))
    let β₂ : ℝ := 1 / (2 * (Fintype.card (Fin 4) : ℝ) * (1 / 2))
    let X := secondMomentMatrix P (fun ω ↦ binaryToRademacher (z ω))
    s 0 = 0 ∧
    s (onesVec (Fin 4)) = 0 ∧
    IsInterferent L 0 s ∧
    6 * ((((0 * β₁ ^ 2) • L + (0 * (β₁ ^ 2 + β₂ ^ 2)) • L.covariancePseudoInverse) * X).trace +
      0 * (β₁ ^ 2 + β₂ ^ 2) * matrixSchattenNorm 2 X +
      ‖WithLp.toLp 2 (kernelProj L *ᵥ (β₁ • (0 : Fin 4 → ℝ) + β₂ • (0 : Fin 4 → ℝ)))‖ ^ 2 *
        (kernelProj L * X).trace) = 0 ∧
    ∫ ω, (horvitzThompsonEst (1 / 2) (z ω) (potentialOutcome 0 0 s (z ω)) -
      gate 0 0 s) ^ 2 ∂P = 1 / 4 := by
  intro L hp P z s β₁ β₂ X
  have : IsProbabilityMeasure P := isProbabilityMeasure_bernoulliDesignMeasure (1 / 2) hp
  have hprops := bernoulliDesignMeasure_properties (ι := Fin 4) (1 / 2) hp
  have hs0 : s 0 = 0 := by simp [s]
  have hs1 : s (onesVec (Fin 4)) = 0 := by simp [s, onesVec_apply]
  have hs_int : IsInterferent L 0 s := by
    intro z' _
    dsimp only [s, L]
    rw [Matrix.mulVec_smul, covariancePseudoInverse_disconnFin4_mulVec_comp0,
      smul_zero, dotProduct_zero]
  have hrhs0 :
      6 * ((((0 * β₁ ^ 2) • L + (0 * (β₁ ^ 2 + β₂ ^ 2)) • L.covariancePseudoInverse) * X).trace +
        0 * (β₁ ^ 2 + β₂ ^ 2) * matrixSchattenNorm 2 X +
        ‖WithLp.toLp 2 (kernelProj L *ᵥ (β₁ • (0 : Fin 4 → ℝ) + β₂ • (0 : Fin 4 → ℝ)))‖ ^ 2 *
          (kernelProj L * X).trace) = 0 := by
    simp
  refine ⟨hs0, hs1, hs_int, hrhs0, ?_⟩
  have hgate : gate (0 : Fin 4 → ℝ) 0 s = 0 := by
    rw [gate_eq_mean_phi 0 0 s hs0 hs1]
    simp [dotProduct]
  have hsq_rad : ∀ i : Fin 4, ∀ ω : Fin 4 → Bool,
      bernoulliDesignRademacher ω i * bernoulliDesignRademacher ω i = 1 := by
    intro i ω
    rcases hprops.1 ω i with h | h <;> rw [h] <;> norm_num
  have hpt : (fun ω : Fin 4 → Bool ↦
      (horvitzThompsonEst (1 / 2) (z ω) (potentialOutcome 0 0 s (z ω)) - gate 0 0 s) ^ 2) =
      fun ω ↦ (1 / 4 : ℝ) +
        (1 / 4 : ℝ) * (∏ i ∈ ({0, 1} : Finset (Fin 4)), bernoulliDesignRademacher ω i) +
        (-1 / 4 : ℝ) * (∏ i ∈ ({2, 3} : Finset (Fin 4)), bernoulliDesignRademacher ω i) +
        (-1 / 4 : ℝ) * (∏ i ∈ ({0, 1, 2, 3} : Finset (Fin 4)), bernoulliDesignRademacher ω i) := by
    ext ω
    rw [hgate, sub_zero]
    have hht : horvitzThompsonEst (1 / 2) (z ω) (potentialOutcome 0 0 s (z ω)) =
        (1 / 4 : ℝ) * (bernoulliDesignRademacher ω 2 - bernoulliDesignRademacher ω 3) *
          (bernoulliDesignRademacher ω 0 + bernoulliDesignRademacher ω 1) := by
      rw [show z ω = boolVecToBinary ω from rfl, horvitzThompsonEst_half_fin4]
      simp only [potentialOutcome_apply_local, Pi.zero_apply, zero_add, zero_mul, s, dotProduct,
        Fin.sum_univ_four, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons,
        Matrix.tail_cons, boolVecToBinary_eq_rademacher]
      ring
    rw [hht, prod_bernoulliDesignRademacher_01, prod_bernoulliDesignRademacher_23,
      prod_bernoulliDesignRademacher_0123]
    have h0 := hsq_rad 0 ω
    have h1 := hsq_rad 1 ω
    have h2 := hsq_rad 2 ω
    have h3 := hsq_rad 3 ω
    linear_combination
      ((1 / 16 : ℝ) * (bernoulliDesignRademacher ω 2 - bernoulliDesignRademacher ω 3) ^ 2) * h0 +
      ((1 / 16 : ℝ) * (bernoulliDesignRademacher ω 2 - bernoulliDesignRademacher ω 3) ^ 2) * h1 +
      ((1 / 8 : ℝ) * (1 + bernoulliDesignRademacher ω 0 * bernoulliDesignRademacher ω 1)) * h2 +
      ((1 / 8 : ℝ) * (1 + bernoulliDesignRademacher ω 0 * bernoulliDesignRademacher ω 1)) * h3
  rw [hpt]
  exact integral_bernoulli_quarter_combo hp (1 / 4) (-1 / 4) (-1 / 4)

/-- **Discrepancy counterexample (Section 3, Example 2 and Appendix C.2, Example 5; scaling)**:
on `K₄` (`Fin 4`, `3`-regular connected graph) with `γ = 6` and `z = ![1, 1, 0, 0]`, the paper's
scaling `s(z) = -(γ / √n) L_rw z` yields `s(z)ᵀ L_rw† s(z) = 12 > 6 = γ`, refuting
`(γ, L_rw)`-interference (the prefactor scales as `γ²` instead of `γ`). -/
theorem counterexample_neighborhood_interference_scaling :
    let W := completeFin4Weight
    let Lrw := normRWLaplacian W
    let γ : ℝ := 6
    let z : Fin 4 → ℝ := ![1, 1, 0, 0]
    let s : (Fin 4 → ℝ) → Fin 4 → ℝ :=
      fun z' ↦ -(γ / Real.sqrt (Fintype.card (Fin 4) : ℝ)) • (Lrw *ᵥ z')
    IsBinaryVec z ∧ ¬ IsKernelInterferent Lrw γ s := by
  intro W Lrw γ z s
  have hz : IsBinaryVec z := by
    intro i; fin_cases i <;> simp [z]
  refine ⟨hz, fun hint ↦ ?_⟩
  have hLrw_eq : Lrw = (1 / 3 : ℝ) • weightedLaplacian W := by
    dsimp only [Lrw]
    rw [normRWLaplacian_eq_diag_inv_mul_weightedLaplacian
      (fun i ↦ by rw [weightedDegree_completeFin4 i]; norm_num)]
    ext i j
    simp only [Matrix.diagonal_mul, one_div, Matrix.smul_apply, smul_eq_mul,
      mul_eq_mul_right_iff, _root_.inv_inj]
    left
    exact weightedDegree_completeFin4 i
  have hLrw_psd : Lrw.PosSemidef := by
    rw [hLrw_eq]
    exact (posSemidef_weightedLaplacian isWeightedGraph_completeFin4).smul (by norm_num)
  have hsqrt4 : Real.sqrt (Fintype.card (Fin 4) : ℝ) = 2 := by
    rw [Fintype.card_fin]
    norm_num [Real.sqrt_eq_iff_mul_self_eq]
  have hquad_z : dotProduct z (Lrw *ᵥ z) = 4 / 3 := by
    rw [hLrw_eq, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
      quadForm_weightedLaplacian isWeightedGraph_completeFin4.1 z]
    simp only [completeFin4Weight_apply, z, Fin.sum_univ_four]
    norm_num
  have hquad_s : dotProduct (s z) (Lrw.covariancePseudoInverse *ᵥ s z) = 12 := by
    have hs_eq : s z = (-3 : ℝ) • (Lrw *ᵥ z) := by
      dsimp only [s]
      rw [hsqrt4]
      norm_num
    rw [hs_eq, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
      laplacian_quad_interference hLrw_psd z, hquad_z]
    norm_num
  have hle := hint z hz
  linarith

/-- **Discrepancy counterexample (Section 3, Example 2 and Appendix C.2, Example 5; asymmetry)**:
on the star graph `K_{1,3}` on `Fin 4` (`starFin4Weight`), all vertex degrees are strictly positive,
yet `L_rw = I - D⁻¹ W` is not symmetric (`(L_rw)₀₁ = -1 / 3 ≠ -1 = (L_rw)₁₀`). -/
theorem counterexample_neighborhood_interference_asymm :
    (∀ i : Fin 4, 0 < weightedDegree starFin4Weight i) ∧
    ¬ (normRWLaplacian starFin4Weight).IsSymm := by
  refine ⟨weightedDegree_starFin4_pos, fun hsym ↦ ?_⟩
  have h01 := congrFun (congrFun hsym 0) 1
  rw [normRWLaplacian_eq_local] at h01
  simp only [Matrix.transpose_apply, Matrix.sub_apply, Matrix.one_apply,
    Matrix.mul_apply, Matrix.diagonal_apply, Fin.sum_univ_four] at h01
  have hd0 : weightedDegree starFin4Weight 0 = 3 := by
    rw [weightedDegree_apply_local]; simp [Fin.sum_univ_four]; norm_num
  have hd1 : weightedDegree starFin4Weight 1 = 1 := by
    rw [weightedDegree_apply_local]; simp
  rw [hd0, hd1] at h01
  norm_num [starFin4Weight] at h01

/-- **Discrepancy counterexample (Theorem 9, Section 6.2 and Appendix K)**:
omitting `β₁² δ` from `Δ = (a β₁ + b β₂)² + β₁² δ` on `K₄` (`Fin 4`) with `a = b = η = γ = κ = 0`,
`δ = 1`, `p = 1 / 2`, and `s(z) = (z 0 - z 1) • 1` yields `Δ_bad = 0`, `A_bad = 0`, and
`κtilde = 0` (so the stated upper bound in Theorem 9 / Appendix K is `0`), whereas the true MSE is
`1 / 4 > 0`. -/
theorem counterexample_thm_gsw_delta :
    let L := weightedLaplacian completeFin4Weight
    let hp : (1 / 2 : ℝ) ∈ Set.Icc 0 1 := ⟨by norm_num, by norm_num⟩
    let P := bernoulliDesignMeasure (ι := Fin 4) (1 / 2) hp
    let z : (Fin 4 → Bool) → Fin 4 → ℝ := boolVecToBinary
    let x : (Fin 4 → Bool) → Fin 4 → ℝ := fun ω ↦ binaryToRademacher (z ω)
    let μ : Fin 4 → ℝ := fun _ ↦ 2 * (1 / 2 : ℝ) - 1
    let n : ℝ := (Fintype.card (Fin 4) : ℝ)
    let β₁ : ℝ := 1 / (2 * n * (1 / 2) * (1 - 1 / 2))
    let β₂ : ℝ := 1 / (2 * n * (1 / 2))
    let Δ_bad : ℝ := (0 * β₁ + 0 * β₂) ^ 2
    let A_bad := CFC.sqrt ((0 * (β₁ ^ 2 + β₂ ^ 2)) • L.covariancePseudoInverse +
      (0 * β₁ ^ 2) • L + Δ_bad • onesMatrix (Fin 4))
    let s : (Fin 4 → ℝ) → Fin 4 → ℝ := fun z' ↦ (z' 0 - z' 1) • onesVec (Fin 4)
    IsConnectedLaplacian L ∧
    s 0 = 0 ∧
    s (onesVec (Fin 4)) = 0 ∧
    IsInterferent L 0 s ∧
    (∀ z', IsBinaryVec z' →
      |dotProduct (s z') ((1 / n) • onesVec (Fin 4))| ≤ Real.sqrt 1) ∧
    (∀ i, ∫ ω, x ω i ∂P = μ i) ∧
    7 * (∫ ω, ‖WithLp.toLp 2 (A_bad *ᵥ (x ω - μ))‖ ^ 2 ∂P +
      (0 * (β₁ ^ 2 + β₂ ^ 2)) * matrixSchattenNorm 2 (designCovMatrix P x)) = 0 ∧
    ∫ ω, (horvitzThompsonEst (1 / 2) (z ω) (potentialOutcome 0 0 s (z ω)) -
      gate 0 0 s) ^ 2 ∂P = 1 / 4 := by
  intro L hp P z x μ n β₁ β₂ Δ_bad A_bad s
  have : IsProbabilityMeasure P := isProbabilityMeasure_bernoulliDesignMeasure (1 / 2) hp
  have hprops := bernoulliDesignMeasure_properties (ι := Fin 4) (1 / 2) hp
  have hs0 : s 0 = 0 := by simp [s]
  have hs1 : s (onesVec (Fin 4)) = 0 := by simp [s, onesVec_apply]
  have hs_int : IsInterferent L 0 s := by
    intro z' _
    dsimp only [s, L]
    rw [Matrix.mulVec_smul,
      weightedLaplacian_pseudoInverse_mulVec_one isWeightedGraph_completeFin4,
      smul_zero, dotProduct_zero]
  have hs_mean : ∀ z', IsBinaryVec z' →
      |dotProduct (s z') ((1 / n) • onesVec (Fin 4))| ≤ Real.sqrt 1 := by
    intro z' hz'
    have hdot : dotProduct (s z') ((1 / n) • onesVec (Fin 4)) = z' 0 - z' 1 := by
      simp only [s, dotProduct_smul, smul_dotProduct, smul_eq_mul, n, Fintype.card_fin]
      have h11 : dotProduct (onesVec (Fin 4)) (onesVec (Fin 4)) = 4 := by
        simp [dotProduct, onesVec_apply]
      rw [h11]
      ring
    rw [hdot, Real.sqrt_one]
    rcases hz' 0 with h0 | h0 <;> rcases hz' 1 with h1 | h1 <;> rw [h0, h1] <;> norm_num
  have hx_eq : x = bernoulliDesignRademacher :=
    funext fun ω ↦ binaryToRademacher_boolVecToBinary ω
  have hA0 : A_bad = 0 := by
    have hm0 : (0 * (β₁ ^ 2 + β₂ ^ 2)) • L.covariancePseudoInverse +
        (0 * β₁ ^ 2) • L + Δ_bad • onesMatrix (Fin 4) = 0 := by
      simp [Δ_bad]
    dsimp only [A_bad]
    rw [hm0, CFC.sqrt_zero]
  have hrhs0 : 7 * (∫ ω, ‖WithLp.toLp 2 (A_bad *ᵥ (x ω - μ))‖ ^ 2 ∂P +
      (0 * (β₁ ^ 2 + β₂ ^ 2)) * matrixSchattenNorm 2 (designCovMatrix P x)) = 0 := by
    simp [hA0]
  refine ⟨isConnectedLaplacian_completeFin4, hs0, hs1, hs_int, hs_mean,
    fun i ↦ by rw [hx_eq]; exact hprops.2.2.1 i, hrhs0, ?_⟩
  have hgate : gate (0 : Fin 4 → ℝ) 0 s = 0 := by
    rw [gate_eq_mean_phi 0 0 s hs0 hs1]
    simp [dotProduct]
  have hsq_rad : ∀ i : Fin 4, ∀ ω : Fin 4 → Bool,
      bernoulliDesignRademacher ω i * bernoulliDesignRademacher ω i = 1 := by
    intro i ω
    rcases hprops.1 ω i with h | h <;> rw [h] <;> norm_num
  have hpt : (fun ω : Fin 4 → Bool ↦
      (horvitzThompsonEst (1 / 2) (z ω) (potentialOutcome 0 0 s (z ω)) - gate 0 0 s) ^ 2) =
      fun ω ↦ (1 / 4 : ℝ) +
        (-1 / 4 : ℝ) * (∏ i ∈ ({0, 1} : Finset (Fin 4)), bernoulliDesignRademacher ω i) +
        (1 / 4 : ℝ) * (∏ i ∈ ({2, 3} : Finset (Fin 4)), bernoulliDesignRademacher ω i) +
        (-1 / 4 : ℝ) * (∏ i ∈ ({0, 1, 2, 3} : Finset (Fin 4)), bernoulliDesignRademacher ω i) := by
    ext ω
    rw [hgate, sub_zero]
    have hht : horvitzThompsonEst (1 / 2) (z ω) (potentialOutcome 0 0 s (z ω)) =
        (1 / 4 : ℝ) * (bernoulliDesignRademacher ω 0 - bernoulliDesignRademacher ω 1) *
          (bernoulliDesignRademacher ω 2 + bernoulliDesignRademacher ω 3) := by
      rw [show z ω = boolVecToBinary ω from rfl, horvitzThompsonEst_half_fin4]
      simp only [potentialOutcome_apply_local, Pi.zero_apply, zero_add, zero_mul, s, dotProduct,
        Fin.sum_univ_four, Pi.smul_apply, smul_eq_mul, onesVec_apply, boolVecToBinary_eq_rademacher]
      have h0 := hsq_rad 0 ω
      have h1 := hsq_rad 1 ω
      linear_combination (1 / 4 : ℝ) * h0 + (-1 / 4 : ℝ) * h1
    rw [hht, prod_bernoulliDesignRademacher_01, prod_bernoulliDesignRademacher_23,
      prod_bernoulliDesignRademacher_0123]
    have h0 := hsq_rad 0 ω
    have h1 := hsq_rad 1 ω
    have h2 := hsq_rad 2 ω
    have h3 := hsq_rad 3 ω
    linear_combination
      ((1 / 16 : ℝ) * (bernoulliDesignRademacher ω 2 + bernoulliDesignRademacher ω 3) ^ 2) * h0 +
      ((1 / 16 : ℝ) * (bernoulliDesignRademacher ω 2 + bernoulliDesignRademacher ω 3) ^ 2) * h1 +
      ((1 / 8 : ℝ) * (1 - bernoulliDesignRademacher ω 0 * bernoulliDesignRademacher ω 1)) * h2 +
      ((1 / 8 : ℝ) * (1 - bernoulliDesignRademacher ω 0 * bernoulliDesignRademacher ω 1)) * h3
  rw [hpt]
  exact integral_bernoulli_quarter_combo hp (-1 / 4) (1 / 4) (-1 / 4)

/-- **Discrepancy counterexample (Appendix F.3, Example 12)**:
on `Fin 4` with `p = 1 / 4`, `z = ![1, 1, 1, 0]`, and `s(z) - s(1) = 1`, the paper's `(c₁ - β₁)`
coefficient in Example 12 evaluates to `-8 / 3`, whereas the true inner product
`⟨β₁ x + c₁ 1, s(z) - s(1)⟩` (and our repaired `(c₁ + β₁)` formula in
`quad_interference_linear_exposure_decomp`) evaluates to `8 / 3`. -/
theorem counterexample_quad_interference_decomp :
    let p : ℝ := 1 / 4
    let n : ℝ := (Fintype.card (Fin 4) : ℝ)
    let β₁ : ℝ := 1 / (2 * n * p * (1 - p))
    let c₁ : ℝ := (1 / 2 : ℝ) * (1 / (n * p) - 1 / ((1 - p) * n))
    let z : Fin 4 → ℝ := ![1, 1, 1, 0]
    let x : Fin 4 → ℝ := binaryToRademacher z
    let s : (Fin 4 → ℝ) → Fin 4 → ℝ := fun z' ↦ (1 - z' 3) • onesVec (Fin 4)
    dotProduct (β₁ • x + c₁ • onesVec (Fin 4)) (s z - s (onesVec (Fin 4))) = 8 / 3 ∧
    2 * β₁ * dotProduct (z - onesVec (Fin 4)) (s z - s (onesVec (Fin 4))) +
      (c₁ + β₁) * dotProduct (onesVec (Fin 4)) (s z - s (onesVec (Fin 4))) = 8 / 3 ∧
    2 * β₁ * dotProduct (z - onesVec (Fin 4)) (s z - s (onesVec (Fin 4))) +
      (c₁ - β₁) * dotProduct (onesVec (Fin 4)) (s z - s (onesVec (Fin 4))) = -8 / 3 := by
  intro p n β₁ c₁ z x s
  have h1 : s z - s (onesVec (Fin 4)) = onesVec (Fin 4) := by
    ext i
    simp [s, z, onesVec_apply]
  have hβ₁ : β₁ = 2 / 3 := by dsimp only [β₁, n, p]; rw [Fintype.card_fin]; norm_num
  have hc₁ : c₁ = 1 / 3 := by dsimp only [c₁, n, p]; rw [Fintype.card_fin]; norm_num
  have hx_eq : x = fun i ↦ 2 * z i - 1 := rfl
  rw [h1, hβ₁, hc₁, hx_eq]
  refine ⟨?_, ?_, ?_⟩ <;>
    (simp [z, onesVec_apply, dotProduct, Fin.sum_univ_four]; norm_num)

/-- **Discrepancy counterexample (Appendix I.1 Min-Bisection SDP)**:
on `K₄ = (⊤ : SimpleGraph (Fin 4))`, the balanced bisection `({0, 1}, {2, 3})` cuts `4` edges
(`(1 / 2) ∑_{i < j} w_{ij} (1 - x_i x_j) = 4`), whereas `Tr(L x xᵀ) = 16 = 4 * 4` (missing the
`1 / 4` factor relative to the quadratic cut objective). -/
theorem counterexample_sdp_min_bisection_factor :
    let G := (⊤ : SimpleGraph (Fin 4))
    let A : Finset (Fin 4) := {0, 1}
    let B : Finset (Fin 4) := {2, 3}
    let x := bisectionToRademacher A
    SimpleGraph.IsBisection A B ∧
    ((G.interedges A B).card : ℝ) = 4 ∧
    (graphLaplacian G * Matrix.vecMulVec x x).trace = 16 ∧
    (1 / 4 : ℝ) * (graphLaplacian G * Matrix.vecMulVec x x).trace =
      ((G.interedges A B).card : ℝ) := by
  intro G A B x
  have hAB : SimpleGraph.IsBisection A B := by
    rw [SimpleGraph.isBisection_iff]
    refine ⟨by decide, fun v ↦ ?_, by decide⟩
    fin_cases v <;> decide
  have hcut : ((G.interedges A B).card : ℝ) = 4 := by
    exact_mod_cast PaperLib.Computability.card_interedges_top_fin4_of_isBisection hAB
  have htr : (graphLaplacian G * Matrix.vecMulVec x x).trace = 16 := by
    rw [(sdp_min_bisection_le_cut G hAB).2.2.2.1, hcut]
    norm_num
  refine ⟨hAB, hcut, htr, ?_⟩
  rw [htr, hcut]
  norm_num

/-- **Discrepancy counterexample (Theorem 11, Appendix F.1)**:
for a singular PSD kernel `K = diag(1, 1, 0, 0)` on `Fin 4` and mean-zero `h = ![0, 0, 1, -1]`
in `ker(K)` (`η = 0`, `a = b = 0`, `φ = s = ε = 0`, `p = 1 / 2`), every term on the stated bound
is `0` while `𝔼[(τ_hat - τ)²] = 1 / 2 > 0`, showing `ker(K_f^i)` orthogonality is required. -/
theorem counterexample_thm_mse_bound_general_HT_network_kernels :
    let hp : (1 / 2 : ℝ) ∈ Set.Icc 0 1 := ⟨by norm_num, by norm_num⟩
    let P := bernoulliDesignMeasure (ι := Fin 4) (1 / 2) hp
    let z : (Fin 4 → Bool) → Fin 4 → ℝ := boolVecToBinary
    let K : Matrix (Fin 4) (Fin 4) ℝ := Matrix.diagonal ![1, 1, 0, 0]
    let h : Fin 4 → ℝ := ![0, 0, 1, -1]
    let β₁ : ℝ := 1 / (2 * (Fintype.card (Fin 4) : ℝ) * (1 / 2) * (1 - 1 / 2))
    let β₂ : ℝ := 1 / (2 * (Fintype.card (Fin 4) : ℝ) * (1 / 2))
    let X := designCovMatrix P (fun ω ↦ binaryToRademacher (z ω))
    K.PosSemidef ∧
    dotProduct h (onesVec (Fin 4)) = 0 ∧
    IsKernelHomophilous K 0 h ∧
    ((2 : ℕ) : ℝ) * ((0 * β₁ + 0 * β₂) ^ 2 * (onesMatrix (Fin 4) * X).trace +
      β₁ ^ 2 * ((0 : ℝ) * (K.covariancePseudoInverse * X).trace + 0) +
      β₂ ^ 2 * (0 + 0)) = 0 ∧
    ∫ ω, (horvitzThompsonEst (1 / 2) (z ω) (potentialOutcome h 0 (fun _ ↦ 0) (z ω)) -
      gate h 0 (fun _ ↦ 0)) ^ 2 ∂P = 1 / 2 := by
  intro hp P z K h β₁ β₂ X
  have : IsProbabilityMeasure P := isProbabilityMeasure_bernoulliDesignMeasure (1 / 2) hp
  have hprops := bernoulliDesignMeasure_properties (ι := Fin 4) (1 / 2) hp
  have hK : K.PosSemidef := Matrix.PosSemidef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hmean0 : dotProduct h (onesVec (Fin 4)) = 0 := by
    simp [h, onesVec_apply, dotProduct, Fin.sum_univ_four]
  have hhom : IsKernelHomophilous K 0 h := by
    change dotProduct h (K *ᵥ h) ≤ 0
    simp [K, h, dotProduct, Matrix.mulVec_diagonal, Fin.sum_univ_four]
  have hgate : gate h 0 (fun _ ↦ 0) = 0 := by
    rw [gate_eq_mean_phi h 0 (fun _ ↦ 0) rfl rfl]
    simp [dotProduct]
  have hsq_rad : ∀ i : Fin 4, ∀ ω : Fin 4 → Bool,
      bernoulliDesignRademacher ω i * bernoulliDesignRademacher ω i = 1 := fun i ω ↦ by
    rcases hprops.1 ω i with h1 | h1 <;> rw [h1] <;> norm_num
  have hpt : (fun ω : Fin 4 → Bool ↦
      (horvitzThompsonEst (1 / 2) (z ω) (potentialOutcome h 0 (fun _ ↦ 0) (z ω)) -
        gate h 0 (fun _ ↦ 0)) ^ 2) =
      fun ω ↦ (1 / 2 : ℝ) -
        (1 / 2 : ℝ) * (∏ i ∈ ({2, 3} : Finset (Fin 4)), bernoulliDesignRademacher ω i) := by
    ext ω; rw [hgate, sub_zero]
    have hht : horvitzThompsonEst (1 / 2) (z ω) (potentialOutcome h 0 (fun _ ↦ 0) (z ω)) =
        (1 / 2 : ℝ) * (bernoulliDesignRademacher ω 2 - bernoulliDesignRademacher ω 3) := by
      rw [show z ω = boolVecToBinary ω from rfl, horvitzThompsonEst_half_fin4]
      simp only [potentialOutcome_apply_local, Pi.zero_apply, zero_mul, add_zero, h, dotProduct,
        Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
      ring
    rw [hht, prod_bernoulliDesignRademacher_23]
    linear_combination (1 / 4 : ℝ) * (hsq_rad 2 ω) + (1 / 4 : ℝ) * (hsq_rad 3 ω)
  have hi23 : Integrable (fun ω : Fin 4 → Bool ↦
      (1 / 2 : ℝ) * ∏ i ∈ ({2, 3} : Finset (Fin 4)), bernoulliDesignRademacher ω i) P :=
    (integrable_prod_bernoulliDesign_half hp {2, 3}).const_mul (1 / 2 : ℝ)
  refine ⟨hK, hmean0, hhom, by simp, ?_⟩
  rw [hpt, integral_sub (integrable_const (1 / 2 : ℝ)) hi23, integral_const, probReal_univ,
    smul_eq_mul, one_mul, integral_const_mul, integral_prod_bernoulliDesign_half hp {2, 3}]
  norm_num

private lemma completeFin4Laplacian_mulVec_of_mean_zero (v : Fin 4 → ℝ)
    (hv : dotProduct v (onesVec (Fin 4)) = 0) :
    weightedLaplacian completeFin4Weight *ᵥ v = (4 : ℝ) • v := by
  have hsum : v 0 + v 1 + v 2 + v 3 = 0 := by
    simpa [dotProduct, onesVec_apply, Fin.sum_univ_four] using hv
  ext i
  rw [weightedLaplacian_eq_local, Matrix.sub_mulVec, Pi.sub_apply, Matrix.mulVec_diagonal,
    Pi.smul_apply, smul_eq_mul, weightedDegree_completeFin4 i]
  fin_cases i <;>
    simp only [Matrix.mulVec, dotProduct, completeFin4Weight_apply, Fin.sum_univ_four] <;>
    simp <;> linarith

private lemma completeFin4Laplacian_pseudoInverse_mulVec_of_mean_zero (v : Fin 4 → ℝ)
    (hv : dotProduct v (onesVec (Fin 4)) = 0) :
    (weightedLaplacian completeFin4Weight).covariancePseudoInverse *ᵥ v = (1 / 4 : ℝ) • v := by
  have h1 := mul_pseudoInverse_mulVec_of_dotProduct_one_eq_zero isConnectedLaplacian_completeFin4 hv
  rw [(Matrix.commute_covariancePseudoInverse (weightedLaplacian completeFin4Weight)).eq,
    ← Matrix.mulVec_mulVec, completeFin4Laplacian_mulVec_of_mean_zero v hv, Matrix.mulVec_smul]
    at h1
  ext i; have hi := congrFun h1 i; simp only [Pi.smul_apply, smul_eq_mul] at hi ⊢; linarith

private lemma completeFin4Laplacian_pseudoInverse_eq :
    (weightedLaplacian completeFin4Weight).covariancePseudoInverse =
      (1 / 4 : ℝ) • ((1 : Matrix (Fin 4) (Fin 4) ℝ) - (1 / 4 : ℝ) • onesMatrix (Fin 4)) := by
  have hcol : ∀ j : Fin 4,
      (weightedLaplacian completeFin4Weight).covariancePseudoInverse *ᵥ Pi.single j (1 : ℝ) =
        ((1 / 4 : ℝ) • ((1 : Matrix (Fin 4) (Fin 4) ℝ) -
          (1 / 4 : ℝ) • onesMatrix (Fin 4))) *ᵥ Pi.single j (1 : ℝ) := by
    intro j
    let u : Fin 4 → ℝ := Pi.single j 1 - (1 / 4 : ℝ) • onesVec (Fin 4)
    have hu0 : dotProduct u (onesVec (Fin 4)) = 0 := by
      simp only [u, dotProduct, onesVec_apply]
      fin_cases j <;> simp
    have hsplit : Pi.single j (1 : ℝ) = u + (1 / 4 : ℝ) • onesVec (Fin 4) := by simp [u]
    rw [hsplit, Matrix.mulVec_add, Matrix.mulVec_smul,
      completeFin4Laplacian_pseudoInverse_mulVec_of_mean_zero u hu0,
      weightedLaplacian_pseudoInverse_mulVec_one isWeightedGraph_completeFin4, smul_zero, add_zero]
    rw [← hsplit, Matrix.smul_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec]
    ext i; fin_cases i <;> fin_cases j <;>
      simp [u, onesMatrix_apply, onesVec_apply]
  ext i j
  have h := congrFun (hcol j) i
  simpa [Matrix.mulVec_single] using h

/-- **Discrepancy counterexample (Appendix F.1, Example 8 kernel swap)**:
on `K₄` (`Fin 4`), `L = weightedLaplacian completeFin4Weight` has `L† = (1 / 4)(I - (1/4) 11ᵀ)` so
`(L†)† = L`. Swapping `Kα¹ = L†` and `Kα² = L` fails both constraints and trace evaluations:
`v = ![1, -1, 0, 0]` has `vᵀ L† v = 1 / 2 ≤ 1` but `vᵀ L v = 8 > 1`; `(1 / 2) v` has
`((1/2) v)ᵀ L† ((1/2) v) = 1 / 8 ≤ 1` (`1`-interferent) but `((1/2) v)ᵀ L ((1/2) v) = 2 > 1`;
and `Tr(((L†)†) I) = 12 ≠ 3 / 4 = Tr(L† I)`. -/
theorem counterexample_multi_kernel_swap :
    let L := weightedLaplacian completeFin4Weight
    let v : Fin 4 → ℝ := ![1, -1, 0, 0]
    let w : Fin 4 → ℝ := (1 / 2 : ℝ) • v
    dotProduct v (L.covariancePseudoInverse *ᵥ v) = 1 / 2 ∧
    dotProduct v (L *ᵥ v) = 8 ∧
    dotProduct w (L.covariancePseudoInverse *ᵥ w) = 1 / 8 ∧
    dotProduct w (L *ᵥ w) = 2 ∧
    ((L.covariancePseudoInverse).covariancePseudoInverse * (1 : Matrix (Fin 4) (Fin 4) ℝ)).trace
      = 12 ∧
    (L.covariancePseudoInverse * (1 : Matrix (Fin 4) (Fin 4) ℝ)).trace = 3 / 4 := by
  intro L v w
  have hv0 : dotProduct v (onesVec (Fin 4)) = 0 := by
    simp [v, onesVec_apply, dotProduct, Fin.sum_univ_four]
  have hvv : dotProduct v v = 2 := by
    simp [v, dotProduct, Fin.sum_univ_four]; norm_num
  have hLv : L *ᵥ v = (4 : ℝ) • v := completeFin4Laplacian_mulVec_of_mean_zero v hv0
  have hLdv : L.covariancePseudoInverse *ᵥ v = (1 / 4 : ℝ) • v :=
    completeFin4Laplacian_pseudoInverse_mulVec_of_mean_zero v hv0
  have htrL : L.trace = 12 := by
    dsimp only [L]
    rw [weightedLaplacian_eq_local]
    simp [Matrix.trace, weightedDegree_completeFin4, completeFin4Weight_apply]
    norm_num
  have htrLd : L.covariancePseudoInverse.trace = 3 / 4 := by
    rw [completeFin4Laplacian_pseudoInverse_eq]
    simp [Matrix.trace, onesMatrix_apply]; norm_num
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hLdv, dotProduct_smul, smul_eq_mul, hvv]; norm_num
  · rw [hLv, dotProduct_smul, smul_eq_mul, hvv]; norm_num
  · simp only [w, Matrix.mulVec_smul, hLdv, dotProduct_smul, smul_dotProduct, smul_eq_mul, hvv]
    norm_num
  · simp only [w, Matrix.mulVec_smul, hLv, dotProduct_smul, smul_dotProduct, smul_eq_mul, hvv]
    norm_num
  · rw [Matrix.mul_one, covariancePseudoInverse_covariancePseudoInverse
      isConnectedLaplacian_completeFin4.1, htrL]
  · rw [Matrix.mul_one, htrLd]

/-- **Discrepancy counterexample (Theorem 10, Appendix J.2 restatement, and Appendix J.3)**:
omitting `|·|` in `⟨s(z), 1/n⟩ ≤ √δ` allows negative
`⟨s(z), 1/n⟩` when `δ = 0`: on `K₄` (`Fin 4`) with `p = 1 / 2`, `a = b = η = γ = κ = δ = 0`, and
`s(z) = -((z 0 - z 1) ^ 2) • 1`, all stated hypotheses hold (including `⟨s(z), 1/n⟩ ≤ √0`), yet
the stated `7 (...)` RHS is `0` while `𝔼[(τ_hat - τ)²] = 1 / 4 > 0`. -/
theorem counterexample_thm_mse_bound_general_HT_abs :
    let L := weightedLaplacian completeFin4Weight
    let hp : (1 / 2 : ℝ) ∈ Set.Icc 0 1 := ⟨by norm_num, by norm_num⟩
    let P := bernoulliDesignMeasure (ι := Fin 4) (1 / 2) hp
    let z : (Fin 4 → Bool) → Fin 4 → ℝ := boolVecToBinary
    let n : ℝ := (Fintype.card (Fin 4) : ℝ)
    let s : (Fin 4 → ℝ) → Fin 4 → ℝ := fun z' ↦ -((z' 0 - z' 1) ^ 2) • onesVec (Fin 4)
    IsConnectedLaplacian L ∧
    s 0 = 0 ∧
    s (onesVec (Fin 4)) = 0 ∧
    IsInterferent L 0 s ∧
    (∀ z', IsBinaryVec z' → dotProduct (s z') ((1 / n) • onesVec (Fin 4)) ≤ Real.sqrt 0) ∧
    ∫ ω, (horvitzThompsonEst (1 / 2) (z ω) (potentialOutcome 0 0 s (z ω)) -
      gate 0 0 s) ^ 2 ∂P = 1 / 4 := by
  intro L hp P z n s
  have : IsProbabilityMeasure P := isProbabilityMeasure_bernoulliDesignMeasure (1 / 2) hp
  have hprops := bernoulliDesignMeasure_properties (ι := Fin 4) (1 / 2) hp
  have hs0 : s 0 = 0 := by simp [s]
  have hs1 : s (onesVec (Fin 4)) = 0 := by simp [s, onesVec_apply]
  have hs_int : IsInterferent L 0 s := fun z' _ ↦ by
    dsimp only [s, L]
    rw [Matrix.mulVec_smul,
      weightedLaplacian_pseudoInverse_mulVec_one isWeightedGraph_completeFin4,
      smul_zero, dotProduct_zero]
  have hs_mean : ∀ z', IsBinaryVec z' →
      dotProduct (s z') ((1 / n) • onesVec (Fin 4)) ≤ Real.sqrt 0 := fun z' _ ↦ by
    have hdot : dotProduct (s z') ((1 / n) • onesVec (Fin 4)) = -((z' 0 - z' 1) ^ 2) := by
      simp only [s, dotProduct_smul, smul_dotProduct, smul_eq_mul, n, Fintype.card_fin]
      have h11 : dotProduct (onesVec (Fin 4)) (onesVec (Fin 4)) = 4 := by
        simp [dotProduct, onesVec_apply]
      rw [h11]; ring
    rw [hdot, Real.sqrt_zero, neg_nonpos]; exact sq_nonneg _
  have hgate : gate (0 : Fin 4 → ℝ) 0 s = 0 := by
    rw [gate_eq_mean_phi 0 0 s hs0 hs1]; simp [dotProduct]
  have hpt : (fun ω : Fin 4 → Bool ↦
      (horvitzThompsonEst (1 / 2) (z ω) (potentialOutcome 0 0 s (z ω)) - gate 0 0 s) ^ 2) =
      fun ω ↦ (1 / 4 : ℝ) +
        (-1 / 4 : ℝ) * (∏ i ∈ ({0, 1} : Finset (Fin 4)), bernoulliDesignRademacher ω i) +
        (1 / 4 : ℝ) * (∏ i ∈ ({2, 3} : Finset (Fin 4)), bernoulliDesignRademacher ω i) +
        (-1 / 4 : ℝ) * (∏ i ∈ ({0, 1, 2, 3} : Finset (Fin 4)), bernoulliDesignRademacher ω i) := by
    ext ω; rw [hgate, sub_zero]
    have hht : horvitzThompsonEst (1 / 2) (z ω) (potentialOutcome 0 0 s (z ω)) =
        -(1 / 4 : ℝ) * (1 - bernoulliDesignRademacher ω 0 * bernoulliDesignRademacher ω 1) *
          (bernoulliDesignRademacher ω 2 + bernoulliDesignRademacher ω 3) := by
      rw [show z ω = boolVecToBinary ω from rfl, horvitzThompsonEst_half_fin4]
      simp only [potentialOutcome_apply_local, Pi.zero_apply, zero_add, zero_mul, s, dotProduct,
        Fin.sum_univ_four, Pi.smul_apply, smul_eq_mul, onesVec_apply, boolVecToBinary_eq_rademacher]
      rcases hprops.1 ω 0 with h0 | h0 <;> rcases hprops.1 ω 1 with h1 | h1 <;>
        rw [h0, h1] <;> ring
    rw [hht, prod_bernoulliDesignRademacher_01, prod_bernoulliDesignRademacher_23,
      prod_bernoulliDesignRademacher_0123]
    rcases hprops.1 ω 0 with h0 | h0 <;> rcases hprops.1 ω 1 with h1 | h1 <;>
      rcases hprops.1 ω 2 with h2 | h2 <;> rcases hprops.1 ω 3 with h3 | h3 <;>
      rw [h0, h1, h2, h3] <;> norm_num
  refine ⟨isConnectedLaplacian_completeFin4, hs0, hs1, hs_int, hs_mean, ?_⟩
  rw [hpt]
  exact integral_bernoulli_quarter_combo hp (-1 / 4) (1 / 4) (-1 / 4)

/-- **Discrepancy counterexample (Appendix F.3, Example 12 absolute value)**:
omitting `|·|` on the LHS of `⟨1, s(z) - s(1)⟩ ≤ |vᵀ(1 - z)|` allows `⟨1, s(z) - s(1)⟩ = -2 ≤ 0`
for `z = ![0, 1, 1, 1]`, `A = 0`, `v = 0`, and `s(z') = (z' 0 - 1) • ![0, 0, 1, 1]`, violating the
absolute-value upper bound at `p = 1 / 4` (`2 ≠ 0`). -/
theorem counterexample_quad_interference_bound_abs :
    let p : ℝ := 1 / 4
    let n : ℝ := (Fintype.card (Fin 4) : ℝ)
    let c₁ : ℝ := (1 / 2 : ℝ) * (1 / (n * p) - 1 / ((1 - p) * n))
    let β₁ : ℝ := 1 / (2 * n * p * (1 - p))
    let z : Fin 4 → ℝ := ![0, 1, 1, 1]
    let A : Matrix (Fin 4) (Fin 4) ℝ := 0
    let v : Fin 4 → ℝ := 0
    let s : (Fin 4 → ℝ) → Fin 4 → ℝ := fun z' ↦ (z' 0 - 1) • (![0, 0, 1, 1] : Fin 4 → ℝ)
    |dotProduct (z - onesVec (Fin 4)) (s z - s (onesVec (Fin 4)))| ≤
      dotProduct (z - onesVec (Fin 4)) (A *ᵥ (z - onesVec (Fin 4))) ∧
    dotProduct (onesVec (Fin 4)) (s z - s (onesVec (Fin 4))) ≤ |dotProduct v (onesVec (Fin 4) - z)|
    ∧ 2 * |β₁| * dotProduct (z - onesVec (Fin 4)) (A *ᵥ (z - onesVec (Fin 4))) +
        |c₁ + β₁| * |dotProduct v (onesVec (Fin 4) - z)| <
      |dotProduct (s z - s (onesVec (Fin 4)))
        (fun i ↦ z i / (n * p) - (1 - z i) / ((1 - p) * n))| := by
  intro p n c₁ β₁ z A v s
  have hdiff : s z - s (onesVec (Fin 4)) = ![(0 : ℝ), 0, -1, -1] := by
    ext i; fin_cases i <;> simp [s, z, onesVec_apply]
  have hn4 : n = 4 := by dsimp only [n]; rw [Fintype.card_fin]; norm_num
  have hβ₁ : β₁ = 2 / 3 := by dsimp only [β₁, p]; rw [hn4]; norm_num
  have hc₁ : c₁ = 1 / 3 := by dsimp only [c₁, p]; rw [hn4]; norm_num
  rw [hdiff, hβ₁, hc₁, hn4]
  refine ⟨?_, ?_, ?_⟩
  · simp [z, A, onesVec_apply, dotProduct, Fin.sum_univ_four]
  · simp [v, onesVec_apply, dotProduct, Fin.sum_univ_four]
  · simp [z, A, v, onesVec_apply, dotProduct, Fin.sum_univ_four, p]

/-- **Discrepancy counterexample (Algorithm 2, Appendix D.2)**:
at `η = 4`, `ω_A = 2`, `n = 4`, `q = 2`, `κ̃ = 2`, including the extraneous `η` factor from
Algorithm 2 Step 3 yields `λ_bad = 1 / 17` instead of the unique minimizer `λ_opt = 1 / 3`
(worsening `ω_A² n/(1 - λ) + κ̃ n^{1/q}/λ` from `36` to `85`); the second conjunct records that
`ω_A² n / λ² - κ̃ n^{1/q} / λ² = 108 ≠ 0` at `λ_opt = 1 / 3`. -/
theorem counterexample_alg_gramschmidt_lambda_and_deriv :
    let η : ℝ := 4; let ξ : ℝ := 2; let n : ℝ := 4; let κ : ℝ := 2
    let nq : ℝ := n ^ (1 / (2 : ℝ))
    let lam_opt := gswOptimalLambda (ξ ^ 2 * n) (κ * nq)
    let lam_bad : ℝ := (κ * nq) / (η * ξ ^ 2 * n + κ * nq)
    lam_opt = 1 / 3 ∧ lam_bad = 1 / 17 ∧
    ξ ^ 2 * n / (1 - lam_opt) + κ * nq / lam_opt <
      ξ ^ 2 * n / (1 - lam_bad) + κ * nq / lam_bad ∧
    ξ ^ 2 * n / lam_opt ^ 2 - κ * nq / lam_opt ^ 2 = 108 := by
  intro η ξ n κ nq lam_opt lam_bad
  have hnq : nq = 2 := by
    dsimp only [nq, n]
    rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, ← Real.rpow_natCast,
      ← Real.rpow_mul (by norm_num)]
    norm_num
  have hsqrt1 : Real.sqrt (κ * nq) = 2 := by
    rw [show κ * nq = (2 : ℝ) ^ 2 by rw [hnq]; dsimp only [κ]; norm_num, Real.sqrt_sq (by norm_num)]
  have hsqrt2 : Real.sqrt (ξ ^ 2 * n) = 4 := by
    rw [show ξ ^ 2 * n = (4 : ℝ) ^ 2 by dsimp only [ξ, n]; norm_num, Real.sqrt_sq (by norm_num)]
  have hopt : lam_opt = 1 / 3 := by
    dsimp only [lam_opt]
    rw [gswOptimalLambda_eq_local, hsqrt1, hsqrt2]
    norm_num
  have hbad : lam_bad = 1 / 17 := by
    dsimp only [lam_bad, η, ξ, n, κ]
    rw [hnq]
    norm_num
  refine ⟨hopt, hbad, ?_, ?_⟩
  · rw [hopt, hbad, hnq]
    norm_num [ξ, n, κ]
  · rw [hopt, hnq]
    norm_num [ξ, n, κ]

/-- **Discrepancy counterexample (Appendix I DiM sign) and `1 1ᵀ` square-root scaling check**:
1. On `Fin 4` with `z = ![1, 1, 0, 0]`, `n₁ = n₀ = 2`, `α = φ = 0`, and `s(z) = ![0, 0, 1, 1]`,
   the true DiM estimate `τ_hat_DiM = -1` while using `- s(z)` (Appendix I) flips it to `+1`.
2. Without `n^{-1/2}` scaling, `(onesMatrix (Fin 4))ᵀ * onesMatrix (Fin 4) = 4 • onesMatrix (Fin 4)
   ≠ onesMatrix (Fin 4)`, confirming why the PSD square root `n^{-1/2} (1 1ᵀ)` is required in the
   stacked covariate block (`gswStackedMatrix`). -/
theorem counterexample_section_dim_sign_and_caste_ones :
    let z : Fin 4 → ℝ := ![1, 1, 0, 0]
    let s : (Fin 4 → ℝ) → Fin 4 → ℝ := fun _ ↦ ![0, 0, 1, 1]
    diffInMeansEst 2 2 z (potentialOutcome 0 0 s z) = -1 ∧
    diffInMeansEst 2 2 z (fun i ↦ - s z i) = 1 ∧
    (onesMatrix (Fin 4))ᵀ * onesMatrix (Fin 4) = (4 : ℝ) • onesMatrix (Fin 4) ∧
    ((onesMatrix (Fin 4))ᵀ * onesMatrix (Fin 4)) 0 0 ≠ onesMatrix (Fin 4) 0 0 := by
  intro z s
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [diffInMeansEst_eq_local]
    simp [z, s, potentialOutcome_apply_local, dotProduct, Fin.sum_univ_four]
    norm_num
  · rw [diffInMeansEst_eq_local]
    simp [z, s, dotProduct, Fin.sum_univ_four]
    norm_num
  · ext i j
    simp [Matrix.mul_apply, onesMatrix_apply]
  · simp [Matrix.mul_apply, onesMatrix_apply]

end DiscrepancyCounterexamples

end Papers.arxiv_2601_17145
