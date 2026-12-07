module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xuyuan Wang, Donglin Han, "A Replica
   Exchange Markov Chain Monte Carlo Method for Disconnected Implicit Manifolds via Tubular
   Relaxation", arXiv:2604.22055 (v1), https://arxiv.org/abs/2604.22055. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.MonteCarlo.MetropolisHastings
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Probability.Distributions.Uniform
public import Mathlib.Probability.Kernel.Irreducible
public import TauCeti.Probability.Kernel.Matrix.Basic
import Papers.arxiv_2604_22055.Defs
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import TauCeti.Probability.Kernel.Invariance
import TauCeti.Probability.Kernel.Reachability

/-!
# Counterexamples for Replica-Exchange Convergence and Case Study C3 (`arXiv:2604.22055v1`)

Formal counterexamples for Theorem 4.4 and Case Study C3 (Section 5.3)
of `arXiv:2604.22055v1`, built under standard Lean axioms:

1. **Counterexample 3a** (Theorem 4.4, non-reversible composition): Two lazy symmetric
   Markov kernels `ce3Kernel1`, `ce3Kernel2` on `Fin 3` are each reversible with respect to the
   uniform probability measure `ce3Uniform`, and their composition `ce3Kernel2 ∘ₖ ce3Kernel1`
   leaves `ce3Uniform` invariant yet fails to be `ce3Uniform`-reversible because the two kernels
   do not commute.
2. **Counterexample 3b** (Theorem 4.4, periodicity of `K`-step powers and zero MH
   rejection probability): The deterministic swap kernel `ce3SwapKernel` on `Fin 2` is reversible
   and irreducible with respect to `ce3Uniform2`, whereas its square `ce3SwapKernel ^ 2` equals
   `Kernel.id` and fails irreducibility. Moreover, whenever the Metropolis–Hastings density-Jacobian
   ratio satisfies `r ≥ 1`, the rejection probability `1 - min 1 r` vanishes rather than being
   strictly positive (`1 - α(z, S(z)) = 0`), and a symmetric unit-ratio involution exchange kernel
   has zero self-transition probability `P(z, {z}) = 0`.
3. **Counterexample 4** (Section 5.3, tetrahedral bond-matrix determinant and Boltzmann ratio):
   For any unit bond vectors `q₂, q₃, q₄ ∈ ℝ³` satisfying the regular tetrahedral inner-product
   constraints `⟪qᵢ, qⱼ⟫_ℝ = -1/3` (`i ≠ j`), the `3 × 3` bond matrix `ce4BondMatrix q₂ q₃ q₄`
   satisfies `|(ce4BondMatrix q₂ q₃ q₄).det| = 4√3 / 9 ≠ √2 / 12` (the regular unit-edge
   tetrahedron volume `√2 / 12` differs from the parallelepiped determinant of unit center-to-vertex
   bonds), and at `α = 6` the resulting Boltzmann component ratio is
   `exp(-(2 · 6 · (4√3 / 9))) ≠ exp(-√2)`.

## Main declarations

- `Papers.arxiv_2604_22055.ce3Uniform`, `Papers.arxiv_2604_22055.ce3Kernel1`,
  `Papers.arxiv_2604_22055.ce3Kernel2`,
  `Papers.arxiv_2604_22055.ce3_kernel1_isReversible`,
  `Papers.arxiv_2604_22055.ce3_kernel2_isReversible`,
  `Papers.arxiv_2604_22055.ce3_comp_invariant`,
  `Papers.arxiv_2604_22055.ce3_comp_not_isReversible`: Non-reversibility of the composition of
  two reversible Markov kernels.
- `Papers.arxiv_2604_22055.ce3Uniform2`, `Papers.arxiv_2604_22055.ce3SwapKernel`,
  `Papers.arxiv_2604_22055.ce3_swap_isReversible`,
  `Papers.arxiv_2604_22055.ce3_swap_isIrreducible`,
  `Papers.arxiv_2604_22055.ce3_swap_sq_eq_id`,
  `Papers.arxiv_2604_22055.ce3_swap_sq_not_isIrreducible`,
  `Papers.arxiv_2604_22055.ce3_mh_rejection_eq_zero_of_one_le`,
  `Papers.arxiv_2604_22055.ce3_mh_swap_self_transition_eq_zero`: Periodicity and zero-rejection
  counterexamples.
- `Papers.arxiv_2604_22055.ce4BondMatrix`,
  `Papers.arxiv_2604_22055.ce4_det_sq_eq`,
  `Papers.arxiv_2604_22055.ce4_abs_det_bondMatrix_eq`,
  `Papers.arxiv_2604_22055.ce4_exists_tetrahedral_config`,
  `Papers.arxiv_2604_22055.ce4_tetrahedral_constant_lt`,
  `Papers.arxiv_2604_22055.ce4_tetrahedral_constant_ne`,
  `Papers.arxiv_2604_22055.ce4_boltzmann_ratio_lt`,
  `Papers.arxiv_2604_22055.ce4_boltzmann_ratio_ne`: Tetrahedral signed-volume and Boltzmann-ratio
  verification for Case Study C3.

## Source correspondence

- `Journal_of_Computational_and_Graphical_Statistics_template.tex`
  (`arXiv:2604.22055v1`), Theorem 4.4 and Section 5.3 (Case Study C3).
-/

public section

namespace Papers.arxiv_2604_22055

open MeasureTheory ProbabilityTheory Filter Topology Metric Set
open scoped ENNReal NNReal InnerProductSpace Real Matrix

section Counterexample3a

/-- Uniform probability measure on `Fin 3`. -/
noncomputable def ce3Uniform : Measure (Fin 3) :=
  Measure.uniformOfFinset Finset.univ

lemma ce3Uniform_def :
    ce3Uniform = Measure.uniformOfFinset (Finset.univ : Finset (Fin 3)) := by
  rfl

@[simp]
lemma ce3Uniform_apply_singleton (i : Fin 3) :
    ce3Uniform {i} = (3 : ℝ≥0∞)⁻¹ := by
  rw [ce3Uniform_def, Measure.uniformOfFinset_apply_singleton_of_mem (Finset.mem_univ i)]
  simp

theorem ce3_isProbabilityMeasure_uniform : IsProbabilityMeasure ce3Uniform where
  measure_univ := by
    rw [ce3Uniform_def, Measure.uniformOfFinset_apply]
    simp only [mem_univ, Finset.filter_true_of_mem fun _ _ ↦ trivial, Finset.card_univ,
      Fintype.card_fin, Nat.cast_ofNat]
    exact ENNReal.div_self (by norm_num) (by simp)

/-- First `3 × 3` symmetric row-stochastic matrix mixing states `{0, 1}` and fixing `2`. -/
noncomputable def ce3Mat1 : Matrix (Fin 3) (Fin 3) ℝ≥0 :=
  ![![(2 : ℝ≥0)⁻¹, (2 : ℝ≥0)⁻¹, 0],
    ![(2 : ℝ≥0)⁻¹, (2 : ℝ≥0)⁻¹, 0],
    ![0, 0, 1]]

lemma ce3Mat1_def :
    ce3Mat1 =
      ![![(2 : ℝ≥0)⁻¹, (2 : ℝ≥0)⁻¹, 0],
        ![(2 : ℝ≥0)⁻¹, (2 : ℝ≥0)⁻¹, 0],
        ![0, 0, 1]] := by
  rfl

/-- Second `3 × 3` symmetric row-stochastic matrix fixing `0` and mixing states `{1, 2}`. -/
noncomputable def ce3Mat2 : Matrix (Fin 3) (Fin 3) ℝ≥0 :=
  ![![1, 0, 0],
    ![0, (2 : ℝ≥0)⁻¹, (2 : ℝ≥0)⁻¹],
    ![0, (2 : ℝ≥0)⁻¹, (2 : ℝ≥0)⁻¹]]

lemma ce3Mat2_def :
    ce3Mat2 =
      ![![1, 0, 0],
        ![0, (2 : ℝ≥0)⁻¹, (2 : ℝ≥0)⁻¹],
        ![0, (2 : ℝ≥0)⁻¹, (2 : ℝ≥0)⁻¹]] := by
  rfl

theorem ce3Mat1_mem_rowStochastic : ce3Mat1 ∈ Matrix.rowStochastic ℝ≥0 (Fin 3) := by
  rw [Matrix.mem_rowStochastic_iff_sum]
  refine ⟨fun _ _ ↦ by positivity, fun i ↦ ?_⟩
  rw [Fin.sum_univ_three, ce3Mat1_def]
  fin_cases i <;> norm_num

theorem ce3Mat2_mem_rowStochastic : ce3Mat2 ∈ Matrix.rowStochastic ℝ≥0 (Fin 3) := by
  rw [Matrix.mem_rowStochastic_iff_sum]
  refine ⟨fun _ _ ↦ by positivity, fun i ↦ ?_⟩
  rw [Fin.sum_univ_three, ce3Mat2_def]
  fin_cases i <;> norm_num

/-- Row-stochastic submonoid element for `ce3Mat1`. -/
noncomputable def ce3Stoch1 : Matrix.rowStochastic ℝ≥0 (Fin 3) :=
  ⟨ce3Mat1, ce3Mat1_mem_rowStochastic⟩

lemma ce3Stoch1_def :
    ce3Stoch1 = ⟨ce3Mat1, ce3Mat1_mem_rowStochastic⟩ := by
  rfl

/-- Row-stochastic submonoid element for `ce3Mat2`. -/
noncomputable def ce3Stoch2 : Matrix.rowStochastic ℝ≥0 (Fin 3) :=
  ⟨ce3Mat2, ce3Mat2_mem_rowStochastic⟩

lemma ce3Stoch2_def :
    ce3Stoch2 = ⟨ce3Mat2, ce3Mat2_mem_rowStochastic⟩ := by
  rfl

/-- First reversible Markov transition kernel on `Fin 3`. -/
noncomputable def ce3Kernel1 : Kernel (Fin 3) (Fin 3) :=
  Matrix.rowStochastic.toKernel ce3Stoch1

lemma ce3Kernel1_def :
    ce3Kernel1 = Matrix.rowStochastic.toKernel ce3Stoch1 := by
  rfl

/-- Second reversible Markov transition kernel on `Fin 3`. -/
noncomputable def ce3Kernel2 : Kernel (Fin 3) (Fin 3) :=
  Matrix.rowStochastic.toKernel ce3Stoch2

lemma ce3Kernel2_def :
    ce3Kernel2 = Matrix.rowStochastic.toKernel ce3Stoch2 := by
  rfl

theorem ce3_isMarkovKernel1 : IsMarkovKernel ce3Kernel1 := by
  rw [ce3Kernel1_def]
  infer_instance

theorem ce3_isMarkovKernel2 : IsMarkovKernel ce3Kernel2 := by
  rw [ce3Kernel2_def]
  infer_instance

theorem ce3_mat_mul_noncomm :
    (ce3Mat1 * ce3Mat2) 0 2 ≠ (ce3Mat1 * ce3Mat2) 2 0 := by
  rw [Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_three, Fin.sum_univ_three,
    ce3Mat1_def, ce3Mat2_def]
  norm_num

theorem ce3_kernel1_isReversible : ce3Kernel1.IsReversible ce3Uniform := by
  rw [Kernel.isReversible_iff_singleton]
  intro x y
  rw [ce3Uniform_apply_singleton, ce3Uniform_apply_singleton, ce3Kernel1_def,
    Matrix.rowStochastic.toKernel_apply_singleton,
    Matrix.rowStochastic.toKernel_apply_singleton, ce3Stoch1_def]
  congr 1
  change (ce3Mat1 x y : ℝ≥0∞) = (ce3Mat1 y x : ℝ≥0∞)
  congr 1
  rw [ce3Mat1_def]
  fin_cases x <;> fin_cases y <;> rfl

theorem ce3_kernel2_isReversible : ce3Kernel2.IsReversible ce3Uniform := by
  rw [Kernel.isReversible_iff_singleton]
  intro x y
  rw [ce3Uniform_apply_singleton, ce3Uniform_apply_singleton, ce3Kernel2_def,
    Matrix.rowStochastic.toKernel_apply_singleton,
    Matrix.rowStochastic.toKernel_apply_singleton, ce3Stoch2_def]
  congr 1
  change (ce3Mat2 x y : ℝ≥0∞) = (ce3Mat2 y x : ℝ≥0∞)
  congr 1
  rw [ce3Mat2_def]
  fin_cases x <;> fin_cases y <;> rfl

theorem ce3_comp_invariant :
    (ce3Kernel2 ∘ₖ ce3Kernel1).Invariant ce3Uniform := by
  have h1 : IsMarkovKernel ce3Kernel1 := ce3_isMarkovKernel1
  have h2 : IsMarkovKernel ce3Kernel2 := ce3_isMarkovKernel2
  exact ce3_kernel2_isReversible.invariant.comp ce3_kernel1_isReversible.invariant

theorem ce3_comp_not_isReversible :
    ¬ (ce3Kernel2 ∘ₖ ce3Kernel1).IsReversible ce3Uniform := by
  rw [Kernel.isReversible_iff_singleton]
  intro hrev
  have h02 := hrev 0 2
  rw [ce3Uniform_apply_singleton, ce3Uniform_apply_singleton, ce3Kernel1_def, ce3Kernel2_def,
    ← Matrix.rowStochastic.toKernel_mul,
    Matrix.rowStochastic.toKernel_apply_singleton,
    Matrix.rowStochastic.toKernel_apply_singleton] at h02
  have hc : (3 : ℝ≥0∞)⁻¹ ≠ 0 := ENNReal.inv_ne_zero.mpr (by simp)
  have ht : (3 : ℝ≥0∞)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.mpr (by norm_num)
  have hentry : (((ce3Stoch1 * ce3Stoch2).val 0 2 : ℝ≥0) : ℝ≥0∞) =
      (((ce3Stoch1 * ce3Stoch2).val 2 0 : ℝ≥0) : ℝ≥0∞) :=
    (ENNReal.mul_right_inj hc ht).mp h02
  have hnn : (ce3Stoch1 * ce3Stoch2).val 0 2 = (ce3Stoch1 * ce3Stoch2).val 2 0 :=
    ENNReal.coe_inj.mp hentry
  rw [Submonoid.coe_mul, ce3Stoch1_def, ce3Stoch2_def] at hnn
  exact ce3_mat_mul_noncomm hnn

end Counterexample3a

section Counterexample3b

/-- Uniform probability measure on `Fin 2`. -/
noncomputable def ce3Uniform2 : Measure (Fin 2) :=
  Measure.uniformOfFinset Finset.univ

lemma ce3Uniform2_def :
    ce3Uniform2 = Measure.uniformOfFinset (Finset.univ : Finset (Fin 2)) := by
  rfl

@[simp]
lemma ce3Uniform2_apply_singleton (i : Fin 2) :
    ce3Uniform2 {i} = (2 : ℝ≥0∞)⁻¹ := by
  rw [ce3Uniform2_def, Measure.uniformOfFinset_apply_singleton_of_mem (Finset.mem_univ i)]
  simp

theorem ce3_isProbabilityMeasure_uniform2 : IsProbabilityMeasure ce3Uniform2 where
  measure_univ := by
    rw [ce3Uniform2_def, Measure.uniformOfFinset_apply]
    simp only [mem_univ, Finset.filter_true_of_mem fun _ _ ↦ trivial, Finset.card_univ,
      Fintype.card_fin, Nat.cast_ofNat]
    exact ENNReal.div_self (by norm_num) (by simp)

private lemma ce3Uniform2_eq_smul_count :
    ce3Uniform2 = (2 : ℝ≥0∞)⁻¹ • (Measure.count : Measure (Fin 2)) := by
  refine Measure.ext_of_singleton fun i ↦ ?_
  rw [ce3Uniform2_apply_singleton, smul_apply, Measure.count_singleton, smul_eq_mul,
    mul_one]

/-- Deterministic swap matrix `[[0, 1], [1, 0]]` on `Fin 2`. -/
def ce3SwapMat : Matrix (Fin 2) (Fin 2) ℝ≥0 :=
  ![![0, 1], ![1, 0]]

lemma ce3SwapMat_def :
    ce3SwapMat = ![![(0 : ℝ≥0), 1], ![1, 0]] := by
  rfl

theorem ce3SwapMat_mem_rowStochastic : ce3SwapMat ∈ Matrix.rowStochastic ℝ≥0 (Fin 2) := by
  rw [Matrix.mem_rowStochastic_iff_sum]
  refine ⟨fun _ _ ↦ by positivity, fun i ↦ ?_⟩
  rw [Fin.sum_univ_two, ce3SwapMat_def]
  fin_cases i <;> norm_num

/-- Row-stochastic submonoid element for `ce3SwapMat`. -/
def ce3SwapStoch : Matrix.rowStochastic ℝ≥0 (Fin 2) :=
  ⟨ce3SwapMat, ce3SwapMat_mem_rowStochastic⟩

lemma ce3SwapStoch_def :
    ce3SwapStoch = ⟨ce3SwapMat, ce3SwapMat_mem_rowStochastic⟩ := by
  rfl

/-- Period-2 deterministic swap Markov kernel on `Fin 2`. -/
noncomputable def ce3SwapKernel : Kernel (Fin 2) (Fin 2) :=
  Matrix.rowStochastic.toKernel ce3SwapStoch

lemma ce3SwapKernel_def :
    ce3SwapKernel = Matrix.rowStochastic.toKernel ce3SwapStoch := by
  rfl

theorem ce3_isMarkovKernel_swap : IsMarkovKernel ce3SwapKernel := by
  rw [ce3SwapKernel_def]
  infer_instance

theorem ce3_swap_isReversible : ce3SwapKernel.IsReversible ce3Uniform2 := by
  rw [Kernel.isReversible_iff_singleton]
  intro x y
  rw [ce3Uniform2_apply_singleton, ce3Uniform2_apply_singleton, ce3SwapKernel_def,
    Matrix.rowStochastic.toKernel_apply_singleton,
    Matrix.rowStochastic.toKernel_apply_singleton, ce3SwapStoch_def]
  congr 1
  change (ce3SwapMat x y : ℝ≥0∞) = (ce3SwapMat y x : ℝ≥0∞)
  congr 1
  rw [ce3SwapMat_def]
  fin_cases x <;> fin_cases y <;> rfl

theorem ce3_swap_isIrreducible : Kernel.IsIrreducible ce3Uniform2 ce3SwapKernel := by
  have hcount : Kernel.IsIrreducible Measure.count ce3SwapKernel := by
    rw [Kernel.isIrreducible_count_iff_forall_reaches]
    intro x y
    fin_cases x <;> fin_cases y
    · exact Kernel.Reaches.refl 0
    · refine Kernel.reaches_of_pos ?_
      rw [ce3SwapKernel_def, Matrix.rowStochastic.toKernel_apply_singleton, ce3SwapStoch_def]
      change (0 : ℝ≥0∞) < (ce3SwapMat 0 1 : ℝ≥0∞)
      rw [ce3SwapMat_def]
      norm_num
    · refine Kernel.reaches_of_pos ?_
      rw [ce3SwapKernel_def, Matrix.rowStochastic.toKernel_apply_singleton, ce3SwapStoch_def]
      change (0 : ℝ≥0∞) < (ce3SwapMat 1 0 : ℝ≥0∞)
      rw [ce3SwapMat_def]
      norm_num
    · exact Kernel.Reaches.refl 1
  rw [ce3Uniform2_eq_smul_count]
  infer_instance

theorem ce3_swap_sq_eq_id : ce3SwapKernel ^ 2 = Kernel.id := by
  have hsq : ce3SwapStoch ^ 2 = 1 := by
    refine Subtype.ext (Matrix.ext fun i j ↦ ?_)
    rw [pow_two, Submonoid.coe_mul, Submonoid.coe_one, ce3SwapStoch_def]
    change (ce3SwapMat * ce3SwapMat) i j = (1 : Matrix (Fin 2) (Fin 2) ℝ≥0) i j
    rw [Matrix.mul_apply, Fin.sum_univ_two, ce3SwapMat_def]
    fin_cases i <;> fin_cases j <;> norm_num
  rw [ce3SwapKernel_def, ← Matrix.rowStochastic.toKernel_pow, hsq,
    Matrix.rowStochastic.toKernel_one]

theorem ce3_swap_sq_not_isIrreducible :
    ¬ Kernel.IsIrreducible ce3Uniform2 (ce3SwapKernel ^ 2) := by
  intro hirr
  have hpos : ce3Uniform2 {(1 : Fin 2)} > 0 := by
    rw [ce3Uniform2_apply_singleton]
    exact ENNReal.inv_pos.mpr (by simp)
  obtain ⟨n, hn⟩ := hirr.irreducible (measurableSet_singleton (1 : Fin 2)) hpos (0 : Fin 2)
  have hid_pow : (Kernel.id : Kernel (Fin 2) (Fin 2)) ^ n = Kernel.id := by
    rw [← Matrix.rowStochastic.toKernel_one, ← Matrix.rowStochastic.toKernel_pow, one_pow]
  rw [ce3_swap_sq_eq_id, hid_pow, ← Matrix.rowStochastic.toKernel_one,
    Matrix.rowStochastic.toKernel_apply_singleton] at hn
  change (0 : ℝ≥0∞) < ((1 : Matrix (Fin 2) (Fin 2) ℝ≥0) 0 1 : ℝ≥0∞) at hn
  norm_num at hn

/-- Whenever the Metropolis–Hastings density-Jacobian ratio satisfies `1 ≤ r`, the rejection
probability `1 - min 1 r` vanishes, refuting the strict inequality `1 - α(z, S(z)) > 0`
claimed in the proof of Theorem 4.4. -/
theorem ce3_mh_rejection_eq_zero_of_one_le {r : ℝ} (hr : 1 ≤ r) :
    1 - min (1 : ℝ) r = 0 := by
  rw [min_eq_left hr, sub_self]

theorem ce3_mh_not_pos_rejection_of_one_le {r : ℝ} (hr : 1 ≤ r) :
    ¬ (0 < 1 - min (1 : ℝ) r) := by
  rw [ce3_mh_rejection_eq_zero_of_one_le hr]
  exact lt_irrefl 0

/-- For the uniform target weight `π ≡ 1` and deterministic swap involution proposal
`ce3SwapKernel` on `Fin 2`, the Metropolis–Hastings acceptance probability equals `1`
everywhere, the rejection probability `1 - α` vanishes everywhere, and the resulting
accept-reject exchange kernel has zero self-transition probability `P(z, {z}) = 0`. -/
theorem ce3_mh_swap_self_transition_eq_zero (z : Fin 2) :
    targetRatioAcceptProb (fun _ : Fin 2 ↦ (1 : ℝ≥0∞)) z (1 - z) = 1 ∧
      1 - targetRatioAcceptProb (fun _ : Fin 2 ↦ (1 : ℝ≥0∞)) z (1 - z) = 0 ∧
      acceptRejectKernel ce3SwapKernel
        (targetRatioAcceptProb (fun _ : Fin 2 ↦ (1 : ℝ≥0∞))) z {z} = 0 := by
  have hα_fun : targetRatioAcceptProb (fun _ : Fin 2 ↦ (1 : ℝ≥0∞)) = 1 := by
    ext x y
    rw [targetRatioAcceptProb_of_ne_zero (by simp), ENNReal.div_self one_ne_zero
      ENNReal.one_ne_top, min_self]
    rfl
  have hα : targetRatioAcceptProb (fun _ : Fin 2 ↦ (1 : ℝ≥0∞)) z (1 - z) = 1 := by
    rw [hα_fun]
    rfl
  refine ⟨hα, by rw [hα, tsub_self], ?_⟩
  have hmarkov : IsMarkovKernel ce3SwapKernel := ce3_isMarkovKernel_swap
  rw [hα_fun, acceptRejectKernel_one, ce3SwapKernel_def,
    Matrix.rowStochastic.toKernel_apply_singleton, ce3SwapStoch_def]
  change (ce3SwapMat z z : ℝ≥0∞) = 0
  rw [ce3SwapMat_def]
  fin_cases z <;> norm_num

end Counterexample3b

section Counterexample4

private lemma eucl3_sq_norm (p : EuclideanSpace ℝ (Fin 3)) :
    ‖p‖ ^ 2 = p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simp [Real.norm_eq_abs, sq_abs]

private lemma eucl3_inner {p q : EuclideanSpace ℝ (Fin 3)} :
    ⟪p, q⟫_ℝ = p 0 * q 0 + p 1 * q 1 + p 2 * q 2 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
  simp
  ring

private noncomputable def vec3 (x y z : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  x • EuclideanSpace.single 0 1 + y • EuclideanSpace.single 1 1 +
    z • EuclideanSpace.single 2 1

@[simp]
private lemma vec3_zero (x y z : ℝ) : vec3 x y z 0 = x := by
  simp [vec3]

@[simp]
private lemma vec3_one (x y z : ℝ) : vec3 x y z 1 = y := by
  simp [vec3]

@[simp]
private lemma vec3_two (x y z : ℝ) : vec3 x y z 2 = z := by
  simp [vec3]

/-- The `3 × 3` bond matrix `[q₂ q₃ q₄]` with columns `q₂, q₃, q₄ ∈ ℝ³` in Case Study C3
(Section 5.3). -/
def ce4BondMatrix (q₂ q₃ q₄ : EuclideanSpace ℝ (Fin 3)) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ (![q₂, q₃, q₄] j) i

lemma ce4BondMatrix_def (q₂ q₃ q₄ : EuclideanSpace ℝ (Fin 3)) :
    ce4BondMatrix q₂ q₃ q₄ = Matrix.of fun i j ↦ (![q₂, q₃, q₄] j) i := by
  rfl

@[simp]
lemma ce4BondMatrix_apply (q₂ q₃ q₄ : EuclideanSpace ℝ (Fin 3)) (i j : Fin 3) :
    ce4BondMatrix q₂ q₃ q₄ i j = (![q₂, q₃, q₄] j) i := by
  rfl

private lemma ce4_transpose_mul_self
    {q₂ q₃ q₄ : EuclideanSpace ℝ (Fin 3)}
    (h₂ : ‖q₂‖ ^ 2 = 1) (h₃ : ‖q₃‖ ^ 2 = 1) (h₄ : ‖q₄‖ ^ 2 = 1)
    (h₂₃ : ⟪q₂, q₃⟫_ℝ = -1 / 3) (h₂₄ : ⟪q₂, q₄⟫_ℝ = -1 / 3)
    (h₃₄ : ⟪q₃, q₄⟫_ℝ = -1 / 3) :
    (ce4BondMatrix q₂ q₃ q₄)ᵀ * ce4BondMatrix q₂ q₃ q₄ =
      !![(1 : ℝ), -1 / 3, -1 / 3;
         -1 / 3, 1, -1 / 3;
         -1 / 3, -1 / 3, 1] := by
  have hinner_eq : ∀ u v : EuclideanSpace ℝ (Fin 3),
      ∑ k : Fin 3, u k * v k = ⟪u, v⟫_ℝ := fun u v ↦ by
    rw [eucl3_inner, Fin.sum_univ_three]
  have h₂₂ : ⟪q₂, q₂⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, h₂]
  have h₃₃ : ⟪q₃, q₃⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, h₃]
  have h₄₄ : ⟪q₄, q₄⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, h₄]
  have h₃₂ : ⟪q₃, q₂⟫_ℝ = -1 / 3 := by rw [real_inner_comm, h₂₃]
  have h₄₂ : ⟪q₄, q₂⟫_ℝ = -1 / 3 := by rw [real_inner_comm, h₂₄]
  have h₄₃ : ⟪q₄, q₃⟫_ℝ = -1 / 3 := by rw [real_inner_comm, h₃₄]
  ext i j
  rw [Matrix.mul_apply]
  simp only [Matrix.transpose_apply, ce4BondMatrix_apply]
  rw [hinner_eq]
  fin_cases i <;> fin_cases j <;> dsimp
  · exact h₂₂
  · exact h₂₃
  · exact h₂₄
  · exact h₃₂
  · exact h₃₃
  · exact h₃₄
  · exact h₄₂
  · exact h₄₃
  · exact h₄₄

/-- For any unit bond vectors `q₂, q₃, q₄ ∈ ℝ³` with pairwise inner products `-1/3`, the
squared determinant of `[q₂ q₃ q₄]` equals `16 / 27`. -/
theorem ce4_det_sq_eq
    {q₂ q₃ q₄ : EuclideanSpace ℝ (Fin 3)}
    (h₂ : ‖q₂‖ ^ 2 = 1) (h₃ : ‖q₃‖ ^ 2 = 1) (h₄ : ‖q₄‖ ^ 2 = 1)
    (h₂₃ : ⟪q₂, q₃⟫_ℝ = -1 / 3) (h₂₄ : ⟪q₂, q₄⟫_ℝ = -1 / 3)
    (h₃₄ : ⟪q₃, q₄⟫_ℝ = -1 / 3) :
    (ce4BondMatrix q₂ q₃ q₄).det ^ 2 = 16 / 27 := by
  have hgram := ce4_transpose_mul_self h₂ h₃ h₄ h₂₃ h₂₄ h₃₄
  have hdet : ((ce4BondMatrix q₂ q₃ q₄)ᵀ * ce4BondMatrix q₂ q₃ q₄).det =
      (ce4BondMatrix q₂ q₃ q₄).det ^ 2 := by
    rw [Matrix.det_mul, Matrix.det_transpose, sq]
  rw [← hdet, hgram, Matrix.det_fin_three]
  norm_num

/-- For any unit bond vectors `q₂, q₃, q₄ ∈ ℝ³` satisfying the regular tetrahedral constraints
of Section 5.3, `|det [q₂ q₃ q₄]| = 4√3 / 9`. -/
theorem ce4_abs_det_bondMatrix_eq
    {q₂ q₃ q₄ : EuclideanSpace ℝ (Fin 3)}
    (h₂ : ‖q₂‖ ^ 2 = 1) (h₃ : ‖q₃‖ ^ 2 = 1) (h₄ : ‖q₄‖ ^ 2 = 1)
    (h₂₃ : ⟪q₂, q₃⟫_ℝ = -1 / 3) (h₂₄ : ⟪q₂, q₄⟫_ℝ = -1 / 3)
    (h₃₄ : ⟪q₃, q₄⟫_ℝ = -1 / 3) :
    |(ce4BondMatrix q₂ q₃ q₄).det| = 4 * √3 / 9 := by
  have hsq := ce4_det_sq_eq h₂ h₃ h₄ h₂₃ h₂₄ h₃₄
  have hrhs_sq : (4 * √3 / 9) ^ 2 = (16 / 27 : ℝ) := by
    calc (4 * √3 / 9) ^ 2
      _ = 16 * (√3 ^ 2) / 81 := by ring
      _ = 16 / 27 := by rw [Real.sq_sqrt (by norm_num)]; norm_num
  rw [← Real.sqrt_sq_eq_abs, hsq, ← hrhs_sq, Real.sqrt_sq (by positivity)]

/-- Explicit tetrahedral bond configuration `(q₂, q₃, q₄)` satisfying all six constraints of
Section 5.3 and realizing the positive enantiomer `det [q₂ q₃ q₄] = 4√3 / 9`. -/
theorem ce4_exists_tetrahedral_config :
    ∃ q₂ q₃ q₄ : EuclideanSpace ℝ (Fin 3),
      ‖q₂‖ ^ 2 = 1 ∧ ‖q₃‖ ^ 2 = 1 ∧ ‖q₄‖ ^ 2 = 1 ∧
      ⟪q₂, q₃⟫_ℝ = -1 / 3 ∧ ⟪q₂, q₄⟫_ℝ = -1 / 3 ∧ ⟪q₃, q₄⟫_ℝ = -1 / 3 ∧
      (ce4BondMatrix q₂ q₃ q₄).det = 4 * √3 / 9 := by
  let q₂ : EuclideanSpace ℝ (Fin 3) := vec3 1 0 0
  let q₃ : EuclideanSpace ℝ (Fin 3) := vec3 (-1 / 3) (2 * √2 / 3) 0
  let q₄ : EuclideanSpace ℝ (Fin 3) := vec3 (-1 / 3) (-√2 / 3) (√6 / 3)
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs6 : √6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  have h₂ : ‖q₂‖ ^ 2 = 1 := by
    rw [eucl3_sq_norm]
    simp [q₂]
  have h₃ : ‖q₃‖ ^ 2 = 1 := by
    rw [eucl3_sq_norm]
    simp only [q₃, vec3_zero, vec3_one, vec3_two]
    nlinarith [hs2]
  have h₄ : ‖q₄‖ ^ 2 = 1 := by
    rw [eucl3_sq_norm]
    simp only [q₄, vec3_zero, vec3_one, vec3_two]
    nlinarith [hs2, hs6]
  have h₂₃ : ⟪q₂, q₃⟫_ℝ = -1 / 3 := by
    rw [eucl3_inner]
    simp [q₂, q₃]
  have h₂₄ : ⟪q₂, q₄⟫_ℝ = -1 / 3 := by
    rw [eucl3_inner]
    simp [q₂, q₄]
  have h₃₄ : ⟪q₃, q₄⟫_ℝ = -1 / 3 := by
    rw [eucl3_inner]
    simp only [q₃, q₄, vec3_zero, vec3_one, vec3_two]
    have hm : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
    nlinarith [hm]
  have hdet : (ce4BondMatrix q₂ q₃ q₄).det = 4 * √3 / 9 := by
    have hcol0 : ∀ i, ce4BondMatrix q₂ q₃ q₄ i 0 = q₂ i := fun i ↦ by
      rw [ce4BondMatrix_apply]
      rfl
    have hcol1 : ∀ i, ce4BondMatrix q₂ q₃ q₄ i 1 = q₃ i := fun i ↦ by
      rw [ce4BondMatrix_apply]
      rfl
    have hcol2 : ∀ i, ce4BondMatrix q₂ q₃ q₄ i 2 = q₄ i := fun i ↦ by
      rw [ce4BondMatrix_apply]
      rfl
    rw [Matrix.det_fin_three]
    simp only [hcol0, hcol1, hcol2, q₂, q₃, q₄, vec3_zero, vec3_one, vec3_two]
    have hmul : √2 * √6 = 2 * √3 := by
      have h12 : √2 * √6 = √(2 * 6) := (Real.sqrt_mul (by norm_num) 6).symm
      have h43 : √(2 * 6 : ℝ) = √((2 : ℝ) ^ 2 * 3) := by norm_num
      rw [h12, h43, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
    nlinarith [hmul]
  exact ⟨q₂, q₃, q₄, h₂, h₃, h₄, h₂₃, h₂₄, h₃₄, hdet⟩

theorem ce4_tetrahedral_constant_lt : √2 / 12 < 4 * √3 / 9 := by
  have hsq : (√2 / 12) ^ 2 < (4 * √3 / 9) ^ 2 := by
    have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hs3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    nlinarith [hs2, hs3]
  nlinarith [hsq, Real.sqrt_pos.mpr (show (0 : ℝ) < 2 by norm_num),
    Real.sqrt_pos.mpr (show (0 : ℝ) < 3 by norm_num)]

theorem ce4_tetrahedral_constant_ne : 4 * √3 / 9 ≠ √2 / 12 :=
  ce4_tetrahedral_constant_lt.ne'

theorem ce4_boltzmann_ratio_lt :
    Real.exp (-(2 * 6 * (4 * √3 / 9))) < Real.exp (-√2) := by
  rw [Real.exp_lt_exp]
  linarith [ce4_tetrahedral_constant_lt]

theorem ce4_boltzmann_ratio_ne :
    Real.exp (-(2 * 6 * (4 * √3 / 9))) ≠ Real.exp (-√2) :=
  ce4_boltzmann_ratio_lt.ne

end Counterexample4

end Papers.arxiv_2604_22055
