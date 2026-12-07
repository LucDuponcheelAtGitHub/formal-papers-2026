module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Feng Dai and Andriy Prymak,
   "Sampling discretization of the uniform norm for hyperbolic-cross trigonometric polynomials",
   arXiv:2610.07679v1 (Uniform_discretization_version2.tex), https://arxiv.org/abs/2610.07679v1.
   Original paper copyright (c) 2026 Feng Dai and Andriy Prymak, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5 of
   CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
   the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2610_07679.CommutingProjections

import PaperLib.Probability.Concentration.LeverageScoreSampling
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Abstract Random Norming for Commuting Regular Partitions

Formalizes Section 6 of Dai–Prymak (`arXiv:2610.07679`):
1. Empirical inner product (`empInner`), empirical $L^2$ (`empL2Norm`) and uniform
   (`empSupNorm`) seminorms, `FrameEvent`, `uniformProdMeasure`, and `law_eq_uniformProdMeasure`.
2. Matrix Chernoff estimate (`prob_frameEvent_ge`, `prob_frameEvent_ge_iid`) via
   `LeverageScoreSampling`.
3. Polarization (`norm_empInner_sub_l2Inner_le`) and cell-hitting (`exists_mem_cell_of_frameEvent`).
4. Empirical conditional expectations `empCondExpOp` and `empAvgCondExpOp`, orthogonal projection
   and $\ell^\infty$/$L^2$ perturbation bounds (`lem:emp`), polynomial perturbation (`lem:poly`),
   and amplification (`lem:amp`).
5. Abstract random norming (`unifNorm_le_of_frameEvent`, `normingConst_le_exp`,
   `abstract_random_norming`, `abstract_random_norming_iid`).

## Main declarations

- `empInner`, `empL2Norm`, `empSupNorm`, `FrameEvent`, `uniformProdMeasure`,
  `law_eq_uniformProdMeasure`.
- `one_le_finrank_sumPartitionSpace`, `prob_frameEvent_ge`, `prob_frameEvent_ge_iid`,
  `norm_empInner_sub_l2Inner_le`, `cellSampleCount`, `exists_mem_cell_of_frameEvent`.
- `empCondExpOp`, `empAvgCondExpOp`, `empCondExpOp_mem_partitionSpace`, `empCondExpOp_of_mem`,
  `empCondExpOp_selfAdjoint`, `unifNorm_empCondExpOp_le`, `unifNorm_empAvgCondExpOp_le`,
  `l2Norm_empCondExpOp_sub_condExpOp_le`, `l2Norm_empAvgCondExpOp_sub_avgCondExpOp_le`,
  `l2Norm_empAvgCondExpOp_le`.
- `l2Norm_aeval_annihPoly_empAvgCondExpOp_le`, `unifNorm_aeval_annihPoly_empAvgCondExpOp_le`,
  `unifNorm_aeval_quotPoly_empAvgCondExpOp_le`,
  `unifNorm_pow_aeval_annihPoly_empAvgCondExpOp_le`.
- `unifNorm_le_of_frameEvent`, `normingConst_le_exp`, `abstract_random_norming`,
  `abstract_random_norming_iid`.

## Source correspondence

`Uniform_discretization_version2.tex`:
- Section 6.1 (`\label{sec:abstract}`, `\label{thm:abstract}`, `\label{eq:samplesize}`,
  lines 1314–1406): `abstract_random_norming`, `abstract_random_norming_iid`,
  `normingConst_le_exp`.
- Section 6.3 (`\label{lem:chernoff}`, `\label{eq:mchernoff}`, `\label{eq:frame}`, `\label{6-16a}`,
  `\label{lem:hit}`, `\label{lem:emp}`, `\label{6-17c}`, `\label{lem:poly}`, `\label{lem:amp}`,
  lines 1609–1915): `prob_frameEvent_ge`, `norm_empInner_sub_l2Inner_le`,
  `exists_mem_cell_of_frameEvent`, `empCondExpOp`, `empAvgCondExpOp`, and lemmas 6.5–6.7.
- Section 6.4 (`\label{6-20}`, `\label{6-21}`, lines 1917–2007): `unifNorm_le_of_frameEvent`,
  `abstract_random_norming`.
-/

namespace Papers.arxiv_2610_07679

public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped BigOperators ComplexOrder ENNReal InnerProductSpace Matrix MatrixOrder
  Matrix.Norms.L2Operator NNReal

/-! ### 1. Empirical Inner Product, Seminorms, Product Measure, and Frame Event -/

section EmpiricalNormsAndMeasure

/-- The empirical inner product
`⟨F, G⟩_m = m⁻¹ ∑_{i=1}^m F(u_i) * star (G(u_i))` on sample points `u : Fin m → Ω`. -/
def empInner {Ω : Type*} {m : ℕ} (u : Fin m → Ω) (F G : Ω → ℂ) : ℂ :=
  ((m : ℝ)⁻¹ : ℂ) * ∑ i : Fin m, F (u i) * star (G (u i))

lemma empInner_def {Ω : Type*} {m : ℕ} (u : Fin m → Ω) (F G : Ω → ℂ) :
    empInner u F G = ((m : ℝ)⁻¹ : ℂ) * ∑ i : Fin m, F (u i) * star (G (u i)) := by rfl
@[simp, grind =] lemma empInner_zero_left {Ω : Type*} {m : ℕ} (u : Fin m → Ω) (G : Ω → ℂ) :
    empInner u (0 : Ω → ℂ) G = 0 := by simp [empInner_def]
@[simp, grind =] lemma empInner_zero_right {Ω : Type*} {m : ℕ} (u : Fin m → Ω) (F : Ω → ℂ) :
    empInner u F (0 : Ω → ℂ) = 0 := by simp [empInner_def]
lemma empInner_add_left {Ω : Type*} {m : ℕ} (u : Fin m → Ω) (F₁ F₂ G : Ω → ℂ) :
    empInner u (F₁ + F₂) G = empInner u F₁ G + empInner u F₂ G := by
  simp only [empInner_def, Pi.add_apply, add_mul, Finset.sum_add_distrib, mul_add]
lemma empInner_add_right {Ω : Type*} {m : ℕ} (u : Fin m → Ω) (F G₁ G₂ : Ω → ℂ) :
    empInner u F (G₁ + G₂) = empInner u F G₁ + empInner u F G₂ := by
  simp only [empInner_def, Pi.add_apply, star_add, mul_add, Finset.sum_add_distrib]
lemma empInner_neg_left {Ω : Type*} {m : ℕ} (u : Fin m → Ω) (F G : Ω → ℂ) :
    empInner u (-F) G = -empInner u F G := by simp [empInner_def, Finset.sum_neg_distrib]
lemma empInner_neg_right {Ω : Type*} {m : ℕ} (u : Fin m → Ω) (F G : Ω → ℂ) :
    empInner u F (-G) = -empInner u F G := by simp [empInner_def, Finset.sum_neg_distrib]
lemma empInner_sub_left {Ω : Type*} {m : ℕ} (u : Fin m → Ω) (F₁ F₂ G : Ω → ℂ) :
    empInner u (F₁ - F₂) G = empInner u F₁ G - empInner u F₂ G := by
  rw [sub_eq_add_neg, empInner_add_left, empInner_neg_left, sub_eq_add_neg]
lemma empInner_sub_right {Ω : Type*} {m : ℕ} (u : Fin m → Ω) (F G₁ G₂ : Ω → ℂ) :
    empInner u F (G₁ - G₂) = empInner u F G₁ - empInner u F G₂ := by
  rw [sub_eq_add_neg, empInner_add_right, empInner_neg_right, sub_eq_add_neg]
lemma empInner_smul_left {Ω : Type*} {m : ℕ} (u : Fin m → Ω) (c : ℂ) (F G : Ω → ℂ) :
    empInner u (c • F) G = c * empInner u F G := by
  simp only [empInner_def, Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]; ring
lemma empInner_smul_right {Ω : Type*} {m : ℕ} (u : Fin m → Ω) (c : ℂ) (F G : Ω → ℂ) :
    empInner u F (c • G) = star c * empInner u F G := by
  simp only [empInner_def, Pi.smul_apply, smul_eq_mul, star_mul]
  rw [show (∑ i : Fin m, F (u i) * (star (G (u i)) * star c)) =
      star c * ∑ i : Fin m, F (u i) * star (G (u i)) by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring]; ring
lemma empInner_sum_left {Ω ι : Type*} {m : ℕ} (u : Fin m → Ω) (s : Finset ι) (f : ι → Ω → ℂ)
    (G : Ω → ℂ) : empInner u (∑ i ∈ s, f i) G = ∑ i ∈ s, empInner u (f i) G := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, empInner_add_left, ih]
lemma empInner_sum_right {Ω ι : Type*} {m : ℕ} (u : Fin m → Ω) (s : Finset ι) (F : Ω → ℂ)
    (g : ι → Ω → ℂ) : empInner u F (∑ i ∈ s, g i) = ∑ i ∈ s, empInner u F (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, empInner_add_right, ih]
lemma empInner_conj_symm {Ω : Type*} {m : ℕ} (u : Fin m → Ω) (F G : Ω → ℂ) :
    star (empInner u F G) = empInner u G F := by
  rw [empInner_def, empInner_def, star_mul, star_sum, star_inv₀, Complex.ofReal_natCast,
    star_natCast, mul_comm]
  congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by rw [star_mul, star_star]
lemma empInner_self_eq_ofReal {Ω : Type*} {m : ℕ} (u : Fin m → Ω) (F : Ω → ℂ) :
    empInner u F F = (((m : ℝ)⁻¹ * ∑ i : Fin m, ‖F (u i)‖ ^ 2 : ℝ) : ℂ) := by
  rw [empInner_def]; push_cast; congr 1; exact Finset.sum_congr rfl fun i _ ↦ by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
lemma empInner_self_re_nonneg {Ω : Type*} {m : ℕ} (u : Fin m → Ω) (F : Ω → ℂ) :
    0 ≤ (empInner u F F).re := by
  rw [empInner_self_eq_ofReal, Complex.ofReal_re]
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- The empirical $L^2(\Omega_m)$ seminorm `‖F‖_{L^2(Ω_m)} = √(m⁻¹ ∑_{i=1}^m |F(u_i)|²)`. -/
def empL2Norm {Ω : Type*} {m : ℕ} (u : Fin m → Ω) (F : Ω → ℂ) : ℝ :=
  Real.sqrt ((m : ℝ)⁻¹ * ∑ i : Fin m, ‖F (u i)‖ ^ 2)

lemma empL2Norm_def {Ω : Type*} {m : ℕ} (u : Fin m → Ω) (F : Ω → ℂ) :
    empL2Norm u F = Real.sqrt ((m : ℝ)⁻¹ * ∑ i : Fin m, ‖F (u i)‖ ^ 2) := by rfl
lemma empL2Norm_nonneg {Ω : Type*} {m : ℕ} (u : Fin m → Ω) (F : Ω → ℂ) :
    0 ≤ empL2Norm u F := Real.sqrt_nonneg _
lemma empL2Norm_sq {Ω : Type*} {m : ℕ} (u : Fin m → Ω) (F : Ω → ℂ) :
    empL2Norm u F ^ 2 = (m : ℝ)⁻¹ * ∑ i : Fin m, ‖F (u i)‖ ^ 2 :=
  Real.sq_sqrt (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
    (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
lemma empInner_self_eq_empL2Norm_sq {Ω : Type*} {m : ℕ} (u : Fin m → Ω) (F : Ω → ℂ) :
    empInner u F F = ((empL2Norm u F ^ 2 : ℝ) : ℂ) := by rw [empInner_self_eq_ofReal, empL2Norm_sq]
@[simp, grind =] lemma empL2Norm_zero {Ω : Type*} {m : ℕ} (u : Fin m → Ω) :
    empL2Norm u (0 : Ω → ℂ) = 0 := by simp [empL2Norm_def]
@[simp, grind =] lemma empL2Norm_neg {Ω : Type*} {m : ℕ} (u : Fin m → Ω) (F : Ω → ℂ) :
    empL2Norm u (-F) = empL2Norm u F := by simp [empL2Norm_def]
lemma empL2Norm_smul {Ω : Type*} {m : ℕ} (u : Fin m → Ω) (c : ℂ) (F : Ω → ℂ) :
    empL2Norm u (c • F) = ‖c‖ * empL2Norm u F := by
  rw [empL2Norm_def, empL2Norm_def, ← Real.sqrt_sq (norm_nonneg c), ← Real.sqrt_mul (sq_nonneg ‖c‖)]
  congr 1; simp only [Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, ← Finset.mul_sum]; ring

/-- The empirical uniform seminorm `‖F‖_{Ω_m} = max_{1 ≤ i ≤ m} |F(u_i)|`. -/
def empSupNorm {Ω : Type*} {m : ℕ} (u : Fin m → Ω) (F : Ω → ℂ) : ℝ :=
  ((Finset.univ.sup fun i : Fin m ↦ ‖F (u i)‖₊ : ℝ≥0) : ℝ)

lemma empSupNorm_def {Ω : Type*} {m : ℕ} (u : Fin m → Ω) (F : Ω → ℂ) :
    empSupNorm u F = ((Finset.univ.sup fun i : Fin m ↦ ‖F (u i)‖₊ : ℝ≥0) : ℝ) := by rfl
lemma empSupNorm_nonneg {Ω : Type*} {m : ℕ} (u : Fin m → Ω) (F : Ω → ℂ) :
    0 ≤ empSupNorm u F := NNReal.coe_nonneg _
lemma norm_apply_le_empSupNorm {Ω : Type*} {m : ℕ} (u : Fin m → Ω) (F : Ω → ℂ) (i : Fin m) :
    ‖F (u i)‖ ≤ empSupNorm u F := by
  rw [empSupNorm_def]
  exact_mod_cast Finset.le_sup (f := fun j : Fin m ↦ ‖F (u j)‖₊) (Finset.mem_univ i)
lemma empSupNorm_le_iff {Ω : Type*} {m : ℕ} (u : Fin m → Ω) {F : Ω → ℂ} {c : ℝ} (hc : 0 ≤ c) :
    empSupNorm u F ≤ c ↔ ∀ i : Fin m, ‖F (u i)‖ ≤ c := by
  refine ⟨fun h i ↦ (norm_apply_le_empSupNorm u F i).trans h, fun h ↦ ?_⟩
  rw [empSupNorm_def]
  exact show (Finset.univ.sup (fun i : Fin m ↦ ‖F (u i)‖₊) : ℝ≥0) ≤ ⟨c, hc⟩ from
    Finset.sup_le fun i _ ↦ show (‖F (u i)‖₊ : ℝ) ≤ c from h i
@[simp, grind =] lemma empSupNorm_zero {Ω : Type*} {m : ℕ} (u : Fin m → Ω) :
    empSupNorm u (0 : Ω → ℂ) = 0 :=
  le_antisymm ((empSupNorm_le_iff u le_rfl).mpr fun _ ↦ by simp) (empSupNorm_nonneg u _)
@[simp, grind =] lemma empSupNorm_neg {Ω : Type*} {m : ℕ} (u : Fin m → Ω) (F : Ω → ℂ) :
    empSupNorm u (-F) = empSupNorm u F := by simp [empSupNorm_def]
lemma empSupNorm_smul {Ω : Type*} {m : ℕ} (u : Fin m → Ω) (c : ℂ) (F : Ω → ℂ) :
    empSupNorm u (c • F) = ‖c‖ * empSupNorm u F := by
  by_cases hc : c = 0
  · simp [hc]
  · refine le_antisymm
      ((empSupNorm_le_iff u (mul_nonneg (norm_nonneg c) (empSupNorm_nonneg u F))).mpr fun i ↦ ?_)
      ?_
    · simp only [Pi.smul_apply, smul_eq_mul, norm_mul]
      exact mul_le_mul_of_nonneg_left (norm_apply_le_empSupNorm u F i) (norm_nonneg c)
    · have hpos : 0 < ‖c‖ := norm_pos_iff.mpr hc
      rw [← le_div_iff₀' hpos, empSupNorm_le_iff u (div_nonneg (empSupNorm_nonneg u _) hpos.le)]
      intro i; rw [le_div_iff₀' hpos, ← norm_mul]; exact norm_apply_le_empSupNorm u (c • F) i
lemma empSupNorm_add_le {Ω : Type*} {m : ℕ} (u : Fin m → Ω) (F G : Ω → ℂ) :
    empSupNorm u (F + G) ≤ empSupNorm u F + empSupNorm u G :=
  (empSupNorm_le_iff u (add_nonneg (empSupNorm_nonneg u F) (empSupNorm_nonneg u G))).mpr
    fun i ↦ (norm_add_le (F (u i)) (G (u i))).trans
      (add_le_add (norm_apply_le_empSupNorm u F i) (norm_apply_le_empSupNorm u G i))
lemma empSupNorm_sub_le {Ω : Type*} {m : ℕ} (u : Fin m → Ω) (F G : Ω → ℂ) :
    empSupNorm u (F - G) ≤ empSupNorm u F + empSupNorm u G := by
  rw [sub_eq_add_neg, ← empSupNorm_neg u G]; exact empSupNorm_add_le u F (-G)
lemma empSupNorm_le_unifNorm {Ω : Type*} [Fintype Ω] {m : ℕ} (u : Fin m → Ω) (F : Ω → ℂ) :
    empSupNorm u F ≤ unifNorm F :=
  (empSupNorm_le_iff u (unifNorm_nonneg F)).mpr fun i ↦ norm_apply_le_unifNorm F (u i)

/-- The empirical $L^2(\Omega_m)$ frame event with distortion $\delta$ on `sumPartitionSpace P`. -/
def FrameEvent {Ω : Type*} [Fintype Ω] [DecidableEq Ω] {K m : ℕ}
    (P : Fin K → RegularPartition Ω) (δ : ℝ) (u : Fin m → Ω) : Prop :=
  ∀ F ∈ sumPartitionSpace P,
    (1 - δ) * l2Norm F ^ 2 ≤ empL2Norm u F ^ 2 ∧ empL2Norm u F ^ 2 ≤ (1 + δ) * l2Norm F ^ 2

lemma frameEvent_def {Ω : Type*} [Fintype Ω] [DecidableEq Ω] {K m : ℕ}
    (P : Fin K → RegularPartition Ω) (δ : ℝ) (u : Fin m → Ω) :
    FrameEvent P δ u ↔ ∀ F ∈ sumPartitionSpace P,
      (1 - δ) * l2Norm F ^ 2 ≤ empL2Norm u F ^ 2 ∧
        empL2Norm u F ^ 2 ≤ (1 + δ) * l2Norm F ^ 2 := Iff.rfl

lemma frameEvent_nonneg {Ω : Type*} [Fintype Ω] [Nonempty Ω] [DecidableEq Ω] {K m : ℕ}
    {P : Fin K → RegularPartition Ω} {δ : ℝ} {u : Fin m → Ω} (hK : 1 ≤ K)
    (hfr : FrameEvent P δ u) : 0 ≤ δ := by
  obtain ⟨x⟩ := ‹Nonempty Ω›; let j0 : Fin K := ⟨0, hK⟩
  obtain ⟨A, hA, _⟩ := (P j0).exists_mem_cell x
  have h1 := hfr (indicatorFun A)
    (partitionSpace_le_sumPartitionSpace P j0 (indicatorFun_mem_partitionSpace hA))
  have hpos : 0 < l2Norm (indicatorFun A) ^ 2 := by
    rw [l2Norm_sq_indicatorFun]
    exact div_pos (Nat.cast_pos.mpr (Finset.card_pos.mpr ((P j0).cell_nonempty A hA)))
      (Nat.cast_pos.mpr Fintype.card_pos)
  nlinarith

/-- Product probability measure $\mu^{\otimes m}$ on `Fin m → Ω` for $m$ i.i.d. uniform samples. -/
def uniformProdMeasure (Ω : Type*) [Fintype Ω] [MeasurableSpace Ω] (m : ℕ) :
    MeasureTheory.Measure (Fin m → Ω) :=
  MeasureTheory.Measure.pi fun _ : Fin m ↦ uniformMeasure Ω

lemma uniformProdMeasure_def (Ω : Type*) [Fintype Ω] [MeasurableSpace Ω] (m : ℕ) :
    uniformProdMeasure Ω m = MeasureTheory.Measure.pi fun _ : Fin m ↦ uniformMeasure Ω := by
  rfl
instance instIsProbabilityMeasureUniformProdMeasure (Ω : Type*) [Fintype Ω] [Nonempty Ω]
    [MeasurableSpace Ω] (m : ℕ) : IsProbabilityMeasure (uniformProdMeasure Ω m) :=
  inferInstanceAs (IsProbabilityMeasure (MeasureTheory.Measure.pi fun _ : Fin m ↦ uniformMeasure Ω))
theorem measurePreserving_eval_uniformProdMeasure (Ω : Type*) [Fintype Ω] [Nonempty Ω]
    [MeasurableSpace Ω] (m : ℕ) (i : Fin m) :
    MeasurePreserving (fun u : Fin m → Ω ↦ u i) (uniformProdMeasure Ω m) (uniformMeasure Ω) :=
  MeasureTheory.measurePreserving_eval (fun _ : Fin m ↦ uniformMeasure Ω) i
theorem iIndepFun_eval_uniformProdMeasure (Ω : Type*) [Fintype Ω] [Nonempty Ω]
    [MeasurableSpace Ω] (m : ℕ) :
    ProbabilityTheory.iIndepFun (fun (i : Fin m) (u : Fin m → Ω) ↦ u i)
      (uniformProdMeasure Ω m) :=
  ProbabilityTheory.iIndepFun_pi (X := fun _ : Fin m ↦ id) fun _ ↦ aemeasurable_id
/-- The joint law of i.i.d. uniform samples `u : Fin m → Ωp → Ω` equals `uniformProdMeasure Ω m`. -/
theorem law_eq_uniformProdMeasure {Ω Ωp : Type*} [Fintype Ω] [MeasurableSpace Ω]
    [MeasurableSpace Ωp] {Prob : MeasureTheory.Measure Ωp} {m : ℕ} {u : Fin m → Ωp → Ω}
    (hindep : ProbabilityTheory.iIndepFun u Prob)
    (hlaw : ∀ i : Fin m, MeasurePreserving (u i) Prob (uniformMeasure Ω)) :
    Prob.map (fun ω i ↦ u i ω) = uniformProdMeasure Ω m := by
  rw [hindep.map_fun_eq_pi_map (fun i ↦ (hlaw i).measurable.aemeasurable), uniformProdMeasure_def]
  congr 1; funext i; exact (hlaw i).map_eq

end EmpiricalNormsAndMeasure

/-! ### 2. Matrix Chernoff Estimate (`\label{lem:chernoff}`) -/

section MatrixChernoff

/-- For a nonempty finite domain `Ω` and `1 ≤ K`, `sumPartitionSpace P` has dimension at least 1. -/
lemma one_le_finrank_sumPartitionSpace {Ω : Type*} [Fintype Ω] [Nonempty Ω] [DecidableEq Ω]
    {K : ℕ} (hK : 1 ≤ K) (P : Fin K → RegularPartition Ω) :
    1 ≤ Module.finrank ℂ (sumPartitionSpace P) := by
  obtain ⟨x⟩ := ‹Nonempty Ω›; let j0 : Fin K := ⟨0, hK⟩
  obtain ⟨A, hA, hxA⟩ := (P j0).exists_mem_cell x
  have hmem : indicatorFun A ∈ sumPartitionSpace P :=
    partitionSpace_le_sumPartitionSpace P j0 (indicatorFun_mem_partitionSpace hA)
  have hne : (⟨indicatorFun A, hmem⟩ : sumPartitionSpace P) ≠ 0 := fun h0 ↦ by
    have hval := congrArg (fun f : sumPartitionSpace P ↦ (f : Ω → ℂ) x) h0
    simp only [ZeroMemClass.coe_zero, Pi.zero_apply, indicatorFun_apply, hxA, ↓reduceIte] at hval
    exact one_ne_zero hval
  exact Nat.succ_le_iff.mpr (Module.finrank_pos_iff.mpr (nontrivial_iff.mpr ⟨_, 0, hne⟩))

private lemma measurableSet_of_finite_pi {Ω : Type*} [Finite Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] {m : ℕ} (s : Set (Fin m → Ω)) : MeasurableSet s := by
  have hsing : ∀ v : Fin m → Ω, MeasurableSet ({v} : Set (Fin m → Ω)) := fun v ↦ by
    have heq : ({v} : Set (Fin m → Ω)) = Set.univ.pi fun i ↦ ({v i} : Set Ω) := by
      ext w; simp [funext_iff]
    rw [heq]; exact MeasurableSet.univ_pi fun i ↦ measurableSet_singleton (v i)
  have hcov : s = ⋃ v ∈ (Set.toFinite s).toFinset, ({v} : Set (Fin m → Ω)) := by ext v; simp
  rw [hcov]; exact Finset.measurableSet_biUnion _ fun v _ ↦ hsing v

private lemma measurable_of_finite_dom {Ω α : Type*} [Finite Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] [MeasurableSpace α] (f : Ω → α) : Measurable f :=
  fun s _ ↦ (Set.toFinite (f ⁻¹' s)).measurableSet

private lemma star_dotProduct_vecMulVec_self {D : ℕ} (v x : Fin D → ℂ) :
    star x ⬝ᵥ Matrix.vecMulVec (star v) v *ᵥ x = star (v ⬝ᵥ x) * (v ⬝ᵥ x) := by
  simp only [dotProduct, Matrix.mulVec, Matrix.vecMulVec_apply, Pi.star_apply, star_sum, star_mul',
    Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma posSemidef_vecMulVec_self {D : ℕ} (v : Fin D → ℂ) :
    (Matrix.vecMulVec (star v) v).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x ↦ ?_
  · ext a b; simp [Matrix.vecMulVec_apply, mul_comm]
  · rw [star_dotProduct_vecMulVec_self, Complex.star_def, mul_comm, Complex.mul_conj,
      Complex.normSq_eq_norm_sq, Complex.nonneg_iff, Complex.ofReal_re, Complex.ofReal_im]
    exact ⟨sq_nonneg _, rfl⟩

private lemma isHermitian_smul_real_mat {D : ℕ} {A : Matrix (Fin D) (Fin D) ℂ}
    (hA : A.IsHermitian) (c : ℝ) : (c • A).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, star_trivial, hA.eq]

private lemma prob_frameEvent_ge_succ {Ω : Type*} [Fintype Ω] [Nonempty Ω] [DecidableEq Ω]
    [MeasurableSpace Ω] [MeasurableSingletonClass Ω] {K m D' : ℕ}
    (hK : 1 ≤ K) (P : Fin K → RegularPartition Ω) (hr : 2 ≤ maxPartitionCard P)
    (hcomm : ∀ i j : Fin K, condExpOp (P i) ∘ₗ condExpOp (P j) =
      condExpOp (P j) ∘ₗ condExpOp (P i))
    (hD : Module.finrank ℂ (sumPartitionSpace P) = D' + 1)
    {δ η : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2) (hη0 : 0 < η) (hη1 : η < 1)
    (hm : 3 * (K * maxPartitionCard P : ℝ) * δ⁻¹ ^ 2 *
      Real.log (2 * (K * maxPartitionCard P : ℝ) / η) ≤ m) :
    1 - η ≤ (uniformProdMeasure Ω m).real {u : Fin m → Ω | FrameEvent P δ u} := by
  obtain ⟨φ₀, _, hφ₀_orth, hφ₀_repr, hφ₀_ker⟩ := exists_orthonormalBasis_sumPartitionSpace P hcomm
  let eD : Fin (D' + 1) ≃ Fin (Module.finrank ℂ (sumPartitionSpace P)) := finCongr hD.symm
  let φ : Fin (D' + 1) → (Ω → ℂ) := φ₀ ∘ eD
  have hφ_orth : ∀ a b, l2Inner (φ a) (φ b) = if a = b then 1 else 0 := fun a b ↦ by
    simpa [φ, eD.apply_eq_iff_eq] using hφ₀_orth (eD a) (eD b)
  have hφ_repr : ∀ F ∈ sumPartitionSpace P, F = ∑ a, l2Inner F (φ a) • φ a := fun F hF ↦
    (hφ₀_repr F hF).trans (eD.sum_comp fun a ↦ l2Inner F (φ₀ a) • φ₀ a).symm
  have hφ_ker : ∀ x, ∑ a, ‖φ a x‖ ^ 2 = (reproducingKernel P x x).re := fun x ↦
    (eD.sum_comp fun a ↦ ‖φ₀ a x‖ ^ 2).trans (hφ₀_ker x)
  have hKr2 : (2 : ℝ) ≤ (K : ℝ) * (maxPartitionCard P : ℝ) := by
    have h1 : (1 : ℝ) ≤ K := by exact_mod_cast hK
    have h2 : (2 : ℝ) ≤ maxPartitionCard P := by exact_mod_cast hr
    nlinarith
  have hlog_pos : 0 < Real.log (2 * (K * maxPartitionCard P : ℝ) / η) :=
    Real.log_pos (by rw [lt_div_iff₀ hη0]; linarith)
  have hm_pos_real : (0 : ℝ) < m := lt_of_lt_of_le (by positivity) hm
  have hm0 : (m : ℝ) ≠ 0 := hm_pos_real.ne'
  set μ := uniformProdMeasure Ω m
  let gY : Ω → Matrix (Fin (D' + 1)) (Fin (D' + 1)) ℂ :=
    fun x ↦ ((m : ℝ)⁻¹ : ℝ) • Matrix.vecMulVec (star fun a ↦ φ a x) (fun a ↦ φ a x)
  set Y : Fin m → (Fin m → Ω) → Matrix (Fin (D' + 1)) (Fin (D' + 1)) ℂ := fun t u ↦ gY (u t)
  set R : ℝ := ((K : ℝ) * (maxPartitionCard P : ℝ)) / (m : ℝ)
  have hR : 0 < R := div_pos (by positivity) hm_pos_real
  have hY_ind : iIndepFun Y μ := (iIndepFun_eval_uniformProdMeasure Ω m).comp
    (fun _ ↦ gY) fun _ ↦ measurable_of_finite_dom _
  have hY_meas : ∀ t : Fin m, AEMeasurable (Y t) μ :=
    fun t ↦ ((measurable_of_finite_dom gY).comp (measurable_pi_apply t)).aemeasurable
  have hY_nonneg : ∀ t ∈ (Finset.univ : Finset (Fin m)), ∀ u, 0 ≤ Y t u := fun t _ u ↦
    Matrix.nonneg_iff_posSemidef.mpr
      ((posSemidef_vecMulVec_self _).smul (inv_nonneg.mpr (Nat.cast_nonneg m)))
  have hY_le : ∀ t ∈ (Finset.univ : Finset (Fin m)), ∀ᵐ u ∂μ,
      Y t u ≤ R • (1 : Matrix (Fin (D' + 1)) (Fin (D' + 1)) ℂ) := fun t _ ↦
    Filter.Eventually.of_forall fun u ↦ by
      set v : Fin (D' + 1) → ℂ := fun a ↦ φ a (u t)
      have hv_norm : ∑ a : Fin (D' + 1), ‖v a‖ ^ 2 ≤ (K : ℝ) * (maxPartitionCard P : ℝ) := by
        simpa only [v, hφ_ker (u t)] using reproducingKernel_diag_le P hcomm (u t)
      rw [Matrix.le_iff]
      have hH : (R • (1 : Matrix (Fin (D' + 1)) (Fin (D' + 1)) ℂ) - Y t u).IsHermitian :=
        (isHermitian_smul_real_mat Matrix.isHermitian_one R).sub
          (isHermitian_smul_real_mat (posSemidef_vecMulVec_self v).isHermitian _)
      refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hH fun x ↦
        Complex.nonneg_iff.mpr ⟨?_, (hH.im_star_dotProduct_mulVec_self x).symm⟩
      have hq1 : (star x ⬝ᵥ (1 : Matrix (Fin (D' + 1)) (Fin (D' + 1)) ℂ) *ᵥ x).re =
          ∑ a : Fin (D' + 1), ‖x a‖ ^ 2 := by
        simp only [Matrix.one_mulVec, dotProduct, Pi.star_apply, Complex.re_sum]
        exact Finset.sum_congr rfl fun a _ ↦ by
          rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq,
            Complex.ofReal_re]
      have hq2 : (star x ⬝ᵥ Matrix.vecMulVec (star v) v *ᵥ x).re = ‖v ⬝ᵥ x‖ ^ 2 := by
        rw [star_dotProduct_vecMulVec_self, Complex.star_def, mul_comm, Complex.mul_conj,
          Complex.normSq_eq_norm_sq, Complex.ofReal_re]
      have hcs : ‖v ⬝ᵥ x‖ ^ 2 ≤
          (∑ a : Fin (D' + 1), ‖v a‖ ^ 2) * ∑ a : Fin (D' + 1), ‖x a‖ ^ 2 :=
        (pow_le_pow_left₀ (norm_nonneg _)
          ((norm_sum_le Finset.univ fun a ↦ v a * x a).trans_eq (by simp)) 2).trans
          (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun a ↦ ‖v a‖) (fun a ↦ ‖x a‖))
      simp only [Y, gY, Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul,
        Complex.sub_re, Complex.real_smul, Complex.re_ofReal_mul, sub_nonneg]
      rw [hq1, hq2]
      calc (m : ℝ)⁻¹ * ‖v ⬝ᵥ x‖ ^ 2
          ≤ (m : ℝ)⁻¹ * ((∑ a : Fin (D' + 1), ‖v a‖ ^ 2) * ∑ a : Fin (D' + 1), ‖x a‖ ^ 2) :=
            mul_le_mul_of_nonneg_left hcs (inv_nonneg.mpr (Nat.cast_nonneg _))
        _ ≤ (m : ℝ)⁻¹ * (((K : ℝ) * (maxPartitionCard P : ℝ)) *
              ∑ a : Fin (D' + 1), ‖x a‖ ^ 2) := by gcongr
        _ = R * ∑ a : Fin (D' + 1), ‖x a‖ ^ 2 := by simp only [R, div_eq_inv_mul]; ring
  have hmean : ∑ t : Fin m, ∫ u, Y t u ∂μ = (1 : Matrix (Fin (D' + 1)) (Fin (D' + 1)) ℂ) := by
    have hsingle (t : Fin m) :
        ∫ u, Y t u ∂μ = ((m : ℝ)⁻¹ : ℝ) • (1 : Matrix (Fin (D' + 1)) (Fin (D' + 1)) ℂ) := by
      let g : Ω → Matrix (Fin (D' + 1)) (Fin (D' + 1)) ℂ :=
        fun x ↦ Matrix.vecMulVec (star fun a ↦ φ a x) (fun a ↦ φ a x)
      have hint_eval : ∫ u, g (u t) ∂μ = ∫ x, g x ∂(uniformMeasure Ω) := by
        rw [← (measurePreserving_eval_uniformProdMeasure Ω m t).map_eq]
        exact (integral_map (measurable_pi_apply t).aemeasurable
          (measurable_of_finite_dom g).aestronglyMeasurable).symm
      rw [show (fun u ↦ Y t u) = fun u ↦ ((m : ℝ)⁻¹ : ℝ) • g (u t) from rfl,
        integral_smul, hint_eval, integral_uniformMeasure]
      congr 1; ext a b
      simp only [Matrix.smul_apply, Matrix.sum_apply, g, Matrix.vecMulVec_apply, Pi.star_apply,
        Complex.real_smul, Matrix.one_apply]
      have hl2 : l2Inner (φ b) (φ a) = if b = a then 1 else 0 := hφ_orth b a
      rw [l2Inner_def] at hl2
      simpa only [mul_comm (φ b _) (star (φ a _)), eq_comm, Complex.ofReal_inv,
        Complex.ofReal_natCast] using hl2
    simp_rw [hsingle, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, mul_inv_cancel₀ hm0, one_smul]
  have hup := Matrix.probReal_maxEigenvalue_sum_ge_le_exp_div_three hY_ind hY_meas hR
    (s := Finset.univ) (μ_max := 1) (δ := δ) hY_nonneg (fun t _ ↦ hY_le t (Finset.mem_univ t))
    (by rw [hmean, one_smul]) hδ0.le (by linarith)
  have hlo := Matrix.probReal_minEigenvalue_sum_le_exp_div_three hY_ind hY_meas hR zero_le_one
    (s := Finset.univ) (μ_min := 1) (δ := δ) hY_nonneg (fun t _ ↦ hY_le t (Finset.mem_univ t))
    (by rw [hmean, one_smul]) hδ0.le (by linarith)
  simp only [mul_one] at hup hlo
  have hdim_le : (Fintype.card (Fin (D' + 1)) : ℝ) ≤ (K : ℝ) * (maxPartitionCard P : ℝ) := by
    rw [Fintype.card_fin, ← hD]; exact_mod_cast finrank_sumPartitionSpace_le P hcomm
  have hlog_bound : Real.log (2 * ((K : ℝ) * (maxPartitionCard P : ℝ)) / η) ≤
      (m : ℝ) * δ ^ 2 / (3 * ((K : ℝ) * (maxPartitionCard P : ℝ))) := by
    have hmul := mul_le_mul_of_nonneg_right hm
      (div_nonneg (sq_nonneg δ) (by positivity : (0 : ℝ) ≤ 3 * ((K : ℝ) * maxPartitionCard P)))
    have hsimp : 3 * ((K : ℝ) * (maxPartitionCard P : ℝ)) * δ⁻¹ ^ 2 *
        Real.log (2 * ((K : ℝ) * (maxPartitionCard P : ℝ)) / η) *
        (δ ^ 2 / (3 * ((K : ℝ) * (maxPartitionCard P : ℝ)))) =
        Real.log (2 * ((K : ℝ) * (maxPartitionCard P : ℝ)) / η) := by
      field_simp [hδ0.ne', (show (K : ℝ) * maxPartitionCard P ≠ 0 by positivity)]
    rw [hsimp, mul_div_assoc'] at hmul; exact hmul
  have hexp_eq : -δ ^ 2 / (3 * R) =
      -((m : ℝ) * δ ^ 2 / (3 * ((K : ℝ) * (maxPartitionCard P : ℝ)))) := by
    simp only [R]; field_simp [hm0, (show (K : ℝ) * maxPartitionCard P ≠ 0 by positivity)]
  have hexp_le : Real.exp (-δ ^ 2 / (3 * R)) ≤
      η / (2 * ((K : ℝ) * (maxPartitionCard P : ℝ))) := by
    rw [hexp_eq]
    exact (Real.exp_le_exp.mpr (neg_le_neg hlog_bound)).trans_eq
      (by rw [Real.exp_neg, Real.exp_log (by positivity), inv_div])
  have hfail_bound : (Fintype.card (Fin (D' + 1)) : ℝ) * Real.exp (-δ ^ 2 / (3 * R)) ≤ η / 2 :=
    (mul_le_mul hdim_le hexp_le (Real.exp_pos _).le (by positivity)).trans_eq
      (by field_simp [(show (K : ℝ) * maxPartitionCard P ≠ 0 by positivity)])
  set E : Set (Fin m → Ω) := {u : Fin m → Ω | FrameEvent P δ u}
  have hcompl : Eᶜ ⊆
      {u | 1 + δ ≤ (Matrix.isHermitian_sum_of_nonneg hY_nonneg u).maxEigenvalue} ∪
      {u | (Matrix.isHermitian_sum_of_nonneg hY_nonneg u).minEigenvalue ≤ 1 - δ} := by
    intro u hu; by_contra hnot; rw [Set.mem_union, not_or] at hnot; apply hu; intro F hF
    let c : EuclideanSpace ℂ (Fin (D' + 1)) := WithLp.toLp 2 (fun a ↦ l2Inner F (φ a))
    have hF_eq : F = ∑ a, c.ofLp a • φ a := hφ_repr F hF
    have hnorm_c : ‖c‖ ^ 2 = l2Norm F ^ 2 := by
      have h1 : l2Inner F F = ∑ a : Fin (D' + 1), ((‖c.ofLp a‖ ^ 2 : ℝ) : ℂ) := by
        conv_lhs => rw [hF_eq]
        rw [l2Inner_sum_left]; refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [l2Inner_sum_right, Finset.sum_eq_single a]
        · simp only [l2Inner_smul_left, l2Inner_smul_right, hφ_orth a a, ite_true, mul_one]
          rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
        · intro b _ hba; simp [l2Inner_smul_left, l2Inner_smul_right, hφ_orth a b, hba.symm]
        · intro ha; exact absurd (Finset.mem_univ a) ha
      have h1re := congrArg Complex.re h1
      rw [l2Inner_self_eq_l2Norm_sq, Complex.ofReal_re, Complex.re_sum] at h1re
      rw [EuclideanSpace.norm_sq_eq]; exact h1re.symm
    have hquad : empL2Norm u F ^ 2 =
        RCLike.re ⟪c, (∑ t : Fin m, Y t u).toEuclideanLin c⟫_ℂ := by
      have hdot : star c.ofLp ⬝ᵥ (∑ t : Fin m, Y t u) *ᵥ c.ofLp =
          ∑ t : Fin m, ((m : ℝ)⁻¹ : ℂ) * (F (u t) * star (F (u t))) := by
        rw [Matrix.sum_mulVec, dotProduct_sum]; refine Finset.sum_congr rfl fun t _ ↦ ?_
        rw [show Y t u = gY (u t) from rfl, Matrix.smul_mulVec, dotProduct_smul,
          star_dotProduct_vecMulVec_self, Complex.real_smul]
        have hFt : (fun a ↦ φ a (u t)) ⬝ᵥ c.ofLp = F (u t) := by
          conv_rhs => rw [hF_eq]
          simp only [dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm]
        rw [Complex.ofReal_inv, hFt, mul_comm (star (F (u t)))]
      have hre := congrArg Complex.re hdot; rw [Complex.re_sum] at hre
      have hre_dot : empL2Norm u F ^ 2 =
          (star c.ofLp ⬝ᵥ (∑ t : Fin m, Y t u) *ᵥ c.ofLp).re := by
        rw [hre, empL2Norm_sq, Finset.mul_sum]
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
          ← Complex.ofReal_inv, ← Complex.ofReal_mul, Complex.ofReal_re]
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
      simpa only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, RCLike.re_to_complex] using
        hre_dot
    set hH := Matrix.isHermitian_sum_of_nonneg hY_nonneg u; rw [hquad, ← hnorm_c]
    exact ⟨(mul_le_mul_of_nonneg_right (not_le.mp hnot.2).le (sq_nonneg ‖c‖)).trans
        (hH.minEigenvalue_mul_norm_sq_le_re_inner c),
      (hH.re_inner_le_maxEigenvalue_mul_norm_sq c).trans
        (mul_le_mul_of_nonneg_right (not_le.mp hnot.1).le (sq_nonneg ‖c‖))⟩
  have hbad : μ.real Eᶜ ≤ η := (measureReal_mono hcompl).trans
    ((measureReal_union_le _ _).trans (by linarith [hup, hlo, hfail_bound]))
  rw [measureReal_compl (measurableSet_of_finite_pi E), probReal_univ] at hbad; linarith

/-- Matrix Chernoff estimate (`\label{lem:chernoff}`): under
`m ≥ 3 K r δ⁻² log(2 K r / η)`, the frame event holds with probability at least `1 - η`. -/
theorem prob_frameEvent_ge {Ω : Type*} [Fintype Ω] [Nonempty Ω] [DecidableEq Ω]
    [MeasurableSpace Ω] [MeasurableSingletonClass Ω] {K m : ℕ} (hK : 1 ≤ K)
    (P : Fin K → RegularPartition Ω) (hr : 2 ≤ maxPartitionCard P)
    (hcomm : ∀ i j : Fin K, condExpOp (P i) ∘ₗ condExpOp (P j) =
      condExpOp (P j) ∘ₗ condExpOp (P i))
    {δ η : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2) (hη0 : 0 < η) (hη1 : η < 1)
    (hm : 3 * (K * maxPartitionCard P : ℝ) * δ⁻¹ ^ 2 *
      Real.log (2 * (K * maxPartitionCard P : ℝ) / η) ≤ m) :
    1 - η ≤ (uniformProdMeasure Ω m).real {u : Fin m → Ω | FrameEvent P δ u} := by
  obtain ⟨D', hD'⟩ := Nat.exists_eq_succ_of_ne_zero
    (Nat.ne_of_gt (one_le_finrank_sumPartitionSpace hK P))
  exact prob_frameEvent_ge_succ hK P hr hcomm hD' hδ0 hδ1 hη0 hη1 hm

/-- General i.i.d. version of the Matrix Chernoff estimate (`\label{lem:chernoff}`). -/
theorem prob_frameEvent_ge_iid {Ω Ωp : Type*} [Fintype Ω] [Nonempty Ω] [DecidableEq Ω]
    [MeasurableSpace Ω] [MeasurableSingletonClass Ω] [MeasurableSpace Ωp]
    {Prob : MeasureTheory.Measure Ωp} {K m : ℕ} (hK : 1 ≤ K)
    (P : Fin K → RegularPartition Ω) (hr : 2 ≤ maxPartitionCard P)
    (hcomm : ∀ i j : Fin K, condExpOp (P i) ∘ₗ condExpOp (P j) =
      condExpOp (P j) ∘ₗ condExpOp (P i))
    {δ η : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2) (hη0 : 0 < η) (hη1 : η < 1)
    (hm : 3 * (K * maxPartitionCard P : ℝ) * δ⁻¹ ^ 2 *
      Real.log (2 * (K * maxPartitionCard P : ℝ) / η) ≤ m)
    {u : Fin m → Ωp → Ω} (hindep : ProbabilityTheory.iIndepFun u Prob)
    (hlaw : ∀ i : Fin m, MeasurePreserving (u i) Prob (uniformMeasure Ω)) :
    1 - η ≤ Prob.real {ω : Ωp | FrameEvent P δ (fun i ↦ u i ω)} := by
  let E : Set (Fin m → Ω) := {v : Fin m → Ω | FrameEvent P δ v}
  have hmeas_map : AEMeasurable (fun ω i ↦ u i ω) Prob :=
    (measurable_pi_iff.mpr fun i ↦ (hlaw i).measurable).aemeasurable
  have hpre : {ω : Ωp | FrameEvent P δ (fun i ↦ u i ω)} = (fun ω i ↦ u i ω) ⁻¹' E := rfl
  rw [hpre, MeasureTheory.measureReal_def, ← MeasureTheory.Measure.map_apply_of_aemeasurable
    hmeas_map (measurableSet_of_finite_pi E), law_eq_uniformProdMeasure hindep hlaw,
    ← MeasureTheory.measureReal_def]
  exact prob_frameEvent_ge hK P hr hcomm hδ0 hδ1 hη0 hη1 hm

end MatrixChernoff

/-! ### 3. Polarization (`\label{6-16a}`) and Cell-Hitting Lemma (`\label{lem:hit}`) -/

section PolarizationAndHitting

private lemma l2Norm_sq_add_sub_rel {Ω : Type*} [Fintype Ω] (F G : Ω → ℂ) :
    l2Norm (F + G) ^ 2 - l2Norm (F - G) ^ 2 = 4 * (l2Inner F G).re ∧
      l2Norm (F + G) ^ 2 + l2Norm (F - G) ^ 2 = 2 * (l2Norm F ^ 2 + l2Norm G ^ 2) := by
  have hadd := congrArg Complex.re (show l2Inner (F + G) (F + G) =
      l2Inner F F + l2Inner F G + l2Inner G F + l2Inner G G by
    rw [l2Inner_add_left, l2Inner_add_right, l2Inner_add_right]; ring)
  have hsub := congrArg Complex.re (show l2Inner (F - G) (F - G) =
      l2Inner F F - l2Inner F G - l2Inner G F + l2Inner G G by
    rw [l2Inner_sub_left, l2Inner_sub_right, l2Inner_sub_right]; ring)
  have hgf : (l2Inner G F).re = (l2Inner F G).re := by
    rw [← l2Inner_conj_symm, Complex.star_def, Complex.conj_re]
  simp only [l2Inner_self_eq_l2Norm_sq, Complex.add_re, Complex.sub_re, Complex.ofReal_re, hgf]
    at hadd hsub
  exact ⟨by linarith, by linarith⟩

private lemma empL2Norm_sq_polarization {Ω : Type*} {m : ℕ} (u : Fin m → Ω) (F G : Ω → ℂ) :
    4 * (empInner u F G).re = empL2Norm u (F + G) ^ 2 - empL2Norm u (F - G) ^ 2 := by
  have hadd := congrArg Complex.re (show empInner u (F + G) (F + G) =
      empInner u F F + empInner u F G + empInner u G F + empInner u G G by
    rw [empInner_add_left, empInner_add_right, empInner_add_right]; ring)
  have hsub := congrArg Complex.re (show empInner u (F - G) (F - G) =
      empInner u F F - empInner u F G - empInner u G F + empInner u G G by
    rw [empInner_sub_left, empInner_sub_right, empInner_sub_right]; ring)
  have hgf : (empInner u G F).re = (empInner u F G).re := by
    rw [← empInner_conj_symm, Complex.star_def, Complex.conj_re]
  simp only [empInner_self_eq_empL2Norm_sq, Complex.add_re, Complex.sub_re, Complex.ofReal_re, hgf]
    at hadd hsub; linarith

/-- Polarization estimate (`\label{6-16a}`): on the frame event,
`|⟨F, G⟩_m - ⟨F, G⟩| ≤ δ ‖F‖_2 ‖G‖_2` for all `F, G ∈ sumPartitionSpace P`. -/
lemma norm_empInner_sub_l2Inner_le {Ω : Type*} [Fintype Ω] [DecidableEq Ω] {K m : ℕ}
    {P : Fin K → RegularPartition Ω} {δ : ℝ} {u : Fin m → Ω} (hfr : FrameEvent P δ u)
    {F G : Ω → ℂ} (hF : F ∈ sumPartitionSpace P) (hG : G ∈ sumPartitionSpace P) :
    ‖empInner u F G - l2Inner F G‖ ≤ δ * l2Norm F * l2Norm G := by
  by_cases hΩ : IsEmpty Ω
  · have hm0 : m = 0 := by by_contra hm; exact hΩ.false (u ⟨0, Nat.pos_of_ne_zero hm⟩)
    subst hm0; have hF0 : F = 0 := funext fun x ↦ hΩ.elim x; subst hF0; simp
  rw [not_isEmpty_iff] at hΩ
  by_cases hF0 : F = 0; · subst hF0; simp
  by_cases hG0 : G = 0; · subst hG0; simp
  have hFn : 0 < l2Norm F := lt_of_le_of_ne (l2Norm_nonneg F) fun h ↦
    hF0 ((l2Norm_eq_zero_iff F).mp h.symm)
  have hGn : 0 < l2Norm G := lt_of_le_of_ne (l2Norm_nonneg G) fun h ↦
    hG0 ((l2Norm_eq_zero_iff G).mp h.symm)
  let F₁ : Ω → ℂ := ((l2Norm F : ℂ)⁻¹) • F
  let G₁ : Ω → ℂ := ((l2Norm G : ℂ)⁻¹) • G
  have hF₁_mem : F₁ ∈ sumPartitionSpace P := Submodule.smul_mem _ _ hF
  have hG₁_mem : G₁ ∈ sumPartitionSpace P := Submodule.smul_mem _ _ hG
  have hF₁_norm : l2Norm F₁ = 1 := by
    rw [l2Norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hFn.le,
      inv_mul_cancel₀ hFn.ne']
  have hG₁_norm : l2Norm G₁ = 1 := by
    rw [l2Norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hGn.le,
      inv_mul_cancel₀ hGn.ne']
  let z : ℂ := empInner u F₁ G₁ - l2Inner F₁ G₁
  have hz_eq : empInner u F G - l2Inner F G = ((l2Norm F * l2Norm G : ℝ) : ℂ) * z := by
    have hF_eq : F = (l2Norm F : ℂ) • F₁ := by
      simp [F₁, smul_smul, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hFn.ne')]
    have hG_eq : G = (l2Norm G : ℂ) • G₁ := by
      simp [G₁, smul_smul, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hGn.ne')]
    conv_lhs => rw [hF_eq, hG_eq]
    rw [empInner_smul_left, empInner_smul_right, l2Inner_smul_left, l2Inner_smul_right,
      Complex.star_def, Complex.conj_ofReal]; push_cast; simp only [z]; ring
  have hz_bound : ‖z‖ ≤ δ := by
    by_cases hz0 : z = 0
    · have h1 := hfr F₁ hF₁_mem; rw [hF₁_norm, one_pow, mul_one, mul_one] at h1
      rw [hz0, norm_zero]; linarith
    · let ζ : ℂ := star z / ((‖z‖ : ℝ) : ℂ)
      have hζ_norm : ‖ζ‖ = 1 := by
        rw [norm_div, norm_star, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg z),
          div_self (norm_ne_zero_iff.mpr hz0)]
      let F₂ : Ω → ℂ := ζ • F₁
      have hF₂_mem : F₂ ∈ sumPartitionSpace P := Submodule.smul_mem _ _ hF₁_mem
      have hF₂_norm : l2Norm F₂ = 1 := by rw [l2Norm_smul, hζ_norm, one_mul, hF₁_norm]
      have hmul : ζ * z = ((‖z‖ : ℝ) : ℂ) := by
        dsimp only [ζ]
        rw [div_mul_eq_mul_div, Complex.star_def, mul_comm ((starRingEnd ℂ) z) z,
          Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow, sq,
          mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz0))]
      have hre : ‖z‖ = (empInner u F₂ G₁).re - (l2Inner F₂ G₁).re := by
        have h1 : empInner u F₂ G₁ - l2Inner F₂ G₁ = ((‖z‖ : ℝ) : ℂ) := by
          simp only [F₂, empInner_smul_left, l2Inner_smul_left, ← mul_sub, z, hmul]
        simpa [Complex.sub_re] using congrArg Complex.re h1.symm
      have hplus := (hfr (F₂ + G₁) (Submodule.add_mem _ hF₂_mem hG₁_mem)).2
      have hminus := (hfr (F₂ - G₁) (Submodule.sub_mem _ hF₂_mem hG₁_mem)).1
      obtain ⟨hl2_pol, hl2_par⟩ := l2Norm_sq_add_sub_rel F₂ G₁
      have hpol : 4 * ‖z‖ = (empL2Norm u (F₂ + G₁) ^ 2 - l2Norm (F₂ + G₁) ^ 2) +
          (l2Norm (F₂ - G₁) ^ 2 - empL2Norm u (F₂ - G₁) ^ 2) := by
        rw [hre, mul_sub, empL2Norm_sq_polarization, ← hl2_pol]; ring
      have hpar : l2Norm (F₂ + G₁) ^ 2 + l2Norm (F₂ - G₁) ^ 2 = 4 := by
        rw [hl2_par, hF₂_norm, hG₁_norm]; norm_num
      have hstep : 4 * ‖z‖ ≤ δ * (l2Norm (F₂ + G₁) ^ 2 + l2Norm (F₂ - G₁) ^ 2) := by
        nlinarith [hplus, hminus]
      rw [hpar] at hstep; linarith
  rw [hz_eq, norm_mul, Complex.norm_real, Real.norm_of_nonneg (mul_nonneg hFn.le hGn.le)]
  calc l2Norm F * l2Norm G * ‖z‖ ≤ l2Norm F * l2Norm G * δ :=
        mul_le_mul_of_nonneg_left hz_bound (mul_nonneg hFn.le hGn.le)
    _ = δ * l2Norm F * l2Norm G := by ring

/-- Number of sample points falling into a subset `A ⊆ Ω`. -/
def cellSampleCount {Ω : Type*} [DecidableEq Ω] {m : ℕ} (u : Fin m → Ω) (A : Finset Ω) : ℕ :=
  (Finset.univ.filter fun i : Fin m ↦ u i ∈ A).card

lemma cellSampleCount_def {Ω : Type*} [DecidableEq Ω] {m : ℕ} (u : Fin m → Ω) (A : Finset Ω) :
    cellSampleCount u A = (Finset.univ.filter fun i : Fin m ↦ u i ∈ A).card := by rfl

lemma empL2Norm_sq_indicatorFun {Ω : Type*} [DecidableEq Ω] {m : ℕ} (u : Fin m → Ω)
    (A : Finset Ω) : empL2Norm u (indicatorFun A) ^ 2 = (cellSampleCount u A : ℝ) / (m : ℝ) := by
  rw [empL2Norm_sq, div_eq_inv_mul, cellSampleCount_def]; congr 1
  calc ∑ i : Fin m, ‖indicatorFun A (u i)‖ ^ 2
      = ∑ i : Fin m, if u i ∈ A then (1 : ℝ) else 0 := Finset.sum_congr rfl fun i _ ↦ by
          by_cases hi : u i ∈ A <;> simp [indicatorFun_apply, hi]
    _ = ((Finset.univ.filter fun i : Fin m ↦ u i ∈ A).card : ℝ) := by simp

/-- Cell-hitting lemma (`\label{lem:hit}`): on the frame event with `δ < 1`, every cell of every
partition contains at least one sample point. -/
lemma exists_mem_cell_of_frameEvent {Ω : Type*} [Fintype Ω] [Nonempty Ω] [DecidableEq Ω]
    {K m : ℕ} {P : Fin K → RegularPartition Ω} {δ : ℝ} {u : Fin m → Ω} (hδ : δ < 1)
    (hfr : FrameEvent P δ u) (j : Fin K) {A : Finset Ω} (hA : A ∈ (P j).cells) :
    ∃ i : Fin m, u i ∈ A := by
  have hlow := (hfr (indicatorFun A)
    (partitionSpace_le_sumPartitionSpace P j (indicatorFun_mem_partitionSpace hA))).1
  rw [l2Norm_sq_indicatorFun, empL2Norm_sq_indicatorFun] at hlow
  have hA_pos : 0 < (A.card : ℝ) / Fintype.card Ω :=
    div_pos (Nat.cast_pos.mpr (Finset.card_pos.mpr ((P j).cell_nonempty A hA)))
      (Nat.cast_pos.mpr Fintype.card_pos)
  have hpos : 0 < (cellSampleCount u A : ℝ) / (m : ℝ) :=
    lt_of_lt_of_le (mul_pos (sub_pos.mpr hδ) hA_pos) hlow
  have hcnt : 0 < cellSampleCount u A := by
    by_contra h0; have heq : cellSampleCount u A = 0 := by omega
    rw [heq, Nat.cast_zero, zero_div] at hpos; exact lt_irrefl 0 hpos
  obtain ⟨i, hi⟩ := Finset.card_pos.mp hcnt
  exact ⟨i, (Finset.mem_filter.mp hi).2⟩

lemma cellSampleCount_pos_of_frameEvent {Ω : Type*} [Fintype Ω] [Nonempty Ω] [DecidableEq Ω]
    {K m : ℕ} {P : Fin K → RegularPartition Ω} {δ : ℝ} {u : Fin m → Ω} (hδ : δ < 1)
    (hfr : FrameEvent P δ u) (j : Fin K) {A : Finset Ω} (hA : A ∈ (P j).cells) :
    0 < cellSampleCount u A := by
  obtain ⟨i, hi⟩ := exists_mem_cell_of_frameEvent hδ hfr j hA
  exact Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩

end PolarizationAndHitting

/-! ### 4. Empirical Conditional Expectations and Lemmas `\label{lem:emp}`–`\label{lem:amp}` -/

section EmpiricalOperators

/-- Empirical conditional expectation `\widehat{P}_j` associated to partition `P` and sample
`u : Fin m → Ω`. -/
def empCondExpOp {Ω : Type*} [Fintype Ω] [DecidableEq Ω] {m : ℕ} (P : RegularPartition Ω)
    (u : Fin m → Ω) : (Ω → ℂ) →ₗ[ℂ] (Ω → ℂ) where
  toFun F x := ((cellSampleCount u (P.cellOf x) : ℂ)⁻¹) *
    ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ u i ∈ P.cellOf x), F (u i)
  map_add' F G := by ext x; simp [Finset.sum_add_distrib, mul_add]
  map_smul' c F := by ext x; simp [Finset.mul_sum, mul_left_comm]

lemma empCondExpOp_def {Ω : Type*} [Fintype Ω] [DecidableEq Ω] {m : ℕ} (P : RegularPartition Ω)
    (u : Fin m → Ω) (F : Ω → ℂ) :
    empCondExpOp P u F = fun x ↦ ((cellSampleCount u (P.cellOf x) : ℂ)⁻¹) *
      ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ u i ∈ P.cellOf x), F (u i) := by rfl
@[simp, grind =] lemma empCondExpOp_apply {Ω : Type*} [Fintype Ω] [DecidableEq Ω] {m : ℕ}
    (P : RegularPartition Ω) (u : Fin m → Ω) (F : Ω → ℂ) (x : Ω) :
    empCondExpOp P u F x = ((cellSampleCount u (P.cellOf x) : ℂ)⁻¹) *
      ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ u i ∈ P.cellOf x), F (u i) := by rfl
lemma empCondExpOp_eq_sum_indicator {Ω : Type*} [Fintype Ω] [DecidableEq Ω] {m : ℕ}
    (P : RegularPartition Ω) (u : Fin m → Ω) (F : Ω → ℂ) (x : Ω) :
    empCondExpOp P u F x = ∑ A ∈ P.cells,
      (((cellSampleCount u A : ℂ)⁻¹) *
        ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ u i ∈ A), F (u i)) * indicatorFun A x := by
  rw [Finset.sum_eq_single (P.cellOf x)]
  · simp [indicatorFun_apply, P.mem_cellOf x]
  · intro A hA hAne
    have hxA : x ∉ A := fun hxA ↦ hAne (P.cellOf_eq_of_mem hA hxA).symm
    simp [indicatorFun_apply, hxA]
  · intro hmem; exact absurd (P.cellOf_mem x) hmem

/-- Empirical averaged conditional expectation `\widehat{S} = K⁻¹ ∑_{j=1}^K \widehat{P}_j`. -/
def empAvgCondExpOp {Ω : Type*} [Fintype Ω] [DecidableEq Ω] {K m : ℕ}
    (P : Fin K → RegularPartition Ω) (u : Fin m → Ω) : (Ω → ℂ) →ₗ[ℂ] (Ω → ℂ) :=
  ((K : ℂ)⁻¹) • ∑ j : Fin K, empCondExpOp (P j) u

lemma empAvgCondExpOp_def {Ω : Type*} [Fintype Ω] [DecidableEq Ω] {K m : ℕ}
    (P : Fin K → RegularPartition Ω) (u : Fin m → Ω) :
    empAvgCondExpOp P u = ((K : ℂ)⁻¹) • ∑ j : Fin K, empCondExpOp (P j) u := by rfl
@[simp, grind =] lemma empAvgCondExpOp_apply {Ω : Type*} [Fintype Ω] [DecidableEq Ω] {K m : ℕ}
    (P : Fin K → RegularPartition Ω) (u : Fin m → Ω) (F : Ω → ℂ) :
    empAvgCondExpOp P u F = ((K : ℂ)⁻¹) • ∑ j : Fin K, empCondExpOp (P j) u F := by
  simp [empAvgCondExpOp_def]

lemma empInner_self_eq_zero_iff_of_frameEvent {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    [DecidableEq Ω] {K m : ℕ} {P : Fin K → RegularPartition Ω} {δ : ℝ} {u : Fin m → Ω}
    (hδ : δ < 1) (hfr : FrameEvent P δ u) {F : Ω → ℂ} (hF : F ∈ sumPartitionSpace P) :
    empInner u F F = 0 ↔ F = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by subst h; simp⟩
  have hre := congrArg Complex.re h
  rw [empInner_self_eq_empL2Norm_sq, Complex.ofReal_re, Complex.zero_re] at hre
  have hlow := (hfr F hF).1; rw [hre] at hlow
  have hl2 : l2Norm F ^ 2 ≤ 0 := by nlinarith [sub_pos.mpr hδ, sq_nonneg (l2Norm F)]
  exact (l2Norm_eq_zero_iff F).mp (sq_eq_zero_iff.mp (le_antisymm hl2 (sq_nonneg _)))

lemma empCondExpOp_mem_partitionSpace {Ω : Type*} [Fintype Ω] [DecidableEq Ω] {m : ℕ}
    (P : RegularPartition Ω) (u : Fin m → Ω) (F : Ω → ℂ) :
    empCondExpOp P u F ∈ partitionSpace P := by
  rw [mem_partitionSpace_iff]; intro A hA x hx y hy
  simp only [empCondExpOp_apply, P.cellOf_eq_of_mem hA hx, P.cellOf_eq_of_mem hA hy]

lemma empAvgCondExpOp_mem_sumPartitionSpace {Ω : Type*} [Fintype Ω] [DecidableEq Ω] {K m : ℕ}
    (P : Fin K → RegularPartition Ω) (u : Fin m → Ω) (F : Ω → ℂ) :
    empAvgCondExpOp P u F ∈ sumPartitionSpace P := by
  rw [empAvgCondExpOp_apply]
  exact Submodule.smul_mem _ _ (Submodule.sum_mem _ fun j _ ↦
    partitionSpace_le_sumPartitionSpace P j (empCondExpOp_mem_partitionSpace (P j) u F))

lemma empCondExpOp_of_mem {Ω : Type*} [Fintype Ω] [DecidableEq Ω] {m : ℕ}
    {P : RegularPartition Ω} {u : Fin m → Ω} (hhit : ∀ A ∈ P.cells, 0 < cellSampleCount u A)
    {F : Ω → ℂ} (hF : F ∈ partitionSpace P) : empCondExpOp P u F = F := by
  rw [mem_partitionSpace_iff] at hF; ext x
  have hcell : P.cellOf x ∈ P.cells := P.cellOf_mem x
  have hcnt : (cellSampleCount u (P.cellOf x) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (hhit _ hcell).ne'
  rw [empCondExpOp_apply, Finset.sum_congr rfl fun i hi ↦
    hF _ hcell (u i) (Finset.mem_filter.mp hi).2 x (P.mem_cellOf x), Finset.sum_const,
    nsmul_eq_mul, ← cellSampleCount_def, ← mul_assoc, inv_mul_cancel₀ hcnt, one_mul]

private lemma sum_fin_eq_sum_cells_filter {Ω : Type*} [Fintype Ω] [DecidableEq Ω] {m : ℕ}
    (P : RegularPartition Ω) (u : Fin m → Ω) {M : Type*} [AddCommMonoid M] (g : Fin m → M) :
    ∑ i : Fin m, g i =
      ∑ A ∈ P.cells, ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ u i ∈ A), g i := by
  have hdisj : (P.cells : Set (Finset Ω)).PairwiseDisjoint
      fun A ↦ Finset.univ.filter fun i : Fin m ↦ u i ∈ A := fun A hA B hB hne ↦
    Finset.disjoint_left.mpr fun i hiA hiB ↦ Finset.disjoint_left.mp
      (P.pairwise_disjoint hA hB hne) (Finset.mem_filter.mp hiA).2 (Finset.mem_filter.mp hiB).2
  have huniv : P.cells.biUnion (fun A ↦ Finset.univ.filter fun i : Fin m ↦ u i ∈ A) =
      Finset.univ := by
    ext i; simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact P.exists_mem_cell (u i)
  have h := Finset.sum_biUnion (s := P.cells)
    (t := fun A ↦ Finset.univ.filter fun i : Fin m ↦ u i ∈ A) (f := g) hdisj
  rwa [huniv] at h

lemma empCondExpOp_selfAdjoint {Ω : Type*} [Fintype Ω] [DecidableEq Ω] {m : ℕ}
    (P : RegularPartition Ω) (u : Fin m → Ω) (F G : Ω → ℂ) :
    empInner u (empCondExpOp P u F) G = empInner u F (empCondExpOp P u G) := by
  rw [empInner_def, empInner_def]; congr 1
  rw [sum_fin_eq_sum_cells_filter P u (fun i ↦ empCondExpOp P u F (u i) * star (G (u i))),
    sum_fin_eq_sum_cells_filter P u (fun i ↦ F (u i) * star (empCondExpOp P u G (u i)))]
  refine Finset.sum_congr rfl fun A hA ↦ ?_
  let S := Finset.univ.filter fun i : Fin m ↦ u i ∈ A
  have hL : ∑ i ∈ S, empCondExpOp P u F (u i) * star (G (u i)) =
      (((cellSampleCount u A : ℂ)⁻¹) * ∑ k ∈ S, F (u k)) * ∑ i ∈ S, star (G (u i)) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [empCondExpOp_apply, P.cellOf_eq_of_mem hA (Finset.mem_filter.mp hi).2]
  have hR : ∑ i ∈ S, F (u i) * star (empCondExpOp P u G (u i)) =
      (((cellSampleCount u A : ℂ)⁻¹) * ∑ k ∈ S, F (u k)) * ∑ i ∈ S, star (G (u i)) := by
    rw [mul_comm ((cellSampleCount u A : ℂ)⁻¹), mul_assoc, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [empCondExpOp_apply, P.cellOf_eq_of_mem hA (Finset.mem_filter.mp hi).2, star_mul',
      star_inv₀, star_natCast, star_sum, mul_comm ((cellSampleCount u A : ℂ)⁻¹)]
  rw [hL, hR]

lemma empInner_sub_empCondExpOp_eq_zero {Ω : Type*} [Fintype Ω] [DecidableEq Ω] {m : ℕ}
    {P : RegularPartition Ω} {u : Fin m → Ω} (hhit : ∀ A ∈ P.cells, 0 < cellSampleCount u A)
    {G : Ω → ℂ} (hG : G ∈ partitionSpace P) (F : Ω → ℂ) :
    empInner u (F - empCondExpOp P u F) G = 0 := by
  rw [empInner_sub_left, empCondExpOp_selfAdjoint, empCondExpOp_of_mem hhit hG, sub_self]

lemma empInner_sub_empCondExpOp_eq_zero_of_frameEvent {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    [DecidableEq Ω] {K m : ℕ} {P : Fin K → RegularPartition Ω} {δ : ℝ} {u : Fin m → Ω}
    (hδ : δ < 1) (hfr : FrameEvent P δ u) (j : Fin K) {G : Ω → ℂ}
    (hG : G ∈ partitionSpace (P j)) (F : Ω → ℂ) :
    empInner u (F - empCondExpOp (P j) u F) G = 0 :=
  empInner_sub_empCondExpOp_eq_zero (fun _ hA ↦ cellSampleCount_pos_of_frameEvent hδ hfr j hA) hG F

/-- Uniform norm estimate for `\widehat{P}_j` (Lemma `\label{lem:emp}`(ii)). -/
lemma unifNorm_empCondExpOp_le {Ω : Type*} [Fintype Ω] [DecidableEq Ω] {m : ℕ}
    (P : RegularPartition Ω) (u : Fin m → Ω) (F : Ω → ℂ) :
    unifNorm (empCondExpOp P u F) ≤ empSupNorm u F := by
  rw [unifNorm_le_iff (empSupNorm_nonneg u F)]; intro x
  by_cases hS : (Finset.univ.filter fun i : Fin m ↦ u i ∈ P.cellOf x).card = 0
  · have hSe : (Finset.univ.filter fun i : Fin m ↦ u i ∈ P.cellOf x) = ∅ :=
      Finset.card_eq_zero.mp hS
    rw [empCondExpOp_apply, hSe, Finset.sum_empty, mul_zero, norm_zero]
    exact empSupNorm_nonneg u F
  · let S := Finset.univ.filter fun i : Fin m ↦ u i ∈ P.cellOf x
    rw [empCondExpOp_apply, norm_mul, norm_inv, Complex.norm_natCast, cellSampleCount_def]
    calc ((S.card : ℝ)⁻¹) * ‖∑ i ∈ S, F (u i)‖
        ≤ ((S.card : ℝ)⁻¹) * ∑ i ∈ S, ‖F (u i)‖ :=
          mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr (Nat.cast_nonneg _))
      _ ≤ ((S.card : ℝ)⁻¹) * ∑ _i ∈ S, empSupNorm u F := mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun i _ ↦ norm_apply_le_empSupNorm u F i)
          (inv_nonneg.mpr (Nat.cast_nonneg _))
      _ = empSupNorm u F := by
          rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc,
            inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hS), one_mul]

lemma unifNorm_empCondExpOp_le_unifNorm {Ω : Type*} [Fintype Ω] [DecidableEq Ω] {m : ℕ}
    (P : RegularPartition Ω) (u : Fin m → Ω) (F : Ω → ℂ) :
    unifNorm (empCondExpOp P u F) ≤ unifNorm F :=
  (unifNorm_empCondExpOp_le P u F).trans (empSupNorm_le_unifNorm u F)

/-- Uniform norm estimate for `\widehat{S}` (Lemma `\label{lem:emp}`(ii)). -/
lemma unifNorm_empAvgCondExpOp_le {Ω : Type*} [Fintype Ω] [DecidableEq Ω] {K m : ℕ}
    (P : Fin K → RegularPartition Ω) (u : Fin m → Ω) (F : Ω → ℂ) :
    unifNorm (empAvgCondExpOp P u F) ≤ empSupNorm u F := by
  rcases Nat.eq_zero_or_pos K with rfl | hK
  · simp [empSupNorm_nonneg]
  · rw [unifNorm_le_iff (empSupNorm_nonneg u F)]; intro x
    rw [empAvgCondExpOp_apply, Pi.smul_apply, smul_eq_mul, norm_mul, norm_inv, Complex.norm_natCast,
      Finset.sum_apply]
    calc (K : ℝ)⁻¹ * ‖∑ j : Fin K, empCondExpOp (P j) u F x‖
        ≤ (K : ℝ)⁻¹ * ∑ j : Fin K, ‖empCondExpOp (P j) u F x‖ :=
          mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr (Nat.cast_nonneg _))
      _ ≤ (K : ℝ)⁻¹ * ∑ _j : Fin K, empSupNorm u F := mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun j _ ↦
            (norm_apply_le_unifNorm _ x).trans (unifNorm_empCondExpOp_le (P j) u F))
          (inv_nonneg.mpr (Nat.cast_nonneg _))
      _ = empSupNorm u F := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
            inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hK.ne'), one_mul]

lemma unifNorm_empAvgCondExpOp_le_unifNorm {Ω : Type*} [Fintype Ω] [DecidableEq Ω] {K m : ℕ}
    (P : Fin K → RegularPartition Ω) (u : Fin m → Ω) (F : Ω → ℂ) :
    unifNorm (empAvgCondExpOp P u F) ≤ unifNorm F :=
  (unifNorm_empAvgCondExpOp_le P u F).trans (empSupNorm_le_unifNorm u F)

/-- $L^2$ perturbation estimate `\label{6-17c}` (Lemma `\label{lem:emp}`(iii)):
`‖(\widehat{P}_j - P_j) F‖_2 ≤ 2 δ ‖F‖_2` for `F ∈ sumPartitionSpace P`. -/
lemma l2Norm_empCondExpOp_sub_condExpOp_le {Ω : Type*} [Fintype Ω] [Nonempty Ω] [DecidableEq Ω]
    {K m : ℕ} {P : Fin K → RegularPartition Ω} {δ : ℝ} {u : Fin m → Ω}
    (hδ1 : δ ≤ 1 / 2) (hfr : FrameEvent P δ u) {F : Ω → ℂ} (hF : F ∈ sumPartitionSpace P)
    (j : Fin K) :
    l2Norm ((empCondExpOp (P j) u - condExpOp (P j)) F) ≤ 2 * δ * l2Norm F := by
  have hδ0 : 0 ≤ δ := frameEvent_nonneg (Nat.succ_le_of_lt (Fin.pos j)) hfr
  let G : Ω → ℂ := (empCondExpOp (P j) u - condExpOp (P j)) F
  have hG_part : G ∈ partitionSpace (P j) := Submodule.sub_mem _
    (empCondExpOp_mem_partitionSpace (P j) u F) (condExpOp_mem_partitionSpace (P j) F)
  have hG_mem : G ∈ sumPartitionSpace P := partitionSpace_le_sumPartitionSpace P j hG_part
  have horth_emp : empInner u (empCondExpOp (P j) u F - F) G = 0 := by
    rw [show empCondExpOp (P j) u F - F = -(F - empCondExpOp (P j) u F) by abel,
      empInner_neg_left, empInner_sub_empCondExpOp_eq_zero_of_frameEvent (by linarith) hfr j
        hG_part F, neg_zero]
  have horth_l2 : l2Inner (F - condExpOp (P j) F) G = 0 := l2Inner_sub_condExpOp_eq_zero hG_part F
  have hdiff_mem : F - condExpOp (P j) F ∈ sumPartitionSpace P := Submodule.sub_mem _ hF
    (partitionSpace_le_sumPartitionSpace P j (condExpOp_mem_partitionSpace (P j) F))
  have hemp_eq : empInner u G G = empInner u (F - condExpOp (P j) F) G -
      l2Inner (F - condExpOp (P j) F) G := by
    conv_lhs => arg 2; rw [show G = (empCondExpOp (P j) u F - F) + (F - condExpOp (P j) F) by
      dsimp only [G, LinearMap.sub_apply]; abel]
    rw [empInner_add_left, horth_emp, zero_add, horth_l2, sub_zero]
  have hnorm_sq : empL2Norm u G ^ 2 =
      ‖empInner u (F - condExpOp (P j) F) G - l2Inner (F - condExpOp (P j) F) G‖ := by
    rw [← hemp_eq, empInner_self_eq_empL2Norm_sq, Complex.norm_real,
      Real.norm_of_nonneg (sq_nonneg _)]
  have hpol := norm_empInner_sub_l2Inner_le hfr hdiff_mem hG_mem
  rw [← hnorm_sq] at hpol
  have hsq_le : (1 - δ) * l2Norm G ^ 2 ≤ δ * l2Norm F * l2Norm G :=
    (hfr G hG_mem).1.trans (hpol.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (l2Norm_sub_condExpOp_le (P j) F) hδ0) (l2Norm_nonneg G)))
  by_cases hG0 : l2Norm G = 0
  · rw [hG0]; exact mul_nonneg (mul_nonneg two_pos.le hδ0) (l2Norm_nonneg F)
  · have hGpos : 0 < l2Norm G := lt_of_le_of_ne (l2Norm_nonneg G) (Ne.symm hG0)
    have hlin : (1 - δ) * l2Norm G ≤ δ * l2Norm F :=
      le_of_mul_le_mul_right (by simpa [sq, mul_assoc] using hsq_le) hGpos
    linarith [show (1 / 2 : ℝ) * l2Norm G ≤ (1 - δ) * l2Norm G by nlinarith [l2Norm_nonneg G]]

/-- $L^2$ perturbation estimate for `\widehat{S}` (Lemma `\label{lem:emp}`(iii)):
`‖(\widehat{S} - S) F‖_2 ≤ 2 δ ‖F‖_2` for `F ∈ sumPartitionSpace P`. -/
lemma l2Norm_empAvgCondExpOp_sub_avgCondExpOp_le {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    [DecidableEq Ω] {K m : ℕ} {P : Fin K → RegularPartition Ω} {δ : ℝ} {u : Fin m → Ω}
    (hδ1 : δ ≤ 1 / 2) (hfr : FrameEvent P δ u) {F : Ω → ℂ} (hF : F ∈ sumPartitionSpace P) :
    l2Norm ((empAvgCondExpOp P u - avgCondExpOp P) F) ≤ 2 * δ * l2Norm F := by
  rcases Nat.eq_zero_or_pos K with rfl | hK
  · have hF0 : F = 0 := by simpa [sumPartitionSpace_def] using hF
    subst hF0; simp
  · have hsub : (empAvgCondExpOp P u - avgCondExpOp P) F =
        ((K : ℂ)⁻¹) • ∑ j : Fin K, (empCondExpOp (P j) u - condExpOp (P j)) F := by
      simp only [LinearMap.sub_apply, empAvgCondExpOp_apply, avgCondExpOp_apply, ← smul_sub,
        ← Finset.sum_sub_distrib]
    rw [hsub, l2Norm_smul, norm_inv, Complex.norm_natCast]
    calc (K : ℝ)⁻¹ * l2Norm (∑ j : Fin K, (empCondExpOp (P j) u - condExpOp (P j)) F)
        ≤ (K : ℝ)⁻¹ * ∑ j : Fin K, l2Norm ((empCondExpOp (P j) u - condExpOp (P j)) F) :=
          mul_le_mul_of_nonneg_left (l2Norm_sum_le _ _) (inv_nonneg.mpr (Nat.cast_nonneg _))
      _ ≤ (K : ℝ)⁻¹ * ∑ _j : Fin K, 2 * δ * l2Norm F := mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun j _ ↦ l2Norm_empCondExpOp_sub_condExpOp_le hδ1 hfr hF j)
          (inv_nonneg.mpr (Nat.cast_nonneg _))
      _ = 2 * δ * l2Norm F := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
            inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hK.ne'), one_mul]

/-- $L^2$ boundedness of `\widehat{S}` (Lemma `\label{lem:emp}`(iii)):
`‖\widehat{S} F‖_2 ≤ 2 ‖F‖_2` for `F ∈ sumPartitionSpace P`. -/
lemma l2Norm_empAvgCondExpOp_le {Ω : Type*} [Fintype Ω] [Nonempty Ω] [DecidableEq Ω]
    {K m : ℕ} {P : Fin K → RegularPartition Ω} {δ : ℝ} {u : Fin m → Ω}
    (hδ1 : δ ≤ 1 / 2) (hfr : FrameEvent P δ u) {F : Ω → ℂ} (hF : F ∈ sumPartitionSpace P) :
    l2Norm (empAvgCondExpOp P u F) ≤ 2 * l2Norm F := by
  rcases Nat.eq_zero_or_pos K with rfl | hK
  · simp [l2Norm_nonneg]
  · have hδ0 : 0 ≤ δ := frameEvent_nonneg hK hfr
    have hsplit : empAvgCondExpOp P u F =
        avgCondExpOp P F + (empAvgCondExpOp P u - avgCondExpOp P) F := by
      simp only [LinearMap.sub_apply]; abel
    calc l2Norm (empAvgCondExpOp P u F)
        ≤ l2Norm (avgCondExpOp P F) + l2Norm ((empAvgCondExpOp P u - avgCondExpOp P) F) :=
          hsplit ▸ l2Norm_add_le _ _
      _ ≤ l2Norm F + 2 * δ * l2Norm F :=
          add_le_add (l2Norm_avgCondExpOp_le P F)
            (l2Norm_empAvgCondExpOp_sub_avgCondExpOp_le hδ1 hfr hF)
      _ ≤ 2 * l2Norm F := by nlinarith [l2Norm_nonneg F]

private lemma unifNorm_sum_le {Ω ι : Type*} [Fintype Ω] (s : Finset ι) (g : ι → Ω → ℂ) :
    unifNorm (∑ i ∈ s, g i) ≤ ∑ i ∈ s, unifNorm (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (unifNorm_add_le _ _).trans (add_le_add_right ih _)

private lemma unifNorm_real_smul {Ω : Type*} [Fintype Ω] (r : ℝ) (F : Ω → ℂ) :
    unifNorm (r • F) = |r| * unifNorm F := by
  rw [show r • F = (r : ℂ) • F from by ext x; simp [Complex.real_smul], unifNorm_smul,
    Complex.norm_real, Real.norm_eq_abs]

private lemma aeval_empAvgCondExpOp_mem {Ω : Type*} [Fintype Ω] [DecidableEq Ω] {K m : ℕ}
    (P : Fin K → RegularPartition Ω) (u : Fin m → Ω) (U : Polynomial ℝ) {F : Ω → ℂ}
    (hF : F ∈ sumPartitionSpace P) :
    Polynomial.aeval (empAvgCondExpOp P u) U F ∈ sumPartitionSpace P := by
  induction U using Polynomial.induction_on' with
  | add p q ihp ihq => simp only [map_add, LinearMap.add_apply]; exact Submodule.add_mem _ ihp ihq
  | monomial n a =>
    rcases n with _ | j
    · simp only [Polynomial.monomial_zero_left, Polynomial.aeval_C,
        Algebra.algebraMap_eq_smul_one, LinearMap.smul_apply, one_apply_eq_self]
      exact Submodule.smul_mem _ (a : ℂ) hF
    · simp only [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc,
        one_mul, LinearMap.smul_apply, pow_succ', mul_apply_eq_comp]
      exact Submodule.smul_mem _ (a : ℂ) (empAvgCondExpOp_mem_sumPartitionSpace P u _)

private lemma pow_avgCondExpOp_mem {Ω : Type*} [Fintype Ω] [DecidableEq Ω] {K : ℕ}
    (P : Fin K → RegularPartition Ω) (j : ℕ) {F : Ω → ℂ} (hF : F ∈ sumPartitionSpace P) :
    ((avgCondExpOp P) ^ j) F ∈ sumPartitionSpace P := by
  induction j with
  | zero => simpa using hF
  | succ k _ => rw [pow_succ', mul_apply_eq_comp]; exact avgCondExpOp_mem_sumPartitionSpace P _

private lemma l2Norm_pow_avgCondExpOp_le {Ω : Type*} [Fintype Ω] [DecidableEq Ω] {K : ℕ}
    (P : Fin K → RegularPartition Ω) (j : ℕ) (F : Ω → ℂ) :
    l2Norm (((avgCondExpOp P) ^ j) F) ≤ l2Norm F := by
  induction j with
  | zero => simp
  | succ k ih => rw [pow_succ', mul_apply_eq_comp]; exact (l2Norm_avgCondExpOp_le P _).trans ih

private lemma l2Norm_pow_empAvgCondExpOp_sub_pow_avgCondExpOp_le {Ω : Type*} [Fintype Ω]
    [Nonempty Ω] [DecidableEq Ω] {K m : ℕ} {P : Fin K → RegularPartition Ω} {δ : ℝ}
    {u : Fin m → Ω} (hδ1 : δ ≤ 1 / 2) (hfr : FrameEvent P δ u) {F : Ω → ℂ}
    (hF : F ∈ sumPartitionSpace P) (j : ℕ) :
    l2Norm (((empAvgCondExpOp P u) ^ j - (avgCondExpOp P) ^ j) F) ≤
      (2 ^ (j + 1) - 2 : ℝ) * δ * l2Norm F := by
  induction j with
  | zero => simp
  | succ k ih =>
    let A : Module.End ℂ (Ω → ℂ) := empAvgCondExpOp P u
    let B : Module.End ℂ (Ω → ℂ) := avgCondExpOp P
    have hsplit : (A ^ (k + 1) - B ^ (k + 1)) F =
        A ((A ^ k - B ^ k) F) + (A - B) ((B ^ k) F) := by
      have hid : A ^ (k + 1) - B ^ (k + 1) = A * (A ^ k - B ^ k) + (A - B) * B ^ k := by
        rw [pow_succ', pow_succ']; noncomm_ring
      rw [hid, LinearMap.add_apply, mul_apply_eq_comp, mul_apply_eq_comp]
    have hdiff_mem : (A ^ k - B ^ k) F ∈ sumPartitionSpace P := by
      rw [LinearMap.sub_apply]; refine Submodule.sub_mem _ ?_ (pow_avgCondExpOp_mem P k hF)
      rcases k with _ | m'
      · simpa [A] using hF
      · rw [pow_succ', mul_apply_eq_comp]; exact empAvgCondExpOp_mem_sumPartitionSpace P u _
    calc l2Norm (((empAvgCondExpOp P u) ^ (k + 1) - (avgCondExpOp P) ^ (k + 1)) F)
        ≤ l2Norm (A ((A ^ k - B ^ k) F)) + l2Norm ((A - B) ((B ^ k) F)) :=
          hsplit ▸ l2Norm_add_le _ _
      _ ≤ 2 * l2Norm ((A ^ k - B ^ k) F) + 2 * δ * l2Norm ((B ^ k) F) :=
          add_le_add (l2Norm_empAvgCondExpOp_le hδ1 hfr hdiff_mem)
            (l2Norm_empAvgCondExpOp_sub_avgCondExpOp_le hδ1 hfr (pow_avgCondExpOp_mem P k hF))
      _ ≤ 2 * ((2 ^ (k + 1) - 2 : ℝ) * δ * l2Norm F) + 2 * δ * l2Norm F := by
          refine add_le_add (mul_le_mul_of_nonneg_left ih zero_le_two) ?_
          rcases Nat.eq_zero_or_pos K with rfl | hK
          · have hF0 : F = 0 := by simpa [sumPartitionSpace_def] using hF
            subst hF0; simp
          · exact mul_le_mul_of_nonneg_left (l2Norm_pow_avgCondExpOp_le P k F)
              (mul_nonneg zero_le_two (frameEvent_nonneg hK hfr))
      _ = (2 ^ (k + 2) - 2 : ℝ) * δ * l2Norm F := by rw [pow_succ]; ring

/-- Polynomial perturbation $L^2$ estimate (Lemma `\label{lem:poly}`):
`‖h_K(\widehat{S}) F‖_2 ≤ C_K δ ‖F‖_2` for `F ∈ sumPartitionSpace P`. -/
lemma l2Norm_aeval_annihPoly_empAvgCondExpOp_le {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    [DecidableEq Ω] {K m : ℕ} {P : Fin K → RegularPartition Ω}
    (hcomm : ∀ i j : Fin K, condExpOp (P i) ∘ₗ condExpOp (P j) =
      condExpOp (P j) ∘ₗ condExpOp (P i))
    {δ : ℝ} {u : Fin m → Ω} (hδ1 : δ ≤ 1 / 2) (hfr : FrameEvent P δ u) {F : Ω → ℂ}
    (hF : F ∈ sumPartitionSpace P) :
    l2Norm (Polynomial.aeval (empAvgCondExpOp P u) (annihPoly K) F) ≤
      (polyPerturbConst K : ℝ) * δ * l2Norm F := by
  rcases Nat.eq_zero_or_pos K with rfl | hK
  · have hF0 : F = 0 := by simpa [sumPartitionSpace_def] using hF
    subst hF0; simp
  have hδ0 : 0 ≤ δ := frameEvent_nonneg hK hfr
  let A : Module.End ℂ (Ω → ℂ) := empAvgCondExpOp P u
  let B : Module.End ℂ (Ω → ℂ) := avgCondExpOp P
  have hB0 : Polynomial.aeval B (annihPoly K) F = 0 :=
    aeval_annihPoly_avgCondExpOp_eq_zero P hcomm hF
  have hdeg : (annihPoly K).natDegree < K + 1 := Nat.lt_succ_of_le (annihPoly_natDegree_le K)
  have hdiff : Polynomial.aeval A (annihPoly K) F =
      ∑ j ∈ Finset.range (K + 1), (((annihPoly K).coeff j : ℝ) : ℂ) • ((A ^ j - B ^ j) F) := by
    conv_lhs => rw [← sub_zero (Polynomial.aeval A (annihPoly K) F), ← hB0]
    rw [Polynomial.aeval_eq_sum_range' hdeg, Polynomial.aeval_eq_sum_range' hdeg,
      LinearMap.sum_apply, LinearMap.sum_apply, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [LinearMap.smul_apply, LinearMap.smul_apply, ← smul_sub, LinearMap.sub_apply]
    ext x; simp only [Pi.smul_apply, Complex.real_smul, smul_eq_mul]
  rw [hdiff]
  calc l2Norm (∑ j ∈ Finset.range (K + 1),
          (((annihPoly K).coeff j : ℝ) : ℂ) • ((A ^ j - B ^ j) F))
      ≤ ∑ j ∈ Finset.range (K + 1),
          l2Norm ((((annihPoly K).coeff j : ℝ) : ℂ) • ((A ^ j - B ^ j) F)) := l2Norm_sum_le _ _
    _ = ∑ j ∈ Finset.range (K + 1), |(annihPoly K).coeff j| * l2Norm ((A ^ j - B ^ j) F) :=
        Finset.sum_congr rfl fun j _ ↦ by rw [l2Norm_smul, Complex.norm_real, Real.norm_eq_abs]
    _ ≤ ∑ j ∈ Finset.range (K + 1),
          |(annihPoly K).coeff j| * ((2 ^ (K + 1) : ℝ) * δ * l2Norm F) := by
        refine Finset.sum_le_sum fun j hj ↦ mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        have hjK : j + 1 ≤ K + 1 := Nat.succ_le_succ (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
        have hpow : (2 ^ (j + 1) - 2 : ℝ) ≤ 2 ^ (K + 1) := by
          linarith [pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hjK]
        exact (l2Norm_pow_empAvgCondExpOp_sub_pow_avgCondExpOp_le hδ1 hfr hF j).trans
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hpow hδ0) (l2Norm_nonneg F))
    _ = (polyPerturbConst K : ℝ) * δ * l2Norm F := by
        rw [← Finset.sum_mul, sum_abs_coeff_annihPoly, polyPerturbConst_def, Nat.cast_mul,
          Nat.cast_pow, Nat.cast_ofNat]; ring

private lemma unifNorm_pow_empAvgCondExpOp_le_unifNorm {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    {K m : ℕ} (P : Fin K → RegularPartition Ω) (u : Fin m → Ω) (j : ℕ) (F : Ω → ℂ) :
    unifNorm (((empAvgCondExpOp P u) ^ j) F) ≤ unifNorm F := by
  induction j with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp]; exact (unifNorm_empAvgCondExpOp_le_unifNorm P u _).trans ih

/-- Uniform norm bound for `h_K(\widehat{S})` (Lemma `\label{lem:poly}`). -/
lemma unifNorm_aeval_annihPoly_empAvgCondExpOp_le {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    {K m : ℕ} (P : Fin K → RegularPartition Ω) (u : Fin m → Ω) (F : Ω → ℂ) :
    unifNorm (Polynomial.aeval (empAvgCondExpOp P u) (annihPoly K) F) ≤
      (centralBinomConst K : ℝ) * unifNorm F := by
  let A : Module.End ℂ (Ω → ℂ) := empAvgCondExpOp P u
  rw [Polynomial.aeval_eq_sum_range' (Nat.lt_succ_of_le (annihPoly_natDegree_le K)),
    LinearMap.sum_apply]
  calc unifNorm (∑ j ∈ Finset.range (K + 1), ((annihPoly K).coeff j • A ^ j) F)
      ≤ ∑ j ∈ Finset.range (K + 1), unifNorm (((annihPoly K).coeff j • A ^ j) F) :=
        unifNorm_sum_le _ _
    _ = ∑ j ∈ Finset.range (K + 1), |(annihPoly K).coeff j| * unifNorm ((A ^ j) F) :=
        Finset.sum_congr rfl fun j _ ↦ by rw [LinearMap.smul_apply, unifNorm_real_smul]
    _ ≤ ∑ j ∈ Finset.range (K + 1), |(annihPoly K).coeff j| * unifNorm F :=
        Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left
          (unifNorm_pow_empAvgCondExpOp_le_unifNorm P u j F) (abs_nonneg _)
    _ = (centralBinomConst K : ℝ) * unifNorm F := by
        rw [← Finset.sum_mul, sum_abs_coeff_annihPoly]

/-- Uniform norm bound for `Q_K(\widehat{S})` (Lemma `\label{lem:poly}`). -/
lemma unifNorm_aeval_quotPoly_empAvgCondExpOp_le {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    {K m : ℕ} (P : Fin K → RegularPartition Ω) (u : Fin m → Ω) (F : Ω → ℂ) :
    unifNorm (Polynomial.aeval (empAvgCondExpOp P u) (quotPoly K) F) ≤
      (centralBinomConst K : ℝ) * unifNorm F := by
  let A : Module.End ℂ (Ω → ℂ) := empAvgCondExpOp P u
  have haeval : Polynomial.aeval A (quotPoly K) F =
      ∑ j ∈ Finset.range K, (-(annihPoly K).coeff (j + 1)) • ((A ^ j) F) := by
    rw [quotPoly_def, map_sum, LinearMap.sum_apply]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X, Algebra.algebraMap_eq_smul_one,
      smul_mul_assoc, one_mul, LinearMap.smul_apply]
  rw [haeval]
  calc unifNorm (∑ j ∈ Finset.range K, (-(annihPoly K).coeff (j + 1)) • ((A ^ j) F))
      ≤ ∑ j ∈ Finset.range K, unifNorm ((-(annihPoly K).coeff (j + 1)) • ((A ^ j) F)) :=
        unifNorm_sum_le _ _
    _ = ∑ j ∈ Finset.range K, |(quotPoly K).coeff j| * unifNorm ((A ^ j) F) :=
        Finset.sum_congr rfl fun j hj ↦ by
          rw [unifNorm_real_smul, quotPoly_coeff (Finset.mem_range.mp hj)]
    _ ≤ ∑ j ∈ Finset.range K, |(quotPoly K).coeff j| * unifNorm F :=
        Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left
          (unifNorm_pow_empAvgCondExpOp_le_unifNorm P u j F) (abs_nonneg _)
    _ ≤ (centralBinomConst K : ℝ) * unifNorm F := by
        rw [← Finset.sum_mul]
        exact mul_le_mul_of_nonneg_right (sum_abs_coeff_quotPoly_le K) (unifNorm_nonneg F)

private lemma polyPerturbConst_sqrt_inv_mul_rpow_le_half {K : ℕ} (hK : 1 ≤ K) {r : ℕ} (hr : 2 ≤ r)
    {θ : ℝ} (hθ0 : 0 < θ) :
    ((polyPerturbConst K : ℝ) * Real.sqrt K)⁻¹ * (r : ℝ) ^ (-θ / 2) ≤ 1 / 2 := by
  have hC_ge : (2 : ℝ) ≤ polyPerturbConst K := by
    rw [polyPerturbConst_def]
    have hpow : 4 ≤ 2 ^ (K + 1) := by
      have h2 : 2 ^ 2 ≤ 2 ^ (K + 1) := Nat.pow_le_pow_right (by decide) (by omega)
      norm_num at h2; exact h2
    have hbin : 1 ≤ centralBinomConst K := centralBinomConst_pos K
    exact_mod_cast (show 2 ≤ 2 ^ (K + 1) * centralBinomConst K by nlinarith)
  have hsqrt : (1 : ℝ) ≤ Real.sqrt K := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast hK)
  have hinv : ((polyPerturbConst K : ℝ) * Real.sqrt K)⁻¹ ≤ 1 / 2 := by
    rw [one_div]; exact inv_anti₀ two_pos (by nlinarith)
  have hrpow : (r : ℝ) ^ (-θ / 2) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast (by omega : 1 ≤ r)) (by linarith)
  calc ((polyPerturbConst K : ℝ) * Real.sqrt K)⁻¹ * (r : ℝ) ^ (-θ / 2)
      ≤ ((polyPerturbConst K : ℝ) * Real.sqrt K)⁻¹ * 1 :=
        mul_le_mul_of_nonneg_left hrpow (inv_nonneg.mpr (by positivity))
    _ ≤ 1 / 2 := by linarith

/-- Amplification lemma (`\label{lem:amp}`): for `ℓ = ⌈3/θ⌉` and
`0 < δ ≤ (C_K √K)⁻¹ r^{-θ/2}`, we have the chain `‖Λ^ℓ F‖_∞ ≤ r^{(1 - θ ℓ)/2} ‖F‖_∞`,
`r^{(1 - θ ℓ)/2} ≤ r⁻¹ ≤ 1/2`, and `‖Λ^ℓ F‖_∞ ≤ (1/2) ‖F‖_∞` for all `F ∈ sumPartitionSpace P`. -/
lemma unifNorm_pow_aeval_annihPoly_empAvgCondExpOp_le {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    [DecidableEq Ω] {K m : ℕ} (hK : 1 ≤ K) (P : Fin K → RegularPartition Ω)
    (hr : 2 ≤ maxPartitionCard P)
    (hcomm : ∀ i j : Fin K, condExpOp (P i) ∘ₗ condExpOp (P j) =
      condExpOp (P j) ∘ₗ condExpOp (P i))
    {θ δ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hδ0 : 0 < δ)
    (hδ_ub : δ ≤ ((polyPerturbConst K : ℝ) * Real.sqrt K)⁻¹ *
      (maxPartitionCard P : ℝ) ^ (-θ / 2))
    {u : Fin m → Ω} (hfr : FrameEvent P δ u) {F : Ω → ℂ} (hF : F ∈ sumPartitionSpace P) :
    unifNorm (((Polynomial.aeval (empAvgCondExpOp P u) (annihPoly K)) ^ Nat.ceil (3 / θ)) F) ≤
        (maxPartitionCard P : ℝ) ^ ((1 - θ * (Nat.ceil (3 / θ) : ℝ)) / 2) * unifNorm F ∧
      (maxPartitionCard P : ℝ) ^ ((1 - θ * (Nat.ceil (3 / θ) : ℝ)) / 2) ≤
        (maxPartitionCard P : ℝ)⁻¹ ∧
      (maxPartitionCard P : ℝ)⁻¹ ≤ (1 / 2 : ℝ) ∧
      unifNorm (((Polynomial.aeval (empAvgCondExpOp P u) (annihPoly K)) ^ Nat.ceil (3 / θ)) F) ≤
        (1 / 2 : ℝ) * unifNorm F := by
  let Λ : Module.End ℂ (Ω → ℂ) := Polynomial.aeval (empAvgCondExpOp P u) (annihPoly K)
  let ℓ : ℕ := Nat.ceil (3 / θ)
  have hδ1 : δ ≤ 1 / 2 := hδ_ub.trans (polyPerturbConst_sqrt_inv_mul_rpow_le_half hK hr hθ0)
  have hpow_mem : ∀ n : ℕ, (Λ ^ n) F ∈ sumPartitionSpace P := fun n ↦ by
    induction n with
    | zero => simpa using hF
    | succ k ih =>
      rw [pow_succ', mul_apply_eq_comp]; exact aeval_empAvgCondExpOp_mem P u (annihPoly K) ih
  have hl2_pow : ∀ n : ℕ, l2Norm ((Λ ^ n) F) ≤ ((polyPerturbConst K : ℝ) * δ) ^ n * l2Norm F := by
    intro n; induction n with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', mul_apply_eq_comp]
      calc l2Norm (Λ ((Λ ^ k) F))
          ≤ (polyPerturbConst K : ℝ) * δ * l2Norm ((Λ ^ k) F) :=
            l2Norm_aeval_annihPoly_empAvgCondExpOp_le hcomm hδ1 hfr (hpow_mem k)
        _ ≤ (polyPerturbConst K : ℝ) * δ * (((polyPerturbConst K : ℝ) * δ) ^ k * l2Norm F) :=
            mul_le_mul_of_nonneg_left ih (mul_nonneg (Nat.cast_nonneg _) hδ0.le)
        _ = ((polyPerturbConst K : ℝ) * δ) ^ (k + 1) * l2Norm F := by rw [pow_succ']; ring
  have hCδ : (polyPerturbConst K : ℝ) * δ ≤
      (Real.sqrt K)⁻¹ * (maxPartitionCard P : ℝ) ^ (-θ / 2) := by
    have hCpos : 0 < (polyPerturbConst K : ℝ) := Nat.cast_pos.mpr (polyPerturbConst_pos K)
    calc (polyPerturbConst K : ℝ) * δ
        ≤ (polyPerturbConst K : ℝ) *
            (((polyPerturbConst K : ℝ) * Real.sqrt K)⁻¹ * (maxPartitionCard P : ℝ) ^ (-θ / 2)) :=
          mul_le_mul_of_nonneg_left hδ_ub hCpos.le
      _ = (Real.sqrt K)⁻¹ * (maxPartitionCard P : ℝ) ^ (-θ / 2) := by
          rw [mul_inv, ← mul_assoc, ← mul_assoc, mul_inv_cancel₀ hCpos.ne', one_mul]
  have hℓ3 : 3 ≤ ℓ := by
    exact_mod_cast (le_div_self (by norm_num) hθ0 hθ1).trans (Nat.le_ceil (3 / θ))
  have hK1 : (1 : ℝ) ≤ Real.sqrt K := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast hK)
  have hK_factor : Real.sqrt K * ((Real.sqrt K)⁻¹) ^ ℓ ≤ 1 := by
    rw [show ℓ = (ℓ - 1) + 1 by omega, pow_succ', ← mul_assoc, mul_inv_cancel₀ (by linarith),
      one_mul]
    exact pow_le_one₀ (inv_nonneg.mpr (by linarith)) (inv_le_one_of_one_le₀ hK1)
  have hrpos : (0 : ℝ) < maxPartitionCard P := by exact_mod_cast (by omega : 0 < maxPartitionCard P)
  have hr2 : (2 : ℝ) ≤ maxPartitionCard P := by exact_mod_cast hr
  have hr_exp : (1 - θ * (ℓ : ℝ)) / 2 ≤ -1 := by
    linarith [(div_le_iff₀' hθ0).mp (Nat.le_ceil (3 / θ))]
  have hr_pow_eq : (maxPartitionCard P : ℝ) ^ (1 / 2 : ℝ) *
      ((maxPartitionCard P : ℝ) ^ (-θ / 2)) ^ ℓ =
      (maxPartitionCard P : ℝ) ^ ((1 - θ * (ℓ : ℝ)) / 2) := by
    rw [← Real.rpow_natCast ((maxPartitionCard P : ℝ) ^ (-θ / 2)) ℓ, ← Real.rpow_mul hrpos.le,
      ← Real.rpow_add hrpos]; congr 1; ring
  have hr_le_inv :
      (maxPartitionCard P : ℝ) ^ ((1 - θ * (ℓ : ℝ)) / 2) ≤ (maxPartitionCard P : ℝ)⁻¹ :=
    (Real.rpow_le_rpow_of_exponent_le (by linarith) hr_exp).trans_eq (Real.rpow_neg_one _)
  have hr_inv_le : (maxPartitionCard P : ℝ)⁻¹ ≤ (1 / 2 : ℝ) :=
    (inv_anti₀ two_pos hr2).trans_eq (one_div (2 : ℝ)).symm
  have hsqrt_prod : Real.sqrt ((K : ℝ) * (maxPartitionCard P : ℝ)) =
      Real.sqrt K * (maxPartitionCard P : ℝ) ^ (1 / 2 : ℝ) := by
    rw [Real.sqrt_mul (Nat.cast_nonneg K), Real.sqrt_eq_rpow (maxPartitionCard P : ℝ)]
  have hmain : unifNorm ((Λ ^ ℓ) F) ≤
      (maxPartitionCard P : ℝ) ^ ((1 - θ * (ℓ : ℝ)) / 2) * unifNorm F := by
    calc unifNorm ((Λ ^ ℓ) F)
        ≤ Real.sqrt ((K : ℝ) * (maxPartitionCard P : ℝ)) * l2Norm ((Λ ^ ℓ) F) :=
          unifNorm_le_sqrt_mul_l2Norm P hcomm (hpow_mem ℓ)
      _ ≤ Real.sqrt ((K : ℝ) * (maxPartitionCard P : ℝ)) *
            (((polyPerturbConst K : ℝ) * δ) ^ ℓ * l2Norm F) :=
          mul_le_mul_of_nonneg_left (hl2_pow ℓ) (Real.sqrt_nonneg _)
      _ ≤ Real.sqrt ((K : ℝ) * (maxPartitionCard P : ℝ)) *
            ((((Real.sqrt K)⁻¹ * (maxPartitionCard P : ℝ) ^ (-θ / 2)) ^ ℓ) * unifNorm F) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul ?_ (l2Norm_le_unifNorm F) (l2Norm_nonneg F)
            (by positivity)) (Real.sqrt_nonneg _)
          exact pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg _) hδ0.le) hCδ ℓ
      _ = (Real.sqrt K * ((Real.sqrt K)⁻¹) ^ ℓ) *
            ((maxPartitionCard P : ℝ) ^ (1 / 2 : ℝ) *
              ((maxPartitionCard P : ℝ) ^ (-θ / 2)) ^ ℓ) * unifNorm F := by
          rw [hsqrt_prod, mul_pow]; ring
      _ ≤ (1 * (maxPartitionCard P : ℝ) ^ ((1 - θ * (ℓ : ℝ)) / 2)) * unifNorm F :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul hK_factor hr_pow_eq.le (by positivity) zero_le_one) (unifNorm_nonneg F)
      _ = (maxPartitionCard P : ℝ) ^ ((1 - θ * (ℓ : ℝ)) / 2) * unifNorm F := by rw [one_mul]
  exact ⟨hmain, hr_le_inv, hr_inv_le,
    hmain.trans (mul_le_mul_of_nonneg_right (hr_le_inv.trans hr_inv_le) (unifNorm_nonneg F))⟩

end EmpiricalOperators

/-! ### 5. Abstract Random Norming Theorem (`\label{thm:abstract}`) -/

section AbstractRandomNormingTheorem

/-- Deterministic norming step on the frame event (`\label{6-20}`–`\label{6-21}`). -/
lemma unifNorm_le_of_frameEvent {Ω : Type*} [Fintype Ω] [Nonempty Ω] [DecidableEq Ω]
    {K m : ℕ} (hK : 1 ≤ K) (P : Fin K → RegularPartition Ω) (hr : 2 ≤ maxPartitionCard P)
    (hcomm : ∀ i j : Fin K, condExpOp (P i) ∘ₗ condExpOp (P j) =
      condExpOp (P j) ∘ₗ condExpOp (P i))
    {θ δ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hδ0 : 0 < δ)
    (hδ_ub : δ ≤ ((polyPerturbConst K : ℝ) * Real.sqrt K)⁻¹ *
      (maxPartitionCard P : ℝ) ^ (-θ / 2))
    {u : Fin m → Ω} (hfr : FrameEvent P δ u) {F : Ω → ℂ} (hF : F ∈ sumPartitionSpace P) :
    unifNorm F ≤
      2 * (Nat.ceil (3 / θ) : ℝ) * (centralBinomConst K : ℝ) ^ Nat.ceil (3 / θ) *
        empSupNorm u F := by
  let V := sumPartitionSpace P
  let A : Module.End ℂ (Ω → ℂ) := empAvgCondExpOp P u
  let Λ : Module.End ℂ (Ω → ℂ) := Polynomial.aeval A (annihPoly K)
  let ℓ : ℕ := Nat.ceil (3 / θ)
  have hΛ_mem : ∀ H ∈ V, Λ H ∈ V := fun H hH ↦ aeval_empAvgCondExpOp_mem P u (annihPoly K) hH
  have hΛ_pow_mem : ∀ n : ℕ, ∀ H ∈ V, (Λ ^ n) H ∈ V := fun n H hH ↦ by
    induction n with
    | zero => simpa using hH
    | succ k ih => rw [pow_succ', mul_apply_eq_comp]; exact hΛ_mem _ ih
  let T : V →ₗ[ℂ] V := (1 - Λ ^ ℓ).restrict fun H hH ↦ Submodule.sub_mem V hH (hΛ_pow_mem ℓ H hH)
  have hT_inj : Function.Injective T := by
    rw [injective_iff_map_eq_zero]; intro H hTH
    have hHeq : (H : Ω → ℂ) = (Λ ^ ℓ) (H : Ω → ℂ) := by
      simpa [T, LinearMap.sub_apply, sub_eq_zero] using congrArg Subtype.val hTH
    have hnorm := (unifNorm_pow_aeval_annihPoly_empAvgCondExpOp_le hK P hr hcomm hθ0 hθ1 hδ0
      hδ_ub hfr H.2).2.2.2
    change unifNorm ((Λ ^ ℓ) (H : Ω → ℂ)) ≤ (1 / 2 : ℝ) * unifNorm (H : Ω → ℂ) at hnorm
    rw [← hHeq] at hnorm
    exact Subtype.ext ((unifNorm_eq_zero_iff (H : Ω → ℂ)).mp
      (le_antisymm (by linarith) (unifNorm_nonneg _)))
  have hT_surj : Function.Surjective T := LinearMap.injective_iff_surjective.mp hT_inj
  let G : Ω → ℂ := (1 - Λ) F
  have hG_eq : G = Polynomial.aeval A (quotPoly K) (A F) := by
    have hpoly : (1 : Module.End ℂ (Ω → ℂ)) - Λ = Polynomial.aeval A (quotPoly K) * A := by
      calc (1 : Module.End ℂ (Ω → ℂ)) - Λ
          = Polynomial.aeval A (1 - annihPoly K) := by rw [map_sub, map_one]
        _ = Polynomial.aeval A (Polynomial.X * quotPoly K) := by rw [one_sub_annihPoly_eq]
        _ = Polynomial.aeval A (quotPoly K * Polynomial.X) := by rw [mul_comm]
        _ = Polynomial.aeval A (quotPoly K) * A := by rw [map_mul, Polynomial.aeval_X]
    simpa [G, mul_apply_eq_comp] using LinearMap.congr_fun hpoly F
  have hG_mem : G ∈ V := show F - Λ F ∈ V from Submodule.sub_mem V hF (hΛ_mem F hF)
  obtain ⟨H_sub, hTH⟩ := hT_surj ⟨G, hG_mem⟩
  let H : Ω → ℂ := H_sub
  have hH_mem : H ∈ V := H_sub.2
  have hHG : H - (Λ ^ ℓ) H = G := by
    simpa [T, LinearMap.sub_apply] using congrArg Subtype.val hTH
  have hH_norm : unifNorm H ≤ 2 * unifNorm G := by
    have hcontr := (unifNorm_pow_aeval_annihPoly_empAvgCondExpOp_le hK P hr hcomm hθ0 hθ1 hδ0
      hδ_ub hfr hH_mem).2.2.2
    have htri := (unifNorm_add_le G ((Λ ^ ℓ) H)).trans (add_le_add_right hcontr (unifNorm G))
    rw [show G + (Λ ^ ℓ) H = H by rw [← hHG]; abel] at htri; linarith
  let S_sum : Module.End ℂ (Ω → ℂ) := ∑ s ∈ Finset.range ℓ, Λ ^ s
  let F' : Ω → ℂ := S_sum H
  have hF'_mem : F' ∈ V := by
    simp only [F', S_sum, LinearMap.sum_apply]
    exact Submodule.sum_mem V fun s _ ↦ hΛ_pow_mem s H hH_mem
  have hfactor : (1 - Λ) * S_sum = 1 - Λ ^ ℓ := by
    simp only [S_sum, sub_mul, one_mul, Finset.mul_sum, ← pow_succ',
      Finset.sum_range_sub' (fun s ↦ Λ ^ s) ℓ, pow_zero]
  have hF'_eq : (1 - Λ) F' = G := by
    calc (1 - Λ) (S_sum H) = ((1 - Λ) * S_sum) H := rfl
      _ = (1 - Λ ^ ℓ) H := by rw [hfactor]
      _ = G := hHG
  have hker_step : ∀ W ∈ V, (1 - Λ) W = 0 → W = 0 := fun W hW hLW ↦ by
    have hfix : Λ W = W := (sub_eq_zero.mp hLW).symm
    have hpow_fix : ∀ n : ℕ, (Λ ^ n) W = W := fun n ↦ by
      induction n with
      | zero => simp
      | succ k ih => rw [pow_succ', mul_apply_eq_comp, ih, hfix]
    have hTW : T ⟨W, hW⟩ = 0 := Subtype.ext (by
      change W - (Λ ^ ℓ) W = 0; rw [hpow_fix ℓ, sub_self])
    exact congrArg Subtype.val (hT_inj (hTW.trans (map_zero T).symm))
  have hFF' : F = F' := sub_eq_zero.mp (hker_step (F - F') (Submodule.sub_mem V hF hF'_mem)
    (by rw [map_sub, hF'_eq, sub_self]))
  have hΛ_unif : ∀ s : ℕ, ∀ X : Ω → ℂ,
      unifNorm ((Λ ^ s) X) ≤ (centralBinomConst K : ℝ) ^ s * unifNorm X := fun s ↦ by
    induction s with
    | zero => simp
    | succ k ih =>
      intro X; rw [pow_succ', mul_apply_eq_comp]
      calc unifNorm (Λ ((Λ ^ k) X))
          ≤ (centralBinomConst K : ℝ) * unifNorm ((Λ ^ k) X) :=
            unifNorm_aeval_annihPoly_empAvgCondExpOp_le P u _
        _ ≤ (centralBinomConst K : ℝ) * ((centralBinomConst K : ℝ) ^ k * unifNorm X) :=
            mul_le_mul_of_nonneg_left (ih X) (Nat.cast_nonneg _)
        _ = (centralBinomConst K : ℝ) ^ (k + 1) * unifNorm X := by rw [pow_succ]; ring
  have hG_norm : unifNorm G ≤ (centralBinomConst K : ℝ) * empSupNorm u F := by
    rw [hG_eq]
    exact (unifNorm_aeval_quotPoly_empAvgCondExpOp_le P u (A F)).trans
      (mul_le_mul_of_nonneg_left (unifNorm_empAvgCondExpOp_le P u F) (Nat.cast_nonneg _))
  have hM1 : (1 : ℝ) ≤ centralBinomConst K := by exact_mod_cast centralBinomConst_pos K
  have hℓ_pos : 1 ≤ ℓ := Nat.ceil_pos.mpr (div_pos (by norm_num) hθ0)
  have hF_eq_sum : F = ∑ s ∈ Finset.range ℓ, (Λ ^ s) H := by
    rw [hFF']; simp only [F', S_sum, LinearMap.sum_apply]
  have hℓ_eq : (centralBinomConst K : ℝ) ^ (ℓ - 1) * (centralBinomConst K : ℝ) =
      (centralBinomConst K : ℝ) ^ ℓ := by
    conv_rhs => rw [show ℓ = (ℓ - 1) + 1 by omega, pow_succ]
  calc unifNorm F = unifNorm (∑ s ∈ Finset.range ℓ, (Λ ^ s) H) := by rw [hF_eq_sum]
    _ ≤ ∑ s ∈ Finset.range ℓ, unifNorm ((Λ ^ s) H) := unifNorm_sum_le _ _
    _ ≤ ∑ s ∈ Finset.range ℓ, (centralBinomConst K : ℝ) ^ s * unifNorm H :=
        Finset.sum_le_sum fun s _ ↦ hΛ_unif s H
    _ ≤ ∑ _s ∈ Finset.range ℓ, (centralBinomConst K : ℝ) ^ (ℓ - 1) * unifNorm H :=
        Finset.sum_le_sum fun s hs ↦ mul_le_mul_of_nonneg_right
          (pow_le_pow_right₀ hM1 (Nat.le_pred_of_lt (Finset.mem_range.mp hs))) (unifNorm_nonneg _)
    _ = (ℓ : ℝ) * (centralBinomConst K : ℝ) ^ (ℓ - 1) * unifNorm H := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_assoc]
    _ ≤ (ℓ : ℝ) * (centralBinomConst K : ℝ) ^ (ℓ - 1) *
          (2 * ((centralBinomConst K : ℝ) * empSupNorm u F)) := by
        refine mul_le_mul_of_nonneg_left (hH_norm.trans (mul_le_mul_of_nonneg_left hG_norm
          zero_le_two)) (by positivity)
    _ = 2 * (ℓ : ℝ) * (centralBinomConst K : ℝ) ^ ℓ * empSupNorm u F := by rw [← hℓ_eq]; ring

/-- Exponential upper bound on the norming constant `B(K, θ) = 2 ⌈3/θ⌉ M_K^{⌈3/θ⌉}`:
`B(K, θ) ≤ exp(16 K / θ)` for all `K ≥ 1` and `θ ∈ (0, 1]`. -/
theorem normingConst_le_exp {K : ℕ} (hK : 1 ≤ K) {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) :
    2 * (Nat.ceil (3 / θ) : ℝ) * (centralBinomConst K : ℝ) ^ Nat.ceil (3 / θ) ≤
      Real.exp (16 * (K : ℝ) / θ) := by
  let ℓ : ℕ := Nat.ceil (3 / θ)
  have hℓ_le : (ℓ : ℝ) ≤ 4 / θ := by
    have hlt : (ℓ : ℝ) < 3 / θ + 1 := Nat.ceil_lt_add_one (div_nonneg (by norm_num) hθ0.le)
    have h1θ : (1 : ℝ) ≤ 1 / θ := (one_le_div hθ0).mpr hθ1
    have h4 : (4 : ℝ) / θ = 3 / θ + 1 / θ := by ring
    linarith
  have hK1 : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have hpart1 : 2 * (ℓ : ℝ) ≤ Real.exp (8 * (K : ℝ) / θ) := by
    have h8 : 2 * (ℓ : ℝ) ≤ 8 / θ :=
      (mul_le_mul_of_nonneg_left hℓ_le zero_le_two).trans_eq (by ring)
    exact h8.trans ((by linarith [Real.add_one_le_exp (8 / θ)] : 8 / θ ≤ Real.exp (8 / θ)).trans
      (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (by linarith) hθ0.le)))
  have hfour_exp : (4 : ℝ) ≤ Real.exp 2 := by
    have he1 : (2 : ℝ) < Real.exp 1 := by
      linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]
    have he2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    nlinarith
  have hM_le : (centralBinomConst K : ℝ) ≤ Real.exp (2 * (K : ℝ)) :=
    (centralBinomConst_le_four_pow K).trans ((pow_le_pow_left₀ (by norm_num) hfour_exp K).trans_eq
      (by rw [← Real.exp_nat_mul]; ring_nf))
  have hpart2 : (centralBinomConst K : ℝ) ^ ℓ ≤ Real.exp (8 * (K : ℝ) / θ) := by
    have hexp : (Real.exp (2 * (K : ℝ))) ^ ℓ = Real.exp (2 * (K : ℝ) * (ℓ : ℝ)) := by
      rw [← Real.exp_nat_mul]; ring_nf
    exact (pow_le_pow_left₀ (Nat.cast_nonneg _) hM_le ℓ).trans (hexp.trans_le
      (Real.exp_le_exp.mpr ((mul_le_mul_of_nonneg_left hℓ_le (by positivity)).trans_eq (by ring))))
  exact (mul_le_mul hpart1 hpart2 (by positivity) (Real.exp_pos _).le).trans_eq
    (by rw [← Real.exp_add]; ring_nf)

private lemma sampleSize_eq_chernoff_sampleSize {K r : ℕ} (hr : 2 ≤ r) {θ η : ℝ} :
    let δ : ℝ := ((polyPerturbConst K : ℝ) * Real.sqrt K)⁻¹ * (r : ℝ) ^ (-θ / 2)
    3 * (K * r : ℝ) * δ⁻¹ ^ 2 * Real.log (2 * (K * r : ℝ) / η) =
      3 * (polyPerturbConst K : ℝ) ^ 2 * (K : ℝ) ^ 2 * (r : ℝ) ^ (1 + θ) *
        Real.log (2 * (K : ℝ) * (r : ℝ) / η) := by
  intro δ; have hrpos : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  have hδ_inv : δ⁻¹ = (polyPerturbConst K : ℝ) * Real.sqrt K * (r : ℝ) ^ (θ / 2) := by
    simp only [δ, mul_inv, inv_inv, ← Real.rpow_neg hrpos.le, neg_div, neg_neg]
  have hsq : δ⁻¹ ^ 2 = (polyPerturbConst K : ℝ) ^ 2 * (K : ℝ) * (r : ℝ) ^ θ := by
    rw [hδ_inv, mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg K),
      ← Real.rpow_natCast ((r : ℝ) ^ (θ / 2)) 2, ← Real.rpow_mul hrpos.le]; congr 1; ring_nf
  have hr1θ : (r : ℝ) * (r : ℝ) ^ θ = (r : ℝ) ^ (1 + θ) := by
    rw [Real.rpow_add hrpos, Real.rpow_one]
  rw [hsq, show 2 * ((K : ℝ) * (r : ℝ)) / η = 2 * (K : ℝ) * (r : ℝ) / η by ring]
  calc 3 * (K * r : ℝ) * ((polyPerturbConst K : ℝ) ^ 2 * (K : ℝ) * (r : ℝ) ^ θ) *
        Real.log (2 * (K : ℝ) * (r : ℝ) / η)
      = 3 * (polyPerturbConst K : ℝ) ^ 2 * (K : ℝ) ^ 2 * ((r : ℝ) * (r : ℝ) ^ θ) *
          Real.log (2 * (K : ℝ) * (r : ℝ) / η) := by ring
    _ = 3 * (polyPerturbConst K : ℝ) ^ 2 * (K : ℝ) ^ 2 * (r : ℝ) ^ (1 + θ) *
          Real.log (2 * (K : ℝ) * (r : ℝ) / η) := by rw [hr1θ]

/-- **Abstract Random Norming Theorem** (`\label{thm:abstract}`):
If `P : Fin K → RegularPartition Ω` are commuting regular partitions of a finite nonempty space
`Ω` with `1 ≤ K`, `r := maxPartitionCard P ≥ 2`, `θ ∈ (0, 1]`, `η ∈ (0, 1)`, and
`m ≥ 3 C_K² K² r^{1 + θ} log(2 K r / η)`, then with probability at least `1 - η` under
`uniformProdMeasure Ω m`, every `F ∈ sumPartitionSpace P` satisfies
`‖F‖_∞ ≤ 2 ⌈3/θ⌉ M_K^{⌈3/θ⌉} ‖F‖_{Ω_m}`. -/
theorem abstract_random_norming {Ω : Type*} [Fintype Ω] [Nonempty Ω] [DecidableEq Ω]
    [MeasurableSpace Ω] [MeasurableSingletonClass Ω] {K m : ℕ} (hK : 1 ≤ K)
    (P : Fin K → RegularPartition Ω) (hr : 2 ≤ maxPartitionCard P)
    (hcomm : ∀ i j : Fin K, condExpOp (P i) ∘ₗ condExpOp (P j) =
      condExpOp (P j) ∘ₗ condExpOp (P i))
    {θ η : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hη0 : 0 < η) (hη1 : η < 1)
    (hm : 3 * (polyPerturbConst K : ℝ) ^ 2 * (K : ℝ) ^ 2 *
      (maxPartitionCard P : ℝ) ^ (1 + θ) *
      Real.log (2 * (K : ℝ) * (maxPartitionCard P : ℝ) / η) ≤ m) :
    1 - η ≤ (uniformProdMeasure Ω m).real
      {u : Fin m → Ω | ∀ F ∈ sumPartitionSpace P,
        unifNorm F ≤
          2 * (Nat.ceil (3 / θ) : ℝ) * (centralBinomConst K : ℝ) ^ Nat.ceil (3 / θ) *
            empSupNorm u F} := by
  let δ : ℝ :=
    ((polyPerturbConst K : ℝ) * Real.sqrt K)⁻¹ * (maxPartitionCard P : ℝ) ^ (-θ / 2)
  have hδ0 : 0 < δ := by
    have hC : 0 < (polyPerturbConst K : ℝ) := Nat.cast_pos.mpr (polyPerturbConst_pos K)
    have hKpos : 0 < Real.sqrt K := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hK)
    have hrpos : 0 < (maxPartitionCard P : ℝ) := by
      exact_mod_cast (by omega : 0 < maxPartitionCard P)
    exact mul_pos (inv_pos.mpr (mul_pos hC hKpos)) (Real.rpow_pos_of_pos hrpos _)
  have hδ1 : δ ≤ 1 / 2 := polyPerturbConst_sqrt_inv_mul_rpow_le_half hK hr hθ0
  have hm' : 3 * (K * maxPartitionCard P : ℝ) * δ⁻¹ ^ 2 *
      Real.log (2 * (K * maxPartitionCard P : ℝ) / η) ≤ m := by
    rwa [sampleSize_eq_chernoff_sampleSize hr]
  refine (prob_frameEvent_ge hK P hr hcomm hδ0 hδ1 hη0 hη1 hm').trans (measureReal_mono ?_)
  intro u hfr F hF; exact unifNorm_le_of_frameEvent hK P hr hcomm hθ0 hθ1 hδ0 le_rfl hfr hF

/-- General i.i.d. version of the **Abstract Random Norming Theorem** (`\label{thm:abstract}`) for
independent `MeasurePreserving` random samples `u : Fin m → Ωp → Ω` distributed as
`uniformMeasure Ω`. -/
theorem abstract_random_norming_iid {Ω Ωp : Type*} [Fintype Ω] [Nonempty Ω] [DecidableEq Ω]
    [MeasurableSpace Ω] [MeasurableSingletonClass Ω] [MeasurableSpace Ωp]
    {Prob : MeasureTheory.Measure Ωp} {K m : ℕ} (hK : 1 ≤ K)
    (P : Fin K → RegularPartition Ω) (hr : 2 ≤ maxPartitionCard P)
    (hcomm : ∀ i j : Fin K, condExpOp (P i) ∘ₗ condExpOp (P j) =
      condExpOp (P j) ∘ₗ condExpOp (P i))
    {θ η : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hη0 : 0 < η) (hη1 : η < 1)
    (hm : 3 * (polyPerturbConst K : ℝ) ^ 2 * (K : ℝ) ^ 2 *
      (maxPartitionCard P : ℝ) ^ (1 + θ) *
      Real.log (2 * (K : ℝ) * (maxPartitionCard P : ℝ) / η) ≤ m)
    {u : Fin m → Ωp → Ω} (hindep : ProbabilityTheory.iIndepFun u Prob)
    (hlaw : ∀ i : Fin m, MeasurePreserving (u i) Prob (uniformMeasure Ω)) :
    1 - η ≤ Prob.real
      {ω : Ωp | ∀ F ∈ sumPartitionSpace P,
        unifNorm F ≤
          2 * (Nat.ceil (3 / θ) : ℝ) * (centralBinomConst K : ℝ) ^ Nat.ceil (3 / θ) *
            empSupNorm (fun i ↦ u i ω) F} := by
  let E : Set (Fin m → Ω) := {v : Fin m → Ω | ∀ F ∈ sumPartitionSpace P,
    unifNorm F ≤
      2 * (Nat.ceil (3 / θ) : ℝ) * (centralBinomConst K : ℝ) ^ Nat.ceil (3 / θ) * empSupNorm v F}
  have hmeas_map : AEMeasurable (fun ω i ↦ u i ω) Prob :=
    (measurable_pi_iff.mpr fun i ↦ (hlaw i).measurable).aemeasurable
  have hpre : {ω : Ωp | ∀ F ∈ sumPartitionSpace P, unifNorm F ≤
      2 * (Nat.ceil (3 / θ) : ℝ) * (centralBinomConst K : ℝ) ^ Nat.ceil (3 / θ) *
        empSupNorm (fun i ↦ u i ω) F} = (fun ω i ↦ u i ω) ⁻¹' E := rfl
  rw [hpre, MeasureTheory.measureReal_def, ← MeasureTheory.Measure.map_apply_of_aemeasurable
    hmeas_map (measurableSet_of_finite_pi E), law_eq_uniformProdMeasure hindep hlaw,
    ← MeasureTheory.measureReal_def]
  exact abstract_random_norming hK P hr hcomm hθ0 hθ1 hη0 hη1 hm

end AbstractRandomNormingTheorem
end
end
end Papers.arxiv_2610_07679
