module

public import Papers.openai_math_332_metric_markov_cotype.Cuts
public import Papers.openai_math_332_metric_markov_cotype.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Independence.Basic

import Papers.openai_math_332_metric_markov_cotype.Comparison
import Papers.openai_math_332_metric_markov_cotype.FlatPotential
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Metric Markov Cotype Two of `ℓ₁`

Formalization of Theorem 1.2 (`main.tex:88-93`), Section 5 (Eqs. (5.1)–(5.6) and Remark 5.1,
`main.tex:448-591`), and Corollary 6.1 (`main.tex:596-612`) of OpenAI,
*"Metric Markov Cotype Two of `ℓ₁`"* (October 5, 2026; Apache-2.0; commit `231fff3d8465`
at `https://github.com/openai/math`).

## Main definitions

- `resolventMatrix`: the geometric endpoint stochastic matrix `G = p ∑_{s=0}^∞ q^s A^s`
  with `p = 1 / (t + 1)` and `q = 1 - p` (Section 5.3, `main.tex:568-570`).
- `resolventVec`: the cut-space resolvent `h_i = ∑_j G_{ij} z_j` (Eq. (5.1), `main.tex:458-460`).
- `modifiedPoint`: the nonlinearly smoothed output `y_i = T(Φ(h_i)) ∈ ℓ₁` (Eq. (5.3),
  `main.tex:471-473`).
- `coordMedian`: coordinatewise median of three vectors in `ℓ₁` (`main.tex:573-576`).
- `complexToRealEllOne`: the real-linear bijection `ℓ₁(ℂ) → ℓ₁(ℝ)` interleaving real and
  imaginary parts (`main.tex:602-605`).

## Main results

- `resolventVec_harmonic`: first-step harmonic identity Eq. (5.2) (`main.tex:467-469`).
- `stopped_walk_energy_le`: stopped-walk energy inequality combining Eqs. (5.4)–(5.5)
  (`main.tex:504-527`).
- `stationary_metricMarkovCotypeTwo_ellOneReal`: Remark 5.1 (`main.tex:557-563`), establishing
  Eq. (1.1) with `C² = 3024` for every stationary stochastic matrix without detailed balance or
  positivity of `π`.
- `ellOneReal_hasMetricMarkovCotypeTwo`, `metricMarkovCotypeTwoConst_ellOneReal_le`: Theorem 1.2,
  `N₂(ℓ₁) ≤ 12 √21` (`main.tex:88-93`).
- `modifiedPoint_eq_expected_coordMedian_sum`, `modifiedPoint_eq_expected_coordMedian`: expected
  coordinatewise median representation Eq. (5.6) (`main.tex:577-579`).
- `ellOneComplex_hasMetricMarkovCotypeTwo`, `metricMarkovCotypeTwoConst_ellOneComplex_le`:
  Corollary 6.1, `N₂(ℓ₁(ℂ)) ≤ 12 √42` (`main.tex:596-599`).
- `one_div_sqrt_five_le_metricMarkovCotypeTwoConst_ellOneReal` and
  `exists_nondegenerate_reversible_chain`: non-collapse and non-vacuity witnesses.
-/

open scoped BigOperators ENNReal
open Filter MeasureTheory ProbabilityTheory Topology

namespace Papers.openai_math_332_metric_markov_cotype

private lemma geom_entry_summable {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : IsStochasticMatrix A) (t : ℕ) (i j : Fin n) :
    Summable fun s : ℕ ↦ (1 - 1 / ((t : ℝ) + 1)) ^ s * (A ^ s) i j := by
  set p : ℝ := 1 / ((t : ℝ) + 1)
  set q : ℝ := 1 - p
  have ht1 : (0 : ℝ) < (t : ℝ) + 1 := by positivity
  have hq0 : 0 ≤ q := by dsimp [q, p]; rw [sub_nonneg, div_le_one ht1]; linarith
  have hq1 : q < 1 := by dsimp [q, p]; linarith [div_pos zero_lt_one ht1]
  refine Summable.of_nonneg_of_le
    (fun s ↦ mul_nonneg (pow_nonneg hq0 s) ((hA.pow s).nonneg i j))
    (fun s ↦ mul_le_of_le_one_right (pow_nonneg hq0 s) ((hA.pow s).le_one i j))
    (summable_geometric_of_lt_one hq0 hq1)

public section

/-- The stochastic matrix `G = p ∑_{s=0}^∞ q^s A^s` of geometric-walk endpoints, where
`p = 1 / (t + 1)` and `q = 1 - p` (`main.tex:568-570`). -/
noncomputable def resolventMatrix {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (t : ℕ) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦
    (1 / ((t : ℝ) + 1)) * ∑' s : ℕ, (1 - 1 / ((t : ℝ) + 1)) ^ s * (A ^ s) i j

/-- The cut-space resolvent `h_i = ∑_j G_{ij} z_j` (Eq. (5.1), `main.tex:458-460`). -/
noncomputable def resolventVec {n : ℕ} {β : Type*} (A : Matrix (Fin n) (Fin n) ℝ) (t : ℕ)
    (z : Fin n → β → ℝ) (i : Fin n) (b : β) : ℝ :=
  ∑ j, resolventMatrix A t i j * z j b

/-- The smoothed point `y_i = T(Φ(h_i)) ∈ ℓ₁` (Eq. (5.3), `main.tex:471-473`). -/
noncomputable def modifiedPoint {n : ℕ} (hn : 0 < n) (A : Matrix (Fin n) (Fin n) ℝ) (t : ℕ)
    (x : Fin n → ellOneReal) (i : Fin n) : ellOneReal :=
  cutMap hn x (cubicFlatMap (resolventVec A t (cutIndicator x) i))

theorem resolventMatrix_isStochasticMatrix {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : IsStochasticMatrix A) (t : ℕ) : IsStochasticMatrix (resolventMatrix A t) := by
  set p : ℝ := 1 / ((t : ℝ) + 1)
  set q : ℝ := 1 - p
  have ht1 : (0 : ℝ) < (t : ℝ) + 1 := by positivity
  have hp_pos : 0 < p := div_pos zero_lt_one ht1
  have hq0 : 0 ≤ q := by dsimp [q, p]; rw [sub_nonneg, div_le_one ht1]; linarith
  have hq1 : q < 1 := by dsimp [q, p]; linarith
  refine ⟨fun i j ↦ mul_nonneg hp_pos.le (tsum_nonneg fun s ↦
    mul_nonneg (pow_nonneg hq0 s) ((hA.pow s).nonneg i j)), fun i ↦ ?_⟩
  simp only [resolventMatrix, Matrix.of_apply]
  rw [← Finset.mul_sum, ← Summable.tsum_finsetSum fun j _ ↦ geom_entry_summable hA t i j]
  have hrow : ∀ s : ℕ, ∑ j : Fin n, (1 - 1 / ((t : ℝ) + 1)) ^ s * (A ^ s) i j = q ^ s :=
    fun s ↦ by rw [← Finset.mul_sum, (hA.pow s).row_sum i, mul_one]
  rw [tsum_congr hrow, tsum_geometric_of_lt_one hq0 hq1]
  have hp_eq : 1 - q = p := by dsimp [q]; ring
  rw [hp_eq, mul_inv_cancel₀ hp_pos.ne']

theorem resolventVec_mem_Icc {n : ℕ} {β : Type*} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : IsStochasticMatrix A) (t : ℕ) {z : Fin n → β → ℝ}
    (hz : ∀ j b, z j b ∈ Set.Icc (0 : ℝ) 1) (i : Fin n) (b : β) :
    resolventVec A t z i b ∈ Set.Icc (0 : ℝ) 1 := by
  have hG := resolventMatrix_isStochasticMatrix hA t
  refine ⟨Finset.sum_nonneg fun j _ ↦ mul_nonneg (hG.nonneg i j) (hz j b).left, ?_⟩
  calc ∑ j, resolventMatrix A t i j * z j b
      ≤ ∑ j, resolventMatrix A t i j :=
        Finset.sum_le_sum fun j _ ↦ mul_le_of_le_one_right (hG.nonneg i j) (hz j b).right
    _ = 1 := hG.row_sum i

/-- First-step harmonic identity Eq. (5.2) (`main.tex:467-469`):
`h_i = p z_i + q ∑_j A_{ij} h_j`. -/
theorem resolventVec_harmonic {n : ℕ} {β : Type*} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : IsStochasticMatrix A) (t : ℕ) (z : Fin n → β → ℝ) (i : Fin n) (b : β) :
    let p : ℝ := 1 / ((t : ℝ) + 1)
    let q : ℝ := 1 - p
    resolventVec A t z i b = p * z i b + q * ∑ j, A i j * resolventVec A t z j b := by
  intro p q
  have hG_step : ∀ k : Fin n, resolventMatrix A t i k =
      p * (if i = k then (1 : ℝ) else 0) + q * ∑ j, A i j * resolventMatrix A t j k := by
    intro k
    have hs := geom_entry_summable hA t i k
    have hshift := hs.tsum_eq_zero_add
    simp only [resolventMatrix, Matrix.of_apply]
    rw [hshift, pow_zero, pow_zero, one_mul, Matrix.one_apply, mul_add]
    congr 1
    have hrew : (fun s : ℕ ↦ q ^ (s + 1) * (A ^ (s + 1)) i k) =
        fun s : ℕ ↦ ∑ j : Fin n, q * A i j * (q ^ s * (A ^ s) j k) := funext fun s ↦ by
      rw [pow_succ', pow_succ', Matrix.mul_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hrew, Summable.tsum_finsetSum fun j _ ↦ (geom_entry_summable hA t j k).mul_left _,
      Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [tsum_mul_left]
    ring
  simp only [resolventVec]
  calc ∑ k, resolventMatrix A t i k * z k b
      = ∑ k, (p * (if i = k then (1 : ℝ) else 0) +
          q * ∑ j, A i j * resolventMatrix A t j k) * z k b :=
        Finset.sum_congr rfl fun k _ ↦ by rw [hG_step k]
    _ = p * z i b + q * ∑ j, A i j * ∑ k, resolventMatrix A t j k * z k b := by
        simp only [add_mul, Finset.sum_add_distrib]
        congr 1
        · simp
        · simp_rw [Finset.mul_sum, Finset.sum_mul, mul_assoc]
          exact Finset.sum_comm

/-- Stopped-walk energy inequality combining Eqs. (5.4)–(5.5) (`main.tex:504-527`):
`B + t * E_A ≤ 108 * ∑' s, p * q^s * ∑_{i, j} π_i (A^s)_{ij} ‖z_j - z_i‖_H⁴`. -/
theorem stopped_walk_energy_le {n t : ℕ} {β : Type*} [Fintype β]
    (ht : 1 ≤ t) {π : Fin n → ℝ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hπ : IsProbVec π) (hA : IsStochasticMatrix A) (hstat : IsStationary π A)
    {w : β → ℝ} (hw : ∀ b, 0 ≤ w b) {z : Fin n → β → ℝ}
    (hz : ∀ i b, z i b = 0 ∨ z i b = 1) :
    let p : ℝ := 1 / ((t : ℝ) + 1)
    let q : ℝ := 1 - p
    let h := resolventVec A t z
    let B : ℝ := ∑ i, π i * weightedL1Norm w (z i - cubicFlatMap (h i)) ^ 2
    let eA : ℝ :=
      ∑ i, ∑ j, π i * A i j * weightedL1Norm w (cubicFlatMap (h i) - cubicFlatMap (h j)) ^ 2
    B + (t : ℝ) * eA ≤
      108 * ∑' s : ℕ, p * q ^ s *
        ∑ i, ∑ j, π i * (A ^ s) i j * weightedHilbertSq w (z j - z i) ^ 2 := by
  intro p q h B eA
  have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ht
  have ht1_pos : (0 : ℝ) < (t : ℝ) + 1 := by linarith
  have hp_pos : 0 < p := div_pos zero_lt_one ht1_pos
  have hq0 : 0 ≤ q := by dsimp [q, p]; rw [sub_nonneg, div_le_one ht1_pos]; linarith
  have hq1 : q < 1 := by dsimp [q, p]; linarith
  have hz_Icc : ∀ i b, z i b ∈ Set.Icc (0 : ℝ) 1 := fun i b ↦ by
    rcases hz i b with h0 | h1
    · simp [h0]
    · simp [h1]
  have hh_Icc : ∀ i b, h i b ∈ Set.Icc (0 : ℝ) 1 := fun i b ↦ resolventVec_mem_Icc hA t hz_Icc i b
  have hpoint : ∀ i₀ i : Fin n,
      p * weightedL1Norm w (z i - cubicFlatMap (h i)) ^ 2 +
          q * ∑ j, A i j * weightedL1Norm w (cubicFlatMap (h i) - cubicFlatMap (h j)) ^ 2 ≤
        108 * (p * quarticPotential w (z i₀) (z i) +
          q * ∑ j, A i j * quarticPotential w (z i₀) (h j) -
          quarticPotential w (z i₀) (h i)) := by
    intro i₀ i
    have hstop := cubicFlatMap_sq_weightedL1Norm_le hw (hh_Icc i) (hz_Icc i) (hz i₀)
    rw [cubicFlatMap_of_binary (hz i)] at hstop
    have hmove : ∀ j : Fin n,
        weightedL1Norm w (cubicFlatMap (h i) - cubicFlatMap (h j)) ^ 2 ≤
          108 * (quarticPotential w (z i₀) (h j) - quarticPotential w (z i₀) (h i) -
            4 * weightedHilbertSq w (h i - z i₀) * weightedInner w (h i - z i₀) (h j - h i)) := by
      intro j
      rw [weightedL1Norm_comm w (cubicFlatMap (h i)) (cubicFlatMap (h j))]
      exact cubicFlatMap_sq_weightedL1Norm_le hw (hh_Icc i) (hh_Icc j) (hz i₀)
    have hlin_zero : p * weightedInner w (h i - z i₀) (z i - h i) +
        q * ∑ j, A i j * weightedInner w (h i - z i₀) (h j - h i) = 0 := by
      simp only [weightedInner_eq, Pi.sub_apply, Finset.mul_sum]
      rw [Finset.sum_comm, ← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun b _ ↦ ?_
      have hharm := resolventVec_harmonic hA t z i b
      have hpull : ∑ j, q * (A i j * (w b * (h i b - z i₀ b) * (h j b - h i b))) =
          w b * (h i b - z i₀ b) * (q * ∑ j, A i j * h j b - q * h i b) := by
        have hrow : q * h i b = ∑ j, q * A i j * h i b := by
          simp_rw [← Finset.sum_mul, ← Finset.mul_sum, hA.row_sum i, mul_one]
        rw [Finset.mul_sum, hrow, ← Finset.sum_sub_distrib, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by ring
      rw [hpull]
      have hharm' : h i b = p * z i b + q * ∑ j, A i j * h j b := hharm
      have hpq : p + q = 1 := by dsimp [q]; ring
      have hz0 : p * (z i b - h i b) + (q * ∑ j, A i j * h j b - q * h i b) = 0 := by
        nlinarith [hharm', hpq]
      calc p * (w b * (h i b - z i₀ b) * (z i b - h i b)) +
            w b * (h i b - z i₀ b) * (q * ∑ j, A i j * h j b - q * h i b)
          = w b * (h i b - z i₀ b) *
              (p * (z i b - h i b) + (q * ∑ j, A i j * h j b - q * h i b)) := by ring
        _ = 0 := by rw [hz0, mul_zero]
    have hsum_move := Finset.sum_le_sum fun (j : Fin n) (_ : j ∈ Finset.univ) ↦
      mul_le_mul_of_nonneg_left (hmove j) (hA.nonneg i j)
    have hcomb := add_le_add (mul_le_mul_of_nonneg_left hstop hp_pos.le)
      (mul_le_mul_of_nonneg_left hsum_move hq0)
    refine hcomb.trans_eq ?_
    simp only [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.mul_sum]
    have hconst : ∑ j, q * (A i j * (108 * quarticPotential w (z i₀) (h i))) =
        108 * q * quarticPotential w (z i₀) (h i) := by
      simp_rw [← mul_assoc, ← Finset.sum_mul, ← Finset.mul_sum, hA.row_sum i, mul_one]
      ring
    rw [hconst]
    have hlin_scaled : p * (108 * (4 * weightedHilbertSq w (h i - z i₀) *
          weightedInner w (h i - z i₀) (z i - h i))) +
        ∑ j, q * (A i j * (108 * (4 * weightedHilbertSq w (h i - z i₀) *
          weightedInner w (h i - z i₀) (h j - h i)))) = 0 := by
      have : p * (108 * (4 * weightedHilbertSq w (h i - z i₀) *
            weightedInner w (h i - z i₀) (z i - h i))) +
          ∑ j, q * (A i j * (108 * (4 * weightedHilbertSq w (h i - z i₀) *
            weightedInner w (h i - z i₀) (h j - h i)))) =
          432 * weightedHilbertSq w (h i - z i₀) *
            (p * weightedInner w (h i - z i₀) (z i - h i) +
              q * ∑ j, A i j * weightedInner w (h i - z i₀) (h j - h i)) := by
        simp only [mul_add, Finset.mul_sum]
        congr 1
        · ring
        · exact Finset.sum_congr rfl fun j _ ↦ by ring
      rw [this, hlin_zero, mul_zero]
    have hpq : p + q = 1 := by dsimp [q]; ring
    have hsum_eq : ∑ j, q * (A i j * (108 * quarticPotential w (z i₀) (h j))) =
        ∑ j, 108 * (q * (A i j * quarticPotential w (z i₀) (h j))) :=
      Finset.sum_congr rfl fun j _ ↦ by ring
    nlinarith [hlin_scaled, hsum_eq, hpq]
  let psi : ℕ → ℝ := fun m ↦
    q ^ m * ∑ i₀, ∑ i, π i₀ * (A ^ m) i₀ i * quarticPotential w (z i₀) (h i)
  let dz : ℕ → ℝ := fun m ↦
    ∑ i₀, ∑ i, π i₀ * (A ^ m) i₀ i * weightedHilbertSq w (z i - z i₀) ^ 2
  have hstep : ∀ m : ℕ, p * q ^ m * B + q ^ (m + 1) * eA ≤
      108 * (p * q ^ m * dz m + psi (m + 1) - psi m) := by
    intro m
    have hsum := Finset.sum_le_sum fun (i₀ : Fin n) (_ : i₀ ∈ Finset.univ) ↦
      Finset.sum_le_sum fun (i : Fin n) (_ : i ∈ Finset.univ) ↦
      mul_le_mul_of_nonneg_left (hpoint i₀ i)
        (mul_nonneg (pow_nonneg hq0 m) (mul_nonneg (hπ.nonneg i₀) ((hA.pow m).nonneg i₀ i)))
    have hlhs : ∑ i₀, ∑ i, q ^ m * (π i₀ * (A ^ m) i₀ i) *
        (p * weightedL1Norm w (z i - cubicFlatMap (h i)) ^ 2 +
          q * ∑ j, A i j * weightedL1Norm w (cubicFlatMap (h i) - cubicFlatMap (h j)) ^ 2) =
        p * q ^ m * B + q ^ (m + 1) * eA := by
      simp only [mul_add, Finset.sum_add_distrib]
      congr 1
      · rw [Finset.sum_comm]
        simp only [B, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        calc ∑ i₀, q ^ m * (π i₀ * (A ^ m) i₀ i) *
              (p * weightedL1Norm w (z i - cubicFlatMap (h i)) ^ 2)
            = p * q ^ m * (∑ i₀, π i₀ * (A ^ m) i₀ i) *
              weightedL1Norm w (z i - cubicFlatMap (h i)) ^ 2 := by
              rw [Finset.mul_sum, Finset.sum_mul]
              exact Finset.sum_congr rfl fun i₀ _ ↦ by ring
          _ = p * q ^ m * (π i * weightedL1Norm w (z i - cubicFlatMap (h i)) ^ 2) := by
              rw [hstat.pow m i]; ring
      · rw [Finset.sum_comm]
        dsimp only [eA]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        calc ∑ i₀, q ^ m * (π i₀ * (A ^ m) i₀ i) *
              (q * ∑ j, A i j * weightedL1Norm w (cubicFlatMap (h i) - cubicFlatMap (h j)) ^ 2)
            = q ^ (m + 1) * (∑ i₀, π i₀ * (A ^ m) i₀ i) *
              ∑ j, A i j * weightedL1Norm w (cubicFlatMap (h i) - cubicFlatMap (h j)) ^ 2 := by
              simp only [pow_succ, Finset.mul_sum, Finset.sum_mul]
              rw [Finset.sum_comm]
              exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i₀ _ ↦ by ring
          _ = q ^ (m + 1) * ∑ j,
              π i * A i j * weightedL1Norm w (cubicFlatMap (h i) - cubicFlatMap (h j)) ^ 2 := by
              rw [hstat.pow m i, mul_assoc]
              congr 1
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun j _ ↦ by ring
    have hrhs : ∑ i₀, ∑ i, q ^ m * (π i₀ * (A ^ m) i₀ i) *
        (108 * (p * quarticPotential w (z i₀) (z i) +
          q * ∑ j, A i j * quarticPotential w (z i₀) (h j) -
          quarticPotential w (z i₀) (h i))) =
        108 * (p * q ^ m * dz m + psi (m + 1) - psi m) := by
      simp only [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]
      have ht1 : ∑ i₀, ∑ i, q ^ m * (π i₀ * (A ^ m) i₀ i) *
          (108 * (p * quarticPotential w (z i₀) (z i))) = 108 * (p * q ^ m * dz m) := by
        simp only [dz, quarticPotential_eq, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i₀ _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
      have ht2 : ∑ i₀, ∑ i, q ^ m * (π i₀ * (A ^ m) i₀ i) *
          (108 * (q * ∑ j, A i j * quarticPotential w (z i₀) (h j))) = 108 * psi (m + 1) := by
        simp only [psi, pow_succ, Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i₀ _ ↦ ?_
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
      have ht3 : ∑ i₀, ∑ i, q ^ m * (π i₀ * (A ^ m) i₀ i) *
          (108 * quarticPotential w (z i₀) (h i)) = 108 * psi m := by
        simp only [psi, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i₀ _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
      linarith
    linarith
  set W : ℝ := ∑ b, w b
  have hW : 0 ≤ W := Finset.sum_nonneg fun b _ ↦ hw b
  have hpsi_bd : ∀ m : ℕ, 0 ≤ psi m ∧ psi m ≤ q ^ m * W ^ 2 := by
    intro m
    refine ⟨mul_nonneg (pow_nonneg hq0 m) (Finset.sum_nonneg fun i₀ _ ↦ Finset.sum_nonneg fun i _ ↦
      mul_nonneg (mul_nonneg (hπ.nonneg i₀) ((hA.pow m).nonneg i₀ i)) (sq_nonneg _)), ?_⟩
    refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hq0 m)
    have hq_le : ∀ i₀ i, quarticPotential w (z i₀) (h i) ≤ W ^ 2 := fun i₀ i ↦ by
      refine pow_le_pow_left₀ (weightedHilbertSq_nonneg hw _) ?_ 2
      refine Finset.sum_le_sum fun b _ ↦ ?_
      rcases hh_Icc i b with ⟨a0, a1⟩
      have hsq : (h i b - z i₀ b) ^ 2 ≤ 1 := by
        rcases hz i₀ b with hb | hb <;> rw [hb] <;> nlinarith
      rw [Pi.sub_apply]
      nlinarith [hw b]
    calc ∑ i₀, ∑ i, π i₀ * (A ^ m) i₀ i * quarticPotential w (z i₀) (h i)
        ≤ ∑ i₀, ∑ i, π i₀ * (A ^ m) i₀ i * W ^ 2 :=
          Finset.sum_le_sum fun i₀ _ ↦ Finset.sum_le_sum fun i _ ↦
            mul_le_mul_of_nonneg_left (hq_le i₀ i)
              (mul_nonneg (hπ.nonneg i₀) ((hA.pow m).nonneg i₀ i))
      _ = W ^ 2 := by
          simp_rw [← Finset.sum_mul, ← Finset.mul_sum, (hA.pow m).row_sum, mul_one,
            hπ.sum_eq_one, one_mul]
  have hpart : ∀ L : ℕ, (∑ m ∈ Finset.range L, p * q ^ m) * B +
      (∑ m ∈ Finset.range L, q ^ (m + 1)) * eA ≤
      108 * ((∑ m ∈ Finset.range L, p * q ^ m * dz m) + q ^ L * W ^ 2) := by
    intro L
    have hstep_sum : ∀ m : ℕ, p * q ^ m * B + q ^ (m + 1) * eA ≤
        108 * (p * q ^ m * dz m) + 108 * (psi (m + 1) - psi m) := fun m ↦ by
      linarith [hstep m]
    have hsum := Finset.sum_le_sum fun m (_ : m ∈ Finset.range L) ↦ hstep_sum m
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul,
      ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_range_sub psi L] at hsum
    have hpull_p : ∑ m ∈ Finset.range L, p * q ^ m = p * ∑ m ∈ Finset.range L, q ^ m :=
      (Finset.mul_sum _ _ _).symm
    rw [← hpull_p] at hsum
    linarith [(hpsi_bd 0).left, (hpsi_bd L).right]
  have hgeom := summable_geometric_of_lt_one hq0 hq1
  have hdz_sum : Summable fun s : ℕ ↦ p * q ^ s * dz s := by
    refine Summable.of_nonneg_of_le (fun s ↦ mul_nonneg (by positivity)
      (Finset.sum_nonneg fun i₀ _ ↦ Finset.sum_nonneg fun i _ ↦
        mul_nonneg (mul_nonneg (hπ.nonneg i₀) ((hA.pow s).nonneg i₀ i)) (sq_nonneg _)))
      (fun s ↦ mul_le_mul_of_nonneg_left ?_ (by positivity))
      ((hgeom.mul_left p).mul_right (W ^ 2))
    have hq_le : ∀ i₀ i, weightedHilbertSq w (z i - z i₀) ^ 2 ≤ W ^ 2 := fun i₀ i ↦ by
      refine pow_le_pow_left₀ (weightedHilbertSq_nonneg hw _) ?_ 2
      refine Finset.sum_le_sum fun b _ ↦ ?_
      rcases hz i b with ha | ha <;> rcases hz i₀ b with hb | hb <;>
        simp only [Pi.sub_apply, ha, hb] <;> linarith [hw b]
    calc dz s ≤ ∑ i₀, ∑ i, π i₀ * (A ^ s) i₀ i * W ^ 2 :=
          Finset.sum_le_sum fun i₀ _ ↦ Finset.sum_le_sum fun i _ ↦
            mul_le_mul_of_nonneg_left (hq_le i₀ i)
              (mul_nonneg (hπ.nonneg i₀) ((hA.pow s).nonneg i₀ i))
      _ = W ^ 2 := by
          simp_rw [← Finset.sum_mul, ← Finset.mul_sum, (hA.pow s).row_sum, mul_one,
            hπ.sum_eq_one, one_mul]
  have hp_eq : 1 - q = p := by dsimp [q]; ring
  have htend_p : Tendsto (fun L ↦ ∑ m ∈ Finset.range L, p * q ^ m) atTop (𝓝 1) := by
    have h := (hgeom.mul_left p).hasSum.tendsto_sum_nat
    rwa [tsum_mul_left, tsum_geometric_of_lt_one hq0 hq1, hp_eq, mul_inv_cancel₀ hp_pos.ne'] at h
  have htend_q : Tendsto (fun L ↦ ∑ m ∈ Finset.range L, q ^ (m + 1)) atTop (𝓝 (t : ℝ)) := by
    have h := (hgeom.mul_left q).hasSum.tendsto_sum_nat
    have heq : q * ∑' m : ℕ, q ^ m = (t : ℝ) := by
      rw [tsum_geometric_of_lt_one hq0 hq1, hp_eq]
      dsimp [q, p]
      field_simp [ht1_pos.ne']
      ring
    simp_rw [pow_succ']
    rwa [tsum_mul_left, heq] at h
  have htend_l : Tendsto (fun L ↦ (∑ m ∈ Finset.range L, p * q ^ m) * B +
      (∑ m ∈ Finset.range L, q ^ (m + 1)) * eA) atTop (𝓝 (B + (t : ℝ) * eA)) := by
    simpa [one_mul] using (htend_p.mul_const B).add (htend_q.mul_const eA)
  have htend_r : Tendsto (fun L ↦ 108 * ((∑ m ∈ Finset.range L, p * q ^ m * dz m) + q ^ L * W ^ 2))
      atTop (𝓝 (108 * ∑' s : ℕ, p * q ^ s * dz s)) := by
    have h0 : Tendsto (fun L ↦ q ^ L * W ^ 2) atTop (𝓝 0) := by
      simpa [zero_mul] using (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).mul_const (W ^ 2)
    simpa [add_zero] using (hdz_sum.hasSum.tendsto_sum_nat.add h0).const_mul 108
  exact le_of_tendsto_of_tendsto htend_l htend_r (Eventually.of_forall hpart)

/-- **Remark 5.1** (`main.tex:557-563`): The inequality Eq. (1.1) with `C² = 3024` holds for
`y_i = modifiedPoint hn A t x i` under stationarity `π A = π` alone, without requiring detailed
balance or positivity of the coordinates of `π`. -/
theorem stationary_metricMarkovCotypeTwo_ellOneReal {n t : ℕ} (hn : 1 ≤ n) (ht : 1 ≤ t)
    {π : Fin n → ℝ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hπ : IsProbVec π) (hA : IsStochasticMatrix A) (hstat : IsStationary π A)
    (x : Fin n → ellOneReal) :
    let y := modifiedPoint hn A t x
    ∑ i, π i * dist (x i) (y i) ^ 2 +
        (t : ℝ) * ∑ i, ∑ j, π i * A i j * dist (y i) (y j) ^ 2 ≤
      3024 * ∑ i, ∑ j,
        π i * ((1 / (t : ℝ)) * ∑ s ∈ Finset.Icc 1 t, (A ^ s) i j) * dist (x i) (x j) ^ 2 := by
  intro y
  have hn0 : 0 < n := hn
  set p : ℝ := 1 / ((t : ℝ) + 1)
  set q : ℝ := 1 - p
  set w := cutWeight x
  set z := cutIndicator x
  set h := resolventVec A t z
  have hw : ∀ b, 0 ≤ w b := fun b ↦ (cutWeight_pos x b).le
  have happrox : ∑ i, π i * dist (x i) (y i) ^ 2 ≤
      ∑ i, π i * weightedL1Norm w (z i - cubicFlatMap (h i)) ^ 2 := by
    refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left ?_ (hπ.nonneg i)
    have h1 : dist (x i) (y i) ≤ weightedL1Norm w (z i - cubicFlatMap (h i)) := by
      dsimp only [y, modifiedPoint, h, z, w]
      conv_lhs => rw [← cutMap_apply_cutIndicator hn0 x i]
      exact dist_cutMap_le_weightedL1Norm hn0 x _ _
    exact pow_le_pow_left₀ dist_nonneg h1 2
  have hstep : ∑ i, ∑ j, π i * A i j * dist (y i) (y j) ^ 2 ≤
      ∑ i, ∑ j, π i * A i j * weightedL1Norm w (cubicFlatMap (h i) - cubicFlatMap (h j)) ^ 2 := by
    refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
      mul_le_mul_of_nonneg_left ?_ (mul_nonneg (hπ.nonneg i) (hA.nonneg i j))
    exact pow_le_pow_left₀ dist_nonneg (dist_cutMap_le_weightedL1Norm hn0 x _ _) 2
  have henergy : ∑ i, π i * weightedL1Norm w (z i - cubicFlatMap (h i)) ^ 2 +
      (t : ℝ) * ∑ i, ∑ j, π i * A i j *
        weightedL1Norm w (cubicFlatMap (h i) - cubicFlatMap (h j)) ^ 2 ≤
      108 * ∑' s : ℕ, p * q ^ s *
        ∑ i, ∑ j, π i * (A ^ s) i j * weightedHilbertSq w (z j - z i) ^ 2 :=
    stopped_walk_energy_le ht hπ hA hstat hw (cutIndicator_binary x)
  have hdz_eq : (fun s : ℕ ↦ p * q ^ s *
      ∑ i, ∑ j, π i * (A ^ s) i j * weightedHilbertSq w (z j - z i) ^ 2) =
      fun s : ℕ ↦ p * q ^ s * stepSqDisp π A x s := funext fun s ↦ by
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← dist_eq_weightedHilbertSq_cutIndicator hn0 x j i, dist_comm]
  rw [hdz_eq] at henergy
  have hcomp : ∑' s : ℕ, p * q ^ s * stepSqDisp π A x s ≤
      (28 / (t : ℝ)) * ∑ s ∈ Finset.Icc 1 t, stepSqDisp π A x s :=
    stepSqDisp_geom_le_cesaro ht hπ hA hstat x
  have hcesaro : ∑ s ∈ Finset.Icc 1 t, stepSqDisp π A x s =
      ∑ i, ∑ j, π i * (∑ s ∈ Finset.Icc 1 t, (A ^ s) i j) * dist (x i) (x j) ^ 2 := by
    simp only [stepSqDisp_eq]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum, Finset.sum_mul]
  have hrhs_eq : (28 / (t : ℝ)) * ∑ s ∈ Finset.Icc 1 t, stepSqDisp π A x s =
      28 * ∑ i, ∑ j,
        π i * ((1 / (t : ℝ)) * ∑ s ∈ Finset.Icc 1 t, (A ^ s) i j) * dist (x i) (x j) ^ 2 := by
    rw [hcesaro, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hrhs_eq] at hcomp
  have ht_nn : (0 : ℝ) ≤ (t : ℝ) := Nat.cast_nonneg t
  nlinarith

/-- Real `ℓ₁` has metric Markov cotype two with constant `12 √21` (Theorem 1.2,
`main.tex:88-98`). -/
theorem ellOneReal_hasMetricMarkovCotypeTwo :
    HasMetricMarkovCotypeTwo ellOneReal (12 * Real.sqrt 21) := by
  refine ⟨by positivity, fun n t hn ht π A hπ hA hrev x ↦ ⟨modifiedPoint hn A t x, ?_⟩⟩
  have hsq : (12 * Real.sqrt 21) ^ 2 = 3024 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  rw [hsq]
  exact stationary_metricMarkovCotypeTwo_ellOneReal hn ht hπ hA (hrev.isStationary hA) x

/-- **Theorem 1.2** (`main.tex:88-93`): The real space `ℓ₁` satisfies `N₂(ℓ₁) ≤ 12 √21`. -/
theorem metricMarkovCotypeTwoConst_ellOneReal_le :
    metricMarkovCotypeTwoConst ellOneReal ≤ ENNReal.ofReal (12 * Real.sqrt 21) :=
  metricMarkovCotypeTwoConst_le ellOneReal_hasMetricMarkovCotypeTwo

/-! ### Subsection 5.3: Expected-median interpretation -/

/-- Coordinatewise median of three vectors in `ℓ₁` (`main.tex:573-576`). -/
noncomputable def coordMedian (x y z : ellOneReal) : ellOneReal :=
  ⟨fun k ↦ realMedian (x k) (y k) (z k), by
    change Memℓp _ 1
    rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (1 : ℝ≥0∞).toReal)]
    simp only [ENNReal.toReal_one, Real.rpow_one, Real.norm_eq_abs]
    refine Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _)
      (fun k ↦ abs_realMedian_le (x k) (y k) (z k)) ?_
    have hx := (lp.memℓp x).summable (by norm_num : (0 : ℝ) < (1 : ℝ≥0∞).toReal)
    have hy := (lp.memℓp y).summable (by norm_num : (0 : ℝ) < (1 : ℝ≥0∞).toReal)
    have hz := (lp.memℓp z).summable (by norm_num : (0 : ℝ) < (1 : ℝ≥0∞).toReal)
    simp only [ENNReal.toReal_one, Real.rpow_one, Real.norm_eq_abs] at hx hy hz
    exact (hx.add hy).add hz⟩

theorem coordMedian_apply (x y z : ellOneReal) (k : ℕ) :
    coordMedian x y z k = realMedian (x k) (y k) (z k) := by
  rfl

private lemma lp_sum_apply_main {ι : Type*} [Fintype ι] (f : ι → ellOneReal) (k : ℕ) :
    (∑ a : ι, f a) k = ∑ a : ι, f a k := by
  classical
  induction (Finset.univ : Finset ι) using Finset.induction_on with
  | empty => simp
  | insert a s has ih =>
      rw [Finset.sum_insert has, lp.coeFn_add, Pi.add_apply, ih, Finset.sum_insert has]

private lemma sum_three_two_of_three {n : ℕ} (g : Fin n → ℝ) (hg : ∑ j, g j = 1)
    (B : Finset (Fin n)) :
    ∑ j₁ : Fin n, ∑ j₂ : Fin n, ∑ j₃ : Fin n,
      g j₁ * g j₂ * g j₃ *
        (if 2 ≤ (if j₁ ∈ B then 1 else 0) + (if j₂ ∈ B then 1 else 0) +
            (if j₃ ∈ B then (1 : ℕ) else 0)
          then (1 : ℝ) else 0) =
      cubicFlat (∑ j : Fin n, g j * if j ∈ B then 1 else 0) := by
  set r : ℝ := ∑ j : Fin n, g j * if j ∈ B then 1 else 0
  have hcomp : ∑ j : Fin n, g j * (if j ∈ B then (0 : ℝ) else 1) = 1 - r := by
    have : ∑ j : Fin n, g j * (if j ∈ B then (0 : ℝ) else 1) + r = ∑ j, g j := by
      dsimp only [r]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hj : j ∈ B <;> simp [hj]
    linarith
  have hind : ∀ j₁ j₂ j₃ : Fin n,
      (if 2 ≤ (if j₁ ∈ B then 1 else 0) + (if j₂ ∈ B then 1 else 0) +
          (if j₃ ∈ B then (1 : ℕ) else 0)
        then (1 : ℝ) else 0) =
      (if j₁ ∈ B then (1 : ℝ) else 0) * (if j₂ ∈ B then 1 else 0) *
          (if j₃ ∈ B then 0 else 1) +
        (if j₁ ∈ B then 1 else 0) * (if j₂ ∈ B then 0 else 1) *
          (if j₃ ∈ B then 1 else 0) +
        (if j₁ ∈ B then 0 else 1) * (if j₂ ∈ B then 1 else 0) *
          (if j₃ ∈ B then 1 else 0) +
        (if j₁ ∈ B then 1 else 0) * (if j₂ ∈ B then 1 else 0) *
          (if j₃ ∈ B then 1 else 0) := by
    intro j₁ j₂ j₃
    by_cases h1 : j₁ ∈ B <;> by_cases h2 : j₂ ∈ B <;> by_cases h3 : j₃ ∈ B <;>
      simp [h1, h2, h3]
  have hprod : ∀ (a b c : Fin n → ℝ),
      ∑ j₁, ∑ j₂, ∑ j₃, g j₁ * g j₂ * g j₃ * (a j₁ * b j₂ * c j₃) =
        (∑ j, g j * a j) * (∑ j, g j * b j) * (∑ j, g j * c j) := by
    intro a b c
    calc ∑ j₁, ∑ j₂, ∑ j₃, g j₁ * g j₂ * g j₃ * (a j₁ * b j₂ * c j₃)
        = ∑ j₁, (g j₁ * a j₁) * ((∑ j₂, g j₂ * b j₂) * ∑ j₃, g j₃ * c j₃) := by
          refine Finset.sum_congr rfl fun j₁ _ ↦ ?_
          rw [Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j₂ _ ↦ ?_
          rw [Finset.mul_sum, Finset.mul_sum]
          exact Finset.sum_congr rfl fun j₃ _ ↦ by ring
      _ = (∑ j, g j * a j) * (∑ j, g j * b j) * (∑ j, g j * c j) := by
          rw [← Finset.sum_mul, mul_assoc]
  simp_rw [hind, mul_add, Finset.sum_add_distrib, hprod, hcomp]
  rw [← cubicFlat_eq_prob_two_of_three r]
  ring

/-- Deterministic expectation form of **Eq. (5.6)** (`main.tex:577-579`): `y_i` equals the
expectation of `coordMedian (x j₁) (x j₂) (x j₃)` under the product law `(G i)⊗³`. -/
theorem modifiedPoint_eq_expected_coordMedian_sum {n : ℕ} (hn : 0 < n)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : IsStochasticMatrix A) (t : ℕ)
    (x : Fin n → ellOneReal) (i : Fin n) :
    let G := resolventMatrix A t
    modifiedPoint hn A t x i =
      ∑ j₁ : Fin n, ∑ j₂ : Fin n, ∑ j₃ : Fin n,
        (G i j₁ * G i j₂ * G i j₃) • coordMedian (x j₁) (x j₂) (x j₃) := by
  intro G
  have hG := resolventMatrix_isStochasticMatrix hA t
  ext k
  simp only [modifiedPoint, cutMap_apply, lp.coeFn_add, Pi.add_apply, lp_sum_apply_main,
    lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, coordMedian_apply, realMedian_eq_cut_sum hn x]
  simp_rw [mul_add, Finset.sum_add_distrib]
  congr 1
  · have hsum1 : ∑ j₁, ∑ j₂, ∑ j₃, G i j₁ * G i j₂ * G i j₃ = 1 := by
      have hinner : ∀ j₁ j₂, ∑ j₃, G i j₁ * G i j₂ * G i j₃ = G i j₁ * G i j₂ := fun j₁ j₂ ↦ by
        rw [← Finset.mul_sum, hG.row_sum i, mul_one]
      simp_rw [hinner]
      have hmid : ∀ j₁, ∑ j₂, G i j₁ * G i j₂ = G i j₁ := fun j₁ ↦ by
        rw [← Finset.mul_sum, hG.row_sum i, mul_one]
      simp_rw [hmid]
      exact hG.row_sum i
    have hleft : ∑ j₁, ∑ j₂, ∑ j₃, G i j₁ * G i j₂ * G i j₃ * cutBase hn x k =
        (∑ j₁, ∑ j₂, ∑ j₃, G i j₁ * G i j₂ * G i j₃) * cutBase hn x k := by
      simp_rw [← Finset.sum_mul]
    rw [hleft, hsum1, one_mul]
  · simp_rw [Finset.mul_sum]
    have hswap : ∑ j₁ : Fin n, ∑ j₂ : Fin n, ∑ j₃ : Fin n, ∑ B : cutSet x,
        G i j₁ * G i j₂ * G i j₃ *
          ((if 2 ≤ (if j₁ ∈ B.val then 1 else 0) + (if j₂ ∈ B.val then 1 else 0) +
              (if j₃ ∈ B.val then (1 : ℕ) else 0)
            then (1 : ℝ) else 0) * cutVec x B.val k) =
        ∑ B : cutSet x, ∑ j₁ : Fin n, ∑ j₂ : Fin n, ∑ j₃ : Fin n,
          G i j₁ * G i j₂ * G i j₃ *
            ((if 2 ≤ (if j₁ ∈ B.val then 1 else 0) + (if j₂ ∈ B.val then 1 else 0) +
                (if j₃ ∈ B.val then (1 : ℕ) else 0)
              then (1 : ℝ) else 0) * cutVec x B.val k) := by
      calc _ = ∑ j₁, ∑ j₂, ∑ B, ∑ j₃, _ :=
            Finset.sum_congr rfl fun j₁ _ ↦ Finset.sum_congr rfl fun j₂ _ ↦ Finset.sum_comm
        _ = ∑ j₁, ∑ B, ∑ j₂, ∑ j₃, _ := Finset.sum_congr rfl fun j₁ _ ↦ Finset.sum_comm
        _ = ∑ B, ∑ j₁, ∑ j₂, ∑ j₃, _ := Finset.sum_comm
    rw [hswap]
    refine Finset.sum_congr rfl fun B _ ↦ ?_
    have hpull : ∑ j₁, ∑ j₂, ∑ j₃, G i j₁ * G i j₂ * G i j₃ *
        ((if 2 ≤ (if j₁ ∈ B.val then 1 else 0) + (if j₂ ∈ B.val then 1 else 0) +
            (if j₃ ∈ B.val then (1 : ℕ) else 0)
          then (1 : ℝ) else 0) * cutVec x B.val k) =
        (∑ j₁, ∑ j₂, ∑ j₃, G i j₁ * G i j₂ * G i j₃ *
          (if 2 ≤ (if j₁ ∈ B.val then 1 else 0) + (if j₂ ∈ B.val then 1 else 0) +
              (if j₃ ∈ B.val then (1 : ℕ) else 0)
            then (1 : ℝ) else 0)) * cutVec x B.val k := by
      simp_rw [Finset.sum_mul, mul_assoc]
    rw [hpull, sum_three_two_of_three (G i) (hG.row_sum i) B.val]
    rfl

/-- Probabilistic form of **Eq. (5.6)** (`main.tex:571-579`): for three independent indices
`J₁, J₂, J₃` with common law `G i`, `y_i = 𝔼 coordMedian (x J₁) (x J₂) (x J₃)`. -/
theorem modifiedPoint_eq_expected_coordMedian {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (hn : 0 < n)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : IsStochasticMatrix A) (t : ℕ)
    (x : Fin n → ellOneReal) (i : Fin n) {J : Fin 3 → Ω → Fin n}
    (hJMeas : ∀ a, Measurable (J a)) (hJIndep : iIndepFun J μ)
    (hJLaw : ∀ a j, μ {ω | J a ω = j} = ENNReal.ofReal (resolventMatrix A t i j)) :
    modifiedPoint hn A t x i =
      ∫ ω, coordMedian (x (J 0 ω)) (x (J 1 ω)) (x (J 2 ω)) ∂μ := by
  have hG := resolventMatrix_isStochasticMatrix hA t
  let tup : Ω → Fin 3 → Fin n := fun ω a ↦ J a ω
  have htup_meas : Measurable tup := measurable_pi_iff.2 hJMeas
  let F : (Fin 3 → Fin n) → ellOneReal := fun v ↦ coordMedian (x (v 0)) (x (v 1)) (x (v 2))
  have hchg : ∫ ω, F (tup ω) ∂μ = ∫ v, F v ∂(μ.map tup) :=
    (integral_map htup_meas.aemeasurable StronglyMeasurable.of_discrete.aestronglyMeasurable).symm
  change modifiedPoint hn A t x i = ∫ ω, F (tup ω) ∂μ
  rw [hchg, integral_fintype Integrable.of_finite,
    modifiedPoint_eq_expected_coordMedian_sum hn hA t]
  have hmeas_v : ∀ v : Fin 3 → Fin n, (μ.map tup).real {v} =
      resolventMatrix A t i (v 0) * resolventMatrix A t i (v 1) * resolventMatrix A t i (v 2) := by
    intro v
    rw [measureReal_def, Measure.map_apply htup_meas (MeasurableSet.singleton v)]
    have hpre : tup ⁻¹' {v} = ⋂ a ∈ (Finset.univ : Finset (Fin 3)), J a ⁻¹' {v a} := by
      ext ω; simp [tup, funext_iff]
    rw [hpre, hJIndep.measure_inter_preimage_eq_mul _ fun a _ ↦ MeasurableSet.singleton (v a)]
    simp_rw [Fin.prod_univ_three]
    change (μ {ω | J 0 ω = v 0} * μ {ω | J 1 ω = v 1} * μ {ω | J 2 ω = v 2}).toReal = _
    rw [hJLaw 0 (v 0), hJLaw 1 (v 1), hJLaw 2 (v 2),
      ← ENNReal.ofReal_mul (hG.nonneg i (v 0)),
      ← ENNReal.ofReal_mul (mul_nonneg (hG.nonneg i (v 0)) (hG.nonneg i (v 1))),
      ENNReal.toReal_ofReal (mul_nonneg (mul_nonneg (hG.nonneg i (v 0)) (hG.nonneg i (v 1)))
        (hG.nonneg i (v 2)))]
  simp_rw [hmeas_v]
  let e : Fin n × Fin n × Fin n ≃ (Fin 3 → Fin n) :=
    { toFun t := ![t.fst, t.snd.fst, t.snd.snd]
      invFun v := (v 0, v 1, v 2)
      left_inv t := by rfl
      right_inv v := by ext a; fin_cases a <;> rfl }
  rw [← e.sum_comp]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j₁ _ ↦ ?_
  rw [Fintype.sum_prod_type]
  rfl

/-! ### Corollary 6.1: Complex scalars -/

private lemma abs_re_add_abs_im_le (z : ℂ) : |z.re| + |z.im| ≤ Real.sqrt 2 * ‖z‖ := by
  have h1 : (|z.re| + |z.im|) ^ 2 ≤ 2 * (z.re ^ 2 + z.im ^ 2) := by
    have : |z.re| ^ 2 = z.re ^ 2 := sq_abs _
    have : |z.im| ^ 2 = z.im ^ 2 := sq_abs _
    nlinarith [sq_nonneg (|z.re| - |z.im|)]
  have h2 : z.re ^ 2 + z.im ^ 2 = ‖z‖ ^ 2 := by
    rw [sq, sq, ← Complex.normSq_apply, Complex.normSq_eq_norm_sq]
  have h3 : (|z.re| + |z.im|) ^ 2 ≤ (Real.sqrt 2 * ‖z‖) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num)]
    linarith
  exact le_of_sq_le_sq h3 (by positivity)

private lemma norm_le_abs_re_add_abs_im (z : ℂ) : ‖z‖ ≤ |z.re| + |z.im| := by
  have h1 : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, ← sq, ← sq]
  have h2 : z.re ^ 2 + z.im ^ 2 ≤ (|z.re| + |z.im|) ^ 2 := by
    nlinarith [sq_abs z.re, sq_abs z.im, abs_nonneg z.re, abs_nonneg z.im]
  exact le_of_sq_le_sq (by linarith) (add_nonneg (abs_nonneg _) (abs_nonneg _))

private lemma tsum_even_odd {f : ℕ → ℝ} (hf : Summable f) :
    ∑' k : ℕ, f k = ∑' m : ℕ, (f (2 * m) + f (2 * m + 1)) := by
  have he : Summable fun m : ℕ ↦ f (2 * m) := hf.comp_injective fun a b h ↦ by omega
  have ho : Summable fun m : ℕ ↦ f (2 * m + 1) := hf.comp_injective fun a b h ↦ by omega
  let e : ℕ × Bool ≃ ℕ :=
    { toFun pr := if pr.snd then 2 * pr.fst + 1 else 2 * pr.fst
      invFun k := (k / 2, k % 2 = 1)
      left_inv pr := by
        cases pr with
        | mk m b =>
            cases b
            · simp
            · simp; omega
      right_inv k := by by_cases h : k % 2 = 1 <;> (simp [h]; omega) }
  rw [← e.tsum_eq]
  have hse : Summable fun pr : ℕ × Bool ↦ f (e pr) := hf.comp_injective e.injective
  rw [hse.tsum_prod' (fun m ↦ hse.comp_injective (Prod.mk_right_injective m))]
  refine tsum_congr fun m ↦ ?_
  rw [tsum_fintype]
  simp [e, add_comm]

/-- The real-linear map `J : ℓ₁(ℂ) → ℓ₁(ℝ)` interleaving real and imaginary coordinates
(Corollary 6.1, `main.tex:601-605`). -/
noncomputable def complexToRealEllOne (x : ellOneComplex) : ellOneReal :=
  ⟨fun k ↦ if k % 2 = 0 then (x (k / 2)).re else (x (k / 2)).im, by
    change Memℓp _ 1
    rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (1 : ℝ≥0∞).toReal)]
    simp only [ENNReal.toReal_one, Real.rpow_one, Real.norm_eq_abs]
    have hx := (lp.memℓp x).summable (by norm_num : (0 : ℝ) < (1 : ℝ≥0∞).toReal)
    simp only [ENNReal.toReal_one, Real.rpow_one] at hx
    let e : ℕ × Bool ≃ ℕ :=
      { toFun pr := if pr.snd then 2 * pr.fst + 1 else 2 * pr.fst
        invFun k := (k / 2, k % 2 = 1)
        left_inv pr := by
          cases pr with
          | mk m b =>
              cases b
              · simp
              · simp; omega
        right_inv k := by by_cases h : k % 2 = 1 <;> (simp [h]; omega) }
    have hdom : Summable fun pr : ℕ × Bool ↦ ‖x pr.fst‖ :=
      (summable_prod_of_nonneg (fun _ ↦ norm_nonneg _)).2
        ⟨fun _ ↦ hasSum_fintype _ |>.summable, by simpa [tsum_fintype, two_mul] using hx.add hx⟩
    rw [← e.summable_iff]
    refine Summable.of_nonneg_of_le (f := fun pr : ℕ × Bool ↦ ‖x pr.fst‖)
      (fun _ ↦ abs_nonneg _) (fun pr ↦ ?_) hdom
    cases pr with
    | mk m b =>
        cases b
        · change |if (2 * m) % 2 = 0 then (x ((2 * m) / 2)).re else (x ((2 * m) / 2)).im| ≤ ‖x m‖
          simp only [Nat.mul_mod_right, ↓reduceIte, Nat.mul_div_right _ zero_lt_two,
            Complex.abs_re_le_norm]
        · change |if (2 * m + 1) % 2 = 0 then (x ((2 * m + 1) / 2)).re
            else (x ((2 * m + 1) / 2)).im| ≤ ‖x m‖
          simp only [show (2 * m + 1) % 2 ≠ 0 by omega, ↓reduceIte,
            show (2 * m + 1) / 2 = m by omega, Complex.abs_im_le_norm]⟩

/-- Inverse real-linear map `J⁻¹ : ℓ₁(ℝ) → ℓ₁(ℂ)` (`main.tex:608-609`). -/
noncomputable def realToComplexEllOne (y : ellOneReal) : ellOneComplex :=
  ⟨fun m ↦ ⟨y (2 * m), y (2 * m + 1)⟩, by
    change Memℓp _ 1
    rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (1 : ℝ≥0∞).toReal)]
    simp only [ENNReal.toReal_one, Real.rpow_one]
    have hy := (lp.memℓp y).summable (by norm_num : (0 : ℝ) < (1 : ℝ≥0∞).toReal)
    simp only [ENNReal.toReal_one, Real.rpow_one, Real.norm_eq_abs] at hy
    have he : Summable fun m : ℕ ↦ |y (2 * m)| := hy.comp_injective fun a b h ↦ by omega
    have ho : Summable fun m : ℕ ↦ |y (2 * m + 1)| := hy.comp_injective fun a b h ↦ by omega
    exact Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      (fun m ↦ norm_le_abs_re_add_abs_im _) (he.add ho)⟩

theorem complexToRealEllOne_sub (x y : ellOneComplex) :
    complexToRealEllOne (x - y) = complexToRealEllOne x - complexToRealEllOne y := by
  ext k
  change (if k % 2 = 0 then ((x - y) (k / 2)).re else ((x - y) (k / 2)).im) =
    (if k % 2 = 0 then (x (k / 2)).re else (x (k / 2)).im) -
      (if k % 2 = 0 then (y (k / 2)).re else (y (k / 2)).im)
  by_cases hk : k % 2 = 0 <;> simp [hk]

theorem complexToRealEllOne_realToComplexEllOne (y : ellOneReal) :
    complexToRealEllOne (realToComplexEllOne y) = y := by
  ext k
  by_cases hk : k % 2 = 0
  · simp [complexToRealEllOne, realToComplexEllOne, hk, show 2 * (k / 2) = k by omega]
  · simp [complexToRealEllOne, realToComplexEllOne, hk, show 2 * (k / 2) + 1 = k by omega]

theorem norm_complexToRealEllOne_bounds (x : ellOneComplex) :
    ‖x‖ ≤ ‖complexToRealEllOne x‖ ∧ ‖complexToRealEllOne x‖ ≤ Real.sqrt 2 * ‖x‖ := by
  rw [lp.norm_eq_tsum_rpow (by norm_num : (0 : ℝ) < (1 : ℝ≥0∞).toReal),
    lp.norm_eq_tsum_rpow (by norm_num : (0 : ℝ) < (1 : ℝ≥0∞).toReal)]
  simp only [ENNReal.toReal_one, div_one, Real.rpow_one, Real.norm_eq_abs]
  have hx := (lp.memℓp x).summable (by norm_num : (0 : ℝ) < (1 : ℝ≥0∞).toReal)
  have hj := (lp.memℓp (complexToRealEllOne x)).summable
    (by norm_num : (0 : ℝ) < (1 : ℝ≥0∞).toReal)
  simp only [ENNReal.toReal_one, Real.rpow_one, Real.norm_eq_abs] at hx hj
  rw [tsum_even_odd hj]
  have hpair : ∀ m : ℕ, |complexToRealEllOne x (2 * m)| + |complexToRealEllOne x (2 * m + 1)| =
      |(x m).re| + |(x m).im| := fun m ↦ by
    change |if (2 * m) % 2 = 0 then (x ((2 * m) / 2)).re else (x ((2 * m) / 2)).im| +
      |if (2 * m + 1) % 2 = 0 then (x ((2 * m + 1) / 2)).re
        else (x ((2 * m + 1) / 2)).im| = |(x m).re| + |(x m).im|
    simp only [Nat.mul_mod_right, ↓reduceIte, Nat.mul_div_right _ zero_lt_two,
      show (2 * m + 1) % 2 ≠ 0 by omega, show (2 * m + 1) / 2 = m by omega]
  simp_rw [hpair]
  have hp_sum : Summable fun m : ℕ ↦ |(x m).re| + |(x m).im| :=
    Summable.of_nonneg_of_le (fun m ↦ add_nonneg (abs_nonneg _) (abs_nonneg _))
      (fun m ↦ abs_re_add_abs_im_le (x m)) (hx.mul_left _)
  refine ⟨hx.tsum_le_tsum (fun m ↦ norm_le_abs_re_add_abs_im (x m)) hp_sum, ?_⟩
  rw [← tsum_mul_left]
  exact hp_sum.tsum_le_tsum (fun m ↦ abs_re_add_abs_im_le (x m)) (hx.mul_left _)

/-- Complex `ℓ₁(ℂ)` has metric Markov cotype two with constant `12 √42` (Corollary 6.1,
`main.tex:596-612`). -/
theorem ellOneComplex_hasMetricMarkovCotypeTwo :
    HasMetricMarkovCotypeTwo ellOneComplex (12 * Real.sqrt 42) := by
  refine ⟨by positivity, fun n t hn ht π A hπ hA hrev x ↦ ?_⟩
  obtain ⟨yR, hyR⟩ := ellOneReal_hasMetricMarkovCotypeTwo.right n t hn ht π A hπ hA hrev
    (fun i ↦ complexToRealEllOne (x i))
  refine ⟨fun i ↦ realToComplexEllOne (yR i), ?_⟩
  have h1 : ∀ i, dist (x i) (realToComplexEllOne (yR i)) ^ 2 ≤
      dist (complexToRealEllOne (x i)) (yR i) ^ 2 := fun i ↦ by
    rw [dist_eq_norm, dist_eq_norm]
    have h := pow_le_pow_left₀ (norm_nonneg _)
      (norm_complexToRealEllOne_bounds (x i - realToComplexEllOne (yR i))).left 2
    simpa [complexToRealEllOne_sub, complexToRealEllOne_realToComplexEllOne] using h
  have h2 : ∀ i j, dist (realToComplexEllOne (yR i)) (realToComplexEllOne (yR j)) ^ 2 ≤
      dist (yR i) (yR j) ^ 2 := fun i j ↦ by
    rw [dist_eq_norm, dist_eq_norm]
    have hb := (norm_complexToRealEllOne_bounds
      (realToComplexEllOne (yR i) - realToComplexEllOne (yR j))).left
    have h := pow_le_pow_left₀ (norm_nonneg _) hb 2
    simpa [complexToRealEllOne_sub, complexToRealEllOne_realToComplexEllOne] using h
  have h3 : ∀ i j, dist (complexToRealEllOne (x i)) (complexToRealEllOne (x j)) ^ 2 ≤
      2 * dist (x i) (x j) ^ 2 := fun i j ↦ by
    rw [dist_eq_norm, dist_eq_norm, ← complexToRealEllOne_sub]
    have hb := pow_le_pow_left₀ (norm_nonneg _)
      (norm_complexToRealEllOne_bounds (x i - x j)).right 2
    rwa [mul_pow, Real.sq_sqrt (by norm_num)] at hb
  have hl1 : ∑ i, π i * dist (x i) (realToComplexEllOne (yR i)) ^ 2 ≤
      ∑ i, π i * dist (complexToRealEllOne (x i)) (yR i) ^ 2 :=
    Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (h1 i) (hπ.nonneg i)
  have hl2 : ∑ i, ∑ j, π i * A i j *
      dist (realToComplexEllOne (yR i)) (realToComplexEllOne (yR j)) ^ 2 ≤
      ∑ i, ∑ j, π i * A i j * dist (yR i) (yR j) ^ 2 :=
    Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
      mul_le_mul_of_nonneg_left (h2 i j) (mul_nonneg (hπ.nonneg i) (hA.nonneg i j))
  have hr : ∑ i, ∑ j, π i * ((1 / (t : ℝ)) * ∑ s ∈ Finset.Icc 1 t, (A ^ s) i j) *
      dist (complexToRealEllOne (x i)) (complexToRealEllOne (x j)) ^ 2 ≤
      2 * ∑ i, ∑ j, π i * ((1 / (t : ℝ)) * ∑ s ∈ Finset.Icc 1 t, (A ^ s) i j) *
        dist (x i) (x j) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have hw : 0 ≤ π i * ((1 / (t : ℝ)) * ∑ s ∈ Finset.Icc 1 t, (A ^ s) i j) :=
      mul_nonneg (hπ.nonneg i) (mul_nonneg (by positivity)
        (Finset.sum_nonneg fun s _ ↦ (hA.pow s).nonneg i j))
    nlinarith [h3 i j]
  have hsq1 : (12 * Real.sqrt 21) ^ 2 = 3024 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have hsq2 : (12 * Real.sqrt 42) ^ 2 = 6048 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  rw [hsq1] at hyR
  rw [hsq2]
  have ht_nn : (0 : ℝ) ≤ (t : ℝ) := Nat.cast_nonneg t
  nlinarith

/-- **Corollary 6.1** (`main.tex:596-599`): For complex scalars, `N₂(ℓ₁(ℂ)) ≤ 12 √42`. -/
theorem metricMarkovCotypeTwoConst_ellOneComplex_le :
    metricMarkovCotypeTwoConst ellOneComplex ≤ ENNReal.ofReal (12 * Real.sqrt 42) :=
  metricMarkovCotypeTwoConst_le ellOneComplex_hasMetricMarkovCotypeTwo

/-! ### Non-vacuity and non-collapse witnesses -/

/-- Non-degenerate two-point reversible Markov chain witness confirming joint satisfiability of
`IsProbVec`, `IsStochasticMatrix`, and `IsReversible`. -/
theorem exists_nondegenerate_reversible_chain :
    ∃ (π : Fin 2 → ℝ) (A : Matrix (Fin 2) (Fin 2) ℝ),
      IsProbVec π ∧ IsStochasticMatrix A ∧ IsReversible π A ∧ A ≠ 1 := by
  let π : Fin 2 → ℝ := fun _ ↦ 1 / 2
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then 0 else 1
  refine ⟨π, A, ?_, ?_, ?_, ?_⟩
  · exact ⟨fun _ ↦ by norm_num, by simp [π]⟩
  · refine ⟨fun i j ↦ by by_cases h : i = j <;> simp [A, h], fun i ↦ ?_⟩
    fin_cases i <;> simp [A, Fin.sum_univ_two]
  · intro i j
    fin_cases i <;> fin_cases j <;> dsimp [π, A]
  · intro h
    have h01 := congrFun (congrFun h 0) 1
    simp [A] at h01

/-- Non-collapse lower bound `1 / √5 ≤ N₂(ℓ₁)` tested on the two-state periodic swap chain. -/
theorem one_div_sqrt_five_le_metricMarkovCotypeTwoConst_ellOneReal :
    ENNReal.ofReal (1 / Real.sqrt 5) ≤ metricMarkovCotypeTwoConst ellOneReal := by
  refine le_metricMarkovCotypeTwoConst fun C hC ↦ ENNReal.ofReal_le_ofReal ?_
  let π : Fin 2 → ℝ := fun _ ↦ 1 / 2
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then 0 else 1
  let e₀ : ellOneReal := lp.single 1 (0 : ℕ) (1 : ℝ)
  let x : Fin 2 → ellOneReal := fun i ↦ if i = 0 then 0 else e₀
  have hπ : IsProbVec π := ⟨fun _ ↦ by norm_num, by simp [π]⟩
  have hA : IsStochasticMatrix A :=
    ⟨fun i j ↦ by by_cases h : i = j <;> simp [A, h],
      fun i ↦ by fin_cases i <;> simp [A, Fin.sum_univ_two]⟩
  have hrev : IsReversible π A := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> dsimp [π, A]
  obtain ⟨y, hy⟩ := hC.right 2 1 (by norm_num) le_rfl π A hπ hA hrev x
  simp only [Fin.sum_univ_two, Nat.cast_one, one_div_one, Finset.Icc_self, Finset.sum_singleton,
    pow_one, one_mul, π, A, Matrix.of_apply, ↓reduceIte, Fin.isValue,
    Fin.reduceEq, zero_mul, add_zero, zero_add, mul_zero, dist_self] at hy
  have hd01 : dist (x 0) (x 1) = 1 := by
    simp [x, e₀, dist_zero_left, lp.norm_single]
  have hd10 : dist (x 1) (x 0) = 1 := by rw [dist_comm, hd01]
  have htri : 1 ≤ dist (x 0) (y 0) + dist (y 0) (y 1) + dist (y 1) (x 1) := by
    calc (1 : ℝ) = dist (x 0) (x 1) := hd01.symm
      _ ≤ dist (x 0) (y 1) + dist (y 1) (x 1) := dist_triangle _ _ _
      _ ≤ dist (x 0) (y 0) + dist (y 0) (y 1) + dist (y 1) (x 1) := by
          linarith [dist_triangle (x 0) (y 0) (y 1)]
  rw [hd01, hd10, dist_comm (y 1) (y 0), dist_comm (x 1) (y 1)] at hy
  have hsq : 1 / 5 ≤ C ^ 2 := by
    set a := dist (x 0) (y 0)
    set b := dist (y 0) (y 1)
    set c := dist (y 1) (x 1)
    have hcs : (a + b + c) ^ 2 ≤ 5 * (1 / 2 * a ^ 2 + 1 / 2 * c ^ 2 + b ^ 2) := by
      nlinarith [sq_nonneg (a - c), sq_nonneg (a - 2 * b), sq_nonneg (c - 2 * b)]
    have h1 : (1 : ℝ) ≤ (a + b + c) ^ 2 := by nlinarith
    have hy' : 1 / 2 * a ^ 2 + 1 / 2 * c ^ 2 + b ^ 2 ≤ C ^ 2 := by
      norm_num at hy
      linarith
    linarith
  have hlb_sq : (1 / Real.sqrt 5) ^ 2 ≤ C ^ 2 := by
    rwa [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
  exact le_of_sq_le_sq hlb_sq hC.left.le

end

end Papers.openai_math_332_metric_markov_cotype
