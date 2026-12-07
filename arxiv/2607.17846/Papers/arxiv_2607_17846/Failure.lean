module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Liviu-Gabriel Marcoci, "Structural
   Properties of the Köthe Dual of the Matricial Bloch Space", arXiv:2607.17846 (v1),
   https://arxiv.org/abs/2607.17846. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_17846.Preliminaries

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.Schmidt

/-!
# Failure of Diagonal Descriptions of $\mathcal{B}(D, \ell_2)^K$

This module formalizes Section 3 ("Failure of diagonal descriptions") and Theorem A of
Liviu-Gabriel Marcoci's paper *"Structural Properties of the Köthe Dual of the Matricial Bloch
Space"*.

## Main declarations

* `Papers.«arxiv-2607.17846».warmupA`, `Papers.«arxiv-2607.17846».warmupB`,
  `Papers.«arxiv-2607.17846».mInf_not_subset_kotheDual_matricialBloch`: warmup counterexample
  (`prop:warmup`), showing $\mathcal{M}_\infty(2, 1) \not\subset \mathcal{B}(D, \ell_2)^K$ (under
  both dyadic block conventions) via $a_0^{\,l} = 1/l$ paired against the identity matrix $I$.
* `Papers.«arxiv-2607.17846».dichotomyA1`, `Papers.«arxiv-2607.17846».dichotomyA2`,
  `Papers.«arxiv-2607.17846».dichotomyB`,
  `Papers.«arxiv-2607.17846».dichotomy_part_i`, `Papers.«arxiv-2607.17846».dichotomy_part_ii`,
  `Papers.«arxiv-2607.17846».dichotomy_part_iii`, `Papers.«arxiv-2607.17846».placement_dichotomy`:
  placement dichotomy (`thm:dichotomy`) for the matrices $A^{(1)}$ carrying $1/k$ at
  $(k, 2k)$ and $A^{(2)}$ carrying $1/k$ at $(1, 1+k)$.
* `Papers.«arxiv-2607.17846».IsDiagPermInvariant`,
  `Papers.«arxiv-2607.17846».no_diagonal_description`,
  `Papers.«arxiv-2607.17846».ms1_not_subset_kotheDual_matricialBloch`: impossibility of
  permutation-invariant diagonal descriptions (`cor:impossible`, `thmA`) cutting out
  $\mathcal{B}(D, \ell_2)^K$.
* `Papers.«arxiv-2607.17846».diagSchattenENorm`,
  `Papers.«arxiv-2607.17846».not_mSchatten_subset_kotheDual_matricialBloch`: failure across all
  Schatten norms $S_p$, $0 < p \le \infty$, on the diagonals (`rem:schatten`).
* `Papers.«arxiv-2607.17846».littleBlochA`, `Papers.«arxiv-2607.17846».littleBlochB`,
  `Papers.«arxiv-2607.17846».littleBlochA2`,
  `Papers.«arxiv-2607.17846».ms1_not_subset_kotheDual_littleMatricialBloch`,
  `Papers.«arxiv-2607.17846».littleBloch_dichotomy`: transfer of the placement dichotomy to the
  little matricial Bloch space $\mathcal{B}_{0,c}(D, \ell_2)$ (`rem:littlebloch`).
-/

public section

namespace Papers.arxiv_2607_17846

open Complex Filter MeasureTheory Metric Set Topology
open scoped BigOperators ComplexConjugate ENNReal InnerProductSpace NNReal Real

/-! ### Shared harmonic-divergence and supremum estimates -/

section Helpers

lemma harmonic_tsum_enorm_eq_top :
    (∑' k : ℕ+, ‖((k : ℂ)⁻¹)‖ₑ) = ⊤ := by
  by_contra hne
  have hne' : (∑' k : ℕ+, ((‖((k : ℂ)⁻¹)‖₊ : ℝ≥0) : ℝ≥0∞)) ≠ ⊤ := fun h ↦ hne (by
    simpa [eNorm_eq_nnNorm] using h)
  rw [ENNReal.tsum_coe_ne_top_iff_summable, ← NNReal.summable_coe] at hne'
  have hnat : Summable fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1) := by
    have hinj : Function.Injective (fun n : ℕ ↦ (⟨n + 1, Nat.succ_pos n⟩ : ℕ+)) :=
      fun a b h ↦ by have h1 := congrArg (fun z : ℕ+ ↦ (z : ℕ)) h; dsimp at h1; omega
    refine (hne'.comp_injective hinj).congr fun n ↦ ?_
    change ‖((((n + 1 : ℕ) : ℂ)⁻¹))‖ = 1 / ((n : ℝ) + 1)
    rw [norm_inv, Complex.norm_natCast, one_div]; push_cast; rfl
  apply Real.not_summable_one_div_natCast
  rw [← summable_nat_add_iff 1]
  exact hnat.congr fun n ↦ by simp [Nat.cast_add, Nat.cast_one]

private lemma nat_le_two_pow_pred {k : ℕ} (hk : 1 ≤ k) : k ≤ 2 ^ (k - 1) := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
    calc m + 1 ≤ 2 * m := by omega
      _ ≤ 2 * 2 ^ (m - 1) := Nat.mul_le_mul_left 2 ih
      _ = 2 ^ ((m - 1) + 1) := by rw [pow_succ']
      _ = 2 ^ ((m + 1) - 1) := by congr 1; omega

/-- Uniform bound $(1 - r^2) k r^{k - 1} \le 2$ for $0 \le r < 1$ and $k \ge 1$. -/
lemma one_sub_sq_mul_nat_mul_pow_le_two {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) {k : ℕ} (hk : 1 ≤ k) :
    (1 - r ^ 2) * (k : ℝ) * r ^ (k - 1) ≤ 2 := by
  by_cases hr_half : r ≤ 1 / 2
  · have hpow : (k : ℝ) * r ^ (k - 1) ≤ 1 := by
      have h1 : r ^ (k - 1) ≤ (1 / 2 : ℝ) ^ (k - 1) := pow_le_pow_left₀ hr0 hr_half (k - 1)
      have h2 : (k : ℝ) ≤ (2 : ℝ) ^ (k - 1) := by exact_mod_cast nat_le_two_pow_pred hk
      calc (k : ℝ) * r ^ (k - 1) ≤ (2 : ℝ) ^ (k - 1) * (1 / 2 : ℝ) ^ (k - 1) :=
            mul_le_mul h2 h1 (by positivity) (by positivity)
        _ = ((2 : ℝ) * (1 / 2 : ℝ)) ^ (k - 1) := (mul_pow _ _ _).symm
        _ = 1 := by norm_num
    have h1r : 1 - r ^ 2 ≤ 1 := by nlinarith [sq_nonneg r]
    calc (1 - r ^ 2) * (k : ℝ) * r ^ (k - 1) = (1 - r ^ 2) * ((k : ℝ) * r ^ (k - 1)) := by ring
      _ ≤ 1 * 1 := mul_le_mul h1r hpow (by positivity) (by norm_num)
      _ ≤ 2 := by norm_num
  · have hr_gt : 1 / 2 < r := lt_of_not_ge hr_half
    have hr_pos : 0 < r := by linarith
    set t : ℝ := -Real.log r
    have ht_ge : 1 - r ≤ t := by linarith [Real.log_le_sub_one_of_pos hr_pos]
    have hexp_bound : (k : ℝ) * t ≤ Real.exp ((k : ℝ) * t) / Real.exp 1 := by
      have h1 : (k : ℝ) * t ≤ Real.exp ((k : ℝ) * t - 1) := by
        linarith [Real.add_one_le_exp ((k : ℝ) * t - 1)]
      rwa [Real.exp_sub] at h1
    have hexp_kt : Real.exp ((k : ℝ) * t) = (r ^ k)⁻¹ := by
      dsimp [t]; rw [mul_neg, Real.exp_neg, ← Real.rpow_natCast, Real.rpow_def_of_pos hr_pos]
      rw [mul_comm]
    have hkt_rk : (k : ℝ) * r ^ k * t ≤ (Real.exp 1)⁻¹ := by
      have hrk_pos : 0 < r ^ k := pow_pos hr_pos k
      calc (k : ℝ) * r ^ k * t = r ^ k * ((k : ℝ) * t) := by ring
        _ ≤ r ^ k * (Real.exp ((k : ℝ) * t) / Real.exp 1) :=
            mul_le_mul_of_nonneg_left hexp_bound hrk_pos.le
        _ = (Real.exp 1)⁻¹ := by rw [hexp_kt]; field_simp [hrk_pos.ne']
    have h1r_kt : (1 - r) * (k : ℝ) * r ^ k ≤ (Real.exp 1)⁻¹ := by
      have : 0 ≤ (k : ℝ) * r ^ k := by positivity
      calc (1 - r) * (k : ℝ) * r ^ k ≤ t * (k : ℝ) * r ^ k := by nlinarith [ht_ge]
        _ = (k : ℝ) * r ^ k * t := by ring
        _ ≤ (Real.exp 1)⁻¹ := hkt_rk
    have hrk_eq : r ^ k = r * r ^ (k - 1) := by
      conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ']
    have hfac_e : (1 + r) / r < 3 := by rw [div_lt_iff₀ hr_pos]; linarith
    have he2 : (3 : ℝ) / Real.exp 1 ≤ 2 := by
      have hgt : (2.7 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
      rw [div_le_iff₀ (Real.exp_pos 1)]; linarith
    calc (1 - r ^ 2) * (k : ℝ) * r ^ (k - 1)
        = ((1 + r) / r) * ((1 - r) * (k : ℝ) * r ^ k) := by
          rw [hrk_eq]; field_simp [hr_pos.ne']; ring
      _ ≤ 3 * (Real.exp 1)⁻¹ := mul_le_mul hfac_e.le h1r_kt (by positivity) (by norm_num)
      _ = 3 / Real.exp 1 := by rw [div_eq_mul_inv]
      _ ≤ 2 := he2

/-- Operator-norm bound for matrices supported only on entries `(j, 2 * j)` for `j : ℕ+`. -/
lemma opENorm_doubleIdx_le {A : UpperTriMatrix} (c : ℕ+ → ℂ)
    (hA : ∀ j m : ℕ+, A j m = if m = 2 * j then c j else 0)
    {C : ℝ} (hC : 0 ≤ C) (hc : ∀ j : ℕ+, ‖c j‖ ≤ C) :
    opENorm A ≤ ENNReal.ofReal C := by
  have hinj : Function.Injective (fun j : ℕ+ ↦ 2 * j) := fun a b h ↦ by
    apply PNat.coe_inj.mp
    have hcoe := congrArg (fun z : ℕ+ ↦ (z : ℕ)) h
    have h2 : ((2 : ℕ+) : ℕ) = 2 := rfl
    rw [PNat.mul_coe, PNat.mul_coe, h2] at hcoe; omega
  have hx_sum (x : ell2) : Summable fun m : ℕ+ ↦ ‖x m‖ ^ 2 := by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
      (lp.memℓp x).summable (by simp : 0 < (2 : ℝ≥0∞).toReal)
  have hmem (x : ell2) : Memℓp (fun j : ℕ+ ↦ c j * x (2 * j)) 2 := by
    refine memℓp_gen ?_
    simp only [ENNReal.toReal_ofNat, Real.rpow_two]
    exact (((hx_sum x).comp_injective hinj).mul_left (C ^ 2)).of_nonneg_of_le
      (fun _ ↦ by positivity) fun j ↦ by
        rw [Function.comp_apply, norm_mul, mul_pow]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hc j) 2) (sq_nonneg _)
  let Tlin : ell2 →ₗ[ℂ] ell2 :=
    { toFun x := ⟨fun j ↦ c j * x (2 * j), hmem x⟩
      map_add' x y := by
        ext j
        rw [lp.coeFn_add (⟨fun j ↦ c j * x (2 * j), hmem x⟩)
          (⟨fun j ↦ c j * y (2 * j), hmem y⟩), Pi.add_apply]
        change c j * (x + y) (2 * j) = c j * x (2 * j) + c j * y (2 * j)
        rw [lp.coeFn_add, Pi.add_apply, mul_add]
      map_smul' r x := by
        ext j
        rw [lp.coeFn_smul ((RingHom.id ℂ) r) (⟨fun j ↦ c j * x (2 * j), hmem x⟩),
          Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        change c j * (r • x) (2 * j) = r * (c j * x (2 * j))
        rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]; ring }
  have hbd : ∀ x : ell2, ‖Tlin x‖ ≤ C * ‖x‖ := fun x ↦ by
    have hsq : ‖Tlin x‖ ^ 2 ≤ (C * ‖x‖) ^ 2 := by
      have hL := lp.norm_rpow_eq_tsum (p := 2) (by norm_num) (Tlin x)
      have hR := lp.norm_rpow_eq_tsum (p := 2) (by norm_num) x
      simp only [ENNReal.toReal_ofNat, Real.rpow_two] at hL hR
      rw [hL, mul_pow, hR, ← tsum_mul_left]
      have hx := hx_sum x; have hxc := hx.comp_injective hinj
      have h1 : (∑' j : ℕ+, ‖(Tlin x) j‖ ^ 2) ≤ ∑' j : ℕ+, C ^ 2 * ‖x (2 * j)‖ ^ 2 := by
        refine Summable.tsum_le_tsum (fun j ↦ ?_) ?_ (hxc.mul_left _)
        · change ‖c j * x (2 * j)‖ ^ 2 ≤ C ^ 2 * ‖x (2 * j)‖ ^ 2
          rw [norm_mul, mul_pow]
          exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hc j) 2)
            (sq_nonneg _)
        · exact (hxc.mul_left (C ^ 2)).of_nonneg_of_le (fun _ ↦ by positivity) fun j ↦ by
            change ‖c j * x (2 * j)‖ ^ 2 ≤ C ^ 2 * ‖x (2 * j)‖ ^ 2
            rw [norm_mul, mul_pow]
            exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hc j) 2)
              (sq_nonneg _)
      have h2 : (∑' j : ℕ+, C ^ 2 * ‖x (2 * j)‖ ^ 2) ≤ ∑' m : ℕ+, C ^ 2 * ‖x m‖ ^ 2 := by
        rw [tsum_mul_left, tsum_mul_left]
        exact mul_le_mul_of_nonneg_left
          (tsum_comp_le_tsum_of_inj hx (fun _ ↦ sq_nonneg _) hinj) (sq_nonneg C)
      exact h1.trans h2
    exact le_of_sq_le_sq hsq (mul_nonneg hC (norm_nonneg _))
  let M : ell2 →L[ℂ] ell2 := Tlin.mkContinuous C hbd
  have hM : RepresentsOp A M := fun j m ↦ by
    rw [opEntry_eq_apply]; change c j * (ell2Basis m) (2 * j) = A j m
    rw [ell2Basis_apply, hA j m]
    by_cases hm : m = 2 * j
    · rw [ite_eq_left hm, ite_eq_left hm.symm, mul_one]
    · rw [ite_eq_right hm, ite_eq_right (Ne.symm hm), mul_zero]
  rw [opENorm_eq_enorm_of_representsOp hM, ← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal (LinearMap.mkContinuous_norm_le _ hC _)

/-- Exact `diagEntry` identity for matrices supported on `(j, 2 * j)` with value `c j`. -/
lemma diagEntry_doubleIdx {A : UpperTriMatrix} (c : ℕ+ → ℂ)
    (hA : ∀ j m : ℕ+, A j m = if m = 2 * j then c j else 0) (k : ℕ) (l : ℕ+) :
    diagEntry A k l = if (l : ℕ) = k then c l else 0 := by
  rw [diagEntry_def, hA l (shiftIndex l k)]
  have h2 : ((2 : ℕ+) : ℕ) = 2 := rfl
  by_cases hlk : (l : ℕ) = k
  · have hm : shiftIndex l k = 2 * l :=
      PNat.coe_inj.mp (by rw [shiftIndex_coe, PNat.mul_coe, h2, hlk]; omega)
    rw [ite_eq_left hm, ite_eq_left hlk]
  · have hm : shiftIndex l k ≠ 2 * l := fun h ↦ hlk (by
      have hcoe := congrArg (fun z : ℕ+ ↦ (z : ℕ)) h
      rw [shiftIndex_coe, PNat.mul_coe, h2] at hcoe; omega)
    rw [ite_eq_right hm, ite_eq_right hlk]

/-- Cauchy–Schwarz inequality in $\mathbb{R}_{\ge 0}^\infty$ on any `Finset`. -/
lemma ennreal_cauchy_schwarz {ι : Type*} (s : Finset ι) (a b : ι → ℝ≥0∞) :
    ∑ i ∈ s, a i * b i ≤
      (∑ i ∈ s, a i ^ 2) ^ (1 / 2 : ℝ) * (∑ i ∈ s, b i ^ 2) ^ (1 / 2 : ℝ) := by
  by_cases ha0 : (∑ i ∈ s, a i ^ 2) ^ (1 / 2 : ℝ) = 0
  · have hzero : ∀ i ∈ s, a i = 0 := fun i hi ↦ by
      have h1 : (a i ^ 2) ^ (1 / 2 : ℝ) ≤ (∑ j ∈ s, a j ^ 2) ^ (1 / 2 : ℝ) :=
        ENNReal.rpow_le_rpow
          (Finset.single_le_sum (f := fun j ↦ a j ^ 2) (fun _ _ ↦ zero_le) hi) (by norm_num)
      rw [ha0, nonpos_iff_eq_zero, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul] at h1
      simpa using h1
    have hsum : ∑ i ∈ s, a i * b i = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by rw [hzero i hi, zero_mul]
    rw [hsum]; exact zero_le
  by_cases hb0 : (∑ i ∈ s, b i ^ 2) ^ (1 / 2 : ℝ) = 0
  · have hzero : ∀ i ∈ s, b i = 0 := fun i hi ↦ by
      have h1 : (b i ^ 2) ^ (1 / 2 : ℝ) ≤ (∑ j ∈ s, b j ^ 2) ^ (1 / 2 : ℝ) :=
        ENNReal.rpow_le_rpow
          (Finset.single_le_sum (f := fun j ↦ b j ^ 2) (fun _ _ ↦ zero_le) hi) (by norm_num)
      rw [hb0, nonpos_iff_eq_zero, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul] at h1
      simpa using h1
    have hsum : ∑ i ∈ s, a i * b i = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by rw [hzero i hi, mul_zero]
    rw [hsum]; exact zero_le
  by_cases ha : ∃ i ∈ s, a i = ⊤
  · obtain ⟨i, hi, hai⟩ := ha
    have htop : (∑ j ∈ s, a j ^ 2) ^ (1 / 2 : ℝ) = ⊤ := by
      have h1 : a i ^ 2 ≤ ∑ j ∈ s, a j ^ 2 :=
        Finset.single_le_sum (f := fun j ↦ a j ^ 2) (fun _ _ ↦ zero_le) hi
      rw [hai, ENNReal.top_pow two_ne_zero, top_le_iff] at h1
      rw [h1, ENNReal.top_rpow_of_pos (by norm_num)]
    rw [htop, ENNReal.top_mul hb0]; exact le_top
  by_cases hb : ∃ i ∈ s, b i = ⊤
  · obtain ⟨i, hi, hbi⟩ := hb
    have htop : (∑ j ∈ s, b j ^ 2) ^ (1 / 2 : ℝ) = ⊤ := by
      have h1 : b i ^ 2 ≤ ∑ j ∈ s, b j ^ 2 :=
        Finset.single_le_sum (f := fun j ↦ b j ^ 2) (fun _ _ ↦ zero_le) hi
      rw [hbi, ENNReal.top_pow two_ne_zero, top_le_iff] at h1
      rw [h1, ENNReal.top_rpow_of_pos (by norm_num)]
    rw [htop, ENNReal.mul_top ha0]; exact le_top
  push Not at ha hb
  have ha' : ∀ i ∈ s, ENNReal.ofReal (a i).toReal = a i :=
    fun i hi ↦ ENNReal.ofReal_toReal (ha i hi)
  have hb' : ∀ i ∈ s, ENNReal.ofReal (b i).toReal = b i :=
    fun i hi ↦ ENNReal.ofReal_toReal (hb i hi)
  have hreal := Real.sum_mul_le_sqrt_mul_sqrt s (fun i ↦ (a i).toReal) (fun i ↦ (b i).toReal)
  have hL : ∑ i ∈ s, a i * b i = ENNReal.ofReal (∑ i ∈ s, (a i).toReal * (b i).toReal) := by
    rw [ENNReal.ofReal_sum_of_nonneg fun _ _ ↦
      mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ha' i hi, hb' i hi]
  have hRa : (∑ i ∈ s, a i ^ 2) ^ (1 / 2 : ℝ) =
      ENNReal.ofReal (Real.sqrt (∑ i ∈ s, (a i).toReal ^ 2)) := by
    rw [Real.sqrt_eq_rpow,
      ← ENNReal.ofReal_rpow_of_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (by norm_num),
      ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ sq_nonneg _]
    congr 1; refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [ENNReal.ofReal_pow ENNReal.toReal_nonneg, ha' i hi]
  have hRb : (∑ i ∈ s, b i ^ 2) ^ (1 / 2 : ℝ) =
      ENNReal.ofReal (Real.sqrt (∑ i ∈ s, (b i).toReal ^ 2)) := by
    rw [Real.sqrt_eq_rpow,
      ← ENNReal.ofReal_rpow_of_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (by norm_num),
      ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ sq_nonneg _]
    congr 1; refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [ENNReal.ofReal_pow ENNReal.toReal_nonneg, hb' i hi]
  rw [hL, hRa, hRb, ← ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
  exact ENNReal.ofReal_le_ofReal hreal

private lemma representsOp_diagMat_ell2Basis {A : UpperTriMatrix} {k : ℕ}
    {M : ell2 →L[ℂ] ell2} (hM : RepresentsOp (diagMat A k) M) (m : ℕ+) :
    M (ell2Basis m) =
      if h : k < (m : ℕ) then diagEntry A k (pnatSub m h) • ell2Basis (pnatSub m h) else 0 := by
  apply lp.ext; funext j
  rw [← opEntry_eq_apply, hM j m, diagMat_apply]
  by_cases hk : k < (m : ℕ)
  · rw [dite_eq_left hk, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, ell2Basis_apply]
    by_cases hm : (m : ℕ) = (j : ℕ) + k
    · have hj : j = pnatSub m hk := PNat.coe_inj.mp (by rw [pnatSub_coe]; omega)
      have hm' : m = shiftIndex j k := PNat.coe_inj.mp (by rw [shiftIndex_coe]; omega)
      rw [ite_eq_left hm', ite_eq_left hj, mul_one, ← hj, hm', diagEntry_def]
    · have hj : j ≠ pnatSub m hk := fun heq ↦ hm (by
        have := congrArg (fun z : ℕ+ ↦ (z : ℕ)) heq; rw [pnatSub_coe] at this; omega)
      have hm' : m ≠ shiftIndex j k := fun heq ↦ hm (by
        have := congrArg (fun z : ℕ+ ↦ (z : ℕ)) heq; rw [shiftIndex_coe] at this; omega)
      rw [ite_eq_right hm', ite_eq_right hj, mul_zero]
  · rw [dite_eq_right hk, lp.coeFn_zero, Pi.zero_apply]
    have hm' : m ≠ shiftIndex j k := fun heq ↦ hk (by
      have := congrArg (fun z : ℕ+ ↦ (z : ℕ)) heq
      rw [shiftIndex_coe] at this; have := j.pos; omega)
    rw [ite_eq_right hm']

/-- Exact `diagMat` compactness for any matrix with eventually-zero `k`-th diagonal. -/
lemma exists_compact_diagMat_of_diagEntry_eq_zero {A : UpperTriMatrix} (k : ℕ)
    (hfin : ∃ N : ℕ, ∀ l : ℕ+, N ≤ (l : ℕ) → diagEntry A k l = 0) :
    ∃ M : ell2 →L[ℂ] ell2, RepresentsOp (diagMat A k) M ∧ IsCompactOperator M := by
  obtain ⟨N, hN⟩ := hfin
  let pmax : ℕ → ℕ+ := fun m ↦ ⟨max 1 m, by positivity⟩
  have hbdd : BddAbove (Set.range fun l : ℕ+ ↦ ‖diagEntry A k l‖) := by
    refine ⟨∑ l ∈ Finset.range (N + 1), ‖diagEntry A k (pmax l)‖, ?_⟩
    rintro _ ⟨l, rfl⟩
    dsimp only
    by_cases hl : N ≤ (l : ℕ)
    · rw [hN l hl, norm_zero]
      exact Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
    · have hmem : (l : ℕ) ∈ Finset.range (N + 1) := Finset.mem_range.mpr (by omega)
      have hl1 : max 1 (l : ℕ) = (l : ℕ) := max_eq_right l.pos
      have hsub : l = pmax (l : ℕ) := PNat.coe_inj.mp hl1.symm
      rw [hsub]
      exact Finset.single_le_sum (f := fun m ↦ ‖diagEntry A k (pmax m)‖)
        (fun _ _ ↦ norm_nonneg _) hmem
  obtain ⟨M, hM⟩ := (representsOp_diagMat_iff A k).mpr hbdd
  refine ⟨M, hM, ?_⟩
  rw [isCompactOperator_representsOp_diagMat_iff hM, Metric.tendsto_nhds]
  intro ε hε
  refine eventually_cofinite.mpr ((Set.finite_lt_nat N).preimage (Set.injOn_of_injective
    PNat.coe_injective) |>.subset fun l hl ↦ ?_)
  simp only [Set.mem_ofPred_eq, Set.mem_preimage, Real.dist_eq, sub_zero] at hl ⊢
  by_contra! hle
  rw [hN l hle, norm_zero, abs_zero] at hl
  exact hl hε

end Helpers

/-! ### Warmup counterexample (`prop:warmup`): $\mathcal{M}_\infty(2, 1) \not\subset$ Köthe dual -/

section Warmup

/-- Main-diagonal counterexample $A$ with $a_0^{\,l} = 1/l$ ($l \ge 1$). -/
@[expose] noncomputable def warmupA : UpperTriMatrix where
  toFun j m := if j = m then ((j : ℂ)⁻¹) else 0
  upper_tri' := fun _ _ h ↦ ite_eq_right (ne_of_gt h)

@[simp, grind =]
lemma warmupA_apply (j m : ℕ+) : warmupA j m = if j = m then ((j : ℂ)⁻¹) else 0 := rfl

lemma diagEntry_warmupA (k : ℕ) (l : ℕ+) :
    diagEntry warmupA k l = if k = 0 then ((l : ℂ)⁻¹) else 0 := by
  rw [diagEntry_def, warmupA_apply]
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have hEq : l = shiftIndex l 0 := PNat.coe_inj.mp (by rw [shiftIndex_coe]; omega)
    rw [← hEq]; simp
  · have hne : l ≠ shiftIndex l k := fun h ↦ by
      have := congrArg (fun z : ℕ+ ↦ (z : ℕ)) h
      rw [shiftIndex_coe] at this; omega
    simp [hne, hk.ne']

/-- The identity upper-triangular matrix $B = I$. -/
@[expose] def warmupB : UpperTriMatrix where
  toFun j m := if j = m then 1 else 0
  upper_tri' := fun _ _ h ↦ ite_eq_right (ne_of_gt h)

@[simp, grind =]
lemma warmupB_apply (j m : ℕ+) : warmupB j m = if j = m then 1 else 0 := rfl

lemma diagOpENorm_warmupA_zero : diagOpENorm warmupA 0 = 1 := by
  rw [diagOpENorm_eq_iSup_enorm]
  refine le_antisymm (iSup_le fun l ↦ ?_) ?_
  · rw [diagEntry_warmupA, ite_eq_left rfl, ← ofReal_norm, norm_inv, Complex.norm_natCast]
    have hl : (1 : ℝ) ≤ (l : ℕ) := by exact_mod_cast l.pos
    exact ENNReal.ofReal_le_one.mpr (inv_le_one_of_one_le₀ hl)
  · have h1 := le_iSup (fun l : ℕ+ ↦ ‖diagEntry warmupA 0 l‖ₑ) 1
    simpa [diagEntry_warmupA] using h1

lemma diagOpENorm_warmupA_of_pos {k : ℕ} (hk : 0 < k) : diagOpENorm warmupA k = 0 := by
  rw [diagOpENorm_eq_iSup_enorm]
  simp [diagEntry_warmupA, hk.ne']

lemma mInfENorm_warmupA : mInfENorm warmupA = 1 := by
  rw [mInfENorm_def, ell21ENorm_def, tsum_eq_single 0]
  · rw [dyadicBlock_zero, Finset.sum_pair (by norm_num), diagOpENorm_warmupA_zero,
      diagOpENorm_warmupA_of_pos zero_lt_one]
    norm_num
  · intro n hn
    have hpos : 0 < n := Nat.pos_of_ne_zero hn
    have hzero : ∀ k ∈ dyadicBlock n, diagOpENorm warmupA k ^ 2 = 0 := fun k hk ↦ by
      have hk1 : 0 < k := lt_of_lt_of_le (Nat.one_le_two_pow)
        ((dyadicBlock_of_pos hpos ▸ Finset.mem_Ico).mp hk).1
      rw [diagOpENorm_warmupA_of_pos hk1]; norm_num
    rw [Finset.sum_eq_zero hzero, ENNReal.zero_rpow_of_pos (by norm_num)]

lemma warmupA_mem_mInf : warmupA ∈ MInf := by
  rw [mem_MInf_iff, mInfENorm_warmupA]; exact ENNReal.one_lt_top

/-- Under the `[MMPP]` dyadic convention $\{2^n \le k < 2^{n+1}\}$ ($n \ge 0$), every dyadic
block of `warmupA` vanishes (`diagOpENorm warmupA k = 0` for all $k \ge 1$). -/
lemma warmupA_mmpp_dyadic_sum_eq_zero (n : ℕ) :
    (∑ k ∈ Finset.Ico (2 ^ n) (2 ^ (n + 1)), diagOpENorm warmupA k ^ 2) ^ (1 / 2 : ℝ) = 0 := by
  have hzero : ∀ k ∈ Finset.Ico (2 ^ n) (2 ^ (n + 1)), diagOpENorm warmupA k ^ 2 = 0 :=
    fun k hk ↦ by
      have hk1 : 0 < k := lt_of_lt_of_le Nat.one_le_two_pow (Finset.mem_Ico.mp hk).1
      rw [diagOpENorm_warmupA_of_pos hk1]; norm_num
  rw [Finset.sum_eq_zero hzero, ENNReal.zero_rpow_of_pos (by norm_num)]

lemma blochENorm_warmupB : blochENorm warmupB = 1 := by
  have hderiv : ∀ r : ℝ, matDeriv warmupB r = 0 := fun r ↦ by
    ext j m; change matDeriv warmupB r j m = 0
    rw [matDeriv_def]; split_ifs with hlt
    · have hne : j ≠ m := ne_of_lt (by exact_mod_cast hlt)
      rw [warmupB_apply, ite_eq_right hne]; simp
    · rfl
  have h0 : diagOpENorm warmupB 0 = 1 := by
    rw [diagOpENorm_eq_iSup_enorm]
    have hfun : (fun l : ℕ+ ↦ ‖diagEntry warmupB 0 l‖ₑ) = fun _ ↦ 1 := funext fun l ↦ by
      have hEq : l = shiftIndex l 0 := PNat.coe_inj.mp (by rw [shiftIndex_coe]; omega)
      simp [diagEntry_def, ← hEq]
    rw [hfun]; exact ciSup_const
  rw [blochENorm_def, h0]
  have hsup : (⨆ r : Set.Ico (0 : ℝ) 1,
      ENNReal.ofReal (1 - (r : ℝ) ^ 2) * opENorm (matDeriv warmupB r)) = 0 := by
    refine le_antisymm (iSup_le fun r ↦ ?_) zero_le
    rw [hderiv r]
    have h0' : opENorm ((0 : UpperTriMatrix) : ℕ+ → ℕ+ → ℂ) = 0 := opENorm_zero
    rw [h0', mul_zero]
  rw [hsup, zero_add]

lemma warmupB_mem_matricialBloch : warmupB ∈ MatricialBloch := by
  rw [mem_matricialBloch_iff, blochENorm_warmupB]; exact ENNReal.one_lt_top

lemma mOneENorm_schurMul_warmupA_warmupB :
    mOneENorm (schurMul warmupA warmupB) = ⊤ := by
  rw [mOneENorm_def]
  have hsub : (∑' l : ℕ+, ‖((l : ℂ)⁻¹)‖ₑ) ≤
      ∑' p : ℕ+ × ℕ+, ‖(schurMul warmupA warmupB) p.1 p.2‖ₑ := by
    have hinj : Function.Injective (fun l : ℕ+ ↦ (l, l)) := fun a b h ↦ (Prod.ext_iff.mp h).1
    have heq : (fun l : ℕ+ ↦ ‖((l : ℂ)⁻¹)‖ₑ) =
        fun l : ℕ+ ↦ ‖(schurMul warmupA warmupB) l l‖ₑ := funext fun l ↦ by
      simp [schurMul_apply]
    rw [heq]
    exact tsum_comp_le_tsum_of_injective hinj
      (fun p : ℕ+ × ℕ+ ↦ ‖(schurMul warmupA warmupB) p.1 p.2‖ₑ)
  rw [harmonic_tsum_enorm_eq_top] at hsub
  exact top_unique hsub

/-- Non-inclusion $\mathcal{M}_\infty(2, 1) \not\subset \mathcal{B}(D, \ell_2)^K$, refuting the
conjecture of Marcoci–Marcoci–Persson–Popa via `warmupA` and `warmupB`. -/
theorem mInf_not_subset_kotheDual_matricialBloch :
    ¬ (MInf ≤ kotheDual (MatricialBloch : Set UpperTriMatrix)) := by
  intro hle
  have hmem := (mem_kotheDual_iff).mp (hle warmupA_mem_mInf)
  have hm1 := hmem warmupB warmupB_mem_matricialBloch
  rw [mem_MOne_iff, mOneENorm_schurMul_warmupA_warmupB] at hm1
  exact lt_irrefl ⊤ hm1

end Warmup

/-! ### Placement dichotomy for $A^{(1)}$ and $A^{(2)}$ (`thm:dichotomy`) -/

section Dichotomy

/-- Matrix $A^{(1)}$ carrying $1/k$ at position $(k, 2k)$ for $k \ge 1$ and $0$ elsewhere. -/
@[expose] noncomputable def dichotomyA1 : UpperTriMatrix where
  toFun j m := if m = 2 * j then ((j : ℂ)⁻¹) else 0
  upper_tri' j m h := ite_eq_right (fun hm ↦ by
    have hm' : (m : ℕ) = 2 * (j : ℕ) := by
      simpa [PNat.mul_coe] using congrArg (fun z : ℕ+ ↦ (z : ℕ)) hm
    have hj : (m : ℕ) < (j : ℕ) := h
    omega)

@[simp, grind =]
lemma dichotomyA1_apply (j m : ℕ+) :
    dichotomyA1 j m = if m = 2 * j then ((j : ℂ)⁻¹) else 0 := rfl

/-- Matrix $A^{(2)}$ carrying $1/k$ at position $(1, 1 + k)$ for $k \ge 1$ and $0$ elsewhere. -/
@[expose] noncomputable def dichotomyA2 : UpperTriMatrix where
  toFun j m := if (j : ℕ) = 1 ∧ 2 ≤ (m : ℕ) then (((((m : ℕ) - 1 : ℕ) : ℂ)⁻¹)) else 0
  upper_tri' j m h := ite_eq_right (fun ⟨hj, _⟩ ↦ by
    have : (m : ℕ) < 1 := hj ▸ (by exact_mod_cast h)
    have := m.pos; omega)

@[simp, grind =]
lemma dichotomyA2_apply (j m : ℕ+) :
    dichotomyA2 j m = if (j : ℕ) = 1 ∧ 2 ≤ (m : ℕ) then (((((m : ℕ) - 1 : ℕ) : ℂ)⁻¹)) else 0 :=
  rfl

/-- Witness $B = \sum_{k \ge 1} E_{k, 2k}$ having $1$ at $(k, 2k)$ for $k \ge 1$. -/
@[expose] def dichotomyB : UpperTriMatrix where
  toFun j m := if m = 2 * j then 1 else 0
  upper_tri' j m h := ite_eq_right (fun hm ↦ by
    have hm' : (m : ℕ) = 2 * (j : ℕ) := by
      simpa [PNat.mul_coe] using congrArg (fun z : ℕ+ ↦ (z : ℕ)) hm
    have hj : (m : ℕ) < (j : ℕ) := h
    omega)

@[simp, grind =]
lemma dichotomyB_apply (j m : ℕ+) :
    dichotomyB j m = if m = 2 * j then 1 else 0 := rfl

lemma diagEntry_dichotomyA1 (k : ℕ) (l : ℕ+) :
    diagEntry dichotomyA1 k l = if (l : ℕ) = k then ((l : ℂ)⁻¹) else 0 :=
  diagEntry_doubleIdx (fun j ↦ ((j : ℂ)⁻¹)) (fun j m ↦ dichotomyA1_apply j m) k l

lemma diagEntry_dichotomyA2 (k : ℕ) (l : ℕ+) :
    diagEntry dichotomyA2 k l = if (l : ℕ) = 1 ∧ 1 ≤ k then ((k : ℂ)⁻¹) else 0 := by
  rw [diagEntry_def, dichotomyA2_apply]
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have hlt : ¬ ((l : ℕ) = 1 ∧ 2 ≤ (shiftIndex l 0 : ℕ)) := fun ⟨hl, hm⟩ ↦ by
      rw [shiftIndex_coe] at hm; omega
    rw [ite_eq_right hlt]; simp
  · by_cases hl : (l : ℕ) = 1
    · have hm : 2 ≤ (shiftIndex l k : ℕ) := by rw [shiftIndex_coe]; omega
      rw [ite_eq_left ⟨hl, hm⟩, ite_eq_left ⟨hl, hk⟩, shiftIndex_coe, hl, Nat.add_sub_cancel_left]
    · simp [hl]

private lemma diagEntry_perm_row1 {A₁ A₂ : UpperTriMatrix} (f : ℕ → ℂ)
    (h1 : ∀ k l, diagEntry A₁ k l = if (l : ℕ) = k then f l else 0)
    (h2 : ∀ k l, diagEntry A₂ k l = if (l : ℕ) = 1 ∧ 1 ≤ k then f k else 0) (k : ℕ) :
    ∃ σ : ℕ+ ≃ ℕ+, ∀ l : ℕ+, diagEntry A₁ k (σ l) = diagEntry A₂ k l := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · refine ⟨Equiv.refl ℕ+, fun l ↦ ?_⟩
    simp [h1, h2, l.pos.ne']
  · let kp : ℕ+ := ⟨k, hk⟩
    refine ⟨Equiv.swap (1 : ℕ+) kp, fun l ↦ ?_⟩
    by_cases hl1 : l = 1
    · subst hl1
      simp only [Equiv.swap_apply_left, h1, h2]
      have hkp : (kp : ℕ) = k := rfl
      rw [ite_eq_left hkp, ite_eq_left ⟨rfl, hk⟩, hkp]
    · by_cases hlk : l = kp
      · subst hlk
        simp only [Equiv.swap_apply_right, h1, h2]
        have h1ne : ((1 : ℕ+) : ℕ) ≠ k := fun heq ↦ hl1 (PNat.coe_inj.mp (by
          change (kp : ℕ) = 1; exact heq.symm))
        have hkpne : (kp : ℕ) ≠ 1 := fun heq ↦ hl1 (PNat.coe_inj.mp heq)
        rw [ite_eq_right h1ne, ite_eq_right (fun h ↦ hkpne h.1)]
      · rw [Equiv.swap_apply_of_ne_of_ne hl1 hlk, h1, h2]
        have hl1' : (l : ℕ) ≠ 1 := fun h ↦ hl1 (PNat.coe_inj.mp h)
        have hlk' : (l : ℕ) ≠ k := fun h ↦ hlk (PNat.coe_inj.mp h)
        simp [hl1', hlk']

/-- Bijection between the $k$-th diagonals of $A^{(1)}$ and $A^{(2)}$. -/
lemma diagEntry_dichotomyA1_perm_dichotomyA2 (k : ℕ) :
    ∃ σ : ℕ+ ≃ ℕ+, ∀ l : ℕ+, diagEntry dichotomyA1 k (σ l) = diagEntry dichotomyA2 k l :=
  diagEntry_perm_row1 (fun n ↦ ((n : ℂ)⁻¹))
    diagEntry_dichotomyA1 diagEntry_dichotomyA2 k

lemma diagTraceENorm_dichotomyA1 (k : ℕ) :
    diagTraceENorm dichotomyA1 k = if k = 0 then 0 else ‖((k : ℂ)⁻¹)‖ₑ := by
  rw [diagTraceENorm_eq_tsum_enorm]
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have h0 : (fun l : ℕ+ ↦ ‖diagEntry dichotomyA1 0 l‖ₑ) = fun _ ↦ 0 := funext fun l ↦ by
      rw [diagEntry_dichotomyA1, ite_eq_right l.pos.ne', eNorm_zero]
    simp [h0]
  · rw [ite_eq_right hk.ne']
    let kp : ℕ+ := ⟨k, hk⟩
    rw [tsum_eq_single kp]
    · have hkp : (kp : ℕ) = k := rfl
      rw [diagEntry_dichotomyA1, ite_eq_left hkp, hkp]
    · intro l hl
      have hne : (l : ℕ) ≠ k := fun h ↦ hl (PNat.coe_inj.mp h)
      rw [diagEntry_dichotomyA1, ite_eq_right hne, eNorm_zero]

lemma diagTraceENorm_dichotomyA2 (k : ℕ) :
    diagTraceENorm dichotomyA2 k = if k = 0 then 0 else ‖((k : ℂ)⁻¹)‖ₑ := by
  rw [diagTraceENorm_eq_tsum_enorm]
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [diagEntry_dichotomyA2]
  · rw [ite_eq_right hk.ne']
    rw [tsum_eq_single (1 : ℕ+)]
    · rw [diagEntry_dichotomyA2, ite_eq_left ⟨rfl, hk⟩]
    · intro l hl
      have hne : (l : ℕ) ≠ 1 := fun h ↦ hl (PNat.coe_inj.mp h)
      rw [diagEntry_dichotomyA2, ite_eq_right (fun h ↦ hne h.1), eNorm_zero]

lemma dichotomyA1_mem_mS1 : dichotomyA1 ∈ MS1 := by
  rw [mem_MS1_iff, ms1ENorm_def]
  have hfun : (fun k : ℕ ↦ diagTraceENorm dichotomyA1 k) =
      fun k : ℕ ↦ if k = 0 then 0 else (k : ℝ≥0∞)⁻¹ := funext fun k ↦ by
    rw [diagTraceENorm_dichotomyA1]
    split_ifs with h
    · rfl
    · rw [← ofReal_norm, norm_inv, Complex.norm_natCast, ENNReal.ofReal_inv_of_pos (by positivity),
        ENNReal.ofReal_natCast]
  change ell21ENorm (fun k : ℕ ↦ diagTraceENorm dichotomyA1 k) < ⊤
  rw [hfun]
  exact harmonic_ell21ENorm_lt_top

lemma dichotomyA2_mem_mS1 : dichotomyA2 ∈ MS1 := by
  rw [mem_MS1_iff, ms1ENorm_def]
  have hfun : (fun k : ℕ ↦ diagTraceENorm dichotomyA2 k) =
      fun k : ℕ ↦ if k = 0 then 0 else (k : ℝ≥0∞)⁻¹ := funext fun k ↦ by
    rw [diagTraceENorm_dichotomyA2]
    split_ifs with h
    · rfl
    · rw [← ofReal_norm, norm_inv, Complex.norm_natCast, ENNReal.ofReal_inv_of_pos (by positivity),
        ENNReal.ofReal_natCast]
  change ell21ENorm (fun k : ℕ ↦ diagTraceENorm dichotomyA2 k) < ⊤
  rw [hfun]
  exact harmonic_ell21ENorm_lt_top

/-- For every $k \ge 0$, the diagonals $A^{(1)}_k$ and $A^{(2)}_k$ coincide up to a permutation
of their entries, and $A^{(1)}, A^{(2)} \in \mathcal{M}_{S_1}(2, 1)$. -/
theorem dichotomy_part_i :
    (∀ k : ℕ, ∃ σ : ℕ+ ≃ ℕ+, ∀ l : ℕ+, diagEntry dichotomyA1 k (σ l) = diagEntry dichotomyA2 k l) ∧
      dichotomyA1 ∈ MS1 ∧ dichotomyA2 ∈ MS1 :=
  ⟨diagEntry_dichotomyA1_perm_dichotomyA2, dichotomyA1_mem_mS1, dichotomyA2_mem_mS1⟩

lemma blochENorm_dichotomyB_le : blochENorm dichotomyB ≤ 2 := by
  have h0 : diagOpENorm dichotomyB 0 = 0 := by
    rw [diagOpENorm_eq_iSup_enorm]
    have heq : (fun l : ℕ+ ↦ ‖diagEntry dichotomyB 0 l‖ₑ) = fun _ ↦ 0 := funext fun l ↦ by
      rw [diagEntry_doubleIdx (fun _ ↦ 1) dichotomyB_apply, ite_eq_right l.pos.ne', eNorm_zero]
    rw [heq]; exact ciSup_const
  rw [blochENorm_def, h0, add_zero]
  refine iSup_le fun r ↦ ?_
  have hop : opENorm (matDeriv dichotomyB r) ≤
      ENNReal.ofReal (2 / (1 - (r : ℝ) ^ 2)) := by
    have h1r : 0 < 1 - (r : ℝ) ^ 2 := by nlinarith [r.2.1, r.2.2]
    refine opENorm_doubleIdx_le (fun j ↦ ((j : ℂ) * ((r : ℝ) : ℂ) ^ ((j : ℕ) - 1)))
      (fun j m ↦ ?_) (by positivity) (fun j ↦ ?_)
    · rw [matDeriv_def]
      by_cases hjm : (j : ℕ) < (m : ℕ)
      · rw [ite_eq_left hjm, dichotomyB_apply]
        by_cases hm2 : m = 2 * j
        · have hj_eq : (m : ℕ) - (j : ℕ) = (j : ℕ) := by
            have hm' : (m : ℕ) = 2 * (j : ℕ) := by
              simpa [PNat.mul_coe] using congrArg (fun z : ℕ+ ↦ (z : ℕ)) hm2
            omega
          rw [ite_eq_left hm2, ite_eq_left hm2, hj_eq, mul_one]
        · rw [ite_eq_right hm2, ite_eq_right hm2, mul_zero, zero_mul]
      · rw [ite_eq_right hjm]
        have hm2 : m ≠ 2 * j := fun hm ↦ hjm (by
          have hm' : (m : ℕ) = 2 * (j : ℕ) := by
            simpa [PNat.mul_coe] using congrArg (fun z : ℕ+ ↦ (z : ℕ)) hm
          have := j.pos; omega)
        rw [ite_eq_right hm2]
    · rw [norm_mul, Complex.norm_natCast, norm_pow, Complex.norm_real,
        Real.norm_of_nonneg r.2.1, le_div_iff₀ h1r]
      have h := one_sub_sq_mul_nat_mul_pow_le_two r.2.1 r.2.2 j.pos
      linarith
  have h1rnn : 0 ≤ 1 - (r : ℝ) ^ 2 := by nlinarith [r.2.1, r.2.2]
  have h1rpos : 0 < 1 - (r : ℝ) ^ 2 := by nlinarith [r.2.1, r.2.2]
  calc ENNReal.ofReal (1 - (r : ℝ) ^ 2) * opENorm (matDeriv dichotomyB r)
      ≤ ENNReal.ofReal (1 - (r : ℝ) ^ 2) * ENNReal.ofReal (2 / (1 - (r : ℝ) ^ 2)) := by gcongr
    _ = ENNReal.ofReal ((1 - (r : ℝ) ^ 2) * (2 / (1 - (r : ℝ) ^ 2))) :=
        (ENNReal.ofReal_mul h1rnn).symm
    _ = 2 := by rw [mul_div_cancel₀ _ h1rpos.ne']; norm_num

lemma dichotomyB_mem_matricialBloch : dichotomyB ∈ MatricialBloch :=
  mem_matricialBloch_iff.mpr (blochENorm_dichotomyB_le.trans_lt (by norm_num))

lemma blochNorm_dichotomyB_le : blochNorm dichotomyB ≤ 2 := by
  rw [← ENNReal.ofReal_le_ofReal_iff (by norm_num : (0 : ℝ) ≤ 2),
    blochENorm_ofReal_blochNorm dichotomyB_mem_matricialBloch]
  simpa using blochENorm_dichotomyB_le

lemma mOneENorm_schurMul_dichotomyA1_dichotomyB :
    mOneENorm (schurMul dichotomyA1 dichotomyB) = ⊤ := by
  rw [mOneENorm_def]
  have hsub : (∑' k : ℕ+, ‖((k : ℂ)⁻¹)‖ₑ) ≤
      ∑' p : ℕ+ × ℕ+, ‖(schurMul dichotomyA1 dichotomyB) p.1 p.2‖ₑ := by
    have hinj : Function.Injective (fun k : ℕ+ ↦ (k, 2 * k)) := fun a b h ↦ (Prod.ext_iff.mp h).1
    have heq : (fun k : ℕ+ ↦ ‖((k : ℂ)⁻¹)‖ₑ) =
        fun k : ℕ+ ↦ ‖(schurMul dichotomyA1 dichotomyB) k (2 * k)‖ₑ := funext fun k ↦ by
      simp [schurMul_apply]
    rw [heq]
    exact tsum_comp_le_tsum_of_injective hinj
      (fun p : ℕ+ × ℕ+ ↦ ‖(schurMul dichotomyA1 dichotomyB) p.1 p.2‖ₑ)
  rw [harmonic_tsum_enorm_eq_top] at hsub
  exact top_unique hsub

/-- Non-membership $A^{(1)} \notin \mathcal{B}(D, \ell_2)^K$ witnessed by
$B = \sum_{k \ge 1} E_{k, 2k}$, satisfying $\|B\|_{\mathcal{B}(D, \ell_2)} \le 2$ while the Schur
pairing diverges. -/
theorem dichotomy_part_ii :
    dichotomyB ∈ MatricialBloch ∧ blochNorm dichotomyB ≤ 2 ∧
      mOneENorm (schurMul dichotomyA1 dichotomyB) = ⊤ ∧
      dichotomyA1 ∉ kotheDual (MatricialBloch : Set UpperTriMatrix) := by
  refine ⟨dichotomyB_mem_matricialBloch, blochNorm_dichotomyB_le,
    mOneENorm_schurMul_dichotomyA1_dichotomyB, fun hmem ↦ ?_⟩
  have hmem' := (mem_kotheDual_iff).mp hmem
  have hm1 := hmem' dichotomyB dichotomyB_mem_matricialBloch
  rw [mem_MOne_iff, mOneENorm_schurMul_dichotomyA1_dichotomyB] at hm1
  exact lt_irrefl ⊤ hm1

private lemma mOneENorm_schurMul_row1_le {A B : UpperTriMatrix} (hB : B ∈ MatricialBloch)
    (c : ℕ → ℂ)
    (hA : ∀ j m : ℕ+, A j m = if (j : ℕ) = 1 ∧ 2 ≤ (m : ℕ) then c ((m : ℕ) - 1) else 0) :
    mOneENorm (schurMul A B) ≤
      ENNReal.ofReal 16 * ell21ENorm (fun k ↦ if k = 0 then 0 else ‖c k‖ₑ) * blochENorm B := by
  rw [mOneENorm_def]
  let x : ℕ → ℝ≥0∞ := fun k ↦ if k = 0 then 0 else ‖c k‖ₑ
  have htsum : (∑' p : ℕ+ × ℕ+, ‖(schurMul A B) p.1 p.2‖ₑ) =
      ∑' k : ℕ, x k * ‖rowSeq B 1 k‖ₑ := by
    let φ : ℕ+ → ℕ+ × ℕ+ := fun k ↦ (1, shiftIndex 1 k)
    have hinj : Function.Injective φ := fun a b h ↦ PNat.coe_inj.mp (by
      have h2 := congrArg (fun z : ℕ+ ↦ (z : ℕ)) (Prod.ext_iff.mp h).2
      rw [shiftIndex_coe, shiftIndex_coe] at h2; omega)
    have hzero : ∀ p : ℕ+ × ℕ+, p ∉ Set.range φ → ‖(schurMul A B) p.1 p.2‖ₑ = 0 :=
      fun ⟨j, m⟩ hp ↦ by
        by_cases h1 : (j : ℕ) = 1 ∧ 2 ≤ (m : ℕ)
        · exfalso; refine hp ⟨⟨(m : ℕ) - 1, by omega⟩, Prod.ext (PNat.coe_inj.mp ?_)
            (PNat.coe_inj.mp ?_)⟩
          · simp [φ, h1.1]
          · simp only [φ, shiftIndex_coe, PNat.mk_coe, PNat.val_ofNat]; omega
        · rw [schurMul_apply, hA, ite_eq_right h1, zero_mul, eNorm_zero]
    let ψ : ℕ+ → ℕ := fun k ↦ (k : ℕ)
    have hψ_inj : Function.Injective ψ := fun _ _ h ↦ PNat.coe_inj.mp h
    rw [← Function.Injective.tsum_eq hinj (fun p hp ↦ by_contra fun hnot ↦ hp (hzero p hnot)),
      ← Function.Injective.tsum_eq hψ_inj (fun k hk ↦ by_contra fun hnot ↦ hk (by
        rcases Nat.eq_zero_or_pos k with rfl | hpos
        · simp [x]
        · exact absurd ⟨⟨k, hpos⟩, rfl⟩ hnot))]
    refine tsum_congr fun k ↦ ?_
    dsimp [φ, ψ, x]
    rw [ite_eq_right k.pos.ne']
    have hcond : ((1 : ℕ+) : ℕ) = 1 ∧ 2 ≤ (shiftIndex 1 k : ℕ) := by
      have hk : 1 ≤ (k : ℕ) := k.pos
      simp [shiftIndex_coe]; omega
    change ‖A 1 (shiftIndex 1 k) * B 1 (shiftIndex 1 k)‖ₑ =
      ‖c (k : ℕ)‖ₑ * ‖B 1 (shiftIndex 1 k)‖ₑ
    rw [hA, ite_eq_left hcond, shiftIndex_coe, PNat.val_ofNat, Nat.add_sub_cancel_left, eNorm_mul]
  rw [htsum, ennreal_tsum_eq_tsum_dyadicBlock]
  have hblk (n : ℕ) : (∑ k ∈ dyadicBlock n, x k * ‖rowSeq B 1 k‖ₑ) ≤
      (∑ k ∈ dyadicBlock n, x k ^ 2) ^ (1 / 2 : ℝ) * (ENNReal.ofReal 16 * blochENorm B) :=
    (ennreal_cauchy_schwarz (dyadicBlock n) x (fun k ↦ ‖rowSeq B 1 k‖ₑ)).trans
      (mul_le_mul_of_nonneg_left (ell2_dyadicBlock_rowSeq_le hB n 1) zero_le)
  calc ∑' n : ℕ, ∑ k ∈ dyadicBlock n, x k * ‖rowSeq B 1 k‖ₑ
      ≤ ∑' n : ℕ, (∑ k ∈ dyadicBlock n, x k ^ 2) ^ (1 / 2 : ℝ) *
          (ENNReal.ofReal 16 * blochENorm B) :=
        CompleteLattice.summable.tsum_le_tsum hblk CompleteLattice.summable
    _ = ell21ENorm x * (ENNReal.ofReal 16 * blochENorm B) := by
        rw [ENNReal.tsum_mul_right, ell21ENorm_def]
    _ = ENNReal.ofReal 16 * ell21ENorm x * blochENorm B := by ring

/-- Quantitative pairing bound for $A^{(2)}$ against every $B \in \mathcal{B}(D, \ell_2)$. -/
lemma mOneENorm_schurMul_dichotomyA2_le {B : UpperTriMatrix} (hB : B ∈ MatricialBloch) :
    mOneENorm (schurMul dichotomyA2 B) ≤
      ENNReal.ofReal 16 * ell21ENorm (fun k ↦ if k = 0 then 0 else (k : ℝ≥0∞)⁻¹) *
        blochENorm B := by
  have h := mOneENorm_schurMul_row1_le hB (fun k ↦ ((k : ℂ)⁻¹)) dichotomyA2_apply
  convert h using 4
  ext k; split_ifs with hk
  · rfl
  · rw [← ofReal_norm, norm_inv, Complex.norm_natCast, ENNReal.ofReal_inv_of_pos (by positivity),
      ENNReal.ofReal_natCast]

/-- Membership $A^{(2)} \in \mathcal{B}(D, \ell_2)^K$ with quantitative bound
$\sum_{j, m} |A^{(2)}_{j,m} b_{j,m}| \lesssim \|B\|_{\mathcal{B}(D, \ell_2)}$ for every
$B \in \mathcal{B}(D, \ell_2)$. -/
theorem dichotomy_part_iii :
    dichotomyA2 ∈ kotheDual (MatricialBloch : Set UpperTriMatrix) ∧
      ∃ C : ℝ, 0 < C ∧ ∀ B : UpperTriMatrix, B ∈ MatricialBloch →
        mOneENorm (schurMul dichotomyA2 B) ≤ ENNReal.ofReal C * blochENorm B := by
  let H : ℝ≥0∞ := ell21ENorm (fun k ↦ if k = 0 then 0 else (k : ℝ≥0∞)⁻¹)
  have hH_lt : H < ⊤ := harmonic_ell21ENorm_lt_top
  refine ⟨mem_kotheDual_iff.mpr fun B hB ↦ ?_, 16 * (H.toReal + 1), by positivity, fun B hB ↦ ?_⟩
  · rw [mem_MOne_iff]
    refine (mOneENorm_schurMul_dichotomyA2_le hB).trans_lt ?_
    exact ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hH_lt)
      (mem_matricialBloch_iff.mp hB)
  · have hH_le : H ≤ ENNReal.ofReal (H.toReal + 1) := by
      calc H = ENNReal.ofReal H.toReal := (ENNReal.ofReal_toReal hH_lt.ne).symm
        _ ≤ ENNReal.ofReal (H.toReal + 1) := ENNReal.ofReal_le_ofReal (by linarith)
    calc mOneENorm (schurMul dichotomyA2 B)
        ≤ ENNReal.ofReal 16 * H * blochENorm B := mOneENorm_schurMul_dichotomyA2_le hB
      _ ≤ ENNReal.ofReal 16 * ENNReal.ofReal (H.toReal + 1) * blochENorm B := by gcongr
      _ = ENNReal.ofReal (16 * (H.toReal + 1)) * blochENorm B := by
          rw [← ENNReal.ofReal_mul (by norm_num)]

/-- Full three-part placement dichotomy for the matrices $A^{(1)}$ and $A^{(2)}$. -/
theorem placement_dichotomy :
    ((∀ k : ℕ, ∃ σ : ℕ+ ≃ ℕ+, ∀ l : ℕ+,
        diagEntry dichotomyA1 k (σ l) = diagEntry dichotomyA2 k l) ∧
      dichotomyA1 ∈ MS1 ∧ dichotomyA2 ∈ MS1) ∧
    (dichotomyB ∈ MatricialBloch ∧ blochNorm dichotomyB ≤ 2 ∧
      mOneENorm (schurMul dichotomyA1 dichotomyB) = ⊤ ∧
      dichotomyA1 ∉ kotheDual (MatricialBloch : Set UpperTriMatrix)) ∧
    (dichotomyA2 ∈ kotheDual (MatricialBloch : Set UpperTriMatrix) ∧
      ∃ C : ℝ, 0 < C ∧ ∀ B : UpperTriMatrix, B ∈ MatricialBloch →
        mOneENorm (schurMul dichotomyA2 B) ≤ ENNReal.ofReal C * blochENorm B) :=
  ⟨dichotomy_part_i, dichotomy_part_ii, dichotomy_part_iii⟩

end Dichotomy

/-! ### Diagonal impossibility (`cor:impossible`, `thmA`) and Schatten norms (`rem:schatten`) -/

section NoDiagonalDescription

/-- A functional `Φ : UpperTriMatrix → ℝ≥0∞` is permutation-invariant on diagonals if
`Φ (diagMat A k) = Φ (diagMat B k)` whenever the $k$-th diagonal entry sequences of `A` and `B`
coincide up to a bijection `σ : ℕ+ ≃ ℕ+`. -/
def IsDiagPermInvariant (Φ : UpperTriMatrix → ℝ≥0∞) : Prop :=
  ∀ A B : UpperTriMatrix, ∀ k : ℕ,
    (∃ σ : ℕ+ ≃ ℕ+, ∀ l : ℕ+, diagEntry A k (σ l) = diagEntry B k l) →
    Φ (diagMat A k) = Φ (diagMat B k)

lemma isDiagPermInvariant_opENorm : IsDiagPermInvariant (fun M ↦ opENorm M) := by
  intro A B k ⟨σ, hσ⟩
  change diagOpENorm A k = diagOpENorm B k
  rw [diagOpENorm_eq_iSup_enorm, diagOpENorm_eq_iSup_enorm]
  refine le_antisymm (iSup_le fun l ↦ ?_) (iSup_le fun l ↦ ?_)
  · obtain ⟨l', hl'⟩ := σ.surjective l
    rw [← hl', hσ l']
    exact le_iSup (fun m : ℕ+ ↦ ‖diagEntry B k m‖ₑ) l'
  · rw [← hσ l]
    exact le_iSup (fun m : ℕ+ ↦ ‖diagEntry A k m‖ₑ) (σ l)

lemma isDiagPermInvariant_traceENorm :
    IsDiagPermInvariant (fun M ↦ ∑' j : ℕ+, ∑' m : ℕ+, ‖M j m‖ₑ) := by
  intro A B k ⟨σ, hσ⟩
  have hsum (C : UpperTriMatrix) :
      (∑' j : ℕ+, ∑' m : ℕ+, ‖diagMat C k j m‖ₑ) = ∑' l : ℕ+, ‖diagEntry C k l‖ₑ := by
    have heq (j : ℕ+) : (∑' m : ℕ+, ‖diagMat C k j m‖ₑ) = ‖diagEntry C k j‖ₑ := by
      rw [tsum_eq_single (shiftIndex j k)]
      · rw [diagMat_apply, ite_eq_left rfl, diagEntry_def]
      · intro m hm
        rw [diagMat_apply, ite_eq_right hm, eNorm_zero]
    simp_rw [heq]
  change (∑' j : ℕ+, ∑' m : ℕ+, ‖diagMat A k j m‖ₑ) =
      ∑' j : ℕ+, ∑' m : ℕ+, ‖diagMat B k j m‖ₑ
  rw [hsum A, hsum B, ← Equiv.tsum_eq σ fun l ↦ ‖diagEntry A k l‖ₑ]
  exact tsum_congr fun l ↦ by rw [hσ l]

/-- For any permutation-invariant functional $\Phi$ on diagonal matrices with values in
$[0, \infty]$ and any set $S$ of sequences,
$\{A \text{ upper triangular} : (\Phi(A_k))_{k \ge 0} \in S\} \neq \mathcal{B}(D, \ell_2)^K$. -/
theorem no_diagonal_description (Φ : UpperTriMatrix → ℝ≥0∞) (hΦ : IsDiagPermInvariant Φ)
    (S : Set (ℕ → ℝ≥0∞)) :
    {A : UpperTriMatrix | (fun k : ℕ ↦ Φ (diagMat A k)) ∈ S} ≠
      (kotheDual (MatricialBloch : Set UpperTriMatrix) : Set UpperTriMatrix) := by
  intro heq
  have hseq : (fun k : ℕ ↦ Φ (diagMat dichotomyA1 k)) =
      (fun k : ℕ ↦ Φ (diagMat dichotomyA2 k)) :=
    funext fun k ↦ hΦ dichotomyA1 dichotomyA2 k (diagEntry_dichotomyA1_perm_dichotomyA2 k)
  have hmem2 :
      dichotomyA2 ∈ (kotheDual (MatricialBloch : Set UpperTriMatrix) : Set UpperTriMatrix) :=
    dichotomy_part_iii.1
  rw [← heq] at hmem2
  have hmem1 : dichotomyA1 ∈ {A : UpperTriMatrix | (fun k : ℕ ↦ Φ (diagMat A k)) ∈ S} := by
    change (fun k : ℕ ↦ Φ (diagMat dichotomyA1 k)) ∈ S
    rw [hseq]
    exact hmem2
  rw [heq] at hmem1
  exact dichotomy_part_ii.2.2.2 hmem1

/-- Non-inclusion $\mathcal{M}_{S_1}(2, 1) \not\subset \mathcal{B}(D, \ell_2)^K$. -/
theorem ms1_not_subset_kotheDual_matricialBloch :
    ¬ (MS1 ≤ kotheDual (MatricialBloch : Set UpperTriMatrix)) :=
  fun hle ↦ dichotomy_part_ii.2.2.2 (hle dichotomyA1_mem_mS1)

/-- Combined placement-dichotomy and diagonal-impossibility theorem for
$\mathcal{B}(D, \ell_2)^K$. -/
theorem theorem_A :
    (∃ A₁ A₂ : UpperTriMatrix,
      A₁ ∈ MS1 ∧ A₂ ∈ MS1 ∧
      (∀ k : ℕ, ∃ σ : ℕ+ ≃ ℕ+, ∀ l : ℕ+, diagEntry A₁ k (σ l) = diagEntry A₂ k l) ∧
      A₂ ∈ kotheDual (MatricialBloch : Set UpperTriMatrix) ∧
      A₁ ∉ kotheDual (MatricialBloch : Set UpperTriMatrix)) ∧
    (∀ Φ : UpperTriMatrix → ℝ≥0∞, IsDiagPermInvariant Φ → ∀ S : Set (ℕ → ℝ≥0∞),
      {A : UpperTriMatrix | (fun k : ℕ ↦ Φ (diagMat A k)) ∈ S} ≠
        (kotheDual (MatricialBloch : Set UpperTriMatrix) : Set UpperTriMatrix)) ∧
    ¬ (MInf ≤ kotheDual (MatricialBloch : Set UpperTriMatrix)) ∧
    ¬ (MS1 ≤ kotheDual (MatricialBloch : Set UpperTriMatrix)) :=
  ⟨⟨dichotomyA1, dichotomyA2, dichotomyA1_mem_mS1, dichotomyA2_mem_mS1,
      diagEntry_dichotomyA1_perm_dichotomyA2, dichotomy_part_iii.1, dichotomy_part_ii.2.2.2⟩,
    no_diagonal_description, mInf_not_subset_kotheDual_matricialBloch,
    ms1_not_subset_kotheDual_matricialBloch⟩

/-- Extended Schatten-$p$ norm of the $k$-th diagonal $A_k$ ($0 < p \le \infty$) via the singular
values of a bounded operator representing `diagMat A k` (equal to `diagOpENorm A k` for `p = ⊤`).
-/
noncomputable def diagSchattenENorm (A : UpperTriMatrix) (k : ℕ) (p : ℝ≥0∞) : ℝ≥0∞ :=
  if p = ⊤ then diagOpENorm A k
  else ⨅ (M : ell2 →L[ℂ] ell2) (_ : RepresentsOp (diagMat A k) M),
    (∑' n : ℕ, ((M.singularValue n : ℝ≥0∞)) ^ p.toReal) ^ p.toReal⁻¹

lemma diagSchattenENorm_dichotomyA1 (k : ℕ) {p : ℝ≥0∞} (hp : 0 < p) :
    diagSchattenENorm dichotomyA1 k p = if k = 0 then 0 else ‖((k : ℂ)⁻¹)‖ₑ := by
  by_cases hptop : p = ⊤
  · subst hptop
    rw [diagSchattenENorm, ite_eq_left rfl, diagOpENorm_eq_iSup_enorm]
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · have h0 : (fun l : ℕ+ ↦ ‖diagEntry dichotomyA1 0 l‖ₑ) = fun _ ↦ 0 := funext fun l ↦ by
        rw [diagEntry_dichotomyA1, ite_eq_right l.pos.ne', eNorm_zero]
      simp [h0]
    · rw [ite_eq_right hk.ne']
      let kp : ℕ+ := ⟨k, hk⟩
      refine le_antisymm (iSup_le fun l ↦ ?_) ?_
      · rw [diagEntry_dichotomyA1]
        split_ifs with hlk
        · subst hlk; exact le_rfl
        · simp
      · have h1 := le_iSup (fun l : ℕ+ ↦ ‖diagEntry dichotomyA1 k l‖ₑ) kp
        rw [diagEntry_dichotomyA1] at h1
        simpa [kp] using h1
  · have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp.ne' hptop
    rw [diagSchattenENorm, ite_eq_right hptop]
    have hbdd : BddAbove (Set.range fun l : ℕ+ ↦ ‖diagEntry dichotomyA1 k l‖) := by
      refine ⟨1, ?_⟩
      rintro _ ⟨l, rfl⟩
      dsimp only
      rw [diagEntry_dichotomyA1]
      split_ifs with hlk
      · rw [norm_inv, Complex.norm_natCast]
        have hl : (1 : ℝ) ≤ (l : ℕ) := by exact_mod_cast l.pos
        exact inv_le_one_of_one_le₀ hl
      · norm_num
    obtain ⟨M, hM⟩ := (representsOp_diagMat_iff dichotomyA1 k).mpr hbdd
    have hEq : (⨅ (N : ell2 →L[ℂ] ell2) (_ : RepresentsOp (diagMat dichotomyA1 k) N),
          (∑' n : ℕ, ((N.singularValue n : ℝ≥0∞)) ^ p.toReal) ^ p.toReal⁻¹) =
        (∑' n : ℕ, ((M.singularValue n : ℝ≥0∞)) ^ p.toReal) ^ p.toReal⁻¹ := by
      refine le_antisymm (iInf₂_le M hM) (le_iInf₂ fun N hN ↦ ?_)
      rw [hM.unique hN]
    rw [hEq]
    have hsing (n : ℕ) : (M.singularValue n : ℝ≥0∞) =
        if n = 0 ∧ k ≠ 0 then ‖((k : ℂ)⁻¹)‖ₑ else 0 := by
      have hpair : Pairwise fun m₁ m₂ : ℕ+ ↦ ⟪M (ell2Basis m₁), M (ell2Basis m₂)⟫_ℂ = 0 := by
        intro m₁ m₂ hm
        rw [representsOp_diagMat_ell2Basis hM m₁, representsOp_diagMat_ell2Basis hM m₂]
        split_ifs with h₁ h₂
        · rw [inner_smul_left, inner_smul_right]
          have hne : pnatSub m₁ h₁ ≠ pnatSub m₂ h₂ := fun heq ↦ hm (by
            apply PNat.coe_inj.mp
            have hcoe := congrArg (fun x : ℕ+ ↦ (x : ℕ)) heq
            simp only [pnatSub_coe] at hcoe; omega)
          rw [inner_ell2Basis, ite_eq_right hne, mul_zero, mul_zero]
        all_goals simp
      have h1 := ell2HilbertBasis.singularValue_eq_decreasingRearrangement hpair n
      let r₁ : ℕ+ → ℝ := fun m ↦ ‖M (ell2HilbertBasis m)‖
      have hr₁_bdd : BddAbove (Set.range r₁) := by
        refine ⟨1, ?_⟩
        rintro _ ⟨m, rfl⟩
        change ‖M (ell2Basis m)‖ ≤ 1
        rw [representsOp_diagMat_ell2Basis hM m]
        split_ifs with hm
        · rw [norm_smul, orthonormal_ell2Basis.1 (pnatSub m hm), mul_one, diagEntry_dichotomyA1]
          split_ifs with hlk
          · rw [norm_inv, Complex.norm_natCast]
            exact inv_le_one_of_one_le₀ (by exact_mod_cast (pnatSub m hm).pos)
          · norm_num
        · norm_num
      have h0_nn : 0 ≤ TauCeti.decreasingRearrangement r₁ n :=
        TauCeti.decreasingRearrangement_nonneg n
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · have hr₁_zero : ∀ m : ℕ+, r₁ m = 0 := fun m ↦ by
          change ‖M (ell2Basis m)‖ = 0
          rw [representsOp_diagMat_ell2Basis hM m, dite_eq_left (m.pos), norm_smul,
            diagEntry_dichotomyA1, ite_eq_right (pnatSub m m.pos).pos.ne', norm_zero, zero_mul]
        have hre : TauCeti.decreasingRearrangement r₁ n = 0 := by
          refine le_antisymm ?_ h0_nn
          by_contra! hgt
          obtain ⟨s, hcard, hs⟩ :=
            (TauCeti.lt_decreasingRearrangement_iff hr₁_bdd le_rfl n).mp hgt
          have hs_ne : s.Nonempty := Finset.card_pos.mp (by omega)
          obtain ⟨m, hm⟩ := hs_ne
          linarith [hs m hm, hr₁_zero m]
        rw [← ENNReal.ofReal_coe_nnreal, h1, hre]
        simp
      · let m₀ : ℕ+ := ⟨2 * k, by omega⟩
        have hm₀_val : r₁ m₀ = ((k : ℝ)⁻¹) := by
          change ‖M (ell2Basis m₀)‖ = ((k : ℝ)⁻¹)
          have hkm₀ : k < (m₀ : ℕ) := by simp [m₀]; omega
          rw [representsOp_diagMat_ell2Basis hM m₀, dite_eq_left hkm₀, norm_smul,
            orthonormal_ell2Basis.1 (pnatSub m₀ hkm₀), mul_one, diagEntry_dichotomyA1]
          let kp : ℕ+ := ⟨k, hk⟩
          have hsub : pnatSub m₀ hkm₀ = kp :=
            PNat.coe_inj.mp (by rw [pnatSub_coe]; simp only [m₀, kp, PNat.mk_coe]; omega)
          have hkp : (kp : ℕ) = k := rfl
          rw [hsub, ite_eq_left hkp, hkp, norm_inv, Complex.norm_natCast]
        have hr₁_ne : ∀ m : ℕ+, m ≠ m₀ → r₁ m = 0 := fun m hm ↦ by
          change ‖M (ell2Basis m)‖ = 0
          rw [representsOp_diagMat_ell2Basis hM m]
          split_ifs with hkm
          · have hsub_ne : (pnatSub m hkm : ℕ) ≠ k := fun heq ↦ hm (by
              apply PNat.coe_inj.mp
              rw [pnatSub_coe] at heq
              simp only [m₀, PNat.mk_coe]; omega)
            rw [norm_smul, diagEntry_dichotomyA1, ite_eq_right hsub_ne, norm_zero, zero_mul]
          · rw [norm_zero]
        rcases Nat.eq_zero_or_pos n with rfl | hn
        · have hre : TauCeti.decreasingRearrangement r₁ 0 = ((k : ℝ)⁻¹) := by
            refine le_antisymm ?_ ?_
            · by_contra! hgt
              obtain ⟨s, hcard, hs⟩ :=
                (TauCeti.lt_decreasingRearrangement_iff hr₁_bdd (by positivity) 0).mp hgt
              obtain ⟨m, hm⟩ := Finset.card_pos.mp (by omega : 0 < s.card)
              by_cases hmm : m = m₀
              · subst hmm; linarith [hs m₀ hm, hm₀_val]
              · linarith [hs m hm, hr₁_ne m hmm, show (0 : ℝ) < (k : ℝ)⁻¹ by positivity]
            · by_contra! hlt
              exact absurd ((TauCeti.lt_decreasingRearrangement_iff hr₁_bdd h0_nn 0).mpr
                ⟨{m₀}, Finset.card_singleton m₀, fun m hm ↦ by
                  rw [Finset.mem_singleton.mp hm, hm₀_val]; exact hlt⟩) (lt_irrefl _)
          rw [← ENNReal.ofReal_coe_nnreal, h1, hre, ite_eq_left ⟨rfl, hk.ne'⟩,
            ← ofReal_norm, norm_inv, Complex.norm_natCast]
        · have hre : TauCeti.decreasingRearrangement r₁ n = 0 := by
            refine le_antisymm ?_ h0_nn
            by_contra! hgt
            obtain ⟨s, hcard, hs⟩ :=
              (TauCeti.lt_decreasingRearrangement_iff hr₁_bdd le_rfl n).mp hgt
            obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < s.card)
            by_cases ha0 : a = m₀
            · linarith [hs b hb, hr₁_ne b (fun h ↦ hab (ha0.trans h.symm))]
            · linarith [hs a ha, hr₁_ne a ha0]
          rw [← ENNReal.ofReal_coe_nnreal, h1, hre, ite_eq_right (fun h ↦ hn.ne' h.1)]; simp
    simp_rw [hsing]
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp [ENNReal.zero_rpow_of_pos hp_pos, ENNReal.zero_rpow_of_pos (inv_pos.mpr hp_pos)]
    · rw [ite_eq_right hk.ne']
      have htsum : (∑' n : ℕ, (if n = 0 ∧ k ≠ 0 then ‖((k : ℂ)⁻¹)‖ₑ else 0) ^ p.toReal) =
          ‖((k : ℂ)⁻¹)‖ₑ ^ p.toReal := by
        rw [tsum_eq_single 0] <;> simp [hk.ne', ENNReal.zero_rpow_of_pos hp_pos]
      rw [htsum, ← ENNReal.rpow_mul, mul_inv_cancel₀ hp_pos.ne', ENNReal.rpow_one]

/-- No mixed-norm space built from *any* Schatten norm $S_p$, $0 < p \le \infty$, of the
diagonals is contained in $\mathcal{B}(D, \ell_2)^K$. -/
theorem not_mSchatten_subset_kotheDual_matricialBloch {p : ℝ≥0∞} (hp : 0 < p) :
    ¬ ({A : UpperTriMatrix | ell21ENorm (fun k ↦ diagSchattenENorm A k p) < ⊤} ⊆
        (kotheDual (MatricialBloch : Set UpperTriMatrix) : Set UpperTriMatrix)) := by
  intro hsub
  have hmem :
      dichotomyA1 ∈ {A : UpperTriMatrix | ell21ENorm (fun k ↦ diagSchattenENorm A k p) < ⊤} := by
    change ell21ENorm (fun k ↦ diagSchattenENorm dichotomyA1 k p) < ⊤
    have hfun : (fun k : ℕ ↦ diagSchattenENorm dichotomyA1 k p) =
        fun k : ℕ ↦ if k = 0 then 0 else (k : ℝ≥0∞)⁻¹ := funext fun k ↦ by
      rw [diagSchattenENorm_dichotomyA1 k hp]
      split_ifs with hk
      · rfl
      · rw [← ofReal_norm, norm_inv, Complex.norm_natCast,
          ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_natCast]
    rw [hfun]
    exact harmonic_ell21ENorm_lt_top
  exact dichotomy_part_ii.2.2.2 (hsub hmem)

end NoDiagonalDescription

/-! ### Little Bloch space $\mathcal{B}_{0,c}(D, \ell_2)$ (`rem:littlebloch`) -/

section LittleBloch

/-- Matrix $\widetilde{B}$ carrying $1/\ln(k + 2)$ at position $(k, 2k)$ for $k \ge 1$. -/
@[expose] noncomputable def littleBlochB : UpperTriMatrix where
  toFun j m := if m = 2 * j then (((Real.log ((j : ℝ) + 2))⁻¹ : ℝ) : ℂ) else 0
  upper_tri' j m h := ite_eq_right (fun hm ↦ by
    have hm' : (m : ℕ) = 2 * (j : ℕ) := by
      simpa [PNat.mul_coe] using congrArg (fun z : ℕ+ ↦ (z : ℕ)) hm
    have hj : (m : ℕ) < (j : ℕ) := h
    omega)

@[simp, grind =]
lemma littleBlochB_apply (j m : ℕ+) :
    littleBlochB j m = if m = 2 * j then (((Real.log ((j : ℝ) + 2))⁻¹ : ℝ) : ℂ) else 0 := rfl

/-- Matrix $\widetilde{A}$ carrying $\ln(k + 2) / k$ at position $(k, 2k)$ for $k \ge 1$. -/
@[expose] noncomputable def littleBlochA : UpperTriMatrix where
  toFun j m := if m = 2 * j then ((Real.log ((j : ℝ) + 2) / (j : ℝ) : ℝ) : ℂ) else 0
  upper_tri' j m h := ite_eq_right (fun hm ↦ by
    have hm' : (m : ℕ) = 2 * (j : ℕ) := by
      simpa [PNat.mul_coe] using congrArg (fun z : ℕ+ ↦ (z : ℕ)) hm
    have hj : (m : ℕ) < (j : ℕ) := h
    omega)

@[simp, grind =]
lemma littleBlochA_apply (j m : ℕ+) :
    littleBlochA j m =
      if m = 2 * j then ((Real.log ((j : ℝ) + 2) / (j : ℝ) : ℝ) : ℂ) else 0 := rfl

/-- Row-1 companion $\widetilde{A}^{(2)}$ carrying $\ln(k + 2) / k$ at position $(1, 1 + k)$. -/
@[expose] noncomputable def littleBlochA2 : UpperTriMatrix where
  toFun j m := if (j : ℕ) = 1 ∧ 2 ≤ (m : ℕ) then
      ((Real.log ((((m : ℕ) - 1 : ℕ) : ℝ) + 2) / (((m : ℕ) - 1 : ℕ) : ℝ) : ℝ) : ℂ) else 0
  upper_tri' j m h := ite_eq_right (fun ⟨hj, _⟩ ↦ by
    have : (m : ℕ) < 1 := hj ▸ (by exact_mod_cast h)
    have := m.pos; omega)

@[simp, grind =]
lemma littleBlochA2_apply (j m : ℕ+) :
    littleBlochA2 j m = if (j : ℕ) = 1 ∧ 2 ≤ (m : ℕ) then
      ((Real.log ((((m : ℕ) - 1 : ℕ) : ℝ) + 2) / (((m : ℕ) - 1 : ℕ) : ℝ) : ℝ) : ℂ) else 0 := rfl

private lemma log_add_two_pos (j : ℕ+) : 0 < Real.log ((j : ℝ) + 2) := by
  have hj : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast j.pos
  exact Real.log_pos (by linarith)

private lemma littleBlochB_matDeriv_bound {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (K : ℕ) :
    opENorm (matDeriv littleBlochB r) ≤
      ENNReal.ofReal ((max ((1 - r ^ 2) * ((K : ℝ) / Real.log 3))
        (2 / Real.log ((K : ℝ) + 2))) / (1 - r ^ 2)) := by
  have h1r : 0 < 1 - r ^ 2 := by nlinarith [hr0, hr1]
  have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hlogK : 0 < Real.log ((K : ℝ) + 2) := Real.log_pos (by linarith [Nat.cast_nonneg (α := ℝ) K])
  set B_bd : ℝ := max ((1 - r ^ 2) * ((K : ℝ) / Real.log 3)) (2 / Real.log ((K : ℝ) + 2))
  have hB_nn : 0 ≤ B_bd := le_trans (by positivity) (le_max_right _ _)
  refine opENorm_doubleIdx_le
    (fun j ↦ ((j : ℂ) * (r : ℂ) ^ ((j : ℕ) - 1)) * (((Real.log ((j : ℝ) + 2))⁻¹ : ℝ) : ℂ))
    (fun j m ↦ ?_) (by positivity) (fun j ↦ ?_)
  · rw [matDeriv_def]
    by_cases hjm : (j : ℕ) < (m : ℕ)
    · rw [ite_eq_left hjm, littleBlochB_apply]
      by_cases hm2 : m = 2 * j
      · have hj_eq : (m : ℕ) - (j : ℕ) = (j : ℕ) := by
          have hm' : (m : ℕ) = 2 * (j : ℕ) := by
            simpa [PNat.mul_coe] using congrArg (fun z : ℕ+ ↦ (z : ℕ)) hm2
          omega
        rw [ite_eq_left hm2, ite_eq_left hm2, hj_eq]; ring
      · rw [ite_eq_right hm2, ite_eq_right hm2, mul_zero, zero_mul]
    · rw [ite_eq_right hjm]
      have hm2 : m ≠ 2 * j := fun hm ↦ hjm (by
        have hm' : (m : ℕ) = 2 * (j : ℕ) := by
          simpa [PNat.mul_coe] using congrArg (fun z : ℕ+ ↦ (z : ℕ)) hm
        have := j.pos; omega)
      rw [ite_eq_right hm2]
  · rw [norm_mul, norm_mul, Complex.norm_natCast, norm_pow, Complex.norm_real,
      Complex.norm_real, Real.norm_of_nonneg hr0,
      Real.norm_of_nonneg (inv_nonneg.mpr (log_add_two_pos j).le), le_div_iff₀ h1r]
    have hlogj : Real.log 3 ≤ Real.log ((j : ℝ) + 2) := by
      apply Real.log_le_log (by norm_num)
      have hj1 : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast j.pos
      linarith
    by_cases hjK : (j : ℕ) ≤ K
    · have hjr : (j : ℝ) ≤ (K : ℝ) := by exact_mod_cast hjK
      have hpow1 : r ^ ((j : ℕ) - 1) ≤ 1 := pow_le_one₀ hr0 hr1.le
      calc ((j : ℝ) * r ^ ((j : ℕ) - 1) * (Real.log ((j : ℝ) + 2))⁻¹) * (1 - r ^ 2)
          ≤ (K : ℝ) * 1 * (Real.log 3)⁻¹ * (1 - r ^ 2) := by
            have hinv : (Real.log ((j : ℝ) + 2))⁻¹ ≤ (Real.log 3)⁻¹ :=
              inv_anti₀ hlog3 hlogj
            have h1 : (j : ℝ) * r ^ ((j : ℕ) - 1) ≤ (K : ℝ) * 1 :=
              mul_le_mul hjr hpow1 (by positivity) (Nat.cast_nonneg _)
            have hlog_nn : 0 ≤ (Real.log ((j : ℝ) + 2))⁻¹ := inv_nonneg.mpr (log_add_two_pos j).le
            gcongr
        _ = (1 - r ^ 2) * ((K : ℝ) / Real.log 3) := by ring
        _ ≤ B_bd := le_max_left _ _
    · have hj_gt : K < (j : ℕ) := not_le.mp hjK
      have hlogKj : Real.log ((K : ℝ) + 2) ≤ Real.log ((j : ℝ) + 2) := by
        apply Real.log_le_log (by linarith [Nat.cast_nonneg (α := ℝ) K])
        have : ((K : ℝ) + 1) ≤ (j : ℝ) := by exact_mod_cast hj_gt
        linarith
      have hinv : (Real.log ((j : ℝ) + 2))⁻¹ ≤ (Real.log ((K : ℝ) + 2))⁻¹ :=
        inv_anti₀ hlogK hlogKj
      have h2 := one_sub_sq_mul_nat_mul_pow_le_two hr0 hr1 j.pos
      calc ((j : ℝ) * r ^ ((j : ℕ) - 1) * (Real.log ((j : ℝ) + 2))⁻¹) * (1 - r ^ 2)
          = ((1 - r ^ 2) * (j : ℝ) * r ^ ((j : ℕ) - 1)) * (Real.log ((j : ℝ) + 2))⁻¹ := by ring
        _ ≤ 2 * (Real.log ((K : ℝ) + 2))⁻¹ :=
            mul_le_mul h2 hinv (inv_nonneg.mpr (log_add_two_pos j).le) (by norm_num)
        _ = 2 / Real.log ((K : ℝ) + 2) := by rw [div_eq_mul_inv]
        _ ≤ B_bd := le_max_right _ _

lemma littleBlochB_mem_littleMatricialBloch : littleBlochB ∈ LittleMatricialBloch := by
  rw [mem_littleMatricialBloch_iff]
  have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hbloch : littleBlochB ∈ MatricialBloch := by
    rw [mem_matricialBloch_iff, blochENorm_def]
    have h0 : diagOpENorm littleBlochB 0 = 0 := by
      rw [diagOpENorm_eq_iSup_enorm]
      have heq : (fun l : ℕ+ ↦ ‖diagEntry littleBlochB 0 l‖ₑ) = fun _ ↦ 0 := funext fun l ↦ by
        rw [diagEntry_doubleIdx _ littleBlochB_apply, ite_eq_right l.pos.ne', eNorm_zero]
      rw [heq]; exact ciSup_const
    rw [h0, add_zero]
    refine (iSup_le fun r ↦ ?_).trans_lt (ENNReal.ofReal_lt_top (r := 2 / Real.log 2))
    have hbd : opENorm (matDeriv littleBlochB (r : ℝ)) ≤
        ENNReal.ofReal (max ((1 - (r : ℝ) ^ 2) * (0 / Real.log 3))
          (2 / Real.log (0 + 2)) / (1 - (r : ℝ) ^ 2)) := by
      simpa using littleBlochB_matDeriv_bound r.2.1 r.2.2 0
    have hmax : max ((1 - (r : ℝ) ^ 2) * (0 / Real.log 3)) (2 / Real.log (0 + 2)) =
        2 / Real.log 2 := by
      simp only [zero_div, mul_zero, zero_add]
      exact max_eq_right (div_nonneg (by norm_num) (Real.log_pos (by norm_num)).le)
    have h1r : 0 < 1 - (r : ℝ) ^ 2 := by nlinarith [r.2.1, r.2.2]
    calc ENNReal.ofReal (1 - (r : ℝ) ^ 2) * opENorm (matDeriv littleBlochB r)
        ≤ ENNReal.ofReal (1 - (r : ℝ) ^ 2) *
            ENNReal.ofReal (max ((1 - (r : ℝ) ^ 2) * (0 / Real.log 3))
              (2 / Real.log (0 + 2)) / (1 - (r : ℝ) ^ 2)) :=
            mul_le_mul_of_nonneg_left hbd zero_le
      _ = ENNReal.ofReal (2 / Real.log 2) := by
          rw [hmax, ← ENNReal.ofReal_mul h1r.le, mul_div_cancel₀ _ h1r.ne']
  refine ⟨hbloch, fun k ↦ exists_compact_diagMat_of_diagEntry_eq_zero k ⟨k + 1, fun l hl ↦ by
    rw [diagEntry_doubleIdx _ littleBlochB_apply, ite_eq_right (by omega)]⟩, ?_⟩
  · rw [Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    have hlim : Tendsto (fun K : ℕ ↦ 2 / Real.log ((K : ℝ) + 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (Real.tendsto_log_atTop.comp
          (tendsto_atTop_add_const_right atTop 2 tendsto_natCast_atTop_atTop))
    obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp hlim (ε / 2) (half_pos hε)
    have hK_lt : 2 / Real.log ((K : ℝ) + 2) < ε := by
      have hK0 : (0 : ℝ) ≤ (K : ℝ) := Nat.cast_nonneg K
      have hlogK : 0 < Real.log ((K : ℝ) + 2) := Real.log_pos (by linarith)
      have hKK := hK K le_rfl
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (by norm_num) hlogK.le)] at hKK
      linarith
    let M_K : ℝ := (K : ℝ) / Real.log 3 + 1
    have hMK_pos : 0 < M_K := by positivity
    let δ : ℝ := min (1 / 2) (ε / (2 * M_K))
    have hδ_pos : 0 < δ := lt_min (by norm_num) (by positivity)
    refine ⟨δ, hδ_pos, fun {r} hr_mem hr_dist ↦ ?_⟩
    have hr1 : r < 1 := hr_mem
    have hr0 : 0 ≤ r := by
      rw [Real.dist_eq, abs_lt] at hr_dist
      have : δ ≤ 1 / 2 := min_le_left _ _
      linarith
    have h1r : 0 < 1 - r ^ 2 := by nlinarith
    have h1r_lt : 1 - r ^ 2 < ε / M_K := by
      rw [Real.dist_eq, abs_lt] at hr_dist
      have h1 : 1 - r < δ := by linarith
      have h2 : δ ≤ ε / (2 * M_K) := min_le_right _ _
      calc 1 - r ^ 2 = (1 + r) * (1 - r) := by ring
        _ ≤ 2 * (1 - r) := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
        _ < 2 * (ε / (2 * M_K)) := mul_lt_mul_of_pos_left (h1.trans_le h2) (by norm_num)
        _ = ε / M_K := by field_simp [hMK_pos.ne']
    have hleft : (1 - r ^ 2) * ((K : ℝ) / Real.log 3) < ε := by
      calc (1 - r ^ 2) * ((K : ℝ) / Real.log 3)
          ≤ (1 - r ^ 2) * M_K := mul_le_mul_of_nonneg_left (by dsimp [M_K]; linarith) h1r.le
        _ < (ε / M_K) * M_K := mul_lt_mul_of_pos_right h1r_lt hMK_pos
        _ = ε := div_mul_cancel₀ _ hMK_pos.ne'
    have hop := littleBlochB_matDeriv_bound hr0 hr1 K
    have hreal : (opENorm (matDeriv littleBlochB r)).toReal ≤
        max ((1 - r ^ 2) * ((K : ℝ) / Real.log 3)) (2 / Real.log ((K : ℝ) + 2)) / (1 - r ^ 2) := by
      have hlogK_nn : 0 ≤ Real.log ((K : ℝ) + 2) :=
        (Real.log_pos (by have : (0 : ℝ) ≤ K := Nat.cast_nonneg K; linarith)).le
      have hmax_nn : 0 ≤ max ((1 - r ^ 2) * ((K : ℝ) / Real.log 3))
          (2 / Real.log ((K : ℝ) + 2)) / (1 - r ^ 2) :=
        div_nonneg (le_trans (div_nonneg (by norm_num) hlogK_nn) (le_max_right _ _)) h1r.le
      exact (ENNReal.toReal_le_of_le_ofReal hmax_nn hop)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg h1r.le ENNReal.toReal_nonneg)]
    calc (1 - r ^ 2) * (opENorm (matDeriv littleBlochB r)).toReal
        ≤ (1 - r ^ 2) * (max ((1 - r ^ 2) * ((K : ℝ) / Real.log 3))
            (2 / Real.log ((K : ℝ) + 2)) / (1 - r ^ 2)) := mul_le_mul_of_nonneg_left hreal h1r.le
      _ = max ((1 - r ^ 2) * ((K : ℝ) / Real.log 3)) (2 / Real.log ((K : ℝ) + 2)) :=
          mul_div_cancel₀ _ h1r.ne'
      _ < ε := max_lt hleft hK_lt

private lemma littleBlochA_ell21ENorm_lt_top :
    ell21ENorm (fun k : ℕ ↦
      if k = 0 then 0 else ENNReal.ofReal (Real.log ((k : ℝ) + 2) / (k : ℝ))) < ⊤ := by
  let x : ℕ → ℝ≥0∞ := fun k ↦
    if k = 0 then 0 else ENNReal.ofReal (Real.log ((k : ℝ) + 2) / (k : ℝ))
  change ell21ENorm x < ⊤
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hpos (n : ℕ) (hn : 0 < n) :
      (∑ k ∈ dyadicBlock n, x k ^ 2) ^ (1 / 2 : ℝ) ≤
        ENNReal.ofReal (((n : ℝ) + 2) * Real.log 2 * (Real.sqrt 2)⁻¹ ^ n) := by
    have hterm : ∀ k ∈ dyadicBlock n,
        x k ^ 2 ≤ ENNReal.ofReal ((((n : ℝ) + 2) * Real.log 2 / (2 : ℝ) ^ n) ^ 2) := by
      intro k hk
      have hk_mem := (dyadicBlock_of_pos hn ▸ Finset.mem_Ico).mp hk
      have hk_ge : 2 ^ n ≤ k := hk_mem.1
      have hk_lt : k < 2 ^ (n + 1) := hk_mem.2
      have hk_ne : k ≠ 0 := by linarith [Nat.one_le_two_pow (n := n)]
      have hk_pos : (0 : ℝ) < k := by exact_mod_cast Nat.pos_of_ne_zero hk_ne
      have hk2_le : (k : ℝ) + 2 ≤ (2 : ℝ) ^ (n + 2) := by
        have h1 : (k : ℝ) ≤ (2 : ℝ) ^ (n + 1) := by exact_mod_cast hk_lt.le
        have h2 : (2 : ℝ) ≤ (2 : ℝ) ^ (n + 1) := by
          exact_mod_cast (Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) (by omega : 1 ≤ n + 1))
        calc (k : ℝ) + 2 ≤ (2 : ℝ) ^ (n + 1) + (2 : ℝ) ^ (n + 1) := by linarith
          _ = (2 : ℝ) ^ (n + 2) := by rw [pow_succ]; ring
      have hlog_le : Real.log ((k : ℝ) + 2) ≤ ((n : ℝ) + 2) * Real.log 2 := by
        calc Real.log ((k : ℝ) + 2) ≤ Real.log ((2 : ℝ) ^ (n + 2)) :=
              Real.log_le_log (by positivity) hk2_le
          _ = (((n + 2 : ℕ) : ℝ) * Real.log 2) := Real.log_pow 2 (n + 2)
          _ = ((n : ℝ) + 2) * Real.log 2 := by push_cast; ring
      have hlog_nn : 0 ≤ Real.log ((k : ℝ) + 2) := (Real.log_pos (by linarith)).le
      have hval_le :
          Real.log ((k : ℝ) + 2) / (k : ℝ) ≤ ((n : ℝ) + 2) * Real.log 2 / (2 : ℝ) ^ n := by
        refine div_le_div₀ (by positivity) hlog_le (by positivity) ?_
        exact_mod_cast hk_ge
      dsimp [x]
      rw [ite_eq_right hk_ne, ← ENNReal.ofReal_pow (div_nonneg hlog_nn hk_pos.le)]
      exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (div_nonneg hlog_nn hk_pos.le) hval_le 2)
    have hsum : ∑ k ∈ dyadicBlock n, x k ^ 2 ≤
        ENNReal.ofReal ((((n : ℝ) + 2) * Real.log 2) ^ 2 / (2 : ℝ) ^ n) := by
      calc ∑ k ∈ dyadicBlock n, x k ^ 2
          ≤ ∑ _ ∈ dyadicBlock n, ENNReal.ofReal ((((n : ℝ) + 2) * Real.log 2 / (2 : ℝ) ^ n) ^ 2) :=
            Finset.sum_le_sum hterm
        _ = ENNReal.ofReal ((2 : ℝ) ^ n) *
              ENNReal.ofReal ((((n : ℝ) + 2) * Real.log 2 / (2 : ℝ) ^ n) ^ 2) := by
            rw [Finset.sum_const, card_dyadicBlock_of_pos hn, nsmul_eq_mul,
              ← ENNReal.ofReal_natCast, Nat.cast_pow, Nat.cast_ofNat]
        _ = ENNReal.ofReal ((2 : ℝ) ^ n * (((n : ℝ) + 2) * Real.log 2 / (2 : ℝ) ^ n) ^ 2) :=
            (ENNReal.ofReal_mul (by positivity)).symm
        _ = ENNReal.ofReal ((((n : ℝ) + 2) * Real.log 2) ^ 2 / (2 : ℝ) ^ n) := by
            congr 1; field_simp [(by positivity : (2 : ℝ) ^ n ≠ 0)]
    calc (∑ k ∈ dyadicBlock n, x k ^ 2) ^ (1 / 2 : ℝ)
        ≤ (ENNReal.ofReal ((((n : ℝ) + 2) * Real.log 2) ^ 2 / (2 : ℝ) ^ n)) ^ (1 / 2 : ℝ) :=
          ENNReal.rpow_le_rpow hsum (by norm_num)
      _ = ENNReal.ofReal (Real.sqrt ((((n : ℝ) + 2) * Real.log 2) ^ 2 / (2 : ℝ) ^ n)) := by
          rw [Real.sqrt_eq_rpow, ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num)]
      _ = ENNReal.ofReal (((n : ℝ) + 2) * Real.log 2 * (Real.sqrt 2)⁻¹ ^ n) := by
          congr 1
          have hsq : Real.sqrt ((2 : ℝ) ^ n) = Real.sqrt 2 ^ n := by
            rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_natCast,
              ← Real.rpow_mul (by norm_num), ← Real.rpow_mul (by norm_num), mul_comm]
          rw [Real.sqrt_div (by positivity), Real.sqrt_sq (by positivity), hsq, div_eq_mul_inv,
            inv_pow]
  have hsum_real : Summable fun n : ℕ ↦ ((n : ℝ) + 2) * Real.log 2 * (Real.sqrt 2)⁻¹ ^ n := by
    have hgeom : Summable fun n : ℕ ↦ (n : ℝ) * (Real.sqrt 2)⁻¹ ^ n := by
      have h1 : Summable fun n : ℕ ↦ (n : ℝ) ^ 1 * (Real.sqrt 2)⁻¹ ^ n := by
        refine summable_pow_mul_geometric_of_norm_lt_one 1 ?_
        rw [Real.norm_of_nonneg (by positivity)]
        exact inv_lt_one_of_one_lt₀ (by rw [Real.lt_sqrt (by norm_num)]; norm_num)
      exact h1.congr fun n ↦ by simp
    have hgeom0 : Summable fun n : ℕ ↦ (Real.sqrt 2)⁻¹ ^ n :=
      summable_geometric_of_lt_one (by positivity)
        (inv_lt_one_of_one_lt₀ (by rw [Real.lt_sqrt (by norm_num)]; norm_num))
    have hcomb := (hgeom.add (hgeom0.mul_left 2)).mul_left (Real.log 2)
    refine hcomb.congr fun n ↦ ?_; ring
  rw [ell21ENorm_def, tsum_eq_add_tsum_ite 0]
  refine ENNReal.add_lt_top.mpr ⟨?_, ?_⟩
  · rw [dyadicBlock_zero, Finset.sum_pair (by norm_num)]
    simp only [x, ↓reduceIte, one_ne_zero, Nat.cast_one]
    exact ENNReal.rpow_lt_top_of_nonneg (by norm_num) (by simp [ENNReal.ofReal_ne_top])
  · refine (CompleteLattice.summable.tsum_le_tsum
      (g := fun n : ℕ ↦ ENNReal.ofReal (((n : ℝ) + 2) * Real.log 2 * (Real.sqrt 2)⁻¹ ^ n))
      (fun n ↦ ?_) CompleteLattice.summable).trans_lt ?_
    · split_ifs with hn
      · exact zero_le
      · exact hpos n (Nat.pos_of_ne_zero hn)
    · rw [← ENNReal.ofReal_tsum_of_nonneg (fun n ↦ by positivity) hsum_real]
      exact ENNReal.ofReal_lt_top

lemma littleBlochA_mem_mS1 : littleBlochA ∈ MS1 := by
  rw [mem_MS1_iff, ms1ENorm_def]
  have hfun : (fun k : ℕ ↦ diagTraceENorm littleBlochA k) =
      fun k : ℕ ↦ if k = 0 then 0 else ENNReal.ofReal (Real.log ((k : ℝ) + 2) / (k : ℝ)) := by
    ext k
    rw [diagTraceENorm_eq_tsum_enorm]
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · have h0 : (fun l : ℕ+ ↦ ‖diagEntry littleBlochA 0 l‖ₑ) = fun _ ↦ 0 := funext fun l ↦ by
        rw [diagEntry_doubleIdx _ littleBlochA_apply, ite_eq_right l.pos.ne', eNorm_zero]
      simp [h0]
    · rw [ite_eq_right hk.ne']
      let kp : ℕ+ := ⟨k, hk⟩
      rw [tsum_eq_single kp]
      · have hkp : (kp : ℕ) = k := rfl
        rw [diagEntry_doubleIdx _ littleBlochA_apply, ite_eq_left hkp, ← ofReal_norm,
          Complex.norm_real,
          Real.norm_of_nonneg (div_nonneg (log_add_two_pos kp).le (by positivity))]
        rfl
      · intro l hl
        have hne : (l : ℕ) ≠ k := fun h ↦ hl (PNat.coe_inj.mp h)
        rw [diagEntry_doubleIdx _ littleBlochA_apply, ite_eq_right hne, eNorm_zero]
  change ell21ENorm (fun k : ℕ ↦ diagTraceENorm littleBlochA k) < ⊤
  rw [hfun]
  exact littleBlochA_ell21ENorm_lt_top

lemma mOneENorm_schurMul_littleBlochA_littleBlochB :
    mOneENorm (schurMul littleBlochA littleBlochB) = ⊤ := by
  rw [mOneENorm_def]
  have hsub : (∑' k : ℕ+, ‖((k : ℂ)⁻¹)‖ₑ) ≤
      ∑' p : ℕ+ × ℕ+, ‖(schurMul littleBlochA littleBlochB) p.1 p.2‖ₑ := by
    have hinj : Function.Injective (fun k : ℕ+ ↦ (k, 2 * k)) := fun a b h ↦ (Prod.ext_iff.mp h).1
    have heq : (fun k : ℕ+ ↦ ‖((k : ℂ)⁻¹)‖ₑ) =
        fun k : ℕ+ ↦ ‖(schurMul littleBlochA littleBlochB) k (2 * k)‖ₑ := funext fun k ↦ by
      rw [schurMul_apply, littleBlochA_apply, littleBlochB_apply, ite_eq_left rfl, ite_eq_left rfl]
      congr 1
      have hlog : Real.log ((k : ℝ) + 2) ≠ 0 := (log_add_two_pos k).ne'
      have hreal : (k : ℝ)⁻¹ = (Real.log ((k : ℝ) + 2) / (k : ℝ)) * (Real.log ((k : ℝ) + 2))⁻¹ := by
        field_simp [hlog]
      rw [← Complex.ofReal_mul, ← hreal]
      push_cast; rfl
    rw [heq]
    exact tsum_comp_le_tsum_of_injective hinj
      (fun p : ℕ+ × ℕ+ ↦ ‖(schurMul littleBlochA littleBlochB) p.1 p.2‖ₑ)
  rw [harmonic_tsum_enorm_eq_top] at hsub
  exact top_unique hsub

/-- Non-inclusion $\mathcal{M}_{S_1}(2, 1) \not\subset \mathcal{B}_{0,c}(D, \ell_2)^K$. -/
theorem ms1_not_subset_kotheDual_littleMatricialBloch :
    ¬ (MS1 ≤ kotheDual (LittleMatricialBloch : Set UpperTriMatrix)) := by
  intro hle
  have hmem := (mem_kotheDual_iff).mp (hle littleBlochA_mem_mS1)
  have hm1 := hmem littleBlochB littleBlochB_mem_littleMatricialBloch
  rw [mem_MOne_iff, mOneENorm_schurMul_littleBlochA_littleBlochB] at hm1
  exact lt_irrefl ⊤ hm1

lemma diagEntry_littleBlochA (k : ℕ) (l : ℕ+) :
    diagEntry littleBlochA k l =
      if (l : ℕ) = k then ((Real.log ((l : ℝ) + 2) / (l : ℝ) : ℝ) : ℂ) else 0 :=
  diagEntry_doubleIdx (fun j ↦ ((Real.log ((j : ℝ) + 2) / (j : ℝ) : ℝ) : ℂ))
    littleBlochA_apply k l

lemma diagEntry_littleBlochA2 (k : ℕ) (l : ℕ+) :
    diagEntry littleBlochA2 k l =
      if (l : ℕ) = 1 ∧ 1 ≤ k then ((Real.log ((k : ℝ) + 2) / (k : ℝ) : ℝ) : ℂ) else 0 := by
  rw [diagEntry_def, littleBlochA2_apply]
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have hlt : ¬ ((l : ℕ) = 1 ∧ 2 ≤ (shiftIndex l 0 : ℕ)) := fun ⟨hl, hm⟩ ↦ by
      rw [shiftIndex_coe] at hm; omega
    rw [ite_eq_right hlt]; simp
  · by_cases hl : (l : ℕ) = 1
    · have hm : 2 ≤ (shiftIndex l k : ℕ) := by rw [shiftIndex_coe]; omega
      rw [ite_eq_left ⟨hl, hm⟩, ite_eq_left ⟨hl, hk⟩, shiftIndex_coe, hl, Nat.add_sub_cancel_left]
    · simp [hl]

/-- Bijection between the $k$-th diagonals of $\widetilde{A}$ and $\widetilde{A}^{(2)}$. -/
lemma diagEntry_littleBlochA_perm_littleBlochA2 (k : ℕ) :
    ∃ σ : ℕ+ ≃ ℕ+, ∀ l : ℕ+, diagEntry littleBlochA k (σ l) = diagEntry littleBlochA2 k l :=
  diagEntry_perm_row1 (fun n ↦ ((Real.log ((n : ℝ) + 2) / (n : ℝ) : ℝ) : ℂ))
    diagEntry_littleBlochA diagEntry_littleBlochA2 k

lemma diagTraceENorm_littleBlochA2 (k : ℕ) :
    diagTraceENorm littleBlochA2 k =
      if k = 0 then 0 else ENNReal.ofReal (Real.log ((k : ℝ) + 2) / (k : ℝ)) := by
  rw [diagTraceENorm_eq_tsum_enorm]
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [diagEntry_littleBlochA2]
  · rw [ite_eq_right hk.ne', tsum_eq_single (1 : ℕ+)]
    · have hnn : 0 ≤ Real.log ((k : ℝ) + 2) / (k : ℝ) :=
        div_nonneg (Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) k])) (Nat.cast_nonneg k)
      rw [diagEntry_littleBlochA2, ite_eq_left ⟨rfl, hk⟩, ← ofReal_norm, Complex.norm_real,
        Real.norm_of_nonneg hnn]
    · intro l hl
      rw [diagEntry_littleBlochA2, ite_eq_right (fun h ↦ hl (PNat.coe_inj.mp h.1)), eNorm_zero]

lemma littleBlochA2_mem_mS1 : littleBlochA2 ∈ MS1 := by
  rw [mem_MS1_iff, ms1ENorm_def]
  change ell21ENorm (fun k : ℕ ↦ diagTraceENorm littleBlochA2 k) < ⊤
  simp_rw [diagTraceENorm_littleBlochA2]
  exact littleBlochA_ell21ENorm_lt_top

lemma littleBlochA2_mem_kotheDual_matricialBloch :
    littleBlochA2 ∈ kotheDual (MatricialBloch : Set UpperTriMatrix) := by
  refine mem_kotheDual_iff.mpr fun B hB ↦ ?_
  rw [mem_MOne_iff]
  have h := mOneENorm_schurMul_row1_le hB
    (fun k ↦ ((Real.log ((k : ℝ) + 2) / (k : ℝ) : ℝ) : ℂ)) littleBlochA2_apply
  have heq : (fun k : ℕ ↦ if k = 0 then 0 else ‖((Real.log ((k : ℝ) + 2) / (k : ℝ) : ℝ) : ℂ)‖ₑ) =
      fun k : ℕ ↦ if k = 0 then 0 else ENNReal.ofReal (Real.log ((k : ℝ) + 2) / (k : ℝ)) := by
    ext k; split_ifs with hk
    · rfl
    · have hnn : 0 ≤ Real.log ((k : ℝ) + 2) / (k : ℝ) :=
        div_nonneg (Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) k])) (Nat.cast_nonneg k)
      rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg hnn]
  rw [heq] at h
  exact h.trans_lt (ENNReal.mul_lt_top
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top littleBlochA_ell21ENorm_lt_top)
    (mem_matricialBloch_iff.mp hB))

lemma littleBlochA2_mem_kotheDual_littleMatricialBloch :
    littleBlochA2 ∈ kotheDual (LittleMatricialBloch : Set UpperTriMatrix) :=
  mem_kotheDual_iff.mpr fun B hB ↦
    (mem_kotheDual_iff.mp littleBlochA2_mem_kotheDual_matricialBloch) B
      (mem_littleMatricialBloch_iff.mp hB).1

/-- Verbatim transfer of the placement dichotomy to $\mathcal{B}_{0,c}(D, \ell_2)$:
$\widetilde{A}, \widetilde{A}^{(2)} \in \mathcal{M}_{S_1}(2, 1)$ have permuted diagonals,
$\widetilde{A} \notin \mathcal{B}_{0,c}(D, \ell_2)^K$ (witnessed by $\widetilde{B} \in
\mathcal{B}_{0,c}(D, \ell_2)$), while $\widetilde{A}^{(2)} \in \mathcal{B}_{0,c}(D, \ell_2)^K$.
-/
theorem littleBloch_dichotomy :
    (∀ k : ℕ, ∃ σ : ℕ+ ≃ ℕ+, ∀ l : ℕ+,
        diagEntry littleBlochA k (σ l) = diagEntry littleBlochA2 k l) ∧
      littleBlochA ∈ MS1 ∧ littleBlochA2 ∈ MS1 ∧
      littleBlochB ∈ LittleMatricialBloch ∧
      mOneENorm (schurMul littleBlochA littleBlochB) = ⊤ ∧
      littleBlochA ∉ kotheDual (LittleMatricialBloch : Set UpperTriMatrix) ∧
      littleBlochA2 ∈ kotheDual (LittleMatricialBloch : Set UpperTriMatrix) := by
  refine ⟨diagEntry_littleBlochA_perm_littleBlochA2, littleBlochA_mem_mS1,
    littleBlochA2_mem_mS1, littleBlochB_mem_littleMatricialBloch,
    mOneENorm_schurMul_littleBlochA_littleBlochB, fun hmem ↦ ?_,
    littleBlochA2_mem_kotheDual_littleMatricialBloch⟩
  have hm1 := (mem_kotheDual_iff).mp hmem littleBlochB littleBlochB_mem_littleMatricialBloch
  rw [mem_MOne_iff, mOneENorm_schurMul_littleBlochA_littleBlochB] at hm1
  exact lt_irrefl ⊤ hm1

end LittleBloch

end Papers.arxiv_2607_17846
