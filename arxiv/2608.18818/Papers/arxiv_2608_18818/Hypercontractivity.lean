module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiyu Hu, "Lonely Runners over Function
   Fields: Quantized Phase--Riesz product", arXiv:2608.18818, https://arxiv.org/abs/2608.18818.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_18818.Hypercontractivity.PhaseFourierBasis

import Mathlib.Analysis.Complex.Exponential
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Choose.Sum

/-!
# Uniform $q$-ary Hypercontractivity and Level Inequalities on Finite Vector Spaces

This module proves under standard Lean axioms the uniform $q$-ary hypercontractive inequality
on Hamming level subspaces $H_s \le (F^d \to \mathbb{C})$ and the resulting level-$s$ $L^2$
energy inequality for $[0, 1]$-valued functions on $F^d$ over an arbitrary finite field $F$.
It re-exports `Papers.arxiv_2608_18818.Hypercontractivity.PhaseFourierBasis`.

## Main declarations

* `Papers.arxiv_2608_18818.hypercontractiveConst`,
  `Papers.arxiv_2608_18818.uniformLpNorm_le_of_mem_hammingLevelSubspace`,
  `Papers.arxiv_2608_18818.exists_hypercontractive_bound`: uniform $q$-ary hypercontractivity
  on $H_s$ for all $r \ge 2$ and $s \ge 0$.
* `Papers.arxiv_2608_18818.levelConst`,
  `Papers.arxiv_2608_18818.uniformLpNorm_hammingLevelProj_sq_le`,
  `Papers.arxiv_2608_18818.uniformLpNorm_hammingLevelProj_sq_le_ite`,
  `Papers.arxiv_2608_18818.sum_norm_sq_phaseFourier_le`: level-$s$ $L^2$ energy bound for
  functions $F^d \to [0, 1]$ of mean $\mu$.
* `Papers.arxiv_2608_18818.zmodTwoAddChar`,
  `Papers.arxiv_2608_18818.nonvacuity_zmod_two_level_and_hypercontractive`: concrete
  non-vacuity witnesses on `(Fin 2 → ZMod 2)`.

## Source correspondence

* `Lonely_Runners_Function_Fields_Xiyu_Hu_v6.tex` (`arXiv:2608.18818v2`), Section 4,
  Subsection 4.2:
  - Lemma 4.3:
    `uniformLpNorm_le_of_mem_hammingLevelSubspace`, `exists_hypercontractive_bound`.
  - Lemma 4.4:
    `uniformLpNorm_hammingLevelProj_sq_le`, `uniformLpNorm_hammingLevelProj_sq_le_ite`,
    `sum_norm_sq_phaseFourier_le`.
-/

public section

namespace Papers.arxiv_2608_18818

/-! ### Uniform $q$-ary hypercontractivity -/

private theorem exp_le_one_add_two_mul {t : ℝ} (_ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 2) :
    Real.exp t ≤ 1 + 2 * t := by
  have hpos : 0 < 1 - t := by linarith
  have h1 : 1 - t ≤ Real.exp (-t) := by linarith [Real.add_one_le_exp (-t)]
  have h2 : (1 - t) * Real.exp t ≤ 1 :=
    (mul_le_mul_of_nonneg_right h1 (Real.exp_pos t).le).trans_eq
      (by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero])
  exact le_of_mul_le_mul_left (h2.trans (by nlinarith)) hpos

private theorem choose_two_mul_le (m : ℕ) :
    ∀ k : ℕ, (2 * m).choose (2 * k) ≤ m.choose k * (2 * m) ^ k
  | 0 => by simp
  | k + 1 => by
    have h1 := Nat.choose_succ_right_eq (2 * m) (2 * k + 1)
    have h2 := Nat.choose_succ_right_eq (2 * m) (2 * k)
    have h3 := Nat.choose_succ_right_eq m k
    have hlhs : (2 * m).choose (2 * (k + 1)) * ((2 * k + 1) * (2 * k + 2)) =
        (2 * m).choose (2 * k) * ((2 * m - 2 * k) * (2 * m - 2 * k - 1)) := by
      rw [show 2 * (k + 1) = 2 * k + 1 + 1 by omega]
      calc
        (2 * m).choose (2 * k + 1 + 1) * ((2 * k + 1) * (2 * k + 2))
          = (2 * m).choose (2 * k + 1 + 1) * (2 * k + 1 + 1) * (2 * k + 1) := by ring
        _ = (2 * m).choose (2 * k + 1) * (2 * m - (2 * k + 1)) * (2 * k + 1) := by rw [h1]
        _ = (2 * m).choose (2 * k + 1) * (2 * k + 1) * (2 * m - 2 * k - 1) := by
              rw [Nat.sub_add_eq]; ring
        _ = (2 * m).choose (2 * k) * ((2 * m - 2 * k) * (2 * m - 2 * k - 1)) := by rw [h2]; ring
    have hrhs : m.choose (k + 1) * (2 * m) ^ (k + 1) * ((2 * k + 1) * (2 * k + 2)) =
        m.choose k * (2 * m) ^ k * ((2 * m - 2 * k) * (2 * m * (2 * k + 1))) := by
      have hsub : 2 * (m - k) = 2 * m - 2 * k := by omega
      calc
        m.choose (k + 1) * (2 * m) ^ (k + 1) * ((2 * k + 1) * (2 * k + 2))
          = m.choose (k + 1) * (k + 1) * (2 * m) ^ k * (2 * (2 * m * (2 * k + 1))) := by ring
        _ = m.choose k * (m - k) * (2 * m) ^ k * (2 * (2 * m * (2 * k + 1))) := by rw [h3]
        _ = m.choose k * (2 * m) ^ k * ((2 * (m - k)) * (2 * m * (2 * k + 1))) := by ring
        _ = m.choose k * (2 * m) ^ k * ((2 * m - 2 * k) * (2 * m * (2 * k + 1))) := by rw [hsub]
    have hfac : (2 * m - 2 * k) * (2 * m - 2 * k - 1) ≤
        (2 * m - 2 * k) * (2 * m * (2 * k + 1)) :=
      Nat.mul_le_mul_left _ ((by omega : 2 * m - 2 * k - 1 ≤ 2 * m).trans
        (Nat.le_mul_of_pos_right _ (by positivity)))
    have hprod : (2 * m).choose (2 * (k + 1)) * ((2 * k + 1) * (2 * k + 2)) ≤
        m.choose (k + 1) * (2 * m) ^ (k + 1) * ((2 * k + 1) * (2 * k + 2)) := by
      rw [hlhs, hrhs]; exact Nat.mul_le_mul (choose_two_mul_le m k) hfac
    exact Nat.le_of_mul_le_mul_right hprod (by positivity)

private theorem even_binomial_bound (m : ℕ) (t : ℝ) :
    ((t + 1) ^ (2 * m) + (-t + 1) ^ (2 * m)) / 2 ≤ (1 + (2 * m : ℝ) * t ^ 2) ^ m := by
  have hexp1 := add_pow t 1 (2 * m)
  have hexp2 := add_pow (-t) 1 (2 * m)
  simp only [one_pow, mul_one] at hexp1 hexp2
  let S := (Finset.range (m + 1)).image (fun k ↦ 2 * k)
  have hsub : S ⊆ Finset.range (2 * m + 1) := fun j hj ↦ by
    simp only [S, Finset.mem_image, Finset.mem_range] at hj ⊢
    rcases hj with ⟨k, hk, rfl⟩; omega
  have hsum : ((t + 1) ^ (2 * m) + (-t + 1) ^ (2 * m)) / 2 =
      ∑ k ∈ Finset.range (m + 1), ((2 * m).choose (2 * k) : ℝ) * t ^ (2 * k) := by
    rw [hexp1, hexp2, ← Finset.sum_add_distrib]
    have hvanish : ∑ j ∈ Finset.range (2 * m + 1),
          (t ^ j * ((2 * m).choose j : ℝ) + (-t) ^ j * ((2 * m).choose j : ℝ)) =
        ∑ j ∈ S, (t ^ j * ((2 * m).choose j : ℝ) + (-t) ^ j * ((2 * m).choose j : ℝ)) := by
      symm; refine Finset.sum_subset hsub fun j hj hjS ↦ ?_
      have hodd : Odd j := by
        rw [Nat.odd_iff]; by_contra hmod; apply hjS
        simp only [S, Finset.mem_image, Finset.mem_range]
        refine ⟨j / 2, ?_, ?_⟩ <;> simp only [Finset.mem_range] at hj <;> omega
      rw [hodd.neg_pow]; ring
    rw [hvanish, Finset.sum_image (fun k _ l _ _ ↦ by omega), Finset.sum_div]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [(even_two_mul k).neg_pow t]; ring
  rw [hsum, add_comm 1 ((2 * m : ℝ) * t ^ 2), add_pow]; simp only [one_pow, mul_one]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  have hch : ((2 * m).choose (2 * k) : ℝ) ≤ (m.choose k : ℝ) * (2 * m : ℝ) ^ k := by
    exact_mod_cast choose_two_mul_le m k
  calc
    ((2 * m).choose (2 * k) : ℝ) * t ^ (2 * k)
      ≤ ((m.choose k : ℝ) * (2 * m : ℝ) ^ k) * (t ^ 2) ^ k := by
          rw [← pow_mul]; gcongr; exact even_two_mul k |>.pow_nonneg t
    _ = ((2 * m : ℝ) * t ^ 2) ^ k * (m.choose k : ℝ) := by rw [mul_pow]; ring

private noncomputable def realNoiseStep (q m : ℕ) : ℝ :=
  (1 / 8) * Real.sqrt (Real.log (2 * (q : ℝ)) / ((q : ℝ) * (m : ℝ)))

private theorem realNoise_mean_one_bound {Ω : Type*} [Fintype Ω] (hq : 2 ≤ Fintype.card Ω)
    {m : ℕ} (hm : 1 ≤ m) (h : Ω → ℝ) (hsum : ∑ x : Ω, h x = 0) :
    (Fintype.card Ω : ℝ)⁻¹ * ∑ x : Ω, (1 + realNoiseStep (Fintype.card Ω) m * h x) ^ (2 * m) ≤
      (1 + (Fintype.card Ω : ℝ)⁻¹ * ∑ x : Ω, (h x) ^ 2) ^ m := by
  set q := Fintype.card Ω
  set η := realNoiseStep q m
  have hq_pos : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
  have hq_ge2 : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hlog2q_pos : 0 < Real.log (2 * (q : ℝ)) := Real.log_pos (by linarith)
  have hη_nonneg : 0 ≤ η := by unfold η realNoiseStep; positivity
  have hη_sq : η ^ 2 = Real.log (2 * (q : ℝ)) / (64 * (q : ℝ) * (m : ℝ)) := by
    unfold η realNoiseStep; rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
  set v := (q : ℝ)⁻¹ * ∑ x : Ω, (h x) ^ 2
  have hv_nonneg : 0 ≤ v := mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  set σ := Real.sqrt v
  have hσ_nonneg : 0 ≤ σ := Real.sqrt_nonneg v
  have hσ_sq : σ ^ 2 = v := Real.sq_sqrt hv_nonneg
  by_cases hq2 : q = 2
  · let e : Fin 2 ≃ Ω := (Fintype.equivFinOfCardEq hq2).symm
    have hsum2 : h (e 0) + h (e 1) = 0 := by
      have := e.sum_comp h; rw [Fin.sum_univ_two] at this; linarith
    have he1 : h (e 1) = -h (e 0) := by linarith
    have hv2 : v = (h (e 0)) ^ 2 := by
      unfold v; rw [← e.sum_comp (fun x ↦ (h x) ^ 2), Fin.sum_univ_two, he1, hq2]; ring
    have hlhs2 : (q : ℝ)⁻¹ * ∑ x : Ω, (1 + η * h x) ^ (2 * m) =
        ((η * h (e 0) + 1) ^ (2 * m) + (-(η * h (e 0)) + 1) ^ (2 * m)) / 2 := by
      rw [← e.sum_comp (fun x ↦ (1 + η * h x) ^ (2 * m)), Fin.sum_univ_two, he1, hq2]; ring
    have hcoeff : (2 * m : ℝ) * η ^ 2 ≤ 1 := by
      rw [hη_sq, hq2]
      have hlog4 : Real.log (2 * (2 : ℝ)) ≤ 4 :=
        (Real.log_le_log (by positivity) (by linarith [Real.add_one_le_exp (4 : ℝ)])).trans_eq
          (Real.log_exp 4)
      have hdiv : Real.log (2 * (2 : ℝ)) / (64 * (2 : ℝ) * (m : ℝ)) ≤ 4 / (128 * (m : ℝ)) := by
        rw [show (64 : ℝ) * 2 * m = 128 * m by ring]
        exact div_le_div_of_nonneg_right hlog4 (by positivity)
      calc
        (2 * m : ℝ) * (Real.log (2 * (2 : ℝ)) / (64 * (2 : ℝ) * (m : ℝ)))
          ≤ (2 * m : ℝ) * (4 / (128 * (m : ℝ))) := by gcongr
        _ = 1 / 16 := by field_simp; norm_num
        _ ≤ 1 := by norm_num
    rw [hlhs2]
    exact (even_binomial_bound m (η * h (e 0))).trans
      ((le_of_eq (by rw [hv2]; ring :
          (1 + (2 * m : ℝ) * (η * h (e 0)) ^ 2) ^ m = (1 + (2 * m : ℝ) * η ^ 2 * v) ^ m)).trans
        (pow_le_pow_left₀ (by positivity) (by nlinarith) m))
  · have hq3_real : (3 : ℝ) ≤ q := by exact_mod_cast (by omega : 3 ≤ q)
    have hsup : ∀ x : Ω, |h x| ≤ Real.sqrt q * σ := fun x ↦ by
      have hx_sq : (h x) ^ 2 ≤ ∑ y : Ω, (h y) ^ 2 :=
        Finset.single_le_sum (fun y _ ↦ sq_nonneg (h y)) (Finset.mem_univ x)
      have hqv : ∑ y : Ω, (h y) ^ 2 = (Real.sqrt q * σ) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hq_pos.le, hσ_sq]; unfold v; field_simp
      rw [← abs_of_nonneg (by positivity : 0 ≤ Real.sqrt q * σ)]
      exact sq_le_sq.mp (hx_sq.trans_eq hqv)
    have hmom : ∀ k : ℕ, ∑ x : Ω, (h x) ^ (k + 2) ≤ (Real.sqrt q * σ) ^ (k + 2) := fun k ↦ by
      calc
        ∑ x : Ω, (h x) ^ (k + 2) ≤ ∑ x : Ω, (Real.sqrt q * σ) ^ k * (h x) ^ 2 :=
          Finset.sum_le_sum fun x _ ↦ (le_abs_self _).trans <|
            (by rw [abs_pow, pow_add, sq_abs] : |h x ^ (k + 2)| = |h x| ^ k * (h x) ^ 2).trans_le
              (by gcongr; exact hsup x)
        _ = (Real.sqrt q * σ) ^ k * ∑ x : Ω, (h x) ^ 2 := (Finset.mul_sum _ _ _).symm
        _ = (Real.sqrt q * σ) ^ (k + 2) := by
          have hv_sum : ∑ x : Ω, (h x) ^ 2 = (Real.sqrt q * σ) ^ 2 := by
            rw [mul_pow, Real.sq_sqrt hq_pos.le, hσ_sq]; unfold v; field_simp
          rw [hv_sum, ← pow_add]
    set α := η * Real.sqrt q
    have hα_nonneg : 0 ≤ α := by positivity
    have hα_sq : α ^ 2 = Real.log (2 * (q : ℝ)) / (64 * (m : ℝ)) := by
      unfold α; rw [mul_pow, Real.sq_sqrt hq_pos.le, hη_sq]; field_simp
    have hexp_split : ∀ x : Ω, (1 + η * h x) ^ (2 * m) =
        1 + (2 * m : ℝ) * η * h x +
          ∑ k ∈ Finset.range (2 * m - 1),
            ((2 * m).choose (k + 2) : ℝ) * (η * h x) ^ (k + 2) := fun x ↦ by
      rw [add_comm 1 (η * h x), add_pow, show 2 * m + 1 = 2 + (2 * m - 1) by omega,
        Finset.sum_range_add]
      simp only [one_pow, mul_one, Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
        pow_zero, Nat.choose_zero_right, Nat.cast_one, pow_one, Nat.choose_one_right,
        Nat.cast_mul, Nat.cast_ofNat]
      congr 1; · ring
      · exact Finset.sum_congr rfl fun k _ ↦ by rw [Nat.add_comm 2 k]; ring
    have havg_tail : (q : ℝ)⁻¹ * ∑ x : Ω, (1 + η * h x) ^ (2 * m) ≤
        1 + (q : ℝ)⁻¹ * ∑ k ∈ Finset.range (2 * m - 1),
          ((2 * m).choose (k + 2) : ℝ) * (α * σ) ^ (k + 2) := by
      simp_rw [hexp_split, Finset.sum_add_distrib]
      have hlin : ∑ x : Ω, (2 * m : ℝ) * η * h x = 0 := by
        simp_rw [mul_assoc, ← Finset.mul_sum, hsum, mul_zero]
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, hlin, add_zero, mul_add,
        inv_mul_cancel₀ hq_pos.ne', Finset.sum_comm]
      gcongr with k _
      have hfactor : ∑ i : Ω, ((2 * m).choose (k + 2) : ℝ) * (η * h i) ^ (k + 2) =
          ((2 * m).choose (k + 2) : ℝ) * η ^ (k + 2) * ∑ i : Ω, (h i) ^ (k + 2) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by rw [mul_pow]; ring
      rw [hfactor]
      calc
        ((2 * m).choose (k + 2) : ℝ) * η ^ (k + 2) * ∑ i : Ω, (h i) ^ (k + 2)
          ≤ ((2 * m).choose (k + 2) : ℝ) * η ^ (k + 2) * (Real.sqrt q * σ) ^ (k + 2) := by
              gcongr; exact hmom k
        _ = ((2 * m).choose (k + 2) : ℝ) * (α * σ) ^ (k + 2) := by
              unfold α; rw [mul_pow, mul_pow, mul_pow]; ring
    rw [← hσ_sq]
    by_cases hσ1 : 1 ≤ σ
    · have htail_le : ∑ k ∈ Finset.range (2 * m - 1),
            ((2 * m).choose (k + 2) : ℝ) * (α * σ) ^ (k + 2) ≤ (1 + α * σ) ^ (2 * m) := by
        rw [add_comm 1 (α * σ), add_pow, show 2 * m + 1 = 2 + (2 * m - 1) by omega,
          Finset.sum_range_add]
        simp only [one_pow, mul_one]
        have hnn : 0 ≤ ∑ x ∈ Finset.range 2, (α * σ) ^ x * ((2 * m).choose x : ℝ) :=
          Finset.sum_nonneg fun _ _ ↦ by positivity
        have heq : ∑ x ∈ Finset.range (2 * m - 1),
              (α * σ) ^ (2 + x) * ((2 * m).choose (2 + x) : ℝ) =
            ∑ k ∈ Finset.range (2 * m - 1),
              ((2 * m).choose (k + 2) : ℝ) * (α * σ) ^ (k + 2) :=
          Finset.sum_congr rfl fun k _ ↦ by rw [Nat.add_comm 2 k, mul_comm]
        linarith
      have hpow_cs : (1 + α * σ) ^ (2 * m) ≤ (1 + α ^ 2) ^ m * (1 + σ ^ 2) ^ m := by
        rw [pow_mul, ← mul_pow]
        exact pow_le_pow_left₀ (by positivity) (by nlinarith [sq_nonneg (α - σ)]) m
      have hα_pow : (1 + α ^ 2) ^ m ≤ (q : ℝ) / 2 := by
        have hpoly : 64 * (q : ℝ) ≤ (q : ℝ) ^ 5 := by
          have hid : (q : ℝ) ^ 5 - 64 * (q : ℝ) =
              ((q : ℝ) - 3) ^ 5 + 15 * ((q : ℝ) - 3) ^ 4 + 90 * ((q : ℝ) - 3) ^ 3 +
                270 * ((q : ℝ) - 3) ^ 2 + 341 * ((q : ℝ) - 3) + 51 := by ring
          have hsub_nn : 0 ≤ (q : ℝ) - 3 := by linarith
          have hdiff : 0 ≤ (q : ℝ) ^ 5 - 64 * (q : ℝ) := by rw [hid]; positivity
          linarith
        have hlog_le : Real.log (2 * (q : ℝ)) ≤ 5 * Real.log ((q : ℝ) / 2) :=
          (Real.log_le_log (by positivity) (by linarith : 2 * (q : ℝ) ≤ ((q : ℝ) / 2) ^ 5)).trans_eq
            (by rw [Real.log_pow]; norm_num)
        have hexp_le : (m : ℝ) * α ^ 2 ≤ Real.log ((q : ℝ) / 2) := by
          rw [hα_sq, show (m : ℝ) * (Real.log (2 * (q : ℝ)) / (64 * (m : ℝ))) =
            Real.log (2 * (q : ℝ)) / 64 by field_simp]
          linarith [Real.log_pos (by linarith : 1 < (q : ℝ) / 2)]
        calc
          (1 + α ^ 2) ^ m ≤ (Real.exp (α ^ 2)) ^ m :=
            pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (α ^ 2)]) m
          _ = Real.exp ((m : ℝ) * α ^ 2) := (Real.exp_nat_mul _ m).symm
          _ ≤ Real.exp (Real.log ((q : ℝ) / 2)) := Real.exp_le_exp.mpr hexp_le
          _ = (q : ℝ) / 2 := Real.exp_log (by positivity)
      have hX_ge2 : 2 ≤ (1 + σ ^ 2) ^ m :=
        ((pow_one (2 : ℝ)).symm.le.trans (pow_le_pow_right₀ (by norm_num) hm)).trans
          (pow_le_pow_left₀ (by norm_num) (by nlinarith) m)
      calc
        (q : ℝ)⁻¹ * ∑ x : Ω, (1 + η * h x) ^ (2 * m)
          ≤ 1 + (q : ℝ)⁻¹ * (1 + α * σ) ^ (2 * m) := havg_tail.trans (by gcongr)
        _ ≤ 1 + (q : ℝ)⁻¹ * ((1 + α ^ 2) ^ m * (1 + σ ^ 2) ^ m) := by gcongr
        _ ≤ 1 + (q : ℝ)⁻¹ * (((q : ℝ) / 2) * (1 + σ ^ 2) ^ m) := by gcongr
        _ = 1 + (1 / 2) * (1 + σ ^ 2) ^ m := by field_simp
        _ ≤ (1 + σ ^ 2) ^ m := by linarith
    · push Not at hσ1
      set y := 2 * (m : ℝ) * α * σ
      have hy_nonneg : 0 ≤ y := by positivity
      have hy_sq : y ^ 2 = (1 / 16) * Real.log (2 * (q : ℝ)) * ((m : ℝ) * σ ^ 2) := by
        unfold y
        rw [show (2 * (m : ℝ) * α * σ) ^ 2 = 4 * (m : ℝ) ^ 2 * α ^ 2 * σ ^ 2 by ring, hα_sq]
        field_simp; ring
      have htail_exp : ∑ k ∈ Finset.range (2 * m - 1),
            ((2 * m).choose (k + 2) : ℝ) * (α * σ) ^ (k + 2) ≤ y ^ 2 * Real.exp y := by
        calc
          ∑ k ∈ Finset.range (2 * m - 1),
              ((2 * m).choose (k + 2) : ℝ) * (α * σ) ^ (k + 2)
            ≤ ∑ k ∈ Finset.range (2 * m - 1), y ^ 2 * (y ^ k / (Nat.factorial k : ℝ)) := by
                refine Finset.sum_le_sum fun k _ ↦ ?_
                have hcb : ((2 * m).choose (k + 2) : ℝ) ≤
                    (2 * (m : ℝ)) ^ (k + 2) / (Nat.factorial (k + 2) : ℝ) := by
                  simpa using (Nat.choose_le_pow_div (k + 2) (2 * m) :
                    ((2 * m).choose (k + 2) : ℝ) ≤
                      ((2 * m : ℕ) ^ (k + 2) : ℝ) / (Nat.factorial (k + 2) : ℝ))
                have hfac : (Nat.factorial k : ℝ) ≤ (Nat.factorial (k + 2) : ℝ) := by
                  exact_mod_cast Nat.factorial_le (by omega)
                have hcb2 : ((2 * m).choose (k + 2) : ℝ) ≤
                    (2 * (m : ℝ)) ^ (k + 2) / (Nat.factorial k : ℝ) :=
                  hcb.trans (div_le_div_of_nonneg_left (by positivity)
                    (Nat.cast_pos.mpr (Nat.factorial_pos k)) hfac)
                calc
                  ((2 * m).choose (k + 2) : ℝ) * (α * σ) ^ (k + 2)
                    ≤ ((2 * (m : ℝ)) ^ (k + 2) / (Nat.factorial k : ℝ)) * (α * σ) ^ (k + 2) := by
                        gcongr
                  _ = y ^ 2 * (y ^ k / (Nat.factorial k : ℝ)) := by
                        unfold y; rw [div_mul_eq_mul_div, ← mul_pow, pow_add]; ring
          _ = y ^ 2 * ∑ k ∈ Finset.range (2 * m - 1), y ^ k / (Nat.factorial k : ℝ) :=
                (Finset.mul_sum _ _ _).symm
          _ ≤ y ^ 2 * Real.exp y := by
                gcongr; exact Real.sum_le_exp_of_nonneg hy_nonneg (2 * m - 1)
      by_cases hy_small : y ≤ (1 / 2) * Real.log q
      · have hexp_y : Real.exp y ≤ Real.sqrt q := by
          have hls : (1 / 2) * Real.log q = Real.log (Real.sqrt q) := by
            rw [Real.log_sqrt hq_pos.le]; ring
          exact (Real.exp_le_exp.mpr hy_small).trans_eq
            (by rw [hls, Real.exp_log (Real.sqrt_pos.mpr hq_pos)])
        have hlog_sqrt_bound : Real.log (2 * (q : ℝ)) ≤ 16 * Real.sqrt q := by
          have hquad := Real.quadratic_le_exp_of_nonneg (by positivity : 0 ≤ 16 * Real.sqrt q)
          have hsq : (16 * Real.sqrt q) ^ 2 / 2 = 128 * (q : ℝ) := by
            rw [mul_pow, Real.sq_sqrt hq_pos.le]; ring
          have h2q_exp : 2 * (q : ℝ) ≤ Real.exp (16 * Real.sqrt q) := by
            have : 0 ≤ 16 * Real.sqrt q := by positivity
            linarith
          exact (Real.log_le_log (by positivity) h2q_exp).trans_eq (Real.log_exp _)
        have hterm : (q : ℝ)⁻¹ * (y ^ 2 * Real.exp y) ≤ (m : ℝ) * σ ^ 2 := by
          have hsqrt_pos : 0 < Real.sqrt q := Real.sqrt_pos.mpr hq_pos
          calc
            (q : ℝ)⁻¹ * (y ^ 2 * Real.exp y)
              ≤ (q : ℝ)⁻¹ * (y ^ 2 * Real.sqrt q) := by gcongr
            _ = (Real.log (2 * (q : ℝ)) / (16 * Real.sqrt q)) * ((m : ℝ) * σ ^ 2) := by
                  rw [hy_sq]; nth_rw 1 [← Real.mul_self_sqrt hq_pos.le]; field_simp
            _ ≤ 1 * ((m : ℝ) * σ ^ 2) := by
                  gcongr; exact (div_le_one (by positivity)).mpr hlog_sqrt_bound
            _ = (m : ℝ) * σ ^ 2 := one_mul _
        have hbern : 1 + (m : ℝ) * σ ^ 2 ≤ (1 + σ ^ 2) ^ m := by
          have hge : (-2 : ℝ) ≤ σ ^ 2 := by nlinarith [sq_nonneg σ]
          simpa [mul_comm] using one_add_mul_le_pow hge m
        exact (havg_tail.trans (by gcongr)).trans ((by linarith :
          1 + (q : ℝ)⁻¹ * (y ^ 2 * Real.exp y) ≤ 1 + (m : ℝ) * σ ^ 2).trans hbern)
      · push Not at hy_small
        have hlogq_pos : 0 < Real.log q := Real.log_pos (by linarith)
        have hy_pos : 0 < y := by linarith
        have hlog2q_lt : Real.log (2 * (q : ℝ)) < 4 * y := by
          have hlog_sq : Real.log (2 * (q : ℝ)) ≤ 2 * Real.log q :=
            (Real.log_le_log (by positivity) (by nlinarith : 2 * (q : ℝ) ≤ (q : ℝ) ^ 2)).trans_eq
              (by rw [Real.log_pow]; norm_num)
          linarith
        have h2y_le : 2 * y ≤ (m : ℝ) * (σ ^ 2 / 2) := by
          have h16 : 16 * y ^ 2 ≤ (4 * y) * ((m : ℝ) * σ ^ 2) := by
            rw [show 16 * y ^ 2 = Real.log (2 * (q : ℝ)) * ((m : ℝ) * σ ^ 2) by linarith]; gcongr
          have h4y : 4 * y ≤ (m : ℝ) * σ ^ 2 :=
            le_of_mul_le_mul_left (by linarith : (4 * y) * (4 * y) ≤ (4 * y) * ((m : ℝ) * σ ^ 2))
              (by positivity)
          linarith
        have hexp_2y : Real.exp (2 * y) ≤ (1 + σ ^ 2) ^ m := by
          have hexp_σ : Real.exp (σ ^ 2 / 2) ≤ 1 + σ ^ 2 := by
            linarith [exp_le_one_add_two_mul (by positivity : 0 ≤ σ ^ 2 / 2) (by nlinarith)]
          calc
            Real.exp (2 * y) ≤ Real.exp ((m : ℝ) * (σ ^ 2 / 2)) := Real.exp_le_exp.mpr h2y_le
            _ = (Real.exp (σ ^ 2 / 2)) ^ m := Real.exp_nat_mul _ m
            _ ≤ (1 + σ ^ 2) ^ m := pow_le_pow_left₀ (by positivity) hexp_σ m
        have hy3 : y ^ 2 / 3 ≤ Real.exp y - 1 := by
          have hq2 := Real.quadratic_le_exp_of_nonneg hy_nonneg
          have hsq : 0 ≤ y ^ 2 / 6 := by positivity
          linarith
        have hq_inv3 : (q : ℝ)⁻¹ ≤ 1 / 3 := by
          rw [one_div]; exact inv_anti₀ (by norm_num) hq3_real
        have hstep_y : 1 + (q : ℝ)⁻¹ * (y ^ 2 * Real.exp y) ≤ Real.exp (2 * y) := by
          have hexp_ge1 : 1 ≤ Real.exp y := Real.one_le_exp hy_nonneg
          calc
            1 + (q : ℝ)⁻¹ * (y ^ 2 * Real.exp y)
              ≤ 1 + (1 / 3) * (y ^ 2 * Real.exp y) := by gcongr
            _ = 1 + (y ^ 2 / 3) * Real.exp y := by ring
            _ ≤ 1 + (Real.exp y - 1) * Real.exp y := by gcongr
            _ ≤ Real.exp y * Real.exp y := by linarith
            _ = Real.exp (2 * y) := by rw [← Real.exp_add]; ring_nf
        exact (havg_tail.trans (by gcongr)).trans (hstep_y.trans hexp_2y)

private noncomputable def realNoiseOp1 {Ω : Type*} [Fintype Ω] (η : ℝ) (f : Ω → ℝ) : Ω → ℝ :=
  fun x ↦ (Fintype.card Ω : ℝ)⁻¹ * (∑ y : Ω, f y) +
    η * (f x - (Fintype.card Ω : ℝ)⁻¹ * ∑ y : Ω, f y)

private theorem realNoiseOp1_hypercontractive {Ω : Type*} [Fintype Ω] (hq : 2 ≤ Fintype.card Ω)
    {m : ℕ} (hm : 1 ≤ m) (f : Ω → ℝ) :
    (Fintype.card Ω : ℝ)⁻¹ *
        ∑ x : Ω, (realNoiseOp1 (realNoiseStep (Fintype.card Ω) m) f x) ^ (2 * m) ≤
      ((Fintype.card Ω : ℝ)⁻¹ * ∑ x : Ω, (f x) ^ 2) ^ m := by
  set q := Fintype.card Ω
  set η := realNoiseStep q m
  have hq_pos : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
  have hq_ge2 : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hlog2q_pos : 0 < Real.log (2 * (q : ℝ)) := Real.log_pos (by linarith)
  set μ := (q : ℝ)⁻¹ * ∑ y : Ω, f y
  let h : Ω → ℝ := fun x ↦ f x - μ
  have hsum : ∑ x : Ω, h x = 0 := by
    simp only [h, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    change ∑ x : Ω, f x - (q : ℝ) * ((q : ℝ)⁻¹ * ∑ y : Ω, f y) = 0; field_simp; ring
  have horth : (q : ℝ)⁻¹ * ∑ x : Ω, (f x) ^ 2 = μ ^ 2 + (q : ℝ)⁻¹ * ∑ x : Ω, (h x) ^ 2 := by
    have hfx : ∀ x : Ω, (f x) ^ 2 = μ ^ 2 + 2 * μ * h x + (h x) ^ 2 := fun x ↦ by
      simp only [h]; ring
    simp_rw [hfx, Finset.sum_add_distrib, ← Finset.mul_sum, hsum, mul_zero, add_zero,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    change (q : ℝ)⁻¹ * ((q : ℝ) * μ ^ 2 + ∑ x : Ω, (h x) ^ 2) = _; field_simp
  change (q : ℝ)⁻¹ * ∑ x : Ω, (μ + η * h x) ^ (2 * m) ≤ _
  rw [horth]
  by_cases hμ : μ = 0
  · rw [hμ]; simp only [zero_add, zero_pow (by positivity : 2 ≠ 0)]
    set v := (q : ℝ)⁻¹ * ∑ x : Ω, (h x) ^ 2
    have hv_nn : 0 ≤ v := mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    have hq_eta_sq : (q : ℝ) * η ^ 2 = Real.log (2 * (q : ℝ)) / (64 * (m : ℝ)) := by
      have harg_nn : 0 ≤ Real.log (2 * (q : ℝ)) / ((q : ℝ) * (m : ℝ)) := by positivity
      unfold η realNoiseStep; rw [mul_pow, Real.sq_sqrt harg_nn]; field_simp; ring
    have hmom0 : (q : ℝ)⁻¹ * ∑ x : Ω, (h x) ^ (2 * m) ≤ (q : ℝ) ^ (m - 1) * v ^ m := by
      have hpt : ∀ x : Ω, (h x) ^ (2 * m) ≤ ((q : ℝ) * v) ^ (m - 1) * (h x) ^ 2 := fun x ↦ by
        have hx2 : (h x) ^ 2 ≤ (q : ℝ) * v := by
          have : ∑ y : Ω, (h y) ^ 2 = (q : ℝ) * v := by unfold v; field_simp
          exact (Finset.single_le_sum (fun y _ ↦ sq_nonneg (h y)) (Finset.mem_univ x)).trans_eq this
        calc
          (h x) ^ (2 * m) = ((h x) ^ 2) ^ (m - 1) * (h x) ^ 2 := by
            rw [← pow_mul, ← pow_add]; congr 1; omega
          _ ≤ ((q : ℝ) * v) ^ (m - 1) * (h x) ^ 2 :=
            mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (sq_nonneg _) hx2 _) (sq_nonneg _)
      calc
        (q : ℝ)⁻¹ * ∑ x : Ω, (h x) ^ (2 * m)
          ≤ (q : ℝ)⁻¹ * ∑ x : Ω, ((q : ℝ) * v) ^ (m - 1) * (h x) ^ 2 :=
              mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ ↦ hpt x)
                (inv_nonneg.mpr hq_pos.le)
        _ = (q : ℝ)⁻¹ * (((q : ℝ) * v) ^ (m - 1) * ∑ x : Ω, (h x) ^ 2) := by
              rw [← Finset.mul_sum]
        _ = (q : ℝ) ^ (m - 1) * (v ^ (m - 1) * v) := by unfold v; rw [mul_pow]; ring
        _ = (q : ℝ) ^ (m - 1) * v ^ m := by rw [← pow_succ]; congr 2; omega
    have hlog_pow : ((q : ℝ) * η ^ 2) ^ m ≤ q := by
      have hlog_le : Real.log (2 * (q : ℝ)) ≤ 2 * Real.log q :=
        (Real.log_le_log (by positivity) (by nlinarith : 2 * (q : ℝ) ≤ (q : ℝ) ^ 2)).trans_eq
          (by rw [Real.log_pow]; norm_num)
      have hlogq_nn : 0 ≤ Real.log q := Real.log_nonneg (by linarith)
      have hstep : (q : ℝ) * η ^ 2 ≤ Real.exp (Real.log q / (m : ℝ)) := by
        rw [hq_eta_sq]
        have h1 : Real.log (2 * (q : ℝ)) / (64 * (m : ℝ)) ≤ Real.log q / (m : ℝ) := by
          rw [div_le_div_iff₀ (by positivity) hm_pos]; nlinarith
        linarith [Real.add_one_le_exp (Real.log q / (m : ℝ))]
      calc
        ((q : ℝ) * η ^ 2) ^ m ≤ (Real.exp (Real.log q / (m : ℝ))) ^ m :=
          pow_le_pow_left₀ (by positivity) hstep m
        _ = q := by rw [← Real.exp_nat_mul, mul_div_cancel₀ _ hm_pos.ne', Real.exp_log hq_pos]
    calc
      (q : ℝ)⁻¹ * ∑ x : Ω, (η * h x) ^ (2 * m)
        = (η ^ 2) ^ m * ((q : ℝ)⁻¹ * ∑ x : Ω, (h x) ^ (2 * m)) := by
            simp_rw [mul_pow, ← Finset.mul_sum, pow_mul]; ring
      _ ≤ (η ^ 2) ^ m * ((q : ℝ) ^ (m - 1) * v ^ m) := by gcongr
      _ = (((q : ℝ) * η ^ 2) ^ m / (q : ℝ)) * v ^ m := by
            have hq_pow : (q : ℝ) ^ m = (q : ℝ) ^ (m - 1) * q := by
              nth_rw 1 [show m = (m - 1) + 1 by omega]; rw [pow_add, pow_one]
            rw [mul_pow (q : ℝ) (η ^ 2) m, hq_pow]; field_simp
      _ ≤ 1 * v ^ m := by gcongr; exact (div_le_one hq_pos).mpr hlog_pow
      _ = v ^ m := one_mul _
  · let h₁ : Ω → ℝ := fun x ↦ μ⁻¹ * h x
    have hsum₁ : ∑ x : Ω, h₁ x = 0 := by simp [h₁, ← Finset.mul_sum, hsum]
    have hscale := mul_le_mul_of_nonneg_left (realNoise_mean_one_bound hq hm h₁ hsum₁)
      (even_two_mul m |>.pow_nonneg μ)
    have hlhs : μ ^ (2 * m) * ((q : ℝ)⁻¹ * ∑ x : Ω, (1 + η * h₁ x) ^ (2 * m)) =
        (q : ℝ)⁻¹ * ∑ x : Ω, (μ + η * h x) ^ (2 * m) := by
      rw [← mul_assoc, mul_comm (μ ^ (2 * m)) (q : ℝ)⁻¹, mul_assoc, Finset.mul_sum]
      congr 1; refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [← mul_pow]; congr 1; simp only [h₁]; field_simp
    have hrhs : μ ^ (2 * m) * (1 + (q : ℝ)⁻¹ * ∑ x : Ω, (h₁ x) ^ 2) ^ m =
        (μ ^ 2 + (q : ℝ)⁻¹ * ∑ x : Ω, (h x) ^ 2) ^ m := by
      rw [pow_mul μ 2 m, ← mul_pow]; congr 1
      simp only [h₁, mul_pow, ← Finset.mul_sum]; field_simp
    linarith

private noncomputable def realNoiseOp {Ω : Type*} [Fintype Ω] (η : ℝ) :
    {d : ℕ} → ((Fin d → Ω) → ℝ) → (Fin d → Ω) → ℝ
  | 0, f => f
  | _ + 1, f => fun b ↦
      realNoiseOp1 η (fun x ↦ realNoiseOp η (fun y ↦ f (Fin.cons x y)) (Fin.tail b)) (b 0)

private theorem realNoiseOp_hypercontractive {Ω : Type*} [Fintype Ω] (hq : 2 ≤ Fintype.card Ω)
    {m : ℕ} (hm : 1 ≤ m) :
    ∀ (d : ℕ) (f : (Fin d → Ω) → ℝ),
      ((Fintype.card Ω : ℝ) ^ d)⁻¹ *
          ∑ b : Fin d → Ω, (realNoiseOp (realNoiseStep (Fintype.card Ω) m) f b) ^ (2 * m) ≤
        (((Fintype.card Ω : ℝ) ^ d)⁻¹ * ∑ b : Fin d → Ω, (f b) ^ 2) ^ m
  | 0, f => by
    rw [pow_zero, inv_one, one_mul, one_mul, Fintype.sum_subsingleton _ Fin.elim0,
      Fintype.sum_subsingleton _ Fin.elim0]
    simp [realNoiseOp, pow_mul]
  | d + 1, f => by
    let _ : Nonempty Ω := Fintype.card_pos_iff.mp (by omega)
    set q := Fintype.card Ω
    set η := realNoiseStep q m
    have hq_pos : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
    have hm_ge1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
    have hm_pos : (0 : ℝ) < m := zero_lt_one.trans_le hm_ge1
    let G : Ω → (Fin d → Ω) → ℝ := fun x y ↦ realNoiseOp η (fun y' ↦ f (Fin.cons x y')) y
    let e := Fin.consEquiv (fun _ : Fin (d + 1) ↦ Ω)
    have hlhs_decomp : ∑ b : Fin (d + 1) → Ω, (realNoiseOp η f b) ^ (2 * m) =
        ∑ y : Fin d → Ω, ∑ x : Ω, (realNoiseOp1 η (fun x' ↦ G x' y) x) ^ (2 * m) := by
      rw [← e.sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun x _ ↦ ?_
      have hb : realNoiseOp η f (e (x, y)) = realNoiseOp1 η (fun x' ↦ G x' y) x := rfl
      exact congrArg (· ^ (2 * m)) hb
    have h1D : ((q : ℝ) ^ (d + 1))⁻¹ * ∑ b : Fin (d + 1) → Ω, (realNoiseOp η f b) ^ (2 * m) ≤
        ((q : ℝ) ^ d)⁻¹ * ∑ y : Fin d → Ω, ((q : ℝ)⁻¹ * ∑ x : Ω, (G x y) ^ 2) ^ m := by
      have hfactor : ((q : ℝ) ^ (d + 1))⁻¹ *
            ∑ b : Fin (d + 1) → Ω, (realNoiseOp η f b) ^ (2 * m) =
          ((q : ℝ) ^ d)⁻¹ * ∑ y : Fin d → Ω,
            (q : ℝ)⁻¹ * ∑ x : Ω, (realNoiseOp1 η (fun x' ↦ G x' y) x) ^ (2 * m) := by
        rw [hlhs_decomp, pow_succ, mul_inv, ← Finset.mul_sum]; ring
      rw [hfactor]
      exact mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum fun y _ ↦ realNoiseOp1_hypercontractive hq hm (fun x' ↦ G x' y))
        (by positivity)
    have hcard_d : (Fintype.card (Fin d → Ω) : ℝ) = (q : ℝ) ^ d := by simp [q, Fintype.card_pi]
    let H : (Fin d → Ω) → ℂ := fun y ↦ (((q : ℝ)⁻¹ * ∑ x : Ω, (G x y) ^ 2 : ℝ) : ℂ)
    have hH_pow : uniformLpNorm (m : ℝ) H ^ m =
        ((q : ℝ) ^ d)⁻¹ * ∑ y : Fin d → Ω, ((q : ℝ)⁻¹ * ∑ x : Ω, (G x y) ^ 2) ^ m := by
      rw [← Real.rpow_natCast _ m, uniformLpNorm_rpow hm_pos, hcard_d]
      congr 1; refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [Complex.norm_of_nonneg
          (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)),
        Real.rpow_natCast]
    have hH_sum : H = fun y ↦ ∑ x : Ω, (((q : ℝ)⁻¹ * (G x y) ^ 2 : ℝ) : ℂ) := by
      ext y; simp [H, Finset.mul_sum]
    have hmink : uniformLpNorm (m : ℝ) H ≤
        ((q : ℝ) ^ (d + 1))⁻¹ * ∑ b : Fin (d + 1) → Ω, (f b) ^ 2 := by
      calc
        uniformLpNorm (m : ℝ) H
          ≤ ∑ x : Ω, uniformLpNorm (m : ℝ) (fun y ↦ (((q : ℝ)⁻¹ * (G x y) ^ 2 : ℝ) : ℂ)) := by
              rw [hH_sum]; exact uniformLpNorm_sum_le Finset.univ hm_ge1 _
        _ ≤ ∑ x : Ω, (q : ℝ)⁻¹ * (((q : ℝ) ^ d)⁻¹ * ∑ y : Fin d → Ω, (f (Fin.cons x y)) ^ 2) := by
              refine Finset.sum_le_sum fun x _ ↦ ?_
              have hih_rpow := Real.rpow_le_rpow
                (mul_nonneg (by positivity)
                  (Finset.sum_nonneg fun _ _ ↦ even_two_mul m |>.pow_nonneg _))
                (realNoiseOp_hypercontractive hq hm d (fun y ↦ f (Fin.cons x y)))
                (by positivity : 0 ≤ 1 / (m : ℝ))
              rw [← Real.rpow_natCast _ m,
                ← Real.rpow_mul (mul_nonneg (by positivity)
                  (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)),
                mul_one_div_cancel hm_pos.ne', Real.rpow_one] at hih_rpow
              have hnorm_x : uniformLpNorm (m : ℝ)
                    (fun y : Fin d → Ω ↦ (((q : ℝ)⁻¹ * (G x y) ^ 2 : ℝ) : ℂ)) =
                  (q : ℝ)⁻¹ * (((q : ℝ) ^ d)⁻¹ * ∑ y : Fin d → Ω, (G x y) ^ (2 * m)) ^
                    (1 / (m : ℝ)) := by
                have hsmul : (fun y : Fin d → Ω ↦ (((q : ℝ)⁻¹ * (G x y) ^ 2 : ℝ) : ℂ)) =
                    (((q : ℝ)⁻¹ : ℝ) : ℂ) • fun y : Fin d → Ω ↦ (((G x y) ^ 2 : ℝ) : ℂ) := by
                  ext y; simp
                rw [hsmul, uniformLpNorm_smul hm_pos,
                  Complex.norm_of_nonneg (by positivity : 0 ≤ (q : ℝ)⁻¹)]
                congr 1; rw [uniformLpNorm_def, hcard_d]; congr 2
                refine Finset.sum_congr rfl fun y _ ↦ ?_
                rw [Complex.norm_of_nonneg (sq_nonneg _), Real.rpow_natCast, ← pow_mul]
              rw [hnorm_x]; gcongr
        _ = ((q : ℝ) ^ (d + 1))⁻¹ * ∑ b : Fin (d + 1) → Ω, (f b) ^ 2 := by
              rw [← e.sum_comp (fun b ↦ (f b) ^ 2), Fintype.sum_prod_type]
              simp only [e, Fin.consEquiv_apply, ← Finset.mul_sum, pow_succ, mul_inv]; ring
    exact h1D.trans (hH_pow ▸ pow_le_pow_left₀ (uniformLpNorm_nonneg _ _) hmink m)

private noncomputable def complexNoiseOp1L {Ω : Type*} [Fintype Ω] (η : ℝ) :
    (Ω → ℂ) →ₗ[ℂ] (Ω → ℂ) where
  toFun f x := ((Fintype.card Ω : ℂ)⁻¹ * ∑ y : Ω, f y) +
    (η : ℂ) * (f x - (Fintype.card Ω : ℂ)⁻¹ * ∑ y : Ω, f y)
  map_add' f g := by ext x; simp only [Pi.add_apply, Finset.sum_add_distrib]; ring
  map_smul' c f := by
    ext x; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, ← Finset.mul_sum]; ring

private noncomputable def complexNoiseOpL {Ω : Type*} [Fintype Ω] (η : ℝ) :
    (d : ℕ) → ((Fin d → Ω) → ℂ) →ₗ[ℂ] ((Fin d → Ω) → ℂ)
  | 0 => LinearMap.id
  | d + 1 =>
    { toFun := fun f b ↦
        complexNoiseOp1L η (fun x ↦ complexNoiseOpL η d (fun y ↦ f (Fin.cons x y)) (Fin.tail b))
          (b 0)
      map_add' := fun f g ↦ by
        ext b
        have hfg : (fun x ↦ complexNoiseOpL η d
              (fun y ↦ f (Fin.cons x y) + g (Fin.cons x y)) (Fin.tail b)) =
            (fun x ↦ complexNoiseOpL η d (fun y ↦ f (Fin.cons x y)) (Fin.tail b)) +
            (fun x ↦ complexNoiseOpL η d (fun y ↦ g (Fin.cons x y)) (Fin.tail b)) :=
          funext fun x ↦ congrFun ((complexNoiseOpL η d).map_add
            (fun y ↦ f (Fin.cons x y)) (fun y ↦ g (Fin.cons x y))) (Fin.tail b)
        exact congrFun ((complexNoiseOp1L η).map_add _ _) (b 0) |>.symm ▸ congrArg
          (fun u ↦ complexNoiseOp1L η u (b 0)) hfg
      map_smul' := fun c f ↦ by
        ext b
        have hcf : (fun x ↦ complexNoiseOpL η d (fun y ↦ c • f (Fin.cons x y)) (Fin.tail b)) =
            c • fun x ↦ complexNoiseOpL η d (fun y ↦ f (Fin.cons x y)) (Fin.tail b) :=
          funext fun x ↦ congrFun ((complexNoiseOpL η d).map_smul c
            (fun y ↦ f (Fin.cons x y))) (Fin.tail b)
        exact congrFun ((complexNoiseOp1L η).map_smul c _) (b 0) |>.symm ▸ congrArg
          (fun u ↦ complexNoiseOp1L η u (b 0)) hcf }

private theorem complexNoiseOp1L_re {Ω : Type*} [Fintype Ω] (η : ℝ) (f : Ω → ℂ) (x : Ω) :
    (complexNoiseOp1L η f x).re = realNoiseOp1 η (fun y ↦ (f y).re) x := by
  have hq : ((Fintype.card Ω : ℂ)⁻¹ * ∑ y : Ω, f y).re =
      (Fintype.card Ω : ℝ)⁻¹ * ∑ y : Ω, (f y).re := by
    rw [show (Fintype.card Ω : ℂ)⁻¹ = (((Fintype.card Ω : ℝ)⁻¹ : ℝ) : ℂ) by push_cast; rfl,
      Complex.re_ofReal_mul, Complex.re_sum]
  simp [complexNoiseOp1L, realNoiseOp1, hq]

private theorem complexNoiseOp1L_im {Ω : Type*} [Fintype Ω] (η : ℝ) (f : Ω → ℂ) (x : Ω) :
    (complexNoiseOp1L η f x).im = realNoiseOp1 η (fun y ↦ (f y).im) x := by
  have hq : ((Fintype.card Ω : ℂ)⁻¹ * ∑ y : Ω, f y).im =
      (Fintype.card Ω : ℝ)⁻¹ * ∑ y : Ω, (f y).im := by
    rw [show (Fintype.card Ω : ℂ)⁻¹ = (((Fintype.card Ω : ℝ)⁻¹ : ℝ) : ℂ) by push_cast; rfl,
      Complex.im_ofReal_mul, Complex.im_sum]
  simp [complexNoiseOp1L, realNoiseOp1, hq]

private theorem complexNoiseOpL_re {Ω : Type*} [Fintype Ω] (η : ℝ) :
    ∀ (d : ℕ) (f : (Fin d → Ω) → ℂ) (b : Fin d → Ω),
      (complexNoiseOpL η d f b).re = realNoiseOp η (fun b' ↦ (f b').re) b
  | 0, _, _ => rfl
  | d + 1, f, b => by
    simp only [complexNoiseOpL, LinearMap.coe_mk, AddHom.coe_mk, realNoiseOp, complexNoiseOp1L_re]
    congr 2; ext x; exact complexNoiseOpL_re η d (fun y ↦ f (Fin.cons x y)) (Fin.tail b)

private theorem complexNoiseOpL_im {Ω : Type*} [Fintype Ω] (η : ℝ) :
    ∀ (d : ℕ) (f : (Fin d → Ω) → ℂ) (b : Fin d → Ω),
      (complexNoiseOpL η d f b).im = realNoiseOp η (fun b' ↦ (f b').im) b
  | 0, _, _ => rfl
  | d + 1, f, b => by
    simp only [complexNoiseOpL, LinearMap.coe_mk, AddHom.coe_mk, realNoiseOp, complexNoiseOp1L_im]
    congr 2; ext x; exact complexNoiseOpL_im η d (fun y ↦ f (Fin.cons x y)) (Fin.tail b)

private theorem complexNoiseOp1L_mulShift {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {ψ : AddChar F ℂ} (hψ : ψ ≠ 1) (η : ℝ) (u x : F) :
    complexNoiseOp1L η (fun z ↦ ψ (u * z)) x = (if u = 0 then 1 else (η : ℂ)) * ψ (u * x) := by
  by_cases hu : u = 0
  · subst hu
    have hq : (Fintype.card F : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    simp [complexNoiseOp1L, hq]
  · have hsum : ∑ z : F, ψ (u * z) = 0 := by
      simpa [AddChar.mulShift_apply] using
        AddChar.sum_eq_zero_of_ne_one (AddChar.IsPrimitive.of_ne_one hψ hu)
    simp [complexNoiseOp1L, hu, hsum]

private theorem complexNoiseOpL_phaseChar {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {ψ : AddChar F ℂ} (hψ : ψ ≠ 1) (η : ℝ) :
    ∀ {d : ℕ} (a : Fin d → F),
      complexNoiseOpL η d (phaseChar ψ a) = ((η : ℂ) ^ hammingNorm a) • phaseChar ψ a
  | 0, a => by rw [Subsingleton.elim a 0, hammingNorm_zero, pow_zero, one_smul]; rfl
  | d + 1, a => by
    ext b
    simp only [complexNoiseOpL, LinearMap.coe_mk, AddHom.coe_mk, Pi.smul_apply, smul_eq_mul]
    have hcons : ∀ x : F, (fun y : Fin d → F ↦ phaseChar ψ a (Fin.cons x y)) =
        ψ (a 0 * x) • phaseChar ψ (Fin.tail a) := fun x ↦ by
      ext y; nth_rw 1 [← Fin.cons_self_tail a]
      rw [phaseChar_cons, Pi.smul_apply, smul_eq_mul]
    have hinner : (fun x : F ↦ complexNoiseOpL η d (fun y ↦ phaseChar ψ a (Fin.cons x y))
          (Fin.tail b)) =
        ((η : ℂ) ^ hammingNorm (Fin.tail a) * phaseChar ψ (Fin.tail a) (Fin.tail b)) •
          fun x : F ↦ ψ (a 0 * x) := by
      ext x
      rw [hcons x, (complexNoiseOpL η d).map_smul, complexNoiseOpL_phaseChar hψ η (Fin.tail a)]
      simp only [Pi.smul_apply, smul_eq_mul]; ring
    rw [hinner, (complexNoiseOp1L η).map_smul, Pi.smul_apply, smul_eq_mul,
      complexNoiseOp1L_mulShift hψ η (a 0) (b 0)]
    have hhw : hammingNorm a = (if a 0 = 0 then 0 else 1) + hammingNorm (Fin.tail a) := by
      nth_rw 1 [← Fin.cons_self_tail a]; exact hammingNorm_cons (a 0) (Fin.tail a)
    have hpc : ψ (a 0 * b 0) * phaseChar ψ (Fin.tail a) (Fin.tail b) = phaseChar ψ a b := by
      simpa using (phaseChar_cons ψ (a 0) (b 0) (Fin.tail a) (Fin.tail b)).symm
    rw [hhw]; split_ifs with ha0
    · simp only [zero_add, one_mul]; rw [← hpc]; ring
    · rw [pow_add, pow_one, ← hpc]; ring

private theorem complexNoiseOpL_eq_smul_of_mem {F : Type*} [Field F] [Fintype F]
    {ψ : AddChar F ℂ} (hψ : ψ ≠ 1) (η : ℝ) {d s : ℕ} {g : (Fin d → F) → ℂ}
    (hg : g ∈ hammingLevelSubspace ψ d s) :
    complexNoiseOpL η d g = ((η : ℂ) ^ s) • g := by
  classical
  have hle : hammingLevelSubspace ψ d s ≤
      LinearMap.eqLocus (complexNoiseOpL η d) (((η : ℂ) ^ s) • LinearMap.id) := by
    rw [hammingLevelSubspace_def, Submodule.span_le]
    rintro _ ⟨a, rfl, rfl⟩
    exact complexNoiseOpL_phaseChar hψ η a
  exact hle hg

private theorem complexNoiseOpL_hypercontractive {F : Type*} [Field F] [Fintype F]
    {m : ℕ} (hm : 1 ≤ m) (d : ℕ) (g : (Fin d → F) → ℂ) :
    uniformLpNorm (2 * (m : ℝ)) (complexNoiseOpL (realNoiseStep (Fintype.card F) m) d g) ≤
      Real.sqrt 2 * uniformLpNorm 2 g := by
  have hq : 2 ≤ Fintype.card F := Fintype.one_lt_card
  set q := Fintype.card F
  set η := realNoiseStep q m
  have h2m_ge1 : 1 ≤ 2 * (m : ℝ) := by
    have : (1 : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  have h2m_pos : 0 < 2 * (m : ℝ) := zero_lt_one.trans_le h2m_ge1
  let U : (Fin d → F) → ℂ := fun b ↦ ((realNoiseOp η (fun b' ↦ (g b').re) b : ℝ) : ℂ)
  let V : (Fin d → F) → ℂ := fun b ↦ ((realNoiseOp η (fun b' ↦ (g b').im) b : ℝ) : ℂ)
  have hsplit : complexNoiseOpL η d g = U + Complex.I • V := by
    ext b; simp only [U, V, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_comm Complex.I]
    rw [← complexNoiseOpL_re, ← complexNoiseOpL_im]
    exact (Complex.re_add_im (complexNoiseOpL η d g b)).symm
  have htri : uniformLpNorm (2 * (m : ℝ)) (complexNoiseOpL η d g) ≤
      uniformLpNorm (2 * (m : ℝ)) U + uniformLpNorm (2 * (m : ℝ)) V := by
    rw [hsplit]
    exact (uniformLpNorm_add_le h2m_ge1 U (Complex.I • V)).trans_eq
      (by rw [uniformLpNorm_smul h2m_pos, Complex.norm_I, one_mul])
  have hcard_d : (Fintype.card (Fin d → F) : ℝ) = (q : ℝ) ^ d := by simp [q, Fintype.card_pi]
  have hreal_part : ∀ w : (Fin d → F) → ℝ,
      uniformLpNorm (2 * (m : ℝ)) (fun b ↦ ((realNoiseOp η w b : ℝ) : ℂ)) ≤
        uniformLpNorm 2 (fun b ↦ (w b : ℂ)) := fun w ↦ by
    have hhc := realNoiseOp_hypercontractive hq hm d w
    have hpow1 : uniformLpNorm (2 * (m : ℝ)) (fun b ↦ ((realNoiseOp η w b : ℝ) : ℂ)) ^ (2 * m) =
        ((q : ℝ) ^ d)⁻¹ * ∑ b : Fin d → F, (realNoiseOp η w b) ^ (2 * m) := by
      rw [← Real.rpow_natCast _ (2 * m), Nat.cast_mul, Nat.cast_ofNat,
        uniformLpNorm_rpow h2m_pos, hcard_d]
      congr 1; refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [Complex.norm_real, Real.norm_eq_abs, ← Nat.cast_ofNat, ← Nat.cast_mul,
        Real.rpow_natCast, (even_two_mul m).pow_abs]
    have hpow2 : (((q : ℝ) ^ d)⁻¹ * ∑ b : Fin d → F, (w b) ^ 2) ^ m =
        uniformLpNorm 2 (fun b ↦ (w b : ℂ)) ^ (2 * m) := by
      rw [pow_mul, uniformLpNorm_two_sq, uniformL2NormSq_def, hcard_d]; congr 2
      exact Finset.sum_congr rfl fun b _ ↦ by rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
    exact le_of_pow_le_pow_left₀ (by positivity : 2 * m ≠ 0) (uniformLpNorm_nonneg _ _)
      (hpow1.trans_le (hhc.trans_eq hpow2))
  set A := uniformLpNorm 2 (fun b ↦ ((g b).re : ℂ))
  set B := uniformLpNorm 2 (fun b ↦ ((g b).im : ℂ))
  have hAB_sq : A ^ 2 + B ^ 2 = uniformLpNorm 2 g ^ 2 := by
    rw [uniformLpNorm_two_sq, uniformLpNorm_two_sq, uniformLpNorm_two_sq, uniformL2NormSq_def,
      uniformL2NormSq_def, uniformL2NormSq_def, ← mul_add, ← Finset.sum_add_distrib]
    congr 1; refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    simpa [sq] using Complex.normSq_apply (g b) |>.symm.trans (Complex.normSq_eq_norm_sq (g b))
  have hAB_le : A + B ≤ Real.sqrt 2 * uniformLpNorm 2 g := by
    have hsq : (A + B) ^ 2 ≤ (Real.sqrt 2 * uniformLpNorm 2 g) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num), ← hAB_sq]; nlinarith [sq_nonneg (A - B)]
    nlinarith [sq_nonneg (A + B), uniformLpNorm_nonneg 2 (fun b ↦ ((g b).re : ℂ)),
      uniformLpNorm_nonneg 2 (fun b ↦ ((g b).im : ℂ)),
      mul_nonneg (by positivity : (0 : ℝ) ≤ Real.sqrt 2) (uniformLpNorm_nonneg 2 g)]
  exact htri.trans ((add_le_add (hreal_part _) (hreal_part _)).trans hAB_le)

/-- Explicit absolute constant $C = 16$ in the uniform $q$-ary hypercontractive inequality. -/
def hypercontractiveConst : ℝ := 16

/-- Unfolding identity for `hypercontractiveConst`. -/
theorem hypercontractiveConst_def : hypercontractiveConst = 16 := by rfl

/-- Positivity of `hypercontractiveConst`. -/
theorem hypercontractiveConst_pos : 0 < hypercontractiveConst := by
  unfold hypercontractiveConst; norm_num

/-- Uniform $q$-ary hypercontractivity on $H_s$: for every finite field $F$ of size $q$, every
nontrivial additive character $\psi$, every $r \ge 2$, every $s \ge 0$, and every $g \in H_s$,
$\|g\|_r \le (C \sqrt{q r / \log(2q)})^s \|g\|_2$. -/
theorem uniformLpNorm_le_of_mem_hammingLevelSubspace {F : Type*} [Field F] [Fintype F]
    {ψ : AddChar F ℂ} (hψ : ψ ≠ 1) {d s : ℕ} {r : ℝ} (hr : 2 ≤ r)
    {g : (Fin d → F) → ℂ} (hg : g ∈ hammingLevelSubspace ψ d s) :
    uniformLpNorm r g ≤
      (hypercontractiveConst *
          Real.sqrt ((Fintype.card F : ℝ) * r / Real.log (2 * (Fintype.card F : ℝ)))) ^ s *
        uniformLpNorm 2 g := by
  rcases eq_or_lt_of_le (Nat.zero_le s) with rfl | hs_pos
  · obtain ⟨c, rfl⟩ := exists_const_of_mem_hammingLevelSubspace_zero ψ hg
    simp [uniformLpNorm_const (by linarith : 0 < r), uniformLpNorm_const two_pos]
  · set q := Fintype.card F
    have hq : 2 ≤ q := Fintype.one_lt_card
    have hq_pos : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
    have hq_ge2 : (2 : ℝ) ≤ q := by exact_mod_cast hq
    have hlog_pos : 0 < Real.log (2 * (q : ℝ)) := Real.log_pos (by linarith)
    set m := Nat.ceil (r / 2)
    have hm1 : 1 ≤ m := Nat.ceil_pos.mpr (by linarith)
    have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm1
    have hr_le_2m : r ≤ 2 * (m : ℝ) := by linarith [Nat.le_ceil (r / 2)]
    have hm_le_r : (m : ℝ) ≤ r := by linarith [Nat.ceil_lt_add_one (by linarith : 0 ≤ r / 2)]
    set η := realNoiseStep q m
    have hη_pos : 0 < η := by unfold η realNoiseStep; positivity
    have heig := complexNoiseOpL_eq_smul_of_mem hψ η hg
    have hhc := complexNoiseOpL_hypercontractive hm1 d g
    rw [heig, uniformLpNorm_smul (by linarith : 0 < 2 * (m : ℝ)), norm_pow, Complex.norm_real,
      Real.norm_of_nonneg hη_pos.le] at hhc
    have hdiv : uniformLpNorm (2 * (m : ℝ)) g ≤ Real.sqrt 2 * (η⁻¹) ^ s * uniformLpNorm 2 g :=
      ((le_inv_mul_iff₀ (pow_pos hη_pos s)).mpr hhc).trans_eq (by rw [inv_pow]; ring)
    have hsqrt2 : Real.sqrt 2 ≤ (2 : ℝ) ^ s := by
      have hs2 : Real.sqrt 2 ≤ 2 := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]; exact Real.sqrt_le_sqrt (by norm_num)
      exact hs2.trans (le_self_pow₀ (by norm_num) (by omega))
    have hη_inv : 2 * η⁻¹ ≤
        hypercontractiveConst * Real.sqrt ((q : ℝ) * r / Real.log (2 * (q : ℝ))) := by
      have hinv_eq : 2 * η⁻¹ = 16 * Real.sqrt ((q : ℝ) * (m : ℝ) / Real.log (2 * (q : ℝ))) := by
        unfold η realNoiseStep
        rw [mul_inv, ← Real.sqrt_inv, inv_div]
        norm_num
        ring
      rw [hinv_eq, hypercontractiveConst_def]; gcongr
    calc
      uniformLpNorm r g
        ≤ Real.sqrt 2 * (η⁻¹) ^ s * uniformLpNorm 2 g :=
            (uniformLpNorm_mono (by linarith) hr_le_2m g).trans hdiv
      _ ≤ (2 : ℝ) ^ s * (η⁻¹) ^ s * uniformLpNorm 2 g := by
            gcongr; exact uniformLpNorm_nonneg 2 g
      _ = (2 * η⁻¹) ^ s * uniformLpNorm 2 g := by rw [← mul_pow]
      _ ≤ (hypercontractiveConst *
            Real.sqrt ((q : ℝ) * r / Real.log (2 * (q : ℝ)))) ^ s * uniformLpNorm 2 g := by
            gcongr; exact uniformLpNorm_nonneg 2 g

/-- Existential form of uniform $q$-ary hypercontractivity with an absolute constant $C > 0$. -/
theorem exists_hypercontractive_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ {F : Type*} [Field F] [Fintype F] {ψ : AddChar F ℂ}, ψ ≠ 1 →
      ∀ {d s : ℕ} {r : ℝ}, 2 ≤ r → ∀ {g : (Fin d → F) → ℂ},
        g ∈ hammingLevelSubspace ψ d s →
          uniformLpNorm r g ≤
            (C * Real.sqrt ((Fintype.card F : ℝ) * r / Real.log (2 * (Fintype.card F : ℝ)))) ^ s *
              uniformLpNorm 2 g :=
  ⟨hypercontractiveConst, hypercontractiveConst_pos,
    fun {_} [_] [_] {_} hψ {_ _ _} hr {_} hg ↦
      uniformLpNorm_le_of_mem_hammingLevelSubspace hψ hr hg⟩

/-! ### Level-$s$ $L^2$ energy inequality for $[0, 1]$-valued functions -/

/-- Explicit absolute constant $C = 2048$ in the $q$-ary Fourier level inequality. -/
def levelConst : ℝ := 2048

/-- Unfolding identity for `levelConst`. -/
theorem levelConst_def : levelConst = 2048 := by rfl

/-- Positivity of `levelConst`. -/
theorem levelConst_pos : 0 < levelConst := by unfold levelConst; norm_num

/-- Level-$s$ $L^2$ energy bound for $[0, 1]$-valued functions on $F^d$ of mean $\mu$:
for every $s \ge 1$, $\|P_s F_0\|_2^2 \le \mu^2 (C \frac{q}{\log(2q)} \log(e / \mu))^s$
(which evaluates to $0$ when $\mu = 0$ since $0^2 = 0$). -/
theorem uniformLpNorm_hammingLevelProj_sq_le {F : Type*} [Field F] [Fintype F]
    {ψ : AddChar F ℂ} (hψ : ψ ≠ 1) {d s : ℕ} (hs : 1 ≤ s)
    {F₀ : (Fin d → F) → ℝ} (hF₀ : ∀ b, 0 ≤ F₀ b ∧ F₀ b ≤ 1) :
    let μ : ℝ := ((Fintype.card F : ℝ) ^ d)⁻¹ * ∑ b, F₀ b
    uniformLpNorm 2 (hammingLevelProj ψ d s (fun b ↦ (F₀ b : ℂ))) ^ 2 ≤
      μ ^ 2 * (levelConst * ((Fintype.card F : ℝ) / Real.log (2 * (Fintype.card F : ℝ))) *
        Real.log (Real.exp 1 / μ)) ^ s := by
  intro μ
  set q := Fintype.card F
  have hq : 2 ≤ q := Fintype.one_lt_card
  have hq_pos : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have hqd_pos : (0 : ℝ) < (q : ℝ) ^ d := pow_pos hq_pos d
  have hq_ge2 : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hlog2q_pos : 0 < Real.log (2 * (q : ℝ)) := Real.log_pos (by linarith)
  have hcard_d : (Fintype.card (Fin d → F) : ℝ) = (q : ℝ) ^ d := by simp [q, Fintype.card_pi]
  have hμ_nonneg : 0 ≤ μ := mul_nonneg (by positivity) (Finset.sum_nonneg fun b _ ↦ (hF₀ b).1)
  have hμ_le_one : μ ≤ 1 := by
    have hsum_le : ∑ b : Fin d → F, F₀ b ≤ (q : ℝ) ^ d :=
      (Finset.sum_le_sum fun b _ ↦ (hF₀ b).2).trans_eq (by simp [q])
    exact (inv_mul_le_iff₀ hqd_pos).mpr (by simpa [q] using hsum_le)
  let G : (Fin d → F) → ℂ := fun b ↦ (F₀ b : ℂ)
  let g : (Fin d → F) → ℂ := hammingLevelProj ψ d s G
  change uniformLpNorm 2 g ^ 2 ≤ _
  rcases eq_or_lt_of_le hμ_nonneg with hμ0 | hμ_pos
  · have hsum0 : ∑ b : Fin d → F, F₀ b = 0 :=
      (mul_eq_zero.mp (hμ0.symm : ((q : ℝ) ^ d)⁻¹ * ∑ b, F₀ b = 0)).resolve_left
        (inv_ne_zero hqd_pos.ne')
    have hF0_eq : ∀ b, F₀ b = 0 := fun b ↦
      (Finset.sum_eq_zero_iff_of_nonneg (fun x _ ↦ (hF₀ x).1)).mp hsum0 b (Finset.mem_univ b)
    have hG0 : G = 0 := by ext b; simp [G, hF0_eq b]
    have hg0 : g = 0 := by simp [g, hG0]
    rw [hg0, ← hμ0, uniformLpNorm_zero two_pos]; simp
  · by_cases hg_zero : uniformLpNorm 2 g = 0
    · rw [hg_zero, zero_pow (by positivity)]
      have hlog_eμ : 0 ≤ Real.log (Real.exp 1 / μ) :=
        Real.log_nonneg ((one_le_div hμ_pos).mpr
          (hμ_le_one.trans (by linarith [Real.add_one_le_exp (1 : ℝ)])))
      have hconst_pos : 0 < levelConst := levelConst_pos
      positivity
    · have hg_pos : 0 < uniformLpNorm 2 g :=
        lt_of_le_of_ne (uniformLpNorm_nonneg 2 g) (Ne.symm hg_zero)
      have hlog_μ_nonpos : Real.log μ ≤ 0 := Real.log_nonpos hμ_pos.le hμ_le_one
      have hlog_eμ_eq : Real.log (Real.exp 1 / μ) = 1 - Real.log μ := by
        rw [Real.log_div (Real.exp_pos 1).ne' hμ_pos.ne', Real.log_exp]
      set r := 2 * Real.log (Real.exp 1 / μ)
      have hr_ge2 : 2 ≤ r := by unfold r; linarith
      have hr_gt1 : 1 < r := by linarith
      set p := r / (r - 1)
      have hconj : p.HolderConjugate r := (Real.HolderConjugate.conjExponent hr_gt1).symm
      have hp_gt1 : 1 < p := hconj.lt
      have hp_pos : 0 < p := hconj.pos
      have hGp_le : uniformLpNorm p G ≤ 2 * μ := by
        have hsum_p : ∑ b : Fin d → F, ‖G b‖ ^ p ≤ ∑ b : Fin d → F, F₀ b := by
          refine Finset.sum_le_sum fun b _ ↦ ?_
          rw [Complex.norm_of_nonneg (hF₀ b).1]
          rcases eq_or_lt_of_le (hF₀ b).1 with hb0 | hb_pos
          · rw [← hb0, Real.zero_rpow hp_pos.ne']
          · exact (Real.rpow_le_rpow_of_exponent_ge hb_pos (hF₀ b).2 hp_gt1.le).trans_eq
              (Real.rpow_one _)
        have hGp_μ : uniformLpNorm p G ≤ μ ^ (1 / p) := by
          rw [uniformLpNorm_def, hcard_d]
          exact Real.rpow_le_rpow
            (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ by positivity))
            (mul_le_mul_of_nonneg_left hsum_p (by positivity)) (by positivity)
        have h1p : 1 / p = 1 - 1 / r := by
          unfold p; have : r ≠ 0 := by linarith
          field_simp
        set t := -Real.log μ / r
        have ht0 : 0 ≤ t := div_nonneg (by linarith) (by linarith)
        have ht1 : t ≤ 1 / 2 := by
          unfold t r; rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
        have hμ_pow : μ ^ (1 / p) ≤ 2 * μ := by
          rw [h1p, Real.rpow_def_of_pos hμ_pos,
            show Real.log μ * (1 - 1 / r) = Real.log μ + t by unfold t; ring,
            Real.exp_add, Real.exp_log hμ_pos, mul_comm μ]
          exact mul_le_mul_of_nonneg_right
            ((exp_le_one_add_two_mul ht0 ht1).trans (by linarith)) hμ_pos.le
        exact hGp_μ.trans hμ_pow
      have hself_adj : uniformLpNorm 2 g ^ 2 ≤ uniformLpNorm p G * uniformLpNorm r g := by
        have hnorm_orth := congrArg (‖·‖)
          (inner_hammingLevelProj_eq_inner_of_mem hψ d s G (hammingLevelProj_mem ψ d s G))
        have hlhs_eq : ‖((q : ℂ) ^ d)⁻¹ * ∑ b : Fin d → F, g b * starRingEnd ℂ (g b)‖ =
            uniformLpNorm 2 g ^ 2 := by
          rw [uniformLpNorm_two_sq, uniformL2NormSq_def]
          rw [hcard_d, norm_mul, norm_inv, norm_pow, Complex.norm_natCast]; congr 1
          have hsum_c : (∑ b : Fin d → F, g b * starRingEnd ℂ (g b)) =
              ((∑ b : Fin d → F, ‖g b‖ ^ 2 : ℝ) : ℂ) := by
            rw [Complex.ofReal_sum]
            exact Finset.sum_congr rfl fun b _ ↦ by rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
          rw [hsum_c, Complex.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
        have hrhs_eq : ‖((q : ℂ) ^ d)⁻¹ * ∑ b : Fin d → F, G b * starRingEnd ℂ (g b)‖ =
            (Fintype.card (Fin d → F) : ℝ)⁻¹ * ‖∑ b : Fin d → F, G b * starRingEnd ℂ (g b)‖ := by
          rw [hcard_d, norm_mul, norm_inv, norm_pow, Complex.norm_natCast]
        change ‖((q : ℂ) ^ d)⁻¹ * ∑ b : Fin d → F, g b * starRingEnd ℂ (g b)‖ = _ at hnorm_orth
        rw [hlhs_eq, hrhs_eq] at hnorm_orth
        exact hnorm_orth.le.trans (uniformLpNorm_holder hconj G g)
      have hhc : uniformLpNorm r g ≤
          (hypercontractiveConst * Real.sqrt ((q : ℝ) * r / Real.log (2 * (q : ℝ)))) ^ s *
            uniformLpNorm 2 g :=
        uniformLpNorm_le_of_mem_hammingLevelSubspace hψ hr_ge2 (hammingLevelProj_mem ψ d s G)
      have hprod : uniformLpNorm 2 g ^ 2 ≤
          2 * μ * (hypercontractiveConst * Real.sqrt ((q : ℝ) * r / Real.log (2 * (q : ℝ)))) ^ s *
            uniformLpNorm 2 g := by
        calc
          uniformLpNorm 2 g ^ 2 ≤ uniformLpNorm p G * uniformLpNorm r g := hself_adj
          _ ≤ (2 * μ) * ((hypercontractiveConst *
                Real.sqrt ((q : ℝ) * r / Real.log (2 * (q : ℝ)))) ^ s * uniformLpNorm 2 g) :=
              mul_le_mul hGp_le hhc (uniformLpNorm_nonneg r g) (by positivity)
          _ = 2 * μ *
                (hypercontractiveConst * Real.sqrt ((q : ℝ) * r / Real.log (2 * (q : ℝ)))) ^ s *
                uniformLpNorm 2 g := by ring
      have hcancel : uniformLpNorm 2 g ≤
          2 * μ * (hypercontractiveConst *
            Real.sqrt ((q : ℝ) * r / Real.log (2 * (q : ℝ)))) ^ s :=
        le_of_mul_le_mul_right (by simpa [sq] using hprod) hg_pos
      have hsq_both := pow_le_pow_left₀ (uniformLpNorm_nonneg 2 g) hcancel 2
      have h2_pow : (4 : ℝ) ≤ 4 ^ s := le_self_pow₀ (by norm_num) (by omega)
      have hc_pos : 0 < hypercontractiveConst := hypercontractiveConst_pos
      calc
        uniformLpNorm 2 g ^ 2
          ≤ (2 * μ * (hypercontractiveConst *
              Real.sqrt ((q : ℝ) * r / Real.log (2 * (q : ℝ)))) ^ s) ^ 2 := hsq_both
        _ = μ ^ 2 * (4 * (hypercontractiveConst ^ 2 *
              ((q : ℝ) * r / Real.log (2 * (q : ℝ)))) ^ s) := by
              have hsq_base : ((hypercontractiveConst *
                  Real.sqrt ((q : ℝ) * r / Real.log (2 * (q : ℝ)))) ^ s) ^ 2 =
                  (hypercontractiveConst ^ 2 * ((q : ℝ) * r / Real.log (2 * (q : ℝ)))) ^ s := by
                rw [← pow_mul, mul_comm s 2, pow_mul, mul_pow, Real.sq_sqrt (by positivity)]
              rw [mul_pow, mul_pow, hsq_base]; ring
        _ ≤ μ ^ 2 * ((4 : ℝ) ^ s * (hypercontractiveConst ^ 2 *
              ((q : ℝ) * r / Real.log (2 * (q : ℝ)))) ^ s) := by gcongr
        _ = μ ^ 2 * (levelConst * ((q : ℝ) / Real.log (2 * (q : ℝ))) *
              Real.log (Real.exp 1 / μ)) ^ s := by
              rw [← mul_pow]; congr 2; unfold levelConst hypercontractiveConst r; ring

/-- Conditional `if μ = 0 then 0 else ...` formulation of the $q$-ary level inequality. -/
theorem uniformLpNorm_hammingLevelProj_sq_le_ite {F : Type*} [Field F] [Fintype F]
    {ψ : AddChar F ℂ} (hψ : ψ ≠ 1) {d s : ℕ} (hs : 1 ≤ s)
    {F₀ : (Fin d → F) → ℝ} (hF₀ : ∀ b, 0 ≤ F₀ b ∧ F₀ b ≤ 1) :
    let μ : ℝ := ((Fintype.card F : ℝ) ^ d)⁻¹ * ∑ b, F₀ b
    uniformLpNorm 2 (hammingLevelProj ψ d s (fun b ↦ (F₀ b : ℂ))) ^ 2 ≤
      if μ = 0 then 0
      else μ ^ 2 * (levelConst * ((Fintype.card F : ℝ) / Real.log (2 * (Fintype.card F : ℝ))) *
        Real.log (Real.exp 1 / μ)) ^ s := by
  intro μ
  have hmain := uniformLpNorm_hammingLevelProj_sq_le hψ hs hF₀
  dsimp only at hmain
  split_ifs with hμ0
  · simpa [μ, hμ0] using hmain
  · exact hmain

/-- Fourier-coefficient level-energy bound for $[0, 1]$-valued functions on $F^d$:
$\sum_{|a|_0 = s} \|\widehat{F_0}(a)\|^2 \le \mu^2 (C \frac{q}{\log(2q)} \log(e / \mu))^s$. -/
theorem sum_norm_sq_phaseFourier_le {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {ψ : AddChar F ℂ} (hψ : ψ ≠ 1) {d s : ℕ} (hs : 1 ≤ s)
    {F₀ : (Fin d → F) → ℝ} (hF₀ : ∀ b, 0 ≤ F₀ b ∧ F₀ b ≤ 1) :
    let μ : ℝ := ((Fintype.card F : ℝ) ^ d)⁻¹ * ∑ b, F₀ b
    ∑ a ∈ Finset.univ.filter (fun a ↦ hammingNorm a = s),
        ‖phaseFourier ψ (fun b ↦ (F₀ b : ℂ)) a‖ ^ 2 ≤
      μ ^ 2 * (levelConst * ((Fintype.card F : ℝ) / Real.log (2 * (Fintype.card F : ℝ))) *
        Real.log (Real.exp 1 / μ)) ^ s := by
  rw [← uniformLpNorm_two_hammingLevelProj_sq hψ d s (fun b ↦ (F₀ b : ℂ))]
  exact uniformLpNorm_hammingLevelProj_sq_le hψ hs hF₀

/-! ### Non-vacuity witnesses on finite prime fields -/

/-- Concrete nontrivial additive character on `ZMod 2` sending `x ↦ (-1) ^ x.val`. -/
def zmodTwoAddChar : AddChar (ZMod 2) ℂ :=
  AddChar.zmodChar 2 (ζ := (-1 : ℂ)) (by norm_num)

/-- `zmodTwoAddChar` is a nontrivial additive character on `ZMod 2`. -/
theorem zmodTwoAddChar_ne_one : zmodTwoAddChar ≠ 1 := by
  rw [AddChar.zmod_char_ne_one_iff]; unfold zmodTwoAddChar
  rw [AddChar.zmodChar_apply, ZMod.val_one]; norm_num

/-- Non-vacuity witness instantiating both the hypercontractive inequality and the level-energy
inequality on `(Fin 2 → ZMod 2)` with a non-constant indicator function. -/
theorem nonvacuity_zmod_two_level_and_hypercontractive :
    ∃ (ψ : AddChar (ZMod 2) ℂ) (g : (Fin 2 → ZMod 2) → ℂ) (F₀ : (Fin 2 → ZMod 2) → ℝ),
      ψ ≠ 1 ∧ g ∈ hammingLevelSubspace ψ 2 1 ∧ uniformLpNorm 2 g = 1 ∧
      (∀ b, 0 ≤ F₀ b ∧ F₀ b ≤ 1) ∧ 0 < ((Fintype.card (ZMod 2) : ℝ) ^ 2)⁻¹ * ∑ b, F₀ b ∧
      uniformLpNorm 4 g ≤
        (hypercontractiveConst *
            Real.sqrt ((Fintype.card (ZMod 2) : ℝ) * 4 /
              Real.log (2 * (Fintype.card (ZMod 2) : ℝ)))) ^ 1 *
          uniformLpNorm 2 g := by
  let a₀ : Fin 2 → ZMod 2 := Pi.single 0 1
  let g : (Fin 2 → ZMod 2) → ℂ := phaseChar zmodTwoAddChar a₀
  let F₀ : (Fin 2 → ZMod 2) → ℝ := fun b ↦ if b = 0 then 1 else 0
  have ha₀ : hammingNorm a₀ = 1 :=
    hammingNorm_single_of_ne_zero (0 : Fin 2) (one_ne_zero : (1 : ZMod 2) ≠ 0)
  have hg_mem : g ∈ hammingLevelSubspace zmodTwoAddChar 2 1 :=
    phaseChar_mem_hammingLevelSubspace zmodTwoAddChar ha₀
  have hg_norm : uniformLpNorm 2 g = 1 := by
    rw [uniformLpNorm_def]
    simp only [g, norm_phaseChar, Real.one_rpow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      mul_one]
    rw [inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero), Real.one_rpow]
  have hF₀_bounds : ∀ b, 0 ≤ F₀ b ∧ F₀ b ≤ 1 := fun b ↦ by
    dsimp [F₀]; split_ifs <;> constructor <;> norm_num
  have hμ_pos : 0 < ((Fintype.card (ZMod 2) : ℝ) ^ 2)⁻¹ * ∑ b, F₀ b := by
    have hsum : ∑ b : Fin 2 → ZMod 2, F₀ b = 1 := by simp [F₀]
    rw [hsum]; positivity
  refine ⟨zmodTwoAddChar, g, F₀, zmodTwoAddChar_ne_one, hg_mem, hg_norm, hF₀_bounds, hμ_pos, ?_⟩
  exact uniformLpNorm_le_of_mem_hammingLevelSubspace zmodTwoAddChar_ne_one (by norm_num) hg_mem

end Papers.arxiv_2608_18818
