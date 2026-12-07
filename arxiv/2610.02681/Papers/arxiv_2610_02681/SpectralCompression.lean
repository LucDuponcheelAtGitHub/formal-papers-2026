module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leyou Xu, Bo Zhou, "Positive discrepancy of
   graphs far from Turán graphs", arXiv:2610.02681 (v1), https://arxiv.org/abs/2610.02681v1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2610_02681.MatrixDefs
public import Papers.arxiv_2610_02681.SpectralTail

import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Low-Rank Positive Semidefinite Approximation

This module formalizes Proposition 3.3 of `arXiv:2610.02681v1` under
standard Lean axioms:

* `lowRankThreshold`: the explicit order threshold $N^*(\tau)$ depending on $\tau \in (0, 1)$.
* `exists_lowRank_posSemidef_approx_of_ge`, `exists_lowRank_posSemidef_approx` (Proposition 3.3):
  truncating the spectral decomposition of `C = A + R` at threshold `κ n` gives a rank-bounded
  PSD matrix `B` with `rk B ≤ 4 ((τ/1024)^4)^{-2}`, `‖B‖_op ≤ 2 n`, and `‖C - B‖_F^2 ≤ τ n^2`.
-/

public section

namespace Papers.arxiv_2610_02681

open scoped Matrix Real

private lemma le_of_sq_le_sq_nonneg {a b : ℝ} (hb : 0 ≤ b) (h : a ^ 2 ≤ b ^ 2) : a ≤ b := by
  by_cases ha : 0 ≤ a
  · exact le_of_pow_le_pow_left₀ (by decide) hb h
  · linarith

private lemma le_rpow_inv_nat {a b : ℝ} {k : ℕ} (ha : 0 ≤ a) (hk : k ≠ 0)
    (hab : a ^ k ≤ b) : a ≤ b ^ (1 / (k : ℝ)) := by
  have hb0 : 0 ≤ b := le_trans (pow_nonneg ha k) hab
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk
  have hpow : (b ^ (1 / (k : ℝ))) ^ k = b := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hb0, one_div_mul_cancel hk0, Real.rpow_one]
  rw [← hpow] at hab
  exact le_of_pow_le_pow_left₀ hk (Real.rpow_nonneg hb0 _) hab

/-! ### Proposition 3.3: Low-Rank Positive Semidefinite Approximation -/

/-- Explicit order threshold `N^*(τ)` used in low-rank spectral compression. -/
noncomputable def lowRankThreshold (τ : ℝ) : ℕ :=
  max appendixNStar
    (Nat.ceil (max ((τ / 1000) ^ (-20 : ℝ))
      (max ((16 / (τ / 1024) ^ 4) ^ 8) ((256 / τ) ^ 16))))

theorem lowRankThreshold_def (τ : ℝ) :
    lowRankThreshold τ =
      max appendixNStar
        (Nat.ceil (max ((τ / 1000) ^ (-20 : ℝ))
          (max ((16 / (τ / 1024) ^ 4) ^ 8) ((256 / τ) ^ 16)))) := by
  rfl

private lemma sum_subset_ge_le_eigTailSum {V : Type*} [Fintype V] [DecidableEq V]
    {C : Matrix V V ℝ} (hC : C.IsHermitian) {t : ℝ} (ht : 0 ≤ t)
    {S : Finset (Fin (Fintype.card V))} (hS : ∀ i ∈ S, t ≤ hC.eigenvalues₀ i) :
    ∑ i ∈ S, hC.eigenvalues₀ i ≤ eigTailSum C t := by
  rw [eigTailSum_eq_of_isHermitian hC]
  calc ∑ i ∈ S, hC.eigenvalues₀ i
      = ∑ i ∈ S, (if t ≤ hC.eigenvalues₀ i then hC.eigenvalues₀ i else 0) :=
        Finset.sum_congr rfl fun i hi ↦ (ite_eq_left_iff.mpr fun h ↦ absurd (hS i hi) h).symm
    _ ≤ ∑ i : Fin (Fintype.card V),
          (if t ≤ hC.eigenvalues₀ i then hC.eigenvalues₀ i else 0) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) fun _ _ _ ↦ by
          split_ifs with h; exacts [ht.trans h, le_rfl]

private lemma sum_sq_Ico_le_mul_eigTailSum {V : Type*} [Fintype V] [DecidableEq V]
    {C : Matrix V V ℝ} (hC : C.IsHermitian) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ∑ i ∈ Finset.univ.filter (fun i : Fin (Fintype.card V) ↦
        a ≤ hC.eigenvalues₀ i ∧ hC.eigenvalues₀ i < b), hC.eigenvalues₀ i ^ 2 ≤
      b * eigTailSum C a := by
  let S := Finset.univ.filter fun i : Fin (Fintype.card V) ↦
    a ≤ hC.eigenvalues₀ i ∧ hC.eigenvalues₀ i < b
  have h1 : ∑ i ∈ S, hC.eigenvalues₀ i ^ 2 ≤ b * ∑ i ∈ S, hC.eigenvalues₀ i := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi ↦ ?_
    have hm := (Finset.mem_filter.mp hi).2
    have hnn := ha.trans hm.1
    nlinarith [hm.2]
  exact h1.trans (mul_le_mul_of_nonneg_left
    (sum_subset_ge_le_eigTailSum hC ha fun _ hi ↦ (Finset.mem_filter.mp hi).2.1) hb)

private lemma intervalIntegral_finset_sum {ι : Type*} {s : Finset ι} {f : ι → ℝ → ℝ}
    {a b : ℝ} (hf : ∀ i ∈ s, IntervalIntegrable (f i) MeasureTheory.volume a b) :
    ∫ x in a..b, ∑ i ∈ s, f i x = ∑ i ∈ s, ∫ x in a..b, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    have hsum : IntervalIntegrable (fun x ↦ ∑ j ∈ s, f j x) MeasureTheory.volume a b := by
      have hfn : (fun x ↦ ∑ j ∈ s, f j x) = ∑ j ∈ s, f j :=
        funext fun x ↦ (Finset.sum_apply x s f).symm
      rw [hfn]
      exact IntervalIntegrable.sum s fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    simp only [Finset.sum_insert hi]
    rw [intervalIntegral.integral_add (hf i (Finset.mem_insert_self i s)) hsum,
      ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)]

private lemma integral_Ioc_const_indicator {L θ R : ℝ} (hLθ : L ≤ θ) (hθR : θ ≤ R) :
    ∫ t in L..R, Set.indicator (Set.Ioc L θ) (fun _ ↦ θ) t = (θ - L) * θ := by
  rw [intervalIntegral.integral_of_le (hLθ.trans hθR),
    MeasureTheory.setIntegral_indicator measurableSet_Ioc,
    Set.inter_eq_right.mpr (Set.Ioc_subset_Ioc_right hθR),
    MeasureTheory.setIntegral_const, Real.volume_real_Ioc_of_le hLθ, smul_eq_mul]

private lemma intervalIntegrable_Ioc_const_indicator {L θ R : ℝ} :
    IntervalIntegrable (Set.indicator (Set.Ioc L θ) (fun _ ↦ θ)) MeasureTheory.volume L R := by
  have hint : ∀ a b : ℝ, a ≤ b →
      IntervalIntegrable (Set.indicator (Set.Ioc L θ) (fun _ ↦ θ)) MeasureTheory.volume a b := by
    intro a b hab
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
    exact (MeasureTheory.integrableOn_const
      (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)).indicator measurableSet_Ioc
  rcases le_total L R with h | h
  · exact hint L R h
  · exact (hint R L h).symm

private lemma frobNorm_sum_eigenvectorBasis {V : Type*} [Fintype V] [DecidableEq V]
    {C : Matrix V V ℝ} (hC : C.IsHermitian) (S : Finset V) :
    PaperLib.Matrix.frobNorm (∑ i ∈ S, hC.eigenvalues i •
        Matrix.vecMulVec ⇑(hC.eigenvectorBasis i) ⇑(hC.eigenvectorBasis i)) ^ 2 =
      ∑ i ∈ S, hC.eigenvalues i ^ 2 := by
  let z : V → V → ℝ := fun i ↦ ⇑(hC.eigenvectorBasis i)
  rw [frobNorm_sq_eq_frobInner, frobInner_sum_left]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [frobInner_sum_right]
  have hterm : ∀ j ∈ S, Matrix.frobInner (hC.eigenvalues i • Matrix.vecMulVec (z i) (z i))
      (hC.eigenvalues j • Matrix.vecMulVec (z j) (z j)) =
      if j = i then hC.eigenvalues i ^ 2 else 0 := by
    intro j _
    rw [Matrix.frobInner_smul_left, Matrix.frobInner_smul_right, frobInner_vecMulVec_right]
    have hmul : Matrix.vecMulVec (z i) (z i) *ᵥ z j = (z i ⬝ᵥ z j) • z i := by
      ext q
      simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Pi.smul_apply, smul_eq_mul,
        Finset.sum_mul]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    have hdot : z i ⬝ᵥ z j = if i = j then 1 else 0 := by
      have hinner : inner ℝ (hC.eigenvectorBasis i) (hC.eigenvectorBasis j) =
          if i = j then 1 else 0 :=
        orthonormal_iff_ite.mp hC.eigenvectorBasis.orthonormal i j
      simpa [z, EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] using hinner
    have hcomm : z j ⬝ᵥ (Matrix.vecMulVec (z i) (z i) *ᵥ z j) =
        if j = i then 1 else 0 := by
      rw [hmul, dotProduct_smul, smul_eq_mul, dotProduct_comm (z j) (z i), hdot]
      rcases eq_or_ne j i with rfl | hji <;> simp [*, eq_comm]
    rw [hcomm]
    rcases eq_or_ne j i with rfl | hji
    · simp [sq]
    · simp [hji]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']; simp [hi]

private lemma prop_small_tail_bounds {V : Type*} [Fintype V]
    {A R : Matrix V V ℝ} (hA_sym : A.IsSymm) (hA_diag : ∀ i, A i i = 0)
    (hA_bin : ∀ i j, A i j = 0 ∨ A i j = 1) (hR_psd : R.PosSemidef)
    (hR_diag : ∀ i, R i i ≤ 2)
    (hR_frob : PaperLib.Matrix.frobNorm R ≤ (Fintype.card V : ℝ) ^ (2 / 3 : ℝ))
    {s : ℝ} (hs1 : 1 ≤ s) (hs2 : s ≤ (Fintype.card V : ℝ) ^ (1 / 4 : ℝ))
    (hs_n15 : (Fintype.card V : ℝ) ^ (1 / 5 : ℝ) ≤ s)
    (hlam : -s ≤ leastEigenvalue (A + R)) (hn : appendixNStar ≤ Fintype.card V) :
    eigTailSum (A + R) (16 * s * √(Fintype.card V : ℝ)) ≤ 4 * (Fintype.card V : ℝ) * √s ∧
    eigTailSum (A + R) (16 * √s * (Fintype.card V : ℝ) ^ (3 / 4 : ℝ)) ≤
      4 * (Fintype.card V : ℝ) * s ^ (1 / 4 : ℝ) := by
  let n : ℕ := Fintype.card V
  have hn_pos : 0 < n := lt_of_lt_of_le (by simp [appendixNStar_def]) hn
  have hnR_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
  have hnR_ge1 : (1 : ℝ) ≤ n := by exact_mod_cast hn_pos
  have hs_pos : 0 < s := by linarith
  let t₀ : ℝ := 16 * s * √(n : ℝ)
  let t₁ : ℝ := 16 * √s * (n : ℝ) ^ (3 / 4 : ℝ)
  have ht₀_pos : 0 < t₀ := by positivity
  have hs32 : (n : ℝ) ^ (3 / 10 : ℝ) ≤ s * √s := by
    have hpow := (Real.rpow_le_rpow (Real.rpow_nonneg hnR_pos.le _) hs_n15
      (by norm_num : (0 : ℝ) ≤ 3 / 2))
    rw [← Real.rpow_mul hnR_pos.le] at hpow
    rw [show s ^ (3 / 2 : ℝ) = s * √s by
      rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hs_pos, Real.rpow_one,
        Real.sqrt_eq_rpow]] at hpow
    norm_num at hpow; exact hpow
  have hS_t₀ : eigTailSum (A + R) t₀ ≤ 4 * (n : ℝ) * √s := by
    refine (eigTailSum_le_max_quadratic hA_sym hA_diag hA_bin hR_psd hR_diag hR_frob
      hs1 hlam hn le_rfl).trans (max_le ?_ ?_)
    · have hS_sub := eigTailSum_le_three_mul_card_mul hA_sym hA_diag hR_psd hR_diag hs1 hlam
        (t₀ ^ 2 / (16 * (n : ℝ)))
      have hS_nn := eigTailSum_nonneg (A + R) (by positivity : 0 ≤ t₀ ^ 2 / (16 * (n : ℝ)))
      refine le_of_sq_le_sq_nonneg (by positivity) ?_
      rw [mul_pow, Real.sq_sqrt (mul_nonneg hnR_pos.le hS_nn),
        show (4 * (n : ℝ) * √s) ^ 2 = 16 * (n : ℝ) ^ 2 * s by
          rw [mul_pow, mul_pow, Real.sq_sqrt hs_pos.le]; ring]
      have : 4 * ((n : ℝ) * eigTailSum (A + R) (t₀ ^ 2 / (16 * (n : ℝ)))) ≤
          4 * ((n : ℝ) * (3 * (n : ℝ) * s)) := by gcongr
      nlinarith [show 0 ≤ (n : ℝ) ^ 2 * s by positivity]
    · have hfrac : (n : ℝ) ^ (9 / 5 : ℝ) / t₀ ≤ (n : ℝ) * √s := by
        rw [div_le_iff₀ ht₀_pos]
        have h95 : (n : ℝ) ^ (9 / 5 : ℝ) = (n : ℝ) * √(n : ℝ) * (n : ℝ) ^ (3 / 10 : ℝ) := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' hnR_pos.le (by norm_num),
            ← Real.rpow_add hnR_pos]; norm_num
        calc (n : ℝ) ^ (9 / 5 : ℝ) = (n : ℝ) * √(n : ℝ) * (n : ℝ) ^ (3 / 10 : ℝ) := h95
          _ ≤ (n : ℝ) * √(n : ℝ) * (s * √s) := by gcongr
          _ ≤ (n : ℝ) * √(n : ℝ) * (16 * s * √s) := by
              nlinarith [show 0 ≤ (n : ℝ) * √(n : ℝ) * (s * √s) by positivity]
          _ = (n : ℝ) * √s * t₀ := by dsimp only [t₀]; ring
      linarith [show (0 : ℝ) ≤ (n : ℝ) * √s by positivity]
  have ht₀_le_t₁ : t₀ ≤ t₁ := by
    have hs_sqrt_le : √s ≤ (n : ℝ) ^ (1 / 8 : ℝ) := le_of_sq_le_sq_nonneg (by positivity) (by
      rw [Real.sq_sqrt hs_pos.le, ← Real.rpow_natCast, ← Real.rpow_mul hnR_pos.le]
      norm_num; exact hs2)
    have h12 : √(n : ℝ) * (n : ℝ) ^ (1 / 8 : ℝ) ≤ (n : ℝ) ^ (3 / 4 : ℝ) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add hnR_pos]
      exact Real.rpow_le_rpow_of_exponent_le hnR_ge1 (by norm_num)
    calc t₀ = 16 * √s * (√s * √(n : ℝ)) := by
          rw [mul_assoc 16 (√s), ← mul_assoc (√s), Real.mul_self_sqrt hs_pos.le]; ring
      _ ≤ 16 * √s * ((n : ℝ) ^ (1 / 8 : ℝ) * √(n : ℝ)) := by gcongr
      _ ≤ t₁ := by dsimp only [t₁]; rw [mul_comm ((n : ℝ) ^ (1 / 8 : ℝ)) (√(n : ℝ))]; gcongr
  have hS_t₁ : eigTailSum (A + R) t₁ ≤ 4 * (n : ℝ) * s ^ (1 / 4 : ℝ) := by
    refine (eigTailSum_le_max_quadratic hA_sym hA_diag hA_bin hR_psd hR_diag hR_frob
      hs1 hlam hn ht₀_le_t₁).trans (max_le ?_ ?_)
    · have ht1_step : t₁ ^ 2 / (16 * (n : ℝ)) = t₀ := by
        dsimp only [t₁, t₀]
        have h34 : ((n : ℝ) ^ (3 / 4 : ℝ)) ^ 2 = (n : ℝ) * √(n : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hnR_pos.le, Real.sqrt_eq_rpow,
            ← Real.rpow_one_add' hnR_pos.le (by norm_num)]; norm_num
        rw [mul_pow, mul_pow, Real.sq_sqrt hs_pos.le, h34]
        have hn0 : (n : ℝ) ≠ 0 := hnR_pos.ne'; field_simp
      have hs14 : √(√s) = s ^ (1 / 4 : ℝ) := by
        rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hs_pos.le]; norm_num
      have hS_nn := eigTailSum_nonneg (A + R) (by positivity : 0 ≤ t₁ ^ 2 / (16 * (n : ℝ)))
      refine le_of_sq_le_sq_nonneg (by positivity) ?_
      rw [mul_pow, Real.sq_sqrt (mul_nonneg hnR_pos.le hS_nn), ht1_step, mul_pow, mul_pow,
        ← hs14, Real.sq_sqrt (Real.sqrt_nonneg s)]
      calc 2 ^ 2 * ((n : ℝ) * eigTailSum (A + R) t₀)
          ≤ 4 * ((n : ℝ) * (4 * (n : ℝ) * √s)) := by have := hS_t₀; nlinarith [hnR_pos]
        _ = 4 ^ 2 * (n : ℝ) ^ 2 * √s := by ring
    · have hn10 : (n : ℝ) ^ (1 / 10 : ℝ) ≤ √s := le_of_sq_le_sq_nonneg (Real.sqrt_nonneg s) (by
        rw [Real.sq_sqrt hs_pos.le, ← Real.rpow_natCast, ← Real.rpow_mul hnR_pos.le]
        norm_num; exact hs_n15)
      have ht₁_ge : 16 * (n : ℝ) ^ (17 / 20 : ℝ) ≤ t₁ := by
        have h17 : (n : ℝ) ^ (17 / 20 : ℝ) = (n : ℝ) ^ (1 / 10 : ℝ) * (n : ℝ) ^ (3 / 4 : ℝ) := by
          rw [← Real.rpow_add hnR_pos]; norm_num
        dsimp only [t₁]; rw [h17, ← mul_assoc]; gcongr
      have h14_ge1 : 1 ≤ s ^ (1 / 4 : ℝ) := Real.one_le_rpow hs1 (by norm_num)
      have hn19 : (n : ℝ) ^ (19 / 20 : ℝ) ≤ (n : ℝ) :=
        (Real.rpow_le_rpow_of_exponent_le hnR_ge1 (by norm_num : (19 / 20 : ℝ) ≤ 1)).trans_eq
          (Real.rpow_one _)
      have h95 : (n : ℝ) ^ (9 / 5 : ℝ) = (n : ℝ) ^ (19 / 20 : ℝ) * (n : ℝ) ^ (17 / 20 : ℝ) := by
        rw [← Real.rpow_add hnR_pos]; norm_num
      rw [div_le_iff₀ (ht₀_pos.trans_le ht₀_le_t₁)]
      calc (n : ℝ) ^ (9 / 5 : ℝ) ≤ (n : ℝ) * (t₁ / 16) := by
            rw [h95]; exact mul_le_mul hn19 (by linarith) (by positivity) hnR_pos.le
        _ ≤ 4 * (n : ℝ) * s ^ (1 / 4 : ℝ) * t₁ := by
            have := mul_le_mul_of_nonneg_left h14_ge1 hnR_pos.le
            nlinarith [ht₀_pos.trans_le ht₀_le_t₁,
              show 0 ≤ (n : ℝ) * s ^ (1 / 4 : ℝ) * t₁ by positivity]
  exact ⟨hS_t₀, hS_t₁⟩

private lemma prop_tail_integral_bound {V : Type*} [Fintype V] [DecidableEq V]
    {A R : Matrix V V ℝ} (hA_sym : A.IsSymm) (hA_diag : ∀ i, A i i = 0)
    (hA_bin : ∀ i j, A i j = 0 ∨ A i j = 1) (hR_psd : R.PosSemidef)
    (hR_diag : ∀ i, R i i ≤ 2)
    (hR_frob : PaperLib.Matrix.frobNorm R ≤ (Fintype.card V : ℝ) ^ (2 / 3 : ℝ))
    {s : ℝ} (hs1 : 1 ≤ s) (hs2 : s ≤ (Fintype.card V : ℝ) ^ (1 / 4 : ℝ))
    (hlam : -s ≤ leastEigenvalue (A + R)) (hn : appendixNStar ≤ Fintype.card V)
    {κ : ℝ} (hκ_pos : 0 < κ)
    (hLκ : 16 * (Fintype.card V : ℝ) ^ (7 / 8 : ℝ) ≤ κ * (Fintype.card V : ℝ))
    (hκ2 : κ * (Fintype.card V : ℝ) ≤ 2 * (Fintype.card V : ℝ)) (hC : (A + R).IsHermitian) :
    ∑ i ∈ Finset.univ.filter (fun i : Fin (Fintype.card V) ↦
        16 * (Fintype.card V : ℝ) ^ (7 / 8 : ℝ) ≤ hC.eigenvalues₀ i ∧
          hC.eigenvalues₀ i < κ * (Fintype.card V : ℝ)),
      hC.eigenvalues₀ i ^ 2 ≤ 128 * κ ^ (1 / 4 : ℝ) * (Fintype.card V : ℝ) ^ 2 := by
  let n : ℕ := Fintype.card V
  have hn_pos : 0 < n := lt_of_lt_of_le (by simp [appendixNStar_def]) hn
  have hnR_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
  let L : ℝ := 16 * (n : ℝ) ^ (7 / 8 : ℝ)
  have hL_pos : 0 < L := by positivity
  let θ := hC.eigenvalues₀
  let S_tail := Finset.univ.filter fun i : Fin n ↦ L ≤ θ i ∧ θ i < κ * (n : ℝ)
  let ind : Fin n → ℝ → ℝ := fun i ↦ Set.indicator (Set.Ioc L (θ i)) (fun _ ↦ θ i)
  have hind_int : ∀ i ∈ S_tail, IntervalIntegrable (ind i) MeasureTheory.volume L (κ * (n : ℝ)) :=
    fun _ _ ↦ intervalIntegrable_Ioc_const_indicator
  have hsum_eq : ∑ i ∈ S_tail, θ i ^ 2 =
      L * (∑ i ∈ S_tail, θ i) + ∫ x in L..(κ * (n : ℝ)), ∑ i ∈ S_tail, ind i x := by
    have hsq : ∀ i ∈ S_tail, θ i ^ 2 = L * θ i + ∫ x in L..(κ * (n : ℝ)), ind i x := fun i hi ↦ by
      rcases (Finset.mem_filter.mp hi).2 with ⟨hLi, hiκ⟩
      rw [integral_Ioc_const_indicator hLi hiκ.le]; ring
    rw [Finset.sum_congr rfl hsq, Finset.sum_add_distrib, ← Finset.mul_sum,
      ← intervalIntegral_finset_sum hind_int]
  have hS_L := sum_subset_ge_le_eigTailSum hC hL_pos.le (S := S_tail)
    fun _ hi ↦ (Finset.mem_filter.mp hi).2.1
  have htail_formula : ∀ x : ℝ, L ≤ x → x ≤ κ * (n : ℝ) →
      eigTailSum (A + R) x ≤ 32 * (n : ℝ) ^ (7 / 4 : ℝ) * x ^ (-3 / 4 : ℝ) := by
    intro x hxL hxκ
    have hx_pos : 0 < x := hL_pos.trans_le hxL
    have hband := eigTailSum_tail_le hA_sym hA_diag hA_bin hR_psd hR_diag hR_frob
      hs1 hs2 hlam hn hxL (hxκ.trans hκ2)
    have h16_pow : (16 : ℝ) ^ (3 / 4 : ℝ) = 8 := by
      rw [show (16 : ℝ) = 2 ^ (4 : ℕ) by norm_num, ← Real.rpow_natCast,
        ← Real.rpow_mul (by norm_num)]; norm_num
    have hsplit : ((16 * (n : ℝ)) / x) ^ (3 / 4 : ℝ) =
        8 * (n : ℝ) ^ (3 / 4 : ℝ) * x ^ (-3 / 4 : ℝ) := by
      rw [div_eq_mul_inv, Real.mul_rpow (by positivity) (inv_nonneg.mpr hx_pos.le),
        Real.mul_rpow (by norm_num) hnR_pos.le, h16_pow, Real.inv_rpow hx_pos.le,
        ← Real.rpow_neg hx_pos.le]; ring_nf
    have h74 : (n : ℝ) * (n : ℝ) ^ (3 / 4 : ℝ) = (n : ℝ) ^ (7 / 4 : ℝ) := by
      rw [← Real.rpow_one_add' hnR_pos.le (by norm_num)]; norm_num
    rw [hsplit] at hband
    calc eigTailSum (A + R) x ≤ 4 * (n : ℝ) * (8 * (n : ℝ) ^ (3 / 4 : ℝ) * x ^ (-3 / 4 : ℝ)) :=
          hband
      _ = 32 * (n : ℝ) ^ (7 / 4 : ℝ) * x ^ (-3 / 4 : ℝ) := by rw [← h74]; ring
  have hpoint : ∀ x ∈ Set.Icc L (κ * (n : ℝ)),
      (fun t ↦ ∑ i ∈ S_tail, ind i t) x ≤ 32 * (n : ℝ) ^ (7 / 4 : ℝ) * x ^ (-3 / 4 : ℝ) := by
    intro x hx
    have hx_pos : 0 < x := hL_pos.trans_le hx.1
    have h_le_S : ∑ i ∈ S_tail, ind i x ≤ eigTailSum (A + R) x := by
      rw [eigTailSum_eq_of_isHermitian hC]
      calc ∑ i ∈ S_tail, ind i x ≤ ∑ i ∈ S_tail, (if x ≤ θ i then θ i else 0) :=
            Finset.sum_le_sum fun i _ ↦ by
              dsimp only [ind, Set.indicator]
              split_ifs with hmem hle hle
              exacts [le_rfl, absurd hmem.2 hle, hx_pos.le.trans hle, le_rfl]
        _ ≤ ∑ i : Fin n, (if x ≤ θ i then θ i else 0) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦ by
              split_ifs with h; exacts [hx_pos.le.trans h, le_rfl]
    exact h_le_S.trans (htail_formula x hx.1 hx.2)
  have hrhs_int : IntervalIntegrable (fun x ↦ 32 * (n : ℝ) ^ (7 / 4 : ℝ) * x ^ (-3 / 4 : ℝ))
      MeasureTheory.volume L (κ * (n : ℝ)) :=
    (intervalIntegral.intervalIntegrable_rpow' (by norm_num : (-1 : ℝ) < -3 / 4)).const_mul _
  have hint_le : ∫ x in L..(κ * (n : ℝ)), ∑ i ∈ S_tail, ind i x ≤
      ∫ x in L..(κ * (n : ℝ)), 32 * (n : ℝ) ^ (7 / 4 : ℝ) * x ^ (-3 / 4 : ℝ) := by
    have hs : IntervalIntegrable (fun x ↦ ∑ i ∈ S_tail, ind i x) MeasureTheory.volume
        L (κ * (n : ℝ)) := by
      have hfn : (fun x ↦ ∑ i ∈ S_tail, ind i x) = ∑ i ∈ S_tail, ind i :=
        funext fun x ↦ (Finset.sum_apply x S_tail ind).symm
      rw [hfn]; exact IntervalIntegrable.sum S_tail hind_int
    exact intervalIntegral.integral_mono_on hLκ hs hrhs_int hpoint
  have hint_eval : ∫ x in L..(κ * (n : ℝ)), 32 * (n : ℝ) ^ (7 / 4 : ℝ) * x ^ (-3 / 4 : ℝ) =
      128 * (n : ℝ) ^ (7 / 4 : ℝ) * ((κ * (n : ℝ)) ^ (1 / 4 : ℝ) - L ^ (1 / 4 : ℝ)) := by
    rw [intervalIntegral.integral_const_mul,
      integral_rpow (Or.inl (by norm_num : (-1 : ℝ) < -3 / 4))]
    norm_num; ring
  have hL_term : L * eigTailSum (A + R) L ≤ 32 * (n : ℝ) ^ (7 / 4 : ℝ) * L ^ (1 / 4 : ℝ) := by
    have hL14 : L * L ^ (-3 / 4 : ℝ) = L ^ (1 / 4 : ℝ) := by
      rw [← Real.rpow_one_add' hL_pos.le (by norm_num)]; norm_num
    calc L * eigTailSum (A + R) L ≤ L * (32 * (n : ℝ) ^ (7 / 4 : ℝ) * L ^ (-3 / 4 : ℝ)) :=
          mul_le_mul_of_nonneg_left (htail_formula L le_rfl hLκ) hL_pos.le
      _ = 32 * (n : ℝ) ^ (7 / 4 : ℝ) * L ^ (1 / 4 : ℝ) := by rw [← hL14]; ring
  have hκn_split : 128 * (n : ℝ) ^ (7 / 4 : ℝ) * (κ * (n : ℝ)) ^ (1 / 4 : ℝ) =
      128 * κ ^ (1 / 4 : ℝ) * (n : ℝ) ^ 2 := by
    rw [Real.mul_rpow hκ_pos.le hnR_pos.le]
    have h2 : (n : ℝ) ^ (7 / 4 : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ) = (n : ℝ) ^ 2 := by
      rw [← Real.rpow_add hnR_pos]; norm_num
    calc 128 * (n : ℝ) ^ (7 / 4 : ℝ) * (κ ^ (1 / 4 : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ))
        = 128 * κ ^ (1 / 4 : ℝ) * ((n : ℝ) ^ (7 / 4 : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ)) := by ring
      _ = 128 * κ ^ (1 / 4 : ℝ) * (n : ℝ) ^ 2 := by rw [h2]
  have hL14_nn : 0 ≤ 96 * (n : ℝ) ^ (7 / 4 : ℝ) * L ^ (1 / 4 : ℝ) := by positivity
  rw [hsum_eq]
  have hmain := add_le_add (mul_le_mul_of_nonneg_left hS_L hL_pos.le) hint_le
  rw [hint_eval] at hmain; linarith

private lemma prop_sub_threshold_sum_sq {V : Type*} [Fintype V] [DecidableEq V]
    {A R : Matrix V V ℝ} (hA_sym : A.IsSymm) (hA_diag : ∀ i, A i i = 0)
    (hA_bin : ∀ i j, A i j = 0 ∨ A i j = 1) (hR_psd : R.PosSemidef)
    (hR_diag : ∀ i, R i i ≤ 2)
    (hR_frob : PaperLib.Matrix.frobNorm R ≤ (Fintype.card V : ℝ) ^ (2 / 3 : ℝ))
    {a κ s : ℝ} (hs_eq : s = a * (Fintype.card V : ℝ) ^ (1 / 4 : ℝ))
    (hs1 : 1 ≤ s) (hs2 : s ≤ (Fintype.card V : ℝ) ^ (1 / 4 : ℝ))
    (hs_n15 : (Fintype.card V : ℝ) ^ (1 / 5 : ℝ) ≤ s) (hlam : -s ≤ leastEigenvalue (A + R))
    (hn : appendixNStar ≤ Fintype.card V) (hκ_pos : 0 < κ)
    (hLκ : 16 * (Fintype.card V : ℝ) ^ (7 / 8 : ℝ) ≤ κ * (Fintype.card V : ℝ))
    (hκ2 : κ * (Fintype.card V : ℝ) ≤ 2 * (Fintype.card V : ℝ)) (hC : (A + R).IsHermitian) :
    ∑ i ∈ Finset.univ.filter (fun i : Fin (Fintype.card V) ↦
        hC.eigenvalues₀ i < κ * (Fintype.card V : ℝ)), hC.eigenvalues₀ i ^ 2 ≤
      (48 * a ^ 2 + 64 * a + 128 * κ ^ (1 / 4 : ℝ)) * (Fintype.card V : ℝ) ^ 2 +
        64 * (Fintype.card V : ℝ) ^ (31 / 16 : ℝ) + (Fintype.card V : ℝ) ^ (3 / 2 : ℝ) := by
  let n : ℕ := Fintype.card V
  have hn_pos : 0 < n := lt_of_lt_of_le (by simp [appendixNStar_def]) hn
  have hnR_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
  have hne : Nonempty V := Fintype.card_pos_iff.mp hn_pos
  have hs_pos : 0 < s := by linarith
  obtain ⟨hS_t₀, hS_t₁⟩ := prop_small_tail_bounds hA_sym hA_diag hA_bin hR_psd hR_diag hR_frob
    hs1 hs2 hs_n15 hlam hn
  let t₀ : ℝ := 16 * s * √(n : ℝ)
  let t₁ : ℝ := 16 * √s * (n : ℝ) ^ (3 / 4 : ℝ)
  let L : ℝ := 16 * (n : ℝ) ^ (7 / 8 : ℝ)
  have ht₀_pos : 0 < t₀ := by positivity
  have ht₁_pos : 0 < t₁ := by positivity
  have hL_pos : 0 < L := by positivity
  let θ := hC.eigenvalues₀
  let S_neg := Finset.univ.filter fun i : Fin n ↦ θ i < 0
  let S_low := Finset.univ.filter fun i : Fin n ↦ 0 ≤ θ i ∧ θ i < t₀
  let S_mid1 := Finset.univ.filter fun i : Fin n ↦ t₀ ≤ θ i ∧ θ i < t₁
  let S_mid2 := Finset.univ.filter fun i : Fin n ↦ t₁ ≤ θ i ∧ θ i < L
  let S_tail := Finset.univ.filter fun i : Fin n ↦ L ≤ θ i ∧ θ i < κ * (n : ℝ)
  have hθ_ge_neg_s : ∀ i : Fin n, -s ≤ θ i := fun i ↦ by
    dsimp only [θ]; rw [leastEigenvalue_eq_eigenvalues₀ hC] at hlam
    exact hlam.trans (hC.eigenvalues₀_antitone (Nat.le_sub_one_of_lt i.isLt))
  have hsum_neg : ∑ i ∈ S_neg, θ i ^ 2 ≤ (n : ℝ) ^ (3 / 2 : ℝ) := by
    have h1 : ∑ i ∈ S_neg, θ i ^ 2 ≤ (S_neg.card : ℝ) * s ^ 2 := by
      calc ∑ i ∈ S_neg, θ i ^ 2 ≤ ∑ _ ∈ S_neg, s ^ 2 := Finset.sum_le_sum fun i hi ↦ by
            have := (Finset.mem_filter.mp hi).2; have := hθ_ge_neg_s i; nlinarith
        _ = (S_neg.card : ℝ) * s ^ 2 := by simp
    have hcard : (S_neg.card : ℝ) ≤ n := by
      have hle := Finset.card_filter_le (Finset.univ : Finset (Fin n)) (fun i ↦ θ i < 0)
      rw [Finset.card_fin] at hle; exact_mod_cast hle
    have hs_sq : s ^ 2 ≤ (n : ℝ) ^ (1 / 2 : ℝ) := (pow_le_pow_left₀ hs_pos.le hs2 2).trans_eq
      (by rw [← Real.rpow_natCast, ← Real.rpow_mul hnR_pos.le]; norm_num)
    have hns : (n : ℝ) * s ^ 2 ≤ (n : ℝ) ^ (3 / 2 : ℝ) :=
      (mul_le_mul_of_nonneg_left hs_sq hnR_pos.le).trans_eq
        (by rw [← Real.rpow_one_add' hnR_pos.le (by norm_num)]; norm_num)
    exact h1.trans ((mul_le_mul_of_nonneg_right hcard (by positivity)).trans hns)
  have hsum_low : ∑ i ∈ S_low, θ i ^ 2 ≤ 48 * a ^ 2 * (n : ℝ) ^ 2 := by
    have h1 : ∑ i ∈ S_low, θ i ^ 2 ≤ t₀ * ∑ i ∈ S_low, max (θ i) 0 := by
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun i hi ↦ ?_
      rcases (Finset.mem_filter.mp hi).2 with ⟨h0, _⟩; rw [max_eq_left h0]; nlinarith
    have h2 := Finset.sum_le_sum_of_subset_of_nonneg (s := S_low) (t := Finset.univ)
      (f := fun i ↦ max (θ i) 0) (Finset.filter_subset _ _) fun _ _ _ ↦ le_max_right _ _
    have h3 := sum_pos_eigenvalues₀_le_three_mul_card_mul hA_diag hR_diag hs1 hlam hC
    have hs2_eq : s ^ 2 = a ^ 2 * (n : ℝ) ^ (1 / 2 : ℝ) := by
      have hs_eq' : s = a * (n : ℝ) ^ (1 / 4 : ℝ) := hs_eq
      rw [hs_eq', mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ (1 / 4 : ℝ)),
        ← Real.rpow_mul hnR_pos.le]; norm_num
    have hn32 : (n : ℝ) * √(n : ℝ) = (n : ℝ) ^ (3 / 2 : ℝ) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' hnR_pos.le (by norm_num)]; norm_num
    have hn2 : (n : ℝ) ^ (1 / 2 : ℝ) * (n : ℝ) ^ (3 / 2 : ℝ) = (n : ℝ) ^ 2 := by
      rw [← Real.rpow_add hnR_pos]; norm_num
    have hmul_low : t₀ * (3 * (n : ℝ) * s) = 48 * a ^ 2 * (n : ℝ) ^ 2 := by
      calc t₀ * (3 * (n : ℝ) * s) = 48 * s ^ 2 * ((n : ℝ) * √(n : ℝ)) := by dsimp only [t₀]; ring
        _ = 48 * (a ^ 2 * (n : ℝ) ^ (1 / 2 : ℝ)) * (n : ℝ) ^ (3 / 2 : ℝ) := by rw [hs2_eq, hn32]
        _ = 48 * a ^ 2 * ((n : ℝ) ^ (1 / 2 : ℝ) * (n : ℝ) ^ (3 / 2 : ℝ)) := by ring
        _ = 48 * a ^ 2 * (n : ℝ) ^ 2 := by rw [hn2]
    exact h1.trans ((mul_le_mul_of_nonneg_left (h2.trans h3) ht₀_pos.le).trans_eq hmul_low)
  have hsum_mid1 : ∑ i ∈ S_mid1, θ i ^ 2 ≤ 64 * a * (n : ℝ) ^ 2 := by
    have hsub := (sum_sq_Ico_le_mul_eigTailSum hC ht₀_pos.le ht₁_pos.le).trans
      (mul_le_mul_of_nonneg_left hS_t₀ ht₁_pos.le)
    have hn74 : (n : ℝ) ^ (3 / 4 : ℝ) * (n : ℝ) = (n : ℝ) ^ (7 / 4 : ℝ) := by
      rw [← Real.rpow_add_one hnR_pos.ne']; norm_num
    have hn2 : (n : ℝ) ^ (1 / 4 : ℝ) * (n : ℝ) ^ (7 / 4 : ℝ) = (n : ℝ) ^ 2 := by
      rw [← Real.rpow_add hnR_pos]; norm_num
    calc ∑ i ∈ S_mid1, θ i ^ 2 ≤ t₁ * (4 * (n : ℝ) * √s) := hsub
      _ = 64 * (√s * √s) * ((n : ℝ) ^ (3 / 4 : ℝ) * (n : ℝ)) := by dsimp only [t₁]; ring
      _ = 64 * a * ((n : ℝ) ^ (1 / 4 : ℝ) * (n : ℝ) ^ (7 / 4 : ℝ)) := by
          rw [Real.mul_self_sqrt hs_pos.le, hn74, hs_eq]; ring
      _ = 64 * a * (n : ℝ) ^ 2 := by rw [hn2]
  have hsum_mid2 : ∑ i ∈ S_mid2, θ i ^ 2 ≤ 64 * (n : ℝ) ^ (31 / 16 : ℝ) := by
    have hsub := (sum_sq_Ico_le_mul_eigTailSum hC ht₁_pos.le hL_pos.le).trans
      (mul_le_mul_of_nonneg_left hS_t₁ hL_pos.le)
    have hs14_le : s ^ (1 / 4 : ℝ) ≤ (n : ℝ) ^ (1 / 16 : ℝ) :=
      (Real.rpow_le_rpow hs_pos.le hs2 (by norm_num)).trans_eq
        (by rw [← Real.rpow_mul hnR_pos.le]; norm_num)
    have hn15 : (n : ℝ) ^ (7 / 8 : ℝ) * (n : ℝ) = (n : ℝ) ^ (15 / 8 : ℝ) := by
      rw [← Real.rpow_add_one hnR_pos.ne']; norm_num
    have hn31 : (n : ℝ) ^ (1 / 16 : ℝ) * (n : ℝ) ^ (15 / 8 : ℝ) = (n : ℝ) ^ (31 / 16 : ℝ) := by
      rw [← Real.rpow_add hnR_pos]; norm_num
    calc ∑ i ∈ S_mid2, θ i ^ 2 ≤ L * (4 * (n : ℝ) * s ^ (1 / 4 : ℝ)) := hsub
      _ = 64 * s ^ (1 / 4 : ℝ) * (n : ℝ) ^ (15 / 8 : ℝ) := by dsimp only [L]; rw [← hn15]; ring
      _ ≤ 64 * (n : ℝ) ^ (1 / 16 : ℝ) * (n : ℝ) ^ (15 / 8 : ℝ) := by gcongr
      _ = 64 * (n : ℝ) ^ (31 / 16 : ℝ) := by rw [mul_assoc, hn31]
  have hsum_tail : ∑ i ∈ S_tail, θ i ^ 2 ≤ 128 * κ ^ (1 / 4 : ℝ) * (n : ℝ) ^ 2 :=
    prop_tail_integral_bound hA_sym hA_diag hA_bin hR_psd hR_diag hR_frob
      hs1 hs2 hlam hn hκ_pos hLκ hκ2 hC
  let S_lt := Finset.univ.filter fun i : Fin n ↦ θ i < κ * (n : ℝ)
  have hS_lt_cov : S_lt ⊆ S_neg ∪ (S_low ∪ (S_mid1 ∪ (S_mid2 ∪ S_tail))) := by
    intro i hi
    have hlt := (Finset.mem_filter.mp hi).2
    simp only [S_neg, S_low, S_mid1, S_mid2, S_tail, Finset.mem_union, Finset.mem_filter,
      Finset.mem_univ, true_and]
    rcases lt_or_ge (θ i) 0 with h1 | h1
    · exact Or.inl h1
    · rcases lt_or_ge (θ i) t₀ with h2 | h2
      · exact Or.inr (Or.inl ⟨h1, h2⟩)
      · rcases lt_or_ge (θ i) t₁ with h3 | h3
        · exact Or.inr (Or.inr (Or.inl ⟨h2, h3⟩))
        · rcases lt_or_ge (θ i) L with h4 | h4
          · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h3, h4⟩)))
          · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨h4, hlt⟩)))
  have hsum_union_le : ∀ s₁ s₂ : Finset (Fin n),
      ∑ i ∈ s₁ ∪ s₂, θ i ^ 2 ≤ ∑ i ∈ s₁, θ i ^ 2 + ∑ i ∈ s₂, θ i ^ 2 := fun s₁ s₂ ↦ by
    have h := Finset.sum_union_inter (s₁ := s₁) (s₂ := s₂) (f := fun i ↦ θ i ^ 2)
    have hnn : 0 ≤ ∑ i ∈ s₁ ∩ s₂, θ i ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    linarith
  have hle := Finset.sum_le_sum_of_subset_of_nonneg (f := fun i ↦ θ i ^ 2)
    hS_lt_cov fun _ _ _ ↦ sq_nonneg _
  have hu1 := hsum_union_le S_neg (S_low ∪ (S_mid1 ∪ (S_mid2 ∪ S_tail)))
  have hu2 := hsum_union_le S_low (S_mid1 ∪ (S_mid2 ∪ S_tail))
  have hu3 := hsum_union_le S_mid1 (S_mid2 ∪ S_tail)
  have hu4 := hsum_union_le S_mid2 S_tail
  have hcomb : ∑ i ∈ S_lt, θ i ^ 2 ≤
      (48 * a ^ 2 + 64 * a + 128 * κ ^ (1 / 4 : ℝ)) * (n : ℝ) ^ 2 +
        64 * (n : ℝ) ^ (31 / 16 : ℝ) + (n : ℝ) ^ (3 / 2 : ℝ) := by linarith
  exact hcomb

/-- Low-rank positive semidefinite approximation at the explicit order threshold
`lowRankThreshold τ`. -/
theorem exists_lowRank_posSemidef_approx_of_ge
    {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1)
    {V : Type*} [Fintype V] [DecidableEq V]
    (A R : Matrix V V ℝ) (hn : lowRankThreshold τ ≤ Fintype.card V)
    (hA_sym : A.IsSymm) (hA_diag : ∀ i, A i i = 0)
    (hA_bin : ∀ i j, A i j = 0 ∨ A i j = 1)
    (hR_psd : R.PosSemidef) (hR_diag : ∀ i, R i i ≤ 2)
    (hR_frob : PaperLib.Matrix.frobNorm R ≤ (Fintype.card V : ℝ) ^ (2 / 3 : ℝ))
    (hlam : -(τ / 1000) * (Fintype.card V : ℝ) ^ (1 / 4 : ℝ) ≤ leastEigenvalue (A + R)) :
    ∃ B : Matrix V V ℝ, B.PosSemidef ∧
      (B.rank : ℝ) ≤ 4 * ((τ / 1024) ^ 4) ^ (-2 : ℝ) ∧
      Matrix.l2OpNorm B ≤ 2 * (Fintype.card V : ℝ) ∧
      PaperLib.Matrix.frobNorm ((A + R) - B) ^ 2 ≤ τ * (Fintype.card V : ℝ) ^ 2 := by
  let n : ℕ := Fintype.card V
  rw [lowRankThreshold_def] at hn
  have hn_app : appendixNStar ≤ n := le_trans (le_max_left _ _) hn
  have hn_pos : 0 < n := lt_of_lt_of_le (by simp [appendixNStar_def]) hn_app
  have hnR_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
  have hnR_ge1 : (1 : ℝ) ≤ n := by exact_mod_cast hn_pos
  have hn_max : max ((τ / 1000) ^ (-20 : ℝ))
      (max ((16 / (τ / 1024) ^ 4) ^ 8) ((256 / τ) ^ 16)) ≤ (n : ℝ) :=
    Nat.ceil_le.mp (le_trans (le_max_right _ _) hn)
  let a : ℝ := τ / 1000
  let κ : ℝ := (τ / 1024) ^ 4
  have ha_pos : 0 < a := by positivity
  have hκ_pos : 0 < κ := by positivity
  have hκ_lt2 : κ < 2 := by
    have : (τ / 1024) ^ 4 < 1 ^ 4 := pow_lt_pow_left₀ (by linarith) (by positivity) (by decide)
    dsimp only [κ]; linarith
  have ha20_le : a ^ (-20 : ℝ) ≤ n := le_trans (le_max_left _ _) hn_max
  have hκ8_le : (16 / κ) ^ 8 ≤ n :=
    le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hn_max)
  have hτ16_le : (256 / τ) ^ 16 ≤ n :=
    le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hn_max)
  have ha_root : a⁻¹ ≤ (n : ℝ) ^ (1 / 20 : ℝ) := by
    have hpow : (a⁻¹) ^ 20 ≤ n := by
      have ha_inv : a ^ (-20 : ℝ) = (a⁻¹) ^ (20 : ℕ) := by
        rw [show (-20 : ℝ) = -(20 : ℕ) by norm_num, Real.rpow_neg ha_pos.le,
          Real.rpow_natCast, inv_pow]
      linarith
    have h := le_rpow_inv_nat (by positivity) (by decide : (20 : ℕ) ≠ 0) hpow
    norm_num at h ⊢; exact h
  have hκ_root8 : 16 / κ ≤ (n : ℝ) ^ (1 / 8 : ℝ) := by
    have h := le_rpow_inv_nat (by positivity : 0 ≤ 16 / κ) (by decide : (8 : ℕ) ≠ 0) hκ8_le
    norm_num at h ⊢; exact h
  have hτ_root16 : 256 / τ ≤ (n : ℝ) ^ (1 / 16 : ℝ) := by
    have h := le_rpow_inv_nat (by positivity : 0 ≤ 256 / τ) (by decide : (16 : ℕ) ≠ 0) hτ16_le
    norm_num at h ⊢; exact h
  let s : ℝ := a * (n : ℝ) ^ (1 / 4 : ℝ)
  have hs_n15 : (n : ℝ) ^ (1 / 5 : ℝ) ≤ s := by
    have h1 : 1 ≤ a * (n : ℝ) ^ (1 / 20 : ℝ) := by
      rw [mul_comm]; exact (inv_le_iff_one_le_mul₀ ha_pos).mp ha_root
    have h45 : (n : ℝ) ^ (1 / 5 : ℝ) * (n : ℝ) ^ (1 / 20 : ℝ) = (n : ℝ) ^ (1 / 4 : ℝ) := by
      rw [← Real.rpow_add hnR_pos]; norm_num
    calc (n : ℝ) ^ (1 / 5 : ℝ) = (n : ℝ) ^ (1 / 5 : ℝ) * 1 := (mul_one _).symm
      _ ≤ (n : ℝ) ^ (1 / 5 : ℝ) * (a * (n : ℝ) ^ (1 / 20 : ℝ)) := by gcongr
      _ = s := by dsimp only [s]; rw [← h45]; ring
  have hs1 : 1 ≤ s := (Real.one_le_rpow hnR_ge1 (by norm_num)).trans hs_n15
  have hs2 : s ≤ (n : ℝ) ^ (1 / 4 : ℝ) := by
    have : a ≤ 1 := by dsimp only [a]; linarith
    calc a * (n : ℝ) ^ (1 / 4 : ℝ) ≤ 1 * (n : ℝ) ^ (1 / 4 : ℝ) := by gcongr
      _ = (n : ℝ) ^ (1 / 4 : ℝ) := one_mul _
  have hlam' : -s ≤ leastEigenvalue (A + R) := by
    have : -s = -(τ / 1000) * (n : ℝ) ^ (1 / 4 : ℝ) := by dsimp only [s, a]; ring
    linarith [hlam]
  have hL_le_κn : 16 * (n : ℝ) ^ (7 / 8 : ℝ) ≤ κ * (n : ℝ) := by
    have hmul : 16 ≤ κ * (n : ℝ) ^ (1 / 8 : ℝ) := by
      rw [mul_comm]; exact (div_le_iff₀ hκ_pos).mp hκ_root8
    have hn1 : (n : ℝ) ^ (1 / 8 : ℝ) * (n : ℝ) ^ (7 / 8 : ℝ) = (n : ℝ) := by
      rw [← Real.rpow_add hnR_pos]; norm_num
    calc 16 * (n : ℝ) ^ (7 / 8 : ℝ) ≤ (κ * (n : ℝ) ^ (1 / 8 : ℝ)) * (n : ℝ) ^ (7 / 8 : ℝ) := by
          gcongr
      _ = κ * (n : ℝ) := by rw [mul_assoc, hn1]
  have hκn_le_2n : κ * (n : ℝ) ≤ 2 * (n : ℝ) := by gcongr
  let C : Matrix V V ℝ := A + R
  have hR_sym : R.IsSymm := Matrix.isHermitian_iff_isSymm.mp hR_psd.isHermitian
  have hC : C.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr (hA_sym.add hR_sym)
  have hS_lt_sum := prop_sub_threshold_sum_sq hA_sym hA_diag hA_bin hR_psd hR_diag hR_frob
    rfl hs1 hs2 hs_n15 hlam' hn_app hκ_pos hL_le_κn hκn_le_2n hC
  have hκ_root : κ ^ (1 / 4 : ℝ) = τ / 1024 := by
    dsimp only [κ]; rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
  have hcoeff_lt : 48 * a ^ 2 + 64 * a + 128 * κ ^ (1 / 4 : ℝ) ≤ τ / 4 := by
    have ha_lt1 : a < 1 := by dsimp only [a]; linarith
    have ha_sq : a ^ 2 ≤ a := by nlinarith
    have ha_val : a = τ / 1000 := rfl
    rw [hκ_root]; nlinarith [ha_val]
  have hmul256 : 256 ≤ τ * (n : ℝ) ^ (1 / 16 : ℝ) := by
    rw [mul_comm]; exact (div_le_iff₀ hτ0).mp hτ_root16
  have h64_le : 64 * (n : ℝ) ^ (31 / 16 : ℝ) ≤ (τ / 4) * (n : ℝ) ^ 2 := by
    have hn2 : (n : ℝ) ^ (1 / 16 : ℝ) * (n : ℝ) ^ (31 / 16 : ℝ) = (n : ℝ) ^ 2 := by
      rw [← Real.rpow_add hnR_pos]; norm_num
    calc 64 * (n : ℝ) ^ (31 / 16 : ℝ) = (256 / 4) * (n : ℝ) ^ (31 / 16 : ℝ) := by norm_num
      _ ≤ (τ * (n : ℝ) ^ (1 / 16 : ℝ) / 4) * (n : ℝ) ^ (31 / 16 : ℝ) := by gcongr
      _ = (τ / 4) * (n : ℝ) ^ 2 := by rw [div_mul_eq_mul_div, mul_assoc, hn2]; ring
  have h32_le : (n : ℝ) ^ (3 / 2 : ℝ) ≤ (τ / 4) * (n : ℝ) ^ 2 := by
    have h16_12 : (n : ℝ) ^ (1 / 16 : ℝ) ≤ (n : ℝ) ^ (1 / 2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hnR_ge1 (by norm_num)
    have hn2 : (n : ℝ) ^ (1 / 2 : ℝ) * (n : ℝ) ^ (3 / 2 : ℝ) = (n : ℝ) ^ 2 := by
      rw [← Real.rpow_add hnR_pos]; norm_num
    have hmul2 : 4 ≤ τ * (n : ℝ) ^ (1 / 2 : ℝ) := by
      have : τ * (n : ℝ) ^ (1 / 16 : ℝ) ≤ τ * (n : ℝ) ^ (1 / 2 : ℝ) := by gcongr
      linarith
    calc (n : ℝ) ^ (3 / 2 : ℝ) = (4 / 4) * (n : ℝ) ^ (3 / 2 : ℝ) := by ring
      _ ≤ (τ * (n : ℝ) ^ (1 / 2 : ℝ) / 4) * (n : ℝ) ^ (3 / 2 : ℝ) := by gcongr
      _ = (τ / 4) * (n : ℝ) ^ 2 := by rw [div_mul_eq_mul_div, mul_assoc, hn2]; ring
  have hS_lt_final : ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ hC.eigenvalues₀ i < κ * (n : ℝ)),
      hC.eigenvalues₀ i ^ 2 ≤ τ * (n : ℝ) ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_right hcoeff_lt (sq_nonneg (n : ℝ))
    have h2 : ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ hC.eigenvalues₀ i < κ * (n : ℝ)),
        hC.eigenvalues₀ i ^ 2 ≤
        (48 * a ^ 2 + 64 * a + 128 * κ ^ (1 / 4 : ℝ)) * (n : ℝ) ^ 2 +
          64 * (n : ℝ) ^ (31 / 16 : ℝ) + (n : ℝ) ^ (3 / 2 : ℝ) := hS_lt_sum
    have hτn2 : 0 ≤ τ * (n : ℝ) ^ 2 := by positivity
    linarith
  let z : V → V → ℝ := fun i ↦ ⇑(hC.eigenvectorBasis i)
  let I_hi : Finset V := Finset.univ.filter fun i : V ↦ κ * (n : ℝ) ≤ hC.eigenvalues i
  let B : Matrix V V ℝ := ∑ i ∈ I_hi, hC.eigenvalues i • Matrix.vecMulVec (z i) (z i)
  have hB_psd : B.PosSemidef := Matrix.posSemidef_sum I_hi fun i hi ↦ by
    have hvec : (Matrix.vecMulVec (z i) (z i)).PosSemidef := by
      simpa using Matrix.posSemidef_vecMulVec_self_star (z i)
    exact hvec.smul ((mul_pos hκ_pos hnR_pos).le.trans (Finset.mem_filter.mp hi).2)
  have hC_sub_B : C - B =
      ∑ i ∈ Finset.univ.filter fun i : V ↦ hC.eigenvalues i < κ * (n : ℝ),
        hC.eigenvalues i • Matrix.vecMulVec (z i) (z i) := by
    have hpart := Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset V))
      (p := fun i : V ↦ κ * (n : ℝ) ≤ hC.eigenvalues i)
      (f := fun i : V ↦ hC.eigenvalues i • Matrix.vecMulVec (z i) (z i))
    have hnot : Finset.univ.filter (fun i : V ↦ ¬ κ * (n : ℝ) ≤ hC.eigenvalues i) =
        Finset.univ.filter (fun i : V ↦ hC.eigenvalues i < κ * (n : ℝ)) := by
      ext i; simp [not_le]
    rw [hnot, spectral_sum_vecMulVec hC] at hpart
    exact sub_eq_of_eq_add' hpart.symm
  let e : Fin n ≃ V := Fintype.equivOfCardEq (Fintype.card_fin n)
  have hC_frob_V : PaperLib.Matrix.frobNorm C ^ 2 = ∑ i : V, hC.eigenvalues i ^ 2 := by
    rw [frobNorm_sq_eq_sum_eigenvalues₀_sq hC, ← e.sum_comp]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [hC.eigenvalues_apply_equivOfCardEq k]
  have hCB_frob : PaperLib.Matrix.frobNorm (C - B) ^ 2 ≤ τ * (n : ℝ) ^ 2 := by
    rw [hC_sub_B, frobNorm_sum_eigenvectorBasis]
    have hsum_eq : ∑ i ∈ Finset.univ.filter (fun i : V ↦ hC.eigenvalues i < κ * (n : ℝ)),
        hC.eigenvalues i ^ 2 =
        ∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ hC.eigenvalues₀ k < κ * (n : ℝ)),
          hC.eigenvalues₀ k ^ 2 := by
      rw [Finset.sum_filter, Finset.sum_filter, ← e.sum_comp]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [hC.eigenvalues_apply_equivOfCardEq k]
    exact hsum_eq ▸ hS_lt_final
  have hB_rank : (B.rank : ℝ) ≤ 4 * κ ^ (-2 : ℝ) := by
    have hrange_B : LinearMap.range (Matrix.toEuclideanLin B) ≤
        Submodule.span ℝ (Set.range fun i : I_hi ↦ hC.eigenvectorBasis i.1) := by
      rintro _ ⟨x, rfl⟩
      simp only [B, map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply]
      rw [← Finset.sum_coe_sort I_hi]
      refine Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ ?_
      have hcol : Matrix.toEuclideanLin (Matrix.vecMulVec (z i.1) (z i.1)) x =
          (z i.1 ⬝ᵥ x.ofLp) • hC.eigenvectorBasis i.1 := by
        ext q
        simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
          Matrix.vecMulVec_apply, PiLp.smul_apply, smul_eq_mul, z]
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [hcol]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    have hrank_le : B.rank ≤ I_hi.card := by
      rw [Matrix.rank_eq_finrank_range_toEuclideanLin]
      calc Module.finrank ℝ (LinearMap.range (Matrix.toEuclideanLin B))
          ≤ Module.finrank ℝ
              (Submodule.span ℝ (Set.range fun i : I_hi ↦ hC.eigenvectorBasis i.1)) :=
            Submodule.finrank_mono hrange_B
        _ ≤ Fintype.card I_hi := finrank_range_le_card _
        _ = I_hi.card := Fintype.card_coe I_hi
    have hcard_mul : (I_hi.card : ℝ) * (κ * (n : ℝ)) ^ 2 ≤ PaperLib.Matrix.frobNorm C ^ 2 := by
      rw [hC_frob_V]
      calc (I_hi.card : ℝ) * (κ * (n : ℝ)) ^ 2 = ∑ _ ∈ I_hi, (κ * (n : ℝ)) ^ 2 := by simp
        _ ≤ ∑ i ∈ I_hi, hC.eigenvalues i ^ 2 := Finset.sum_le_sum fun i hi ↦
            pow_le_pow_left₀ (mul_pos hκ_pos hnR_pos).le (Finset.mem_filter.mp hi).2 2
        _ ≤ ∑ i : V, hC.eigenvalues i ^ 2 := Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _
    have hC_frob_le : PaperLib.Matrix.frobNorm C ^ 2 ≤ (2 * (n : ℝ)) ^ 2 :=
      pow_le_pow_left₀ (PaperLib.Matrix.frobNorm_nonneg C)
        (frobNorm_le_two_mul_card hA_bin hR_frob) 2
    have hκn_sq_pos : 0 < (κ * (n : ℝ)) ^ 2 := sq_pos_of_pos (mul_pos hκ_pos hnR_pos)
    have hκ_inv2 : κ ^ (-2 : ℝ) = (κ ^ 2)⁻¹ := by
      rw [show (-2 : ℝ) = -(2 : ℕ) by norm_num, Real.rpow_neg hκ_pos.le, Real.rpow_natCast]
    calc (B.rank : ℝ) ≤ I_hi.card := by exact_mod_cast hrank_le
      _ ≤ PaperLib.Matrix.frobNorm C ^ 2 / (κ * (n : ℝ)) ^ 2 :=
          (le_div_iff₀ hκn_sq_pos).mpr hcard_mul
      _ ≤ (2 * (n : ℝ)) ^ 2 / (κ * (n : ℝ)) ^ 2 :=
          div_le_div_of_nonneg_right hC_frob_le hκn_sq_pos.le
      _ = 4 * κ ^ (-2 : ℝ) := by
          have hn0 : (n : ℝ) ≠ 0 := hnR_pos.ne'; rw [hκ_inv2]; field_simp; ring
  have hB_op : Matrix.l2OpNorm B ≤ 2 * (n : ℝ) := by
    have hB_frob_sq : PaperLib.Matrix.frobNorm B ^ 2 ≤ PaperLib.Matrix.frobNorm C ^ 2 := by
      rw [frobNorm_sum_eigenvectorBasis, hC_frob_V]
      exact Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _
    exact (l2OpNorm_le_frobNorm B).trans
      ((le_of_sq_le_sq_nonneg (PaperLib.Matrix.frobNorm_nonneg C) hB_frob_sq).trans
        (frobNorm_le_two_mul_card hA_bin hR_frob))
  exact ⟨B, hB_psd, hB_rank, hB_op, hCB_frob⟩

/-- Low-rank positive semidefinite approximation: for every `τ ∈ (0, 1)` there exists `N^*(τ)`
such that any `n × n` matrix `C = A + R` with `n ≥ N^*(τ)`, `A` symmetric `0`-`1` with zero
diagonal, `R ≽ 0`, `R_{ii} ≤ 2`, `‖R‖_F ≤ n^{2/3}`, and `λ_n(C) ≥ -(τ/1000) n^{1/4}` admits a
PSD approximation `B` with `rk B ≤ 4 ((τ/1024)^4)^{-2}`, `‖B‖_op ≤ 2 n`, and
`‖C - B‖_F^2 ≤ τ n^2`. -/
theorem exists_lowRank_posSemidef_approx
    {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1) :
    ∃ Nstar : ℕ, ∀ {V : Type*} [Fintype V] [DecidableEq V]
      (A R : Matrix V V ℝ), Nstar ≤ Fintype.card V →
      A.IsSymm → (∀ i, A i i = 0) → (∀ i j, A i j = 0 ∨ A i j = 1) →
      R.PosSemidef → (∀ i, R i i ≤ 2) →
      PaperLib.Matrix.frobNorm R ≤ (Fintype.card V : ℝ) ^ (2 / 3 : ℝ) →
      -(τ / 1000) * (Fintype.card V : ℝ) ^ (1 / 4 : ℝ) ≤ leastEigenvalue (A + R) →
      ∃ B : Matrix V V ℝ, B.PosSemidef ∧
        (B.rank : ℝ) ≤ 4 * ((τ / 1024) ^ 4) ^ (-2 : ℝ) ∧
        Matrix.l2OpNorm B ≤ 2 * (Fintype.card V : ℝ) ∧
        PaperLib.Matrix.frobNorm ((A + R) - B) ^ 2 ≤ τ * (Fintype.card V : ℝ) ^ 2 :=
  ⟨lowRankThreshold τ, fun {_V} _ _ A R hn hA_sym hA_diag hA_bin hR_psd hR_diag hR_frob hlam ↦
    exists_lowRank_posSemidef_approx_of_ge hτ0 hτ1 A R hn hA_sym hA_diag hA_bin hR_psd hR_diag
      hR_frob hlam⟩

end Papers.arxiv_2610_02681
