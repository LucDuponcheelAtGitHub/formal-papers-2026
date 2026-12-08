/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Moritz Moeller, "Gelfand and sampling
   numbers of weighted Wiener spaces", arXiv:2611.12558 (v1), https://arxiv.org/abs/2611.12558.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Dimension.Basic

import Mathlib.Analysis.MeanInequalities
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.LinearAlgebra.Dimension.Finrank
import PaperLib.Analysis.OperatorIdeal.GelfandBernstein.RademacherSection

/-!
# Sharp Upper Bounds for Quasi-Banach Finite Sequence-Space Gelfand Widths

This module proves the sharp upper bound of the Foucart–Pajor–Rauhut–Ullrich (2010)
finite-dimensional Gelfand-width theorem for `id : ℓ_p^N(𝕜) → ℓ_q^N(𝕜)` across the full
quasi-Banach range `0 < p ≤ 1`, `p < q ≤ 2` over any `[RCLike 𝕜]` field (`ℝ` or `ℂ`), completely
under standard Lean axioms.

The proof combines the sparse Rademacher restricted bi-Lipschitz matrix theorem
(`PaperLib.NormedSpace.exists_rademacher_sparse_embedding` in `RademacherSection.lean`), decreasing
$s$-block Stechkin decomposition on `ker A`, Hölder interpolation between `ℓ_p` and `ℓ_2`, and
real-to-`RCLike` lifting.

## Main results

* `PaperLib.NormedSpace.lpFin_fpru_upper_bound`: sharp upper bound for `0 < p ≤ 1`, `p < q ≤ 2`.

## References

* S. Foucart, A. Pajor, H. Rauhut, and T. Ullrich, *The Gelfand widths of $\ell_p$-balls for
  $0 < p \le 1$* (2010), J. Complexity 26(6), 629–640, Theorem 1.1,
  doi:10.1016/j.jco.2010.04.004.
* A. Yu. Garnaev and E. D. Gluskin, *The widths of a Euclidean ball* (1984), Dokl. Akad. Nauk
  SSSR 277(5), 1048–1052 / Soviet Math. Dokl. 30 (1984), 200–204.
* B. S. Kashin, *Diameters of some finite-dimensional sets and classes of smooth functions*
  (1977), Izv. Akad. Nauk SSSR Ser. Mat. 41, 334–351 / Math. USSR-Izv. 11 (1977), 317–333.
-/

public section

noncomputable section

open Real
open scoped ENNReal NNReal BigOperators

universe u

namespace PaperLib.NormedSpace

/-! ### 1. Quasi-Banach Finite `ℓ_p` Helpers and Elementary Binomial Bounds -/

section QuasiLpHelpers

private lemma quasiLp_norm_eq_sum_rpow {𝕜 : Type u} [RCLike 𝕜] {N : ℕ} {p : ℝ}
    (hp0 : 0 < p) (x : lp (fun _ : Fin N ↦ 𝕜) (ENNReal.ofReal p)) :
    ‖x‖ = (∑ i : Fin N, ‖x i‖ ^ p) ^ (1 / p) := by
  have hp_toReal : (ENNReal.ofReal p).toReal = p := ENNReal.toReal_ofReal hp0.le
  rw [lp.norm_eq_tsum_rpow (by rw [hp_toReal]; exact hp0) x, tsum_fintype, hp_toReal]

private lemma rpow_add_le_add_rpow {a b p : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hp0 : 0 < p) (hp1 : p ≤ 1) :
    (a + b) ^ p ≤ a ^ p + b ^ p := by
  by_cases hab : a + b = 0
  · have ha0 : a = 0 := by linarith
    have hb0 : b = 0 := by linarith
    simp [ha0, hb0, Real.zero_rpow hp0.ne']
  · have hab_pos : 0 < a + b := lt_of_le_of_ne (add_nonneg ha hb) (Ne.symm hab)
    have h1 : a / (a + b) ≤ (a / (a + b)) ^ p := by
      have hle : a / (a + b) ≤ 1 := (div_le_one hab_pos).mpr (by linarith)
      simpa using Real.rpow_le_rpow_of_exponent_ge' (div_nonneg ha hab_pos.le) hle hp0.le hp1
    have h2 : b / (a + b) ≤ (b / (a + b)) ^ p := by
      have hle : b / (a + b) ≤ 1 := (div_le_one hab_pos).mpr (by linarith)
      simpa using Real.rpow_le_rpow_of_exponent_ge' (div_nonneg hb hab_pos.le) hle hp0.le hp1
    have hsum : 1 ≤ (a / (a + b)) ^ p + (b / (a + b)) ^ p := by
      have hdiv : a / (a + b) + b / (a + b) = 1 := by field_simp [hab_pos.ne']
      linarith
    rw [Real.div_rpow ha hab_pos.le, Real.div_rpow hb hab_pos.le, ← add_div,
      le_div_iff₀ (Real.rpow_pos_of_pos hab_pos p)] at hsum
    simpa using hsum

private lemma finset_sum_rpow_le_of_le {ι : Type*} (s : Finset ι) {a : ι → ℝ}
    (ha : ∀ i ∈ s, 0 ≤ a i) {p q : ℝ} (hp0 : 0 < p) (hpq : p ≤ q) :
    (∑ i ∈ s, a i ^ q) ^ (1 / q) ≤ (∑ i ∈ s, a i ^ p) ^ (1 / p) := by
  have hq0 : 0 < q := hp0.trans_le hpq
  set S := (∑ i ∈ s, a i ^ p) ^ (1 / p)
  by_cases hS : S = 0
  · have hsum0 : ∑ i ∈ s, a i ^ p = 0 := by
      by_contra hne
      have hpos : 0 < ∑ i ∈ s, a i ^ p :=
        lt_of_le_of_ne (Finset.sum_nonneg fun i hi ↦ Real.rpow_nonneg (ha i hi) _) (Ne.symm hne)
      exact (Real.rpow_pos_of_pos hpos _).ne' hS
    have ha0 : ∀ i ∈ s, a i = 0 := fun i hi ↦ by
      have hi0 := (Finset.sum_eq_zero_iff_of_nonneg fun j hj ↦
        Real.rpow_nonneg (ha j hj) p).mp hsum0 i hi
      exact (Real.rpow_eq_zero (ha i hi) hp0.ne').mp hi0
    have hsumq0 : ∑ i ∈ s, a i ^ q = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by rw [ha0 i hi, Real.zero_rpow hq0.ne']
    rw [hsumq0, Real.zero_rpow (one_div_ne_zero hq0.ne'), hS]
  · have hS_pos : 0 < S :=
      lt_of_le_of_ne (Real.rpow_nonneg (Finset.sum_nonneg fun i hi ↦
        Real.rpow_nonneg (ha i hi) _) _) (Ne.symm hS)
    have hSp : S ^ p = ∑ i ∈ s, a i ^ p := by
      dsimp [S]
      rw [← Real.rpow_mul (Finset.sum_nonneg fun i hi ↦ Real.rpow_nonneg (ha i hi) _),
        one_div_mul_cancel hp0.ne', Real.rpow_one]
    have hterm : ∀ i ∈ s, (a i / S) ^ q ≤ (a i / S) ^ p := fun i hi ↦ by
      have hle1 : a i / S ≤ 1 := by
        rw [div_le_one hS_pos]
        have h1 : a i ^ p ≤ S ^ p := by
          rw [hSp]
          exact Finset.single_le_sum (fun j hj ↦ Real.rpow_nonneg (ha j hj) _) hi
        exact (Real.rpow_le_rpow_iff (ha i hi) hS_pos.le hp0).mp h1
      exact Real.rpow_le_rpow_of_exponent_ge' (div_nonneg (ha i hi) hS_pos.le) hle1 hp0.le hpq
    have hdiv : (∑ i ∈ s, a i ^ q) / S ^ q ≤ 1 := by
      calc (∑ i ∈ s, a i ^ q) / S ^ q
          = ∑ i ∈ s, (a i / S) ^ q := by
            rw [Finset.sum_div]
            exact Finset.sum_congr rfl fun i hi ↦ (Real.div_rpow (ha i hi) hS_pos.le _).symm
        _ ≤ ∑ i ∈ s, (a i / S) ^ p := Finset.sum_le_sum hterm
        _ = (∑ i ∈ s, a i ^ p) / S ^ p := by
            rw [Finset.sum_div]
            exact Finset.sum_congr rfl fun i hi ↦ Real.div_rpow (ha i hi) hS_pos.le _
        _ = 1 := by rw [← hSp, div_self (Real.rpow_pos_of_pos hS_pos _).ne']
    have hsum_le : ∑ i ∈ s, a i ^ q ≤ S ^ q :=
      (div_le_one (Real.rpow_pos_of_pos hS_pos _)).mp hdiv
    have hpow := Real.rpow_le_rpow
      (Finset.sum_nonneg fun i hi ↦ Real.rpow_nonneg (ha i hi) _)
      hsum_le (one_div_nonneg.mpr hq0.le)
    rw [← Real.rpow_mul hS_pos.le, mul_one_div_cancel hq0.ne', Real.rpow_one] at hpow
    exact hpow


private lemma quasiLp_real_holder_interp {N : ℕ} {p q : ℝ} (hp0 : 0 < p) (hpq : p < q)
    (hq2 : q < 2) (y : Fin N → ℝ) :
    let θ := (1 / p - 1 / q) / (1 / p - 1 / 2)
    (∑ i : Fin N, |y i| ^ q) ^ (1 / q) ≤
      ((∑ i : Fin N, |y i| ^ p) ^ (1 / p)) ^ (1 - θ) *
        (√(∑ i : Fin N, (y i) ^ 2)) ^ θ := by
  intro θ
  have hq0 : 0 < q := hp0.trans hpq
  have hp2 : p < 2 := hpq.trans hq2
  have hden_pos : 0 < 1 / p - 1 / 2 := sub_pos.mpr (one_div_lt_one_div_of_lt hp0 hp2)
  have hnum_pos : 0 < 1 / p - 1 / q := sub_pos.mpr (one_div_lt_one_div_of_lt hp0 hpq)
  have hnum_lt : 1 / p - 1 / q < 1 / p - 1 / 2 := by
    have : 1 / 2 < 1 / q := one_div_lt_one_div_of_lt hq0 hq2
    linarith
  have hθ_pos : 0 < θ := div_pos hnum_pos hden_pos
  have hθ_lt1 : θ < 1 := (div_lt_one hden_pos).mpr hnum_lt
  have h1θ_pos : 0 < 1 - θ := sub_pos.mpr hθ_lt1
  have h1q_eq : (1 - θ) / p + θ / 2 = 1 / q := by
    dsimp [θ]
    field_simp [hp0.ne', hq0.ne', hden_pos.ne']
    ring
  set r₁ : ℝ := p / (q * (1 - θ))
  set r₂ : ℝ := 2 / (q * θ)
  have hr₁_gt : 1 < r₁ := by
    dsimp [r₁]
    rw [one_lt_div (mul_pos hq0 h1θ_pos)]
    have hmul : q * (1 - θ) / p + q * θ / 2 = 1 := by
      have := congrArg (q * ·) h1q_eq
      field_simp [hp0.ne', hq0.ne'] at this ⊢
      linarith
    have hpos2 : 0 < q * θ / 2 := by positivity
    have hlt1 : q * (1 - θ) / p < 1 := by linarith
    exact (div_lt_one hp0).mp hlt1
  have hconj : r₁.HolderConjugate r₂ := by
    refine Real.holderConjugate_iff.mpr ⟨hr₁_gt, ?_⟩
    have hinv : r₁⁻¹ + r₂⁻¹ = q * ((1 - θ) / p + θ / 2) := by
      dsimp [r₁, r₂]
      field_simp [hp0.ne', hq0.ne', h1θ_pos.ne', hθ_pos.ne']
    rw [hinv, h1q_eq, mul_one_div_cancel hq0.ne']
  have hholder := Real.inner_le_Lp_mul_Lq Finset.univ
    (fun i : Fin N ↦ |y i| ^ (q * (1 - θ))) (fun i : Fin N ↦ |y i| ^ (q * θ)) hconj
  have hsum_le : ∑ i : Fin N, |y i| ^ q ≤
      (∑ i : Fin N, |y i| ^ p) ^ (1 / r₁) * (∑ i : Fin N, (y i) ^ 2) ^ (1 / r₂) := by
    calc ∑ i : Fin N, |y i| ^ q
        = ∑ i : Fin N, |y i| ^ (q * (1 - θ)) * |y i| ^ (q * θ) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          by_cases hy : y i = 0
          · simp [hy, Real.zero_rpow hq0.ne', Real.zero_rpow (mul_pos hq0 h1θ_pos).ne']
          · rw [← Real.rpow_add (abs_pos.mpr hy)]
            congr 1; ring
      _ ≤ (∑ i : Fin N, |(|y i| ^ (q * (1 - θ)))| ^ r₁) ^ (1 / r₁) *
            (∑ i : Fin N, |(|y i| ^ (q * θ))| ^ r₂) ^ (1 / r₂) := hholder
      _ = (∑ i : Fin N, |y i| ^ p) ^ (1 / r₁) * (∑ i : Fin N, (y i) ^ 2) ^ (1 / r₂) := by
          congr 1
          · congr 1
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),
              ← Real.rpow_mul (abs_nonneg _)]
            congr 1; dsimp [r₁]; field_simp [(mul_pos hq0 h1θ_pos).ne']
          · congr 1
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),
              ← Real.rpow_mul (abs_nonneg _)]
            have hexp : q * θ * r₂ = 2 := by
              dsimp [r₂]; field_simp [(mul_pos hq0 hθ_pos).ne']
            rw [hexp, Real.rpow_two, sq_abs]
  have hpow := Real.rpow_le_rpow
    (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _) hsum_le
    (one_div_nonneg.mpr hq0.le)
  have hS1_nn : 0 ≤ ∑ i : Fin N, |y i| ^ p :=
    Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _
  have hS2_nn : 0 ≤ ∑ i : Fin N, (y i) ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  rw [Real.mul_rpow (Real.rpow_nonneg hS1_nn _) (Real.rpow_nonneg hS2_nn _),
    ← Real.rpow_mul hS1_nn, ← Real.rpow_mul hS2_nn] at hpow
  have he1 : (1 / r₁) * (1 / q) = (1 / p) * (1 - θ) := by
    dsimp [r₁]; field_simp [hp0.ne', hq0.ne', h1θ_pos.ne']
  have he2 : (1 / r₂) * (1 / q) = (1 / 2) * θ := by
    dsimp [r₂]; field_simp [hq0.ne', hθ_pos.ne']
  rw [he1, he2, Real.rpow_mul hS1_nn, Real.rpow_mul hS2_nn, ← Real.sqrt_eq_rpow] at hpow
  exact hpow

/-- Real-to-`RCLike` lifting for arbitrary positive exponents `0 < p, q`. -/
private lemma quasiLp_exists_submodule_of_real_matrix_ker (𝕜 : Type u) [RCLike 𝕜] {N m : ℕ}
    {p q C : ℝ} (hp0 : 0 < p) (hq0 : 0 < q) (hC : 0 ≤ C)
    (G : Fin m → Fin N → ℝ)
    (hG : ∀ y : Fin N → ℝ, (∀ j : Fin m, ∑ i : Fin N, G j i * y i = 0) →
      (∑ i : Fin N, |y i| ^ q) ^ (1 / q) ≤ C * (∑ i : Fin N, |y i| ^ p) ^ (1 / p)) :
    ∃ M : Submodule 𝕜 (lp (fun _ : Fin N ↦ 𝕜) (ENNReal.ofReal p)),
      Module.rank 𝕜 (lp (fun _ : Fin N ↦ 𝕜) (ENNReal.ofReal p) ⧸ M) ≤ m ∧
      ∀ x ∈ M, ‖(⟨x.1, Memℓp.all x.1⟩ : lp (fun _ : Fin N ↦ 𝕜) (ENNReal.ofReal q))‖ ≤
        ((2 : ℝ) ^ (1 + 1 / q) * C) * ‖x‖ := by
  let L : lp (fun _ : Fin N ↦ 𝕜) (ENNReal.ofReal p) →ₗ[𝕜] (Fin m → 𝕜) :=
    { toFun := fun x j ↦ ∑ i : Fin N, (G j i : 𝕜) * x i
      map_add' := fun x y ↦ by ext j; simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun c x ↦ by
        ext j
        simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by ring }
  refine ⟨LinearMap.ker L, ?_, ?_⟩
  · calc Module.rank 𝕜 (lp (fun _ : Fin N ↦ 𝕜) (ENNReal.ofReal p) ⧸ LinearMap.ker L)
        = Module.rank 𝕜 (LinearMap.range L) := L.quotKerEquivRange.rank_eq
      _ ≤ Module.rank 𝕜 (Fin m → 𝕜) := Submodule.rank_le _
      _ = m := by simp
  · intro x hx
    have hLx : ∀ j : Fin m, ∑ i : Fin N, (G j i : 𝕜) * x i = 0 := fun j ↦ by
      have := congrFun (LinearMap.mem_ker.mp hx) j
      simpa [L] using this
    let xRe : Fin N → ℝ := fun i ↦ RCLike.re (x i)
    let xIm : Fin N → ℝ := fun i ↦ RCLike.im (x i)
    have hRe_ker : ∀ j : Fin m, ∑ i : Fin N, G j i * xRe i = 0 := fun j ↦ by
      have h := congrArg RCLike.re (hLx j)
      rw [map_sum, map_zero] at h
      simpa [xRe, RCLike.re_ofReal_mul] using h
    have hIm_ker : ∀ j : Fin m, ∑ i : Fin N, G j i * xIm i = 0 := fun j ↦ by
      have h := congrArg RCLike.im (hLx j)
      rw [map_sum, map_zero] at h
      simpa [xIm, RCLike.im_ofReal_mul] using h
    rw [quasiLp_norm_eq_sum_rpow hq0, quasiLp_norm_eq_sum_rpow hp0]
    have hcoord : ∀ i : Fin N, ‖x i‖ ^ q ≤ (2 : ℝ) ^ q * (|xRe i| ^ q + |xIm i| ^ q) := by
      intro i
      have htri : ‖x i‖ ≤ |xRe i| + |xIm i| := by
        have hdecomp : x i = (xRe i : 𝕜) + (xIm i : 𝕜) * RCLike.I := (RCLike.re_add_im (x i)).symm
        have hI_le : ‖(RCLike.I : 𝕜)‖ ≤ 1 := by rw [RCLike.norm_I]; split_ifs <;> norm_num
        calc ‖x i‖ = ‖(xRe i : 𝕜) + (xIm i : 𝕜) * RCLike.I‖ := by rw [hdecomp]
          _ ≤ ‖(xRe i : 𝕜)‖ + ‖(xIm i : 𝕜) * RCLike.I‖ := norm_add_le _ _
          _ = |xRe i| + |xIm i| * ‖(RCLike.I : 𝕜)‖ := by rw [norm_mul, RCLike.norm_ofReal,
              RCLike.norm_ofReal]
          _ ≤ |xRe i| + |xIm i| * 1 :=
              add_le_add le_rfl (mul_le_mul_of_nonneg_left hI_le (abs_nonneg _))
          _ = |xRe i| + |xIm i| := by rw [mul_one]
      have hmax : |xRe i| + |xIm i| ≤ 2 * max |xRe i| |xIm i| := by
        linarith [le_max_left |xRe i| |xIm i|, le_max_right |xRe i| |xIm i|]
      have hmax_pow : (max |xRe i| |xIm i|) ^ q ≤ |xRe i| ^ q + |xIm i| ^ q := by
        rcases le_total |xRe i| |xIm i| with h | h
        · rw [max_eq_right h]; linarith [Real.rpow_nonneg (abs_nonneg (xRe i)) q]
        · rw [max_eq_left h]; linarith [Real.rpow_nonneg (abs_nonneg (xIm i)) q]
      calc ‖x i‖ ^ q ≤ (2 * max |xRe i| |xIm i|) ^ q :=
            Real.rpow_le_rpow (norm_nonneg _) (htri.trans hmax) hq0.le
        _ = (2 : ℝ) ^ q * (max |xRe i| |xIm i|) ^ q :=
            Real.mul_rpow zero_le_two (le_trans (abs_nonneg _) (le_max_left _ _))
        _ ≤ (2 : ℝ) ^ q * (|xRe i| ^ q + |xIm i| ^ q) :=
            mul_le_mul_of_nonneg_left hmax_pow (by positivity)
    have hRe_p : (∑ i : Fin N, |xRe i| ^ p) ^ (1 / p) ≤ (∑ i : Fin N, ‖x i‖ ^ p) ^ (1 / p) := by
      refine Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _) ?_
        (one_div_nonneg.mpr hp0.le)
      exact Finset.sum_le_sum fun i _ ↦
        Real.rpow_le_rpow (abs_nonneg _) (RCLike.abs_re_le_norm (x i)) hp0.le
    have hIm_p : (∑ i : Fin N, |xIm i| ^ p) ^ (1 / p) ≤ (∑ i : Fin N, ‖x i‖ ^ p) ^ (1 / p) := by
      refine Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _) ?_
        (one_div_nonneg.mpr hp0.le)
      exact Finset.sum_le_sum fun i _ ↦
        Real.rpow_le_rpow (abs_nonneg _) (RCLike.abs_im_le_norm (x i)) hp0.le
    set Xp := (∑ i : Fin N, ‖x i‖ ^ p) ^ (1 / p)
    have hXp_nn : 0 ≤ Xp := Real.rpow_nonneg
      (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _) _
    have hRe_q : ∑ i : Fin N, |xRe i| ^ q ≤ (C * Xp) ^ q := by
      have h1 : (∑ i : Fin N, |xRe i| ^ q) ^ (1 / q) ≤ C * Xp :=
        (hG xRe hRe_ker).trans (mul_le_mul_of_nonneg_left hRe_p hC)
      have hpow := Real.rpow_le_rpow
        (Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _) _)
        h1 hq0.le
      rwa [← Real.rpow_mul (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _),
        one_div_mul_cancel hq0.ne', Real.rpow_one] at hpow
    have hIm_q : ∑ i : Fin N, |xIm i| ^ q ≤ (C * Xp) ^ q := by
      have h1 : (∑ i : Fin N, |xIm i| ^ q) ^ (1 / q) ≤ C * Xp :=
        (hG xIm hIm_ker).trans (mul_le_mul_of_nonneg_left hIm_p hC)
      have hpow := Real.rpow_le_rpow
        (Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _) _)
        h1 hq0.le
      rwa [← Real.rpow_mul (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _),
        one_div_mul_cancel hq0.ne', Real.rpow_one] at hpow
    have hsum_q : ∑ i : Fin N, ‖x i‖ ^ q ≤ (2 : ℝ) ^ (q + 1) * (C * Xp) ^ q := by
      calc ∑ i : Fin N, ‖x i‖ ^ q
          ≤ ∑ i : Fin N, (2 : ℝ) ^ q * (|xRe i| ^ q + |xIm i| ^ q) :=
            Finset.sum_le_sum fun i _ ↦ hcoord i
        _ = (2 : ℝ) ^ q * ((∑ i : Fin N, |xRe i| ^ q) + ∑ i : Fin N, |xIm i| ^ q) := by
            rw [← Finset.mul_sum, Finset.sum_add_distrib]
        _ ≤ (2 : ℝ) ^ q * ((C * Xp) ^ q + (C * Xp) ^ q) :=
            mul_le_mul_of_nonneg_left (add_le_add hRe_q hIm_q) (by positivity)
        _ = (2 : ℝ) ^ (q + 1) * (C * Xp) ^ q := by
            rw [Real.rpow_add zero_lt_two, Real.rpow_one]; ring
    have hpow := Real.rpow_le_rpow
      (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _) hsum_q
      (one_div_nonneg.mpr hq0.le)
    rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg (mul_nonneg hC hXp_nn) _),
      ← Real.rpow_mul zero_le_two, ← Real.rpow_mul (mul_nonneg hC hXp_nn),
      mul_one_div_cancel hq0.ne', Real.rpow_one] at hpow
    have hexp : (q + 1) * (1 / q) = 1 + 1 / q := by field_simp [hq0.ne']
    rw [hexp, ← mul_assoc] at hpow
    exact hpow

/-- Upper binomial bound: `(N.choose s : ℝ) ≤ (e * N / s) ^ s` for `1 ≤ s`. -/
private lemma nat_choose_le_exp_div_pow {N s : ℕ} (hs : 1 ≤ s) :
    (N.choose s : ℝ) ≤ (Real.exp 1 * (N : ℝ) / (s : ℝ)) ^ s := by
  have hs_pos : (0 : ℝ) < s := Nat.cast_pos.mpr hs
  have hdesc : (s.factorial : ℝ) * (N.choose s : ℝ) ≤ (N : ℝ) ^ s := by
    have hnat : s.factorial * N.choose s = N.descFactorial s :=
      (Nat.descFactorial_eq_factorial_mul_choose N s).symm
    have hle : N.descFactorial s ≤ N ^ s := Nat.descFactorial_le_pow N s
    have hnat' : s.factorial * N.choose s ≤ N ^ s := hnat.le.trans hle
    exact_mod_cast hnat'
  have hfact_lb : ((s : ℝ) / Real.exp 1) ^ s ≤ (s.factorial : ℝ) := by
    have hsum := Real.sum_le_exp_of_nonneg hs_pos.le (s + 1)
    have hsingle : (s : ℝ) ^ s / (s.factorial : ℝ) ≤ Real.exp (s : ℝ) :=
      (Finset.single_le_sum (f := fun k ↦ (s : ℝ) ^ k / (k.factorial : ℝ))
        (fun _ _ ↦ by positivity) (Finset.mem_range.mpr (Nat.lt_succ_self s))).trans hsum
    have hfact_pos : (0 : ℝ) < s.factorial := Nat.cast_pos.mpr (Nat.factorial_pos s)
    rw [div_le_iff₀ hfact_pos] at hsingle
    rw [div_pow, ← Real.exp_nat_mul, mul_one, div_le_iff₀ (Real.exp_pos _)]
    linarith
  have hpow_pos : (0 : ℝ) < ((s : ℝ) / Real.exp 1) ^ s := by positivity
  have h1 : ((s : ℝ) / Real.exp 1) ^ s * (N.choose s : ℝ) ≤ (N : ℝ) ^ s :=
    (mul_le_mul_of_nonneg_right hfact_lb (Nat.cast_nonneg _)).trans hdesc
  have h2 : (N.choose s : ℝ) ≤ (N : ℝ) ^ s / ((s : ℝ) / Real.exp 1) ^ s :=
    (le_div_iff₀' hpow_pos).mpr h1
  refine h2.trans_eq ?_
  rw [← div_pow]
  congr 1
  field_simp [hs_pos.ne', (Real.exp_pos 1).ne']


end QuasiLpHelpers

/-! ### 2. Upper Bound: Sparse Rademacher RIP + Block Stechkin + Hölder Interpolation -/

section FpruUpper

/-- **Decreasing $s$-block Stechkin bound on `ker A`**: if `A : Fin m → Fin N → ℝ` satisfies
`c_lo * ‖z‖₂ ≤ ‖A z‖₂ ≤ c_hi * ‖z‖₂` on every `s`-sparse vector `z` (`1 ≤ s < N`), then for
`0 < p ≤ 1` every `v ∈ ker A` obeys `‖v‖₂ ≤ (c_hi / c_lo + 1) * s^(1/2 - 1/p) * ‖v‖_p`. -/
private lemma ker_sparse_embedding_l2_le_lp {N m s : ℕ} (hs1 : 1 ≤ s) (hsN : s < N)
    {p c_lo c_hi : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) (hclo : 0 < c_lo) (hchi : 0 ≤ c_hi)
    (A : Fin m → Fin N → ℝ)
    (hA : ∀ (T : Finset (Fin N)), T.card = s →
      ∀ z : Fin N → ℝ, (∀ i, i ∉ T → z i = 0) →
        c_lo * √(∑ i : Fin N, (z i) ^ 2) ≤ √(∑ j : Fin m, (∑ i : Fin N, A j i * z i) ^ 2) ∧
        √(∑ j : Fin m, (∑ i : Fin N, A j i * z i) ^ 2) ≤ c_hi * √(∑ i : Fin N, (z i) ^ 2))
    (v : Fin N → ℝ) (hv : ∀ j : Fin m, ∑ i : Fin N, A j i * v i = 0) :
    √(∑ i : Fin N, (v i) ^ 2) ≤
      (c_hi / c_lo + 1) * (s : ℝ) ^ (1 / 2 - 1 / p) * (∑ i : Fin N, |v i| ^ p) ^ (1 / p) := by
  have hA_le : ∀ (T : Finset (Fin N)), T.card ≤ s →
      ∀ z : Fin N → ℝ, (∀ i, i ∉ T → z i = 0) →
        c_lo * √(∑ i : Fin N, (z i) ^ 2) ≤ √(∑ j : Fin m, (∑ i : Fin N, A j i * z i) ^ 2) ∧
        √(∑ j : Fin m, (∑ i : Fin N, A j i * z i) ^ 2) ≤ c_hi * √(∑ i : Fin N, (z i) ^ 2) := by
    intro T hT z hz
    obtain ⟨T', hTT', hT'card⟩ := Finset.exists_superset_card_eq hT
      (by simpa [Fintype.card_fin] using hsN.le)
    exact hA T' hT'card z fun i hi ↦ hz i fun hiT ↦ hi (hTT' hiT)
  -- Sort coordinates of `v` in nonincreasing order of `|v i|`
  let σ : Equiv.Perm (Fin N) := Tuple.sort (fun i : Fin N ↦ OrderDual.toDual |v i|)
  have hσ_anti : ∀ a b : Fin N, a ≤ b → |v (σ b)| ≤ |v (σ a)| := fun a b hab ↦
    Tuple.monotone_sort (fun i : Fin N ↦ OrderDual.toDual |v i|) hab
  set L : ℕ := (N - 1) / s
  have hL_pos : 1 ≤ L := by
    dsimp [L]
    exact Nat.div_pos (by omega) hs1
  have hLs_lt : L * s < N := by
    have hle : L * s ≤ N - 1 := Nat.div_mul_le_self (N - 1) s
    omega
  have hN_le : N ≤ (L + 1) * s := by
    have hlt : N - 1 < (L + 1) * s := by
      rw [Nat.add_mul, one_mul]
      exact Nat.lt_div_mul_add hs1
    omega
  let block (k : Fin (L + 1)) : Finset (Fin N) :=
    Finset.univ.filter fun i : Fin N ↦ k.1 * s ≤ (σ.symm i).1 ∧ (σ.symm i).1 < (k.1 + 1) * s
  let vB (k : Fin (L + 1)) : Fin N → ℝ := fun i ↦ if i ∈ block k then v i else 0
  have hblock_unique : ∀ i : Fin N, ∃! k : Fin (L + 1), i ∈ block k := by
    intro i
    have hk_lt : (σ.symm i).1 / s < L + 1 := by
      have hiN : (σ.symm i).1 < (L + 1) * s := lt_of_lt_of_le (σ.symm i).2 hN_le
      exact (Nat.div_lt_iff_lt_mul hs1).mpr hiN
    refine ⟨⟨(σ.symm i).1 / s, hk_lt⟩, ?_, ?_⟩
    · simp only [block, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨Nat.div_mul_le_self _ _, ?_⟩
      rw [Nat.add_mul, one_mul]
      exact Nat.lt_div_mul_add hs1
    · intro k hk
      simp only [block, Finset.mem_filter, Finset.mem_univ, true_and] at hk
      ext
      dsimp
      have h1 : k.1 ≤ (σ.symm i).1 / s := (Nat.le_div_iff_mul_le hs1).mpr hk.1
      have h2 : (σ.symm i).1 / s < k.1 + 1 := (Nat.div_lt_iff_lt_mul hs1).mpr hk.2
      omega
  have hv_sum : ∀ i : Fin N, ∑ k : Fin (L + 1), vB k i = v i := by
    intro i
    obtain ⟨k₀, hk₀, huniq⟩ := hblock_unique i
    rw [Finset.sum_eq_single k₀]
    · simp [vB, hk₀]
    · intro k _ hk
      have hnot : i ∉ block k := fun hmem ↦ hk (huniq k hmem)
      simp [vB, hnot]
    · intro h; exact absurd (Finset.mem_univ k₀) h
  have hblock_card_le : ∀ k : Fin (L + 1), (block k).card ≤ s := by
    intro k
    have hinj : Set.InjOn (fun i : Fin N ↦ (σ.symm i).1 - k.1 * s) (block k : Set (Fin N)) := by
      intro i hi j hj hij
      simp only [Finset.mem_coe, block, Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
      dsimp only at hij
      have heq : (σ.symm i).1 = (σ.symm j).1 := by omega
      exact σ.symm.injective (Fin.ext heq)
    have hmap : ∀ i ∈ block k, (σ.symm i).1 - k.1 * s ∈ Finset.range s := fun i hi ↦ by
      simp only [block, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      rw [Finset.mem_range]
      have : (k.1 + 1) * s = k.1 * s + s := by ring
      omega
    have hle := Finset.card_le_card_of_injOn (fun i : Fin N ↦ (σ.symm i).1 - k.1 * s) hmap hinj
    simpa [Finset.card_range] using hle
  have hblock_card_eq : ∀ k : Fin (L + 1), k.1 < L → (block k).card = s := by
    intro k hkL
    refine le_antisymm (hblock_card_le k) ?_
    have hksN : (k.1 + 1) * s ≤ N := by
      have : k.1 + 1 ≤ L := hkL
      exact (Nat.mul_le_mul_right s this).trans hLs_lt.le
    let f : Fin s → Fin N := fun r ↦ σ ⟨k.1 * s + r.1, by
      have : k.1 * s + r.1 < (k.1 + 1) * s := by rw [Nat.add_mul, one_mul]; omega
      exact lt_of_lt_of_le this hksN⟩
    have hf_mem : ∀ r ∈ (Finset.univ : Finset (Fin s)), f r ∈ block k := fun r _ ↦ by
      simp only [block, Finset.mem_filter, Finset.mem_univ, true_and, f, Equiv.symm_apply_apply]
      refine ⟨Nat.le_add_right _ _, ?_⟩
      rw [Nat.add_mul, one_mul]; omega
    have hf_inj : Set.InjOn f (Finset.univ : Finset (Fin s)) := by
      intro r₁ _ r₂ _ h
      have h1 := congrArg Fin.val (σ.injective h)
      dsimp [f] at h1
      exact Fin.ext (by omega)
    have hle := Finset.card_le_card_of_injOn f hf_mem hf_inj
    simpa [Finset.card_univ, Fintype.card_fin] using hle
  -- Bound ‖vB 0‖₂ ≤ (c_hi / c_lo) * ∑_{k ≠ 0} ‖vB k‖₂ using A v = 0
  let k0 : Fin (L + 1) := ⟨0, Nat.succ_pos L⟩
  let Av (k : Fin (L + 1)) : EuclideanSpace ℝ (Fin m) :=
    WithLp.toLp 2 (fun j : Fin m ↦ ∑ i : Fin N, A j i * vB k i)
  have hAv_sum : ∑ k : Fin (L + 1), Av k = 0 := by
    ext j
    have hcoord : (∑ k : Fin (L + 1), Av k) j = ∑ k : Fin (L + 1), Av k j := by
      simp [Finset.sum_apply]
    rw [hcoord]
    simp only [Av, PiLp.zero_apply]
    rw [Finset.sum_comm]
    have hinner : ∀ i : Fin N, ∑ k : Fin (L + 1), A j i * vB k i = A j i * v i := fun i ↦ by
      rw [← Finset.mul_sum, hv_sum i]
    simp_rw [hinner]
    exact hv j
  have hAv0_eq : Av k0 = - ∑ k ∈ Finset.univ.erase k0, Av k := by
    have hadd := Finset.add_sum_erase Finset.univ Av (Finset.mem_univ k0)
    rw [hAv_sum] at hadd
    exact eq_neg_of_add_eq_zero_left hadd
  have hAv_norm : ∀ k : Fin (L + 1), ‖Av k‖ = √(∑ j : Fin m, (∑ i : Fin N, A j i * vB k i) ^ 2) :=
    fun k ↦ by rw [← Real.sqrt_sq (norm_nonneg (Av k)), EuclideanSpace.real_norm_sq_eq]
  have hvB0_le : √(∑ i : Fin N, (vB k0 i) ^ 2) ≤
      (c_hi / c_lo) * ∑ k ∈ Finset.univ.erase k0, √(∑ i : Fin N, (vB k i) ^ 2) := by
    have hlo0 : c_lo * √(∑ i : Fin N, (vB k0 i) ^ 2) ≤ ‖Av k0‖ := by
      rw [hAv_norm]
      exact (hA_le (block k0) (hblock_card_le k0) (vB k0) (fun i hi ↦ by simp [vB, hi])).1
    have htri : ‖Av k0‖ ≤ ∑ k ∈ Finset.univ.erase k0, ‖Av k‖ := by
      rw [hAv0_eq, norm_neg]
      exact norm_sum_le _ _
    have hhi : ∑ k ∈ Finset.univ.erase k0, ‖Av k‖ ≤
        c_hi * ∑ k ∈ Finset.univ.erase k0, √(∑ i : Fin N, (vB k i) ^ 2) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun k _ ↦ ?_
      rw [hAv_norm]
      exact (hA_le (block k) (hblock_card_le k) (vB k) (fun i hi ↦ by simp [vB, hi])).2
    have hcomb : c_lo * √(∑ i : Fin N, (vB k0 i) ^ 2) ≤
        c_hi * ∑ k ∈ Finset.univ.erase k0, √(∑ i : Fin N, (vB k i) ^ 2) :=
      hlo0.trans (htri.trans hhi)
    rw [div_mul_eq_mul_div, le_div_iff₀ hclo, mul_comm]
    exact hcomb
  -- Bound ‖v‖₂ ≤ (c_hi / c_lo + 1) * ∑_{k ≠ 0} ‖vB k‖₂
  have hv_l2_le : √(∑ i : Fin N, (v i) ^ 2) ≤
      (c_hi / c_lo + 1) * ∑ k ∈ Finset.univ.erase k0, √(∑ i : Fin N, (vB k i) ^ 2) := by
    let vE : EuclideanSpace ℝ (Fin N) := WithLp.toLp 2 v
    let vBE (k : Fin (L + 1)) : EuclideanSpace ℝ (Fin N) := WithLp.toLp 2 (vB k)
    have hvE_eq : vE = ∑ k : Fin (L + 1), vBE k := by
      ext i
      simp [vE, vBE, Finset.sum_apply, hv_sum i]
    have hvE_norm : ‖vE‖ = √(∑ i : Fin N, (v i) ^ 2) := by
      rw [← Real.sqrt_sq (norm_nonneg vE), EuclideanSpace.real_norm_sq_eq]
    have hvBE_norm : ∀ k, ‖vBE k‖ = √(∑ i : Fin N, (vB k i) ^ 2) := fun k ↦ by
      rw [← Real.sqrt_sq (norm_nonneg (vBE k)), EuclideanSpace.real_norm_sq_eq]
    have htri : √(∑ i : Fin N, (v i) ^ 2) ≤ ∑ k : Fin (L + 1), √(∑ i : Fin N, (vB k i) ^ 2) := by
      rw [← hvE_norm, hvE_eq]
      simpa [hvBE_norm] using norm_sum_le Finset.univ vBE
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k0)] at htri
    linarith
  -- Stechkin bound per tail block k = k' + 1 (k' : Fin L)
  have hs_pos : (0 : ℝ) < s := Nat.cast_pos.mpr hs1
  have htail_each : ∀ k' : Fin L,
      √(∑ i : Fin N, (vB ⟨k'.1 + 1, Nat.add_lt_add_right k'.2 1⟩ i) ^ 2) ≤
        (s : ℝ) ^ (1 / 2 - 1 / p) *
          (∑ j ∈ block ⟨k'.1, Nat.lt_succ_of_lt k'.2⟩, |v j| ^ p) ^ (1 / p) := by
    intro k'
    let k1 : Fin (L + 1) := ⟨k'.1 + 1, Nat.add_lt_add_right k'.2 1⟩
    let k0' : Fin (L + 1) := ⟨k'.1, Nat.lt_succ_of_lt k'.2⟩
    have hcard0 : (block k0').card = s := hblock_card_eq k0' k'.2
    have hcard1 : (block k1).card ≤ s := hblock_card_le k1
    have hpt : ∀ i ∈ block k1,
        |v i| ≤ (s : ℝ) ^ (-(1 / p)) * (∑ j ∈ block k0', |v j| ^ p) ^ (1 / p) := by
      intro i hi
      have hle_j : ∀ j ∈ block k0', |v i| ^ p ≤ |v j| ^ p := by
        intro j hj
        simp only [block, Finset.mem_filter, Finset.mem_univ, true_and, k0', k1] at hi hj
        have hord : σ.symm j ≤ σ.symm i := Fin.le_def.mpr (by omega)
        have hvle := hσ_anti (σ.symm j) (σ.symm i) hord
        simp only [Equiv.apply_symm_apply] at hvle
        exact Real.rpow_le_rpow (abs_nonneg _) hvle hp0.le
      have hsum_ge : (s : ℝ) * |v i| ^ p ≤ ∑ j ∈ block k0', |v j| ^ p := by
        calc (s : ℝ) * |v i| ^ p
            = ∑ _j ∈ block k0', |v i| ^ p := by rw [Finset.sum_const, hcard0, nsmul_eq_mul]
          _ ≤ ∑ j ∈ block k0', |v j| ^ p := Finset.sum_le_sum hle_j
      have hdiv : |v i| ^ p ≤ (∑ j ∈ block k0', |v j| ^ p) / (s : ℝ) :=
        (le_div_iff₀' hs_pos).mpr hsum_ge
      have hpow := Real.rpow_le_rpow (Real.rpow_nonneg (abs_nonneg _) _) hdiv
        (one_div_nonneg.mpr hp0.le)
      rw [← Real.rpow_mul (abs_nonneg _), mul_one_div_cancel hp0.ne', Real.rpow_one,
        Real.div_rpow (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _) hs_pos.le,
        div_eq_mul_inv, mul_comm, ← Real.rpow_neg hs_pos.le] at hpow
      exact hpow
    set B := (s : ℝ) ^ (-(1 / p)) * (∑ j ∈ block k0', |v j| ^ p) ^ (1 / p)
    have hB_nn : 0 ≤ B := mul_nonneg (Real.rpow_nonneg hs_pos.le _)
      (Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _) _)
    have hsum_sq : ∑ i : Fin N, (vB k1 i) ^ 2 ≤ (s : ℝ) * B ^ 2 := by
      rw [← Finset.sum_subset (Finset.subset_univ (block k1)) (fun i _ hi ↦ by simp [vB, hi])]
      calc ∑ i ∈ block k1, (vB k1 i) ^ 2
          = ∑ i ∈ block k1, |v i| ^ 2 := Finset.sum_congr rfl fun i hi ↦ by simp [vB, hi]
        _ ≤ ∑ _i ∈ block k1, B ^ 2 :=
            Finset.sum_le_sum fun i hi ↦ pow_le_pow_left₀ (abs_nonneg _) (hpt i hi) 2
        _ = ((block k1).card : ℝ) * B ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (s : ℝ) * B ^ 2 := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard1) (sq_nonneg B)
    calc √(∑ i : Fin N, (vB k1 i) ^ 2)
        ≤ √((s : ℝ) * B ^ 2) := Real.sqrt_le_sqrt hsum_sq
      _ = √(s : ℝ) * B := by rw [Real.sqrt_mul hs_pos.le, Real.sqrt_sq hB_nn]
      _ = (s : ℝ) ^ (1 / 2 - 1 / p) * (∑ j ∈ block k0', |v j| ^ p) ^ (1 / p) := by
          dsimp [B]
          rw [← mul_assoc, Real.sqrt_eq_rpow, ← Real.rpow_add hs_pos, sub_eq_add_neg]
  -- Reindex Finset.univ.erase k0 by Fin L and use ℓ_p ↪ ℓ_1 (since 0 < p ≤ 1)
  have hsum_tail : ∑ k ∈ Finset.univ.erase k0, √(∑ i : Fin N, (vB k i) ^ 2) ≤
      (s : ℝ) ^ (1 / 2 - 1 / p) * (∑ i : Fin N, |v i| ^ p) ^ (1 / p) := by
    let succF : Fin L → Fin (L + 1) := fun k' ↦ ⟨k'.1 + 1, Nat.add_lt_add_right k'.2 1⟩
    have hbij : ∑ k ∈ Finset.univ.erase k0, √(∑ i : Fin N, (vB k i) ^ 2) =
        ∑ k' : Fin L, √(∑ i : Fin N, (vB (succF k') i) ^ 2) := by
      refine (Finset.sum_bij (fun (k' : Fin L) _ ↦ succF k') ?_ ?_ ?_ (fun _ _ ↦ rfl)).symm
      · intro k' _
        refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
        intro h
        have h0 := congrArg Fin.val h
        simp [succF, k0] at h0
      · intro a _ b _ h
        exact Fin.ext (by have := congrArg Fin.val h; dsimp [succF] at this; omega)
      · intro k hk
        have hne : k.1 ≠ 0 := fun h0 ↦ (Finset.mem_erase.mp hk).1 (Fin.ext h0)
        refine ⟨⟨k.1 - 1, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp [succF]; omega)⟩
    rw [hbij]
    set a : Fin L → ℝ := fun k' ↦
      (∑ j ∈ block ⟨k'.1, Nat.lt_succ_of_lt k'.2⟩, |v j| ^ p) ^ (1 / p)
    have ha_nn : ∀ k' : Fin L, 0 ≤ a k' := fun k' ↦
      Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _) _
    have hstep1 : ∑ k' : Fin L, √(∑ i : Fin N, (vB (succF k') i) ^ 2) ≤
        (s : ℝ) ^ (1 / 2 - 1 / p) * ∑ k' : Fin L, a k' := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun k' _ ↦ htail_each k'
    have hstep2 : ∑ k' : Fin L, a k' ≤ (∑ k' : Fin L, a k' ^ p) ^ (1 / p) := by
      simpa [Real.rpow_one, div_one] using
        finset_sum_rpow_le_of_le Finset.univ (fun k' _ ↦ ha_nn k') hp0 hp1
    have hstep3 : ∑ k' : Fin L, a k' ^ p ≤ ∑ i : Fin N, |v i| ^ p := by
      have ha_pow : ∀ k' : Fin L,
          a k' ^ p = ∑ j ∈ block ⟨k'.1, Nat.lt_succ_of_lt k'.2⟩, |v j| ^ p :=
        fun k' ↦ by
          dsimp [a]
          rw [← Real.rpow_mul (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _),
            one_div_mul_cancel hp0.ne', Real.rpow_one]
      simp_rw [ha_pow]
      have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin L))
          (fun k' : Fin L ↦ block ⟨k'.1, Nat.lt_succ_of_lt k'.2⟩) := by
        intro k₁ _ k₂ _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro i hi₁ hi₂
        obtain ⟨_, _, huniq⟩ := hblock_unique i
        have heq := (huniq _ hi₁).trans (huniq _ hi₂).symm
        exact hne (Fin.ext (by simpa using congrArg Fin.val heq))
      rw [← Finset.sum_biUnion hdisj]
      exact Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _
    have hstep4 : (∑ k' : Fin L, a k' ^ p) ^ (1 / p) ≤ (∑ i : Fin N, |v i| ^ p) ^ (1 / p) :=
      Real.rpow_le_rpow (Finset.sum_nonneg fun k' _ ↦ Real.rpow_nonneg (ha_nn k') _) hstep3
        (one_div_nonneg.mpr hp0.le)
    exact hstep1.trans (mul_le_mul_of_nonneg_left (hstep2.trans hstep4) (by positivity))
  exact hv_l2_le.trans
    ((mul_le_mul_of_nonneg_left hsum_tail (by positivity)).trans_eq (mul_assoc _ _ _).symm)

/-- **Foucart–Pajor–Rauhut–Ullrich upper bound**: for `0 < p ≤ 1` and `p < q ≤ 2`, there exists
`c₂ > 0` depending only on `p` and `q` such that for every `[RCLike 𝕜]` and all `1 ≤ m < N`, there
exists a submodule `M` of `lp (fun _ : Fin N ↦ 𝕜) (ENNReal.ofReal p)` of codimension `≤ m` on
which `‖x‖_q ≤ c₂ * (min 1 (log (e N / m) / m)) ^ (1 / p - 1 / q) * ‖x‖_p`. -/
theorem lpFin_fpru_upper_bound {p q : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1)
    (hpq : p < q) (hq2 : q ≤ 2) :
    ∃ c₂ : ℝ, 0 < c₂ ∧
      ∀ (𝕜 : Type u) [RCLike 𝕜] (N m : ℕ), 1 ≤ m → m < N →
        ∃ M : Submodule 𝕜 (lp (fun _ : Fin N ↦ 𝕜) (ENNReal.ofReal p)),
          Module.rank 𝕜 (lp (fun _ : Fin N ↦ 𝕜) (ENNReal.ofReal p) ⧸ M) ≤ m ∧
          ∀ x ∈ M,
            ‖(⟨x.1, Memℓp.all x.1⟩ : lp (fun _ : Fin N ↦ 𝕜) (ENNReal.ofReal q))‖ ≤
              c₂ * (min 1 (Real.log (Real.exp 1 * N / m) / m)) ^ (1 / p - 1 / q) * ‖x‖ := by
  have hq0 : 0 < q := hp0.trans hpq
  have hp2 : p < 2 := hpq.trans_le hq2
  have hdiff_pos : 0 < 1 / p - 1 / q := sub_pos.mpr (one_div_lt_one_div_of_lt hp0 hpq)
  set θ : ℝ := (1 / p - 1 / q) / (1 / p - 1 / 2)
  have hden_pos : 0 < 1 / p - 1 / 2 := sub_pos.mpr (one_div_lt_one_div_of_lt hp0 hp2)
  have hθ_pos : 0 < θ := div_pos hdiff_pos hden_pos
  set c₂ : ℝ := (2 : ℝ) ^ (1 + 1 / q) * (321 : ℝ) ^ θ * (2000 : ℝ) ^ (1 / p - 1 / q)
  have hc₂_pos : 0 < c₂ := by positivity
  refine ⟨c₂, hc₂_pos, fun 𝕜 _ N m hm hmn ↦ ?_⟩
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.zero_lt_of_lt hmn)
  have hmN_lt : (m : ℝ) < N := Nat.cast_lt.mpr hmn
  set Lval : ℝ := Real.log (Real.exp 1 * (N : ℝ) / (m : ℝ))
  have hratio_gt1 : 1 < (N : ℝ) / (m : ℝ) := (one_lt_div hm_pos).mpr hmN_lt
  have hexp_lt : Real.exp 1 < Real.exp 1 * (N : ℝ) / (m : ℝ) := by
    rw [mul_div_assoc]; exact lt_mul_of_one_lt_right (Real.exp_pos 1) hratio_gt1
  have hLval_gt1 : 1 < Lval := by
    simpa [Lval, Real.log_exp] using Real.log_lt_log (Real.exp_pos 1) hexp_lt
  have hLval_pos : 0 < Lval := zero_lt_one.trans hLval_gt1
  -- Easy regime: m < 2000 * Lval (trivial subspace M = ⊤ suffices)
  by_cases hsmall : (m : ℝ) < 2000 * Lval
  · refine ⟨⊤, by simp, fun x _ ↦ ?_⟩
    have hq_le_p :
        ‖(⟨x.1, Memℓp.all x.1⟩ : lp (fun _ : Fin N ↦ 𝕜) (ENNReal.ofReal q))‖ ≤ ‖x‖ := by
      rw [quasiLp_norm_eq_sum_rpow hq0, quasiLp_norm_eq_sum_rpow hp0]
      exact finset_sum_rpow_le_of_le Finset.univ (fun _ _ ↦ norm_nonneg _) hp0 hpq.le
    have hmin_ge : (1 / 2000 : ℝ) ≤ min 1 (Lval / (m : ℝ)) := by
      refine le_min (by norm_num) ?_
      rw [div_le_div_iff₀ (by norm_num) hm_pos]
      linarith
    have hpow_ge : 1 ≤ (2000 : ℝ) ^ (1 / p - 1 / q) *
        (min 1 (Lval / (m : ℝ))) ^ (1 / p - 1 / q) := by
      have h1 := Real.rpow_le_rpow (by norm_num) hmin_ge hdiff_pos.le
      rw [one_div, Real.inv_rpow (by norm_num : (0 : ℝ) ≤ 2000)] at h1
      have h2 := mul_le_mul_of_nonneg_left h1
        (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2000) (1 / p - 1 / q))
      rwa [mul_inv_cancel₀
        (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2000) (1 / p - 1 / q)).ne'] at h2
    have hc_ge : (2000 : ℝ) ^ (1 / p - 1 / q) ≤ c₂ := by
      have h2ge : (1 : ℝ) ≤ (2 : ℝ) ^ (1 + 1 / q) :=
        Real.one_le_rpow (by norm_num) (by positivity)
      have h321ge : (1 : ℝ) ≤ (321 : ℝ) ^ θ :=
        Real.one_le_rpow (by norm_num) hθ_pos.le
      have hprod : (1 : ℝ) ≤ (2 : ℝ) ^ (1 + 1 / q) * (321 : ℝ) ^ θ := by nlinarith
      simpa [c₂] using mul_le_mul_of_nonneg_right hprod (Real.rpow_nonneg (by norm_num) _)
    have hcoef_ge1 : 1 ≤ c₂ * (min 1 (Lval / (m : ℝ))) ^ (1 / p - 1 / q) :=
      hpow_ge.trans (mul_le_mul_of_nonneg_right hc_ge
        (Real.rpow_nonneg (le_min zero_le_one (div_nonneg hLval_pos.le hm_pos.le)) _))
    have hnorm_nn : 0 ≤ ‖x‖ := by
      rw [quasiLp_norm_eq_sum_rpow hp0]
      exact Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _) _
    exact hq_le_p.trans (le_mul_of_one_le_left hnorm_nn hcoef_ge1)
  -- Main regime: 2000 * Lval ≤ m
  push Not at hsmall
  have hmin_eq : min 1 (Lval / (m : ℝ)) = Lval / (m : ℝ) := by
    refine min_eq_right ?_
    rw [div_le_one hm_pos]
    linarith
  rw [hmin_eq]
  set s : ℕ := Nat.floor ((m : ℝ) / (1000 * Lval))
  have hs_real_ge2 : (2 : ℝ) ≤ (m : ℝ) / (1000 * Lval) := by
    rw [le_div_iff₀ (by positivity)]; linarith
  have hs_ge2 : 2 ≤ s := Nat.le_floor hs_real_ge2
  have hs1 : 1 ≤ s := le_trans (by norm_num) hs_ge2
  have hs_pos : (0 : ℝ) < s := Nat.cast_pos.mpr hs1
  have hs_le_real : (s : ℝ) ≤ (m : ℝ) / (1000 * Lval) := Nat.floor_le (by positivity)
  have hs_ge_half : (m : ℝ) / (2000 * Lval) ≤ (s : ℝ) := by
    have hlt := Nat.lt_floor_add_one ((m : ℝ) / (1000 * Lval))
    have hs2R : (2 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs_ge2
    have h2 : (m : ℝ) / (1000 * Lval) ≤ 2 * (s : ℝ) := by linarith
    have heq : (m : ℝ) / (2000 * Lval) = ((m : ℝ) / (1000 * Lval)) / 2 := by ring
    rw [heq]; linarith
  have hs_lt_N : s < N := by
    have hs_lt_m : (s : ℝ) < (m : ℝ) := by
      have h1 : (m : ℝ) / (1000 * Lval) < (m : ℝ) := by
        rw [div_lt_iff₀ (by positivity)]
        nlinarith
      exact hs_le_real.trans_lt h1
    exact_mod_cast hs_lt_m.trans hmN_lt
  -- Verify Rademacher sparse embedding condition: (N.choose s) * 641^s * exp(-m/25) < 1/2
  have hcond : (N.choose s : ℝ) * (641 : ℝ) ^ s * Real.exp (-(m : ℝ) / 25) < 1 / 2 := by
    have hch := nat_choose_le_exp_div_pow (N := N) hs1
    have h641_le : (641 : ℝ) ≤ Real.exp 8 := by
      have h1 : (3 / 2 : ℝ) ≤ Real.exp (1 / 2 : ℝ) := by linarith [Real.add_one_le_exp (1 / 2 : ℝ)]
      have hpow := pow_le_pow_left₀ (by norm_num) h1 16
      rw [← Real.exp_nat_mul] at hpow; norm_num at hpow; linarith
    have h2000_le : (2000 : ℝ) ≤ Real.exp 11 := by
      have h1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      have hpow := pow_le_pow_left₀ (by norm_num) h1 11
      rw [← Real.exp_nat_mul] at hpow; norm_num at hpow; linarith
    have hlog_bound : Real.log (Real.exp 1 * (N : ℝ) / (s : ℝ)) ≤ 13 * Lval := by
      have harg_le : Real.exp 1 * (N : ℝ) / (s : ℝ) ≤
          Real.exp 11 * (Real.exp 1 * (N : ℝ) / (m : ℝ)) ^ 2 := by
        have h1 : Real.exp 1 * (N : ℝ) / (s : ℝ) ≤
            Real.exp 1 * (N : ℝ) / ((m : ℝ) / (2000 * Lval)) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hs_ge_half
        have hrew : Real.exp 1 * (N : ℝ) / ((m : ℝ) / (2000 * Lval)) =
            2000 * (Real.exp 1 * (N : ℝ) / (m : ℝ)) * Lval := by
          field_simp [hm_pos.ne', hLval_pos.ne']
        have hL_le : Lval ≤ Real.exp 1 * (N : ℝ) / (m : ℝ) := by
          have := Real.log_le_sub_one_of_pos (show 0 < Real.exp 1 * (N : ℝ) / (m : ℝ) by positivity)
          linarith
        calc Real.exp 1 * (N : ℝ) / (s : ℝ)
            ≤ 2000 * (Real.exp 1 * (N : ℝ) / (m : ℝ)) * Lval := hrew ▸ h1
          _ ≤ 2000 * (Real.exp 1 * (N : ℝ) / (m : ℝ)) * (Real.exp 1 * (N : ℝ) / (m : ℝ)) :=
              mul_le_mul_of_nonneg_left hL_le (by positivity)
          _ = 2000 * (Real.exp 1 * (N : ℝ) / (m : ℝ)) ^ 2 := by ring
          _ ≤ Real.exp 11 * (Real.exp 1 * (N : ℝ) / (m : ℝ)) ^ 2 :=
              mul_le_mul_of_nonneg_right h2000_le (sq_nonneg _)
      have hlog1 := Real.log_le_log (by positivity) harg_le
      rw [Real.log_mul (Real.exp_pos _).ne' (by positivity), Real.log_exp,
        Real.log_pow] at hlog1
      change Real.log (Real.exp 1 * (N : ℝ) / (s : ℝ)) ≤ 11 + 2 * Lval at hlog1
      linarith
    have hch_exp : (N.choose s : ℝ) ≤ Real.exp ((s : ℝ) * (13 * Lval)) := by
      refine hch.trans ?_
      have heq : (Real.exp 1 * (N : ℝ) / (s : ℝ)) ^ s =
          Real.exp ((s : ℝ) * Real.log (Real.exp 1 * (N : ℝ) / (s : ℝ))) := by
        rw [Real.exp_nat_mul, Real.exp_log (by positivity)]
      rw [heq]
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hlog_bound hs_pos.le)
    have h641_exp : (641 : ℝ) ^ s ≤ Real.exp ((s : ℝ) * 8) := by
      calc (641 : ℝ) ^ s ≤ (Real.exp 8) ^ s := pow_le_pow_left₀ (by norm_num) h641_le s
        _ = Real.exp ((s : ℝ) * 8) := by rw [← Real.exp_nat_mul]
    have hs_L_le : (s : ℝ) * Lval ≤ (m : ℝ) / 1000 := by
      have h1 := mul_le_mul_of_nonneg_right hs_le_real hLval_pos.le
      have hrew : (m : ℝ) / (1000 * Lval) * Lval = (m : ℝ) / 1000 := by field_simp [hLval_pos.ne']
      rwa [hrew] at h1
    have hexp_le : (s : ℝ) * (13 * Lval) + (s : ℝ) * 8 + -(m : ℝ) / 25 ≤ -2 := by
      have h8 : (s : ℝ) * 8 ≤ 8 * ((s : ℝ) * Lval) := by nlinarith
      have hm_ge : (2000 : ℝ) ≤ (m : ℝ) := by linarith
      linarith
    have hexp_neg2 : Real.exp (-2 : ℝ) < 1 / 2 := by
      have h2 : (2 : ℝ) < Real.exp 2 := by
        have h1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
        have hpow := pow_le_pow_left₀ (by norm_num) h1 2
        rw [← Real.exp_nat_mul] at hpow; norm_num at hpow; linarith
      rw [Real.exp_neg, inv_eq_one_div]
      exact one_div_lt_one_div_of_lt (by norm_num) h2
    calc (N.choose s : ℝ) * (641 : ℝ) ^ s * Real.exp (-(m : ℝ) / 25)
        ≤ Real.exp ((s : ℝ) * (13 * Lval)) * Real.exp ((s : ℝ) * 8) *
            Real.exp (-(m : ℝ) / 25) := by
          refine mul_le_mul_of_nonneg_right
            (mul_le_mul hch_exp h641_exp (by positivity) (Real.exp_pos _).le)
            (Real.exp_pos _).le
      _ = Real.exp ((s : ℝ) * (13 * Lval) + (s : ℝ) * 8 + -(m : ℝ) / 25) := by
          rw [← Real.exp_add, ← Real.exp_add]
      _ ≤ Real.exp (-2 : ℝ) := Real.exp_le_exp.mpr hexp_le
      _ < 1 / 2 := hexp_neg2
  obtain ⟨A, hA⟩ := exists_rademacher_sparse_embedding hm hcond
  -- Real kernel bound via Stechkin + Hölder interpolation
  have hreal : ∀ y : Fin N → ℝ, (∀ j : Fin m, ∑ i : Fin N, A j i * y i = 0) →
      (∑ i : Fin N, |y i| ^ q) ^ (1 / q) ≤
        ((321 : ℝ) ^ θ * (2000 : ℝ) ^ (1 / p - 1 / q) * (Lval / (m : ℝ)) ^ (1 / p - 1 / q)) *
          (∑ i : Fin N, |y i| ^ p) ^ (1 / p) := by
    intro y hy
    have hl2 := ker_sparse_embedding_l2_le_lp hs1 hs_lt_N hp0 hp1
      (by positivity : (0 : ℝ) < (1 / 80 : ℝ) * Real.sqrt m)
      (by positivity : (0 : ℝ) ≤ 4 * Real.sqrt m) A hA y hy
    have hratio_const : (4 * Real.sqrt m) / ((1 / 80 : ℝ) * Real.sqrt m) + 1 = 321 := by
      have hsqrt_pos : 0 < Real.sqrt m := Real.sqrt_pos.mpr hm_pos
      field_simp [hsqrt_pos.ne']
      norm_num
    rw [hratio_const] at hl2
    have hYp_nn : 0 ≤ (∑ i : Fin N, |y i| ^ p) ^ (1 / p) :=
      Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _) _
    have hstep_q : (∑ i : Fin N, |y i| ^ q) ^ (1 / q) ≤
        ((321 : ℝ) ^ θ * (s : ℝ) ^ (-(1 / p - 1 / q))) * (∑ i : Fin N, |y i| ^ p) ^ (1 / p) := by
      rcases eq_or_lt_of_le hq2 with rfl | hq_lt
      · have hθ1 : θ = 1 := div_self hden_pos.ne'
        rw [hθ1, Real.rpow_one]
        have hsq : (∑ i : Fin N, |y i| ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) = √(∑ i : Fin N, (y i) ^ 2) := by
          rw [← Real.sqrt_eq_rpow]
          congr 1; exact Finset.sum_congr rfl fun i _ ↦ by rw [Real.rpow_two, sq_abs]
        rw [hsq]
        have hexp : -(1 / p - 1 / (2 : ℝ)) = 1 / 2 - 1 / p := by ring
        rw [hexp]
        exact hl2
      · have hinterp := quasiLp_real_holder_interp hp0 hpq hq_lt y
        have h1 : (∑ i : Fin N, |y i| ^ q) ^ (1 / q) ≤
            ((∑ i : Fin N, |y i| ^ p) ^ (1 / p)) ^ (1 - θ) *
              (321 * (s : ℝ) ^ (1 / 2 - 1 / p) * (∑ i : Fin N, |y i| ^ p) ^ (1 / p)) ^ θ :=
          hinterp.trans (mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow (Real.sqrt_nonneg _) hl2 hθ_pos.le) (Real.rpow_nonneg hYp_nn _))
        refine h1.trans_eq ?_
        rw [Real.mul_rpow (by positivity) hYp_nn, Real.mul_rpow (by norm_num) (by positivity),
          ← Real.rpow_mul hs_pos.le]
        have hexp_s : (1 / 2 - 1 / p) * θ = -(1 / p - 1 / q) := by
          dsimp [θ]; field_simp [hden_pos.ne']; ring
        rw [hexp_s]
        by_cases hYp0 : (∑ i : Fin N, |y i| ^ p) ^ (1 / p) = 0
        · rw [hYp0, Real.zero_rpow hθ_pos.ne']; ring
        · have hYp_pos : 0 < (∑ i : Fin N, |y i| ^ p) ^ (1 / p) :=
            lt_of_le_of_ne hYp_nn (Ne.symm hYp0)
          have hcomb : ((∑ i : Fin N, |y i| ^ p) ^ (1 / p)) ^ (1 - θ) *
              ((∑ i : Fin N, |y i| ^ p) ^ (1 / p)) ^ θ = (∑ i : Fin N, |y i| ^ p) ^ (1 / p) := by
            rw [← Real.rpow_add hYp_pos, sub_add_cancel, Real.rpow_one]
          calc ((∑ i : Fin N, |y i| ^ p) ^ (1 / p)) ^ (1 - θ) *
                ((321 : ℝ) ^ θ * (s : ℝ) ^ (-(1 / p - 1 / q)) *
                  ((∑ i : Fin N, |y i| ^ p) ^ (1 / p)) ^ θ)
              = (321 : ℝ) ^ θ * (s : ℝ) ^ (-(1 / p - 1 / q)) *
                  (((∑ i : Fin N, |y i| ^ p) ^ (1 / p)) ^ (1 - θ) *
                    ((∑ i : Fin N, |y i| ^ p) ^ (1 / p)) ^ θ) := by ring
            _ = (321 : ℝ) ^ θ * (s : ℝ) ^ (-(1 / p - 1 / q)) *
                  (∑ i : Fin N, |y i| ^ p) ^ (1 / p) := by rw [hcomb]
    have hs_pow_le : (s : ℝ) ^ (-(1 / p - 1 / q)) ≤
        (2000 : ℝ) ^ (1 / p - 1 / q) * (Lval / (m : ℝ)) ^ (1 / p - 1 / q) := by
      have h1 : (s : ℝ) ^ (-(1 / p - 1 / q)) ≤
          ((m : ℝ) / (2000 * Lval)) ^ (-(1 / p - 1 / q)) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) hs_ge_half (neg_nonpos.mpr hdiff_pos.le)
      refine h1.trans_eq ?_
      rw [Real.rpow_neg (by positivity), ← Real.inv_rpow (by positivity), inv_div,
        show 2000 * Lval / (m : ℝ) = 2000 * (Lval / (m : ℝ)) by ring,
        Real.mul_rpow (by norm_num) (by positivity)]
    refine hstep_q.trans (mul_le_mul_of_nonneg_right ?_ hYp_nn)
    calc (321 : ℝ) ^ θ * (s : ℝ) ^ (-(1 / p - 1 / q))
        ≤ (321 : ℝ) ^ θ * ((2000 : ℝ) ^ (1 / p - 1 / q) * (Lval / (m : ℝ)) ^ (1 / p - 1 / q)) :=
          mul_le_mul_of_nonneg_left hs_pow_le (by positivity)
      _ = (321 : ℝ) ^ θ * (2000 : ℝ) ^ (1 / p - 1 / q) * (Lval / (m : ℝ)) ^ (1 / p - 1 / q) := by
          ring
  obtain ⟨M, hM_rank, hM_bound⟩ :=
    quasiLp_exists_submodule_of_real_matrix_ker 𝕜 hp0 hq0 (by positivity) A hreal
  refine ⟨M, hM_rank, fun x hx ↦ (hM_bound x hx).trans_eq ?_⟩
  dsimp [c₂]; ring

end FpruUpper

end PaperLib.NormedSpace
