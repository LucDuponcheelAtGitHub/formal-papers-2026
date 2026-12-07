module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: K. Castillo, "A proof of the Szegő
   conjecture on Jacobi extrema", arXiv:2608.01404v1, https://arxiv.org/abs/2608.01404. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Analysis.OrthogonalPolynomials.JacobiZeros
public import Papers.arxiv_2608_01404.AngularPrufer

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Topology.Algebra.Polynomial

/-!
# Root Interlacing and Beta-Continuity of the Largest Jacobi Zero

Helper lemmas for `Papers.arxiv_2608_01404.SphericalConsequence`:

* `Polynomial.eval_pos_normalizedJacobiPoly_of_gt_zeros`: positivity of `normalizedJacobiPoly`
  to the right of all its roots.
* `Polynomial.jacobiZero_interlace_deriv`: strict interlacing between zeros of
  `jacobiPoly ℝ α β (n + 1)` and `jacobiPoly ℝ (α + 1) (β + 1) n`.
* `Polynomial.continuous_jacobiLargestZero_beta`: continuity of `jacobiLargestZero α β m` in
  `β ∈ (-1, ∞)` for `-1 < α` and `1 ≤ m`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2608_01404

open Filter Metric Set Topology _root_.Polynomial

namespace Polynomial

/-- Positivity of `normalizedJacobiPoly α β m` strictly to the right of all `m` zeros. -/
theorem eval_pos_normalizedJacobiPoly_of_gt_zeros {α β : ℝ} (hα : -1 < α) (hβ : -1 < β)
    (m : ℕ) {x : ℝ} (hgt : ∀ j : Fin m, jacobiZero α β m j < x) :
    0 < (normalizedJacobiPoly α β m).eval x := by
  let P := normalizedJacobiPoly α β m
  have hP1 : 0 < P.eval 1 := by
    dsimp only [P]; rw [eval_one_normalizedJacobiPoly hα β m]; exact zero_lt_one
  have hP_ne : P ≠ 0 := normalizedJacobiPoly_ne_zero hα β m
  have hno_root : ∀ y : ℝ, x ≤ y → P.eval y ≠ 0 := by
    intro y hy hy0
    have hy0' : (jacobiPoly ℝ α β m).eval y = 0 := by
      dsimp only [P] at hy0
      rw [eval_normalizedJacobiPoly, div_eq_zero_iff] at hy0
      exact hy0.resolve_right (eval_one_jacobiPoly_pos hα β m).ne'
    obtain ⟨j, rfl⟩ := (mem_roots_jacobiPoly_iff_exists_jacobiZero hα hβ).mp
      ((mem_roots (jacobiPoly_ne_zero_of_gt_neg_one hα β m)).mpr hy0')
    linarith [hgt j]
  by_contra hle; push Not at hle
  rcases le_or_gt x 1 with hx1 | hx1
  · obtain ⟨z, hz, hz0⟩ := intermediate_value_Icc hx1 P.continuous.continuousOn ⟨hle, hP1.le⟩
    exact hno_root z hz.1 hz0
  · obtain ⟨z, hz, hz0⟩ :=
      intermediate_value_Icc' hx1.le P.continuous.continuousOn ⟨hle, hP1.le⟩
    have hno1 : ∀ y : ℝ, 1 ≤ y → P.eval y ≠ 0 := by
      intro y hy hy0
      have hy0' : (jacobiPoly ℝ α β m).eval y = 0 := by
        dsimp only [P] at hy0
        rw [eval_normalizedJacobiPoly, div_eq_zero_iff] at hy0
        exact hy0.resolve_right (eval_one_jacobiPoly_pos hα β m).ne'
      obtain ⟨j, rfl⟩ := (mem_roots_jacobiPoly_iff_exists_jacobiZero hα hβ).mp
        ((mem_roots (jacobiPoly_ne_zero_of_gt_neg_one hα β m)).mpr hy0')
      linarith [(jacobiZero_mem_Ioo hα hβ m j).2]
    exact hno1 z hz.1 hz0

/-- Strict interlacing of the roots of `jacobiPoly ℝ α β (n + 1)` and
`jacobiPoly ℝ (α + 1) (β + 1) n`. -/
theorem jacobiZero_interlace_deriv {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) (n : ℕ)
    (k : Fin n) :
    jacobiZero α β (n + 1) ⟨k.1, Nat.lt_succ_of_lt k.isLt⟩ <
        jacobiZero (α + 1) (β + 1) n k ∧
      jacobiZero (α + 1) (β + 1) n k <
        jacobiZero α β (n + 1) ⟨k.1 + 1, Nat.succ_lt_succ k.isLt⟩ := by
  have hex : ∀ i : Fin n, ∃ c ∈ Set.Ioo
      (jacobiZero α β (n + 1) ⟨i.1, Nat.lt_succ_of_lt i.isLt⟩)
      (jacobiZero α β (n + 1) ⟨i.1 + 1, Nat.succ_lt_succ i.isLt⟩),
      (jacobiPoly ℝ (α + 1) (β + 1) n).eval c = 0 := by
    intro i
    let a := jacobiZero α β (n + 1) ⟨i.1, Nat.lt_succ_of_lt i.isLt⟩
    let b := jacobiZero α β (n + 1) ⟨i.1 + 1, Nat.succ_lt_succ i.isLt⟩
    have hab : a < b := strictMono_jacobiZero hα hβ (n + 1) (Fin.mk_lt_mk.mpr (Nat.lt_succ_self _))
    have ha : (jacobiPoly ℝ α β (n + 1)).eval a = 0 := eval_jacobiZero hα hβ (n + 1) _
    have hb : (jacobiPoly ℝ α β (n + 1)).eval b = 0 := eval_jacobiZero hα hβ (n + 1) _
    obtain ⟨c, hc, hderiv⟩ := exists_deriv_eq_zero hab
      (jacobiPoly ℝ α β (n + 1)).continuous.continuousOn (ha.trans hb.symm)
    refine ⟨c, hc, ?_⟩
    rw [_root_.Polynomial.deriv, derivative_jacobiPoly_succ ℝ α β n, eval_mul, eval_C] at hderiv
    have hc_ne : ((n : ℝ) + α + β + 2) / 2 ≠ 0 := by
      have : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg _
      linarith
    exact (mul_eq_zero.mp hderiv).resolve_left hc_ne
  choose c hc_mem hc_root using hex
  have hc_mono : StrictMono c := by
    intro i j hij
    have h1 := (hc_mem i).2
    have h2 := (hc_mem j).1
    have hle : jacobiZero α β (n + 1) ⟨i.1 + 1, Nat.succ_lt_succ i.isLt⟩ ≤
        jacobiZero α β (n + 1) ⟨j.1, Nat.lt_succ_of_lt j.isLt⟩ :=
      (strictMono_jacobiZero hα hβ (n + 1)).monotone (Fin.mk_le_mk.mpr hij)
    linarith
  have hα1 : -1 < α + 1 := by linarith
  have hβ1 : -1 < β + 1 := by linarith
  have hmem_set : ∀ i : Fin n, c i ∈ (jacobiPoly ℝ (α + 1) (β + 1) n).roots.toFinset := fun i ↦
    Multiset.mem_toFinset.mpr ((mem_roots (jacobiPoly_ne_zero_of_gt_neg_one hα1 (β + 1) n)).mpr
      (hc_root i))
  have huniq := Finset.orderEmbOfFin_unique (card_roots_toFinset_jacobiPoly hα1 hβ1 n)
    hmem_set hc_mono
  have hck := congrFun huniq k
  have hk_mem := hc_mem k
  rw [jacobiZero_def, jacobiZero_def,
    dite_eq_left_of_eq_true (eq_true (card_roots_toFinset_jacobiPoly hα hβ (n + 1))),
    dite_eq_left_of_eq_true (eq_true (card_roots_toFinset_jacobiPoly hα hβ (n + 1)))] at hk_mem
  rw [jacobiZero_def, jacobiZero_def, jacobiZero_def,
    dite_eq_left_of_eq_true (eq_true (card_roots_toFinset_jacobiPoly hα hβ (n + 1))),
    dite_eq_left_of_eq_true (eq_true (card_roots_toFinset_jacobiPoly hα1 hβ1 n)),
    dite_eq_left_of_eq_true (eq_true (card_roots_toFinset_jacobiPoly hα hβ (n + 1))), ← hck]
  exact hk_mem

/-- Continuity of `jacobiLargestZero α β m` with respect to `β ∈ (-1, ∞)` for `-1 < α` and
`1 ≤ m`. -/
theorem continuous_jacobiLargestZero_beta {α : ℝ} (hα : -1 < α) {m : ℕ} (hm : 1 ≤ m) :
    ContinuousOn (fun β : ℝ ↦ jacobiLargestZero α β m) (Set.Ioi (-1 : ℝ)) := by
  intro β₀ hβ₀
  have hβ₀' : -1 < β₀ := hβ₀
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  let x₀ := jacobiLargestZero α β₀ m
  have hx₀ := jacobiLargestZero_mem_Ioo hα hβ₀' hm
  let P₀ := jacobiPoly ℝ α β₀ m
  have hm0 : 0 < m := by omega
  have hP₀_ne : P₀ ≠ 0 := jacobiPoly_ne_zero_of_gt_neg_one hα β₀ m
  have hP₀_root : P₀.eval x₀ = 0 := eval_jacobiLargestZero hα hβ₀' hm
  have hx₀_eq : x₀ = jacobiZero α β₀ m ⟨m - 1, by omega⟩ := by
    dsimp [x₀]; rw [jacobiLargestZero_def]; simp only [hm0, ↓reduceDIte]
  have hP₀_pos_right : ∀ x ∈ Set.Ioc x₀ 1, 0 < P₀.eval x := fun x hx ↦ by
    have hgt : ∀ j : Fin m, jacobiZero α β₀ m j < x := fun j ↦
      lt_of_le_of_lt ((strictMono_jacobiZero hα hβ₀' m).monotone
        (by change j.1 ≤ m - 1; omega)) (hx₀_eq ▸ hx.1)
    have hnorm := eval_pos_normalizedJacobiPoly_of_gt_zeros hα hβ₀' m hgt
    rw [eval_normalizedJacobiPoly] at hnorm
    exact pos_of_mul_pos_left hnorm (inv_nonneg.mpr (eval_one_jacobiPoly_pos hα β₀ m).le)
  let ε₁ := min (ε / 2) (min ((1 - x₀) / 2)
    (if hm2 : 2 ≤ m then (x₀ - jacobiZero α β₀ m ⟨m - 2, by omega⟩) / 2 else (x₀ + 1) / 2))
  have hε₁_pos : 0 < ε₁ := by
    dsimp only [ε₁]; refine lt_min (half_pos hε) (lt_min (by linarith [hx₀.2]) ?_)
    split_ifs with hm2
    · have hlt := strictMono_jacobiZero hα hβ₀' m
        (show (⟨m - 2, by omega⟩ : Fin m) < ⟨m - 1, by omega⟩ from Fin.mk_lt_mk.mpr (by omega))
      rw [← hx₀_eq] at hlt; linarith
    · linarith [hx₀.1]
  have hleft_mem : x₀ - ε₁ ∈ Set.Ioo (-1 : ℝ) x₀ := by
    refine ⟨?_, by linarith⟩
    have hle3 : ε₁ ≤ if hm2 : 2 ≤ m then
        (x₀ - jacobiZero α β₀ m ⟨m - 2, by omega⟩) / 2 else (x₀ + 1) / 2 :=
      (min_le_right _ _).trans (min_le_right _ _)
    split_ifs at hle3 with hm2
    · linarith [(jacobiZero_mem_Ioo hα hβ₀' m ⟨m - 2, by omega⟩).1]
    · linarith [hx₀.1]
  have hright_mem : x₀ + ε₁ ∈ Set.Ioo x₀ 1 := by
    have hle2 : ε₁ ≤ (1 - x₀) / 2 := (min_le_right _ _).trans (min_le_left _ _)
    exact ⟨by linarith, by linarith [hx₀.2]⟩
  have hP₀_left_neg : P₀.eval (x₀ - ε₁) < 0 := by
    have hno_root : ∀ z ∈ Set.Icc (x₀ - ε₁) x₀, z ≠ x₀ → P₀.eval z ≠ 0 := by
      intro z hz hzne hz0
      obtain ⟨k, rfl⟩ := (mem_roots_jacobiPoly_iff_exists_jacobiZero hα hβ₀').mp
        ((mem_roots hP₀_ne).mpr hz0)
      have hk_lt : k.1 < m - 1 := by
        refine Nat.lt_of_le_of_ne (by have := k.isLt; omega) fun heq ↦ hzne ?_
        rw [hx₀_eq]; congr 1; exact Fin.ext heq
      have hm2 : 2 ≤ m := by omega
      have hle1 : jacobiZero α β₀ m k ≤ jacobiZero α β₀ m ⟨m - 2, by omega⟩ :=
        (strictMono_jacobiZero hα hβ₀' m).monotone (Fin.mk_le_mk.mpr (by omega))
      have hle3 : ε₁ ≤ (x₀ - jacobiZero α β₀ m ⟨m - 2, by omega⟩) / 2 := by
        have h : ε₁ ≤ if hm2 : 2 ≤ m then
            (x₀ - jacobiZero α β₀ m ⟨m - 2, by omega⟩) / 2 else (x₀ + 1) / 2 :=
          (min_le_right _ _).trans (min_le_right _ _)
        simpa [hm2] using h
      linarith [hz.1]
    have hder_pos : 0 < P₀.derivative.eval x₀ := by
      obtain ⟨r, rfl⟩ : ∃ r : ℕ, m = r + 1 := ⟨m - 1, by omega⟩
      dsimp only [P₀]
      rw [derivative_jacobiPoly_succ ℝ α β₀ r, eval_mul, eval_C]
      have hc_pos : 0 < ((r : ℝ) + α + β₀ + 2) / 2 := by
        have : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg _
        linarith
      refine mul_pos hc_pos ?_
      have hnorm := eval_pos_normalizedJacobiPoly_of_gt_zeros (α := α + 1) (β := β₀ + 1)
        (by linarith) (by linarith) r (x := x₀) fun k ↦ by
          have hint : jacobiZero (α + 1) (β₀ + 1) r k <
              jacobiZero α β₀ (r + 1) ⟨k.1 + 1, by omega⟩ :=
            (jacobiZero_interlace_deriv hα hβ₀' r k).2
          have hle : jacobiZero α β₀ (r + 1) ⟨k.1 + 1, by omega⟩ ≤ x₀ := by
            rw [hx₀_eq]
            exact (strictMono_jacobiZero hα hβ₀' (r + 1)).monotone
              (Fin.le_def.mpr (by simp))
          linarith
      rw [eval_normalizedJacobiPoly] at hnorm
      exact pos_of_mul_pos_left hnorm
        (inv_nonneg.mpr (eval_one_jacobiPoly_pos (by linarith) (β₀ + 1) r).le)
    have hslope := (_root_.Polynomial.hasDerivAt P₀ x₀).tendsto_slope_zero_left
    rw [hP₀_root] at hslope
    obtain ⟨t, ht_slope, ht_gt_neg_ε₁, ht_neg⟩ :=
      (((hslope.eventually (lt_mem_nhds hder_pos)).and
        (Ioo_mem_nhdsLT (neg_lt_zero.mpr hε₁_pos)))).exists
    rw [sub_zero] at ht_slope
    have hneg_t : P₀.eval (x₀ + t) < 0 := by
      have hprod : 0 < (-t)⁻¹ * (-P₀.eval (x₀ + t)) := by
        have hinv : (-t)⁻¹ * (-P₀.eval (x₀ + t)) = t⁻¹ * P₀.eval (x₀ + t) := by
          rw [inv_neg, neg_mul_neg]
        change 0 < t⁻¹ * P₀.eval (x₀ + t) at ht_slope
        linarith
      have hneg' := pos_of_mul_pos_right hprod (inv_nonneg.mpr (by linarith))
      linarith
    by_contra hnonneg; push Not at hnonneg
    obtain ⟨z, hz_Icc, hz0⟩ := intermediate_value_Icc' (by linarith : x₀ - ε₁ ≤ x₀ + t)
      P₀.continuous.continuousOn ⟨hneg_t.le, hnonneg⟩
    exact hno_root z ⟨hz_Icc.1, hz_Icc.2.trans (by linarith)⟩ (by linarith [hz_Icc.2]) hz0
  have heval_cont (x : ℝ) : Continuous (fun β : ℝ ↦ (jacobiPoly ℝ α β m).eval x) := by
    simp_rw [jacobiPoly_def, eval_finsetSum, eval_mul, eval_C]
    have hterm : ∀ k : ℕ, Continuous (fun β : ℝ ↦
        Ring.choose (α + (m : ℝ)) k * Ring.choose (β + (m : ℝ)) (m - k) *
          ((C (2 : ℝ)⁻¹ * (X - 1)) ^ (m - k)).eval x *
          ((C (2 : ℝ)⁻¹ * (X + 1)) ^ k).eval x) := fun k ↦ by
      refine Continuous.mul (Continuous.mul (continuous_const.mul ?_) continuous_const)
        continuous_const
      induction (m - k) with
      | zero => simp [continuous_const]
      | succ d ih =>
        have hch : ∀ β : ℝ, Ring.choose (β + (m : ℝ)) (d + 1) =
            Ring.choose (β + (m : ℝ)) d * ((β + (m : ℝ) - (d : ℝ)) / ((d : ℝ) + 1)) := fun β ↦ by
          have h := Ring.choose_smul_choose (β + (m : ℝ)) (show d ≤ d + 1 by omega)
          rw [Nat.choose_succ_self_right, nsmul_eq_mul, Nat.add_sub_cancel_left,
            Ring.choose_one_right] at h
          have hd1 : (d : ℝ) + 1 ≠ 0 := by positivity
          rw [← mul_div_assoc, eq_div_iff hd1]; push_cast at h ⊢; linear_combination h
        simp_rw [hch]; exact ih.mul (by fun_prop)
    have hfun : Continuous (fun β : ℝ ↦ ∑ k ∈ Finset.range (m + 1),
        Ring.choose (α + (m : ℝ)) k * Ring.choose (β + (m : ℝ)) (m - k) *
          ((C (2 : ℝ)⁻¹ * (X - 1)) ^ (m - k)).eval x *
          ((C (2 : ℝ)⁻¹ * (X + 1)) ^ k).eval x) := by fun_prop
    exact hfun
  obtain ⟨c_min, hc_mem, hc_min⟩ := isCompact_Icc.exists_isMinOn
    (Set.nonempty_Icc.mpr (show x₀ + ε₁ ≤ 1 from hright_mem.2.le))
    P₀.continuous.continuousOn
  have hc_pos : 0 < P₀.eval c_min := hP₀_pos_right c_min ⟨by linarith [hc_mem.1], hc_mem.2⟩
  have hunif_Icc : ∀ᶠ β in 𝓝 β₀, ∀ x ∈ Set.Icc (x₀ + ε₁) 1,
      0 < (jacobiPoly ℝ α β m).eval x := by
    rw [Metric.eventually_nhds_iff]
    have hcoeff_cont : ∀ k : ℕ,
        Continuous (fun β : ℝ ↦ Ring.choose (β + (m : ℝ)) (m - k)) := fun k ↦ by
      induction (m - k) with
      | zero => simp [continuous_const]
      | succ d ih =>
        have hch : ∀ β : ℝ, Ring.choose (β + (m : ℝ)) (d + 1) =
            Ring.choose (β + (m : ℝ)) d * ((β + (m : ℝ) - (d : ℝ)) / ((d : ℝ) + 1)) := fun β ↦ by
          have h := Ring.choose_smul_choose (β + (m : ℝ)) (show d ≤ d + 1 by omega)
          rw [Nat.choose_succ_self_right, nsmul_eq_mul, Nat.add_sub_cancel_left,
            Ring.choose_one_right] at h
          have hd1 : (d : ℝ) + 1 ≠ 0 := by positivity
          rw [← mul_div_assoc, eq_div_iff hd1]; push_cast at h ⊢; linear_combination h
        simp_rw [hch]; exact ih.mul (by fun_prop)
    have hsum_cont : Continuous (fun β : ℝ ↦ ∑ k ∈ Finset.range (m + 1),
        |Ring.choose (α + (m : ℝ)) k| *
          |Ring.choose (β + (m : ℝ)) (m - k) - Ring.choose (β₀ + (m : ℝ)) (m - k)|) := by
      have hterm : ∀ k : ℕ, Continuous (fun β : ℝ ↦
          |Ring.choose (α + (m : ℝ)) k| *
            |Ring.choose (β + (m : ℝ)) (m - k) - Ring.choose (β₀ + (m : ℝ)) (m - k)|) :=
        fun k ↦ continuous_const.mul ((hcoeff_cont k).sub continuous_const).abs
      fun_prop
    have hsum0 : (∑ k ∈ Finset.range (m + 1), |Ring.choose (α + (m : ℝ)) k| *
        |Ring.choose (β₀ + (m : ℝ)) (m - k) - Ring.choose (β₀ + (m : ℝ)) (m - k)|) = 0 := by simp
    obtain ⟨δu, hδu_pos, hδu⟩ :=
      Metric.continuousAt_iff.mp hsum_cont.continuousAt (P₀.eval c_min / 2) (half_pos hc_pos)
    rw [hsum0] at hδu
    refine ⟨δu, hδu_pos, fun {β} hβ x hx ↦ ?_⟩
    have hx_Icc : x ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith [hx₀.1, hx.1], hx.2⟩
    have hterm_le : ∀ k ∈ Finset.range (m + 1),
        |((C (Ring.choose (α + (m : ℝ)) k * Ring.choose (β + (m : ℝ)) (m - k)) *
            (C (2 : ℝ)⁻¹ * (X - 1)) ^ (m - k) * (C (2 : ℝ)⁻¹ * (X + 1)) ^ k).eval x) -
          ((C (Ring.choose (α + (m : ℝ)) k * Ring.choose (β₀ + (m : ℝ)) (m - k)) *
            (C (2 : ℝ)⁻¹ * (X - 1)) ^ (m - k) * (C (2 : ℝ)⁻¹ * (X + 1)) ^ k).eval x)| ≤
          |Ring.choose (α + (m : ℝ)) k| *
            |Ring.choose (β + (m : ℝ)) (m - k) - Ring.choose (β₀ + (m : ℝ)) (m - k)| := by
      intro k _
      simp only [eval_mul, eval_C, eval_pow, eval_sub, eval_add, eval_one, eval_X]
      rw [← sub_mul, ← sub_mul, ← mul_sub, abs_mul, abs_mul, abs_mul, abs_pow, abs_pow]
      have hA_le : |(2 : ℝ)⁻¹ * (x - 1)| ≤ 1 := by
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2⁻¹),
          abs_of_nonpos (by linarith [hx_Icc.2])]
        linarith [hx_Icc.1]
      have hB_le : |(2 : ℝ)⁻¹ * (x + 1)| ≤ 1 := by
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2⁻¹),
          abs_of_nonneg (by linarith [hx_Icc.1])]
        linarith [hx_Icc.2]
      calc |Ring.choose (α + (m : ℝ)) k| *
              |Ring.choose (β + (m : ℝ)) (m - k) - Ring.choose (β₀ + (m : ℝ)) (m - k)| *
              |(2 : ℝ)⁻¹ * (x - 1)| ^ (m - k) * |(2 : ℝ)⁻¹ * (x + 1)| ^ k
          ≤ |Ring.choose (α + (m : ℝ)) k| *
              |Ring.choose (β + (m : ℝ)) (m - k) - Ring.choose (β₀ + (m : ℝ)) (m - k)| *
              1 * 1 := by
            gcongr
            · exact pow_le_one₀ (abs_nonneg _) hA_le
            · exact pow_le_one₀ (abs_nonneg _) hB_le
        _ = _ := by ring
    have hdiff_le : |(jacobiPoly ℝ α β m).eval x - P₀.eval x| ≤
        ∑ k ∈ Finset.range (m + 1), |Ring.choose (α + (m : ℝ)) k| *
          |Ring.choose (β + (m : ℝ)) (m - k) - Ring.choose (β₀ + (m : ℝ)) (m - k)| := by
      dsimp only [P₀]; simp_rw [jacobiPoly_def, eval_finsetSum, ← Finset.sum_sub_distrib]
      exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hterm_le)
    have hsum_lt := hδu hβ
    rw [Real.dist_eq, sub_zero,
      abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ by positivity)] at hsum_lt
    have hmin_le : P₀.eval c_min ≤ P₀.eval x := isMinOn_iff.mp hc_min x hx
    linarith [(abs_le.mp (hdiff_le.trans hsum_lt.le)).1]
  have hev : ∀ᶠ β in 𝓝[Set.Ioi (-1 : ℝ)] β₀,
      dist (jacobiLargestZero α β m) x₀ < ε := by
    have hnhds : 𝓝[Set.Ioi (-1 : ℝ)] β₀ ≤ 𝓝 β₀ := nhdsWithin_le_nhds
    filter_upwards [hnhds ((heval_cont (x₀ - ε₁)).tendsto β₀ (gt_mem_nhds hP₀_left_neg)),
      hnhds ((heval_cont (x₀ + ε₁)).tendsto β₀ (lt_mem_nhds (hP₀_pos_right _
        ⟨hright_mem.1, hright_mem.2.le⟩))),
      hnhds hunif_Icc, self_mem_nhdsWithin] with β hneg_β hpos_β hge_β (hβ : -1 < β)
    obtain ⟨z, hz_Icc, hz0⟩ := intermediate_value_Icc (by linarith : x₀ - ε₁ ≤ x₀ + ε₁)
      (jacobiPoly ℝ α β m).continuous.continuousOn ⟨hneg_β.le, hpos_β.le⟩
    obtain ⟨j, rfl⟩ := (mem_roots_jacobiPoly_iff_exists_jacobiZero hα hβ).mp
      ((mem_roots (jacobiPoly_ne_zero_of_gt_neg_one hα β m)).mpr hz0)
    have hj_le : jacobiZero α β m j ≤ jacobiLargestZero α β m := by
      rw [jacobiLargestZero_def]; simp only [hm0, ↓reduceDIte]
      exact (strictMono_jacobiZero hα hβ m).monotone (by change j.1 ≤ m - 1; omega)
    have htop_lt : jacobiLargestZero α β m < x₀ + ε₁ := by
      by_contra hge_top; push Not at hge_top
      have hpos_top := hge_β (jacobiLargestZero α β m)
        ⟨hge_top, (jacobiLargestZero_mem_Ioo hα hβ hm).2.le⟩
      linarith [eval_jacobiLargestZero hα hβ hm]
    rw [Real.dist_eq, abs_lt]
    have hε₁_half : ε₁ ≤ ε / 2 := min_le_left _ _
    exact ⟨by linarith [hz_Icc.1, hj_le], by linarith⟩
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  obtain ⟨δ, hδ_pos, hδ⟩ := hev
  exact ⟨δ, hδ_pos, fun {β} hmem hβ ↦ hδ hβ hmem⟩

end Polynomial

end Papers.arxiv_2608_01404
