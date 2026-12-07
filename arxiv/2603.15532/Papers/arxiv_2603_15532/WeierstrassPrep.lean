module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Phi Dung Hoang, Hong Duc Nguyen, "On the
   separation Łojasiewicz exponents of real analytic sets in the real plane", arXiv:2603.15532 (v2),
   https://arxiv.org/abs/2603.15532. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import TauCeti.Analysis.Analytic.Complexification.Weierstrass
public import TauCeti.RingTheory.LaurentSeries.Puiseux.AlgClosure
public import Papers.arxiv_2603_15532.SeparationExponent
public import Papers.arxiv_2603_15532.DistantSliding
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Splits
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# Real Weierstrass Preparation and Puiseux Root Completeness

Bridges mini-regular real analytic germs `IsMiniRegularInX f m` to Weierstrass preparation
(`exists_weierstrassPreparation_real`) and `TauCeti.puiseuxField.instIsAlgClosed`, defining
`puiseuxRoots f` and `realPuiseuxRoots f` for Phi-Dung Hoang and Hong-Duc Nguyen, *On the separation
Łojasiewicz exponents of real analytic sets in the real plane* (`arXiv:2603.15532v2`), proved under
standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2603.15532».exists_weierstrass_factorization_of_isMiniRegularInX`
* `Papers.«arxiv-2603.15532».exists_weierstrass_puiseuxPoly`
* `Papers.«arxiv-2603.15532».puiseuxRoots`, `Papers.«arxiv-2603.15532».realPuiseuxRoots`
* `Papers.«arxiv-2603.15532».exists_sliding_puiseuxRoot`
* `Papers.«arxiv-2603.15532».realApprox_eq_psi_add_single_of_sliding_im_ne_zero`

## Source correspondence

* `Separation_Loj_8.tex`, Subsections
  `\label{subsection-key-lemmas}` & `\label{real-approx}` (Eq. `\label{real-approximation2}`, l.
  253) and Section `\label{Section3}` (l. 296).

## Formalization notes

None in this module.
-/

public section

open Filter HahnSeries Metric Set Topology
open scoped ComplexConjugate Polynomial

namespace Papers.arxiv_2603_15532

/-! ### 1. Local Taylor Congruence and Formal Puiseux Substitution Algebra -/

/-- Bivariate Taylor coefficients at `(0, 0)` depend only on the germ of `f` at `(0, 0)`. -/
theorem taylorCoeff2D_congr {f₁ f₂ : ℝ → ℝ → ℝ}
    (h : Function.uncurry f₁ =ᶠ[𝓝 (0, 0)] Function.uncurry f₂) (i j : ℕ) :
    taylorCoeff2D f₁ i j = taylorCoeff2D f₂ i j := by
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp h
  have hev_x : (fun x ↦ iteratedDeriv j (fun y ↦ f₁ x y) 0) =ᶠ[𝓝 (0 : ℝ)]
      fun x ↦ iteratedDeriv j (fun y ↦ f₂ x y) 0 := by
    rw [Filter.EventuallyEq, Metric.eventually_nhds_iff]
    refine ⟨δ / 2, half_pos hδ, fun x hx ↦ ?_⟩
    have hev_y : (fun y ↦ f₁ x y) =ᶠ[𝓝 (0 : ℝ)] fun y ↦ f₂ x y := by
      rw [Filter.EventuallyEq, Metric.eventually_nhds_iff]
      refine ⟨δ / 2, half_pos hδ, fun y hy ↦ hball (y := (x, y)) ?_⟩
      rw [Prod.dist_eq]; exact max_lt (hx.trans (half_lt_self hδ)) (hy.trans (half_lt_self hδ))
    exact hev_y.iteratedDeriv_eq j
  rw [taylorCoeff2D_def, taylorCoeff2D_def, hev_x.iteratedDeriv_eq i]

/-- Shifted Taylor series `shiftSeries` depend only on the germ of `f` at `(0, 0)`. -/
theorem shiftSeries_congr {f₁ f₂ : ℝ → ℝ → ℝ}
    (h : Function.uncurry f₁ =ᶠ[𝓝 (0, 0)] Function.uncurry f₂) (ϕ : PuiseuxSeries) (k : ℕ) :
    shiftSeries f₁ ϕ k = shiftSeries f₂ ϕ k := by
  ext q; simp only [puiseuxCoeff_shiftSeries, shiftCoeffAt_def, taylorCoeff2D_congr h]

/-- Formal Puiseux substitution `substPuiseux` depends only on the germ of `f` at `(0, 0)`. -/
theorem substPuiseux_congr {f₁ f₂ : ℝ → ℝ → ℝ}
    (h : Function.uncurry f₁ =ᶠ[𝓝 (0, 0)] Function.uncurry f₂) (ϕ : PuiseuxSeries) :
    substPuiseux f₁ ϕ = substPuiseux f₂ ϕ := by
  rw [substPuiseux_def, substPuiseux_def, shiftSeries_congr h ϕ 0]

private theorem iteratedDeriv_snd_eq_fderiv_eval {f : ℝ → ℝ → ℝ} {x y : ℝ}
    (hf : ContDiffAt ℝ ⊤ (Function.uncurry f) (x, y)) (j : ℕ) :
    iteratedDeriv j (fun y' ↦ f x y') y =
      iteratedFDeriv ℝ j (Function.uncurry f) (x, y) (fun _ ↦ ((0 : ℝ), (1 : ℝ))) := by
  induction j generalizing y with
  | zero => simp
  | succ j ih =>
    have hev : (fun y' ↦ iteratedDeriv j (fun y'' ↦ f x y'') y') =ᶠ[𝓝 y]
        fun y' ↦ iteratedFDeriv ℝ j (Function.uncurry f) (x, y') (fun _ ↦ ((0 : ℝ), (1 : ℝ))) :=
      ((continuousAt_const.prodMk continuousAt_id).eventually (hf.eventually (by simp))).mono
        fun y' hy' ↦ ih hy'
    rw [iteratedDeriv_succ, hev.deriv_eq, iteratedFDeriv_succ_apply_left]
    have hdiff_it : DifferentiableAt ℝ (iteratedFDeriv ℝ j (Function.uncurry f)) (x, y) :=
      (hf.iteratedFDeriv_right (m := 1) (by simp)).differentiableAt one_ne_zero
    let evalL := ContinuousMultilinearMap.apply ℝ (fun _ : Fin j ↦ ℝ × ℝ) ℝ
      (fun _ ↦ ((0 : ℝ), (1 : ℝ)))
    have hline : HasDerivAt (fun y' : ℝ ↦ (x, y')) ((0 : ℝ), (1 : ℝ)) y :=
      (hasDerivAt_const y x).prodMk (hasDerivAt_id y)
    have hcomp := HasFDerivAt.comp_hasDerivAt y
      (evalL.differentiableAt.comp (x, y) hdiff_it).hasFDerivAt hline
    change deriv ((⇑evalL ∘ iteratedFDeriv ℝ j (Function.uncurry f)) ∘ Prod.mk x) y = _
    rw [hcomp.deriv, (evalL.hasFDerivAt.comp (x, y) hdiff_it.hasFDerivAt).fderiv,
      ContinuousLinearMap.comp_apply]; rfl

private theorem contDiffAt_iteratedDeriv_snd_zero {f : ℝ → ℝ → ℝ}
    (hf : ContDiffAt ℝ ⊤ (Function.uncurry f) (0, 0)) (j : ℕ) :
    ContDiffAt ℝ ⊤ (fun x ↦ iteratedDeriv j (fun y ↦ f x y) 0) 0 := by
  refine ContDiffAt.congr_of_eventuallyEq ?_
    (((continuousAt_id.prodMk continuousAt_const).eventually (hf.eventually (by simp))).mono
      fun x hx ↦ iteratedDeriv_snd_eq_fderiv_eval hx j)
  have heval : ContDiff ℝ ⊤ (ContinuousMultilinearMap.apply ℝ (fun _ : Fin j ↦ ℝ × ℝ) ℝ
      (fun _ ↦ ((0 : ℝ), (1 : ℝ)))) := ContinuousLinearMap.contDiff _
  exact ContDiffAt.comp (f := fun x : ℝ ↦ (x, (0 : ℝ))) (0 : ℝ)
    (heval.contDiffAt.comp (0, 0) (hf.iteratedFDeriv_right (by simp)))
    (contDiffAt_id.prodMk contDiffAt_const)

/-- Additivity of bivariate Taylor coefficients for real analytic germs at `(0, 0)`. -/
theorem taylorCoeff2D_add {f₁ f₂ : ℝ → ℝ → ℝ}
    (hf₁ : AnalyticAt ℝ (Function.uncurry f₁) (0, 0))
    (hf₂ : AnalyticAt ℝ (Function.uncurry f₂) (0, 0)) (i j : ℕ) :
    taylorCoeff2D (fun x y ↦ f₁ x y + f₂ x y) i j =
      taylorCoeff2D f₁ i j + taylorCoeff2D f₂ i j := by
  have hc₁ : ContDiffAt ℝ ⊤ _ _ := hf₁.contDiffAt
  have hc₂ : ContDiffAt ℝ ⊤ _ _ := hf₂.contDiffAt
  have hinner : (fun x ↦ iteratedDeriv j (fun y ↦ f₁ x y + f₂ x y) 0) =ᶠ[𝓝 (0 : ℝ)]
      fun x ↦ iteratedDeriv j (fun y ↦ f₁ x y) 0 + iteratedDeriv j (fun y ↦ f₂ x y) 0 := by
    have hx₁ := (continuousAt_id.prodMk continuousAt_const).eventually (hc₁.eventually (by simp))
    have hx₂ := (continuousAt_id.prodMk continuousAt_const).eventually (hc₂.eventually (by simp))
    exact (hx₁.and hx₂).mono fun x ⟨h1, h2⟩ ↦ iteratedDeriv_add
      ((h1.comp 0 (contDiffAt_const.prodMk contDiffAt_id)).of_le le_top)
      ((h2.comp 0 (contDiffAt_const.prodMk contDiffAt_id)).of_le le_top)
  rw [taylorCoeff2D_def, hinner.iteratedDeriv_eq, iteratedDeriv_fun_add
    ((contDiffAt_iteratedDeriv_snd_zero hc₁ j).of_le (m := i) le_top)
    ((contDiffAt_iteratedDeriv_snd_zero hc₂ j).of_le (m := i) le_top),
    add_div, ← taylorCoeff2D_def, ← taylorCoeff2D_def]

/-- Additivity of `substPuiseux` for real analytic germs at `(0, 0)`. -/
theorem substPuiseux_add {f₁ f₂ : ℝ → ℝ → ℝ}
    (hf₁ : AnalyticAt ℝ (Function.uncurry f₁) (0, 0))
    (hf₂ : AnalyticAt ℝ (Function.uncurry f₂) (0, 0)) (ϕ : PuiseuxSeries) :
    substPuiseux (fun x y ↦ f₁ x y + f₂ x y) ϕ = substPuiseux f₁ ϕ + substPuiseux f₂ ϕ := by
  ext q; simp only [substPuiseux_def, puiseuxCoeff_add, puiseuxCoeff_shiftSeries, shiftCoeffAt_def,
    taylorCoeff2D_add hf₁ hf₂, Complex.ofReal_add, mul_add, add_mul, Finset.sum_add_distrib]

private theorem one_eq_single_zero : (1 : PuiseuxSeries) = TauCeti.puiseuxField.single ℂ 0 1 := by
  ext r; simp [puiseuxCoeff_def, HahnSeries.coeff_one]

private theorem taylorCoeff2D_snd_of_ne_zero (c : ℝ → ℝ) {i : ℕ} (hi : i ≠ 0) (j : ℕ) :
    taylorCoeff2D (fun _ y ↦ c y) i j = 0 := by simp [taylorCoeff2D_def, iteratedDeriv_const, hi]

/-- Formal Puiseux substitution into a constant function `a : ℝ`. -/
theorem substPuiseux_const (a : ℝ) (ϕ : PuiseuxSeries) :
    substPuiseux (fun _ _ ↦ a) ϕ = TauCeti.puiseuxField.single ℂ 0 (a : ℂ) := by
  ext q; rw [substPuiseux_def, puiseuxCoeff_shiftSeries, shiftCoeffAt_def, Finset.sum_eq_single 0]
  · rw [Finset.sum_eq_single 0]
    · rw [Nat.sub_zero, pow_zero, pow_zero, mul_one, one_eq_single_zero]; simp [taylorCoeff2D_def]
    · intro j _ hj0; simp [taylorCoeff2D_def, iteratedDeriv_const, hj0]
    · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.zero_lt_succ _)) hnot
  · intro i _ hi0; exact Finset.sum_eq_zero fun j _ ↦ by
      rw [taylorCoeff2D_snd_of_ne_zero (fun _ ↦ a) hi0 j]; simp
  · intro hnot; exact absurd (Finset.mem_Icc.mpr ⟨le_rfl, Nat.zero_le _⟩) hnot

private theorem substPuiseux_finset_sum {ι : Type*} (s : Finset ι) (F : ι → ℝ → ℝ → ℝ)
    (hF : ∀ i ∈ s, AnalyticAt ℝ (Function.uncurry (F i)) (0, 0)) (ϕ : PuiseuxSeries) :
    substPuiseux (fun x y ↦ ∑ i ∈ s, F i x y) ϕ = ∑ i ∈ s, substPuiseux (F i) ϕ := by
  classical
  induction s using Finset.induction_on with
  | empty => ext q; simp [substPuiseux_const]
  | @insert a s ha ih =>
    have hs_an : AnalyticAt ℝ (Function.uncurry (fun x y ↦ ∑ i ∈ s, F i x y)) (0, 0) :=
      (show Function.uncurry (fun x y ↦ ∑ i ∈ s, F i x y) = ∑ i ∈ s, Function.uncurry (F i) by
        ext ⟨x, y⟩; simp) ▸ Finset.analyticAt_sum s fun i hi ↦ hF i (Finset.mem_insert_of_mem hi)
    have hfun : (fun x y ↦ ∑ i ∈ insert a s, F i x y) =
        fun x y ↦ F a x y + ∑ i ∈ s, F i x y := by ext x y; exact Finset.sum_insert ha
    rw [hfun, substPuiseux_add (hF a (Finset.mem_insert_self a s)) hs_an, Finset.sum_insert ha,
      ih (fun i hi ↦ hF i (Finset.mem_insert_of_mem hi))]

/-- Formal Puiseux substitution into `(x, y) ↦ x` recovers `ϕ` when `0 < puiseuxOrder ϕ`. -/
theorem substPuiseux_fst {ϕ : PuiseuxSeries} (hϕ : (0 : WithTop ℚ) < puiseuxOrder ϕ) :
    substPuiseux (fun x _ ↦ x) ϕ = ϕ := by
  have ht10 : taylorCoeff2D (fun x _ ↦ x) 1 0 = 1 := by simp [taylorCoeff2D_def]
  have ht_other : ∀ i j : ℕ, ¬ (i = 1 ∧ j = 0) → taylorCoeff2D (fun x _ ↦ x) i j = 0 := by
    intro i j hne; by_cases hj0 : j = 0
    · subst hj0; cases i with
      | zero => simp [taylorCoeff2D_def]
      | succ i' =>
        simp [taylorCoeff2D_def, iteratedDeriv_succ', iteratedDeriv_const,
          show i' ≠ 0 from fun h0 ↦ hne ⟨by omega, rfl⟩]
    · simp [taylorCoeff2D_def, iteratedDeriv_const, hj0]
  ext q; rw [substPuiseux_def, puiseuxCoeff_shiftSeries, shiftCoeffAt_def]
  by_cases hq : puiseuxCoeff ϕ q = 0
  · rw [hq]; refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
    by_cases h10 : i = 1 ∧ j = 0
    · rcases h10 with ⟨rfl, rfl⟩; simp [hq]
    · rw [ht_other i j h10]; simp
  · have hq_pos : 0 < q := by
      by_contra hle; push Not at hle; exact hq ((coe_lt_puiseuxOrder_iff.mp hϕ) q hle)
    have hB_pos : 1 ≤ substTruncationBound ϕ q := by
      rw [substTruncationBound_def]
      have := Int.one_le_ceil_iff.mpr (mul_pos hq_pos (Nat.cast_pos.mpr (puiseuxCommonDen ϕ).pos))
      omega
    rw [Finset.sum_eq_single 1]
    · rw [Finset.sum_eq_single 0]
      · rw [ht10]; simp
      · intro j _ hj0; rw [ht_other 1 j (fun h ↦ hj0 h.2)]; simp
      · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.zero_lt_succ _)) hnot
    · intro i _ hi1; exact Finset.sum_eq_zero fun j _ ↦ by rw [ht_other i j (fun h ↦ hi1 h.1)]; simp
    · intro hnot; exact absurd (Finset.mem_Icc.mpr ⟨Nat.zero_le 1, by omega⟩) hnot

private theorem substPuiseux_fst_pow {ϕ : PuiseuxSeries}
    (hϕ : (0 : WithTop ℚ) < puiseuxOrder ϕ) (k : ℕ) :
    substPuiseux (fun x _ ↦ x ^ k) ϕ = ϕ ^ k := by
  induction k with
  | zero => simpa [one_eq_single_zero.symm] using substPuiseux_const 1 ϕ
  | succ k ih =>
    rw [show (fun (x : ℝ) (_ : ℝ) ↦ x ^ (k + 1)) = fun x _ ↦ x ^ k * x from funext fun x ↦
      funext fun _ ↦ pow_succ x k, substPuiseux_mul _ _ (analyticAt_fst.pow k) analyticAt_fst hϕ,
      ih, substPuiseux_fst hϕ, pow_succ]

private theorem puiseuxY_pow_eq_single (j : ℕ) :
    puiseuxY ^ j = TauCeti.puiseuxField.single ℂ (j : ℚ) 1 := by
  induction j with
  | zero => simpa using one_eq_single_zero
  | succ j ih =>
    rw [pow_succ, ih, show puiseuxY = TauCeti.puiseuxField.single ℂ 1 1 from rfl]; ext q
    rw [puiseuxCoeff_def, Subalgebra.coe_mul, TauCeti.puiseuxField.coe_single,
      TauCeti.puiseuxField.coe_single, HahnSeries.coeff_mul_single, HahnSeries.coeff_single,
      puiseuxCoeff_single]
    push_cast; split_ifs with h1 h2 h2
    · simp
    · exact absurd (by linarith) h2
    · exact absurd (by linarith) h1
    · simp

private theorem puiseuxCoeff_substPuiseux_snd_nat (c : ℝ → ℝ) (ϕ : PuiseuxSeries) (j : ℕ) :
    puiseuxCoeff (substPuiseux (fun _ y ↦ c y) ϕ) (j : ℚ) =
      ((iteratedDeriv j c 0 / (j.factorial : ℝ) : ℝ) : ℂ) := by
  rw [substPuiseux_def, puiseuxCoeff_shiftSeries, shiftCoeffAt_def]; dsimp only
  have hj_le_B : j ≤ substTruncationBound ϕ (j : ℚ) := by
    rw [substTruncationBound_def, show (j : ℚ) * ((puiseuxCommonDen ϕ : ℕ) : ℚ) =
      (((j * (puiseuxCommonDen ϕ : ℕ) : ℕ) : ℤ) : ℚ) by push_cast; ring,
      Int.ceil_intCast, Int.toNat_natCast]
    exact Nat.le_mul_of_pos_right j (puiseuxCommonDen ϕ).pos
  rw [Finset.sum_eq_single 0]
  · rw [Finset.sum_eq_single j]
    · rw [Nat.sub_zero, pow_zero, one_mul, puiseuxY_pow_eq_single, puiseuxCoeff_single]
      simp [taylorCoeff2D_def]
    · intro k _ hkj; rw [Nat.sub_zero, pow_zero, one_mul, puiseuxY_pow_eq_single,
        puiseuxCoeff_single, ite_eq_right_iff.mpr (fun (hk : (k : ℚ) = (j : ℚ)) ↦
          absurd (Nat.cast_injective hk) hkj), mul_zero]
    · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hj_le_B)) hnot
  · intro i _ hi0; exact Finset.sum_eq_zero fun k _ ↦ by
      rw [taylorCoeff2D_snd_of_ne_zero c hi0 k]; simp
  · intro hnot; exact absurd (Finset.mem_Icc.mpr ⟨le_rfl, Nat.zero_le _⟩) hnot

private theorem puiseuxCoeff_substPuiseux_snd_of_forall_ne (c : ℝ → ℝ) (ϕ : PuiseuxSeries)
    {q : ℚ} (hq : ∀ j : ℕ, (j : ℚ) ≠ q) :
    puiseuxCoeff (substPuiseux (fun _ y ↦ c y) ϕ) q = 0 := by
  rw [substPuiseux_def, puiseuxCoeff_shiftSeries, shiftCoeffAt_def]
  refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
  by_cases hi0 : i = 0
  · subst hi0; rw [Nat.sub_zero, pow_zero, one_mul, puiseuxY_pow_eq_single, puiseuxCoeff_single,
      ite_eq_right_iff.mpr (fun hj ↦ absurd hj (hq j)), mul_zero]
  · rw [taylorCoeff2D_snd_of_ne_zero c hi0 j]; simp

/-- Substitution into `(x, y) ↦ c y` is independent of `ϕ`. -/
theorem substPuiseux_snd_indep (c : ℝ → ℝ) (ϕ : PuiseuxSeries) :
    substPuiseux (fun _ y ↦ c y) ϕ = substPuiseux (fun _ y ↦ c y) puiseuxY := by
  ext q; by_cases hex : ∃ j : ℕ, (j : ℚ) = q
  · obtain ⟨j, rfl⟩ := hex; simp only [puiseuxCoeff_substPuiseux_snd_nat]
  · push Not at hex; simp only [puiseuxCoeff_substPuiseux_snd_of_forall_ne _ _ hex]

/-- The `0`-coefficient of `substPuiseux u ϕ` is `(u 0 0 : ℂ)`. -/
theorem puiseuxCoeff_substPuiseux_zero (u : ℝ → ℝ → ℝ) (ϕ : PuiseuxSeries) :
    puiseuxCoeff (substPuiseux u ϕ) 0 = (u 0 0 : ℂ) := by
  rw [substPuiseux_def, puiseuxCoeff_shiftSeries, shiftCoeffAt_def]; dsimp only
  rw [show substTruncationBound ϕ 0 = 0 by rw [substTruncationBound_def]; simp,
    show Finset.Icc 0 (0 + 0) = {0} by simp, show Finset.range (0 + 1) = {0} by simp,
    Finset.sum_singleton, Finset.sum_singleton, Nat.sub_zero, pow_zero, pow_zero, mul_one,
    one_eq_single_zero]; simp

/-- If `u 0 0 ≠ 0`, then `substPuiseux u ϕ` has order `0`. -/
theorem puiseuxOrder_substPuiseux_eq_zero {u : ℝ → ℝ → ℝ} (hu0 : u 0 0 ≠ 0) (ϕ : PuiseuxSeries) :
    puiseuxOrder (substPuiseux u ϕ) = (0 : ℚ) :=
  puiseuxOrder_eq_coe_iff.mpr ⟨by rw [puiseuxCoeff_substPuiseux_zero]; exact mod_cast hu0,
    coe_le_puiseuxOrder_iff.mp (zero_le_puiseuxOrder_shiftSeries u ϕ 0)⟩

/-- If `u 0 0 ≠ 0`, then `substPuiseux u ϕ ≠ 0`. -/
theorem substPuiseux_ne_zero_of_ne_zero {u : ℝ → ℝ → ℝ} (hu0 : u 0 0 ≠ 0) (ϕ : PuiseuxSeries) :
    substPuiseux u ϕ ≠ 0 := by
  intro h0; have h := puiseuxOrder_substPuiseux_eq_zero hu0 ϕ
  rw [h0, puiseuxOrder_zero] at h; exact WithTop.top_ne_coe h

private theorem conjPuiseux_mul (A B : PuiseuxSeries) :
    conjPuiseux (A * B) = conjPuiseux A * conjPuiseux B := by
  have hsupp : ∀ C : PuiseuxSeries,
      (conjPuiseux C : HahnSeries ℚ ℂ).support = (C : HahnSeries ℚ ℂ).support := fun C ↦ by
    ext r; simp [HahnSeries.mem_support, ← puiseuxCoeff_def]
  ext q; rw [puiseuxCoeff_conjPuiseux, puiseuxCoeff_def, puiseuxCoeff_def, Subalgebra.coe_mul,
    Subalgebra.coe_mul, HahnSeries.coeff_mul, HahnSeries.coeff_mul, map_sum,
    show Finset.antidiagonal (conjPuiseux A : HahnSeries ℚ ℂ).isPWO_support
      (conjPuiseux B : HahnSeries ℚ ℂ).isPWO_support q =
      Finset.antidiagonal (A : HahnSeries ℚ ℂ).isPWO_support (B : HahnSeries ℚ ℂ).isPWO_support q
      by ext p; simp [Finset.mem_antidiagonal, hsupp]]
  exact Finset.sum_congr rfl fun p _ ↦ map_mul _ _ _

private theorem conjPuiseux_pow (A : PuiseuxSeries) (n : ℕ) :
    conjPuiseux (A ^ n) = conjPuiseux A ^ n := by
  induction n with
  | zero => ext q; simp [one_eq_single_zero]
  | succ n ih => rw [pow_succ, conjPuiseux_mul, ih, pow_succ]

/-- `substPuiseux` commutes with coefficientwise complex conjugation `conjPuiseux`. -/
theorem substPuiseux_conjPuiseux (f : ℝ → ℝ → ℝ) (ϕ : PuiseuxSeries) :
    substPuiseux f (conjPuiseux ϕ) = conjPuiseux (substPuiseux f ϕ) := by
  have hden : puiseuxCommonDen (conjPuiseux ϕ) = puiseuxCommonDen ϕ := by
    have hpred : (fun n : ℕ+ ↦ ∀ q ∈ (conjPuiseux ϕ : HahnSeries ℚ ℂ).support, q.den ∣ (n : ℕ)) =
        (fun n : ℕ+ ↦ ∀ q ∈ (ϕ : HahnSeries ℚ ℂ).support, q.den ∣ (n : ℕ)) := by
      ext n; simp [HahnSeries.mem_support, ← puiseuxCoeff_def]
    change Classical.choose _ = Classical.choose _; congr 1
  have hY : conjPuiseux puiseuxY = puiseuxY := conjPuiseux_eq_self_iff.mpr isRealPuiseux_puiseuxY
  ext q; simp only [puiseuxCoeff_conjPuiseux, substPuiseux_def, puiseuxCoeff_shiftSeries,
    shiftCoeffAt_def, substTruncationBound_def, hden, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← show conjPuiseux (ϕ ^ (i - 0) * puiseuxY ^ j) = conjPuiseux ϕ ^ (i - 0) * puiseuxY ^ j by
    rw [conjPuiseux_mul, conjPuiseux_pow, conjPuiseux_pow, hY], puiseuxCoeff_conjPuiseux]; simp

/-! ### 2. Real Weierstrass Preparation for Mini-Regular Germs -/

/-- If `IsMiniRegularInX f m`, the vertical slice `x ↦ f x 0` has analytic order `m` at `0`. -/
theorem analyticOrderAt_slice_eq_of_isMiniRegularInX {f : ℝ → ℝ → ℝ} {m : ℕ}
    (hf : IsMiniRegularInX f m) : analyticOrderAt (fun x ↦ f x 0) 0 = (m : ℕ∞) := by
  have hg : AnalyticAt ℝ (fun x ↦ f x 0) 0 :=
    hf.1.comp_of_eq (analyticAt_id.prod analyticAt_const) rfl
  rw [analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero hg]
  refine ⟨fun k hk ↦ ?_, fun hm0 ↦ hf.2.2 (by simp [taylorCoeff2D_def, hm0])⟩
  have ht := hf.2.1 k 0 (by omega)
  simp only [taylorCoeff2D_def, iteratedDeriv_zero, Nat.factorial_zero, Nat.cast_one, mul_one,
    div_eq_zero_iff] at ht
  exact ht.resolve_right (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k))

private theorem analyticAt_eval_monicOfCoeff {m : ℕ} {c : Fin m → ℝ → ℝ}
    (hc : ∀ i : Fin m, AnalyticAt ℝ (c i) 0) :
    AnalyticAt ℝ
      (Function.uncurry fun x y ↦ (TauCeti.Polynomial.monicOfCoeff (fun i ↦ c i y)).eval x)
      (0, 0) :=
  (show (Function.uncurry fun x y ↦ (TauCeti.Polynomial.monicOfCoeff (fun i ↦ c i y)).eval x) =
      (fun p : ℝ × ℝ ↦ p.1 ^ m) + ∑ i : Fin m, fun p : ℝ × ℝ ↦ c i p.2 * p.1 ^ (i : ℕ) by
    ext ⟨x, y⟩; simp [TauCeti.Polynomial.eval_monicOfCoeff]) ▸
    (analyticAt_fst.pow m).add (Finset.analyticAt_sum Finset.univ fun i _ ↦
      ((hc i).comp_of_eq analyticAt_snd rfl).mul (analyticAt_fst.pow (i : ℕ)))

private theorem taylorCoeff2D_monicOfCoeff_lt {m : ℕ} {c : Fin m → ℝ → ℝ}
    (hc : ∀ i : Fin m, AnalyticAt ℝ (c i) 0) (i : Fin m) (j : ℕ) :
    taylorCoeff2D (fun x y ↦ (TauCeti.Polynomial.monicOfCoeff (fun k ↦ c k y)).eval x) (i : ℕ) j =
      iteratedDeriv j (c i) 0 / (j.factorial : ℝ) := by
  let P : ℝ → ℝ → ℝ := fun x y ↦ (TauCeti.Polynomial.monicOfCoeff (fun k ↦ c k y)).eval x
  have hinner : ∀ x : ℝ, iteratedDeriv j (fun y ↦ P x y) 0 =
      (if j = 0 then x ^ m else 0) + ∑ k : Fin m, iteratedDeriv j (c k) 0 * x ^ (k : ℕ) := by
    intro x
    have hc_term : ∀ k ∈ (Finset.univ : Finset (Fin m)),
        ContDiffAt ℝ j (fun y ↦ c k y * x ^ (k : ℕ)) 0 :=
      fun k _ ↦ ((hc k).contDiffAt.of_le le_top).mul contDiffAt_const
    rw [show (fun y ↦ P x y) = (fun _ ↦ x ^ m) + fun y ↦ ∑ k : Fin m, c k y * x ^ (k : ℕ) from
      funext fun y ↦ TauCeti.Polynomial.eval_monicOfCoeff (fun k ↦ c k y) x,
      iteratedDeriv_add contDiffAt_const (ContDiffAt.sum hc_term), iteratedDeriv_const,
      iteratedDeriv_fun_sum hc_term]
    congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [show (fun y ↦ c k y * x ^ (k : ℕ)) = fun y ↦ x ^ (k : ℕ) * c k y by ext y; ring,
      iteratedDeriv_const_mul_field]; ring
  have hlead_deriv : iteratedDeriv (i : ℕ) (fun x : ℝ ↦ if j = 0 then x ^ m else 0) 0 = 0 := by
    by_cases hj0 : j = 0
    · simp only [hj0, ↓reduceIte]
      rw [iteratedDeriv_pow, zero_pow (Nat.sub_ne_zero_of_lt i.isLt), mul_zero]
    · simp [hj0]
  have hc_xterm : ∀ k ∈ (Finset.univ : Finset (Fin m)),
      ContDiffAt ℝ (i : ℕ) (fun x : ℝ ↦ iteratedDeriv j (c k) 0 * x ^ (k : ℕ)) 0 :=
    fun k _ ↦ contDiffAt_const.mul (contDiffAt_id.pow (k : ℕ))
  have hsum_deriv : iteratedDeriv (i : ℕ)
      (fun x : ℝ ↦ ∑ k : Fin m, iteratedDeriv j (c k) 0 * x ^ (k : ℕ)) 0 =
      iteratedDeriv j (c i) 0 * ((i : ℕ).factorial : ℝ) := by
    rw [iteratedDeriv_fun_sum hc_xterm, Finset.sum_eq_single i]
    · rw [iteratedDeriv_const_mul_field, iteratedDeriv_pow, Nat.sub_self, pow_zero, mul_one,
        Nat.descFactorial_self]
    · intro k _ hki; rw [iteratedDeriv_const_mul_field, iteratedDeriv_pow]
      by_cases hlt : (k : ℕ) < (i : ℕ)
      · rw [Nat.descFactorial_eq_zero_iff_lt.mpr hlt, Nat.cast_zero, zero_mul, mul_zero]
      · rw [zero_pow (Nat.sub_ne_zero_of_lt (lt_of_le_of_ne (not_lt.mp hlt)
          (fun heq ↦ hki (Fin.ext heq.symm)))), mul_zero, mul_zero]
    · intro hnot; exact absurd (Finset.mem_univ i) hnot
  have hc_lead : ContDiffAt ℝ (i : ℕ) (fun x : ℝ ↦ if j = 0 then x ^ m else 0) 0 := by
    by_cases hj0 : j = 0 <;> simp only [hj0, ↓reduceIte]
    · exact contDiffAt_id.pow m
    · exact contDiffAt_const
  rw [taylorCoeff2D_def]
  change iteratedDeriv (i : ℕ) (fun x ↦ iteratedDeriv j (fun y ↦ P x y) 0) 0 / _ = _
  rw [funext hinner, iteratedDeriv_fun_add hc_lead (ContDiffAt.sum hc_xterm), hlead_deriv,
    hsum_deriv, zero_add, mul_comm (((i : ℕ).factorial : ℝ)) (j.factorial : ℝ),
    mul_div_mul_right _ _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))]

/-- **Real Weierstrass Preparation**: if `IsMiniRegularInX f m`, `f` factors on `|x|, |y| < δ_w`
(`δ_w > 0`) as `W(x, y) * u(x, y)` with `c i` of order `≥ m - i` and `u` a nonvanishing unit. -/
theorem exists_weierstrass_factorization_of_isMiniRegularInX {f : ℝ → ℝ → ℝ} {m : ℕ}
    (hf : IsMiniRegularInX f m) :
    ∃ (c : Fin m → ℝ → ℝ) (u : ℝ → ℝ → ℝ) (δ_w : ℝ),
      0 < δ_w ∧ (∀ i : Fin m, AnalyticAt ℝ (c i) 0 ∧ c i 0 = 0) ∧
      (∀ (i : Fin m) (j : ℕ), (i : ℕ) + j < m → iteratedDeriv j (c i) 0 = 0) ∧
      (AnalyticAt ℝ (Function.uncurry u) (0, 0) ∧ u 0 0 ≠ 0) ∧
      (∀ x y : ℝ, |x| < δ_w → |y| < δ_w → u x y ≠ 0 ∧
        f x y = (TauCeti.Polynomial.monicOfCoeff (fun i ↦ c i y)).eval x * u x y) := by
  let Lswap : ((Fin 1 → ℝ) × ℝ) →L[ℝ] (ℝ × ℝ) :=
    (ContinuousLinearMap.snd ℝ (Fin 1 → ℝ) ℝ).prod
      ((ContinuousLinearMap.proj (0 : Fin 1)).comp (ContinuousLinearMap.fst ℝ (Fin 1 → ℝ) ℝ))
  obtain ⟨c', u', hc'_an, hc'_0, hu'_an, hu'_0, hfac'⟩ :=
    (hf.1.comp_of_eq (Lswap.analyticAt (0, 0)) (map_zero Lswap)).exists_weierstrassPreparation_real
      (analyticOrderAt_slice_eq_of_isMiniRegularInX hf)
  let Lpi : ℝ →L[ℝ] (Fin 1 → ℝ) := ContinuousLinearMap.pi fun _ ↦ ContinuousLinearMap.id ℝ ℝ
  let Lback : (ℝ × ℝ) →L[ℝ] ((Fin 1 → ℝ) × ℝ) :=
    (Lpi.comp (ContinuousLinearMap.snd ℝ ℝ ℝ)).prod (ContinuousLinearMap.fst ℝ ℝ ℝ)
  let c : Fin m → ℝ → ℝ := fun i y ↦ c' i (Lpi y)
  let u : ℝ → ℝ → ℝ := fun x y ↦ u' (Lback (x, y))
  let P : ℝ → ℝ → ℝ := fun x y ↦ (TauCeti.Polynomial.monicOfCoeff (fun i ↦ c i y)).eval x
  have hc_an : ∀ i : Fin m, AnalyticAt ℝ (c i) 0 := fun i ↦
    (hc'_an i).comp_of_eq (Lpi.analyticAt 0) (map_zero Lpi)
  have hc_0 : ∀ i : Fin m, c i 0 = 0 := fun i ↦ by dsimp only [c]; rw [map_zero Lpi]; exact hc'_0 i
  have hL0 : Lback (0, 0) = (0, 0) := map_zero Lback
  have hu_an : AnalyticAt ℝ (Function.uncurry u) (0, 0) :=
    hu'_an.comp_of_eq (Lback.analyticAt (0, 0)) hL0
  have hu_0 : u 0 0 ≠ 0 := by change u' (Lback (0, 0)) ≠ 0; rw [hL0]; exact hu'_0
  have hfac_ev : Function.uncurry f =ᶠ[𝓝 (0, 0)] Function.uncurry (fun x y ↦ P x y * u x y) := by
    have hcont : Tendsto Lback (𝓝 (0, 0)) (𝓝 (0, 0)) := by
      simpa [hL0] using Lback.continuous.tendsto (0, 0)
    refine (hcont.eventually hfac').mono fun ⟨x, y⟩ hp ↦ ?_
    change f (Lswap (Lback (x, y))).1 (Lswap (Lback (x, y))).2 = P x y * u x y
    rw [show f (Lswap (Lback (x, y))).1 (Lswap (Lback (x, y))).2 =
      (Function.uncurry f ∘ Lswap) (Lback (x, y)) from rfl, hp]; simp [P, c, u, Lback]
  have hP_an : AnalyticAt ℝ (Function.uncurry P) (0, 0) := analyticAt_eval_monicOfCoeff hc_an
  have hP_vanish : ∀ n : ℕ, n < m → ∀ a b : ℕ, a + b = n → taylorCoeff2D P a b = 0 := by
    intro n; induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro hnm a b hab
      have hcongr := taylorCoeff2D_congr hfac_ev a b
      rw [hf.2.1 a b (hab ▸ hnm), taylorCoeff2D_mul P u hP_an hu_an a b,
        Finset.sum_eq_single a] at hcongr
      · rw [Finset.sum_eq_single b] at hcongr
        · simp only [Nat.sub_self, taylorCoeff2D_zero_zero] at hcongr
          exact (mul_eq_zero.mp hcongr.symm).resolve_right hu_0
        · intro b' hb' hne; have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hb')
          rw [ih (a + b') (by omega) (by omega) a b' rfl, zero_mul]
        · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self b)) hnot
      · intro a' ha' hne; refine Finset.sum_eq_zero fun b' hb' ↦ ?_
        have := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha')
        have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hb')
        rw [ih (a' + b') (by omega) (by omega) a' b' rfl, zero_mul]
      · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self a)) hnot
  have hc_vanish : ∀ (i : Fin m) (j : ℕ), (i : ℕ) + j < m → iteratedDeriv j (c i) 0 = 0 := by
    intro i j hij; have h0 := hP_vanish ((i : ℕ) + j) hij (i : ℕ) j rfl
    rw [taylorCoeff2D_monicOfCoeff_lt hc_an i j, div_eq_zero_iff] at h0
    exact h0.resolve_right (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j))
  obtain ⟨δ_w, hδ_w, hbox⟩ :=
    Metric.eventually_nhds_iff.mp ((hu_an.continuousAt.eventually_ne hu_0).and hfac_ev)
  refine ⟨c, u, δ_w, hδ_w, fun i ↦ ⟨hc_an i, hc_0 i⟩, hc_vanish, ⟨hu_an, hu_0⟩,
    fun x y hx hy ↦ hbox (y := (x, y)) ?_⟩
  rw [Prod.dist_eq]; simpa [Real.dist_eq] using max_lt hx hy

/-! ### 3. Weierstrass Polynomial over `PuiseuxSeries` and Root Order `≥ 1` -/

private theorem lt_puiseuxOrder_finset_sum {ι : Type*} (s : Finset ι) (g : ι → PuiseuxSeries)
    {q : ℚ} (hq : ∀ i ∈ s, (q : WithTop ℚ) < puiseuxOrder (g i)) :
    (q : WithTop ℚ) < puiseuxOrder (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact lt_of_lt_of_le (lt_min (hq a (Finset.mem_insert_self a s))
      (ih (fun i hi ↦ hq i (Finset.mem_insert_of_mem hi)))) (min_le_puiseuxOrder_add _ _)

/-- **Weierstrass Polynomial over `PuiseuxSeries`**: for `IsMiniRegularInX f m`, there exist a monic
degree-`m` polynomial `W` and analytic unit `u` factoring `substPuiseux f` with roots of order
`≥ 1`. -/
theorem exists_weierstrass_puiseuxPoly {f : ℝ → ℝ → ℝ} {m : ℕ} (hf : IsMiniRegularInX f m) :
    ∃ (W : Polynomial PuiseuxSeries) (u : ℝ → ℝ → ℝ),
      W.Monic ∧ W.natDegree = m ∧
      (∀ i < m, IsRealPuiseux (W.coeff i) ∧
        (((m - i : ℕ) : ℚ) : WithTop ℚ) ≤ puiseuxOrder (W.coeff i)) ∧
      AnalyticAt ℝ (Function.uncurry u) (0, 0) ∧ u 0 0 ≠ 0 ∧
      (∀ ϕ : PuiseuxSeries, (0 : WithTop ℚ) < puiseuxOrder ϕ →
        substPuiseux f ϕ = W.eval ϕ * substPuiseux u ϕ) ∧
      (∀ γ : PuiseuxSeries, IsRootPuiseux f γ ↔ W.eval γ = 0) ∧
      (∀ γ : PuiseuxSeries, W.eval γ = 0 → (1 : WithTop ℚ) ≤ puiseuxOrder γ) := by
  obtain ⟨c, u, δ_w, hδ_w, hc, hc_vanish, ⟨hu_an, hu_0⟩, hbox⟩ :=
    exists_weierstrass_factorization_of_isMiniRegularInX hf
  let C : Fin m → PuiseuxSeries := fun i ↦ substPuiseux (fun _ y ↦ c i y) puiseuxY
  let W : Polynomial PuiseuxSeries := TauCeti.Polynomial.monicOfCoeff C
  have hC_real : ∀ i : Fin m, IsRealPuiseux (C i) := fun i q ↦ by
    by_cases hex : ∃ j : ℕ, (j : ℚ) = q
    · obtain ⟨j, rfl⟩ := hex; simp [C, puiseuxCoeff_substPuiseux_snd_nat]
    · push Not at hex; simp [C, puiseuxCoeff_substPuiseux_snd_of_forall_ne (c i) puiseuxY hex]
  have hC_ord : ∀ i : Fin m, (((m - (i : ℕ) : ℕ) : ℚ) : WithTop ℚ) ≤ puiseuxOrder (C i) := by
    intro i; rw [coe_le_puiseuxOrder_iff]; intro q hq
    by_cases hex : ∃ j : ℕ, (j : ℚ) = q
    · obtain ⟨j, rfl⟩ := hex; have := Nat.cast_lt.mp hq
      simp [C, puiseuxCoeff_substPuiseux_snd_nat, hc_vanish i j (by omega)]
    · push Not at hex; exact puiseuxCoeff_substPuiseux_snd_of_forall_ne (c i) puiseuxY hex
  have hroot_ord : ∀ γ : PuiseuxSeries, W.eval γ = 0 → (1 : WithTop ℚ) ≤ puiseuxOrder γ := by
    intro γ hγ; by_cases hγ0 : γ = 0
    · simp [hγ0]
    · obtain ⟨q, hq⟩ := exists_puiseuxOrder_eq_coe hγ0
      change ((1 : ℚ) : WithTop ℚ) ≤ puiseuxOrder γ; rw [hq, WithTop.coe_le_coe]
      by_contra hlt1; push Not at hlt1
      have heval : γ ^ m = - ∑ i : Fin m, C i * γ ^ (i : ℕ) :=
        eq_neg_of_add_eq_zero_left ((TauCeti.Polynomial.eval_monicOfCoeff C γ) ▸ hγ)
      have hord_lhs : puiseuxOrder (γ ^ m) = (((m : ℚ) * q : ℚ) : WithTop ℚ) := by
        rw [puiseuxOrder_pow, hq, ← WithTop.coe_nsmul, nsmul_eq_mul]
      have hord_rhs : (((m : ℚ) * q : ℚ) : WithTop ℚ) <
          puiseuxOrder (- ∑ i : Fin m, C i * γ ^ (i : ℕ)) := by
        rw [puiseuxOrder_def, AddValuation.map_neg, ← puiseuxOrder_def]
        refine lt_puiseuxOrder_finset_sum Finset.univ (fun i ↦ C i * γ ^ (i : ℕ)) fun i _ ↦ ?_
        rw [puiseuxOrder_mul, puiseuxOrder_pow, hq, ← WithTop.coe_nsmul, nsmul_eq_mul]
        refine lt_of_lt_of_le (b := ((((m - (i : ℕ) : ℕ) : ℚ) + (i : ℕ) * q : ℚ) : WithTop ℚ))
          ?_ (by rw [WithTop.coe_add]; exact add_le_add (hC_ord i) le_rfl)
        rw [WithTop.coe_lt_coe, Nat.cast_sub i.isLt.le]
        have : (0 : ℚ) < (m : ℚ) - (i : ℕ) := sub_pos.mpr (Nat.cast_lt.mpr i.isLt)
        nlinarith
      exact lt_irrefl _ (hord_lhs ▸ heval ▸ hord_rhs)
  have hsubst : ∀ ϕ : PuiseuxSeries, (0 : WithTop ℚ) < puiseuxOrder ϕ →
      substPuiseux f ϕ = W.eval ϕ * substPuiseux u ϕ := by
    intro ϕ hϕ
    let P : ℝ → ℝ → ℝ := fun x y ↦ (TauCeti.Polynomial.monicOfCoeff (fun i ↦ c i y)).eval x
    have hfac_ev : Function.uncurry f =ᶠ[𝓝 (0, 0)]
        Function.uncurry (fun x y ↦ P x y * u x y) := by
      rw [Filter.EventuallyEq, Metric.eventually_nhds_iff]
      refine ⟨δ_w, hδ_w, fun ⟨x, y⟩ hd ↦ ?_⟩
      rw [Prod.dist_eq] at hd; simp only [Real.dist_eq, sub_zero] at hd
      exact (hbox x y ((le_max_left _ _).trans_lt hd) ((le_max_right _ _).trans_lt hd)).2
    rw [substPuiseux_congr hfac_ev ϕ,
      substPuiseux_mul P u (analyticAt_eval_monicOfCoeff fun i ↦ (hc i).1) hu_an hϕ]
    congr 1
    have hterm_an : ∀ i ∈ (Finset.univ : Finset (Fin m)),
        AnalyticAt ℝ (Function.uncurry fun x y ↦ c i y * x ^ (i : ℕ)) (0, 0) :=
      fun i _ ↦ ((hc i).1.comp_of_eq analyticAt_snd rfl).mul (analyticAt_fst.pow (i : ℕ))
    have hsum_an : AnalyticAt ℝ
        (Function.uncurry (fun x y ↦ ∑ i : Fin m, c i y * x ^ (i : ℕ))) (0, 0) :=
      (show Function.uncurry (fun x y ↦ ∑ i : Fin m, c i y * x ^ (i : ℕ)) =
        ∑ i : Fin m, Function.uncurry fun x y ↦ c i y * x ^ (i : ℕ) by ext ⟨x, y⟩; simp) ▸
        Finset.analyticAt_sum Finset.univ hterm_an
    rw [show P = fun x y ↦ x ^ m + ∑ i : Fin m, c i y * x ^ (i : ℕ) from
      funext fun x ↦ funext fun y ↦ TauCeti.Polynomial.eval_monicOfCoeff (fun i ↦ c i y) x,
      substPuiseux_add (analyticAt_fst.pow m) hsum_an ϕ, substPuiseux_fst_pow hϕ m,
      substPuiseux_finset_sum Finset.univ _ hterm_an ϕ, TauCeti.Polynomial.eval_monicOfCoeff]
    congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [substPuiseux_mul (fun _ y ↦ c i y) (fun x _ ↦ x ^ (i : ℕ))
      ((hc i).1.comp_of_eq analyticAt_snd rfl) (analyticAt_fst.pow (i : ℕ)) hϕ,
      substPuiseux_snd_indep (c i) ϕ, substPuiseux_fst_pow hϕ (i : ℕ)]
  refine ⟨W, u, TauCeti.Polynomial.monic_monicOfCoeff C,
    TauCeti.Polynomial.natDegree_monicOfCoeff C, fun i hi ↦ ?_, hu_an, hu_0, hsubst,
    fun γ ↦ ?_, hroot_ord⟩
  · rw [TauCeti.Polynomial.coeff_monicOfCoeff C ⟨i, hi⟩]; exact ⟨hC_real ⟨i, hi⟩, hC_ord ⟨i, hi⟩⟩
  · refine ⟨fun ⟨hγ_pos, hsub0⟩ ↦ ?_, fun hW0 ↦ ?_⟩
    · rw [hsubst γ hγ_pos, mul_eq_zero] at hsub0
      exact hsub0.resolve_right (substPuiseux_ne_zero_of_ne_zero hu_0 γ)
    · have hpos := lt_of_lt_of_le (WithTop.coe_lt_coe.mpr zero_lt_one) (hroot_ord γ hW0)
      exact ⟨hpos, by rw [hsubst γ hpos, hW0, zero_mul]⟩

/-! ### 4. Canonical `puiseuxRoots` and `realPuiseuxRoots` -/

/-- Canonical finite set of complex Newton–Puiseux roots of `f = 0` (`∅` if infinite). -/
noncomputable def puiseuxRoots (f : ℝ → ℝ → ℝ) : Finset PuiseuxSeries := by
  classical exact if h : {γ : PuiseuxSeries | IsRootPuiseux f γ}.Finite then h.toFinset else ∅

/-- Unconditional membership characterization for `puiseuxRoots f`. -/
theorem mem_puiseuxRoots_iff_finite_and (f : ℝ → ℝ → ℝ) (γ : PuiseuxSeries) :
    γ ∈ puiseuxRoots f ↔ {δ : PuiseuxSeries | IsRootPuiseux f δ}.Finite ∧ IsRootPuiseux f γ := by
  classical rw [puiseuxRoots]; split_ifs with h <;> simp [h]

/-- Canonical finite set of real Newton–Puiseux roots of `f = 0`. -/
noncomputable def realPuiseuxRoots (f : ℝ → ℝ → ℝ) : Finset PuiseuxSeries := by
  classical exact (puiseuxRoots f).filter IsRealPuiseux

@[simp]
theorem mem_realPuiseuxRoots_iff_mem_and (f : ℝ → ℝ → ℝ) (β : PuiseuxSeries) :
    β ∈ realPuiseuxRoots f ↔ β ∈ puiseuxRoots f ∧ IsRealPuiseux β := by
  classical simp [realPuiseuxRoots]

/-- If `IsMiniRegularInX f m`, the set of Newton–Puiseux roots of `f` is finite. -/
theorem puiseuxRoots_finite {f : ℝ → ℝ → ℝ} {m : ℕ} (hf : IsMiniRegularInX f m) :
    {γ : PuiseuxSeries | IsRootPuiseux f γ}.Finite := by
  classical
  obtain ⟨W, _, hW_monic, _, _, _, _, _, hiff, _⟩ := exists_weierstrass_puiseuxPoly hf
  exact (show {γ : PuiseuxSeries | IsRootPuiseux f γ} = (W.roots.toFinset : Set PuiseuxSeries) by
    ext γ; simp [hiff γ, Polynomial.mem_roots hW_monic.ne_zero]) ▸ Finset.finite_toSet _

/-- Membership characterization for `puiseuxRoots f` when `IsMiniRegularInX f m`. -/
theorem mem_puiseuxRoots_iff {f : ℝ → ℝ → ℝ} {m : ℕ} (hf : IsMiniRegularInX f m)
    {γ : PuiseuxSeries} : γ ∈ puiseuxRoots f ↔ IsRootPuiseux f γ := by
  simp [mem_puiseuxRoots_iff_finite_and, puiseuxRoots_finite hf]

/-- Membership characterization for `realPuiseuxRoots f` when `IsMiniRegularInX f m`. -/
theorem mem_realPuiseuxRoots_iff {f : ℝ → ℝ → ℝ} {m : ℕ} (hf : IsMiniRegularInX f m)
    {β : PuiseuxSeries} : β ∈ realPuiseuxRoots f ↔ IsRealRootPuiseux f β :=
  (mem_realPuiseuxRoots_iff_mem_and f β).trans (and_congr_left' (mem_puiseuxRoots_iff hf))

/-- Every Newton–Puiseux root of a mini-regular germ `f` has order at least `1`. -/
theorem one_le_puiseuxOrder_of_mem_puiseuxRoots {f : ℝ → ℝ → ℝ} {m : ℕ}
    (hf : IsMiniRegularInX f m) {γ : PuiseuxSeries} (hγ : γ ∈ puiseuxRoots f) :
    (1 : WithTop ℚ) ≤ puiseuxOrder γ := by
  obtain ⟨W, _, _, _, _, _, _, _, hiff, hord⟩ := exists_weierstrass_puiseuxPoly hf
  exact hord γ ((hiff γ).mp ((mem_puiseuxRoots_iff hf).mp hγ))

/-- Every real Newton–Puiseux root of a mini-regular germ `f` has order at least `1`. -/
theorem one_le_puiseuxOrder_of_mem_realPuiseuxRoots {f : ℝ → ℝ → ℝ} {m : ℕ}
    (hf : IsMiniRegularInX f m) {β : PuiseuxSeries} (hβ : β ∈ realPuiseuxRoots f) :
    (1 : WithTop ℚ) ≤ puiseuxOrder β :=
  one_le_puiseuxOrder_of_mem_puiseuxRoots hf ((mem_realPuiseuxRoots_iff_mem_and f β).mp hβ).1

/-- `puiseuxRoots f` is invariant under complex conjugation `conjPuiseux`. -/
theorem conjPuiseux_mem_puiseuxRoots {f : ℝ → ℝ → ℝ} {m : ℕ}
    (hf : IsMiniRegularInX f m) {γ : PuiseuxSeries} (hγ : γ ∈ puiseuxRoots f) :
    conjPuiseux γ ∈ puiseuxRoots f := by
  rw [mem_puiseuxRoots_iff hf] at hγ ⊢
  exact ⟨by simpa using hγ.1, by rw [substPuiseux_conjPuiseux, hγ.2]; ext q; simp⟩

/-- `puiseuxRoots` of `f * g` for mini-regular germs equals `puiseuxRoots f ∪ puiseuxRoots g`. -/
theorem puiseuxRoots_mul {f g : ℝ → ℝ → ℝ} {m_f m_g : ℕ}
    (hf : IsMiniRegularInX f m_f) (hg : IsMiniRegularInX g m_g) :
    puiseuxRoots (fun x y ↦ f x y * g x y) =
      by classical exact puiseuxRoots f ∪ puiseuxRoots g := by
  classical
  ext γ; rw [Finset.mem_union, mem_puiseuxRoots_iff (hf.mul hg), mem_puiseuxRoots_iff hf,
    mem_puiseuxRoots_iff hg]
  refine ⟨fun ⟨hpos, hsub⟩ ↦ ?_, ?_⟩
  · rw [substPuiseux_mul f g hf.1 hg.1 hpos, mul_eq_zero] at hsub
    exact hsub.imp (fun h ↦ ⟨hpos, h⟩) (fun h ↦ ⟨hpos, h⟩)
  · rintro (⟨hpos, h⟩ | ⟨hpos, h⟩)
    · exact ⟨hpos, by rw [substPuiseux_mul f g hf.1 hg.1 hpos, h, zero_mul]⟩
    · exact ⟨hpos, by rw [substPuiseux_mul f g hf.1 hg.1 hpos, h, mul_zero]⟩

/-- `realPuiseuxRoots` of `f * g` equals `realPuiseuxRoots f ∪ realPuiseuxRoots g`. -/
theorem realPuiseuxRoots_mul {f g : ℝ → ℝ → ℝ} {m_f m_g : ℕ}
    (hf : IsMiniRegularInX f m_f) (hg : IsMiniRegularInX g m_g) :
    realPuiseuxRoots (fun x y ↦ f x y * g x y) =
      by classical exact realPuiseuxRoots f ∪ realPuiseuxRoots g := by
  classical
  ext β; simp only [Finset.mem_union, mem_realPuiseuxRoots_iff_mem_and, puiseuxRoots_mul hf hg]
  tauto

/-! ### 5. Complex Sliding Root Completeness and Real Approximation Formula -/

private theorem puiseuxOrder_multiset_prod (s : Multiset PuiseuxSeries) :
    puiseuxOrder s.prod = (s.map puiseuxOrder).sum := by
  induction s using Multiset.induction_on with
  | empty => rw [Multiset.prod_zero, Multiset.map_zero, Multiset.sum_zero, puiseuxOrder_def,
      AddValuation.map_one]
  | cons a s ih => rw [Multiset.prod_cons, puiseuxOrder_mul, ih, Multiset.map_cons,
      Multiset.sum_cons]

private theorem multiset_sum_le_sum_of_forall {α : Type*} (s : Multiset α)
    (g₁ g₂ : α → WithTop ℚ) (h : ∀ x ∈ s, g₁ x ≤ g₂ x) :
    (s.map g₁).sum ≤ (s.map g₂).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    simpa using add_le_add (h a (Multiset.mem_cons_self a s))
      (ih (fun x hx ↦ h x (Multiset.mem_cons_of_mem hx)))

private theorem puiseuxOrder_sub_comm (a b : PuiseuxSeries) :
    puiseuxOrder (a - b) = puiseuxOrder (b - a) := by
  rw [← neg_sub b a, puiseuxOrder_def, AddValuation.map_neg, ← puiseuxOrder_def]

/-- **Complex Sliding Root Completeness**: for any root `c` of `newtonEdgePoly f ψ m` at slope
`ρ = newtonEdgeSlope f ψ m`, some `γ ∈ puiseuxRoots f` agrees with `ψ + c y^ρ` past exponent `ρ`. -/
theorem exists_sliding_puiseuxRoot {f : ℝ → ℝ → ℝ} {m : ℕ}
    (hf : IsMiniRegularInX f m) (hf0 : f 0 0 = 0) {ψ : PuiseuxSeries}
    (hψ_pos : (0 : WithTop ℚ) < puiseuxOrder ψ) (hψ_not_root : ¬ IsRootPuiseux f ψ)
    {c : ℂ} (hc_eval : (newtonEdgePoly f ψ m).eval c = 0) :
    let ρ := newtonEdgeSlope f ψ m
    ∃ γ ∈ puiseuxRoots f, puiseuxOrder (γ - ψ) = (ρ : WithTop ℚ) ∧
      (ρ : WithTop ℚ) < puiseuxOrder (γ - (ψ + TauCeti.puiseuxField.single ℂ ρ c)) := by
  intro ρ; have hsub_ne : substPuiseux f ψ ≠ 0 := fun h0 ↦ hψ_not_root ⟨hψ_pos, h0⟩
  obtain ⟨h₁, hh₁⟩ := exists_puiseuxOrder_eq_coe hsub_ne
  have hρ_pos : 0 < ρ := (newtonEdgeSlope_spec hf hf0 hh₁).2.1
  have hc_ne : c ≠ 0 := by
    rintro rfl
    have heval0 : (newtonEdgePoly f ψ m).eval 0 = newtonDotCoeff f ψ 0 h₁ := by
      change Polynomial.evalRingHom 0 (newtonEdgePoly f ψ m) = _
      rw [newtonEdgePoly_def, hh₁, map_sum, Finset.sum_eq_single 0]
      · simp
      · intro k _ hk0; simp [Polynomial.eval_monomial, zero_pow hk0]
      · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.zero_lt_succ m)) hnot
    rw [heval0, newtonDotCoeff_def, ← substPuiseux_def] at hc_eval
    exact (puiseuxOrder_eq_coe_iff.mp hh₁).1 hc_eval
  set ψ_c := ψ + TauCeti.puiseuxField.single ℂ ρ c
  have hs_ord : puiseuxOrder (TauCeti.puiseuxField.single ℂ ρ c) = (ρ : WithTop ℚ) :=
    puiseuxOrder_single ρ hc_ne
  have hψc_pos : (0 : WithTop ℚ) < puiseuxOrder ψ_c :=
    lt_of_lt_of_le (lt_min hψ_pos (hs_ord ▸ WithTop.coe_lt_coe.mpr hρ_pos))
      (min_le_puiseuxOrder_add _ _)
  have hlt_sub : puiseuxOrder (substPuiseux f ψ) < puiseuxOrder (substPuiseux f ψ_c) := by
    simpa [ψ_c] using lemma_sliding_part2 (o_ρ := 0) hf hf0 hψ_pos hsub_ne (by simp) rfl hc_eval
  obtain ⟨W, u, hW_monic, _, _, _, hu_0, hW_subst, hW_root, _⟩ := exists_weierstrass_puiseuxPoly hf
  have hord_W : ∀ ϕ : PuiseuxSeries, (0 : WithTop ℚ) < puiseuxOrder ϕ →
      puiseuxOrder (substPuiseux f ϕ) = puiseuxOrder (W.eval ϕ) := fun ϕ hϕ ↦ by
    rw [hW_subst ϕ hϕ, puiseuxOrder_mul, puiseuxOrder_substPuiseux_eq_zero hu_0 ϕ]
    exact add_zero (puiseuxOrder (W.eval ϕ))
  rw [hord_W ψ hψ_pos, hord_W ψ_c hψc_pos] at hlt_sub
  have hW_prod : (W.roots.map fun γ ↦ Polynomial.X - Polynomial.C γ).prod = W :=
    Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq hW_monic
      (Polynomial.splits_iff_card_roots.mp (IsAlgClosed.splits W))
  have heval_prod : ∀ z : PuiseuxSeries, W.eval z = (W.roots.map fun γ ↦ z - γ).prod := fun z ↦ by
    conv_lhs => rw [← hW_prod]
    rw [Polynomial.eval_multiset_prod, Multiset.map_map]
    exact congrArg Multiset.prod (Multiset.map_congr rfl fun γ _ ↦ by simp)
  rw [heval_prod ψ, heval_prod ψ_c, puiseuxOrder_multiset_prod, puiseuxOrder_multiset_prod,
    Multiset.map_map, Multiset.map_map] at hlt_sub
  have hex_γ : ∃ γ ∈ W.roots, puiseuxOrder (ψ - γ) < puiseuxOrder (ψ_c - γ) := by
    by_contra hall; push Not at hall
    exact not_lt_of_ge (multiset_sum_le_sum_of_forall W.roots _ _ hall) hlt_sub
  obtain ⟨γ, hγ_roots, hγ_lt⟩ := hex_γ
  have hγ_mem : γ ∈ puiseuxRoots f := (mem_puiseuxRoots_iff hf).mpr
    ((hW_root γ).mpr ((Polynomial.mem_roots hW_monic.ne_zero).mp hγ_roots))
  have hsplit : ψ_c - γ = (ψ - γ) + TauCeti.puiseuxField.single ℂ ρ c := by dsimp only [ψ_c]; ring
  have hord_eq : puiseuxOrder (ψ - γ) = (ρ : WithTop ℚ) := by
    rcases lt_trichotomy (puiseuxOrder (ψ - γ)) (ρ : WithTop ℚ) with hlt | heq | hgt
    · exfalso; rw [hsplit, puiseuxOrder_add_eq_left (hs_ord ▸ hlt)] at hγ_lt
      exact lt_irrefl _ hγ_lt
    · exact heq
    · exfalso
      have heq_add : puiseuxOrder (ψ_c - γ) = (ρ : WithTop ℚ) := by
        rw [hsplit, add_comm, puiseuxOrder_add_eq_left (hs_ord.symm ▸ hgt), hs_ord]
      exact not_lt_of_ge (heq_add ▸ hgt.le) hγ_lt
  exact ⟨γ, hγ_mem, (puiseuxOrder_sub_comm γ ψ).trans hord_eq,
    by rw [puiseuxOrder_sub_comm γ ψ_c, ← hord_eq]; exact hγ_lt⟩

/-- Every non-root `ψ` (`0 < puiseuxOrder ψ`) admits `γ ∈ puiseuxRoots f` at distance `ρ`. -/
theorem exists_puiseuxRoot_order_sub_eq_newtonEdgeSlope {f : ℝ → ℝ → ℝ} {m : ℕ}
    (hf : IsMiniRegularInX f m) (hf0 : f 0 0 = 0) {ψ : PuiseuxSeries}
    (hψ_pos : (0 : WithTop ℚ) < puiseuxOrder ψ) (hψ_not_root : ¬ IsRootPuiseux f ψ) :
    ∃ γ ∈ puiseuxRoots f, puiseuxOrder (γ - ψ) = (newtonEdgeSlope f ψ m : WithTop ℚ) := by
  obtain ⟨c, _, hc_eval⟩ :=
    exists_nonzero_root_newtonEdgePoly hf hf0 (fun h0 ↦ hψ_not_root ⟨hψ_pos, h0⟩)
  obtain ⟨γ, hγ, hord, _⟩ := exists_sliding_puiseuxRoot hf hf0 hψ_pos hψ_not_root hc_eval
  exact ⟨γ, hγ, hord⟩

/-- If `IsMiniRegularInX f m`, `f 0 0 = 0`, and `1 ≤ puiseuxOrder ψ` (`¬ IsRootPuiseux f ψ`), then
`1 ≤ newtonEdgeSlope f ψ m`. -/
theorem one_le_newtonEdgeSlope_of_one_le_order {f : ℝ → ℝ → ℝ} {m : ℕ}
    (hf : IsMiniRegularInX f m) (hf0 : f 0 0 = 0) {ψ : PuiseuxSeries}
    (hψ_ord : (1 : WithTop ℚ) ≤ puiseuxOrder ψ) (hψ_not_root : ¬ IsRootPuiseux f ψ) :
    1 ≤ newtonEdgeSlope f ψ m := by
  obtain ⟨γ, hγ_mem, hord_eq⟩ := exists_puiseuxRoot_order_sub_eq_newtonEdgeSlope hf hf0
    (lt_of_lt_of_le (WithTop.coe_lt_coe.mpr zero_lt_one) hψ_ord) hψ_not_root
  have hneg_ψ : (1 : WithTop ℚ) ≤ puiseuxOrder (-ψ) := by
    rw [puiseuxOrder_def, AddValuation.map_neg, ← puiseuxOrder_def]; exact hψ_ord
  exact WithTop.coe_le_coe.mp (hord_eq ▸
    le_trans (le_min (one_le_puiseuxOrder_of_mem_puiseuxRoots hf hγ_mem) hneg_ψ)
      (min_le_puiseuxOrder_add γ (-ψ)))

/-- If `IsRealPuiseux ψ`, `c.im ≠ 0`, and `(ρ : WithTop ℚ) < puiseuxOrder (γ - (ψ + c y^ρ))`, then
`γ` is non-real with `firstNonRealExp γ = some ρ` and `realApprox γ g = truncLt ψ ρ + g y^ρ`. -/
theorem realApprox_eq_add_single_of_sliding_im_ne_zero {ψ γ : PuiseuxSeries} {ρ : ℚ} {c : ℂ}
    (hψ : IsRealPuiseux ψ) (hc : c.im ≠ 0)
    (hord : (ρ : WithTop ℚ) < puiseuxOrder (γ - (ψ + TauCeti.puiseuxField.single ℂ ρ c)))
    (g : ℝ) :
    ¬ IsRealPuiseux γ ∧ firstNonRealExp γ = some ρ ∧
      realApprox γ g = truncLt ψ ρ + TauCeti.puiseuxField.single ℂ ρ (g : ℂ) := by
  have hcoeff_le : ∀ q ≤ ρ,
      puiseuxCoeff γ q = puiseuxCoeff ψ q + if ρ = q then c else 0 := fun q hq ↦ by
    have h0 := (coe_lt_puiseuxOrder_iff.mp hord) q hq
    rw [puiseuxCoeff_sub, puiseuxCoeff_add, puiseuxCoeff_single, sub_eq_zero] at h0; exact h0
  have him_ρ : (puiseuxCoeff γ ρ).im ≠ 0 := by
    rw [hcoeff_le ρ le_rfl, ite_eq_left_iff.mpr (fun nh ↦ absurd rfl nh),
      Complex.add_im, hψ ρ, zero_add]; exact hc
  have hnotreal : ¬ IsRealPuiseux γ := fun hreal ↦ him_ρ (hreal ρ)
  have him_lt : ∀ q < ρ, (puiseuxCoeff γ q).im = 0 := fun q hq ↦ by
    rw [hcoeff_le q hq.le, ite_eq_right_iff.mpr (fun nh ↦ absurd nh (ne_of_gt hq)), add_zero]
    exact hψ q
  obtain ⟨ρ', hfirst, him_ρ', hlt_ρ', hreal_eq⟩ :=
    realApprox_eq_rhoApprox_of_not_isRealPuiseux hnotreal g
  have hρ_eq : ρ' = ρ := le_antisymm
    (by by_contra hgt; push Not at hgt; exact him_ρ (hlt_ρ' ρ hgt))
    (by by_contra hlt; push Not at hlt; exact him_ρ' (him_lt ρ' hlt))
  subst hρ_eq
  have htrunc : truncLt γ ρ' = truncLt ψ ρ' := truncLt_eq_iff.mpr fun q hq ↦ by
    rw [hcoeff_le q hq.le, ite_eq_right_iff.mpr (fun nh ↦ absurd nh (ne_of_gt hq)), add_zero]
  exact ⟨hnotreal, hfirst, by rw [hreal_eq, rhoApprox_def, htrunc]⟩

/-- When `ψ` is real and supported below `ρ`, `realApprox γ g = ψ + g y^ρ`. -/
theorem realApprox_eq_psi_add_single_of_sliding_im_ne_zero {ψ γ : PuiseuxSeries} {ρ : ℚ} {c : ℂ}
    (hψ : IsRealPuiseux ψ) (hψ_hi : ∀ q : ℚ, ρ ≤ q → puiseuxCoeff ψ q = 0) (hc : c.im ≠ 0)
    (hord : (ρ : WithTop ℚ) < puiseuxOrder (γ - (ψ + TauCeti.puiseuxField.single ℂ ρ c)))
    (g : ℝ) : realApprox γ g = ψ + TauCeti.puiseuxField.single ℂ ρ (g : ℂ) := by
  rw [(realApprox_eq_add_single_of_sliding_im_ne_zero hψ hc hord g).2.2]
  congr 1; ext q; rw [puiseuxCoeff_truncLt]; split_ifs with hq
  exacts [rfl, (hψ_hi q (not_lt.mp hq)).symm]

/-! ### 6. Mini-Regularity under Reflection $y \mapsto -y$ -/

/-- Taylor coefficients of `(x, y) ↦ f x (-y)` pick up `(-1) ^ j`. -/
theorem taylorCoeff2D_comp_neg_snd (f : ℝ → ℝ → ℝ) (i j : ℕ) :
    taylorCoeff2D (fun x y ↦ f x (-y)) i j = (-1 : ℝ) ^ j * taylorCoeff2D f i j := by
  simp only [taylorCoeff2D_def, iteratedDeriv_comp_neg, neg_zero, smul_eq_mul,
    iteratedDeriv_const_mul_field, mul_div_assoc]

/-- Mini-regularity in `x` of order `m` is preserved under `y ↦ -y`. -/
theorem isMiniRegularInX_comp_neg_snd {f : ℝ → ℝ → ℝ} {m : ℕ} (hf : IsMiniRegularInX f m) :
    IsMiniRegularInX (fun x y ↦ f x (-y)) m :=
  ⟨hf.1.comp_of_eq (analyticAt_fst.prod analyticAt_snd.neg) (by simp),
    fun i j hij ↦ by rw [taylorCoeff2D_comp_neg_snd, hf.2.1 i j hij, mul_zero],
    by rw [taylorCoeff2D_comp_neg_snd, pow_zero, one_mul]; exact hf.2.2⟩

end Papers.arxiv_2603_15532
