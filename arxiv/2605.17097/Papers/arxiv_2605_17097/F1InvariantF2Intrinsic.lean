module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rafael Belli, Rafael López, "Gauss
   curvature solitons on invariant surfaces in the homogeneous space Sol", arXiv:2605.17097,
   https://arxiv.org/abs/2605.17097. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_17097.InvariantCurvature
public import PaperLib.Analysis.SpecialFunctions.ExpLogIntegral.Basic
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# `F₁`-Invariant Intrinsic `F₂`-Solitons in `Sol` (Section 5, Theorem 5.7)

This module formalizes the intrinsic `F₂`-soliton classification on `F₁`-invariant surfaces in
`TauCeti.Sol` from Section 5 (Theorem 5.7) of Belli–López (`arXiv:2605.17097`), together with
the sharp repaired global existence and asymptotic description:

* `thm_f1_inv_f2_intrinsic_ode_iff`: equivalence between `IsIntrinsicSoliton (psiF1 y z) F₂`
  and the second-order height ODE `z'' + z'² - z' e^{-z} = 0` (Eq. (23)).
* `thm_f1_inv_f2_intrinsic_first_integral`: exact first integral `z'(s) = (z(s) + C) e^{-z(s)}`
  (Eq. (25)) on any connected open interval `I`.
* `thm_f1_inv_f2_intrinsic_crit_is_horizontal`: any critical point `z'(s₀) = 0` forces the
  generating curve to be a horizontal line and the surface to be a horizontal plane.
* `thm_f1_inv_f2_intrinsic_ei_formula`: dichotomy between horizontal planes and non-horizontal
  solutions determined implicitly by `s = e^{-C} Ei(z(s) + C) + A` (Eq. (24)).
* `thm_f1_inv_f2_intrinsic_global_criterion`: sharp admissibility bound
  `(∀ z > -C, |(z + C) e^{-z}| ≤ 1) ↔ C ≤ 1`.
* `thm_f1_inv_f2_intrinsic_height_exists`, `thm_f1_inv_f2_intrinsic_global_existence`, and
  `thm_f1_inv_f2_intrinsic_global_asymptotics`: properties of `Real.cauchyExpIntegral` on
  `(0, ∞)`, existence of global solutions for `C ≤ 1`, and sharp asymptotics (`C ≤ 1`,
  `z(s) > -C`, `z(s) → -C` as `s → -∞`, `z(s) → +∞` and `z'(s) → 0` as `s → +∞`) for every
  globally defined non-horizontal `F₁`-invariant intrinsic `F₂`-soliton.

All results are proved under standard Lean axioms.
-/

public section

noncomputable section

open Filter Real Set Topology
open scoped Asymptotics

namespace Papers.arxiv_2605_17097

/-! ### Part 1: Height ODE equivalence and exact first integral -/

/-- **Theorem 5.7 (1)** (Eq. (23)): Under arc-length parametrization
Eq. (8) on an open set `I`, an `F₁`-invariant surface is an intrinsic `F₂`-soliton if and
only if its height function satisfies `z'' + z'² - z' e^{-z} = 0` on `I`. -/
theorem thm_f1_inv_f2_intrinsic_ode_iff {I : Set ℝ} {y z θ : ℝ → ℝ}
    (h : IsF1ArcLengthOn I y z θ) :
    IsIntrinsicSoliton (psiF1 y z) F₂ (I ×ˢ univ) ↔
      ∀ s ∈ I, HasDerivAt (deriv z) (deriv z s * exp (-z s) - deriv z s ^ 2) s := by
  obtain ⟨hopen, _, hz, hθ⟩ := (isF1ArcLengthOn_iff _ _ _ _).mp h
  have hdz2 : ∀ s ∈ I, HasDerivAt (deriv z) (cos (θ s) * deriv θ s) s := by
    intro s hs
    have hdz_eq : deriv z =ᶠ[nhds s] fun σ ↦ sin (θ σ) := by
      filter_upwards [hopen.mem_nhds hs] with σ hσ
      exact (hz σ hσ).deriv
    exact (HasDerivAt.sin (hθ s hs).hasDerivAt).congr_of_eventuallyEq hdz_eq
  rw [isIntrinsicSoliton_iff]
  constructor
  · intro hsol s hs
    have hp := hsol (s, 0) ⟨hs, mem_univ 0⟩
    rw [(cor_f1_arclength_gaussCurvature h hs 0).2,
      (lemma_inner_normal_f1_inv h hs 0).2.1] at hp
    have hdz_val : deriv z s = sin (θ s) := (hz s hs).deriv
    have heq : cos (θ s) * deriv θ s = deriv z s * exp (-z s) - deriv z s ^ 2 := by
      rw [hdz_val]
      linarith
    exact heq ▸ hdz2 s hs
  · intro hode p hp
    have hs : p.1 ∈ I := hp.1
    rw [(cor_f1_arclength_gaussCurvature h hs p.2).2,
      (lemma_inner_normal_f1_inv h hs p.2).2.1]
    have heq : cos (θ p.1) * deriv θ p.1 = deriv z p.1 * exp (-z p.1) - deriv z p.1 ^ 2 :=
      (hdz2 p.1 hs).unique (hode p.1 hs)
    rw [(hz p.1 hs).deriv] at heq
    linarith

private theorem eq_of_hasDerivAt_zero {I : Set ℝ} {f : ℝ → ℝ} {s₀ s : ℝ}
    (hopen : IsOpen I) (hconv : Convex ℝ I) (hf : ∀ x ∈ I, HasDerivAt f 0 x)
    (hs : s ∈ I) (hs₀ : s₀ ∈ I) : f s = f s₀ :=
  hconv.is_const_of_fderivWithin_eq_zero
    (fun x hx ↦ (hf x hx).differentiableAt.differentiableWithinAt)
    (fun x hx ↦ by
      rw [fderivWithin_of_isOpen hopen hx, (hf x hx).hasFDerivAt.fderiv]
      simp)
    hs hs₀

/-- Exact first integral Eq. (25) of the height ODE `z'' + z'² - z' e^{-z} = 0`: on any
convex open set `I`, `(z' e^z - z)' = 0`, so `z'(s) = (z(s) + C) e^{-z(s)}` for a constant
`C ∈ ℝ`. -/
theorem thm_f1_inv_f2_intrinsic_first_integral {I : Set ℝ} {y z θ : ℝ → ℝ}
    (hconv : Convex ℝ I) (h : IsF1ArcLengthOn I y z θ)
    (hsol : IsIntrinsicSoliton (psiF1 y z) F₂ (I ×ˢ univ)) :
    ∃ C : ℝ, ∀ s ∈ I, deriv z s = (z s + C) * exp (-z s) := by
  by_cases hne : I.Nonempty
  · obtain ⟨s₀, hs₀⟩ := hne
    have hode := (thm_f1_inv_f2_intrinsic_ode_iff h).mp hsol
    obtain ⟨hopen, _, hz, _⟩ := (isF1ArcLengthOn_iff _ _ _ _).mp h
    let g : ℝ → ℝ := fun s ↦ deriv z s * exp (z s) - z s
    have hg_deriv : ∀ s ∈ I, HasDerivAt g 0 s := by
      intro s hs
      have hzs : HasDerivAt z (deriv z s) s := (hz s hs).deriv ▸ hz s hs
      have h1 := (hode s hs).mul hzs.exp
      have h2 := h1.sub hzs
      have hc : exp (-z s) * exp (z s) = 1 := by rw [← exp_add]; simp
      have hval : (deriv z s * exp (-z s) - deriv z s ^ 2) * exp (z s) +
          deriv z s * (exp (z s) * deriv z s) - deriv z s = 0 := by
        linear_combination deriv z s * hc
      exact hval ▸ h2
    have hg_const : ∀ s ∈ I, g s = g s₀ := fun s hs ↦
      eq_of_hasDerivAt_zero hopen hconv hg_deriv hs hs₀
    refine ⟨g s₀, fun s hs ↦ ?_⟩
    have hgs : deriv z s * exp (z s) = z s + g s₀ := by
      have := hg_const s hs
      dsimp only [g] at this
      linarith
    have hc : exp (z s) * exp (-z s) = 1 := by rw [← exp_add]; simp
    linear_combination hgs * exp (-z s) - deriv z s * hc
  · refine ⟨0, fun s hs ↦ (hne ⟨s, hs⟩).elim⟩

/-! ### Part 2: Horizontal-plane uniqueness from a critical point -/

/-- Uniqueness of the constant equilibrium `z ≡ z₀` for `z' = (z - z₀) e^{-z}` on a convex open
interval `I`. -/
private theorem eq_const_of_hasDerivAt_sub_mul_exp_neg {I : Set ℝ} {z : ℝ → ℝ} {s₀ : ℝ}
    (hconv : Convex ℝ I) (hs₀ : s₀ ∈ I)
    (hdz : ∀ s ∈ I, HasDerivAt z ((z s - z s₀) * exp (-z s)) s) :
    ∀ s ∈ I, z s = z s₀ := by
  intro s hs
  rcases le_total s s₀ with hle | hle
  · -- For `s ≤ s₀`, `((z t - z s₀)^2)' = 2 (z t - z s₀)^2 e^{-z t} ≥ 0`.
    have hsub : Icc s s₀ ⊆ I := hconv.ordConnected.out hs hs₀
    let f : ℝ → ℝ := fun t ↦ (z t - z s₀) ^ 2
    have hf_deriv : ∀ t ∈ Icc s s₀,
        HasDerivAt f (2 * (z t - z s₀) ^ 2 * exp (-z t)) t := by
      intro t ht
      have h1 := ((hdz t (hsub ht)).sub_const (z s₀)).pow 2
      have hval : (2 : ℕ) * (z t - z s₀) ^ (2 - 1) * ((z t - z s₀) * exp (-z t)) =
          2 * (z t - z s₀) ^ 2 * exp (-z t) := by ring
      exact hval ▸ h1
    have hmono : MonotoneOn f (Icc s s₀) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc s s₀)
        (fun t ht ↦ (hf_deriv t ht).continuousAt.continuousWithinAt)
        (fun t ht ↦ (hf_deriv t (interior_subset ht)).differentiableAt.differentiableWithinAt)
        (fun t ht ↦ ?_)
      rw [(hf_deriv t (interior_subset ht)).deriv]
      positivity
    have hfs : f s ≤ f s₀ := hmono (left_mem_Icc.mpr hle) (right_mem_Icc.mpr hle) hle
    have hsq : (z s - z s₀) ^ 2 = 0 := by
      have hf0 : f s₀ = 0 := by simp [f]
      have hge : 0 ≤ (z s - z s₀) ^ 2 := sq_nonneg _
      linarith
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)
  · -- For `s₀ ≤ s`, bound `exp (-z t) ≤ M` on the compact interval `[s₀, s]` and apply a
    -- Grönwall integrating factor `e^{-2 M t}`.
    have hsub : Icc s₀ s ⊆ I := hconv.ordConnected.out hs₀ hs
    have hcont : ContinuousOn (fun t ↦ exp (-z t)) (Icc s₀ s) := fun t ht ↦
      (Real.continuous_exp.continuousAt.comp
        (hdz t (hsub ht)).continuousAt.neg).continuousWithinAt
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
    have hbound : ∀ t ∈ Icc s₀ s, exp (-z t) ≤ M := fun t ht ↦
      (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hM t ht)
    let f : ℝ → ℝ := fun t ↦ (z t - z s₀) ^ 2 * exp (-2 * M * t)
    have hf_deriv : ∀ t ∈ Icc s₀ s,
        HasDerivAt f (2 * (z t - z s₀) ^ 2 * (exp (-z t) - M) * exp (-2 * M * t)) t := by
      intro t ht
      have h1 := ((hdz t (hsub ht)).sub_const (z s₀)).pow 2
      have h2 : HasDerivAt (fun τ ↦ exp (-2 * M * τ)) (exp (-2 * M * t) * (-2 * M)) t := by
        simpa using ((hasDerivAt_id' t).const_mul (-2 * M)).exp
      have hprod := h1.mul h2
      have hval : (2 : ℕ) * (z t - z s₀) ^ (2 - 1) * ((z t - z s₀) * exp (-z t)) *
            exp (-2 * M * t) +
          (z t - z s₀) ^ 2 * (exp (-2 * M * t) * (-2 * M)) =
          2 * (z t - z s₀) ^ 2 * (exp (-z t) - M) * exp (-2 * M * t) := by ring
      exact hval ▸ hprod
    have hanti : AntitoneOn f (Icc s₀ s) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc s₀ s)
        (fun t ht ↦ (hf_deriv t ht).continuousAt.continuousWithinAt)
        (fun t ht ↦ (hf_deriv t (interior_subset ht)).differentiableAt.differentiableWithinAt)
        (fun t ht ↦ ?_)
      rw [(hf_deriv t (interior_subset ht)).deriv]
      have hleM : exp (-z t) - M ≤ 0 := sub_nonpos.mpr (hbound t (interior_subset ht))
      have hpos : 0 ≤ 2 * (z t - z s₀) ^ 2 * exp (-2 * M * t) := by positivity
      nlinarith
    have hfs : f s ≤ f s₀ := hanti (left_mem_Icc.mpr hle) (right_mem_Icc.mpr hle) hle
    have hf0 : f s₀ = 0 := by simp [f]
    have hnonneg : 0 ≤ (z s - z s₀) ^ 2 * exp (-2 * M * s) := by positivity
    have hzero : (z s - z s₀) ^ 2 * exp (-2 * M * s) = 0 := by
      dsimp only [f] at hfs; linarith
    have hsq : (z s - z s₀) ^ 2 = 0 :=
      (mul_eq_zero.mp hzero).resolve_right (exp_pos _).ne'
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)

/-- **Theorem 5.7 (2)**: If an `F₁`-invariant intrinsic `F₂`-soliton on a
connected open interval `I` has a critical point `z'(s₀) = 0`, then `z` is constant on `I`
and `y(s) = ± e^{z(s₀)} s + y₀`, so the generating curve is a horizontal line and the surface
is a horizontal plane. -/
theorem thm_f1_inv_f2_intrinsic_crit_is_horizontal {I : Set ℝ} {y z θ : ℝ → ℝ} {s₀ : ℝ}
    (hconv : Convex ℝ I) (hs₀ : s₀ ∈ I)
    (h : IsF1ArcLengthOn I y z θ) (hsol : IsIntrinsicSoliton (psiF1 y z) F₂ (I ×ˢ univ))
    (hcrit : deriv z s₀ = 0) :
    (∀ s ∈ I, z s = z s₀) ∧
      ∃ ε ∈ ({(1 : ℝ), -1} : Set ℝ), ∃ y₀ : ℝ, ∀ s ∈ I, y s = ε * s * exp (z s₀) + y₀ := by
  obtain ⟨hopen, hy, hz, hθ⟩ := (isF1ArcLengthOn_iff _ _ _ _).mp h
  obtain ⟨C, hC⟩ := thm_f1_inv_f2_intrinsic_first_integral hconv h hsol
  have hC0 : C = -z s₀ := by
    have h0 := hC s₀ hs₀
    rw [hcrit] at h0
    have hzc : z s₀ + C = 0 := (mul_eq_zero.mp h0.symm).resolve_right (exp_pos _).ne'
    linarith
  have hdz : ∀ s ∈ I, HasDerivAt z ((z s - z s₀) * exp (-z s)) s := by
    intro s hs
    have h1 := hz s hs
    have h2 : sin (θ s) = (z s - z s₀) * exp (-z s) := by
      rw [← h1.deriv, hC s hs, hC0]; ring
    exact h2 ▸ h1
  have hz_const : ∀ s ∈ I, z s = z s₀ :=
    eq_const_of_hasDerivAt_sub_mul_exp_neg hconv hs₀ hdz
  refine ⟨hz_const, ?_⟩
  have hsin_zero : ∀ s ∈ I, sin (θ s) = 0 := by
    intro s hs
    have hzeq : z =ᶠ[nhds s] fun _ ↦ z s₀ := by
      filter_upwards [hopen.mem_nhds hs] with σ hσ
      exact hz_const σ hσ
    have hdz0 : deriv z s = 0 := by
      rw [hzeq.deriv_eq, deriv_const]
    rw [← (hz s hs).deriv, hdz0]
  have hcos_sq : ∀ s ∈ I, cos (θ s) ^ 2 = 1 := by
    intro s hs
    have h1 := sin_sq_add_cos_sq (θ s)
    rw [hsin_zero s hs] at h1
    linarith
  have hcos_pm : ∀ s ∈ I, cos (θ s) = 1 ∨ cos (θ s) = -1 := fun s hs ↦
    sq_eq_one_iff.mp (hcos_sq s hs)
  have hcos_const : ∀ s ∈ I, cos (θ s) = cos (θ s₀) := by
    intro s hs
    by_contra hne
    have hcont : ContinuousOn (fun t ↦ cos (θ t)) (uIcc s₀ s) := by
      have hsub : uIcc s₀ s ⊆ I := hconv.ordConnected.uIcc_subset hs₀ hs
      exact fun t ht ↦
        (Real.continuous_cos.continuousAt.comp (hθ t (hsub ht)).continuousAt).continuousWithinAt
    have h0_mem : (0 : ℝ) ∈ uIcc (cos (θ s₀)) (cos (θ s)) := by
      rcases hcos_pm s₀ hs₀ with h1 | h1 <;> rcases hcos_pm s hs with h2 | h2
      · exact (hne (h2.trans h1.symm)).elim
      · rw [h1, h2, uIcc_of_ge (by norm_num)]; exact ⟨by norm_num, by norm_num⟩
      · rw [h1, h2, uIcc_of_le (by norm_num)]; exact ⟨by norm_num, by norm_num⟩
      · exact (hne (h2.trans h1.symm)).elim
    obtain ⟨t, ht, hct⟩ := intermediate_value_uIcc hcont h0_mem
    have htI : t ∈ I := hconv.ordConnected.uIcc_subset hs₀ hs ht
    have := hcos_sq t htI
    dsimp only at hct
    rw [hct] at this
    norm_num at this
  refine ⟨cos (θ s₀), ?_, y s₀ - cos (θ s₀) * s₀ * exp (z s₀), ?_⟩
  · rcases hcos_pm s₀ hs₀ with h1 | h1
    · left; exact h1
    · right; exact h1
  · let q : ℝ → ℝ := fun s ↦ y s - cos (θ s₀) * s * exp (z s₀)
    have hq_deriv : ∀ s ∈ I, HasDerivAt q 0 s := by
      intro s hs
      have h1 : HasDerivAt y (exp (z s₀) * cos (θ s₀)) s := by
        rw [← hz_const s hs, ← hcos_const s hs]
        exact hy s hs
      have h2 : HasDerivAt (fun σ ↦ cos (θ s₀) * σ * exp (z s₀))
          (cos (θ s₀) * 1 * exp (z s₀)) s :=
        ((hasDerivAt_id' s).const_mul (cos (θ s₀))).mul_const (exp (z s₀))
      have hsub := h1.sub h2
      have hval : exp (z s₀) * cos (θ s₀) - cos (θ s₀) * 1 * exp (z s₀) = 0 := by ring
      exact hval ▸ hsub
    intro s hs
    have hq_eq : q s = q s₀ := eq_of_hasDerivAt_zero hopen hconv hq_deriv hs hs₀
    dsimp only [q] at hq_eq
    linarith

/-! ### Part 3: Implicit `Ei` formula Eq. (24) -/

/-- **Theorem 5.7 (3)** (Eqs. (25) and (24)): On a nonempty
connected open interval `I`, an `F₁`-invariant intrinsic `F₂`-soliton is either a horizontal
plane (`z` constant), or satisfies `z(s) + C ≠ 0`, `z'(s) = (z(s) + C) e^{-z(s)}`, and the
implicit relation `s = e^{-C} Ei(z(s) + C) + A` on `I` for some constants `C, A ∈ ℝ`. -/
theorem thm_f1_inv_f2_intrinsic_ei_formula {I : Set ℝ} {y z θ : ℝ → ℝ}
    (hconv : Convex ℝ I) (hne : I.Nonempty)
    (h : IsF1ArcLengthOn I y z θ) (hsol : IsIntrinsicSoliton (psiF1 y z) F₂ (I ×ˢ univ)) :
    (∃ z₀ : ℝ, ∀ s ∈ I, z s = z₀) ∨
      ∃ C A : ℝ, (∀ s ∈ I, z s + C ≠ 0) ∧
        (∀ s ∈ I, deriv z s = (z s + C) * exp (-z s)) ∧
        (∀ s ∈ I, s = exp (-C) * Real.cauchyExpIntegral (z s + C) + A) := by
  by_cases hcrit : ∃ s₀ ∈ I, deriv z s₀ = 0
  · obtain ⟨s₀, hs₀, h0⟩ := hcrit
    left
    exact ⟨z s₀, (thm_f1_inv_f2_intrinsic_crit_is_horizontal hconv hs₀ h hsol h0).1⟩
  · push Not at hcrit
    right
    obtain ⟨s₀, hs₀⟩ := hne
    obtain ⟨hopen, _, hz, _⟩ := (isF1ArcLengthOn_iff _ _ _ _).mp h
    obtain ⟨C, hC⟩ := thm_f1_inv_f2_intrinsic_first_integral hconv h hsol
    have hzc_ne : ∀ s ∈ I, z s + C ≠ 0 := by
      intro s hs hzero
      have hdz0 : deriv z s = 0 := by rw [hC s hs, hzero, zero_mul]
      exact hcrit s hs hdz0
    let φ : ℝ → ℝ := fun s ↦ s - exp (-C) * Real.cauchyExpIntegral (z s + C)
    have hφ_deriv : ∀ s ∈ I, HasDerivAt φ 0 s := by
      intro s hs
      have hzs : HasDerivAt z ((z s + C) * exp (-z s)) s := by
        have h1 := hz s hs
        rw [← hC s hs, h1.deriv]
        exact h1
      have hcomp := (Real.hasDerivAt_cauchyExpIntegral (hzc_ne s hs)).comp s (hzs.add_const C)
      have hsub := (hasDerivAt_id' s).sub (hcomp.const_mul (exp (-C)))
      have hne_zc : z s + C ≠ 0 := hzc_ne s hs
      have hexp : exp (-C) * exp (z s + C) * exp (-z s) = 1 := by
        rw [← exp_add, ← exp_add]
        have h0 : -C + (z s + C) + -z s = 0 := by ring
        rw [h0, exp_zero]
      have hval : 1 - exp (-C) * (exp (z s + C) / (z s + C) * ((z s + C) * exp (-z s))) = 0 := by
        have hdiv : exp (z s + C) / (z s + C) * (z s + C) = exp (z s + C) :=
          div_mul_cancel₀ _ hne_zc
        have hsimp : exp (-C) * (exp (z s + C) / (z s + C) * ((z s + C) * exp (-z s))) =
            exp (-C) * exp (z s + C) * exp (-z s) := by
          rw [← mul_assoc (exp (z s + C) / (z s + C)), hdiv]
          ring
        rw [hsimp, hexp, sub_self]
      exact hval ▸ hsub
    refine ⟨C, φ s₀, hzc_ne, hC, fun s hs ↦ ?_⟩
    have hφ_eq : φ s = φ s₀ := eq_of_hasDerivAt_zero hopen hconv hφ_deriv hs hs₀
    dsimp only [φ] at hφ_eq
    linarith

/-! ### Part 4: Sharp admissibility criterion `C ≤ 1` -/

private theorem add_mul_exp_neg_le (z C : ℝ) : (z + C) * exp (-z) ≤ exp (C - 1) := by
  have h1 : z + C ≤ exp (z + C - 1) := by
    have := Real.add_one_le_exp (z + C - 1)
    linarith
  have h2 := mul_le_mul_of_nonneg_right h1 (exp_pos (-z)).le
  rw [← exp_add] at h2
  have heq : z + C - 1 + -z = C - 1 := by ring
  rwa [heq] at h2

/-- **Theorem 5.7 (4)** (sharp global admissibility criterion): The slope bound
`|(z + C) e^{-z}| ≤ 1` holds for all `z > -C` if and only if `C ≤ 1`, since
`z ↦ (z + C) e^{-z}` attains its global maximum `e^{C - 1}` at `z = 1 - C > -C`. -/
theorem thm_f1_inv_f2_intrinsic_global_criterion (C : ℝ) :
    (∀ z > -C, |(z + C) * exp (-z)| ≤ 1) ↔ C ≤ 1 := by
  constructor
  · intro h
    have h1 := h (1 - C) (by linarith)
    have heval : (1 - C + C) * exp (-(1 - C)) = exp (C - 1) := by
      have h0 : -(1 - C) = C - 1 := by ring
      rw [h0]
      ring
    rw [heval, abs_of_pos (exp_pos _)] at h1
    have h2 : exp (C - 1) ≤ exp 0 := by simpa using h1
    linarith [exp_le_exp.mp h2]
  · intro hC z hz
    have hpos : 0 < (z + C) * exp (-z) := mul_pos (by linarith) (exp_pos _)
    rw [abs_of_pos hpos]
    have hle1 : exp (C - 1) ≤ 1 := by
      have : C - 1 ≤ 0 := by linarith
      simpa using exp_le_exp.mpr this
    exact (add_mul_exp_neg_le z C).trans hle1

/-! ### Part 5: Properties of `Real.cauchyExpIntegral` on `(0, ∞)` and global asymptotics -/

/-- `Real.cauchyExpIntegral` is strictly increasing on `(0, ∞)`. -/
theorem strictMonoOn_cauchyExpIntegral_Ioi :
    StrictMonoOn Real.cauchyExpIntegral (Ioi 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioi 0) ?_ ?_
  · exact fun x hx ↦ (Real.hasDerivAt_cauchyExpIntegral hx.ne').continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ioi] at hx
    rw [(Real.hasDerivAt_cauchyExpIntegral hx.ne').deriv]
    exact div_pos (exp_pos x) hx

/-- Logarithmic divergence of `Real.cauchyExpIntegral` at `0⁺`:
`Ei(x) → -∞` as `x → 0⁺`. -/
theorem tendsto_cauchyExpIntegral_nhdsGT_zero :
    Tendsto Real.cauchyExpIntegral (𝓝[>] 0) atBot := by
  have heq : Real.cauchyExpIntegral =ᶠ[𝓝[>] 0]
      fun x : ℝ ↦ eulerMascheroniConstant + log x + expIntegralSeries x := by
    filter_upwards [self_mem_nhdsWithin] with x hx
    rw [Real.cauchyExpIntegral_of_ne_zero hx.ne', abs_of_pos hx]
  refine Tendsto.congr' heq.symm ?_
  have h1 : Tendsto (fun x : ℝ ↦ eulerMascheroniConstant + log x) (𝓝[>] 0) atBot :=
    tendsto_const_nhds.add_atBot Real.tendsto_log_nhdsGT_zero
  have h2 : Tendsto Real.expIntegralSeries (𝓝[>] 0) (𝓝 0) := by
    have hc : Tendsto Real.expIntegralSeries (𝓝 0) (𝓝 (Real.expIntegralSeries 0)) :=
      (Real.differentiable_expIntegralSeries.continuous.continuousAt (x := (0 : ℝ))).tendsto
    rw [Real.expIntegralSeries_zero] at hc
    exact hc.mono_left nhdsWithin_le_nhds
  exact h1.atBot_add h2

/-- Leading asymptotic expansion `Ei(x) ~ e^x / x` as `x → +∞`. -/
theorem cauchyExpIntegral_isEquivalent_exp_div :
    Real.cauchyExpIntegral ~[atTop] fun x : ℝ ↦ exp x / x := by
  have h := Real.pvLogIntegral_isEquivalent_div_log.comp_tendsto Real.tendsto_exp_atTop
  have hfun1 : (Real.pvLogIntegral ∘ exp) = Real.cauchyExpIntegral := by
    funext x
    simp [Real.pvLogIntegral_eq_cauchyExpIntegral_log]
  have hfun2 : ((fun u : ℝ ↦ u / log u) ∘ exp) = fun x : ℝ ↦ exp x / x := by
    funext x
    simp
  rwa [hfun1, hfun2] at h

/-- Divergence of `Real.cauchyExpIntegral` at `+∞`: `Ei(x) → +∞` as `x → +∞`. -/
theorem tendsto_cauchyExpIntegral_atTop :
    Tendsto Real.cauchyExpIntegral atTop atTop := by
  have hdiv : Tendsto (fun x : ℝ ↦ exp x / x) atTop atTop := by
    simpa using Real.tendsto_exp_div_pow_atTop 1
  exact (cauchyExpIntegral_isEquivalent_exp_div.symm.tendsto_atTop_iff).mp hdiv

private theorem tendsto_add_mul_exp_neg_atTop (C : ℝ) :
    Tendsto (fun w : ℝ ↦ (w + C) * exp (-w)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun w : ℝ ↦ w * exp (-w)) atTop (𝓝 0) := by
    simpa using Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
  have h2 : Tendsto (fun w : ℝ ↦ C * exp (-w)) atTop (𝓝 0) := by
    simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.const_mul C)
  have hsum : Tendsto (fun w : ℝ ↦ w * exp (-w) + C * exp (-w)) atTop (𝓝 0) := by
    simpa using h1.add h2
  exact hsum.congr fun w ↦ by ring

/-- The shifted exponential integral map `w ↦ e^{-C} Ei(w + C) + A` on `(-C, ∞)`. -/
private def eiShiftMap (C A : ℝ) (w : ℝ) : ℝ :=
  exp (-C) * Real.cauchyExpIntegral (w + C) + A

private theorem strictMonoOn_eiShiftMap (C A : ℝ) :
    StrictMonoOn (eiShiftMap C A) (Ioi (-C)) := by
  intro w₁ hw₁ w₂ hw₂ hlt
  have h1 : 0 < w₁ + C := by linarith [mem_Ioi.mp hw₁]
  have h2 : 0 < w₂ + C := by linarith [mem_Ioi.mp hw₂]
  have hEi := strictMonoOn_cauchyExpIntegral_Ioi h1 h2 (by linarith)
  dsimp only [eiShiftMap]
  have hmul := mul_lt_mul_of_pos_left hEi (exp_pos (-C))
  linarith

private theorem hasDerivAt_eiShiftMap {C A w : ℝ} (hw : -C < w) :
    HasDerivAt (eiShiftMap C A) (exp w / (w + C)) w := by
  have hne : w + C ≠ 0 := by linarith
  have h1 := (Real.hasDerivAt_cauchyExpIntegral hne).comp w ((hasDerivAt_id' w).add_const C)
  have h2 := (h1.const_mul (exp (-C))).add_const A
  have hval : exp (-C) * (exp (w + C) / (w + C) * 1) = exp w / (w + C) := by
    rw [mul_one, ← mul_div_assoc, ← exp_add]
    have h0 : -C + (w + C) = w := by ring
    rw [h0]
  exact hval ▸ h2

private theorem tendsto_eiShiftMap_nhdsGT (C A : ℝ) :
    Tendsto (eiShiftMap C A) (𝓝[>] (-C)) atBot := by
  have hshift : Tendsto (fun w : ℝ ↦ w + C) (𝓝[>] (-C)) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have hadd : Tendsto (fun w : ℝ ↦ w + C) (𝓝 (-C)) (𝓝 (-C + C)) :=
        (continuousAt_id.add continuousAt_const).tendsto
      have h0 : (-C : ℝ) + C = 0 := by ring
      rw [h0] at hadd
      exact hadd.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with w hw
      exact mem_Ioi.mpr (by linarith [mem_Ioi.mp hw])
  have h1 := tendsto_cauchyExpIntegral_nhdsGT_zero.comp hshift
  have h2 : Tendsto (fun w ↦ exp (-C) * Real.cauchyExpIntegral (w + C)) (𝓝[>] (-C)) atBot :=
    Filter.Tendsto.const_mul_atBot (exp_pos (-C)) h1
  exact h2.atBot_add tendsto_const_nhds

private theorem tendsto_eiShiftMap_atTop (C A : ℝ) :
    Tendsto (eiShiftMap C A) atTop atTop := by
  have hshift : Tendsto (fun w : ℝ ↦ w + C) atTop atTop :=
    tendsto_id.atTop_add tendsto_const_nhds
  have h1 := tendsto_cauchyExpIntegral_atTop.comp hshift
  have h2 : Tendsto (fun w ↦ exp (-C) * Real.cauchyExpIntegral (w + C)) atTop atTop :=
    Filter.Tendsto.const_mul_atTop (exp_pos (-C)) h1
  exact h2.atTop_add tendsto_const_nhds

private theorem eiShiftMap_surj (C A : ℝ) (s : ℝ) :
    ∃ w ∈ Ioi (-C), eiShiftMap C A w = s := by
  have hbot := (tendsto_eiShiftMap_nhdsGT C A).eventually (eventually_le_atBot s)
  have htop := (tendsto_eiShiftMap_atTop C A).eventually (eventually_ge_atTop s)
  obtain ⟨w₁, hw₁le, hw₁⟩ := (hbot.and self_mem_nhdsWithin).exists
  obtain ⟨w₂, hw₁₂, hw₂ge⟩ := ((eventually_ge_atTop w₁).and htop).exists
  have hsub : Icc w₁ w₂ ⊆ Ioi (-C) := fun w hw ↦
    lt_of_lt_of_le (mem_Ioi.mp hw₁) hw.1
  have hcont : ContinuousOn (eiShiftMap C A) (Icc w₁ w₂) := fun w hw ↦
    (hasDerivAt_eiShiftMap (hsub hw)).continuousAt.continuousWithinAt
  obtain ⟨w, hw, hws⟩ := intermediate_value_Icc hw₁₂ hcont ⟨hw₁le, hw₂ge⟩
  exact ⟨w, hsub hw, hws⟩

private theorem tendsto_of_eiShiftMap_eq {C A : ℝ} {z : ℝ → ℝ}
    (hz_gt : ∀ s : ℝ, -C < z s) (hinv : ∀ s : ℝ, s = eiShiftMap C A (z s)) :
    StrictMono z ∧ Continuous z ∧
      Tendsto z atBot (𝓝 (-C)) ∧ Tendsto z atTop atTop := by
  have hstrict : StrictMono z := by
    intro s₁ s₂ hlt
    by_contra hnot
    push Not at hnot
    rcases eq_or_lt_of_le hnot with heq | hgt
    · have h1 := hinv s₁
      have h2 := hinv s₂
      rw [heq] at h2
      linarith
    · have hlt' := strictMonoOn_eiShiftMap C A (hz_gt s₂) (hz_gt s₁) hgt
      rw [← hinv s₁, ← hinv s₂] at hlt'
      linarith
  have hcont : Continuous z := by
    rw [continuous_iff_continuousAt]
    intro s
    rw [Metric.continuousAt_iff]
    intro ε hε
    let w₁ := max (-C + (z s + C) / 2) (z s - ε / 2)
    set w₂ := z s + ε / 2 with hw₂_def
    have hw₁_gt : -C < w₁ := lt_of_lt_of_le (by linarith [hz_gt s]) (le_max_left _ _)
    have hw₁_lt : w₁ < z s := max_lt (by linarith [hz_gt s]) (by linarith)
    have hw₂_gt : -C < w₂ := by linarith [hz_gt s]
    have hw₂_lt : z s < w₂ := by linarith
    have hs₁ : eiShiftMap C A w₁ < s := by
      rw [hinv s]
      exact strictMonoOn_eiShiftMap C A hw₁_gt (hz_gt s) hw₁_lt
    have hs₂ : s < eiShiftMap C A w₂ := by
      rw [hinv s]
      exact strictMonoOn_eiShiftMap C A (hz_gt s) hw₂_gt hw₂_lt
    let δ := min (s - eiShiftMap C A w₁) (eiShiftMap C A w₂ - s)
    refine ⟨δ, lt_min (by linarith) (by linarith), fun t ht ↦ ?_⟩
    rw [Real.dist_eq] at ht ⊢
    have hδ1 : δ ≤ s - eiShiftMap C A w₁ := min_le_left _ _
    have hδ2 : δ ≤ eiShiftMap C A w₂ - s := min_le_right _ _
    have ht1 : eiShiftMap C A w₁ < eiShiftMap C A (z t) := by
      rw [← hinv t]; linarith [(abs_lt.mp ht).1]
    have ht2 : eiShiftMap C A (z t) < eiShiftMap C A w₂ := by
      rw [← hinv t]; linarith [(abs_lt.mp ht).2]
    have hz1 : w₁ < z t := by
      by_contra hle
      push Not at hle
      rcases eq_or_lt_of_le hle with heq | hlt'
      · rw [heq] at ht1; exact lt_irrefl _ ht1
      · exact lt_asymm ht1 (strictMonoOn_eiShiftMap C A (hz_gt t) hw₁_gt hlt')
    have hz2 : z t < w₂ := by
      by_contra hle
      push Not at hle
      rcases eq_or_lt_of_le hle with heq | hlt'
      · rw [← heq] at ht2; exact lt_irrefl _ ht2
      · exact lt_asymm ht2 (strictMonoOn_eiShiftMap C A hw₂_gt (hz_gt t) hlt')
    have hz1' : z s - ε / 2 < z t := lt_of_le_of_lt (le_max_right _ _) hz1
    rw [abs_lt]
    constructor <;> linarith
  have hbot : Tendsto z atBot (𝓝 (-C)) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    rw [eventually_atBot]
    refine ⟨eiShiftMap C A (-C + ε / 2), fun s hs ↦ ?_⟩
    have hw_gt : -C < -C + ε / 2 := by linarith
    have hz_le : z s ≤ -C + ε / 2 := by
      by_contra hgt
      push Not at hgt
      have hlt' := strictMonoOn_eiShiftMap C A hw_gt (hz_gt s) hgt
      rw [← hinv s] at hlt'
      linarith
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [hz_gt s]
  have htop : Tendsto z atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro M
    let w := max M (-C + 1)
    have hw_gt : -C < w := lt_of_lt_of_le (by linarith) (le_max_right _ _)
    refine ⟨eiShiftMap C A w, fun s hs ↦ ?_⟩
    have hzw : w ≤ z s := by
      by_contra hlt
      push Not at hlt
      have hlt' := strictMonoOn_eiShiftMap C A (hz_gt s) hw_gt hlt
      rw [← hinv s] at hlt'
      linarith
    exact le_trans (le_max_left _ _) hzw
  exact ⟨hstrict, hcont, hbot, htop⟩

/-- **Theorem 5.7 (5a)** (global height profile): For any constants `C, A ∈ ℝ`, the implicit
relation `s = e^{-C} Ei(z + C) + A` admits a unique globally defined smooth height function
`z : ℝ → ℝ` with `z(s) > -C`, solving `z'(s) = (z(s) + C) e^{-z(s)}` on all of `ℝ` and
satisfying `z(s) → -C` as `s → -∞`, `z(s) → +∞` as `s → +∞`, and `z'(s) → 0` as `s → +∞`. -/
theorem thm_f1_inv_f2_intrinsic_height_exists (C A : ℝ) :
    ∃ z : ℝ → ℝ, (∀ s : ℝ, -C < z s) ∧
      (∀ s : ℝ, s = exp (-C) * Real.cauchyExpIntegral (z s + C) + A) ∧
      (∀ s : ℝ, HasDerivAt z ((z s + C) * exp (-z s)) s) ∧
      StrictMono z ∧
      Tendsto z atBot (𝓝 (-C)) ∧ Tendsto z atTop atTop ∧
      Tendsto (deriv z) atTop (𝓝 0) := by
  choose z hz_gt hz_eq using eiShiftMap_surj C A
  have hinv : ∀ s : ℝ, s = eiShiftMap C A (z s) := fun s ↦ (hz_eq s).symm
  obtain ⟨hstrict, hcont, hbot, htop⟩ := tendsto_of_eiShiftMap_eq hz_gt hinv
  have hderiv : ∀ s : ℝ, HasDerivAt z ((z s + C) * exp (-z s)) s := by
    intro s
    have hF := hasDerivAt_eiShiftMap (A := A) (hz_gt s)
    have hf'ne : exp (z s) / (z s + C) ≠ 0 :=
      div_ne_zero (exp_pos _).ne' (by linarith [mem_Ioi.mp (hz_gt s)])
    have hleft : ∀ᶠ t in 𝓝 s, eiShiftMap C A (z t) = t :=
      Filter.Eventually.of_forall hz_eq
    have hinv_d := hF.of_local_left_inverse hcont.continuousAt hf'ne hleft
    have hval : (exp (z s) / (z s + C))⁻¹ = (z s + C) * exp (-z s) := by
      rw [inv_div, div_eq_mul_inv, exp_neg]
    exact hval ▸ hinv_d
  have hdz_top : Tendsto (deriv z) atTop (𝓝 0) := by
    have heq : deriv z = fun s ↦ (z s + C) * exp (-z s) := by
      funext s; exact (hderiv s).deriv
    rw [heq]
    exact (tendsto_add_mul_exp_neg_atTop C).comp htop
  exact ⟨z, hz_gt, hinv, hderiv, hstrict, hbot, htop, hdz_top⟩

private def c1Kernel (w : ℝ) : ℝ :=
  ∫ u in (0 : ℝ)..1, u * exp (-w * u)

private theorem c1Kernel_pos (w : ℝ) : 0 < c1Kernel w := by
  have hcont : ContinuousOn (fun u : ℝ ↦ u * exp (-w * u)) (Icc 0 1) :=
    (continuous_id.mul (continuous_exp.comp (continuous_const.mul continuous_id))).continuousOn
  refine intervalIntegral.integral_pos (by norm_num : (0 : ℝ) < 1) hcont ?_ ⟨1, ?_, ?_⟩
  · intro u hu
    exact mul_nonneg hu.1.le (exp_pos _).le
  · exact ⟨by norm_num, by norm_num⟩
  · simp [exp_pos]

private theorem sq_mul_c1Kernel (w : ℝ) :
    w ^ 2 * c1Kernel w = 1 - (w + 1) * exp (-w) := by
  by_cases hw : w = 0
  · subst hw; simp [c1Kernel]
  · let F : ℝ → ℝ := fun u ↦ -(u / w + 1 / w ^ 2) * exp (-w * u)
    have hF : ∀ u : ℝ, HasDerivAt F (u * exp (-w * u)) u := by
      intro u
      have h1 : HasDerivAt (fun x : ℝ ↦ -(x / w + 1 / w ^ 2)) (-(1 / w)) u :=
        (((hasDerivAt_id u).div_const w).add_const (1 / w ^ 2)).neg
      have h2 : HasDerivAt (fun x : ℝ ↦ exp (-w * x)) (-w * exp (-w * u)) u := by
        simpa [mul_comm] using ((hasDerivAt_id u).const_mul (-w)).exp
      have hprod := h1.mul h2
      have hval : -(1 / w) * exp (-w * u) + -(u / w + 1 / w ^ 2) * (-w * exp (-w * u)) =
          u * exp (-w * u) := by
        field_simp
        ring
      exact hval ▸ hprod
    have hint : IntervalIntegrable (fun u : ℝ ↦ u * exp (-w * u)) MeasureTheory.volume 0 1 :=
      (continuous_id.mul
        (continuous_exp.comp (continuous_const.mul continuous_id))).intervalIntegrable 0 1
    have hFTC : c1Kernel w = F 1 - F 0 :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ ↦ hF u) hint
    rw [hFTC]
    simp only [F, mul_zero, exp_zero, mul_one, zero_div, zero_add]
    field_simp
    ring

private theorem differentiable_c1Kernel : Differentiable ℝ c1Kernel := by
  have hcd : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ p.2 * exp (-p.1 * p.2)) :=
    contDiff_snd.mul ((contDiff_fst.neg.mul contDiff_snd).exp)
  exact (hcd.parametric_intervalIntegral (a := (0 : ℝ)) (b := 1)).differentiable (by simp)

private def c1Profile (w : ℝ) : ℝ :=
  w * Real.sqrt (c1Kernel w / 2)

private theorem differentiable_c1Profile : Differentiable ℝ c1Profile := by
  intro w
  have hsq : DifferentiableAt ℝ (fun x ↦ Real.sqrt (c1Kernel x / 2)) w :=
    ((differentiable_c1Kernel w).div_const 2).sqrt (div_pos (c1Kernel_pos w) two_pos).ne'
  exact (differentiableAt_id).mul hsq

private theorem sq_c1Profile (w : ℝ) :
    c1Profile w ^ 2 = (1 - (w + 1) * exp (-w)) / 2 := by
  rw [c1Profile, mul_pow, Real.sq_sqrt (div_nonneg (c1Kernel_pos w).le (by norm_num))]
  rw [← mul_div_assoc, sq_mul_c1Kernel]

private theorem abs_c1Profile_lt_one {w : ℝ} (hw : -1 < w) : |c1Profile w| < 1 := by
  have hpos : 0 < (w + 1) * exp (-w) := mul_pos (by linarith) (exp_pos _)
  have hsq : c1Profile w ^ 2 < 1 := by
    rw [sq_c1Profile w]
    linarith
  rwa [sq_lt_one_iff_abs_lt_one] at hsq

/-- **Theorem 5.7 (5b)** (sharp global soliton existence for `C ≤ 1`): Whenever `C ≤ 1` and
`A ∈ ℝ`, there exists a globally defined `F₁`-invariant intrinsic `F₂`-soliton `(y, z, θ)` on `ℝ`
satisfying `z(s) > -C`, `s = e^{-C} Ei(z(s) + C) + A`, `z(s) → -C` as `s → -∞`, `z(s) → +∞` as
`s → +∞`, and `z'(s) → 0` as `s → +∞`. -/
theorem thm_f1_inv_f2_intrinsic_global_existence {C : ℝ} (hC : C ≤ 1) (A : ℝ) :
    ∃ y z θ : ℝ → ℝ,
      IsF1ArcLengthOn univ y z θ ∧
      IsIntrinsicSoliton (psiF1 y z) F₂ (univ ×ˢ univ) ∧
      (∀ s : ℝ, -C < z s) ∧
      (∀ s : ℝ, s = exp (-C) * Real.cauchyExpIntegral (z s + C) + A) ∧
      Tendsto z atBot (𝓝 (-C)) ∧ Tendsto z atTop atTop ∧
      Tendsto (deriv z) atTop (𝓝 0) := by
  obtain ⟨z, hz_gt, hinv, hderiv, _, hbot, htop, hdz_top⟩ :=
    thm_f1_inv_f2_intrinsic_height_exists C A
  have hdz_eq : deriv z = fun s ↦ (z s + C) * exp (-z s) := by
    funext s; exact (hderiv s).deriv
  have hdz_deriv : ∀ s : ℝ,
      HasDerivAt (deriv z) (deriv z s * exp (-z s) - deriv z s ^ 2) s := by
    intro s
    rw [hdz_eq]
    have h1 := ((hderiv s).add_const C).mul ((hderiv s).neg.exp)
    have hval : (z s + C) * exp (-z s) * exp (-z s) +
        (z s + C) * (exp (-z s) * -((z s + C) * exp (-z s))) =
        (z s + C) * exp (-z s) * exp (-z s) - ((z s + C) * exp (-z s)) ^ 2 := by ring
    exact hval ▸ h1
  have hz_cont : Continuous z := continuous_iff_continuousAt.mpr fun s ↦
    (hderiv s).continuousAt
  rcases eq_or_lt_of_le hC with rfl | hClt
  · let θ : ℝ → ℝ := fun s ↦ Real.pi / 2 - 2 * Real.arcsin (c1Profile (z s))
    let y : ℝ → ℝ := fun s ↦ ∫ τ in (0 : ℝ)..s, exp (z τ) * cos (θ τ)
    have hθ_diff : ∀ s : ℝ, DifferentiableAt ℝ θ s := by
      intro s
      have habs : |c1Profile (z s)| < 1 := abs_c1Profile_lt_one (hz_gt s)
      have hne1 : c1Profile (z s) ≠ -1 := by linarith [abs_lt.mp habs]
      have hne2 : c1Profile (z s) ≠ 1 := by linarith [abs_lt.mp habs]
      have harcsin : DifferentiableAt ℝ (fun t ↦ Real.arcsin (c1Profile (z t))) s := by
        simpa [Function.comp_def] using
          (Real.hasDerivAt_arcsin hne1 hne2).differentiableAt.comp s
            ((differentiable_c1Profile (z s)).comp s (hderiv s).differentiableAt)
      exact ((harcsin.const_mul 2).const_sub (Real.pi / 2))
    have hθ_cont : Continuous θ :=
      continuous_iff_continuousAt.mpr fun s ↦ (hθ_diff s).continuousAt
    have hy_deriv : ∀ s : ℝ, HasDerivAt y (exp (z s) * cos (θ s)) s := by
      intro s
      have hint : Continuous (fun τ ↦ exp (z τ) * cos (θ τ)) :=
        (continuous_exp.comp hz_cont).mul (continuous_cos.comp hθ_cont)
      exact intervalIntegral.integral_hasDerivAt_right
        (hint.intervalIntegrable 0 s)
        (hint.stronglyMeasurableAtFilter MeasureTheory.volume (𝓝 s)) hint.continuousAt
    have hz_sin : ∀ s : ℝ, HasDerivAt z (sin (θ s)) s := by
      intro s
      have habs := abs_lt.mp (abs_c1Profile_lt_one (hz_gt s))
      have hsin : sin (θ s) = (z s + 1) * exp (-z s) := by
        simp only [θ, Real.sin_pi_div_two_sub, Real.cos_two_mul_eq_one_sub]
        rw [Real.sin_arcsin habs.1.le habs.2.le, sq_c1Profile]
        ring
      rw [hsin]
      exact hderiv s
    have harc : IsF1ArcLengthOn univ y z θ :=
      (isF1ArcLengthOn_iff _ _ _ _).mpr
        ⟨isOpen_univ, fun s _ ↦ hy_deriv s, fun s _ ↦ hz_sin s, fun s _ ↦ hθ_diff s⟩
    have hsol : IsIntrinsicSoliton (psiF1 y z) F₂ (univ ×ˢ univ) :=
      (thm_f1_inv_f2_intrinsic_ode_iff harc).mpr fun s _ ↦ hdz_deriv s
    exact ⟨y, z, θ, harc, hsol, hz_gt, hinv, hbot, htop, hdz_top⟩
  · let θ : ℝ → ℝ := fun s ↦ Real.arcsin (deriv z s)
    let y : ℝ → ℝ := fun s ↦ ∫ τ in (0 : ℝ)..s, exp (z τ) * cos (θ τ)
    have hdz_pos : ∀ s : ℝ, 0 < deriv z s := fun s ↦ by
      rw [hdz_eq]; exact mul_pos (by linarith [hz_gt s]) (exp_pos _)
    have hdz_lt_one : ∀ s : ℝ, deriv z s < 1 := fun s ↦ by
      rw [hdz_eq]
      have hlt1 : exp (C - 1) < 1 := by
        have : C - 1 < 0 := by linarith
        simpa using exp_lt_exp.mpr this
      exact (add_mul_exp_neg_le (z s) C).trans_lt hlt1
    have hθ_diff : ∀ s : ℝ, DifferentiableAt ℝ θ s := by
      intro s
      have hne1 : deriv z s ≠ -1 := by linarith [hdz_pos s]
      have hne2 : deriv z s ≠ 1 := (hdz_lt_one s).ne
      exact ((Real.hasDerivAt_arcsin hne1 hne2).comp s (hdz_deriv s)).differentiableAt
    have hθ_cont : Continuous θ :=
      continuous_iff_continuousAt.mpr fun s ↦ (hθ_diff s).continuousAt
    have hy_deriv : ∀ s : ℝ, HasDerivAt y (exp (z s) * cos (θ s)) s := by
      intro s
      have hint : Continuous (fun τ ↦ exp (z τ) * cos (θ τ)) :=
        (continuous_exp.comp hz_cont).mul (continuous_cos.comp hθ_cont)
      exact intervalIntegral.integral_hasDerivAt_right
        (hint.intervalIntegrable 0 s)
        (hint.stronglyMeasurableAtFilter MeasureTheory.volume (𝓝 s)) hint.continuousAt
    have hz_sin : ∀ s : ℝ, HasDerivAt z (sin (θ s)) s := by
      intro s
      have hsin : sin (θ s) = deriv z s :=
        Real.sin_arcsin (by linarith [hdz_pos s]) (hdz_lt_one s).le
      rw [hsin, hdz_eq]
      exact hderiv s
    have harc : IsF1ArcLengthOn univ y z θ :=
      (isF1ArcLengthOn_iff _ _ _ _).mpr
        ⟨isOpen_univ, fun s _ ↦ hy_deriv s, fun s _ ↦ hz_sin s, fun s _ ↦ hθ_diff s⟩
    have hsol : IsIntrinsicSoliton (psiF1 y z) F₂ (univ ×ˢ univ) :=
      (thm_f1_inv_f2_intrinsic_ode_iff harc).mpr fun s _ ↦ hdz_deriv s
    exact ⟨y, z, θ, harc, hsol, hz_gt, hinv, hbot, htop, hdz_top⟩

/-- **Theorem 5.7 (5c)** (sharp global asymptotics): Every globally defined non-horizontal
`F₁`-invariant intrinsic `F₂`-soliton on `ℝ` automatically satisfies `C ≤ 1` and `z(s) > -C`
for all `s ∈ ℝ`, with `z(s) → -C` as `s → -∞`, `z(s) → +∞` as `s → +∞`, and `z'(s) → 0` as
`s → +∞`. -/
theorem thm_f1_inv_f2_intrinsic_global_asymptotics {y z θ : ℝ → ℝ}
    (h : IsF1ArcLengthOn univ y z θ)
    (hsol : IsIntrinsicSoliton (psiF1 y z) F₂ (univ ×ˢ univ))
    (hnh : ¬ ∃ z₀ : ℝ, ∀ s : ℝ, z s = z₀) :
    ∃ C A : ℝ, C ≤ 1 ∧ (∀ s : ℝ, -C < z s) ∧
      (∀ s : ℝ, deriv z s = (z s + C) * exp (-z s)) ∧
      (∀ s : ℝ, s = exp (-C) * Real.cauchyExpIntegral (z s + C) + A) ∧
      Tendsto z atBot (𝓝 (-C)) ∧ Tendsto z atTop atTop ∧
      Tendsto (deriv z) atTop (𝓝 0) := by
  have hform := thm_f1_inv_f2_intrinsic_ei_formula convex_univ ⟨0, mem_univ 0⟩ h hsol
  rcases hform with hhor | ⟨C, A, hzc_ne, hdz, hEi⟩
  · exact (hnh ⟨hhor.choose, fun s ↦ hhor.choose_spec s (mem_univ s)⟩).elim
  obtain ⟨_, _, hz, _⟩ := (isF1ArcLengthOn_iff _ _ _ _).mp h
  have hz_cont : Continuous z := continuous_iff_continuousAt.mpr fun s ↦
    (hz s (mem_univ s)).continuousAt
  have hz_gt : ∀ s : ℝ, -C < z s := by
    have hsign : (∀ s : ℝ, 0 < z s + C) ∨ (∀ s : ℝ, z s + C < 0) := by
      rcases lt_or_gt_of_ne (hzc_ne 0 (mem_univ 0)) with hneg | hpos
      · right
        intro s
        by_contra hge
        push Not at hge
        have hcont : ContinuousOn (fun t ↦ z t + C) (uIcc 0 s) :=
          (hz_cont.add continuous_const).continuousOn
        have h0 : (0 : ℝ) ∈ uIcc (z 0 + C) (z s + C) := by
          rw [uIcc_of_le (by linarith)]
          exact ⟨hneg.le, hge⟩
        obtain ⟨t, _, ht⟩ := intermediate_value_uIcc hcont h0
        exact hzc_ne t (mem_univ t) ht
      · left
        intro s
        by_contra hle
        push Not at hle
        have hcont : ContinuousOn (fun t ↦ z t + C) (uIcc 0 s) :=
          (hz_cont.add continuous_const).continuousOn
        have h0 : (0 : ℝ) ∈ uIcc (z 0 + C) (z s + C) := by
          rw [uIcc_of_ge (by linarith)]
          exact ⟨hle, hpos.le⟩
        obtain ⟨t, _, ht⟩ := intermediate_value_uIcc hcont h0
        exact hzc_ne t (mem_univ t) ht
    rcases hsign with hpos | hneg
    · intro s; linarith [hpos s]
    · -- Impossible globally: for `u < 0`, `Ei(u) = -E₁(-u) < 0`, contradicting `s = A`.
      have hA := hEi A (mem_univ A)
      have hEi_neg : Real.cauchyExpIntegral (z A + C) < 0 := by
        rw [Real.cauchyExpIntegral_eq_neg_expIntegralE1_neg (hneg A)]
        exact neg_lt_zero.mpr (Real.expIntegralE1_pos (by linarith [hneg A]))
      have hmul_neg : exp (-C) * Real.cauchyExpIntegral (z A + C) < 0 :=
        mul_neg_of_pos_of_neg (exp_pos (-C)) hEi_neg
      linarith
  have hinv : ∀ s : ℝ, s = eiShiftMap C A (z s) := fun s ↦ hEi s (mem_univ s)
  obtain ⟨_, _, hbot, htop⟩ := tendsto_of_eiShiftMap_eq hz_gt hinv
  have hC_le : C ≤ 1 := by
    rw [← thm_f1_inv_f2_intrinsic_global_criterion]
    intro w hw
    let s := eiShiftMap C A w
    have hzs_eq : z s = w := by
      have heq : eiShiftMap C A (z s) = eiShiftMap C A w := (hinv s).symm
      exact (strictMonoOn_eiShiftMap C A).injOn (hz_gt s) hw heq
    rw [← hzs_eq, ← hdz s (mem_univ s), (hz s (mem_univ s)).deriv]
    exact abs_sin_le_one (θ s)
  have hdz_top : Tendsto (deriv z) atTop (𝓝 0) := by
    have heq : deriv z = fun s ↦ (z s + C) * exp (-z s) := by
      funext s; exact hdz s (mem_univ s)
    rw [heq]
    exact (tendsto_add_mul_exp_neg_atTop C).comp htop
  exact ⟨C, A, hC_le, hz_gt, fun s ↦ hdz s (mem_univ s), fun s ↦ hEi s (mem_univ s),
    hbot, htop, hdz_top⟩

end Papers.arxiv_2605_17097
