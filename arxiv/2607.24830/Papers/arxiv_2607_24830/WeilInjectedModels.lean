module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Taebong Kim, Youngsik Hong, Minsik Kim,
   Sunyoung Choi, Jaewon Jang, Minseo Kim, "A Numerical Realization of Suzuki's
   Weil-Quadratic-Form Operator: The Archimedean Spectral Law, its Universality, and an Operator
   Form of Weil's Positivity Criterion", arXiv:2607.24830 (v3),
   https://arxiv.org/abs/2607.24830. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_24830.WeilCriterion

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Finite and Injected-Zero Detection Models for `Z_a(ξ)`

Formalizes the finite-set `S : Finset ℂ` and synthetic off-line zero injection models from
Kim, Hong, Kim, Choi, Jang, and Kim (`arXiv:2607.24830v3`, Section 3.7, Result R6), complementing
the genuine height-cutoff `riemannZeta` theorems in `WeilCriterion`:

1. **Finite on-line benchmark under `RiemannHypothesis`**: pointwise uniform upper bound
   `‖zeroResidual a S ξ‖ ≤ ∑ ρ ∈ S, |ρ.im - ξ|⁻¹` (`norm_zeroResidual_le_of_rh`) and Cesàro
   diagonalization `(1 / A) ∫₀^A ‖zeroResidual a S ξ‖² da → ∑ ρ ∈ S, (ρ.im - ξ)⁻¹ ^ 2`
   (`tendsto_cesaro_norm_sq_zeroResidual_of_rh`).
2. **General off-line Cesàro RMS `2δ` growth**: for any finite set `S` whose maximal real part is
   `1 / 2 + δ` (`0 < δ`), proves `cesaro → ∞`, `log √(cesaro) / A → 2 * δ`, and unboundedness of
   `‖zeroResidual a S ξ‖` (`tendsto_offLine_cesaro_growth_zeroResidual`), automatically handling
   conjugate off-line pairs (`tendsto_log_sqrt_cesaroMeanSq_conjPair_of_offLine`).
3. **Single-dominant off-line injection**: exact two-sided exponential envelope and pointwise
   `log ‖zeroResidual a S ξ‖ / a → 2 * δ` (`norm_zeroResidual_ge_of_offLine`,
   `tendsto_log_norm_zeroResidual_div_of_offLine`, `tendsto_norm_zeroResidual_atTop_of_offLine`).

## Main declarations

* `norm_zeroResidual_le_of_rh`, `tendsto_cesaro_norm_sq_zeroResidual_of_rh`.
* `tendsto_offLine_cesaro_growth_zeroResidual`,
  `tendsto_log_sqrt_cesaroMeanSq_conjPair_of_offLine`.
* `norm_zeroResidual_ge_of_offLine`, `tendsto_log_norm_zeroResidual_div_of_offLine`,
  `tendsto_norm_zeroResidual_atTop_of_offLine`.
* `exists_conjPair_offLine_injection_witness`.

## Source correspondence (`arXiv:2607.24830v3`)

* Section 3.7 (Result R6, Finite on-line benchmark & synthetic off-line detection):
  `norm_zeroResidual_le_of_rh` through `exists_conjPair_offLine_injection_witness`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2607_24830

open Filter MeasureTheory Set TopologicalSpace intervalIntegral
open scoped BigOperators Interval Topology

section WeilInjectedModels

private lemma ne_critical_of_re_eq_half_add {ρ : ℂ} {δ : ℝ} (hδ : 0 < δ)
    (hre : ρ.re = 1 / 2 + δ) (ξ : ℝ) : ρ ≠ (1 / 2 : ℝ) + (ξ : ℂ) * Complex.I := by
  intro h
  have hre' : ρ.re = 1 / 2 := by simpa using congrArg Complex.re h
  linarith

/-- Under `RiemannHypothesis`, for any finite set `S` of nontrivial zeta zeros with `Im ρ ≠ ξ`,
the finite zero residual `‖zeroResidual a S ξ‖` is bounded uniformly in `a : ℝ` by
`∑ ρ ∈ S, |ρ.im - ξ|⁻¹`. -/
theorem norm_zeroResidual_le_of_rh (hRH : RiemannHypothesis) (S : Finset ℂ) (ξ : ℝ)
    (hS : ∀ ρ ∈ S, IsNontrivialZetaZero ρ ∧ ρ.im ≠ ξ) (a : ℝ) :
    ‖zeroResidual a S ξ‖ ≤ ∑ ρ ∈ S, |ρ.im - ξ|⁻¹ := by
  rw [zeroResidual_apply]
  refine (norm_sum_le S _).trans (Finset.sum_le_sum fun ρ hρ ↦ ?_)
  have hnz := (isNontrivialZetaZero_iff ρ).mp (hS ρ hρ).1
  have him : ρ.im ≠ ξ := (hS ρ hρ).2
  have hre : ρ.re = 1 / 2 := hRH ρ hnz.1 hnz.2.1 hnz.2.2
  have hne : ρ ≠ (1 / 2 : ℝ) + (ξ : ℂ) * Complex.I := fun h ↦
    him (by simpa using congrArg Complex.im h)
  have hsub_norm : ‖ρ - ((1 / 2 : ℝ) + (ξ : ℂ) * Complex.I)‖ = |ρ.im - ξ| := by
    rw [show ρ - ((1 / 2 : ℝ) + (ξ : ℂ) * Complex.I) = ((ρ.im - ξ : ℝ) : ℂ) * Complex.I from
      Complex.ext (by simp [hre]) (by simp)]
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
  rw [norm_zeroSumTerm_eq a hne, hre, sub_self, mul_zero, Real.exp_zero, hsub_norm, one_div]

/-- Conditional Cesàro `L²` diagonalization on a finite on-line set `S`: under
`RiemannHypothesis`, `(1 / A) * ∫ a in (0 : ℝ)..A, ‖zeroResidual a S ξ‖²` converges to
`∑ ρ ∈ S, (ρ.im - ξ)⁻¹ ^ 2` as `A → ∞`. -/
theorem tendsto_cesaro_norm_sq_zeroResidual_of_rh (hRH : RiemannHypothesis) (S : Finset ℂ) (ξ : ℝ)
    (hS : ∀ ρ ∈ S, IsNontrivialZetaZero ρ ∧ ρ.im ≠ ξ) :
    Tendsto (fun A : ℝ ↦ (1 / A) * ∫ a in (0 : ℝ)..A, ‖zeroResidual a S ξ‖ ^ 2)
      atTop (𝓝 (∑ ρ ∈ S, (ρ.im - ξ)⁻¹ ^ 2)) := by
  classical
  let Γ : Finset ℝ := S.image Complex.im
  let c : ℝ → ℂ := fun γ ↦ ∑ ρ ∈ S, if ρ.im = γ then
    ((ρ.im - ξ : ℝ) : ℂ)⁻¹ * (-Complex.I) else 0
  have hre_all : ∀ ρ ∈ S, ρ.re = 1 / 2 := fun ρ hρ ↦ by
    have hnz := (isNontrivialZetaZero_iff ρ).mp (hS ρ hρ).1
    exact hRH ρ hnz.1 hnz.2.1 hnz.2.2
  have hinj : Set.InjOn Complex.im (S : Set ℂ) := fun ρ₁ h₁ ρ₂ h₂ him ↦
    Complex.ext ((hre_all ρ₁ h₁).trans (hre_all ρ₂ h₂).symm) him
  have hc_eval : ∀ ρ ∈ S, c ρ.im = ((ρ.im - ξ : ℝ) : ℂ)⁻¹ * (-Complex.I) := by
    intro ρ hρ
    dsimp only [c]
    rw [Finset.sum_eq_single ρ]
    · simp
    · intro ρ' hρ' hne
      rw [ite_eq_right_iff.mpr fun him ↦ absurd (hinj hρ' hρ him) hne]
    · intro hnot; exact absurd hρ hnot
  have hsum_eq : (∑ γ ∈ Γ, ‖c γ‖ ^ 2) = ∑ ρ ∈ S, (ρ.im - ξ)⁻¹ ^ 2 := by
    dsimp only [Γ]
    rw [Finset.sum_image hinj]
    refine Finset.sum_congr rfl fun ρ hρ ↦ ?_
    rw [hc_eval ρ hρ, norm_mul, ← Complex.ofReal_inv, Complex.norm_real, Real.norm_eq_abs,
      norm_neg, Complex.norm_I, mul_one, sq_abs]
  rw [← hsum_eq]
  refine (tendsto_cesaro_expPoly_norm_sq Γ c ξ).congr fun A ↦ ?_
  congr 1
  refine intervalIntegral.integral_congr fun a _ ↦ ?_
  congr 2
  rw [zeroResidual_apply]
  dsimp only [Γ]
  rw [Finset.sum_image hinj]
  symm
  refine Finset.sum_congr rfl fun ρ hρ ↦ ?_
  rw [hc_eval ρ hρ, zeroSumTerm_of_re_eq_half (hre_all ρ hρ) (hS ρ hρ).2]

private lemma tendsto_finset_sum_inj_loc {ι α M : Type*} [AddCommMonoid M] [TopologicalSpace M]
    [ContinuousAdd M] {l : Filter α} (s : Finset ι) {f : ι → α → M} {b : ι → M}
    (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (b i))) :
    Tendsto (fun x ↦ ∑ i ∈ s, f i x) l (𝓝 (∑ i ∈ s, b i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

/-- Off-line `e^{2aδ}` Cesàro RMS blow-up and norm unboundedness for any finite zero-injection
set `S : Finset ℂ` with maximal real part `1 / 2 + δ` (`0 < δ`), accommodating conjugate pairs
and arbitrary maximal-`Re` ties. -/
theorem tendsto_offLine_cesaro_growth_zeroResidual (S : Finset ℂ) {δ : ℝ} (hδ : 0 < δ)
    (hmax : ∀ ρ ∈ S, ρ.re ≤ 1 / 2 + δ) (hre_att : ∃ ρ₁ ∈ S, ρ₁.re = 1 / 2 + δ)
    (ξ : ℝ) (hξ : ∀ ρ ∈ S, ρ ≠ (1 / 2 : ℝ) + (ξ : ℂ) * Complex.I) :
    (Tendsto (fun A : ℝ ↦ (1 / A) * ∫ a in (0 : ℝ)..A, ‖zeroResidual a S ξ‖ ^ 2)
      atTop atTop) ∧
    (Tendsto (fun A : ℝ ↦
      Real.log (Real.sqrt ((1 / A) * ∫ a in (0 : ℝ)..A, ‖zeroResidual a S ξ‖ ^ 2)) / A)
      atTop (𝓝 (2 * δ))) ∧
    (¬ BddAbove ((fun a : ℝ ↦ ‖zeroResidual a S ξ‖) '' Set.Ioi 0)) := by
  classical
  obtain ⟨ρ₁, hρ₁, hre₁⟩ := hre_att
  let σ_max : ℝ := 1 / 2 + δ
  let S_top : Finset ℂ := S.filter (fun ρ ↦ ρ.re = σ_max)
  have hS_top_ne : S_top.Nonempty := ⟨ρ₁, Finset.mem_filter.mpr ⟨hρ₁, hre₁⟩⟩
  have hinj_top : Set.InjOn Complex.im (S_top : Set ℂ) := fun ρ₁' h₁ ρ₂' h₂ him ↦
    Complex.ext ((Finset.mem_filter.mp h₁).2.trans (Finset.mem_filter.mp h₂).2.symm) him
  let Γ : Finset ℝ := S_top.image Complex.im
  have hΓ_ne : Γ.Nonempty := hS_top_ne.image Complex.im
  let c : ℝ → ℂ := fun γ ↦ ∑ ρ ∈ S_top, if ρ.im = γ then
    (ρ - ((1 / 2 : ℝ) + (ξ : ℂ) * Complex.I))⁻¹ else 0
  have hc_eval : ∀ ρ ∈ S_top, c ρ.im = (ρ - ((1 / 2 : ℝ) + (ξ : ℂ) * Complex.I))⁻¹ := by
    intro ρ hρ
    dsimp only [c]
    rw [Finset.sum_eq_single ρ]
    · simp
    · intro ρ' hρ' hne
      rw [ite_eq_right_iff.mpr fun him ↦ absurd (hinj_top hρ' hρ him) hne]
    · intro hnot; exact absurd hρ hnot
  have hc_ne : ∀ γ ∈ Γ, c γ ≠ 0 := by
    intro γ hγ
    rcases Finset.mem_image.mp hγ with ⟨ρ, hρ, rfl⟩
    rw [hc_eval ρ hρ]
    exact inv_ne_zero (sub_ne_zero.mpr (hξ ρ (Finset.mem_filter.mp hρ).1))
  let f : ℝ → ℂ := fun a ↦ zeroResidual a S ξ
  have hf_cont : Continuous f := by
    have heq : f = fun a : ℝ ↦ ∑ ρ ∈ S,
        Complex.exp ((2 * a : ℂ) * (ρ - ((1 / 2 : ℝ) + (ξ : ℂ) * Complex.I))) /
          (ρ - ((1 / 2 : ℝ) + (ξ : ℂ) * Complex.I)) := by
      ext a
      dsimp only [f]
      rw [zeroResidual_apply]
      refine Finset.sum_congr rfl fun ρ _ ↦ ?_
      rw [zeroSumTerm_apply, Complex.cpow_def_of_ne_zero
        (Complex.ofReal_ne_zero.mpr (Real.exp_pos (2 * a)).ne'),
        ← Complex.ofReal_log (Real.exp_pos (2 * a)).le, Real.log_exp]
      push_cast; rfl
    rw [heq]
    fun_prop
  let C_hi : ℝ := ∑ ρ ∈ S, ‖ρ - ((1 / 2 : ℝ) + (ξ : ℂ) * Complex.I)‖⁻¹
  have hf_bound : ∀ a : ℝ, 0 ≤ a → ‖f a‖ ≤ C_hi * Real.exp (2 * a * δ) := by
    intro a ha
    dsimp only [f]
    rw [zeroResidual_apply, Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun ρ hρ ↦ ?_)
    rw [norm_zeroSumTerm_eq a (hξ ρ hρ), div_eq_inv_mul]
    have hexp : Real.exp (2 * a * (ρ.re - 1 / 2)) ≤ Real.exp (2 * a * δ) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith [hmax ρ hρ]) (by linarith))
    exact mul_le_mul_of_nonneg_left hexp (by positivity)
  have hterm_scale : ∀ (a : ℝ) (ρ : ℂ),
      ((Real.exp (-2 * a * δ) : ℝ) : ℂ) * zeroSumTerm a ρ ξ =
      (ρ - ((1 / 2 : ℝ) + (ξ : ℂ) * Complex.I))⁻¹ *
        Complex.exp ((2 * a : ℂ) * ((ρ.re - σ_max : ℝ) + ((ρ.im - ξ : ℝ) : ℂ) * Complex.I)) := by
    intro a ρ
    rw [zeroSumTerm_apply, Complex.cpow_def_of_ne_zero
      (Complex.ofReal_ne_zero.mpr (Real.exp_pos (2 * a)).ne'),
      ← Complex.ofReal_log (Real.exp_pos (2 * a)).le, Real.log_exp]
    have hexp_eq : ((Real.exp (-2 * a * δ) : ℝ) : ℂ) *
        Complex.exp (((2 * a : ℝ) : ℂ) * (ρ - ((1 / 2 : ℝ) + (ξ : ℂ) * Complex.I))) =
        Complex.exp ((2 * a : ℂ) * ((ρ.re - σ_max : ℝ) +
          ((ρ.im - ξ : ℝ) : ℂ) * Complex.I)) := by
      rw [Complex.ofReal_exp, ← Complex.exp_add]
      congr 1
      apply Complex.ext
      · simp [σ_max]; ring
      · simp
    rw [div_eq_mul_inv]
    calc ((Real.exp (-2 * a * δ) : ℝ) : ℂ) *
          (Complex.exp (((2 * a : ℝ) : ℂ) * (ρ - ((1 / 2 : ℝ) + (ξ : ℂ) * Complex.I))) *
            (ρ - ((1 / 2 : ℝ) + (ξ : ℂ) * Complex.I))⁻¹)
        = (ρ - ((1 / 2 : ℝ) + (ξ : ℂ) * Complex.I))⁻¹ *
            (((Real.exp (-2 * a * δ) : ℝ) : ℂ) *
              Complex.exp (((2 * a : ℝ) : ℂ) * (ρ - ((1 / 2 : ℝ) + (ξ : ℂ) * Complex.I)))) := by
          ring
      _ = _ := by rw [hexp_eq]
  have hf_err : Tendsto (fun a : ℝ ↦ ‖((Real.exp (-2 * a * δ) : ℝ) : ℂ) * f a -
      ∑ γ ∈ Γ, c γ * Complex.exp (((2 * (γ - ξ) * a : ℝ) : ℂ) * Complex.I)‖) atTop (𝓝 0) := by
    have hsum_split : ∀ a : ℝ, ((Real.exp (-2 * a * δ) : ℝ) : ℂ) * f a -
        ∑ γ ∈ Γ, c γ * Complex.exp (((2 * (γ - ξ) * a : ℝ) : ℂ) * Complex.I) =
        ∑ ρ ∈ S \ S_top, ((Real.exp (-2 * a * δ) : ℝ) : ℂ) * zeroSumTerm a ρ ξ := by
      intro a
      dsimp only [f]
      rw [zeroResidual_apply, Finset.mul_sum,
        ← Finset.sum_sdiff (s₁ := S_top) (s₂ := S) (Finset.filter_subset _ _)]
      have htop_eq : ∑ ρ ∈ S_top, ((Real.exp (-2 * a * δ) : ℝ) : ℂ) * zeroSumTerm a ρ ξ =
          ∑ γ ∈ Γ, c γ * Complex.exp (((2 * (γ - ξ) * a : ℝ) : ℂ) * Complex.I) := by
        dsimp only [Γ]
        rw [Finset.sum_image hinj_top]
        refine Finset.sum_congr rfl fun ρ hρ ↦ ?_
        rw [hc_eval ρ hρ, hterm_scale a ρ, (Finset.mem_filter.mp hρ).2, sub_self,
          Complex.ofReal_zero, zero_add]
        congr 2; push_cast; ring
      rw [htop_eq]; ring
    have htail_tend : Tendsto (fun a : ℝ ↦ ∑ ρ ∈ S \ S_top,
        ‖((Real.exp (-2 * a * δ) : ℝ) : ℂ) * zeroSumTerm a ρ ξ‖) atTop (𝓝 0) := by
      rw [show (0 : ℝ) = ∑ _ρ ∈ S \ S_top, (0 : ℝ) from by simp]
      refine tendsto_finset_sum_inj_loc (S \ S_top) fun ρ hρ ↦ ?_
      have hρS : ρ ∈ S := (Finset.mem_sdiff.mp hρ).1
      have hρ_not : ρ.re ≠ σ_max := fun heq ↦
        (Finset.mem_sdiff.mp hρ).2 (Finset.mem_filter.mpr ⟨hρS, heq⟩)
      have hε_pos : 0 < σ_max - ρ.re := lt_of_le_of_ne
        (by dsimp only [σ_max]; linarith [hmax ρ hρS]) (fun h0 ↦ hρ_not (by linarith))
      have hterm_norm : ∀ a : ℝ,
          ‖((Real.exp (-2 * a * δ) : ℝ) : ℂ) * zeroSumTerm a ρ ξ‖ =
            ‖ρ - ((1 / 2 : ℝ) + (ξ : ℂ) * Complex.I)‖⁻¹ *
              Real.exp (-(2 * (σ_max - ρ.re)) * a) := fun a ↦ by
        rw [hterm_scale a ρ, norm_mul, norm_inv, Complex.norm_exp]
        congr 2; simp; ring
      simp_rw [hterm_norm]
      have hzero : Tendsto (fun a : ℝ ↦ Real.exp (-(2 * (σ_max - ρ.re)) * a)) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp <|
          (tendsto_id.const_mul_atTop_of_neg (by linarith : -2 * (σ_max - ρ.re) < 0)).congr
            fun a ↦ by dsimp only [id_eq]; ring
      simpa using hzero.const_mul _
    refine squeeze_zero_norm' ?_ htail_tend
    filter_upwards with a
    rw [hsum_split a, Real.norm_of_nonneg (norm_nonneg _)]
    exact norm_sum_le _ _
  have hmain := tendsto_offLine_cesaro_growth hΓ_ne hc_ne hδ ξ hf_cont hf_bound hf_err
  exact ⟨hmain.1, hmain.2.1, hmain.2.2.1⟩

/-- Synthetic conjugate-pair off-line zero detection: adjoining a symmetric pair
`ρ₀ = 1/2 + δ + i γ₀` and `conj ρ₀ = 1/2 + δ - i γ₀` (`δ > 0`) to any finite on-line background
`S₀` yields Cesàro RMS exponential growth `log √(cesaro) / A → 2 * δ` as `A → ∞`, even when
pointwise destructive interference causes `Z_a(ξ)` to cross zero. -/
theorem tendsto_log_sqrt_cesaroMeanSq_conjPair_of_offLine (S₀ : Finset ℂ)
    (hS₀ : ∀ ρ ∈ S₀, ρ.re = 1 / 2) {δ : ℝ} (hδ : 0 < δ) (γ₀ ξ : ℝ)
    (hξ₀ : ∀ ρ ∈ S₀, ρ.im ≠ ξ) :
    let ρ₀ : ℂ := ((1 / 2 + δ : ℝ) : ℂ) + (γ₀ : ℂ) * Complex.I
    let S : Finset ℂ := insert ρ₀ (insert (starRingEnd ℂ ρ₀) S₀)
    (Tendsto (fun A : ℝ ↦ (1 / A) * ∫ a in (0 : ℝ)..A, ‖zeroResidual a S ξ‖ ^ 2)
      atTop atTop) ∧
    (Tendsto (fun A : ℝ ↦
      Real.log (Real.sqrt ((1 / A) * ∫ a in (0 : ℝ)..A, ‖zeroResidual a S ξ‖ ^ 2)) / A)
      atTop (𝓝 (2 * δ))) := by
  intro ρ₀ S
  have hre₀ : ρ₀.re = 1 / 2 + δ := by simp [ρ₀]
  have hre_conj : (starRingEnd ℂ ρ₀).re = 1 / 2 + δ := by simp [ρ₀]
  have hmax : ∀ ρ ∈ S, ρ.re ≤ 1 / 2 + δ := by
    intro ρ hρ
    rcases Finset.mem_insert.mp hρ with rfl | hρ'
    · exact hre₀.le
    · rcases Finset.mem_insert.mp hρ' with rfl | hρ₀
      · exact hre_conj.le
      · linarith [hS₀ ρ hρ₀]
  have hre_att : ∃ ρ₁ ∈ S, ρ₁.re = 1 / 2 + δ :=
    ⟨ρ₀, Finset.mem_insert_self _ _, hre₀⟩
  have hξ : ∀ ρ ∈ S, ρ ≠ (1 / 2 : ℝ) + (ξ : ℂ) * Complex.I := by
    intro ρ hρ
    rcases Finset.mem_insert.mp hρ with rfl | hρ'
    · exact ne_critical_of_re_eq_half_add hδ hre₀ ξ
    · rcases Finset.mem_insert.mp hρ' with rfl | hρ₀
      · exact ne_critical_of_re_eq_half_add hδ hre_conj ξ
      · intro heq
        exact hξ₀ ρ hρ₀ (by simpa using congrArg Complex.im heq)
  have hres := tendsto_offLine_cesaro_growth_zeroResidual S hδ hmax hre_att ξ hξ
  exact ⟨hres.1, hres.2.1⟩

private lemma exists_two_sided_offLine_bound {S : Finset ℂ} {ρ₀ : ℂ} (hρ₀ : ρ₀ ∈ S)
    {δ : ℝ} (hδ : 0 < δ) (hre₀ : ρ₀.re = 1 / 2 + δ)
    (hother : ∀ ρ ∈ S.erase ρ₀, ρ.re < 1 / 2 + δ) (ξ : ℝ)
    (hξ : ∀ ρ ∈ S, ρ ≠ (1 / 2 : ℝ) + (ξ : ℂ) * Complex.I) :
    ∀ᶠ a : ℝ in atTop,
      (2 * ‖ρ₀ - ((1 / 2 : ℝ) + (ξ : ℂ) * Complex.I)‖)⁻¹ * Real.exp (2 * a * δ) ≤
        ‖zeroResidual a S ξ‖ ∧
      ‖zeroResidual a S ξ‖ ≤
        (2 / ‖ρ₀ - ((1 / 2 : ℝ) + (ξ : ℂ) * Complex.I)‖) * Real.exp (2 * a * δ) := by
  have hne₀ := hξ ρ₀ hρ₀
  set d₀ : ℝ := ‖ρ₀ - ((1 / 2 : ℝ) + (ξ : ℂ) * Complex.I)‖
  have hd₀ : 0 < d₀ := norm_pos_iff.mpr (sub_ne_zero.mpr hne₀)
  let δ₁ : ℝ := if hne : (S.erase ρ₀).Nonempty then
    ((S.erase ρ₀).image (fun ρ : ℂ ↦ ρ.re - 1 / 2)).max' (hne.image _) else 0
  have hδ₁_lt : δ₁ < δ := by
    dsimp only [δ₁]
    split_ifs with hne
    · obtain ⟨ρ, hρ, hmax⟩ := Finset.mem_image.mp
        (Finset.max'_mem ((S.erase ρ₀).image (fun ρ : ℂ ↦ ρ.re - 1 / 2)) (hne.image _))
      rw [← hmax]; linarith [hother ρ hρ]
    · exact hδ
  have hδ₁_le : ∀ ρ ∈ S.erase ρ₀, ρ.re - 1 / 2 ≤ δ₁ := fun ρ hρ ↦ by
    by_cases hne : (S.erase ρ₀).Nonempty
    · have hmem : ρ.re - 1 / 2 ∈ (S.erase ρ₀).image (fun ρ : ℂ ↦ ρ.re - 1 / 2) :=
        Finset.mem_image_of_mem _ hρ
      have hle := Finset.le_max' ((S.erase ρ₀).image (fun ρ : ℂ ↦ ρ.re - 1 / 2)) _ hmem
      simpa [δ₁, hne] using hle
    · exact False.elim (hne ⟨ρ, hρ⟩)
  set C_rest : ℝ := ∑ ρ ∈ S.erase ρ₀, ‖ρ - ((1 / 2 : ℝ) + (ξ : ℂ) * Complex.I)‖⁻¹
  have hC_rest : 0 ≤ C_rest := Finset.sum_nonneg fun ρ _ ↦ by positivity
  have hrest_le : ∀ a : ℝ, 0 ≤ a →
      ∑ ρ ∈ S.erase ρ₀, ‖zeroSumTerm a ρ ξ‖ ≤ C_rest * Real.exp (2 * a * δ₁) := by
    intro a ha
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun ρ hρ ↦ ?_
    rw [norm_zeroSumTerm_eq a (hξ ρ (Finset.mem_of_mem_erase hρ)), div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hδ₁_le ρ hρ) (by linarith)))
      (by positivity)
  have htend_small : Tendsto (fun a : ℝ ↦ C_rest * Real.exp (-2 * a * (δ - δ₁))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun a : ℝ ↦ -2 * a * (δ - δ₁)) atTop atBot :=
      (tendsto_id.const_mul_atTop_of_neg (by linarith : -2 * (δ - δ₁) < 0)).congr
        fun a ↦ by dsimp only [id_eq]; ring
    simpa only [mul_zero, Function.comp_apply] using
      (Real.tendsto_exp_atBot.comp h1).const_mul C_rest
  filter_upwards [eventually_ge_atTop (0 : ℝ),
    htend_small.eventually (eventually_le_nhds (by positivity : (0 : ℝ) < (2 * d₀)⁻¹))]
    with a ha hsmall
  have hexp_split : Real.exp (2 * a * δ₁) =
      Real.exp (2 * a * δ) * Real.exp (-2 * a * (δ - δ₁)) := by
    rw [← Real.exp_add]; congr 1; ring
  have hrest_bound : ∑ ρ ∈ S.erase ρ₀, ‖zeroSumTerm a ρ ξ‖ ≤
      (2 * d₀)⁻¹ * Real.exp (2 * a * δ) := by
    calc ∑ ρ ∈ S.erase ρ₀, ‖zeroSumTerm a ρ ξ‖
        ≤ C_rest * Real.exp (2 * a * δ₁) := hrest_le a ha
      _ = (C_rest * Real.exp (-2 * a * (δ - δ₁))) * Real.exp (2 * a * δ) := by
          rw [hexp_split]; ring
      _ ≤ (2 * d₀)⁻¹ * Real.exp (2 * a * δ) :=
          mul_le_mul_of_nonneg_right hsmall (Real.exp_pos _).le
  have hlead : ‖zeroSumTerm a ρ₀ ξ‖ = d₀⁻¹ * Real.exp (2 * a * δ) := by
    rw [norm_zeroSumTerm_eq a hne₀, hre₀, add_sub_cancel_left, div_eq_inv_mul]
  have hres_split : zeroResidual a S ξ =
      zeroSumTerm a ρ₀ ξ + ∑ ρ ∈ S.erase ρ₀, zeroSumTerm a ρ ξ := by
    rw [zeroResidual_apply, Finset.add_sum_erase S (fun ρ ↦ zeroSumTerm a ρ ξ) hρ₀]
  have htri_lo : ‖zeroSumTerm a ρ₀ ξ‖ - ∑ ρ ∈ S.erase ρ₀, ‖zeroSumTerm a ρ ξ‖ ≤
      ‖zeroResidual a S ξ‖ := by
    rw [hres_split]
    have h1 := norm_sub_norm_le (zeroSumTerm a ρ₀ ξ) (-∑ ρ ∈ S.erase ρ₀, zeroSumTerm a ρ ξ)
    rw [norm_neg, sub_neg_eq_add] at h1
    exact (sub_le_sub_left (norm_sum_le (S.erase ρ₀) (fun ρ ↦ zeroSumTerm a ρ ξ)) _).trans h1
  have htri_hi : ‖zeroResidual a S ξ‖ ≤
      ‖zeroSumTerm a ρ₀ ξ‖ + ∑ ρ ∈ S.erase ρ₀, ‖zeroSumTerm a ρ ξ‖ := by
    rw [hres_split]
    have h1 := norm_add_le (zeroSumTerm a ρ₀ ξ) (∑ ρ ∈ S.erase ρ₀, zeroSumTerm a ρ ξ)
    have h2 := norm_sum_le (S.erase ρ₀) (fun ρ ↦ zeroSumTerm a ρ ξ)
    linarith
  constructor
  · calc (2 * d₀)⁻¹ * Real.exp (2 * a * δ)
        = d₀⁻¹ * Real.exp (2 * a * δ) - (2 * d₀)⁻¹ * Real.exp (2 * a * δ) := by ring
      _ ≤ ‖zeroResidual a S ξ‖ := by linarith
  · have hle : d₀⁻¹ + (2 * d₀)⁻¹ ≤ 2 / d₀ := by
      have : (2 / d₀) - (d₀⁻¹ + (2 * d₀)⁻¹) = (2 * d₀)⁻¹ := by ring
      linarith [inv_pos.mpr (by positivity : 0 < 2 * d₀)]
    calc ‖zeroResidual a S ξ‖
        ≤ d₀⁻¹ * Real.exp (2 * a * δ) + (2 * d₀)⁻¹ * Real.exp (2 * a * δ) := by linarith
      _ = (d₀⁻¹ + (2 * d₀)⁻¹) * Real.exp (2 * a * δ) := by ring
      _ ≤ (2 / d₀) * Real.exp (2 * a * δ) :=
          mul_le_mul_of_nonneg_right hle (Real.exp_pos _).le

/-- Single-dominant off-line zero exponential lower bound on a finite set `S`:
if `ρ₀ ∈ S` has `Re ρ₀ = 1/2 + δ` with `0 < δ` and every `ρ ∈ S.erase ρ₀` has `Re ρ < 1/2 + δ`,
then eventually `(2 * ‖ρ₀ - (1/2 + iξ)‖)⁻¹ * exp(2aδ) ≤ ‖zeroResidual a S ξ‖`. -/
theorem norm_zeroResidual_ge_of_offLine {S : Finset ℂ} {ρ₀ : ℂ} (hρ₀ : ρ₀ ∈ S)
    {δ : ℝ} (hδ : 0 < δ) (hre₀ : ρ₀.re = 1 / 2 + δ)
    (hother : ∀ ρ ∈ S.erase ρ₀, ρ.re < 1 / 2 + δ) (ξ : ℝ)
    (hξ : ∀ ρ ∈ S, ρ ≠ (1 / 2 : ℝ) + (ξ : ℂ) * Complex.I) :
    ∀ᶠ a : ℝ in atTop,
      (2 * ‖ρ₀ - ((1 / 2 : ℝ) + (ξ : ℂ) * Complex.I)‖)⁻¹ * Real.exp (2 * a * δ) ≤
        ‖zeroResidual a S ξ‖ :=
  (exists_two_sided_offLine_bound hρ₀ hδ hre₀ hother ξ hξ).mono fun _ h ↦ h.1

/-- Single-dominant off-line zero pointwise logarithmic growth rate:
`Real.log ‖zeroResidual a S ξ‖ / a → 2 * δ` as `a → ∞`. -/
theorem tendsto_log_norm_zeroResidual_div_of_offLine {S : Finset ℂ} {ρ₀ : ℂ} (hρ₀ : ρ₀ ∈ S)
    {δ : ℝ} (hδ : 0 < δ) (hre₀ : ρ₀.re = 1 / 2 + δ)
    (hother : ∀ ρ ∈ S.erase ρ₀, ρ.re < 1 / 2 + δ) (ξ : ℝ)
    (hξ : ∀ ρ ∈ S, ρ ≠ (1 / 2 : ℝ) + (ξ : ℂ) * Complex.I) :
    Tendsto (fun a : ℝ ↦ Real.log ‖zeroResidual a S ξ‖ / a) atTop (𝓝 (2 * δ)) := by
  set d₀ : ℝ := ‖ρ₀ - ((1 / 2 : ℝ) + (ξ : ℂ) * Complex.I)‖
  have hd₀ : 0 < d₀ := norm_pos_iff.mpr (sub_ne_zero.mpr (hξ ρ₀ hρ₀))
  have hlo : Tendsto (fun a : ℝ ↦ Real.log ((2 * d₀)⁻¹) / a + 2 * δ) atTop (𝓝 (2 * δ)) := by
    simpa using (tendsto_const_nhds.div_atTop tendsto_id).add_const (2 * δ)
  have hhi : Tendsto (fun a : ℝ ↦ Real.log (2 / d₀) / a + 2 * δ) atTop (𝓝 (2 * δ)) := by
    simpa using (tendsto_const_nhds.div_atTop tendsto_id).add_const (2 * δ)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ),
      exists_two_sided_offLine_bound hρ₀ hδ hre₀ hother ξ hξ] with a ha hbound
    have hlog : Real.log ((2 * d₀)⁻¹) + 2 * a * δ ≤ Real.log ‖zeroResidual a S ξ‖ := by
      have h1 := Real.log_le_log (by positivity) hbound.1
      rw [Real.log_mul (inv_ne_zero (mul_ne_zero two_ne_zero hd₀.ne')) (Real.exp_pos _).ne',
        Real.log_exp] at h1
      exact h1
    have hdiv : (Real.log ((2 * d₀)⁻¹) + 2 * a * δ) / a ≤ Real.log ‖zeroResidual a S ξ‖ / a :=
      div_le_div_of_nonneg_right hlog ha.le
    rw [add_div, mul_assoc 2 a δ, mul_div_assoc, mul_div_cancel_left₀ δ ha.ne'] at hdiv
    exact hdiv
  · filter_upwards [eventually_gt_atTop (0 : ℝ),
      exists_two_sided_offLine_bound hρ₀ hδ hre₀ hother ξ hξ] with a ha hbound
    have hlog : Real.log ‖zeroResidual a S ξ‖ ≤ Real.log (2 / d₀) + 2 * a * δ := by
      have h1 := Real.log_le_log (lt_of_lt_of_le (by positivity) hbound.1) hbound.2
      rw [Real.log_mul (div_ne_zero two_ne_zero hd₀.ne') (Real.exp_pos _).ne',
        Real.log_exp] at h1
      exact h1
    have hdiv : Real.log ‖zeroResidual a S ξ‖ / a ≤ (Real.log (2 / d₀) + 2 * a * δ) / a :=
      div_le_div_of_nonneg_right hlog ha.le
    rw [add_div, mul_assoc 2 a δ, mul_div_assoc, mul_div_cancel_left₀ δ ha.ne'] at hdiv
    exact hdiv

/-- Single-dominant off-line zero norm blow-up: `‖zeroResidual a S ξ‖ → ∞` as `a → ∞`. -/
theorem tendsto_norm_zeroResidual_atTop_of_offLine {S : Finset ℂ} {ρ₀ : ℂ} (hρ₀ : ρ₀ ∈ S)
    {δ : ℝ} (hδ : 0 < δ) (hre₀ : ρ₀.re = 1 / 2 + δ)
    (hother : ∀ ρ ∈ S.erase ρ₀, ρ.re < 1 / 2 + δ) (ξ : ℝ)
    (hξ : ∀ ρ ∈ S, ρ ≠ (1 / 2 : ℝ) + (ξ : ℂ) * Complex.I) :
    Tendsto (fun a : ℝ ↦ ‖zeroResidual a S ξ‖) atTop atTop := by
  set d₀ : ℝ := ‖ρ₀ - ((1 / 2 : ℝ) + (ξ : ℂ) * Complex.I)‖
  have hd₀ : 0 < d₀ := norm_pos_iff.mpr (sub_ne_zero.mpr (hξ ρ₀ hρ₀))
  have h1 : Tendsto (fun a : ℝ ↦ 2 * a * δ) atTop atTop :=
    (tendsto_id.const_mul_atTop (by linarith : 0 < 2 * δ)).congr fun a ↦ by
      dsimp only [id_eq]; ring
  exact tendsto_atTop_mono' atTop (norm_zeroResidual_ge_of_offLine hρ₀ hδ hre₀ hother ξ hξ)
    ((Real.tendsto_exp_atTop.comp h1).const_mul_atTop (by positivity))

/-- Joint-hypothesis non-vacuity check for `tendsto_log_sqrt_cesaroMeanSq_conjPair_of_offLine`
with on-line background `1/2 + 14i` and injected conjugate pair `1/2 + 1/10 ± 10i` at `ξ = 0`. -/
theorem exists_conjPair_offLine_injection_witness :
    let S₀ : Finset ℂ := {((1 / 2 : ℝ) : ℂ) + (14 : ℂ) * Complex.I}
    let ρ₀ : ℂ := ((1 / 2 + 1 / 10 : ℝ) : ℂ) + (10 : ℂ) * Complex.I
    let S : Finset ℂ := insert ρ₀ (insert (starRingEnd ℂ ρ₀) S₀)
    Tendsto (fun A : ℝ ↦
      Real.log (Real.sqrt ((1 / A) * ∫ a in (0 : ℝ)..A, ‖zeroResidual a S 0‖ ^ 2)) / A)
      atTop (𝓝 (2 * (1 / 10 : ℝ))) := by
  let S₀ : Finset ℂ := {((1 / 2 : ℝ) : ℂ) + (14 : ℂ) * Complex.I}
  have hS₀ : ∀ ρ ∈ S₀, ρ.re = 1 / 2 := fun ρ hρ ↦ by
    rw [Finset.mem_singleton.mp hρ]
    simp
  have hξ₀ : ∀ ρ ∈ S₀, ρ.im ≠ (0 : ℝ) := fun ρ hρ ↦ by
    rw [Finset.mem_singleton.mp hρ]
    simp
  exact (tendsto_log_sqrt_cesaroMeanSq_conjPair_of_offLine S₀ hS₀
    (by norm_num : (0 : ℝ) < 1 / 10) 10 0 hξ₀).2

end WeilInjectedModels
end Papers.arxiv_2607_24830
