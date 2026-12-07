module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chenjie Zhong, Zhipeng Li, Shangzhi Xu,
   Xiaohu Li, Luodan Zhang, Jianjun Yuan, "A Globally Convergent Variational Framework for Mode
   Number Detection via Spectral Cutting Curves", arXiv:2601.01343 (v3),
   https://arxiv.org/abs/2601.01343. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_01343.BoundaryValueProblem

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Sobolev.W1p.Interval.Trace
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Inhomogeneous Green BVP Solver, Regularity, and Weak–Classical Equivalence

Constructs the inhomogeneous Green boundary-value solution for the fourth-order Euler–Poisson ODE
`(2 α g'')'' = rhs` with clamped data `bc`, establishes `C⁴([a, b])` regularity when `α ∈ C²`,
and bridges classical divergence-form solutions with `VariationalBaseline.clampedQuadraticMin`:

- `solveEulerPoissonClassical`: proves invertibility (`IsUnit`) of the `2 × 2` fundamental-moment
  matrix directly from Theorem 1 (`homog_eulerPoisson_eq_zero`) and constructs the unique
  classical solution for continuous `α > 0` and continuous `rhs`.
- `IsDivergenceEulerPoissonOn.contDiffOn_four`: upgrades divergence-form solutions to `C⁴([a, b])`
  and `eulerPoissonLHS α g = rhs` on `(a, b)` whenever `α ∈ C²([a, b])`.
- `weak_euler_of_classical_eulerPoisson` and `VariationalBaseline.clampedQuadraticMin_eq_classical`:
  twice-iterated Sobolev integration by parts identifies `clampedQuadraticMin ℓ` with the unique
  classical BVP solution whenever `α > 0` and `ℓ` admit continuous representatives on `[a, b]`.

## Main declarations

* `Papers.arxiv_2601_01343.solveEulerPoissonClassical`: explicit Green BVP solver.
* `Papers.arxiv_2601_01343.IsDivergenceEulerPoissonOn.contDiffOn_four`: `C⁴` regularity upgrade.
* `Papers.arxiv_2601_01343.weak_euler_of_classical_eulerPoisson`,
  `Papers.arxiv_2601_01343.VariationalBaseline.clampedQuadraticMin_eq_classical`: weak–classical
  equivalence.

## Source correspondence

* `main.tex` (`arXiv:2601.01343v3`):
  * Eqs. `(\ref{EP})`–`(\ref{con})` (lines 174–200) and Theorem 1 (`\label{exist_unique}`, lines
    254–274): `solveEulerPoissonClassical`, `VariationalBaseline.clampedQuadraticMin_eq_classical`.

## Formalization Notes

None beyond the divergence-form formulation (`α ∈ C([a, b])`) noted in `BoundaryValueProblem`.
-/

@[expose] public section

noncomputable section

open Filter Matrix MeasureTheory Set intervalIntegral
open scoped ContDiff Interval RealInnerProductSpace Topology

namespace Papers.arxiv_2601_01343

section GreenSolver

/-- Explicit inhomogeneous Green boundary-value solver for `(2 α g'')'' = rhs` on `[a, b]` with
continuous `α > 0`, continuous `rhs`, and arbitrary clamped boundary data `bc`. -/
theorem solveEulerPoissonClassical {a b : ℝ} (hab : a < b) {α rhs : ℝ → ℝ}
    (hα_cont : ContinuousOn α (Icc a b)) (hα_pos : ∀ x ∈ Icc a b, 0 < α x)
    (hrhs_cont : ContinuousOn rhs (Icc a b)) (bc : (ℝ × ℝ) × (ℝ × ℝ)) :
    ∃ g g1 g2 q1 : ℝ → ℝ,
      Continuous g ∧ Continuous g1 ∧ Continuous g2 ∧ Continuous q1 ∧
        IsDivergenceEulerPoissonOn a b α rhs bc g g1 g2 q1 := by
  let p : ℝ → ℝ := fun t ↦ (projIcc a b hab.le t : ℝ)
  have hp_cont : Continuous p := continuous_subtype_val.comp continuous_projIcc
  have hp_mem : ∀ t : ℝ, p t ∈ Icc a b := fun t ↦ (projIcc a b hab.le t).2
  have hp_eq : ∀ {t : ℝ}, t ∈ Icc a b → p t = t :=
    fun ht ↦ congrArg Subtype.val (projIcc_of_mem hab.le ht)
  let α_ext : ℝ → ℝ := fun t ↦ α (p t)
  let rhs_ext : ℝ → ℝ := fun t ↦ rhs (p t)
  have hα_ext_cont : Continuous α_ext := hα_cont.comp_continuous hp_cont hp_mem
  have hrhs_ext_cont : Continuous rhs_ext := hrhs_cont.comp_continuous hp_cont hp_mem
  have hα_ext_pos : ∀ t : ℝ, 0 < α_ext t := fun t ↦ hα_pos (p t) (hp_mem t)
  let R₁ : ℝ → ℝ := fun x ↦ ∫ t in a..x, rhs_ext t
  have hR₁_deriv : ∀ x : ℝ, HasDerivAt R₁ (rhs_ext x) x := fun x ↦
    intervalIntegral.integral_hasDerivAt_right (hrhs_ext_cont.intervalIntegrable a x)
      (hrhs_ext_cont.stronglyMeasurableAtFilter volume (𝓝 x)) hrhs_ext_cont.continuousAt
  have hR₁_cont : Continuous R₁ :=
    intervalIntegral.continuous_primitive (fun x y ↦ hrhs_ext_cont.intervalIntegrable x y) a
  let R₂ : ℝ → ℝ := fun x ↦ ∫ t in a..x, R₁ t
  have hR₂_deriv : ∀ x : ℝ, HasDerivAt R₂ (R₁ x) x := fun x ↦
    intervalIntegral.integral_hasDerivAt_right (hR₁_cont.intervalIntegrable a x)
      (hR₁_cont.stronglyMeasurableAtFilter volume (𝓝 x)) hR₁_cont.continuousAt
  have hR₂_cont : Continuous R₂ :=
    intervalIntegral.continuous_primitive (fun x y ↦ hR₁_cont.intervalIntegrable x y) a
  let φ₀ : ℝ → ℝ := fun t ↦ (2 * α_ext t)⁻¹
  let φ₁ : ℝ → ℝ := fun t ↦ (t - a) / (2 * α_ext t)
  let φR : ℝ → ℝ := fun t ↦ R₂ t / (2 * α_ext t)
  have hden_ne : ∀ t : ℝ, 2 * α_ext t ≠ 0 := fun t ↦ (mul_pos two_pos (hα_ext_pos t)).ne'
  have hφ₀_cont : Continuous φ₀ := (continuous_const.mul hα_ext_cont).inv₀ hden_ne
  have hφ₁_cont : Continuous φ₁ :=
    (continuous_id.sub continuous_const).div (continuous_const.mul hα_ext_cont) hden_ne
  have hφR_cont : Continuous φR :=
    hR₂_cont.div (continuous_const.mul hα_ext_cont) hden_ne
  let I₀ : ℝ → ℝ := fun x ↦ ∫ t in a..x, φ₀ t
  let I₁ : ℝ → ℝ := fun x ↦ ∫ t in a..x, φ₁ t
  let IR : ℝ → ℝ := fun x ↦ ∫ t in a..x, φR t
  have hI₀_deriv : ∀ x : ℝ, HasDerivAt I₀ (φ₀ x) x := fun x ↦
    intervalIntegral.integral_hasDerivAt_right (hφ₀_cont.intervalIntegrable a x)
      (hφ₀_cont.stronglyMeasurableAtFilter volume (𝓝 x)) hφ₀_cont.continuousAt
  have hI₁_deriv : ∀ x : ℝ, HasDerivAt I₁ (φ₁ x) x := fun x ↦
    intervalIntegral.integral_hasDerivAt_right (hφ₁_cont.intervalIntegrable a x)
      (hφ₁_cont.stronglyMeasurableAtFilter volume (𝓝 x)) hφ₁_cont.continuousAt
  have hIR_deriv : ∀ x : ℝ, HasDerivAt IR (φR x) x := fun x ↦
    intervalIntegral.integral_hasDerivAt_right (hφR_cont.intervalIntegrable a x)
      (hφR_cont.stronglyMeasurableAtFilter volume (𝓝 x)) hφR_cont.continuousAt
  have hI₀_cont : Continuous I₀ :=
    intervalIntegral.continuous_primitive (fun x y ↦ hφ₀_cont.intervalIntegrable x y) a
  have hI₁_cont : Continuous I₁ :=
    intervalIntegral.continuous_primitive (fun x y ↦ hφ₁_cont.intervalIntegrable x y) a
  have hIR_cont : Continuous IR :=
    intervalIntegral.continuous_primitive (fun x y ↦ hφR_cont.intervalIntegrable x y) a
  let J₀ : ℝ → ℝ := fun x ↦ ∫ s in a..x, I₀ s
  let J₁ : ℝ → ℝ := fun x ↦ ∫ s in a..x, I₁ s
  let JR : ℝ → ℝ := fun x ↦ ∫ s in a..x, IR s
  have hJ₀_deriv : ∀ x : ℝ, HasDerivAt J₀ (I₀ x) x := fun x ↦
    intervalIntegral.integral_hasDerivAt_right (hI₀_cont.intervalIntegrable a x)
      (hI₀_cont.stronglyMeasurableAtFilter volume (𝓝 x)) hI₀_cont.continuousAt
  have hJ₁_deriv : ∀ x : ℝ, HasDerivAt J₁ (I₁ x) x := fun x ↦
    intervalIntegral.integral_hasDerivAt_right (hI₁_cont.intervalIntegrable a x)
      (hI₁_cont.stronglyMeasurableAtFilter volume (𝓝 x)) hI₁_cont.continuousAt
  have hJR_deriv : ∀ x : ℝ, HasDerivAt JR (IR x) x := fun x ↦
    intervalIntegral.integral_hasDerivAt_right (hIR_cont.intervalIntegrable a x)
      (hIR_cont.stronglyMeasurableAtFilter volume (𝓝 x)) hIR_cont.continuousAt
  have hJ₀_cont : Continuous J₀ :=
    intervalIntegral.continuous_primitive (fun x y ↦ hI₀_cont.intervalIntegrable x y) a
  have hJ₁_cont : Continuous J₁ :=
    intervalIntegral.continuous_primitive (fun x y ↦ hI₁_cont.intervalIntegrable x y) a
  have hJR_cont : Continuous JR :=
    intervalIntegral.continuous_primitive (fun x y ↦ hIR_cont.intervalIntegrable x y) a
  let M : Matrix (Fin 2) (Fin 2) ℝ := !![J₀ b, J₁ b; I₀ b, I₁ b]
  have hM_unit : IsUnit M := by
    rw [← Matrix.mulVec_injective_iff_isUnit]
    suffices hker : ∀ d : Fin 2 → ℝ, M *ᵥ d = 0 → d = 0 from
      fun d₁ d₂ h ↦ sub_eq_zero.1 (hker (d₁ - d₂) (by rw [Matrix.mulVec_sub, h, sub_self]))
    intro d hd
    let h : ℝ → ℝ := fun x ↦ d 0 * J₀ x + d 1 * J₁ x
    let h₁ : ℝ → ℝ := fun x ↦ d 0 * I₀ x + d 1 * I₁ x
    let h₂ : ℝ → ℝ := fun x ↦ d 0 * φ₀ x + d 1 * φ₁ x
    let q₁ : ℝ → ℝ := fun _ ↦ d 1
    have hMb0 : d 0 * J₀ b + d 1 * J₁ b = 0 := by
      have h0 := congrArg (fun v ↦ v 0) hd
      simpa [M, mulVec, dotProduct, Fin.sum_univ_two, mul_comm] using h0
    have hMb1 : d 0 * I₀ b + d 1 * I₁ b = 0 := by
      have h1 := congrArg (fun v ↦ v 1) hd
      simpa [M, mulVec, dotProduct, Fin.sum_univ_two, mul_comm] using h1
    have hsol0 : IsDivergenceEulerPoissonOn a b α 0 ((0, 0), (0, 0)) h h₁ h₂ q₁ := by
      refine
        { hg0 := fun x _ ↦
            (((hJ₀_deriv x).const_mul (d 0)).add ((hJ₁_deriv x).const_mul (d 1))).hasDerivWithinAt
          hg1 := fun x _ ↦
            (((hI₀_deriv x).const_mul (d 0)).add ((hI₁_deriv x).const_mul (d 1))).hasDerivWithinAt
          hq0 := fun x hx ↦ ?_
          hq1 := fun x _ ↦ (hasDerivWithinAt_const x (Icc a b) (d 1))
          hga := by simp [h, J₀, J₁]
          hgb := hMb0
          hg1a := by simp [h₁, I₀, I₁]
          hg1b := hMb1 }
      have hlin : HasDerivWithinAt (fun t : ℝ ↦ d 0 + d 1 * (t - a)) (d 1) (Icc a b) x := by
        have hd_aff : HasDerivAt (fun t : ℝ ↦ d 0 + d 1 * (t - a)) (d 1) x :=
          ((((hasDerivAt_id x).sub_const a).const_mul (d 1)).const_add (d 0)).congr_deriv
            (by ring)
        exact hd_aff.hasDerivWithinAt
      refine hlin.congr (fun t ht ↦ ?_) ?_
      · have hαt : α t ≠ 0 := (hα_pos t ht).ne'
        dsimp only [h₂, φ₀, φ₁, α_ext]
        rw [hp_eq ht]
        field_simp [hαt]
      · have hαx : α x ≠ 0 := (hα_pos x hx).ne'
        dsimp only [h₂, φ₀, φ₁, α_ext]
        rw [hp_eq hx]
        field_simp [hαx]
    have hzero := homog_eulerPoisson_eq_zero hab hα_cont hα_pos hsol0
    have h₂a := (hzero a (left_mem_Icc.2 hab.le)).2.2
    have h₂b := (hzero b (right_mem_Icc.2 hab.le)).2.2
    have hd0 : d 0 = 0 := by
      dsimp only [h₂, φ₀, φ₁] at h₂a
      rw [sub_self, zero_div, mul_zero, add_zero] at h₂a
      exact (mul_eq_zero.1 h₂a).resolve_right (inv_ne_zero (hden_ne a))
    have hd1 : d 1 = 0 := by
      dsimp only [h₂, φ₀, φ₁] at h₂b
      rw [hd0, zero_mul, zero_add] at h₂b
      have hne : (b - a) / (2 * α_ext b) ≠ 0 := div_ne_zero (sub_pos.2 hab).ne' (hden_ne b)
      exact (mul_eq_zero.1 h₂b).resolve_right hne
    ext i
    fin_cases i <;> assumption
  let target : Fin 2 → ℝ :=
    ![bc.1.2 - bc.1.1 - bc.2.1 * (b - a) - JR b, bc.2.2 - bc.2.1 - IR b]
  let c : Fin 2 → ℝ := M⁻¹ *ᵥ target
  have hMc : M *ᵥ c = target := by
    have hdet : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).1 hM_unit
    dsimp only [c]
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M hdet, one_mulVec]
  let g : ℝ → ℝ := fun x ↦ bc.1.1 + bc.2.1 * (x - a) + c 0 * J₀ x + c 1 * J₁ x + JR x
  let g1 : ℝ → ℝ := fun x ↦ bc.2.1 + c 0 * I₀ x + c 1 * I₁ x + IR x
  let g2 : ℝ → ℝ := fun x ↦ c 0 * φ₀ x + c 1 * φ₁ x + φR x
  let q1 : ℝ → ℝ := fun x ↦ c 1 + R₁ x
  refine ⟨g, g1, g2, q1, ?_, ?_, ?_, ?_, ?_⟩
  · exact (((continuous_const.add (continuous_const.mul (continuous_id.sub continuous_const))).add
      (continuous_const.mul hJ₀_cont)).add (continuous_const.mul hJ₁_cont)).add hJR_cont
  · exact ((continuous_const.add (continuous_const.mul hI₀_cont)).add
      (continuous_const.mul hI₁_cont)).add hIR_cont
  · exact ((continuous_const.mul hφ₀_cont).add (continuous_const.mul hφ₁_cont)).add hφR_cont
  · exact continuous_const.add hR₁_cont
  · refine
      { hg0 := fun x _ ↦ ?_
        hg1 := fun x _ ↦ ?_
        hq0 := fun x hx ↦ ?_
        hq1 := fun x hx ↦ ?_
        hga := by simp [g, J₀, J₁, JR]
        hgb := ?_
        hg1a := by simp [g1, I₀, I₁, IR]
        hg1b := ?_ }
    · have hda : HasDerivAt (fun t ↦ bc.1.1 + bc.2.1 * (t - a)) bc.2.1 x :=
        ((((hasDerivAt_id x).sub_const a).const_mul bc.2.1).const_add bc.1.1).congr_deriv
          (by ring)
      exact (((hda.add ((hJ₀_deriv x).const_mul (c 0))).add
        ((hJ₁_deriv x).const_mul (c 1))).add (hJR_deriv x)).hasDerivWithinAt
    · have hd := ((((hasDerivAt_const x bc.2.1).add ((hI₀_deriv x).const_mul (c 0))).add
        ((hI₁_deriv x).const_mul (c 1))).add (hIR_deriv x)).hasDerivWithinAt (s := Icc a b)
      refine hd.congr_deriv ?_
      dsimp only [g2]
      ring
    · have haff : HasDerivAt (fun t : ℝ ↦ c 0 + c 1 * (t - a) + R₂ t) (q1 x) x := by
        have hd0 : HasDerivAt (fun t : ℝ ↦ c 0 + c 1 * (t - a)) (c 1) x :=
          ((((hasDerivAt_id x).sub_const a).const_mul (c 1)).const_add (c 0)).congr_deriv
            (by ring)
        exact hd0.add (hR₂_deriv x)
      refine haff.hasDerivWithinAt.congr (fun t ht ↦ ?_) ?_
      · have hαt : α t ≠ 0 := (hα_pos t ht).ne'
        dsimp only [g2, φ₀, φ₁, φR, α_ext]
        rw [hp_eq ht]
        field_simp [hαt]
      · have hαx : α x ≠ 0 := (hα_pos x hx).ne'
        dsimp only [g2, φ₀, φ₁, φR, α_ext]
        rw [hp_eq hx]
        field_simp [hαx]
    · have hdx := ((hR₁_deriv x).const_add (c 1)).hasDerivWithinAt (s := Icc a b)
      exact hdx.congr_deriv (by dsimp only [rhs_ext]; rw [hp_eq hx])
    · have h0 := congrArg (fun v ↦ v 0) hMc
      simp only [M, target, mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one] at h0
      dsimp only [g]
      linarith
    · have h1 := congrArg (fun v ↦ v 1) hMc
      simp only [M, target, mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one] at h1
      dsimp only [g1]
      linarith

/-- If `α ∈ C²([a, b])` is strictly positive and `rhs ∈ C([a, b])`, every divergence-form
solution `IsDivergenceEulerPoissonOn` is classically `C⁴([a, b])` and satisfies
`eulerPoissonLHS α g = rhs` on `(a, b)`. -/
theorem IsDivergenceEulerPoissonOn.contDiffOn_four {a b : ℝ} (hab : a < b) {α rhs : ℝ → ℝ}
    (hα : ContDiffOn ℝ 2 α (Icc a b)) (hα_pos : ∀ x ∈ Icc a b, 0 < α x)
    (hrhs : ContinuousOn rhs (Icc a b)) {bc : (ℝ × ℝ) × (ℝ × ℝ)} {g g1 g2 q1 : ℝ → ℝ}
    (hsol : IsDivergenceEulerPoissonOn a b α rhs bc g g1 g2 q1) :
    ContDiffOn ℝ 4 g (Icc a b) ∧ ∀ x ∈ Ioo a b, eulerPoissonLHS α g x = rhs x := by
  have hu : UniqueDiffOn ℝ (Icc a b) := uniqueDiffOn_Icc hab
  have hq1_c1 : ContDiffOn ℝ 1 q1 (Icc a b) := by
    rw [contDiffOn_one_iff_derivWithin hu]
    refine ⟨fun x hx ↦ (hsol.hq1 x hx).differentiableWithinAt, hrhs.congr fun x hx ↦ ?_⟩
    exact (hsol.hq1 x hx).derivWithin (hu.uniqueDiffWithinAt hx)
  have hm_c2 : ContDiffOn ℝ 2 (fun t ↦ 2 * α t * g2 t) (Icc a b) := by
    rw [show (2 : ℕ∞ω) = 1 + 1 from rfl, contDiffOn_succ_iff_derivWithin hu]
    refine ⟨fun x hx ↦ (hsol.hq0 x hx).differentiableWithinAt, by simp,
      hq1_c1.congr fun x hx ↦ ?_⟩
    exact (hsol.hq0 x hx).derivWithin (hu.uniqueDiffWithinAt hx)
  have hg2_c2 : ContDiffOn ℝ 2 g2 (Icc a b) := by
    have hdiv := hm_c2.div (contDiffOn_const.mul hα) fun x hx ↦
      mul_ne_zero two_ne_zero (hα_pos x hx).ne'
    refine hdiv.congr fun x hx ↦ ?_
    simp only [Pi.div_apply]
    field_simp [(hα_pos x hx).ne']
  have hg1_c3 : ContDiffOn ℝ 3 g1 (Icc a b) := by
    rw [show (3 : ℕ∞ω) = 2 + 1 from rfl, contDiffOn_succ_iff_derivWithin hu]
    refine ⟨fun x hx ↦ (hsol.hg1 x hx).differentiableWithinAt, by simp,
      hg2_c2.congr fun x hx ↦ ?_⟩
    exact (hsol.hg1 x hx).derivWithin (hu.uniqueDiffWithinAt hx)
  have hg_c4 : ContDiffOn ℝ 4 g (Icc a b) := by
    rw [show (4 : ℕ∞ω) = 3 + 1 from rfl, contDiffOn_succ_iff_derivWithin hu]
    refine ⟨fun x hx ↦ (hsol.hg0 x hx).differentiableWithinAt, by simp,
      hg1_c3.congr fun x hx ↦ ?_⟩
    exact (hsol.hg0 x hx).derivWithin (hu.uniqueDiffWithinAt hx)
  refine ⟨hg_c4, fun x hx ↦ ?_⟩
  have hxN : Icc a b ∈ 𝓝 x :=
    Filter.mem_of_superset (Ioo_mem_nhds hx.1 hx.2) Ioo_subset_Icc_self
  have hα_oo : ContDiffOn ℝ 2 α (Ioo a b) := hα.mono Ioo_subset_Icc_self
  have hg_oo : ContDiffOn ℝ 4 g (Ioo a b) := hg_c4.mono Ioo_subset_Icc_self
  have hprod := eulerPoissonLHS_eq_deriv_twice hα_oo hg_oo hx
  have hg1_oo : ∀ y ∈ Ioo a b, deriv g y = g1 y := fun y hy ↦
    ((hsol.hg0 y (Ioo_subset_Icc_self hy)).hasDerivAt
      (Filter.mem_of_superset (Ioo_mem_nhds hy.1 hy.2) Ioo_subset_Icc_self)).deriv
  have hg2_oo : ∀ y ∈ Ioo a b, iteratedDeriv 2 g y = g2 y := fun y hy ↦ by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    have heq : deriv g =ᶠ[𝓝 y] g1 :=
      Filter.eventually_of_mem (Ioo_mem_nhds hy.1 hy.2) hg1_oo
    rw [heq.deriv_eq]
    exact ((hsol.hg1 y (Ioo_subset_Icc_self hy)).hasDerivAt
      (Filter.mem_of_superset (Ioo_mem_nhds hy.1 hy.2) Ioo_subset_Icc_self)).deriv
  have hm_deriv_at : ∀ y ∈ Ioo a b,
      HasDerivAt (fun t ↦ 2 * α t * iteratedDeriv 2 g t) (q1 y) y := by
    intro y hy
    have hyN : Icc a b ∈ 𝓝 y :=
      Filter.mem_of_superset (Ioo_mem_nhds hy.1 hy.2) Ioo_subset_Icc_self
    have hev : (fun t ↦ 2 * α t * g2 t) =ᶠ[𝓝 y] fun t ↦ 2 * α t * iteratedDeriv 2 g t := by
      filter_upwards [Ioo_mem_nhds hy.1 hy.2] with t ht
      rw [hg2_oo t ht]
    exact ((hsol.hq0 y (Ioo_subset_Icc_self hy)).hasDerivAt hyN).congr_of_eventuallyEq hev.symm
  have hm_eq : ∀ y ∈ Ioo a b,
      2 * deriv α y * iteratedDeriv 2 g y + 2 * α y * iteratedDeriv 3 g y = q1 y := fun y hy ↦
    ((eulerPoissonLHS_eq_deriv_twice hα_oo hg_oo hy).2).unique (hm_deriv_at y hy)
  have hev_q1 : (fun t ↦ 2 * deriv α t * iteratedDeriv 2 g t + 2 * α t * iteratedDeriv 3 g t)
      =ᶠ[𝓝 x] q1 := Filter.eventually_of_mem (Ioo_mem_nhds hx.1 hx.2) hm_eq
  have hq1_at : HasDerivAt q1 (rhs x) x :=
    (hsol.hq1 x (Ioo_subset_Icc_self hx)).hasDerivAt hxN
  exact hprod.1.unique (hq1_at.congr_of_eventuallyEq hev_q1)

end GreenSolver

section WeakClassicalBridge

private lemma w1p_of_hasDerivWithinAt_Icc {a b : ℝ} (hab : a < b) {u u' : ℝ → ℝ}
    (hu : ∀ x ∈ Icc a b, HasDerivWithinAt u (u' x) (Icc a b) x)
    (hu' : ContinuousOn u' (Icc a b)) :
    ∃ w : TauCeti.W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2,
      (TauCeti.W1p.value w : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)] u ∧
      (TauCeti.W1p.gradient w : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)] u' ∧
      ∀ x : Icc a b, TauCeti.W1p.intervalRepresentativeL hab w x = u x := by
  have hu_cont : ContinuousOn u (Icc a b) := fun x hx ↦ (hu x hx).continuousWithinAt
  have hu_mem : MemLp u 2 (volume.restrict (Ioo a b)) :=
    hu_cont.memLp_restrict_of_subset_isCompact isCompact_Icc measurableSet_Ioo
      Ioo_subset_Icc_self 2
  have hu'_mem : MemLp u' 2 (volume.restrict (Ioo a b)) :=
    hu'.memLp_restrict_of_subset_isCompact isCompact_Icc measurableSet_Ioo
      Ioo_subset_Icc_self 2
  have hd : TauCeti.HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩ u u' 1 := by
    refine TauCeti.hasWeakLineDerivOn_of_hasLineDerivAt
      (hu_cont.mono Ioo_subset_Icc_self |>.locallyIntegrableOn measurableSet_Ioo)
      (hu'.mono Ioo_subset_Icc_self |>.locallyIntegrableOn measurableSet_Ioo) fun x hx ↦ ?_
    have hN : Icc a b ∈ 𝓝 x :=
      Filter.mem_of_superset (Ioo_mem_nhds hx.1 hx.2) Ioo_subset_Icc_self
    simpa only [ContinuousLinearMap.toSpanSingleton_apply, one_smul] using
      ((hu x (Ioo_subset_Icc_self hx)).hasDerivAt hN).hasFDerivAt.hasLineDerivAt (1 : ℝ)
  have hF : TauCeti.HasWeakFDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩ (hu_mem.toLp u)
      (fun x ↦ innerSL ℝ (hu'_mem.toLp u' x)) := by
    refine TauCeti.hasWeakFDerivOn_iff.2 fun v ↦ ?_
    have hsmul := hd.smul_direction v
    simp only [smul_eq_mul, mul_one] at hsmul
    refine (hsmul.congr_ae hu_mem.coeFn_toLp.symm).congr_ae_deriv ?_
    filter_upwards [hu'_mem.coeFn_toLp] with x hx
    simp only [Pi.smul_apply, smul_eq_mul, hx, innerSL_apply_apply, RCLike.inner_apply,
      conj_trivial]
  let w : TauCeti.W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2 :=
    TauCeti.W1p.mk (hu_mem.toLp u) (hu'_mem.toLp u') hF
  have hw_val : (TauCeti.W1p.value w : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)] u := by
    rw [TauCeti.W1p.value_mk]
    exact hu_mem.coeFn_toLp
  have hw_grad : (TauCeti.W1p.gradient w : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)] u' := by
    rw [TauCeti.W1p.gradient_mk]
    exact hu'_mem.coeFn_toLp
  let c_u : C(Icc a b, ℝ) :=
    ⟨fun x : Icc a b ↦ u x.1, continuousOn_iff_continuous_domRestrict.1 hu_cont⟩
  have hrep : TauCeti.W1p.intervalRepresentativeL hab w = c_u := by
    rw [TauCeti.W1p.intervalRepresentativeL_eq_iff]
    refine hw_val.trans ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    have hpx : projIcc a b hab.le x = ⟨x, Ioo_subset_Icc_self hx⟩ :=
      projIcc_of_mem hab.le (Ioo_subset_Icc_self hx)
    rw [hpx]
    rfl
  refine ⟨w, hw_val, hw_grad, fun x ↦ ?_⟩
  rw [hrep]
  rfl

/-- **Weak–classical equivalence**: every divergence-form classical solution of
`(2 α g'')'' = rhs` matching `ℓ` a.e. belongs to `H²(a, b)` with matching clamped traces and
solves the weak Euler–Lagrange equation, hence equals `P.clampedQuadraticMin ℓ`. -/
theorem weak_euler_of_classical_eulerPoisson {a b : ℝ} (P : VariationalBaseline a b)
    (ℓ : L2Interval a b) {rhs g g1 g2 q1 : ℝ → ℝ}
    (hα_cont : ContinuousOn P.α (Icc a b)) (hα_pos : ∀ x ∈ Icc a b, 0 < P.α x)
    (hrhs_cont : ContinuousOn rhs (Icc a b))
    (hℓ_ae : (ℓ : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)] rhs)
    (hsol : IsDivergenceEulerPoissonOn a b P.α rhs P.bc g g1 g2 q1) :
    ∃ g_sob : H2Interval a b,
      g_sob = P.clampedQuadraticMin ℓ ∧
      (h2ValL a b g_sob : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)] g ∧
      (h2D1L a b g_sob : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)] g1 ∧
      (h2D2L a b g_sob : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)] g2 ∧
      (∀ x : Icc a b, h2RepL P.hab g_sob x = g x) ∧
      (∀ x : Icc a b, h2DerivRepL P.hab g_sob x = g1 x) := by
  have hg_cont : ContinuousOn g (Icc a b) := fun x hx ↦ (hsol.hg0 x hx).continuousWithinAt
  have hg1_cont : ContinuousOn g1 (Icc a b) := fun x hx ↦ (hsol.hg1 x hx).continuousWithinAt
  have hm_cont : ContinuousOn (fun t ↦ 2 * P.α t * g2 t) (Icc a b) :=
    fun x hx ↦ (hsol.hq0 x hx).continuousWithinAt
  have hg2_cont : ContinuousOn g2 (Icc a b) := by
    have hdiv := hm_cont.div (continuousOn_const.mul hα_cont) fun x hx ↦
      mul_ne_zero two_ne_zero (hα_pos x hx).ne'
    refine hdiv.congr fun x hx ↦ ?_
    simp only [Pi.div_apply, Pi.mul_apply]
    field_simp [(hα_pos x hx).ne']
  have hq1_cont : ContinuousOn q1 (Icc a b) := fun x hx ↦ (hsol.hq1 x hx).continuousWithinAt
  have hg_mem : MemLp g 2 (volume.restrict (Ioo a b)) :=
    hg_cont.memLp_restrict_of_subset_isCompact isCompact_Icc measurableSet_Ioo
      Ioo_subset_Icc_self 2
  have hg1_mem : MemLp g1 2 (volume.restrict (Ioo a b)) :=
    hg1_cont.memLp_restrict_of_subset_isCompact isCompact_Icc measurableSet_Ioo
      Ioo_subset_Icc_self 2
  have hg2_mem : MemLp g2 2 (volume.restrict (Ioo a b)) :=
    hg2_cont.memLp_restrict_of_subset_isCompact isCompact_Icc measurableSet_Ioo
      Ioo_subset_Icc_self 2
  have hd1 : TauCeti.HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩ g g1 1 := by
    refine TauCeti.hasWeakLineDerivOn_of_hasLineDerivAt
      (hg_cont.mono Ioo_subset_Icc_self |>.locallyIntegrableOn measurableSet_Ioo)
      (hg1_cont.mono Ioo_subset_Icc_self |>.locallyIntegrableOn measurableSet_Ioo) fun x hx ↦ ?_
    have hN : Icc a b ∈ 𝓝 x :=
      Filter.mem_of_superset (Ioo_mem_nhds hx.1 hx.2) Ioo_subset_Icc_self
    simpa only [ContinuousLinearMap.toSpanSingleton_apply, one_smul] using
      ((hsol.hg0 x (Ioo_subset_Icc_self hx)).hasDerivAt hN).hasFDerivAt.hasLineDerivAt (1 : ℝ)
  have hd2 : TauCeti.HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩ g1 g2 1 := by
    refine TauCeti.hasWeakLineDerivOn_of_hasLineDerivAt
      (hg1_cont.mono Ioo_subset_Icc_self |>.locallyIntegrableOn measurableSet_Ioo)
      (hg2_cont.mono Ioo_subset_Icc_self |>.locallyIntegrableOn measurableSet_Ioo) fun x hx ↦ ?_
    have hN : Icc a b ∈ 𝓝 x :=
      Filter.mem_of_superset (Ioo_mem_nhds hx.1 hx.2) Ioo_subset_Icc_self
    simpa only [ContinuousLinearMap.toSpanSingleton_apply, one_smul] using
      ((hsol.hg1 x (Ioo_subset_Icc_self hx)).hasDerivAt hN).hasFDerivAt.hasLineDerivAt (1 : ℝ)
  obtain ⟨g_sob, hval_ae, hd1_ae, hd2_ae⟩ :=
    TauCeti.Wkp.exists_two_of_hasWeakLineDerivOn hg_mem hg1_mem hg2_mem hd1 hd2
  have hval_ae' : (h2ValL a b g_sob : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)] g := by
    rw [h2ValL_apply]; exact hval_ae
  have hd1_ae' : (h2D1L a b g_sob : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)] g1 := by
    rw [h2D1L_apply]; exact hd1_ae
  have hd2_ae' : (h2D2L a b g_sob : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)] g2 := by
    filter_upwards [h2D2L_ae_eq_iteratedGradient a b g_sob, hd2_ae] with x hx1 hx2
    rw [hx1, hx2]
  let c_g : C(Icc a b, ℝ) :=
    ⟨fun x : Icc a b ↦ g x.1, continuousOn_iff_continuous_domRestrict.1 hg_cont⟩
  have hrep_eq : ∀ x : Icc a b, h2RepL P.hab g_sob x = g x := by
    let g1_w1 : TauCeti.W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2 := TauCeti.Wkp.lowerOrderL 1 g_sob
    have hcongr : TauCeti.W1p.intervalRepresentativeL P.hab g1_w1 = c_g := by
      rw [TauCeti.W1p.intervalRepresentativeL_eq_iff]
      have hval1 : TauCeti.W1p.value g1_w1 = TauCeti.Wkp.value 2 g_sob := by
        dsimp only [g1_w1]
        rw [TauCeti.Wkp.lowerOrderL_apply, TauCeti.Wkp.value_lowerOrder_one]
      rw [hval1]
      refine hval_ae.trans ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      have hpx : projIcc a b P.hab.le x = ⟨x, Ioo_subset_Icc_self hx⟩ :=
        projIcc_of_mem P.hab.le (Ioo_subset_Icc_self hx)
      rw [hpx]
      rfl
    intro x
    have hrep0 : h2RepL P.hab g_sob = TauCeti.W1p.intervalRepresentativeL P.hab g1_w1 := rfl
    rw [hrep0, hcongr]
    rfl
  let c_g1 : C(Icc a b, ℝ) :=
    ⟨fun x : Icc a b ↦ g1 x.1, continuousOn_iff_continuous_domRestrict.1 hg1_cont⟩
  have hdrep_eq : ∀ x : Icc a b, h2DerivRepL P.hab g_sob x = g1 x := by
    have hcongr :
        TauCeti.W1p.intervalRepresentativeL P.hab (TauCeti.Wkp.derivW1pL a b 2 g_sob) = c_g1 := by
      rw [TauCeti.W1p.intervalRepresentativeL_eq_iff, TauCeti.Wkp.value_derivW1pL]
      rw [h2D1L_apply] at hd1_ae'
      refine hd1_ae'.trans ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      have hpx : projIcc a b P.hab.le x = ⟨x, Ioo_subset_Icc_self hx⟩ :=
        projIcc_of_mem P.hab.le (Ioo_subset_Icc_self hx)
      rw [hpx]
      rfl
    intro x
    have hdef : h2DerivRepL P.hab g_sob =
        TauCeti.W1p.intervalRepresentativeL P.hab (TauCeti.Wkp.derivW1pL a b 2 g_sob) :=
      TauCeti.Wkp.derivIntervalRepresentativeL_def P.hab g_sob
    rw [hdef, hcongr]
    rfl
  have hg_mem_clamped : g_sob ∈ clampedSet P.hab P.bc := by
    rw [mem_clampedSet_iff, h2ClampedTraceL_apply, h2TraceValL_eq_pair, h2TraceDerivL_eq_pair]
    simp only [hrep_eq, hdrep_eq, hsol.hga, hsol.hgb, hsol.hg1a, hsol.hg1b]
  obtain ⟨wm, -, hwm_grad, hwm_rep⟩ := w1p_of_hasDerivWithinAt_Icc P.hab hsol.hq0 hq1_cont
  obtain ⟨wq, -, hwq_grad, hwq_rep⟩ := w1p_of_hasDerivWithinAt_Icc P.hab hsol.hq1 hrhs_cont
  have heuler : ∀ v ∈ clampedSet P.hab ((0, 0), (0, 0)),
      2 * P.curvatureBilin g_sob v = ⟪ℓ, h2ValL a b v⟫ := by
    intro v hv
    rw [mem_clampedSet_iff] at hv
    let v1_w1 : TauCeti.W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2 := TauCeti.Wkp.lowerOrderL 1 v
    have hv_val : TauCeti.W1p.intervalTraceL P.hab v1_w1 = (0, 0) := congrArg Prod.fst hv
    have hv_d1 : TauCeti.W1p.intervalTraceL P.hab (TauCeti.Wkp.derivW1pL a b 2 v) = (0, 0) :=
      congrArg Prod.snd hv
    have hibp1 := TauCeti.W1p.integral_intervalRepresentativeL_mul_gradient_eq_sub
      P.hab wm (TauCeti.Wkp.derivW1pL a b 2 v)
    rw [hv_d1] at hibp1
    simp only [mul_zero, sub_self, zero_sub] at hibp1
    have hibp2 := TauCeti.W1p.integral_intervalRepresentativeL_mul_gradient_eq_sub P.hab wq v1_w1
    rw [hv_val] at hibp2
    simp only [mul_zero, sub_self, zero_sub] at hibp2
    have hLHS : 2 * P.curvatureBilin g_sob v =
        ∫ t in a..b, TauCeti.W1p.intervalRepresentativeL P.hab wm (projIcc a b P.hab.le t) *
          TauCeti.W1p.gradient (TauCeti.Wkp.derivW1pL a b 2 v) t := by
      rw [P.curvatureBilin_def, ← MeasureTheory.integral_const_mul,
        intervalIntegral.integral_of_le P.hab.le, integral_Ioc_eq_integral_Ioo]
      refine integral_congr_ae ?_
      filter_upwards [hd2_ae', ae_restrict_mem measurableSet_Ioo] with t ht2 htI
      have hpt : projIcc a b P.hab.le t = ⟨t, Ioo_subset_Icc_self htI⟩ :=
        projIcc_of_mem P.hab.le (Ioo_subset_Icc_self htI)
      have hrep_t : TauCeti.W1p.intervalRepresentativeL P.hab wm (projIcc a b P.hab.le t) =
          2 * P.α t * g2 t := by
        rw [hpt]
        exact hwm_rep ⟨t, Ioo_subset_Icc_self htI⟩
      have hv2_t : TauCeti.W1p.gradient (TauCeti.Wkp.derivW1pL a b 2 v) t = h2D2L a b v t := by
        rw [h2D2L_apply]
      rw [hrep_t, hv2_t, ht2]
      ring
    have hmid : (∫ t in a..b, TauCeti.W1p.gradient wm t *
          TauCeti.W1p.intervalRepresentativeL P.hab (TauCeti.Wkp.derivW1pL a b 2 v)
            (projIcc a b P.hab.le t)) =
        ∫ t in a..b, TauCeti.W1p.intervalRepresentativeL P.hab wq (projIcc a b P.hab.le t) *
          TauCeti.W1p.gradient v1_w1 t := by
      rw [intervalIntegral.integral_of_le P.hab.le, integral_Ioc_eq_integral_Ioo,
        intervalIntegral.integral_of_le P.hab.le, integral_Ioc_eq_integral_Ioo]
      refine integral_congr_ae ?_
      filter_upwards [hwm_grad, TauCeti.W1p.value_ae_eq_intervalRepresentativeL P.hab
          (TauCeti.Wkp.derivW1pL a b 2 v),
        ae_restrict_mem measurableSet_Ioo] with t hwt hv1t htI
      have hpt : projIcc a b P.hab.le t = ⟨t, Ioo_subset_Icc_self htI⟩ :=
        projIcc_of_mem P.hab.le (Ioo_subset_Icc_self htI)
      have hwq_t :
          TauCeti.W1p.intervalRepresentativeL P.hab wq (projIcc a b P.hab.le t) = q1 t := by
        rw [hpt]
        exact hwq_rep ⟨t, Ioo_subset_Icc_self htI⟩
      have hgrad_v : TauCeti.W1p.gradient v1_w1 t =
          TauCeti.W1p.value (TauCeti.Wkp.derivW1pL a b 2 v) t := by
        dsimp only [v1_w1]
        rw [TauCeti.Wkp.value_derivW1pL, TauCeti.Wkp.lowerOrderL_apply]
      rw [hwt, hwq_t, hgrad_v, hv1t]
    have hRHS : (∫ t in a..b, TauCeti.W1p.gradient wq t *
          TauCeti.W1p.intervalRepresentativeL P.hab v1_w1 (projIcc a b P.hab.le t)) =
        ⟪ℓ, h2ValL a b v⟫ := by
      rw [L2.inner_def, intervalIntegral.integral_of_le P.hab.le, integral_Ioc_eq_integral_Ioo]
      refine integral_congr_ae ?_
      filter_upwards [hwq_grad, hℓ_ae, h2ValL_ae_eq_h2RepL P.hab v] with t hqt hlt hvt
      have hrep_v : TauCeti.W1p.intervalRepresentativeL P.hab v1_w1 = h2RepL P.hab v := rfl
      rw [RCLike.inner_apply, conj_trivial, hqt, hlt, hrep_v, ← hvt, mul_comm]
    linarith
  have heq : g_sob = P.clampedQuadraticMin ℓ :=
    P.eq_clampedQuadraticMin_of_euler ℓ hg_mem_clamped heuler
  exact ⟨g_sob, heq, hval_ae', hd1_ae', hd2_ae', hrep_eq, hdrep_eq⟩

/-- **Regularity and classical-weak identification (`main.tex:193–200, 254–274`)**: when `P.α`
is continuous on `[a, b]` and `ℓ ∈ L²(a, b)` agrees a.e. with a continuous `rhs` on `(a, b)`,
`P.clampedQuadraticMin ℓ` coincides with the unique divergence-form classical solution of
`(2 α g'')'' = rhs` with clamped data `P.bc`. -/
theorem VariationalBaseline.clampedQuadraticMin_eq_classical {a b : ℝ} (P : VariationalBaseline a b)
    (ℓ : L2Interval a b) {rhs : ℝ → ℝ} (hα_cont : ContinuousOn P.α (Icc a b))
    (hα_pos : ∀ x ∈ Icc a b, 0 < P.α x) (hrhs_cont : ContinuousOn rhs (Icc a b))
    (hℓ_ae : (ℓ : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)] rhs) :
    ∃ g g1 g2 q1 : ℝ → ℝ,
      IsDivergenceEulerPoissonOn a b P.α rhs P.bc g g1 g2 q1 ∧
      (h2ValL a b (P.clampedQuadraticMin ℓ) : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)] g ∧
      (h2D1L a b (P.clampedQuadraticMin ℓ) : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)] g1 ∧
      (h2D2L a b (P.clampedQuadraticMin ℓ) : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)] g2 ∧
      (∀ x : Icc a b, h2RepL P.hab (P.clampedQuadraticMin ℓ) x = g x) ∧
      (∀ x : Icc a b, h2DerivRepL P.hab (P.clampedQuadraticMin ℓ) x = g1 x) := by
  obtain ⟨g, g1, g2, q1, -, -, -, -, hsol⟩ :=
    solveEulerPoissonClassical P.hab hα_cont hα_pos hrhs_cont P.bc
  obtain ⟨g_sob, rfl, h0, h1, h2, hr0, hr1⟩ :=
    weak_euler_of_classical_eulerPoisson P ℓ hα_cont hα_pos hrhs_cont hℓ_ae hsol
  exact ⟨g, g1, g2, q1, hsol, h0, h1, h2, hr0, hr1⟩

end WeakClassicalBridge

end Papers.arxiv_2601_01343
