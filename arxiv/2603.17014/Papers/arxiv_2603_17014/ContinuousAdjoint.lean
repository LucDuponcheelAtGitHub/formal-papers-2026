module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kenny Wiratama, Kenneth Duru, Yunho Kim, "A
   space-time dual-pairing summation-by-parts framework for forward and adjoint wave equations",
   arXiv:2603.17014, https://arxiv.org/abs/2603.17014. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2603_17014.Continuous

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Continuous Adjoint Wave IBVP, Lagrange Identity, and Exact Solutions

Continuous adjoint energy estimates, space-time Lagrange identity, and exact 1D/2D manufactured
solutions for the damped wave equation (`arXiv:2603.17014v1`, Section 2.2 and Appendix B).

## Main declarations

* Adjoint & Lagrange (Sec. 2.2): `timeRev`, `IsContAdjointEq`, `HasContAdjointBCs`,
  `HasContAdjointICs`, `HasContAdjointFCs`, `contWaveOp`, `contBackAdjointOp`, `contLagrangian`,
  `cont_lagrange_identity`, `cont_lagrange_identity_homogeneous`, `contAdjointEnergy`,
  `contAdjointBT`, `cont_adjoint_energy_conservation`, `cont_adjoint_damped_bound_sharp`,
  `cont_adjoint_damped_bound`, `cont_adjoint_sqrt_energy_bound_of_rate`,
  `cont_adjoint_sqrt_energy_bound`, `cont_adjoint_damped_bound_erratum_counterexample`,
  `cont_adjoint_sqrt_energy_bound_erratum_counterexample`.
* Appendix B: `exactSolPhi`, `exactSol1D`, `exactSol2D`, `exactSolPhi_spec`,
  `contDiff_exactSol1D`, `exactSol1D_isContWaveEq`, `exactSol1D_hasContBCs`,
  `exactSol1D_hasContICs`, `exactSol2D_wave2D`, `exactSol2D_neumann_bcs`, `exactSol2D_ics`,
  `exactSol1D_energy_conservation_witness`.

## Source correspondence

* Section 2.2 (Eqs. (13)–(18), Theorems 3–4, `template.tex:353-408`): `timeRev`,
  `IsContAdjointEq`, `HasContAdjointBCs`, `HasContAdjointICs`,
  `HasContAdjointFCs`, `contWaveOp`, `contBackAdjointOp`, `contLagrangian`,
  `cont_lagrange_identity`, `cont_lagrange_identity_homogeneous`, `contAdjointEnergy`,
  `contAdjointBT`, `cont_adjoint_energy_conservation`, `cont_adjoint_damped_bound_sharp`,
  `cont_adjoint_damped_bound`, `cont_adjoint_sqrt_energy_bound_of_rate`,
  `cont_adjoint_sqrt_energy_bound`.
* Appendix B (`template.tex:1462-1484`): `exactSolPhi`, `exactSol1D`, `exactSol2D`,
  `exactSolPhi_spec`, `contDiff_exactSol1D`, `exactSol1D_isContWaveEq`, `exactSol1D_hasContBCs`,
  `exactSol1D_hasContICs`, `exactSol2D_wave2D`, `exactSol2D_neumann_bcs`, `exactSol2D_ics`.
-/

public section

noncomputable section

namespace Papers.arxiv_2603_17014

open MeasureTheory Set Filter Topology
open scoped InnerProductSpace Interval ContDiff

/-! ### Section 4: Continuous adjoint problem and Lagrange identity -/

/-- Time reversal `f_bar(x, τ) = f(x, T - τ)` converting backward adjoint time to `[0, T]`. -/
@[expose, nolint defsWithUnderscore]
def timeRev (T : ℝ) (f : ℝ → ℝ → ℝ) (x τ : ℝ) : ℝ := f x (T - τ)
theorem timeRev_def (T : ℝ) (f : ℝ → ℝ → ℝ) (x τ : ℝ) : timeRev T f x τ = f x (T - τ) := rfl
@[simp, grind =] theorem timeRev_timeRev (T : ℝ) (f : ℝ → ℝ → ℝ) :
    timeRev T (timeRev T f) = f := by ext x t; simp [timeRev_def]
/-- Adjoint damped wave PDE for the time-reversed adjoint variable `lamBar(x, τ)`. -/
@[expose, nolint defsWithUnderscore]
def IsContAdjointEq (xL xR T : ℝ) (c σ : ℝ → ℝ) (gradJ lamBar : ℝ → ℝ → ℝ) : Prop :=
  ∀ x ∈ Set.Icc xL xR, ∀ τ ∈ Set.Icc 0 T,
    dtt lamBar x τ + (σ x) ^ 2 * dt lamBar x τ = (c x) ^ 2 * dxx lamBar x τ - (c x) ^ 2 * gradJ x τ
/-- Homogeneous linear boundary conditions for the time-reversed adjoint variable `lamBar`. -/
@[expose, nolint defsWithUnderscore]
def HasContAdjointBCs (xL xR T αL βL αR βR : ℝ) (lamBar : ℝ → ℝ → ℝ) : Prop :=
  HasContBCs xL xR T αL βL αR βR 0 0 lamBar
/-- Zero initial conditions at `τ = 0` for `lamBar`. -/
@[expose, nolint defsWithUnderscore]
def HasContAdjointICs (xL xR : ℝ) (lamBar : ℝ → ℝ → ℝ) : Prop := HasContICs xL xR 0 0 lamBar
/-- Zero terminal conditions at `t = T` for the backward-time adjoint variable `lam`. -/
@[expose, nolint defsWithUnderscore]
def HasContAdjointFCs (xL xR T : ℝ) (lam : ℝ → ℝ → ℝ) : Prop :=
  ∀ x ∈ Set.Icc xL xR, lam x T = 0 ∧ dt lam x T = 0
/-- Continuous adjoint mechanical energy `E_tilde(τ)`. -/
@[expose, nolint defsWithUnderscore]
def contAdjointEnergy (xL xR : ℝ) (c : ℝ → ℝ) (lamBar : ℝ → ℝ → ℝ) (τ : ℝ) : ℝ :=
  contEnergy xL xR c lamBar τ
/-- Left adjoint boundary dissipation term. -/
@[expose, nolint defsWithUnderscore]
def contAdjointBTL (αL βL xL : ℝ) (lamBar : ℝ → ℝ → ℝ) (τ : ℝ) : ℝ := contBTL αL βL xL lamBar τ
/-- Right adjoint boundary dissipation term. -/
@[expose, nolint defsWithUnderscore]
def contAdjointBTR (αR βR xR : ℝ) (lamBar : ℝ → ℝ → ℝ) (τ : ℝ) : ℝ := contBTR αR βR xR lamBar τ
/-- Total adjoint boundary dissipation term. -/
@[expose, nolint defsWithUnderscore]
def contAdjointBT (αL βL αR βR xL xR : ℝ) (lamBar : ℝ → ℝ → ℝ) (τ : ℝ) : ℝ :=
  contBT αL βL αR βR xL xR lamBar τ
theorem IsContAdjointEq_def (xL xR T : ℝ) (c σ : ℝ → ℝ) (gradJ lamBar : ℝ → ℝ → ℝ) :
    IsContAdjointEq xL xR T c σ gradJ lamBar = (∀ x ∈ Set.Icc xL xR, ∀ τ ∈ Set.Icc 0 T,
      dtt lamBar x τ + (σ x) ^ 2 * dt lamBar x τ =
        (c x) ^ 2 * dxx lamBar x τ - (c x) ^ 2 * gradJ x τ) := rfl
@[grind =] theorem IsContAdjointEq_iff (xL xR T : ℝ) (c σ : ℝ → ℝ) (gradJ lamBar : ℝ → ℝ → ℝ) :
    IsContAdjointEq xL xR T c σ gradJ lamBar ↔ ∀ x ∈ Set.Icc xL xR, ∀ τ ∈ Set.Icc 0 T,
      dtt lamBar x τ + (σ x) ^ 2 * dt lamBar x τ =
        (c x) ^ 2 * dxx lamBar x τ - (c x) ^ 2 * gradJ x τ := Iff.rfl
/-- Equivalence between `IsContAdjointEq` and `IsContWaveEq` with source `-c^2 * gradJ`. -/
theorem isContAdjointEq_iff_isContWaveEq (xL xR T : ℝ) (c σ : ℝ → ℝ) (gradJ lamBar : ℝ → ℝ → ℝ) :
    IsContAdjointEq xL xR T c σ gradJ lamBar ↔
      IsContWaveEq xL xR T c σ (fun x τ ↦ -(c x) ^ 2 * gradJ x τ) lamBar := by
  simp only [IsContAdjointEq_iff, IsContWaveEq_iff]
  constructor <;> intro h x hx τ hτ <;> linarith [h x hx τ hτ]
theorem HasContAdjointBCs_def (xL xR T αL βL αR βR : ℝ) (lamBar : ℝ → ℝ → ℝ) :
    HasContAdjointBCs xL xR T αL βL αR βR lamBar = HasContBCs xL xR T αL βL αR βR 0 0 lamBar := rfl
@[grind =] theorem HasContAdjointBCs_iff (xL xR T αL βL αR βR : ℝ) (lamBar : ℝ → ℝ → ℝ) :
    HasContAdjointBCs xL xR T αL βL αR βR lamBar ↔
      HasContBCs xL xR T αL βL αR βR 0 0 lamBar := Iff.rfl
theorem HasContAdjointICs_def (xL xR : ℝ) (lamBar : ℝ → ℝ → ℝ) :
    HasContAdjointICs xL xR lamBar = HasContICs xL xR 0 0 lamBar := rfl
theorem HasContAdjointFCs_def (xL xR T : ℝ) (lam : ℝ → ℝ → ℝ) :
    HasContAdjointFCs xL xR T lam = (∀ x ∈ Set.Icc xL xR, lam x T = 0 ∧ dt lam x T = 0) := rfl
theorem contAdjointEnergy_def (xL xR : ℝ) (c : ℝ → ℝ) (lamBar : ℝ → ℝ → ℝ) (τ : ℝ) :
    contAdjointEnergy xL xR c lamBar τ = contEnergy xL xR c lamBar τ := rfl
theorem contAdjointBT_def (αL βL αR βR xL xR : ℝ) (lamBar : ℝ → ℝ → ℝ) (τ : ℝ) :
    contAdjointBT αL βL αR βR xL xR lamBar τ = contBT αL βL αR βR xL xR lamBar τ := rfl
private lemma dt_timeRev_eq {T : ℝ} {lam : ℝ → ℝ → ℝ} {x τ : ℝ}
    (h : ContDiffAt ℝ 2 (Function.uncurry lam) (x, T - τ)) :
    dt (timeRev T lam) x τ = -dt lam x (T - τ) :=
  (((cd2 h).ut.comp τ ((hasDerivAt_const τ T).sub (hasDerivAt_id τ))).congr_deriv (by ring)).deriv
/-- Equivalence between `HasContAdjointICs` for `timeRev T lam` and `HasContAdjointFCs` for
`lam`. -/
theorem hasContAdjointICs_timeRev_iff {xL xR T : ℝ} {lam : ℝ → ℝ → ℝ}
    (hlam : ∀ x ∈ Set.Icc xL xR, ContDiffAt ℝ 2 (Function.uncurry lam) (x, T)) :
    HasContAdjointICs xL xR (timeRev T lam) ↔ HasContAdjointFCs xL xR T lam := by
  simp only [HasContAdjointICs_def, HasContICs_iff, HasContAdjointFCs_def, Pi.zero_apply]
  refine ⟨fun h x hx ↦ ?_, fun h x hx ↦ ?_⟩ <;> have h0 := h x hx <;>
    have ht := dt_timeRev_eq (x := x) (τ := 0) (by simpa [sub_zero] using hlam x hx)
  · simp only [timeRev_def, sub_zero] at h0 ht; exact ⟨h0.1, by linarith⟩
  · simp only [timeRev_def, sub_zero] at ht ⊢; exact ⟨h0.1, by linarith⟩
/-- Forward differential operator `(c⁻²) ∂_{tt} + (σ/c)² ∂_t - ∂_{xx}`. -/
@[expose, nolint defsWithUnderscore]
def contWaveOp (c σ : ℝ → ℝ) (u : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  (c x)⁻¹ ^ 2 * dtt u x t + (σ x / c x) ^ 2 * dt u x t - dxx u x t
/-- Formal backward-time adjoint operator `(c⁻²) ∂_{tt} - (σ/c)² ∂_t - ∂_{xx}`. -/
@[expose, nolint defsWithUnderscore]
def contBackAdjointOp (c σ : ℝ → ℝ) (lam : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  (c x)⁻¹ ^ 2 * dtt lam x t - (σ x / c x) ^ 2 * dt lam x t - dxx lam x t
/-- Space-time continuous Lagrangian functional `J + ∫_0^T (λ, L u - c⁻² S)_Ω dt`. -/
@[expose, nolint defsWithUnderscore]
def contLagrangian (xL xR T : ℝ) (c σ : ℝ → ℝ) (S u lam : ℝ → ℝ → ℝ) (Jval : ℝ) : ℝ :=
  Jval + ∫ t in (0 : ℝ)..T,
    contInner xL xR (fun x ↦ lam x t) (fun x ↦ contWaveOp c σ u x t - (c x)⁻¹ ^ 2 * S x t)
theorem contWaveOp_def (c σ : ℝ → ℝ) (u : ℝ → ℝ → ℝ) (x t : ℝ) :
    contWaveOp c σ u x t = (c x)⁻¹ ^ 2 * dtt u x t + (σ x / c x) ^ 2 * dt u x t - dxx u x t := rfl
theorem contBackAdjointOp_def (c σ : ℝ → ℝ) (lam : ℝ → ℝ → ℝ) (x t : ℝ) :
    contBackAdjointOp c σ lam x t =
      (c x)⁻¹ ^ 2 * dtt lam x t - (σ x / c x) ^ 2 * dt lam x t - dxx lam x t := rfl

/-- Space-time Lagrange identity relating `contWaveOp` and `contBackAdjointOp`. -/
theorem cont_lagrange_identity {xL xR T : ℝ} {c σ : ℝ → ℝ} {u lam : ℝ → ℝ → ℝ}
    (hx : xL < xR) (hT : 0 ≤ T)
    (hu : ∀ x ∈ Set.Icc xL xR, ∀ t ∈ Set.Icc 0 T, ContDiffAt ℝ 2 (Function.uncurry u) (x, t))
    (hlam : ∀ x ∈ Set.Icc xL xR, ∀ t ∈ Set.Icc 0 T, ContDiffAt ℝ 2 (Function.uncurry lam) (x, t))
    (hc : ContinuousOn c (Set.Icc xL xR)) (hc_ne : ∀ x ∈ Set.Icc xL xR, c x ≠ 0)
    (hσ : ContinuousOn σ (Set.Icc xL xR)) :
    (∫ t in (0 : ℝ)..T, contInner xL xR (fun x ↦ lam x t) (fun x ↦ contWaveOp c σ u x t)) -
      (∫ t in (0 : ℝ)..T,
        contInner xL xR (fun x ↦ u x t) (fun x ↦ contBackAdjointOp c σ lam x t)) =
    (contInner xL xR (fun x ↦ lam x T) (fun x ↦ (c x)⁻¹ ^ 2 * dt u x T + (σ x / c x) ^ 2 * u x T) -
      contInner xL xR (fun x ↦ u x T) (fun x ↦ (c x)⁻¹ ^ 2 * dt lam x T)) -
    (contInner xL xR (fun x ↦ lam x 0) (fun x ↦ (c x)⁻¹ ^ 2 * dt u x 0 + (σ x / c x) ^ 2 * u x 0) -
      contInner xL xR (fun x ↦ u x 0) (fun x ↦ (c x)⁻¹ ^ 2 * dt lam x 0)) +
    ∫ t in (0 : ℝ)..T, ((u xR t * dx lam xR t - lam xR t * dx u xR t) -
      (u xL t * dx lam xL t - lam xL t * dx u xL t)) := by
  let TT : ℝ → ℝ → ℝ := fun t x ↦ (c x)⁻¹ ^ 2 * (lam x t * dtt u x t - u x t * dtt lam x t) +
    (σ x / c x) ^ 2 * (lam x t * dt u x t + u x t * dt lam x t)
  let XX : ℝ → ℝ → ℝ := fun t x ↦ u x t * dxx lam x t - lam x t * dxx u x t
  have derivs_c : ∀ f : ℝ → ℝ → ℝ, (∀ x ∈ Set.Icc xL xR, ∀ t ∈ Set.Icc 0 T,
      ContDiffAt ℝ 2 (Function.uncurry f) (x, t)) →
      ContinuousOn (fun p : ℝ × ℝ ↦ f p.2 p.1) (Set.Icc 0 T ×ˢ Set.Icc xL xR) ∧
      ContinuousOn (fun p : ℝ × ℝ ↦ dt f p.2 p.1) (Set.Icc 0 T ×ˢ Set.Icc xL xR) ∧
      ContinuousOn (fun p : ℝ × ℝ ↦ dtt f p.2 p.1) (Set.Icc 0 T ×ˢ Set.Icc xL xR) ∧
      ContinuousOn (fun p : ℝ × ℝ ↦ dxx f p.2 p.1) (Set.Icc 0 T ×ˢ Set.Icc xL xR) := fun f hf ↦
    ⟨continuousOn_swap fun x hx' t ht ↦ (hf x hx' t ht).continuousAt,
     continuousOn_swap fun x hx' t ht ↦ (cd2 (hf x hx' t ht)).cdt,
     continuousOn_swap fun x hx' t ht ↦ (cd2 (hf x hx' t ht)).cdtt,
     continuousOn_swap fun x hx' t ht ↦ (cd2 (hf x hx' t ht)).cdxx⟩
  obtain ⟨hcu, hdtu, hdttu, hdxxu⟩ := derivs_c u hu
  obtain ⟨hclam, hdtl, hdttl, hdxxl⟩ := derivs_c lam hlam
  have hcinv : ContinuousOn (fun p : ℝ × ℝ ↦ (c p.2)⁻¹) (Set.Icc 0 T ×ˢ Set.Icc xL xR) :=
    (hc.inv₀ hc_ne).comp continuousOn_snd fun _ hp ↦ hp.2
  have hσc : ContinuousOn (fun p : ℝ × ℝ ↦ σ p.2 / c p.2) (Set.Icc 0 T ×ˢ Set.Icc xL xR) :=
    (hσ.div hc hc_ne).comp continuousOn_snd fun _ hp ↦ hp.2
  have hTT_c : ContinuousOn (Function.uncurry TT) (Set.Icc 0 T ×ˢ Set.Icc xL xR) :=
    ((hcinv.pow 2).mul ((hclam.mul hdttu).sub (hcu.mul hdttl))).add
      ((hσc.pow 2).mul ((hclam.mul hdtu).add (hcu.mul hdtl)))
  have hXX_c : ContinuousOn (Function.uncurry XX) (Set.Icc 0 T ×ˢ Set.Icc xL xR) :=
    (hcu.mul hdxxl).sub (hclam.mul hdxxu)
  have sl : ∀ {g : ℝ → ℝ → ℝ}, ContinuousOn (fun p : ℝ × ℝ ↦ g p.1 p.2)
      (Set.Icc 0 T ×ˢ Set.Icc xL xR) → ∀ {t}, t ∈ Set.Icc 0 T →
      IntervalIntegrable (g t) volume xL xR := fun {g} hg {t} ht ↦
    (hg.comp (continuousOn_const.prodMk continuousOn_id)
      fun _ h ↦ ⟨ht, h⟩).intervalIntegrable_of_Icc hx.le
  have hsplit : (∫ t in (0 : ℝ)..T, contInner xL xR (fun x ↦ lam x t)
        (fun x ↦ contWaveOp c σ u x t)) - (∫ t in (0 : ℝ)..T, contInner xL xR (fun x ↦ u x t)
        (fun x ↦ contBackAdjointOp c σ lam x t)) =
      (∫ t in (0 : ℝ)..T, ∫ x in xL..xR, TT t x) + ∫ t in (0 : ℝ)..T, ∫ x in xL..xR, XX t x := by
    have hL := hclam.mul ((((hcinv.pow 2).mul hdttu).add ((hσc.pow 2).mul hdtu)).sub hdxxu)
    have hR := hcu.mul ((((hcinv.pow 2).mul hdttl).sub ((hσc.pow 2).mul hdtl)).sub hdxxl)
    simp only [contInner_def]; rw [← intervalIntegral.integral_sub
        ((continuousOn_intervalIntegral (f := fun t x ↦ lam x t * contWaveOp c σ u x t)
          hx.le hL).intervalIntegrable_of_Icc hT)
        ((continuousOn_intervalIntegral (f := fun t x ↦ u x t * contBackAdjointOp c σ lam x t)
          hx.le hR).intervalIntegrable_of_Icc hT),
      ← intervalIntegral.integral_add
        ((continuousOn_intervalIntegral hx.le hTT_c).intervalIntegrable_of_Icc hT)
        ((continuousOn_intervalIntegral hx.le hXX_c).intervalIntegrable_of_Icc hT)]
    refine intervalIntegral.integral_congr fun t ht ↦ ?_; rw [uIcc_of_le hT] at ht
    rw [← intervalIntegral.integral_sub (sl (g := fun t x ↦ lam x t * contWaveOp c σ u x t) hL ht)
        (sl (g := fun t x ↦ u x t * contBackAdjointOp c σ lam x t) hR ht),
      ← intervalIntegral.integral_add (sl hTT_c ht) (sl hXX_c ht)]
    exact intervalIntegral.integral_congr fun _ _ ↦ by
      dsimp only [TT, XX, contWaveOp, contBackAdjointOp]; ring
  have hT_eq : (∫ t in (0 : ℝ)..T, ∫ x in xL..xR, TT t x) =
      (contInner xL xR (fun x ↦ lam x T) (fun x ↦ (c x)⁻¹ ^ 2 * dt u x T +
          (σ x / c x) ^ 2 * u x T) -
        contInner xL xR (fun x ↦ u x T) (fun x ↦ (c x)⁻¹ ^ 2 * dt lam x T)) -
      (contInner xL xR (fun x ↦ lam x 0) (fun x ↦ (c x)⁻¹ ^ 2 * dt u x 0 +
          (σ x / c x) ^ 2 * u x 0) -
        contInner xL xR (fun x ↦ u x 0) (fun x ↦ (c x)⁻¹ ^ 2 * dt lam x 0)) := by
    rw [intervalIntegral_intervalIntegral_swap (by
      rw [uIoc_of_le hT, uIoc_of_le hx.le]
      exact (hTT_c.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
        (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self))]
    let g1 : ℝ → ℝ → ℝ := fun t x ↦ lam x t * ((c x)⁻¹ ^ 2 * dt u x t + (σ x / c x) ^ 2 * u x t)
    let g2 : ℝ → ℝ → ℝ := fun t x ↦ u x t * ((c x)⁻¹ ^ 2 * dt lam x t)
    have hc1 := hclam.mul (((hcinv.pow 2).mul hdtu).add ((hσc.pow 2).mul hcu))
    have hc2 := hcu.mul ((hcinv.pow 2).mul hdtl)
    rw [show (∫ x in xL..xR, ∫ t in (0 : ℝ)..T, TT t x) = ∫ x in xL..xR,
        ((g1 T x - g2 T x) - (g1 0 x - g2 0 x)) from intervalIntegral.integral_congr fun x hx' ↦ by
      rw [uIcc_of_le hx.le] at hx'
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun s ↦ g1 s x - g2 s x)
        (fun t ht ↦ ?_) (((hTT_c.comp (continuousOn_id.prodMk (continuousOn_const (c := x)))
          fun _ ht ↦ ⟨uIcc_of_le hT ▸ ht, hx'⟩).congr fun _ _ ↦ rfl).intervalIntegrable)
      rw [uIcc_of_le hT] at ht; have du := cd2 (hu x hx' t ht); have dl := cd2 (hlam x hx' t ht)
      exact ((dl.ut.mul ((du.dtt_.const_mul ((c x)⁻¹ ^ 2)).add
          (du.ut.const_mul ((σ x / c x) ^ 2)))).sub
        (du.ut.mul (dl.dtt_.const_mul ((c x)⁻¹ ^ 2)))).congr_deriv
        (by dsimp only [TT, Pi.add_apply]; ring),
      intervalIntegral.integral_sub ((sl hc1 (right_mem_Icc.mpr hT)).sub
        (sl hc2 (right_mem_Icc.mpr hT))) ((sl hc1 (left_mem_Icc.mpr hT)).sub
        (sl hc2 (left_mem_Icc.mpr hT))),
      intervalIntegral.integral_sub (sl hc1 (right_mem_Icc.mpr hT)) (sl hc2 (right_mem_Icc.mpr hT)),
      intervalIntegral.integral_sub (sl hc1 (left_mem_Icc.mpr hT)) (sl hc2 (left_mem_Icc.mpr hT))]
    rfl
  have hX_eq : (∫ t in (0 : ℝ)..T, ∫ x in xL..xR, XX t x) =
      ∫ t in (0 : ℝ)..T, ((u xR t * dx lam xR t - lam xR t * dx u xR t) -
        (u xL t * dx lam xL t - lam xL t * dx u xL t)) :=
    intervalIntegral.integral_congr fun t ht ↦ by
      rw [uIcc_of_le hT] at ht
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun x ↦ u x t * dx lam x t - lam x t * dx u x t) (fun x hx' ↦ ?_) (sl hXX_c ht)
      rw [uIcc_of_le hx.le] at hx'; have du := cd2 (hu x hx' t ht); have dl := cd2 (hlam x hx' t ht)
      exact ((du.ux.mul dl.dxx_).sub (dl.ux.mul du.dxx_)).congr_deriv (by dsimp only [XX]; ring)
  linarith
/-- Under homogeneous ICs on `u`, homogeneous FCs on `lam`, and matching homogeneous admissible
BCs, `contWaveOp` and `contBackAdjointOp` are exact space-time $L^2$ adjoints. -/
theorem cont_lagrange_identity_homogeneous {xL xR T αL βL αR βR : ℝ} {c σ : ℝ → ℝ}
    {u lam : ℝ → ℝ → ℝ} (hx : xL < xR) (hT : 0 ≤ T)
    (hu : ∀ x ∈ Set.Icc xL xR, ∀ t ∈ Set.Icc 0 T, ContDiffAt ℝ 2 (Function.uncurry u) (x, t))
    (hlam : ∀ x ∈ Set.Icc xL xR, ∀ t ∈ Set.Icc 0 T, ContDiffAt ℝ 2 (Function.uncurry lam) (x, t))
    (hc : ContinuousOn c (Set.Icc xL xR)) (hc_ne : ∀ x ∈ Set.Icc xL xR, c x ≠ 0)
    (hσ : ContinuousOn σ (Set.Icc xL xR)) (hicu : HasContICs xL xR 0 0 u)
    (hfclam : HasContAdjointFCs xL xR T lam) (hbcu : HasContBCs xL xR T αL βL αR βR 0 0 u)
    (hbclam : HasContAdjointBCs xL xR T αL βL αR βR (timeRev T lam))
    (hαβ : IsAdmissibleBC αL βL αR βR) :
    ∫ t in (0 : ℝ)..T, contInner xL xR (fun x ↦ lam x t) (fun x ↦ contWaveOp c σ u x t) =
      ∫ t in (0 : ℝ)..T,
        contInner xL xR (fun x ↦ u x t) (fun x ↦ contBackAdjointOp c σ lam x t) := by
  have hlag := cont_lagrange_identity hx hT hu hlam hc hc_ne hσ
  have hz_in : ∀ a b : ℝ → ℝ, (∀ x ∈ Set.Icc xL xR, a x = 0 ∨ b x = 0) →
      contInner xL xR a b = 0 := fun a b hab ↦ by
    simp only [contInner_def]; rw [intervalIntegral.integral_congr (g := fun _ ↦ 0) fun x hx' ↦ by
      rcases hab x (uIcc_of_le hx.le ▸ hx') with h | h <;> simp [h], intervalIntegral.integral_zero]
  have hT_van : contInner xL xR (fun x ↦ lam x T) (fun x ↦ (c x)⁻¹ ^ 2 * dt u x T +
      (σ x / c x) ^ 2 * u x T) -
      contInner xL xR (fun x ↦ u x T) (fun x ↦ (c x)⁻¹ ^ 2 * dt lam x T) = 0 := by
    rw [hz_in _ _ fun x h ↦ Or.inl (hfclam x h).1,
      hz_in _ _ fun x h ↦ Or.inr (by simp [(hfclam x h).2]), sub_self]
  have h0_van : contInner xL xR (fun x ↦ lam x 0) (fun x ↦ (c x)⁻¹ ^ 2 * dt u x 0 +
      (σ x / c x) ^ 2 * u x 0) -
      contInner xL xR (fun x ↦ u x 0) (fun x ↦ (c x)⁻¹ ^ 2 * dt lam x 0) = 0 := by
    rw [hz_in _ _ fun x h ↦ Or.inr (by
          obtain ⟨h1, h2⟩ := hicu x h; simp only [Pi.zero_apply] at h1 h2; simp [h1, h2]),
      hz_in _ _ fun x h ↦ Or.inl (by simpa using (hicu x h).1), sub_self]
  have iB : ∀ x₀ ∈ Set.Icc xL xR, IntervalIntegrable
      (fun t ↦ u x₀ t * dx lam x₀ t - lam x₀ t * dx u x₀ t) volume 0 T := fun x₀ hx₀ ↦
    (((continuousOn_slice_t fun s hs ↦ (hu x₀ hx₀ s hs).continuousAt).mul
      (continuousOn_slice_t fun s hs ↦ (cd2 (hlam x₀ hx₀ s hs)).cdx)).sub
      ((continuousOn_slice_t fun s hs ↦ (hlam x₀ hx₀ s hs).continuousAt).mul
        (continuousOn_slice_t fun s hs ↦ (cd2 (hu x₀ hx₀ s hs)).cdx))).intervalIntegrable_of_Icc hT
  have hbnd_van : ∀ x₀ α β : ℝ, x₀ ∈ Set.Icc xL xR → α ^ 2 + β ^ 2 ≠ 0 →
      (∀ t ∈ Set.Icc 0 T, α * dx u x₀ t + β * dt u x₀ t = 0) →
      (∀ τ ∈ Set.Icc 0 T, α * dx (timeRev T lam) x₀ τ + β * dt (timeRev T lam) x₀ τ = 0) →
      ∫ t in (0 : ℝ)..T, (u x₀ t * dx lam x₀ t - lam x₀ t * dx u x₀ t) = 0 := by
    intro x₀ α β hx₀ hne hbu hbl
    have hlam_t : ∀ t ∈ Set.Icc 0 T, α * dx lam x₀ t - β * dt lam x₀ t = 0 := fun t ht ↦ by
      have h1 := hbl (T - t) ⟨sub_nonneg.mpr ht.2, sub_le_self T ht.1⟩
      have hdt := dt_timeRev_eq (x := x₀) (τ := T - t) (sub_sub_cancel T t ▸ hlam x₀ hx₀ t ht)
      rw [show T - (T - t) = t by ring] at hdt
      rw [show dx (timeRev T lam) x₀ (T - t) = dx lam x₀ t by
        simp [dx_def, timeRev_def, sub_sub_cancel], hdt] at h1; linarith
    by_cases hα0 : α = 0
    · have hβ0 : β ≠ 0 := fun h ↦ hne (by rw [hα0, h]; norm_num)
      have hzero : ∀ (f : ℝ → ℝ → ℝ) (a b : ℝ), a ∈ Set.Icc 0 T → b ∈ Set.Icc 0 T → a ≤ b →
          (∀ s ∈ Set.Icc 0 T, ContDiffAt ℝ 2 (Function.uncurry f) (x₀, s)) →
          (∀ s ∈ Set.Icc 0 T, dt f x₀ s = 0) → f x₀ b - f x₀ a = 0 := fun f a b ha hb hab hf hdt ↦
        (intervalIntegral.integral_eq_sub_of_hasDerivAt (a := a) (b := b) (fun s hs ↦ by
          have hsT : s ∈ Set.Icc 0 T :=
            ⟨ha.1.trans (uIcc_of_le hab ▸ hs).1, (uIcc_of_le hab ▸ hs).2.trans hb.2⟩
          exact hdt s hsT ▸ (cd2 (hf s hsT)).ut) intervalIntegrable_const).symm.trans
          (by simp [intervalIntegral.integral_zero])
      rw [intervalIntegral.integral_congr (g := fun _ ↦ 0) (fun t ht ↦ by
          rw [uIcc_of_le hT] at ht
          have hu0 := hzero u 0 t (left_mem_Icc.mpr hT) ht ht.1 (hu x₀ hx₀) fun s hs ↦
            (mul_eq_zero.mp (by simpa [hα0] using hbu s hs)).resolve_left hβ0
          have hl0 := hzero lam t T ht (right_mem_Icc.mpr hT) ht.2 (hlam x₀ hx₀) fun s hs ↦
            (mul_eq_zero.mp (by simpa [hα0] using hlam_t s hs)).resolve_left hβ0
          have h0 := (hicu x₀ hx₀).1; simp only [Pi.zero_apply] at h0
          have hu' : u x₀ t = 0 := by linarith
          have hl' : lam x₀ t = 0 := by linarith [(hfclam x₀ hx₀).1]
          simp [hu', hl']), intervalIntegral.integral_zero]
    · have hid : ∀ t ∈ [[(0 : ℝ), T]], HasDerivAt (fun s ↦ (β / α) * (u x₀ s * lam x₀ s))
          (u x₀ t * dx lam x₀ t - lam x₀ t * dx u x₀ t) t := fun t ht ↦ by
        rw [uIcc_of_le hT] at ht
        have hdxu : dx u x₀ t = -(β / α) * dt u x₀ t := by field_simp [hα0]; linarith [hbu t ht]
        have hdxl : dx lam x₀ t = (β / α) * dt lam x₀ t := by
          field_simp [hα0]; linarith [hlam_t t ht]
        exact (((cd2 (hu x₀ hx₀ t ht)).ut.mul
          (cd2 (hlam x₀ hx₀ t ht)).ut).const_mul (β / α)).congr_deriv (by rw [hdxu, hdxl]; ring)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hid (iB x₀ hx₀), (hfclam x₀ hx₀).1,
        mul_zero, mul_zero, (hicu x₀ hx₀).1, Pi.zero_apply, zero_mul, mul_zero, sub_self]
  rw [intervalIntegral.integral_sub (iB xR (right_mem_Icc.mpr hx.le))
      (iB xL (left_mem_Icc.mpr hx.le)),
    hbnd_van xR αR βR (right_mem_Icc.mpr hx.le) hαβ.2.1 (fun t ht ↦ (hbcu t ht).2)
      (fun τ hτ ↦ (hbclam τ hτ).2),
    hbnd_van xL αL βL (left_mem_Icc.mpr hx.le) hαβ.1 (fun t ht ↦ (hbcu t ht).1)
      (fun τ hτ ↦ (hbclam τ hτ).1), sub_self] at hlag; linarith
private lemma dtt_timeRev_eq {T : ℝ} {lam : ℝ → ℝ → ℝ} {x τ : ℝ}
    (h : ∀ s, ContDiffAt ℝ 2 (Function.uncurry lam) (x, s)) :
    dtt (timeRev T lam) x τ = dtt lam x (T - τ) := by
  rw [dtt_def, show dt (timeRev T lam) x = fun q ↦ -dt lam x (T - q) from
    funext fun q ↦ dt_timeRev_eq (h (T - q))]
  exact (((cd2 (h (T - τ))).dtt_.comp τ
    ((hasDerivAt_const τ T).sub (hasDerivAt_id τ))).neg.congr_deriv (by ring)).deriv
private lemma contWaveOp_add_smul {c σ : ℝ → ℝ} {u δu : ℝ → ℝ → ℝ} {x t : ℝ} (ε : ℝ)
    (hu : ContDiffAt ℝ 2 (Function.uncurry u) (x, t))
    (hδ : ContDiffAt ℝ 2 (Function.uncurry δu) (x, t))
    (hu_t : ∀ s, ContDiffAt ℝ 2 (Function.uncurry u) (x, s))
    (hδ_t : ∀ s, ContDiffAt ℝ 2 (Function.uncurry δu) (x, s))
    (hu_x : ∀ y, ContDiffAt ℝ 2 (Function.uncurry u) (y, t))
    (hδ_x : ∀ y, ContDiffAt ℝ 2 (Function.uncurry δu) (y, t)) :
    contWaveOp c σ (fun y s ↦ u y s + ε * δu y s) x t =
      contWaveOp c σ u x t + ε * contWaveOp c σ δu x t := by
  have hdt : ∀ s, dt (fun y q ↦ u y q + ε * δu y q) x s = dt u x s + ε * dt δu x s := fun s ↦ by
    rw [dt_def]
    exact ((cd2 (hu_t s)).ut.add ((cd2 (hδ_t s)).ut.const_mul ε)).deriv
  have hdtt : dtt (fun y q ↦ u y q + ε * δu y q) x t = dtt u x t + ε * dtt δu x t := by
    rw [dtt_def, show dt (fun y q ↦ u y q + ε * δu y q) x = fun s ↦ dt u x s + ε * dt δu x s from
      funext hdt]
    exact ((cd2 hu).dtt_.add ((cd2 hδ).dtt_.const_mul ε)).deriv
  have hdx : ∀ y, dx (fun z q ↦ u z q + ε * δu z q) y t = dx u y t + ε * dx δu y t := fun y ↦ by
    rw [dx_def]
    exact ((cd2 (hu_x y)).ux.add ((cd2 (hδ_x y)).ux.const_mul ε)).deriv
  have hdxx : dxx (fun z q ↦ u z q + ε * δu z q) x t = dxx u x t + ε * dxx δu x t := by
    rw [dxx_def, show (fun y ↦ dx (fun z q ↦ u z q + ε * δu z q) y t) =
        fun y ↦ dx u y t + ε * dx δu y t from funext hdx]
    exact ((cd2 hu).dxx_.add ((cd2 hδ).dxx_.const_mul ε)).deriv
  simp only [contWaveOp_def, hdt t, hdtt, hdxx]; ring
/-- **Section 2.2 (Continuous Lagrangian first variation)**: when `lam` satisfies the homogeneous
terminal and boundary conditions and `timeRev T lam` solves the continuous adjoint IBVP with
forcing `gradJ`, the first variation of `contLagrangian` in an admissible perturbation `δu`
vanishes. -/
theorem cont_lagrangian_first_variation {xL xR T αL βL αR βR : ℝ} {c σ : ℝ → ℝ}
    {S u δu lam gradJ : ℝ → ℝ → ℝ} {J : ℝ → ℝ} (hx : xL < xR) (hT : 0 ≤ T)
    (hu : ContDiff ℝ 2 (Function.uncurry u)) (hδu : ContDiff ℝ 2 (Function.uncurry δu))
    (hlam : ContDiff ℝ 2 (Function.uncurry lam))
    (hc : ContinuousOn c (Set.Icc xL xR)) (hc_ne : ∀ x ∈ Set.Icc xL xR, c x ≠ 0)
    (hσ : ContinuousOn σ (Set.Icc xL xR))
    (hS : ContinuousOn (fun p : ℝ × ℝ ↦ S p.2 p.1) (Set.Icc 0 T ×ˢ Set.Icc xL xR))
    (hicδ : HasContICs xL xR 0 0 δu) (hfclam : HasContAdjointFCs xL xR T lam)
    (hbcδ : HasContBCs xL xR T αL βL αR βR 0 0 δu)
    (hbclam : HasContAdjointBCs xL xR T αL βL αR βR (timeRev T lam))
    (hαβ : IsAdmissibleBC αL βL αR βR)
    (hadj : IsContAdjointEq xL xR T c σ gradJ (timeRev T lam))
    (hJ : HasDerivAt J
      (∫ t in (0 : ℝ)..T, contInner xL xR (fun x ↦ δu x t) (fun x ↦ gradJ x (T - t))) 0) :
    HasDerivAt (fun ε ↦ contLagrangian xL xR T c σ S (fun x t ↦ u x t + ε * δu x t) lam (J ε))
      0 0 := by
  have hcinv : ContinuousOn (fun p : ℝ × ℝ ↦ (c p.2)⁻¹) (Set.Icc 0 T ×ˢ Set.Icc xL xR) :=
    (hc.inv₀ hc_ne).comp continuousOn_snd fun _ hp ↦ hp.2
  have hσc : ContinuousOn (fun p : ℝ × ℝ ↦ σ p.2 / c p.2) (Set.Icc 0 T ×ˢ Set.Icc xL xR) :=
    (hσ.div hc hc_ne).comp continuousOn_snd fun _ hp ↦ hp.2
  have hclam : ContinuousOn (fun p : ℝ × ℝ ↦ lam p.2 p.1) (Set.Icc 0 T ×ˢ Set.Icc xL xR) :=
    continuousOn_swap fun x _ t _ ↦ hlam.contDiffAt.continuousAt
  have hop_cont : ∀ f : ℝ → ℝ → ℝ, ContDiff ℝ 2 (Function.uncurry f) →
      ContinuousOn (fun p : ℝ × ℝ ↦ contWaveOp c σ f p.2 p.1)
        (Set.Icc 0 T ×ˢ Set.Icc xL xR) := fun f hf ↦ by
    have hdt : ContinuousOn (fun p : ℝ × ℝ ↦ dt f p.2 p.1) (Set.Icc 0 T ×ˢ Set.Icc xL xR) :=
      continuousOn_swap fun x _ t _ ↦ (cd2 (hf.contDiffAt (x := (x, t)))).cdt
    have hdtt : ContinuousOn (fun p : ℝ × ℝ ↦ dtt f p.2 p.1) (Set.Icc 0 T ×ˢ Set.Icc xL xR) :=
      continuousOn_swap fun x _ t _ ↦ (cd2 (hf.contDiffAt (x := (x, t)))).cdtt
    have hdxx : ContinuousOn (fun p : ℝ × ℝ ↦ dxx f p.2 p.1) (Set.Icc 0 T ×ˢ Set.Icc xL xR) :=
      continuousOn_swap fun x _ t _ ↦ (cd2 (hf.contDiffAt (x := (x, t)))).cdxx
    exact (((hcinv.pow 2).mul hdtt).add ((hσc.pow 2).mul hdt)).sub hdxx
  have hA_c : ContinuousOn (fun p : ℝ × ℝ ↦ lam p.2 p.1 * (contWaveOp c σ u p.2 p.1 -
      (c p.2)⁻¹ ^ 2 * S p.2 p.1)) (Set.Icc 0 T ×ˢ Set.Icc xL xR) :=
    hclam.mul ((hop_cont u hu).sub ((hcinv.pow 2).mul hS))
  have hB_c : ContinuousOn (fun p : ℝ × ℝ ↦ lam p.2 p.1 * contWaveOp c σ δu p.2 p.1)
      (Set.Icc 0 T ×ˢ Set.Icc xL xR) :=
    hclam.mul (hop_cont δu hδu)
  have hsplit : ∀ ε : ℝ, contLagrangian xL xR T c σ S (fun x t ↦ u x t + ε * δu x t) lam (J ε) =
      J ε + (∫ t in (0 : ℝ)..T, contInner xL xR (fun x ↦ lam x t)
        (fun x ↦ contWaveOp c σ u x t - (c x)⁻¹ ^ 2 * S x t)) +
      ε * (∫ t in (0 : ℝ)..T, contInner xL xR (fun x ↦ lam x t)
        (fun x ↦ contWaveOp c σ δu x t)) := fun ε ↦ by
    unfold contLagrangian
    have hpt : ∀ t ∈ [[(0 : ℝ), T]],
        contInner xL xR (fun x ↦ lam x t)
          (fun x ↦ contWaveOp c σ (fun y s ↦ u y s + ε * δu y s) x t - (c x)⁻¹ ^ 2 * S x t) =
        contInner xL xR (fun x ↦ lam x t) (fun x ↦ contWaveOp c σ u x t - (c x)⁻¹ ^ 2 * S x t) +
        ε * contInner xL xR (fun x ↦ lam x t) (fun x ↦ contWaveOp c σ δu x t) := fun t ht ↦ by
      rw [uIcc_of_le hT] at ht
      simp only [contInner_def]
      have hsubA : IntervalIntegrable (fun x ↦ lam x t * (contWaveOp c σ u x t -
          (c x)⁻¹ ^ 2 * S x t)) volume xL xR :=
        (hA_c.comp (continuousOn_const.prodMk continuousOn_id)
          fun _ h ↦ ⟨ht, h⟩).intervalIntegrable_of_Icc hx.le
      have hsubB : IntervalIntegrable (fun x ↦ lam x t * contWaveOp c σ δu x t) volume xL xR :=
        (hB_c.comp (continuousOn_const.prodMk continuousOn_id)
          fun _ h ↦ ⟨ht, h⟩).intervalIntegrable_of_Icc hx.le
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add hsubA
        (hsubB.const_mul ε)]
      refine intervalIntegral.integral_congr fun x _ ↦ ?_
      rw [contWaveOp_add_smul ε hu.contDiffAt hδu.contDiffAt (fun _ ↦ hu.contDiffAt)
        (fun _ ↦ hδu.contDiffAt) (fun _ ↦ hu.contDiffAt) (fun _ ↦ hδu.contDiffAt)]; ring
    rw [intervalIntegral.integral_congr hpt]
    simp only [contInner_def]
    rw [intervalIntegral.integral_add
      ((continuousOn_intervalIntegral hx.le hA_c).intervalIntegrable_of_Icc hT)
      (((continuousOn_intervalIntegral hx.le hB_c).intervalIntegrable_of_Icc hT).const_mul ε),
      intervalIntegral.integral_const_mul]; ring
  have hlag := cont_lagrange_identity_homogeneous hx hT (fun _ _ _ _ ↦ hδu.contDiffAt)
    (fun _ _ _ _ ↦ hlam.contDiffAt) hc hc_ne hσ hicδ hfclam hbcδ hbclam hαβ
  have hback : ∫ t in (0 : ℝ)..T, contInner xL xR (fun x ↦ δu x t)
        (fun x ↦ contBackAdjointOp c σ lam x t) =
      -(∫ t in (0 : ℝ)..T, contInner xL xR (fun x ↦ δu x t) (fun x ↦ gradJ x (T - t))) := by
    rw [← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [uIcc_of_le hT] at ht; simp only [contInner_def, ← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun x hx' ↦ ?_
    rw [uIcc_of_le hx.le] at hx'
    have hτ : T - t ∈ Set.Icc 0 T := ⟨sub_nonneg.mpr ht.2, sub_le_self T ht.1⟩
    have heq := hadj x hx' (T - t) hτ
    have hdt := dt_timeRev_eq (x := x) (τ := T - t) (hlam.contDiffAt (x := (x, T - (T - t))))
    have hdtt := dtt_timeRev_eq (T := T) (x := x) (τ := T - t) fun s ↦ hlam.contDiffAt
    have hdxx : dxx (timeRev T lam) x (T - t) = dxx lam x t := by
      simp [dxx_def, dx_def, timeRev_def, sub_sub_cancel]
    rw [sub_sub_cancel] at hdt hdtt
    rw [hdt, hdtt, hdxx] at heq
    have hcx := hc_ne x hx'
    have hval : contBackAdjointOp c σ lam x t = -gradJ x (T - t) := by
      rw [contBackAdjointOp_def]; field_simp [hcx]; linarith
    rw [hval]; ring
  rw [show (fun ε ↦ contLagrangian xL xR T c σ S (fun x t ↦ u x t + ε * δu x t) lam (J ε)) =
      fun ε ↦ J ε + (∫ t in (0 : ℝ)..T, contInner xL xR (fun x ↦ lam x t)
        (fun x ↦ contWaveOp c σ u x t - (c x)⁻¹ ^ 2 * S x t)) +
      ε * (∫ t in (0 : ℝ)..T, contInner xL xR (fun x ↦ lam x t)
        (fun x ↦ contWaveOp c σ δu x t)) from funext hsplit]
  exact (((hJ.add (hasDerivAt_const (0 : ℝ) _)).add
    ((hasDerivAt_id (0 : ℝ)).mul_const _))).congr_deriv (by rw [hlag, hback]; ring)
private lemma contNorm_inv_c_neg_c2_eq {xL xR : ℝ} (hx : xL ≤ xR) {c f : ℝ → ℝ}
    (hc_ne : ∀ x ∈ Set.Icc xL xR, c x ≠ 0) :
    contNorm xL xR (fun x ↦ (c x)⁻¹ * (-(c x) ^ 2 * f x)) = contNorm xL xR (fun x ↦ c x * f x) := by
  simp only [contNorm_def, contNormSq_def, contInner_def]; congr 1
  exact intervalIntegral.integral_congr fun x hx' ↦ by field_simp [hc_ne x (uIcc_of_le hx ▸ hx')]
/-- Energy balance for the homogeneous adjoint IBVP (`J' = 0`). -/
theorem cont_adjoint_energy_conservation {xL xR T αL βL αR βR : ℝ} {c σ : ℝ → ℝ}
    {lamBar : ℝ → ℝ → ℝ} (hx : xL < xR)
    (hlam : ∀ x ∈ Set.Icc xL xR, ∀ τ ∈ Set.Icc 0 T, ContDiffAt ℝ 2 (Function.uncurry lamBar) (x, τ))
    (hc_cont : ContinuousOn c (Set.Icc xL xR)) (hc_ne : ∀ x ∈ Set.Icc xL xR, c x ≠ 0)
    (hσ_cont : ContinuousOn σ (Set.Icc xL xR)) (hadj : IsContAdjointEq xL xR T c σ 0 lamBar)
    (hbc : HasContAdjointBCs xL xR T αL βL αR βR lamBar) (hαβ : IsAdmissibleBC αL βL αR βR) :
    ∀ τ ∈ Set.Icc 0 T, contAdjointEnergy xL xR c lamBar τ + ∫ s in (0 : ℝ)..τ,
        (contNormSq xL xR (fun x ↦ (σ x / c x) * dt lamBar x s) +
          contAdjointBT αL βL αR βR xL xR lamBar s) = contAdjointEnergy xL xR c lamBar 0 :=
  cont_energy_conservation hx hlam hc_cont hc_ne hσ_cont (fun x hx' τ hτ' ↦ by
    simpa using (isContAdjointEq_iff_isContWaveEq xL xR T c σ 0 lamBar).mp hadj x hx' τ hτ') hbc hαβ
/-- Repaired sharp damped energy estimate for the adjoint IBVP with `c * gradJ` in the forcing
norm. -/
theorem cont_adjoint_damped_bound_sharp {xL xR T αL βL αR βR : ℝ} {c σ : ℝ → ℝ}
    {gradJ lamBar : ℝ → ℝ → ℝ} (hx : xL < xR)
    (hlam : ∀ x ∈ Set.Icc xL xR, ∀ τ ∈ Set.Icc 0 T, ContDiffAt ℝ 2 (Function.uncurry lamBar) (x, τ))
    (hc_cont : ContinuousOn c (Set.Icc xL xR)) (hc_ne : ∀ x ∈ Set.Icc xL xR, c x ≠ 0)
    (hσ_cont : ContinuousOn σ (Set.Icc xL xR)) (hσ_ne : ∀ x ∈ Set.Icc xL xR, σ x ≠ 0)
    (hadj : IsContAdjointEq xL xR T c σ gradJ lamBar)
    (hbc : HasContAdjointBCs xL xR T αL βL αR βR lamBar) (hαβ : IsAdmissibleBC αL βL αR βR) :
    let δ := 2 * sInf ((fun x ↦ (σ x) ^ 2) '' Set.Icc xL xR)
    0 < δ ∧ ∀ τ ∈ Set.Icc 0 T, contAdjointEnergy xL xR c lamBar τ +
        ∫ s in (0 : ℝ)..τ, contAdjointBT αL βL αR βR xL xR lamBar s ≤
      contAdjointEnergy xL xR c lamBar 0 +
        (2 * δ)⁻¹ * ∫ s in (0 : ℝ)..τ, (contNorm xL xR (fun x ↦ c x * gradJ x s)) ^ 2 :=
  let ⟨hδ, hb⟩ := cont_energy_damped_bound_sharp hx hlam hc_cont hc_ne hσ_cont hσ_ne
    ((isContAdjointEq_iff_isContWaveEq xL xR T c σ gradJ lamBar).mp hadj) hbc hαβ
  ⟨hδ, fun τ hτ ↦ by simpa only [contAdjointEnergy_def, contAdjointBT_def, div_eq_inv_mul,
    contNorm_inv_c_neg_c2_eq hx.le hc_ne] using hb τ hτ⟩
/-- Repaired damped energy estimate for the adjoint IBVP with `‖c * gradJ‖_{L^2(Ω)}` forcing. -/
theorem cont_adjoint_damped_bound {xL xR T αL βL αR βR : ℝ} {c σ : ℝ → ℝ}
    {gradJ lamBar : ℝ → ℝ → ℝ} (hx : xL < xR)
    (hlam : ∀ x ∈ Set.Icc xL xR, ∀ τ ∈ Set.Icc 0 T, ContDiffAt ℝ 2 (Function.uncurry lamBar) (x, τ))
    (hc_cont : ContinuousOn c (Set.Icc xL xR)) (hc_ne : ∀ x ∈ Set.Icc xL xR, c x ≠ 0)
    (hσ_cont : ContinuousOn σ (Set.Icc xL xR)) (hσ_ne : ∀ x ∈ Set.Icc xL xR, σ x ≠ 0)
    (hadj : IsContAdjointEq xL xR T c σ gradJ lamBar)
    (hbc : HasContAdjointBCs xL xR T αL βL αR βR lamBar) (hαβ : IsAdmissibleBC αL βL αR βR) :
    let δ := 2 * sInf ((fun x ↦ (σ x) ^ 2) '' Set.Icc xL xR)
    0 < δ ∧ ∀ τ ∈ Set.Icc 0 T, contAdjointEnergy xL xR c lamBar τ +
        ∫ s in (0 : ℝ)..τ, contAdjointBT αL βL αR βR xL xR lamBar s ≤
      contAdjointEnergy xL xR c lamBar 0 +
        δ⁻¹ * ∫ s in (0 : ℝ)..τ, (contNorm xL xR (fun x ↦ c x * gradJ x s)) ^ 2 :=
  let ⟨hδ, hb⟩ := cont_energy_damped_bound hx hlam hc_cont hc_ne hσ_cont hσ_ne
    ((isContAdjointEq_iff_isContWaveEq xL xR T c σ gradJ lamBar).mp hadj) hbc hαβ
  ⟨hδ, fun τ hτ ↦ by simpa only [contAdjointEnergy_def, contAdjointBT_def, div_eq_inv_mul,
    contNorm_inv_c_neg_c2_eq hx.le hc_ne] using hb τ hτ⟩
/-- Repaired square-root energy estimate for the adjoint IBVP with fixed dissipation rate `γ`. -/
theorem cont_adjoint_sqrt_energy_bound_of_rate {xL xR T αL βL αR βR : ℝ} {c σ : ℝ → ℝ}
    {gradJ lamBar : ℝ → ℝ → ℝ} {τ γ : ℝ} (hx : xL < xR)
    (hlam : ∀ x ∈ Set.Icc xL xR, ∀ τ ∈ Set.Icc 0 T, ContDiffAt ℝ 2 (Function.uncurry lamBar) (x, τ))
    (hc_cont : ContinuousOn c (Set.Icc xL xR)) (hc_ne : ∀ x ∈ Set.Icc xL xR, c x ≠ 0)
    (hσ_cont : ContinuousOn σ (Set.Icc xL xR)) (hadj : IsContAdjointEq xL xR T c σ gradJ lamBar)
    (hbc : HasContAdjointBCs xL xR T αL βL αR βR lamBar) (hαβ : IsAdmissibleBC αL βL αR βR)
    (hτ : τ ∈ Set.Icc 0 T) (hγ : ∀ s ∈ Set.Icc 0 τ, 2 * γ * contAdjointEnergy xL xR c lamBar s ≤
      contNormSq xL xR (fun x ↦ (σ x / c x) * dt lamBar x s) +
        contAdjointBT αL βL αR βR xL xR lamBar s) :
    Real.sqrt (contAdjointEnergy xL xR c lamBar τ) ≤
      Real.exp (-γ * τ) * (Real.sqrt (contAdjointEnergy xL xR c lamBar 0) +
        ∫ s in (0 : ℝ)..τ, Real.exp (γ * s) * contNorm xL xR (fun x ↦ c x * gradJ x s)) := by
  simpa only [contAdjointEnergy_def, contNorm_inv_c_neg_c2_eq hx.le hc_ne] using
    cont_sqrt_energy_bound_of_rate hx hlam hc_cont hc_ne hσ_cont
      ((isContAdjointEq_iff_isContWaveEq xL xR T c σ gradJ lamBar).mp hadj) hbc hαβ hτ hγ
/-- Repaired square-root energy estimate for the adjoint IBVP with optimal dissipation rate `γ`. -/
theorem cont_adjoint_sqrt_energy_bound {xL xR T αL βL αR βR : ℝ} {c σ : ℝ → ℝ}
    {gradJ lamBar : ℝ → ℝ → ℝ} {τ : ℝ} (hx : xL < xR)
    (hlam : ∀ x ∈ Set.Icc xL xR, ∀ τ ∈ Set.Icc 0 T, ContDiffAt ℝ 2 (Function.uncurry lamBar) (x, τ))
    (hc_cont : ContinuousOn c (Set.Icc xL xR)) (hc_ne : ∀ x ∈ Set.Icc xL xR, c x ≠ 0)
    (hσ_cont : ContinuousOn σ (Set.Icc xL xR)) (hadj : IsContAdjointEq xL xR T c σ gradJ lamBar)
    (hbc : HasContAdjointBCs xL xR T αL βL αR βR lamBar) (hαβ : IsAdmissibleBC αL βL αR βR)
    (hτ : τ ∈ Set.Icc 0 T) :
    let γ := sInf ((fun s ↦ (contNormSq xL xR (fun x ↦ (σ x / c x) * dt lamBar x s) +
      contAdjointBT αL βL αR βR xL xR lamBar s) /
      (2 * contAdjointEnergy xL xR c lamBar s)) '' Set.Icc 0 τ)
    Real.sqrt (contAdjointEnergy xL xR c lamBar τ) ≤
      Real.exp (-γ * τ) * (Real.sqrt (contAdjointEnergy xL xR c lamBar 0) +
        ∫ s in (0 : ℝ)..τ, Real.exp (γ * s) * contNorm xL xR (fun x ↦ c x * gradJ x s)) := by
  simpa only [contAdjointEnergy_def, contAdjointBT_def,
    contNorm_inv_c_neg_c2_eq hx.le hc_ne] using cont_sqrt_energy_bound hx hlam hc_cont hc_ne
      hσ_cont ((isContAdjointEq_iff_isContWaveEq xL xR T c σ gradJ lamBar).mp hadj) hbc hαβ hτ
private lemma ex_lamBar_setup :
    IsContAdjointEq 0 1 1 (fun _ ↦ 10) (fun _ ↦ 1) (fun _ τ ↦ -(2 + 2 * τ) / 100)
      (fun _ τ ↦ τ ^ 2) ∧
    HasContAdjointBCs 0 1 1 1 0 1 0 (fun _ τ ↦ τ ^ 2) ∧ HasContAdjointICs 0 1 (fun _ τ ↦ τ ^ 2) ∧
    ∀ τ, contAdjointEnergy 0 1 (fun _ ↦ (10 : ℝ)) (fun _ s ↦ s ^ 2) τ = τ ^ 2 / 50 := by
  have hdt : ∀ x τ : ℝ, dt (fun _ s ↦ s ^ 2) x τ = 2 * τ := fun x τ ↦ by
    rw [dt_def, show (fun s : ℝ ↦ s ^ 2) = id * id from funext sq]
    exact (((hasDerivAt_id τ).mul (hasDerivAt_id τ)).congr_deriv
      (show 1 * id τ + id τ * 1 = 2 * τ by simp; ring)).deriv
  have hdtt : ∀ x τ : ℝ, dtt (fun _ s ↦ s ^ 2) x τ = 2 := fun x τ ↦ by
    rw [dtt_def, show (fun s ↦ dt (fun _ q ↦ q ^ 2) x s) = fun s ↦ 2 * s from funext (hdt x)]
    exact (((hasDerivAt_id τ).const_mul 2).congr_deriv (by ring)).deriv
  have hdx : ∀ x τ : ℝ, dx (fun _ s ↦ s ^ 2) x τ = 0 := fun x τ ↦ by
    rw [dx_def]; exact (hasDerivAt_const x (τ ^ 2)).deriv
  have hdxx : ∀ x τ : ℝ, dxx (fun _ s ↦ s ^ 2) x τ = 0 := fun x τ ↦ by
    rw [dxx_def, show (fun y ↦ dx (fun _ q ↦ q ^ 2) y τ) = fun _ ↦ 0 from funext fun y ↦ hdx y τ]
    exact (hasDerivAt_const x (0 : ℝ)).deriv
  refine ⟨fun x _ τ _ ↦ by simp only [hdtt, hdt, hdxx]; ring, fun τ _ ↦ by simp [hdx],
    fun x _ ↦ by simp [hdt], fun τ ↦ by
      simp only [contAdjointEnergy_def, contEnergy_def, contNormSq_def, contInner_def, hdt, hdx,
        intervalIntegral.integral_const, smul_eq_mul, sub_zero, one_mul]; ring⟩
private lemma ex_gradJ_norm {s : ℝ} (hs : s ∈ Set.Icc 0 (1 : ℝ)) :
    contNorm 0 1 (fun _ ↦ -(2 + 2 * s) / 100) = (2 + 2 * s) / 100 := by
  simp only [contNorm_def, contNormSq_def, contInner_def, intervalIntegral.integral_const,
    smul_eq_mul, sub_zero, one_mul]
  rw [← sq, Real.sqrt_sq_eq_abs, neg_div, abs_neg, abs_of_nonneg (by linarith [hs.1])]
/-- Counterexample showing the damped adjoint energy estimate fails without the `c` factor inside
the forcing norm (`c = 10`, `σ = 1`, `λ_bar(x, τ) = τ^2` on `[0, 1] × [0, 1]`). -/
theorem cont_adjoint_damped_bound_erratum_counterexample :
    let c : ℝ → ℝ := fun _ ↦ 10; let σ : ℝ → ℝ := fun _ ↦ 1
    let lamBar : ℝ → ℝ → ℝ := fun _ τ ↦ τ ^ 2; let gradJ : ℝ → ℝ → ℝ := fun _ τ ↦ -(2 + 2 * τ) / 100
    let δ := 2 * sInf ((fun x ↦ (σ x) ^ 2) '' Set.Icc (0 : ℝ) 1)
    (∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ τ ∈ Set.Icc (0 : ℝ) 1,
      ContDiffAt ℝ 2 (Function.uncurry lamBar) (x, τ)) ∧
    ContinuousOn c (Set.Icc 0 1) ∧ (∀ x ∈ Set.Icc (0 : ℝ) 1, c x ≠ 0) ∧
    ContinuousOn σ (Set.Icc 0 1) ∧ (∀ x ∈ Set.Icc (0 : ℝ) 1, σ x ≠ 0) ∧
    IsContAdjointEq 0 1 1 c σ gradJ lamBar ∧ HasContAdjointBCs 0 1 1 1 0 1 0 lamBar ∧
    HasContAdjointICs 0 1 lamBar ∧ IsAdmissibleBC 1 0 1 0 ∧ 0 < δ ∧
    ¬ (contAdjointEnergy 0 1 c lamBar 1 + ∫ s in (0 : ℝ)..1, contAdjointBT 1 0 1 0 0 1 lamBar s ≤
      contAdjointEnergy 0 1 c lamBar 0 +
        δ⁻¹ * ∫ s in (0 : ℝ)..1, (contNorm 0 1 (fun x ↦ gradJ x s)) ^ 2) := by
  have him : ((fun _ : ℝ ↦ (1 : ℝ) ^ 2) '' Set.Icc (0 : ℝ) 1) = {1} := by ext y; simp
  obtain ⟨hpde, hbc, hic, hen⟩ := ex_lamBar_setup
  refine ⟨fun _ _ _ _ ↦ (contDiff_snd.pow 2).contDiffAt, continuousOn_const, fun _ _ ↦ by norm_num,
    continuousOn_const, fun _ _ ↦ by norm_num, hpde, hbc, hic, by simp [IsAdmissibleBC_def],
    by rw [him, csInf_singleton]; norm_num, ?_⟩
  rw [him, csInf_singleton, hen 1, hen 0]
  have hbt : ∫ s in (0 : ℝ)..1, contAdjointBT 1 0 1 0 0 1 (fun _ q ↦ q ^ 2) s = 0 := by
    simp [contAdjointBT_def, contBT_def, contBTL_def, contBTR_def]
  have hi : IntervalIntegrable (fun s ↦ (contNorm 0 1 (fun _ ↦ -(2 + 2 * s) / 100)) ^ 2)
      volume 0 1 :=
    ((by fun_prop : Continuous fun s : ℝ ↦ ((2 + 2 * s) / 100) ^ 2).continuousOn.congr
      fun s hs ↦ by rw [ex_gradJ_norm hs]).intervalIntegrable_of_Icc zero_le_one
  have hgrad_le := intervalIntegral.integral_mono_on zero_le_one hi
    (intervalIntegrable_const (c := ((4 / 100 : ℝ) ^ 2)))
    fun s hs ↦ by rw [ex_gradJ_norm hs]; nlinarith [hs.1, hs.2]
  simp only [intervalIntegral.integral_const, smul_eq_mul, sub_zero, one_mul] at hgrad_le
  norm_num [hbt] at hgrad_le ⊢; linarith
/-- Counterexample showing the square-root adjoint energy estimate fails for every `γ ≥ 0` without
the `c` factor inside the forcing norm (`c = 10`, `σ = 1`, `λ_bar(x, τ) = τ^2` on `[0, 1]`). -/
theorem cont_adjoint_sqrt_energy_bound_erratum_counterexample :
    let c : ℝ → ℝ := fun _ ↦ 10; let σ : ℝ → ℝ := fun _ ↦ 1
    let lamBar : ℝ → ℝ → ℝ := fun _ τ ↦ τ ^ 2; let gradJ : ℝ → ℝ → ℝ := fun _ τ ↦ -(2 + 2 * τ) / 100
    IsContAdjointEq 0 1 1 c σ gradJ lamBar ∧ HasContAdjointBCs 0 1 1 1 0 1 0 lamBar ∧
    HasContAdjointICs 0 1 lamBar ∧ ∀ γ : ℝ, 0 ≤ γ →
      ¬ (Real.sqrt (contAdjointEnergy 0 1 c lamBar 1) ≤
        Real.exp (-γ * 1) * (Real.sqrt (contAdjointEnergy 0 1 c lamBar 0) +
          ∫ s in (0 : ℝ)..1, Real.exp (γ * s) * contNorm 0 1 (fun x ↦ gradJ x s))) := by
  obtain ⟨hpde, hbc, hic, hen⟩ := ex_lamBar_setup; refine ⟨hpde, hbc, hic, fun γ hγ hle ↦ ?_⟩
  have hle' : Real.sqrt (contAdjointEnergy 0 1 (fun _ ↦ 10) (fun _ s ↦ s ^ 2) 1) ≤
      Real.exp (-γ * 1) * (Real.sqrt (contAdjointEnergy 0 1 (fun _ ↦ 10) (fun _ s ↦ s ^ 2) 0) +
        ∫ s in (0 : ℝ)..1, Real.exp (γ * s) * contNorm 0 1 (fun _ ↦ -(2 + 2 * s) / 100)) := hle
  rw [hen 1, hen 0, show Real.sqrt ((1 : ℝ) ^ 2 / 50) = Real.sqrt (1 / 50) by norm_num,
    show Real.sqrt ((0 : ℝ) ^ 2 / 50) = 0 by norm_num, zero_add] at hle'
  have hi : IntervalIntegrable (fun s ↦ Real.exp (-γ * 1) *
      (Real.exp (γ * s) * contNorm 0 1 (fun _ ↦ -(2 + 2 * s) / 100))) volume 0 1 :=
    (((by fun_prop : Continuous fun s ↦ Real.exp (-γ * 1) *
      (Real.exp (γ * s) * ((2 + 2 * s) / 100))).continuousOn).congr fun s hs ↦ by
      rw [ex_gradJ_norm hs]).intervalIntegrable_of_Icc zero_le_one
  have h1 : Real.exp (-γ * 1) * ∫ s in (0 : ℝ)..1, Real.exp (γ * s) *
      contNorm 0 1 (fun _ ↦ -(2 + 2 * s) / 100) ≤ 4 / 100 := by
    rw [← intervalIntegral.integral_const_mul]
    simpa [intervalIntegral.integral_const] using intervalIntegral.integral_mono_on zero_le_one
      hi intervalIntegrable_const fun s hs ↦ by
        rw [ex_gradJ_norm hs, ← mul_assoc, ← Real.exp_add]
        have hexp : Real.exp (-γ * 1 + γ * s) ≤ 1 :=
          Real.exp_le_one_iff.mpr (by nlinarith [hs.2, hγ])
        nlinarith [Real.exp_nonneg (-γ * 1 + γ * s), hs.1, hs.2]
  have hsq2 := sq_le_sq' (by linarith [Real.sqrt_nonneg (1 / 50 : ℝ)]) (hle'.trans h1)
  rw [Real.sq_sqrt (by norm_num)] at hsq2; norm_num at hsq2

/-! ### Section 5: Appendix B exact 1D and 2D solutions and non-vacuity witness -/

/-- Exact temporal amplitude factor `φ(t, omega)` across all three discriminant regimes
(`omega > 0`, `omega = 0`, `omega < 0`). -/
@[expose, nolint defsWithUnderscore]
def exactSolPhi (σ omega t : ℝ) : ℝ := if 0 < omega then Real.cos (t / 2 * Real.sqrt omega) +
      σ ^ 2 / Real.sqrt omega * Real.sin (t / 2 * Real.sqrt omega)
  else if omega = 0 then 1 + σ ^ 2 / 2 * t else Real.cosh (t / 2 * Real.sqrt (-omega)) +
    σ ^ 2 / Real.sqrt (-omega) * Real.sinh (t / 2 * Real.sqrt (-omega))
/-- Exact 1D damped wave solution `u(x, t) = exp(-σ^2 t / 2) φ(t, 4c^2π^2 - σ^4) cos(π x)`. -/
@[expose, nolint defsWithUnderscore]
def exactSol1D (c σ x t : ℝ) : ℝ := Real.exp (-σ ^ 2 / 2 * t) *
  exactSolPhi σ (4 * c ^ 2 * Real.pi ^ 2 - σ ^ 4) t * Real.cos (Real.pi * x)
/-- Exact 2D damped wave solution `u(x, y, t)`. -/
@[expose, nolint defsWithUnderscore]
def exactSol2D (c σ x y t : ℝ) : ℝ := Real.exp (-σ ^ 2 / 2 * t) *
  exactSolPhi σ (8 * c ^ 2 * Real.pi ^ 2 - σ ^ 4) t *
    Real.cos (Real.pi * x) * Real.cos (Real.pi * y)
/-- Spectral verification of `exactSolPhi`: `C^2` regularity, `φ(0) = 1`, `φ'(0) = σ^2 / 2`,
and the harmonic ODE `φ'' + (omega / 4) φ = 0` in all three sign regimes. -/
theorem exactSolPhi_spec (σ omega : ℝ) :
    ContDiff ℝ 2 (exactSolPhi σ omega) ∧ exactSolPhi σ omega 0 = 1 ∧
      deriv (exactSolPhi σ omega) 0 = σ ^ 2 / 2 ∧
      ∀ t : ℝ, HasDerivAt (exactSolPhi σ omega) (deriv (exactSolPhi σ omega) t) t ∧
        HasDerivAt (deriv (exactSolPhi σ omega)) (-(omega / 4) * exactSolPhi σ omega t) t := by
  have ha : ∀ r t : ℝ, HasDerivAt (fun s : ℝ ↦ s / 2 * r) (r / 2) t := fun r t ↦ by
    simpa [div_eq_mul_inv, mul_comm, mul_assoc] using ((hasDerivAt_id t).div_const 2).mul_const r
  unfold exactSolPhi; split_ifs with hpos hzero
  · let r := Real.sqrt omega; have hr : r ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
    let ψ : ℝ → ℝ := fun t ↦ -(r / 2) * Real.sin (t / 2 * r) + σ ^ 2 / 2 * Real.cos (t / 2 * r)
    have hd1 : ∀ t, HasDerivAt (fun s ↦ Real.cos (s / 2 * r) + σ ^ 2 / r * Real.sin (s / 2 * r))
        (ψ t) t := fun t ↦ (((Real.hasDerivAt_cos (t / 2 * r)).comp t (ha r t)).add
      (((Real.hasDerivAt_sin (t / 2 * r)).comp t (ha r t)).const_mul (σ ^ 2 / r))).congr_deriv
      (by dsimp only [ψ]; field_simp [hr])
    have hd2 : ∀ t, HasDerivAt ψ (-(omega / 4) * (Real.cos (t / 2 * r) +
        σ ^ 2 / r * Real.sin (t / 2 * r))) t := fun t ↦
      ((((Real.hasDerivAt_sin (t / 2 * r)).comp t (ha r t)).const_mul (-(r / 2))).add
        (((Real.hasDerivAt_cos (t / 2 * r)).comp t (ha r t)).const_mul (σ ^ 2 / 2))).congr_deriv
        (by field_simp [hr]; rw [← Real.sq_sqrt hpos.le]; ring)
    have hder : deriv (fun s ↦ Real.cos (s / 2 * r) + σ ^ 2 / r * Real.sin (s / 2 * r)) = ψ :=
      funext fun t ↦ (hd1 t).deriv
    exact ⟨(Real.contDiff_cos.comp ((contDiff_id.div_const 2).mul contDiff_const)).add
        (contDiff_const.mul (Real.contDiff_sin.comp ((contDiff_id.div_const 2).mul
          contDiff_const))), by simp, by rw [hder]; simp [ψ],
      fun t ↦ by rw [hder]; exact ⟨hd1 t, hd2 t⟩⟩
  · have hder : deriv (fun s : ℝ ↦ 1 + σ ^ 2 / 2 * s) = fun _ ↦ σ ^ 2 / 2 := funext fun t ↦
      (((hasDerivAt_const t (1 : ℝ)).add ((hasDerivAt_id t).const_mul (σ ^ 2 / 2))).congr_deriv
        (by ring)).deriv
    exact ⟨contDiff_const.add (contDiff_const.mul contDiff_id), by simp, by simp [hder],
      fun t ↦ by rw [hder, hzero]; exact ⟨((hasDerivAt_const t (1 : ℝ)).add
        ((hasDerivAt_id t).const_mul (σ ^ 2 / 2))).congr_deriv (by ring),
        (hasDerivAt_const t (σ ^ 2 / 2)).congr_deriv (by ring)⟩⟩
  · have hneg : 0 < -omega :=
      lt_of_le_of_ne (neg_nonneg.mpr (not_lt.mp hpos)) (neg_ne_zero.mpr hzero).symm
    let r := Real.sqrt (-omega); have hr : r ≠ 0 := (Real.sqrt_pos.mpr hneg).ne'
    let ψ : ℝ → ℝ := fun t ↦ (r / 2) * Real.sinh (t / 2 * r) + σ ^ 2 / 2 * Real.cosh (t / 2 * r)
    have hd1 : ∀ t, HasDerivAt (fun s ↦ Real.cosh (s / 2 * r) + σ ^ 2 / r * Real.sinh (s / 2 * r))
        (ψ t) t := fun t ↦ (((Real.hasDerivAt_cosh (t / 2 * r)).comp t (ha r t)).add
      (((Real.hasDerivAt_sinh (t / 2 * r)).comp t (ha r t)).const_mul (σ ^ 2 / r))).congr_deriv
      (by dsimp only [ψ]; field_simp [hr])
    have hd2 : ∀ t, HasDerivAt ψ (-(omega / 4) * (Real.cosh (t / 2 * r) +
        σ ^ 2 / r * Real.sinh (t / 2 * r))) t := fun t ↦
      ((((Real.hasDerivAt_sinh (t / 2 * r)).comp t (ha r t)).const_mul (r / 2)).add
        (((Real.hasDerivAt_cosh (t / 2 * r)).comp t (ha r t)).const_mul (σ ^ 2 / 2))).congr_deriv
        (by field_simp [hr]; rw [show omega = -r ^ 2 by linarith [Real.sq_sqrt hneg.le] ]; ring)
    have hder : deriv (fun s ↦ Real.cosh (s / 2 * r) + σ ^ 2 / r * Real.sinh (s / 2 * r)) = ψ :=
      funext fun t ↦ (hd1 t).deriv
    exact ⟨(Real.contDiff_cosh.comp ((contDiff_id.div_const 2).mul contDiff_const)).add
        (contDiff_const.mul (Real.contDiff_sinh.comp ((contDiff_id.div_const 2).mul
          contDiff_const))), by simp, by rw [hder]; simp [ψ],
      fun t ↦ by rw [hder]; exact ⟨hd1 t, hd2 t⟩⟩
private lemma exactTime_ode (σ omega : ℝ) :
    let Tfun : ℝ → ℝ := fun t ↦ Real.exp (-σ ^ 2 / 2 * t) * exactSolPhi σ omega t
    Tfun 0 = 1 ∧ deriv Tfun 0 = 0 ∧ ∀ t : ℝ, HasDerivAt Tfun (deriv Tfun t) t ∧
      HasDerivAt (deriv Tfun) (-((omega + σ ^ 4) / 4) * Tfun t - σ ^ 2 * deriv Tfun t) t := by
  obtain ⟨_, hφ0, hφ'0, hφ⟩ := exactSolPhi_spec σ omega; intro Tfun
  let E : ℝ → ℝ := fun t ↦ Real.exp (-σ ^ 2 / 2 * t)
  let ψ : ℝ → ℝ := fun t ↦ E t * (deriv (exactSolPhi σ omega) t - σ ^ 2 / 2 * exactSolPhi σ omega t)
  have hE : ∀ t, HasDerivAt E (-σ ^ 2 / 2 * E t) t := fun t ↦ by
    simpa [E, mul_comm] using ((hasDerivAt_id t).const_mul (-σ ^ 2 / 2)).exp
  have hT1 : ∀ t, HasDerivAt Tfun (ψ t) t := fun t ↦
    ((hE t).mul (hφ t).1).congr_deriv (by dsimp only [ψ, E]; ring)
  have hder : deriv Tfun = ψ := funext fun t ↦ (hT1 t).deriv
  refine ⟨by simp [Tfun, hφ0], by rw [hder]; simp [ψ, E, hφ0, hφ'0], fun t ↦ ?_⟩
  rw [hder]; exact ⟨hT1 t, ((hE t).mul ((hφ t).2.sub ((hφ t).1.const_mul (σ ^ 2 / 2)))).congr_deriv
    (by dsimp only [Tfun, ψ, E, Pi.sub_apply]; ring)⟩
private lemma hasDerivAt_const_cos_pi (a x : ℝ) :
    HasDerivAt (fun z ↦ a * Real.cos (Real.pi * z)) (-a * Real.pi * Real.sin (Real.pi * x)) x :=
  (((Real.hasDerivAt_cos (Real.pi * x)).comp x ((hasDerivAt_id x).const_mul Real.pi)).const_mul
    a).congr_deriv (by ring)
private lemma hasDerivAt_const_sin_pi (a x : ℝ) :
    HasDerivAt (fun z ↦ a * Real.sin (Real.pi * z)) (a * Real.pi * Real.cos (Real.pi * x)) x :=
  (((Real.hasDerivAt_sin (Real.pi * x)).comp x ((hasDerivAt_id x).const_mul Real.pi)).const_mul
    a).congr_deriv (by ring)
private lemma exactSol1D_dx (c σ x t : ℝ) : dx (exactSol1D c σ) x t =
    -(Real.exp (-σ ^ 2 / 2 * t) * exactSolPhi σ (4 * c ^ 2 * Real.pi ^ 2 - σ ^ 4) t *
      Real.pi) * Real.sin (Real.pi * x) := by
  rw [dx_def]; unfold exactSol1D; rw [(hasDerivAt_const_cos_pi _ x).deriv]; ring
/-- Smoothness of the exact 1D solution `exactSol1D c σ`. -/
theorem contDiff_exactSol1D (c σ : ℝ) : ContDiff ℝ 2 (Function.uncurry (exactSol1D c σ)) :=
  (((Real.contDiff_exp.comp (contDiff_const.mul contDiff_snd)).mul
    ((exactSolPhi_spec σ (4 * c ^ 2 * Real.pi ^ 2 - σ ^ 4)).1.comp contDiff_snd)).mul
    (Real.contDiff_cos.comp (contDiff_const.mul contDiff_fst)))
/-- The exact 1D solution satisfies the homogeneous damped wave PDE on `[-1, 1] × [0, T]`. -/
theorem exactSol1D_isContWaveEq (c σ T : ℝ) :
    IsContWaveEq (-1) 1 T (fun _ ↦ c) (fun _ ↦ σ) 0 (exactSol1D c σ) := by
  obtain ⟨_, _, hT⟩ := exactTime_ode σ (4 * c ^ 2 * Real.pi ^ 2 - σ ^ 4); intro x _ t _
  have hdt : dt (exactSol1D c σ) x = fun s ↦ deriv (fun q ↦ Real.exp (-σ ^ 2 / 2 * q) *
      exactSolPhi σ (4 * c ^ 2 * Real.pi ^ 2 - σ ^ 4) q) s * Real.cos (Real.pi * x) :=
    funext fun s ↦ by rw [dt_def]; exact ((hT s).1.mul_const (Real.cos (Real.pi * x))).deriv
  have hdtt : dtt (exactSol1D c σ) x t = (-((4 * c ^ 2 * Real.pi ^ 2) / 4) *
      (Real.exp (-σ ^ 2 / 2 * t) * exactSolPhi σ (4 * c ^ 2 * Real.pi ^ 2 - σ ^ 4) t) -
      σ ^ 2 * deriv (fun q ↦ Real.exp (-σ ^ 2 / 2 * q) *
        exactSolPhi σ (4 * c ^ 2 * Real.pi ^ 2 - σ ^ 4) q) t) * Real.cos (Real.pi * x) := by
    rw [dtt_def, hdt]; simpa [show 4 * c ^ 2 * Real.pi ^ 2 - σ ^ 4 + σ ^ 4 =
      4 * c ^ 2 * Real.pi ^ 2 by ring] using (((hT t).2).mul_const (Real.cos (Real.pi * x))).deriv
  have hdxx : dxx (exactSol1D c σ) x t = (Real.exp (-σ ^ 2 / 2 * t) *
      exactSolPhi σ (4 * c ^ 2 * Real.pi ^ 2 - σ ^ 4) t) *
        (-Real.pi ^ 2 * Real.cos (Real.pi * x)) := by
    rw [dxx_def, show (fun y ↦ dx (exactSol1D c σ) y t) = _ from funext fun y ↦
      exactSol1D_dx c σ y t, (hasDerivAt_const_sin_pi _ x).deriv]; ring
  rw [hdtt, hdt, hdxx]; simp only [Pi.zero_apply]; ring
/-- The exact 1D solution satisfies homogeneous Neumann BCs on `[-1, 1]`. -/
theorem exactSol1D_hasContBCs (c σ T : ℝ) : HasContBCs (-1) 1 T 1 0 1 0 0 0 (exactSol1D c σ) :=
  fun t _ ↦ by simp [exactSol1D_dx, Real.sin_neg, Real.sin_pi]
/-- The exact 1D solution satisfies `u(x, 0) = cos(π x)` and `u_t(x, 0) = 0`. -/
theorem exactSol1D_hasContICs (c σ : ℝ) :
    HasContICs (-1) 1 (fun x ↦ Real.cos (Real.pi * x)) 0 (exactSol1D c σ) := fun x _ ↦ by
  obtain ⟨_, h'0, hT⟩ := exactTime_ode σ (4 * c ^ 2 * Real.pi ^ 2 - σ ^ 4)
  refine ⟨by simp [exactSol1D, (exactSolPhi_spec σ _).2.1], ?_⟩
  rw [dt_def, show (fun s ↦ exactSol1D c σ x s) = fun s ↦ (Real.exp (-σ ^ 2 / 2 * s) *
      exactSolPhi σ (4 * c ^ 2 * Real.pi ^ 2 - σ ^ 4) s) * Real.cos (Real.pi * x) from rfl,
    ((hT 0).1.mul_const (Real.cos (Real.pi * x))).deriv]; simp [h'0]
private lemma exactSol2D_dx (c σ x y t : ℝ) : deriv (fun w ↦ exactSol2D c σ w y t) x =
    -(Real.exp (-σ ^ 2 / 2 * t) * exactSolPhi σ (8 * c ^ 2 * Real.pi ^ 2 - σ ^ 4) t *
      Real.cos (Real.pi * y)) * Real.pi * Real.sin (Real.pi * x) := by
  rw [show (fun w ↦ exactSol2D c σ w y t) = fun w ↦ (Real.exp (-σ ^ 2 / 2 * t) *
      exactSolPhi σ (8 * c ^ 2 * Real.pi ^ 2 - σ ^ 4) t * Real.cos (Real.pi * y)) *
      Real.cos (Real.pi * w) from funext fun _ ↦ by simp [exactSol2D]; ring]
  exact (hasDerivAt_const_cos_pi _ x).deriv
private lemma exactSol2D_dy (c σ x y t : ℝ) : deriv (fun w ↦ exactSol2D c σ x w t) y =
    -(Real.exp (-σ ^ 2 / 2 * t) * exactSolPhi σ (8 * c ^ 2 * Real.pi ^ 2 - σ ^ 4) t *
      Real.cos (Real.pi * x)) * Real.pi * Real.sin (Real.pi * y) := by
  rw [show (fun w ↦ exactSol2D c σ x w t) = fun w ↦ (Real.exp (-σ ^ 2 / 2 * t) *
      exactSolPhi σ (8 * c ^ 2 * Real.pi ^ 2 - σ ^ 4) t * Real.cos (Real.pi * x)) *
      Real.cos (Real.pi * w) from funext fun _ ↦ by simp [exactSol2D] ]
  exact (hasDerivAt_const_cos_pi _ y).deriv
/-- The exact 2D solution satisfies the 2D damped wave equation `u_tt + σ^2 u_t = c^2 Δu`. -/
theorem exactSol2D_wave2D (c σ x y t : ℝ) :
    deriv (fun s ↦ deriv (fun q ↦ exactSol2D c σ x y q) s) t +
        σ ^ 2 * deriv (fun s ↦ exactSol2D c σ x y s) t =
      c ^ 2 * (deriv (fun z ↦ deriv (fun w ↦ exactSol2D c σ w y t) z) x +
        deriv (fun z ↦ deriv (fun w ↦ exactSol2D c σ x w t) z) y) := by
  obtain ⟨_, _, hT⟩ := exactTime_ode σ (8 * c ^ 2 * Real.pi ^ 2 - σ ^ 4)
  let A := Real.exp (-σ ^ 2 / 2 * t) * exactSolPhi σ (8 * c ^ 2 * Real.pi ^ 2 - σ ^ 4) t
  have hdt_fn : (fun s ↦ deriv (fun q ↦ exactSol2D c σ x y q) s) = fun s ↦
      deriv (fun q ↦ Real.exp (-σ ^ 2 / 2 * q) *
        exactSolPhi σ (8 * c ^ 2 * Real.pi ^ 2 - σ ^ 4) q) s *
        (Real.cos (Real.pi * x) * Real.cos (Real.pi * y)) := funext fun s ↦ by
    simpa [exactSol2D, mul_assoc] using
      (((hT s).1.mul_const (Real.cos (Real.pi * x) * Real.cos (Real.pi * y)))).deriv
  have hdtt : deriv (fun s ↦ deriv (fun q ↦ exactSol2D c σ x y q) s) t =
      (-((8 * c ^ 2 * Real.pi ^ 2) / 4) * A - σ ^ 2 * deriv (fun q ↦ Real.exp (-σ ^ 2 / 2 * q) *
        exactSolPhi σ (8 * c ^ 2 * Real.pi ^ 2 - σ ^ 4) q) t) *
        (Real.cos (Real.pi * x) * Real.cos (Real.pi * y)) := by
    rw [hdt_fn]; simpa [A, show 8 * c ^ 2 * Real.pi ^ 2 - σ ^ 4 + σ ^ 4 = 8 * c ^ 2 * Real.pi ^ 2
      by ring] using (((hT t).2).mul_const (Real.cos (Real.pi * x) * Real.cos (Real.pi * y))).deriv
  rw [hdtt, congr_fun hdt_fn t, show deriv (fun z ↦ deriv (fun w ↦ exactSol2D c σ w y t) z) x =
      A * Real.cos (Real.pi * y) * (-Real.pi ^ 2 * Real.cos (Real.pi * x)) by
    rw [show (fun z ↦ deriv (fun w ↦ exactSol2D c σ w y t) z) = _ from funext fun z ↦
      exactSol2D_dx c σ z y t, (hasDerivAt_const_sin_pi _ x).deriv]; ring,
    show deriv (fun z ↦ deriv (fun w ↦ exactSol2D c σ x w t) z) y =
      A * Real.cos (Real.pi * x) * (-Real.pi ^ 2 * Real.cos (Real.pi * y)) by
    rw [show (fun z ↦ deriv (fun w ↦ exactSol2D c σ x w t) z) = _ from funext fun z ↦
      exactSol2D_dy c σ x z t, (hasDerivAt_const_sin_pi _ y).deriv]; ring]; ring
/-- Homogeneous Neumann boundary conditions for `exactSol2D` on `∂([-1, 1]^2)`. -/
theorem exactSol2D_neumann_bcs (c σ x y t : ℝ) :
    deriv (fun z ↦ exactSol2D c σ z y t) (-1) = 0 ∧ deriv (fun z ↦ exactSol2D c σ z y t) 1 = 0 ∧
      deriv (fun z ↦ exactSol2D c σ x z t) (-1) = 0 ∧
      deriv (fun z ↦ exactSol2D c σ x z t) 1 = 0 := by
  simp [exactSol2D_dx, exactSol2D_dy, Real.sin_neg, Real.sin_pi]
/-- Initial conditions `u(x, y, 0) = cos(π x) cos(π y)` and `u_t(x, y, 0) = 0` for
`exactSol2D`. -/
theorem exactSol2D_ics (c σ x y : ℝ) :
    exactSol2D c σ x y 0 = Real.cos (Real.pi * x) * Real.cos (Real.pi * y) ∧
      deriv (fun s ↦ exactSol2D c σ x y s) 0 = 0 := by
  obtain ⟨_, h'0, hT⟩ := exactTime_ode σ (8 * c ^ 2 * Real.pi ^ 2 - σ ^ 4)
  refine ⟨by simp [exactSol2D, (exactSolPhi_spec σ _).2.1, mul_assoc], ?_⟩
  rw [show (fun s ↦ exactSol2D c σ x y s) = fun s ↦ (Real.exp (-σ ^ 2 / 2 * s) *
      exactSolPhi σ (8 * c ^ 2 * Real.pi ^ 2 - σ ^ 4) s) *
      (Real.cos (Real.pi * x) * Real.cos (Real.pi * y)) from funext fun _ ↦ by
      simp [exactSol2D, mul_assoc],
    ((hT 0).1.mul_const (Real.cos (Real.pi * x) * Real.cos (Real.pi * y))).deriv, h'0, zero_mul]
/-- Non-vacuity witness: the damped 1D benchmark `exactSol1D 1 1` on `[-1, 1] × [0, 2]` satisfies
all hypotheses of `cont_energy_conservation` and has strictly positive initial energy. -/
theorem exactSol1D_energy_conservation_witness :
    let u := exactSol1D 1 1; let c : ℝ → ℝ := fun _ ↦ 1; let σ : ℝ → ℝ := fun _ ↦ 1
    (-1 : ℝ) < 1 ∧ (0 : ℝ) ≤ 2 ∧ (∀ x ∈ Set.Icc (-1 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 2,
      ContDiffAt ℝ 2 (Function.uncurry u) (x, t)) ∧ ContinuousOn c (Set.Icc (-1 : ℝ) 1) ∧
    (∀ x ∈ Set.Icc (-1 : ℝ) 1, c x ≠ 0) ∧ ContinuousOn σ (Set.Icc (-1 : ℝ) 1) ∧
    IsContWaveEq (-1) 1 2 c σ 0 u ∧ HasContBCs (-1) 1 2 1 0 1 0 0 0 u ∧
    IsAdmissibleBC 1 0 1 0 ∧ 0 < contEnergy (-1) 1 c u 0 := by
  refine ⟨by norm_num, by norm_num, fun _ _ _ _ ↦ (contDiff_exactSol1D 1 1).contDiffAt,
    continuousOn_const, fun _ _ ↦ one_ne_zero, continuousOn_const,
    exactSol1D_isContWaveEq 1 1 2, exactSol1D_hasContBCs 1 1 2, by simp [IsAdmissibleBC_def], ?_⟩
  have h0 : contInner (-1) 1 (fun x ↦ 1⁻¹ * dt (exactSol1D 1 1) x 0)
      (fun x ↦ 1⁻¹ * dt (exactSol1D 1 1) x 0) = 0 := by
    rw [contInner_def, intervalIntegral.integral_congr (g := fun _ ↦ 0) (fun x hx ↦ by
      simp [(exactSol1D_hasContICs 1 1 x (uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1) ▸ hx)).2]),
      intervalIntegral.integral_zero]
  have hdx0 : ∀ x, dx (exactSol1D 1 1) x 0 = -Real.pi * Real.sin (Real.pi * x) := fun x ↦ by
    simp [exactSol1D_dx, (exactSolPhi_spec 1 _).2.1]
  rw [contEnergy_def, contNormSq_def, contNormSq_def, h0, zero_add, contInner_def]
  have hpos := intervalIntegral.integral_pos (by norm_num : (-1 : ℝ) < 1)
    (by fun_prop : Continuous fun x ↦ (-Real.pi * Real.sin (Real.pi * x)) *
      (-Real.pi * Real.sin (Real.pi * x))).continuousOn (fun _ _ ↦ mul_self_nonneg _)
    ⟨1 / 2, by norm_num, by rw [show Real.pi * (1 / 2) = Real.pi / 2 by ring, Real.sin_pi_div_two]
                            exact mul_self_pos.mpr (by simp [Real.pi_ne_zero])⟩
  rw [intervalIntegral.integral_congr (fun x _ ↦ by rw [hdx0 x])]; linarith

end Papers.arxiv_2603_17014
