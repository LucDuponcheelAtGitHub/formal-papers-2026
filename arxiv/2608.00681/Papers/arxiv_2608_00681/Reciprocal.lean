module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Colin Rogers, Sandra Carillo,
   "Ermakov-Painleve' II Symmetry Reduction of a Class of Moving Boundary Problems for a
   Reciprocal Extended mKdV Equation", arXiv:2608.00681 (v2), https://arxiv.org/abs/2608.00681.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Papers.arxiv_2608_00681.Equations

import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Reciprocal Bäcklund Transformation for the Extended mKdV Equation

Formalization of Section 2 (Equations `(2.3)`–`(2.6)`) of Rogers and Carillo (`arXiv:2608.00681v2`):
the reciprocal transformation linking the reciprocal extended mKdV equation `(2.1)` with nonlinear
source potential `(2.2)` to the extended mKdV evolution equation `(2.6)`.

## Main declarations

* `Papers.arxiv_2608_00681.IsReciprocalPotentialOn`:
  potential system `(2.3)` defining `Y_x = Φ` and `Y_t = (1 / 2) * (Φ ^ (-2))_xx + Δ`.
* `Papers.arxiv_2608_00681.reciprocalDensity`:
  reciprocal density `ρ(y, t) = (Φ(X(y, t), t))⁻¹` from Equations `(2.3)`–`(2.4)`.
* `Papers.arxiv_2608_00681.isReciprocalExtendedMKdVSolAt_of_potential`,
  `Papers.arxiv_2608_00681.isReciprocalExtendedMKdVSol_of_potential`:
  compatibility of `(2.3)` with the reciprocal extended mKdV equation `(2.1)` via symmetry of
  mixed partial derivatives.
* `Papers.arxiv_2608_00681.dy_eq_reciprocalDensity`,
  `Papers.arxiv_2608_00681.half_dx_invSqProfile_eq_dy_reciprocalDensity`,
  `Papers.arxiv_2608_00681.dy_reciprocalDensity_eq_dyy`,
  `Papers.arxiv_2608_00681.half_dxx_invSqProfile_eq_mul_dyy_reciprocalDensity`,
  `Papers.arxiv_2608_00681.mul_dyy_reciprocalDensity_eq_mul_dyyy`,
  `Papers.arxiv_2608_00681.dt_eq_reciprocal_flux`,
  `Papers.arxiv_2608_00681.dt_eq_neg_reciprocalDensity_rhs`:
  spatial inversion identities and Equations `(2.4)`–`(2.5)`.
* `Papers.arxiv_2608_00681.forward_reciprocal_extended_mkdv`:
  forward reciprocal transformation from `(2.3)` to the extended mKdV equation `(2.6)`.
* `Papers.arxiv_2608_00681.converse_reciprocal_extended_mkdv`:
  converse reciprocal transformation from `(2.6)` back to `(2.3)` and `(2.1)`.

## Source correspondence

* `Colin-San-22ago.tex` (`arXiv:2608.00681v2`, Section 2):
  * Equation `(2.3)`: `IsReciprocalPotentialOn`, `isReciprocalExtendedMKdVSol_of_potential`.
  * Equation `(2.4)`: `reciprocalDensity`, `dt_eq_reciprocal_flux`.
  * Equation `(2.5)`: `dy_eq_reciprocalDensity`, `dt_eq_neg_reciprocalDensity_rhs`.
  * Equation `(2.6)`: `forward_reciprocal_extended_mkdv`, `converse_reciprocal_extended_mkdv`.
-/

public section

open Set Filter Topology

namespace Papers.arxiv_2608_00681

/-! ### 1. Reciprocal Potential System (Equation (2.3)) and Density -/

/-- A pair `(Φ, Y)` satisfies the reciprocal potential system `(2.3)`:
`Y_x = Φ` and `Y_t = (1 / 2) * (Φ ^ (-2))_xx + Δ`
on a spacetime set `Ω ⊆ ℝ × ℝ` if at each `(x, t) ∈ Ω`, `Φ x t ≠ 0`, `x ≠ 0`, `Φ` is `C^3` in
`x` and `C^1` in `t`, `Y` is `C^2` in `(x, t)`, and both partial differential relations hold. -/
@[expose] def IsReciprocalPotentialOn (ν lam μ a : ℝ) (Φ Y : ℝ → ℝ → ℝ) (Ω : Set (ℝ × ℝ)) : Prop :=
  ∀ p ∈ Ω,
    Φ p.1 p.2 ≠ 0 ∧
    p.1 ≠ 0 ∧
    ContDiffAt ℝ 3 (fun ξ ↦ Φ ξ p.2) p.1 ∧
    DifferentiableAt ℝ (fun τ ↦ Φ p.1 τ) p.2 ∧
    ContDiffAt ℝ 2 (fun q : ℝ × ℝ ↦ Y q.1 q.2) p ∧
    dx Y p.1 p.2 = Φ p.1 p.2 ∧
    dt Y p.1 p.2 = (1 / 2 : ℝ) * dxx (invSqProfile Φ) p.1 p.2 + sourceTerm ν lam μ a p.1 p.2

/-- Pointwise characterization of `IsReciprocalPotentialOn`. -/
@[simp]
theorem isReciprocalPotentialOn_iff {ν lam μ a : ℝ} {Φ Y : ℝ → ℝ → ℝ} {Ω : Set (ℝ × ℝ)} :
    IsReciprocalPotentialOn ν lam μ a Φ Y Ω ↔
      ∀ p ∈ Ω,
        Φ p.1 p.2 ≠ 0 ∧
        p.1 ≠ 0 ∧
        ContDiffAt ℝ 3 (fun ξ ↦ Φ ξ p.2) p.1 ∧
        DifferentiableAt ℝ (fun τ ↦ Φ p.1 τ) p.2 ∧
        ContDiffAt ℝ 2 (fun q : ℝ × ℝ ↦ Y q.1 q.2) p ∧
        dx Y p.1 p.2 = Φ p.1 p.2 ∧
        dt Y p.1 p.2 =
          (1 / 2 : ℝ) * dxx (invSqProfile Φ) p.1 p.2 + sourceTerm ν lam μ a p.1 p.2 :=
  Iff.rfl

/-- The reciprocal density `ρ(y, t) = (Φ(X(y, t), t))⁻¹` from Equations `(2.3)`–`(2.4)`. -/
@[expose] noncomputable def reciprocalDensity (Φ X : ℝ → ℝ → ℝ) (y t : ℝ) : ℝ :=
  (Φ (X y t) t)⁻¹

/-- Definitional unfolding of `reciprocalDensity`. -/
theorem reciprocalDensity_def (Φ X : ℝ → ℝ → ℝ) :
    reciprocalDensity Φ X = fun y t ↦ (Φ (X y t) t)⁻¹ := rfl

/-- Evaluation lemma for `reciprocalDensity`. -/
@[simp]
theorem reciprocalDensity_apply (Φ X : ℝ → ℝ → ℝ) (y t : ℝ) :
    reciprocalDensity Φ X y t = (Φ (X y t) t)⁻¹ := rfl

/-! ### 2. Compatibility of Potential System (2.3) with Equation (2.1) -/

private theorem tendsto_mk_fst (x t : ℝ) :
    Tendsto (fun ξ : ℝ ↦ (ξ, t)) (𝓝 x) (𝓝 (x, t)) := by
  rw [nhds_prod_eq]
  exact tendsto_id.prodMk tendsto_const_nhds

private theorem tendsto_mk_snd (x t : ℝ) :
    Tendsto (fun τ : ℝ ↦ (x, τ)) (𝓝 t) (𝓝 (x, t)) := by
  rw [nhds_prod_eq]
  exact tendsto_const_nhds.prodMk tendsto_id

private theorem hasDerivAt_slice_fst {g : ℝ × ℝ → ℝ} {g' : ℝ × ℝ →L[ℝ] ℝ} {x t : ℝ}
    (hg : HasFDerivAt g g' (x, t)) :
    HasDerivAt (fun ξ ↦ g (ξ, t)) (g' (1, 0)) x := by
  have hlin : HasDerivAt (fun ξ : ℝ ↦ (ξ, t)) (1, 0) x :=
    (hasDerivAt_id x).prodMk (hasDerivAt_const x t)
  simpa [Function.comp_def] using hg.comp_hasDerivAt (f := fun ξ : ℝ ↦ (ξ, t)) x hlin

private theorem hasDerivAt_slice_snd {g : ℝ × ℝ → ℝ} {g' : ℝ × ℝ →L[ℝ] ℝ} {x t : ℝ}
    (hg : HasFDerivAt g g' (x, t)) :
    HasDerivAt (fun τ ↦ g (x, τ)) (g' (0, 1)) t := by
  have hlin : HasDerivAt (fun τ : ℝ ↦ (x, τ)) (0, 1) t :=
    (hasDerivAt_const t x).prodMk (hasDerivAt_id t)
  simpa [Function.comp_def] using hg.comp_hasDerivAt (f := fun τ : ℝ ↦ (x, τ)) t hlin

private theorem dx_eq_fderiv_of_differentiableAt {Y : ℝ → ℝ → ℝ} {x t : ℝ}
    (hY : DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ Y p.1 p.2) (x, t)) :
    dx Y x t = fderiv ℝ (fun p : ℝ × ℝ ↦ Y p.1 p.2) (x, t) (1, 0) := by
  rw [dx_apply]
  exact (hasDerivAt_slice_fst hY.hasFDerivAt).deriv

private theorem dt_eq_fderiv_of_differentiableAt {Y : ℝ → ℝ → ℝ} {x t : ℝ}
    (hY : DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ Y p.1 p.2) (x, t)) :
    dt Y x t = fderiv ℝ (fun p : ℝ × ℝ ↦ Y p.1 p.2) (x, t) (0, 1) := by
  rw [dt_apply]
  exact (hasDerivAt_slice_snd hY.hasFDerivAt).deriv

private theorem hasDerivAt_dx_snd_of_contDiffAt_two {Y : ℝ → ℝ → ℝ} {x t : ℝ}
    (hY : ContDiffAt ℝ 2 (fun p : ℝ × ℝ ↦ Y p.1 p.2) (x, t)) :
    HasDerivAt (fun τ ↦ dx Y x τ)
      (fderiv ℝ (fderiv ℝ (fun p : ℝ × ℝ ↦ Y p.1 p.2)) (x, t) (0, 1) (1, 0)) t := by
  set F : ℝ × ℝ → ℝ := fun p ↦ Y p.1 p.2
  have hev : ∀ᶠ p in 𝓝 (x, t), DifferentiableAt ℝ F p := by
    filter_upwards [hY.eventually (by decide)] with p hp
    exact hp.differentiableAt (by decide)
  have heq : (fun τ ↦ dx Y x τ) =ᶠ[𝓝 t] (fun τ ↦ fderiv ℝ F (x, τ) (1, 0)) := by
    filter_upwards [(tendsto_mk_snd x t).eventually hev] with τ hτ
    exact dx_eq_fderiv_of_differentiableAt hτ
  have hfd : DifferentiableAt ℝ (fderiv ℝ F) (x, t) :=
    (hY.fderiv_right (m := 1) le_rfl).differentiableAt (by decide)
  have heval : HasFDerivAt (fun p ↦ fderiv ℝ F p (1, 0))
      ((ContinuousLinearMap.apply ℝ ℝ (1, 0)).comp (fderiv ℝ (fderiv ℝ F) (x, t))) (x, t) := by
    simpa [Function.comp_def] using
      (ContinuousLinearMap.apply ℝ ℝ (1, 0)).hasFDerivAt.comp (x, t) hfd.hasFDerivAt
  exact (hasDerivAt_slice_snd heval).congr_of_eventuallyEq heq

private theorem hasDerivAt_dt_fst_of_contDiffAt_two {Y : ℝ → ℝ → ℝ} {x t : ℝ}
    (hY : ContDiffAt ℝ 2 (fun p : ℝ × ℝ ↦ Y p.1 p.2) (x, t)) :
    HasDerivAt (fun ξ ↦ dt Y ξ t)
      (fderiv ℝ (fderiv ℝ (fun p : ℝ × ℝ ↦ Y p.1 p.2)) (x, t) (1, 0) (0, 1)) x := by
  set F : ℝ × ℝ → ℝ := fun p ↦ Y p.1 p.2
  have hev : ∀ᶠ p in 𝓝 (x, t), DifferentiableAt ℝ F p := by
    filter_upwards [hY.eventually (by decide)] with p hp
    exact hp.differentiableAt (by decide)
  have heq : (fun ξ ↦ dt Y ξ t) =ᶠ[𝓝 x] (fun ξ ↦ fderiv ℝ F (ξ, t) (0, 1)) := by
    filter_upwards [(tendsto_mk_fst x t).eventually hev] with ξ hξ
    exact dt_eq_fderiv_of_differentiableAt hξ
  have hfd : DifferentiableAt ℝ (fderiv ℝ F) (x, t) :=
    (hY.fderiv_right (m := 1) le_rfl).differentiableAt (by decide)
  have heval : HasFDerivAt (fun p ↦ fderiv ℝ F p (0, 1))
      ((ContinuousLinearMap.apply ℝ ℝ (0, 1)).comp (fderiv ℝ (fderiv ℝ F) (x, t))) (x, t) := by
    simpa [Function.comp_def] using
      (ContinuousLinearMap.apply ℝ ℝ (0, 1)).hasFDerivAt.comp (x, t) hfd.hasFDerivAt
  exact (hasDerivAt_slice_fst heval).congr_of_eventuallyEq heq

private theorem dt_dx_eq_dx_dt_of_contDiffAt_two {Y : ℝ → ℝ → ℝ} {x t : ℝ}
    (hY : ContDiffAt ℝ 2 (fun p : ℝ × ℝ ↦ Y p.1 p.2) (x, t)) :
    dt (dx Y) x t = dx (dt Y) x t := by
  set F : ℝ × ℝ → ℝ := fun p ↦ Y p.1 p.2
  have hev : ∀ᶠ p in 𝓝 (x, t), HasFDerivAt F (fderiv ℝ F p) p := by
    filter_upwards [hY.eventually (by decide)] with p hp
    exact (hp.differentiableAt (by decide)).hasFDerivAt
  have hfd : HasFDerivAt (fderiv ℝ F) (fderiv ℝ (fderiv ℝ F) (x, t)) (x, t) :=
    ((hY.fderiv_right (m := 1) le_rfl).differentiableAt (by decide)).hasFDerivAt
  have hsym := second_derivative_symmetric_of_eventually_of_real hev hfd (0, 1) (1, 0)
  rw [dt_apply, dx_apply, (hasDerivAt_dx_snd_of_contDiffAt_two hY).deriv,
    (hasDerivAt_dt_fst_of_contDiffAt_two hY).deriv]
  exact hsym

private theorem contDiffAt_invSqProfile_fst {Φ : ℝ → ℝ → ℝ} {x t : ℝ}
    (hΦ : ContDiffAt ℝ 3 (fun ξ ↦ Φ ξ t) x) (hΦ0 : Φ x t ≠ 0) :
    ContDiffAt ℝ 3 (fun ξ ↦ invSqProfile Φ ξ t) x := by
  convert (hΦ.inv hΦ0).pow 2 using 1 with ξ
  simp [invSqProfile_apply, zpow_neg]

private theorem differentiableAt_dxx_invSqProfile_fst {Φ : ℝ → ℝ → ℝ} {x t : ℝ}
    (hΦ : ContDiffAt ℝ 3 (fun ξ ↦ Φ ξ t) x) (hΦ0 : Φ x t ≠ 0) :
    DifferentiableAt ℝ (fun ξ ↦ dxx (invSqProfile Φ) ξ t) x := by
  have h3 := contDiffAt_invSqProfile_fst hΦ hΦ0
  have h2 : ContDiffAt ℝ 2 (fun ξ ↦ dx (invSqProfile Φ) ξ t) x := by
    simpa [dx_def] using h3.derivWithin (m := 2) (by decide)
  have h1 : ContDiffAt ℝ 1 (fun ξ ↦ dxx (invSqProfile Φ) ξ t) x := by
    simpa [dxx_def] using h2.derivWithin (m := 1) (by decide)
  exact h1.differentiableAt (by decide)

/-- Local compatibility of the potential system `(2.3)` with the reciprocal extended mKdV
equation `(2.1)`: if `Y` is `C^2` in `(x, t)` and satisfies `(2.3)` near `(x, t)`, then `Φ`
satisfies Equation `(2.1)` at `(x, t)`. -/
theorem isReciprocalExtendedMKdVSolAt_of_potential {ν lam μ a : ℝ} {Φ Y : ℝ → ℝ → ℝ} {x t : ℝ}
    (hY : ContDiffAt ℝ 2 (fun p : ℝ × ℝ ↦ Y p.1 p.2) (x, t))
    (hΦx : ContDiffAt ℝ 3 (fun ξ ↦ Φ ξ t) x)
    (hΦ0 : Φ x t ≠ 0)
    (hx0 : x ≠ 0)
    (hEq : ∀ᶠ p : ℝ × ℝ in 𝓝 (x, t),
      dx Y p.1 p.2 = Φ p.1 p.2 ∧
      dt Y p.1 p.2 = (1 / 2 : ℝ) * dxx (invSqProfile Φ) p.1 p.2 + sourceTerm ν lam μ a p.1 p.2) :
    dt Φ x t =
      (1 / 2 : ℝ) * dxxx (invSqProfile Φ) x t + dx (sourceTerm ν lam μ a) x t := by
  have heq_t : (fun τ ↦ dx Y x τ) =ᶠ[𝓝 t] (fun τ ↦ Φ x τ) := by
    filter_upwards [(tendsto_mk_snd x t).eventually hEq] with τ hτ
    exact hτ.1
  have heq_x : (fun ξ ↦ dt Y ξ t) =ᶠ[𝓝 x]
      (fun ξ ↦ (1 / 2 : ℝ) * dxx (invSqProfile Φ) ξ t + sourceTerm ν lam μ a ξ t) := by
    filter_upwards [(tendsto_mk_fst x t).eventually hEq] with ξ hξ
    exact hξ.2
  have hdt : dt (dx Y) x t = dt Φ x t := by
    simpa [dt_apply] using heq_t.deriv_eq
  have hd1 : HasDerivAt (fun ξ ↦ (1 / 2 : ℝ) * dxx (invSqProfile Φ) ξ t)
      ((1 / 2 : ℝ) * dxxx (invSqProfile Φ) x t) x := by
    simpa [dxxx_apply] using
      (differentiableAt_dxx_invSqProfile_fst hΦx hΦ0).hasDerivAt.const_mul (1 / 2 : ℝ)
  have hd2 : HasDerivAt (fun ξ ↦ sourceTerm ν lam μ a ξ t) (dx (sourceTerm ν lam μ a) x t) x := by
    rw [dx_apply]
    exact (hasDerivAt_sourceTerm ν lam μ a t hx0).differentiableAt.hasDerivAt
  have hdx : dx (dt Y) x t =
      (1 / 2 : ℝ) * dxxx (invSqProfile Φ) x t + dx (sourceTerm ν lam μ a) x t := by
    rw [dx_apply]
    have hadd : HasDerivAt (fun ξ ↦ (1 / 2 : ℝ) * dxx (invSqProfile Φ) ξ t +
        sourceTerm ν lam μ a ξ t)
        ((1 / 2 : ℝ) * dxxx (invSqProfile Φ) x t + dx (sourceTerm ν lam μ a) x t) x :=
      hd1.add hd2
    rw [heq_x.deriv_eq, hadd.deriv]
  rw [← hdt, dt_dx_eq_dx_dt_of_contDiffAt_two hY, hdx]

/-- Compatibility of the potential system `(2.3)` with the reciprocal extended mKdV equation
`(2.1)` on an open spacetime set `Ω`: every solution `(Φ, Y)` of `(2.3)` on `Ω` yields a
classical solution `Φ` of `(2.1)` on `Ω`. -/
theorem isReciprocalExtendedMKdVSol_of_potential {ν lam μ a : ℝ} {Φ Y : ℝ → ℝ → ℝ}
    {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω)
    (hPot : IsReciprocalPotentialOn ν lam μ a Φ Y Ω) :
    IsReciprocalExtendedMKdVSolOn ν lam μ a Φ Ω := by
  intro p hp
  rcases hPot p hp with ⟨hΦ0, hx0, hΦx, hΦt, hY, _, _⟩
  refine ⟨hΦ0, hx0, hΦx, hΦt, ?_⟩
  have hEq : ∀ᶠ q : ℝ × ℝ in 𝓝 p,
      dx Y q.1 q.2 = Φ q.1 q.2 ∧
      dt Y q.1 q.2 = (1 / 2 : ℝ) * dxx (invSqProfile Φ) q.1 q.2 + sourceTerm ν lam μ a q.1 q.2 := by
    filter_upwards [hΩ.mem_nhds hp] with q hq
    rcases hPot q hq with ⟨_, _, _, _, _, h1, h2⟩
    exact ⟨h1, h2⟩
  exact isReciprocalExtendedMKdVSolAt_of_potential hY hΦx hΦ0 hx0 hEq

/-! ### 3. Spatial Inversion Identities and Equations (2.4)–(2.5) -/

private theorem mul_dx_eq_one_of_comp_eq_id {F G : ℝ → ℝ → ℝ} {x t : ℝ}
    (hFG : ∀ᶠ ξ in 𝓝 x, F (G ξ t) t = ξ)
    (hFd : DifferentiableAt ℝ (fun η ↦ F η t) (G x t))
    (hGd : DifferentiableAt ℝ (fun ξ ↦ G ξ t) x) :
    dx F (G x t) t * dx G x t = 1 := by
  have hcomp : HasDerivAt (fun ξ ↦ F (G ξ t) t) (dx F (G x t) t * dx G x t) x := by
    simpa [Function.comp_def, dx_apply] using hFd.hasDerivAt.comp x hGd.hasDerivAt
  have hd : deriv (fun ξ ↦ F (G ξ t) t) x = 1 := by
    rw [Filter.EventuallyEq.deriv_eq hFG, deriv_id'']
  linarith [hcomp.deriv]

private theorem chain_rule_snd_eq_zero {F G : ℝ → ℝ → ℝ} {x t c : ℝ}
    (hFG : ∀ᶠ τ in 𝓝 t, F (G x τ) τ = c)
    (hFd : DifferentiableAt ℝ (fun r : ℝ × ℝ ↦ F r.1 r.2) (G x t, t))
    (hGd : DifferentiableAt ℝ (fun τ ↦ G x τ) t) :
    dx F (G x t) t * dt G x t + dt F (G x t) t = 0 := by
  have hγ : HasDerivAt (fun τ : ℝ ↦ (G x τ, τ)) (dt G x t, 1) t := by
    rw [dt_apply]
    exact hGd.hasDerivAt.prodMk (hasDerivAt_id t)
  have hcomp : HasDerivAt (fun τ ↦ F (G x τ) τ)
      (fderiv ℝ (fun r : ℝ × ℝ ↦ F r.1 r.2) (G x t, t) (dt G x t, 1)) t := by
    simpa [Function.comp_def] using
      hFd.hasFDerivAt.comp_hasDerivAt (f := fun τ : ℝ ↦ (G x τ, τ)) t hγ
  have hsplit : (dt G x t, (1 : ℝ)) = dt G x t • (1, 0) + (0, 1) := by ext <;> simp
  have hd : deriv (fun τ ↦ F (G x τ) τ) t = 0 := by
    rw [Filter.EventuallyEq.deriv_eq hFG, deriv_const]
  rw [hsplit, map_add, map_smul, smul_eq_mul,
    ← dx_eq_fderiv_of_differentiableAt hFd, ← dt_eq_fderiv_of_differentiableAt hFd] at hcomp
  linarith [hcomp.deriv]

/-- Equation `(2.5)_1`: differentiating `Y(X(y, t), t) = y` with respect to `y` yields
`x_y = ρ = (Φ(x, t))⁻¹`. -/
theorem dy_eq_reciprocalDensity {Φ Y X : ℝ → ℝ → ℝ} {y t : ℝ}
    (hYX : ∀ᶠ η in 𝓝 y, Y (X η t) t = η)
    (hYd : DifferentiableAt ℝ (fun ξ ↦ Y ξ t) (X y t))
    (hXd : DifferentiableAt ℝ (fun η ↦ X η t) y)
    (hdx : dx Y (X y t) t = Φ (X y t) t) :
    dy X y t = reciprocalDensity Φ X y t := by
  have h1 := mul_dx_eq_one_of_comp_eq_id hYX hYd hXd
  rw [hdx, dx_eq_dy] at h1
  rw [reciprocalDensity_apply, eq_inv_of_mul_eq_one_right h1]

/-- First spatial derivative identity:
`(1 / 2) * (Φ ^ (-2))_x(X(y, t), t) = ρ_y(y, t)`. -/
theorem half_dx_invSqProfile_eq_dy_reciprocalDensity {Φ X : ℝ → ℝ → ℝ} {y t : ℝ}
    (hΦ : DifferentiableAt ℝ (fun ξ ↦ Φ ξ t) (X y t))
    (hΦ0 : Φ (X y t) t ≠ 0)
    (hXd : DifferentiableAt ℝ (fun η ↦ X η t) y)
    (hXy : dy X y t = reciprocalDensity Φ X y t) :
    (1 / 2 : ℝ) * dx (invSqProfile Φ) (X y t) t = dy (reciprocalDensity Φ X) y t := by
  set x := X y t
  have hΦ0' : Φ x t ≠ 0 := hΦ0
  have hpow : HasDerivAt (fun ξ ↦ (Φ ξ t) ^ (-2 : ℤ))
      ((-2 : ℤ) * (Φ x t) ^ (-2 - 1 : ℤ) * dx Φ x t) x := by
    simpa [Function.comp_def, dx_apply] using
      (hasDerivAt_zpow (-2) (Φ x t) (Or.inl hΦ0')).comp x hΦ.hasDerivAt
  have hdx_inv2 : dx (invSqProfile Φ) x t = -2 * (Φ x t) ^ (-3 : ℤ) * dx Φ x t := by
    have hd := hpow.deriv
    have hpow3 : (-2 - 1 : ℤ) = (-3 : ℤ) := by norm_num
    rw [hpow3] at hd
    simpa [invSqProfile_apply, dx_apply] using hd
  have hcomp : HasDerivAt (fun η ↦ Φ (X η t) t) (dx Φ x t * dy X y t) y := by
    simpa [Function.comp_def, x, dx_apply, dy_apply] using hΦ.hasDerivAt.comp y hXd.hasDerivAt
  have hinv : HasDerivAt (fun η ↦ (Φ (X η t) t)⁻¹)
      (-((dx Φ x t * dy X y t) / (Φ x t) ^ 2)) y := by
    convert hcomp.inv hΦ0' using 1
    simp [x, neg_div]
  have hdy_rho : dy (reciprocalDensity Φ X) y t = -((dx Φ x t * dy X y t) / (Φ x t) ^ 2) := by
    simpa [reciprocalDensity_apply, dy_apply] using hinv.deriv
  rw [hdx_inv2, hdy_rho, hXy, reciprocalDensity_apply]
  change (1 / 2 : ℝ) * (-2 * ((Φ x t) ^ 3)⁻¹ * dx Φ x t) =
    -((dx Φ x t * (Φ x t)⁻¹) / (Φ x t) ^ 2)
  field_simp [hΦ0']

/-- Equality `ρ_y = x_yy` when `x_y = ρ` holds near `y`. -/
theorem dy_reciprocalDensity_eq_dyy {Φ X : ℝ → ℝ → ℝ} {y t : ℝ}
    (hXy_ev : ∀ᶠ η in 𝓝 y, dy X η t = reciprocalDensity Φ X η t) :
    dy (reciprocalDensity Φ X) y t = dyy X y t := by
  rw [dy_apply, dyy_apply]
  exact Filter.EventuallyEq.deriv_eq (Filter.EventuallyEq.symm hXy_ev)

/-- Combined first spatial derivative identity `(1 / 2) * (Φ ^ (-2))_x(X(y, t), t) = x_yy(y, t)`. -/
theorem half_dx_invSqProfile_eq_dyy {Φ X : ℝ → ℝ → ℝ} {y t : ℝ}
    (hΦ : DifferentiableAt ℝ (fun ξ ↦ Φ ξ t) (X y t))
    (hΦ0 : Φ (X y t) t ≠ 0)
    (hXd : DifferentiableAt ℝ (fun η ↦ X η t) y)
    (hXy_ev : ∀ᶠ η in 𝓝 y, dy X η t = reciprocalDensity Φ X η t) :
    (1 / 2 : ℝ) * dx (invSqProfile Φ) (X y t) t = dyy X y t := by
  rw [half_dx_invSqProfile_eq_dy_reciprocalDensity hΦ hΦ0 hXd hXy_ev.self_of_nhds,
    dy_reciprocalDensity_eq_dyy hXy_ev]

/-- Second spatial derivative identity:
`(1 / 2) * (Φ ^ (-2))_xx(X(y, t), t) = Φ(X(y, t), t) * ρ_yy(y, t)`. -/
theorem half_dxx_invSqProfile_eq_mul_dyy_reciprocalDensity {Φ X : ℝ → ℝ → ℝ} {y t : ℝ}
    (hΦ_ev : ∀ᶠ ξ in 𝓝 (X y t), ContDiffAt ℝ 3 (fun ζ ↦ Φ ζ t) ξ ∧ Φ ξ t ≠ 0)
    (hX_cont : ContinuousAt (fun η ↦ X η t) y)
    (hXd_ev : ∀ᶠ η in 𝓝 y, DifferentiableAt ℝ (fun ζ ↦ X ζ t) η)
    (hXy_ev : ∀ᶠ η in 𝓝 y, dy X η t = reciprocalDensity Φ X η t) :
    (1 / 2 : ℝ) * dxx (invSqProfile Φ) (X y t) t =
      Φ (X y t) t * dyy (reciprocalDensity Φ X) y t := by
  have heq_y : (fun η ↦ dy (reciprocalDensity Φ X) η t) =ᶠ[𝓝 y]
      (fun η ↦ (1 / 2 : ℝ) * dx (invSqProfile Φ) (X η t) t) := by
    filter_upwards [hX_cont.eventually hΦ_ev, hXd_ev, hXy_ev] with η hΦη hXdη hXyη
    exact (half_dx_invSqProfile_eq_dy_reciprocalDensity
      (hΦη.1.differentiableAt (by decide)) hΦη.2 hXdη hXyη).symm
  have hΦ_self := hΦ_ev.self_of_nhds
  have hd_dxx : DifferentiableAt ℝ (fun ξ ↦ dx (invSqProfile Φ) ξ t) (X y t) := by
    have h2 : ContDiffAt ℝ 2 (fun ξ ↦ dx (invSqProfile Φ) ξ t) (X y t) := by
      simpa [dx_def] using
        (contDiffAt_invSqProfile_fst hΦ_self.1 hΦ_self.2).derivWithin (m := 2) (by decide)
    exact h2.differentiableAt (by decide)
  have hcomp : HasDerivAt (fun η ↦ (1 / 2 : ℝ) * dx (invSqProfile Φ) (X η t) t)
      (((1 / 2 : ℝ) * dxx (invSqProfile Φ) (X y t) t) * dy X y t) y := by
    have h1 : HasDerivAt (fun ξ ↦ (1 / 2 : ℝ) * dx (invSqProfile Φ) ξ t)
        ((1 / 2 : ℝ) * dxx (invSqProfile Φ) (X y t) t) (X y t) := by
      simpa [dxx_apply] using hd_dxx.hasDerivAt.const_mul (1 / 2 : ℝ)
    simpa [Function.comp_def, dy_apply] using h1.comp y hXd_ev.self_of_nhds.hasDerivAt
  have hdyy : dyy (reciprocalDensity Φ X) y t =
      ((1 / 2 : ℝ) * dxx (invSqProfile Φ) (X y t) t) * dy X y t := by
    rw [dyy_apply, heq_y.deriv_eq, hcomp.deriv]
  rw [hdyy, hXy_ev.self_of_nhds, reciprocalDensity_apply]
  have hΦ0 : Φ (X y t) t ≠ 0 := hΦ_self.2
  field_simp [hΦ0]

/-- Equality `Φ * ρ_yy = Φ * x_yyy` when `x_y = ρ` holds near `y`. -/
theorem mul_dyy_reciprocalDensity_eq_mul_dyyy {Φ X : ℝ → ℝ → ℝ} {y t : ℝ}
    (hXy_ev : ∀ᶠ η in 𝓝 y, dy X η t = reciprocalDensity Φ X η t) :
    Φ (X y t) t * dyy (reciprocalDensity Φ X) y t = Φ (X y t) t * dyyy X y t := by
  have heq : (fun η ↦ dy (reciprocalDensity Φ X) η t) =ᶠ[𝓝 y] (fun η ↦ dyy X η t) := by
    filter_upwards [(eventually_eventually_nhds (p := fun η ↦ dy X η t =
      reciprocalDensity Φ X η t)).2 hXy_ev] with η hη
    exact dy_reciprocalDensity_eq_dyy hη
  rw [dyy_apply, dyyy_apply]
  exact congr_arg _ (Filter.EventuallyEq.deriv_eq heq)

/-- Combined second spatial derivative identity
`(1 / 2) * (Φ ^ (-2))_xx(X(y, t), t) = Φ(X(y, t), t) * x_yyy(y, t)`. -/
theorem half_dxx_invSqProfile_eq_mul_dyyy {Φ X : ℝ → ℝ → ℝ} {y t : ℝ}
    (hΦ_ev : ∀ᶠ ξ in 𝓝 (X y t), ContDiffAt ℝ 3 (fun ζ ↦ Φ ζ t) ξ ∧ Φ ξ t ≠ 0)
    (hX_cont : ContinuousAt (fun η ↦ X η t) y)
    (hXd_ev : ∀ᶠ η in 𝓝 y, DifferentiableAt ℝ (fun ζ ↦ X ζ t) η)
    (hXy_ev : ∀ᶠ η in 𝓝 y, dy X η t = reciprocalDensity Φ X η t) :
    (1 / 2 : ℝ) * dxx (invSqProfile Φ) (X y t) t = Φ (X y t) t * dyyy X y t := by
  rw [half_dxx_invSqProfile_eq_mul_dyy_reciprocalDensity hΦ_ev hX_cont hXd_ev hXy_ev,
    mul_dyy_reciprocalDensity_eq_mul_dyyy hXy_ev]

/-- Equation `(2.4)`: time evolution of `X(y, t)` expressed in terms of the reciprocal density
`ρ` and flux `(1 / 2) * (Φ ^ (-2))_xx + Δ`. -/
theorem dt_eq_reciprocal_flux {ν lam μ a : ℝ} {Φ Y X : ℝ → ℝ → ℝ} {y t : ℝ}
    (hYX_t : ∀ᶠ τ in 𝓝 t, Y (X y τ) τ = y)
    (hY2 : ContDiffAt ℝ 2 (fun p : ℝ × ℝ ↦ Y p.1 p.2) (X y t, t))
    (hXt : DifferentiableAt ℝ (fun τ ↦ X y τ) t)
    (hΦ0 : Φ (X y t) t ≠ 0)
    (hdx : dx Y (X y t) t = Φ (X y t) t)
    (hdt : dt Y (X y t) t =
      (1 / 2 : ℝ) * dxx (invSqProfile Φ) (X y t) t + sourceTerm ν lam μ a (X y t) t) :
    dt X y t = -reciprocalDensity Φ X y t *
      ((1 / 2 : ℝ) * dxx (invSqProfile Φ) (X y t) t + sourceTerm ν lam μ a (X y t) t) := by
  have h0 := chain_rule_snd_eq_zero hYX_t (hY2.differentiableAt (by decide)) hXt
  rw [hdx, hdt] at h0
  rw [reciprocalDensity_apply]
  have hsolve : Φ (X y t) t * dt X y t =
      -((1 / 2 : ℝ) * dxx (invSqProfile Φ) (X y t) t + sourceTerm ν lam μ a (X y t) t) := by
    linarith
  calc dt X y t = (Φ (X y t) t)⁻¹ * (Φ (X y t) t * dt X y t) := by field_simp [hΦ0]
    _ = -(Φ (X y t) t)⁻¹ *
          ((1 / 2 : ℝ) * dxx (invSqProfile Φ) (X y t) t + sourceTerm ν lam μ a (X y t) t) := by
        rw [hsolve]
        ring

/-- Equation `(2.5)_2`: time evolution of `X(y, t)` expressed purely in terms of `X` and the
reciprocal density `ρ = reciprocalDensity Φ X`:
`x_t = -(ρ_yy + (ν / 2) * x ^ 2 * ρ + λ * (t + a) ^ μ * x ^ (-4) * ρ)`. -/
theorem dt_eq_neg_reciprocalDensity_rhs {ν lam μ a : ℝ} {Φ Y X : ℝ → ℝ → ℝ} {y t : ℝ}
    (hYX_t : ∀ᶠ τ in 𝓝 t, Y (X y τ) τ = y)
    (hY2 : ContDiffAt ℝ 2 (fun p : ℝ × ℝ ↦ Y p.1 p.2) (X y t, t))
    (hXt : DifferentiableAt ℝ (fun τ ↦ X y τ) t)
    (hΦ0 : Φ (X y t) t ≠ 0)
    (hx0 : X y t ≠ 0)
    (hdx : dx Y (X y t) t = Φ (X y t) t)
    (hdt : dt Y (X y t) t =
      (1 / 2 : ℝ) * dxx (invSqProfile Φ) (X y t) t + sourceTerm ν lam μ a (X y t) t)
    (hflux : (1 / 2 : ℝ) * dxx (invSqProfile Φ) (X y t) t =
      Φ (X y t) t * dyy (reciprocalDensity Φ X) y t) :
    dt X y t = -(dyy (reciprocalDensity Φ X) y t +
      (ν / 2 : ℝ) * (X y t) ^ 2 * reciprocalDensity Φ X y t +
      lam * Real.rpow (t + a) μ * (X y t) ^ (-4 : ℤ) * reciprocalDensity Φ X y t) := by
  rw [dt_eq_reciprocal_flux hYX_t hY2 hXt hΦ0 hdx hdt, hflux, sourceTerm_apply,
    reciprocalDensity_apply]
  field_simp [hΦ0, hx0]
  ring

/-! ### 4. Forward and Converse Reciprocal Transformations (Equations (2.3)–(2.6)) -/

/-- **Forward reciprocal transformation (Equation `(2.3)` `⟹` Equation `(2.6)`)**:
if `(Φ, Y)` satisfies the reciprocal potential system `(2.3)` on an open spacetime set `Ω_x` and
`X` is the spatial inverse of `Y` mapping `Ω_y` into `Ω_x`, then `X` solves the extended mKdV
equation `(2.6)` on `Ω_y`. -/
theorem forward_reciprocal_extended_mkdv {ν lam μ a : ℝ} {Φ Y X : ℝ → ℝ → ℝ}
    {Ω_x Ω_y : Set (ℝ × ℝ)}
    (hΩ_x : IsOpen Ω_x) (hΩ_y : IsOpen Ω_y)
    (hPot : IsReciprocalPotentialOn ν lam μ a Φ Y Ω_x)
    (hMap : ∀ q ∈ Ω_y, (X q.1 q.2, q.2) ∈ Ω_x)
    (hYX : ∀ q ∈ Ω_y, Y (X q.1 q.2) q.2 = q.1)
    (hX3 : ∀ q ∈ Ω_y, ContDiffAt ℝ 3 (fun η ↦ X η q.2) q.1)
    (hXt : ∀ q ∈ Ω_y, DifferentiableAt ℝ (fun τ ↦ X q.1 τ) q.2) :
    IsExtendedMKdVSolOn ν lam μ a X Ω_y := by
  intro q hq
  rcases q with ⟨y, t⟩
  rcases hPot (X y t, t) (hMap (y, t) hq) with ⟨hΦ0, hx0, _, _, hY2, hdx, hdt⟩
  refine ⟨hx0, hX3 (y, t) hq, hXt (y, t) hq, ?_⟩
  have hΩ_y_nhds : Ω_y ∈ 𝓝 (y, t) := hΩ_y.mem_nhds hq
  have hYX_t : ∀ᶠ τ in 𝓝 t, Y (X y τ) τ = y := by
    filter_upwards [(tendsto_mk_snd y t).eventually hΩ_y_nhds] with τ hτ
    exact hYX (y, τ) hτ
  have hYX_y : ∀ᶠ η in 𝓝 y, Y (X η t) t = η := by
    filter_upwards [(tendsto_mk_fst y t).eventually hΩ_y_nhds] with η hη
    exact hYX (η, t) hη
  have hX_cont : ContinuousAt (fun η ↦ X η t) y := (hX3 (y, t) hq).continuousAt
  have hXd_ev : ∀ᶠ η in 𝓝 y, DifferentiableAt ℝ (fun ζ ↦ X ζ t) η := by
    filter_upwards [(hX3 (y, t) hq).eventually (by decide)] with η hη
    exact hη.differentiableAt (by decide)
  have hMap_y : ∀ᶠ η in 𝓝 y, (X η t, t) ∈ Ω_x :=
    (hX_cont.prodMk (continuousAt_const (y := t))).eventually (hΩ_x.mem_nhds (hMap (y, t) hq))
  have hXy_ev : ∀ᶠ η in 𝓝 y, dy X η t = reciprocalDensity Φ X η t := by
    filter_upwards [(eventually_eventually_nhds (p := fun η ↦ Y (X η t) t = η)).2 hYX_y,
      hXd_ev, hMap_y] with η hYXη hXdη hMη
    rcases hPot (X η t, t) hMη with ⟨_, _, _, _, hY2η, hdxη, _⟩
    have hYdη : DifferentiableAt ℝ (fun ξ ↦ Y ξ t) (X η t) :=
      (hasDerivAt_slice_fst (hY2η.differentiableAt (by decide)).hasFDerivAt).differentiableAt
    exact dy_eq_reciprocalDensity hYXη hYdη hXdη hdxη
  have hΦ_ev : ∀ᶠ ξ in 𝓝 (X y t), ContDiffAt ℝ 3 (fun ζ ↦ Φ ζ t) ξ ∧ Φ ξ t ≠ 0 := by
    filter_upwards [(tendsto_mk_fst (X y t) t).eventually
      (hΩ_x.mem_nhds (hMap (y, t) hq))] with ξ hξ
    rcases hPot (ξ, t) hξ with ⟨hΦξ0, _, hΦξ3, _, _, _, _⟩
    exact ⟨hΦξ3, hΦξ0⟩
  have hflux := half_dxx_invSqProfile_eq_mul_dyy_reciprocalDensity hΦ_ev hX_cont hXd_ev hXy_ev
  have hdyy3 : dyy (reciprocalDensity Φ X) y t = dyyy X y t :=
    mul_left_cancel₀ hΦ0 (mul_dyy_reciprocalDensity_eq_mul_dyyy hXy_ev)
  have hdtX := dt_eq_neg_reciprocalDensity_rhs hYX_t hY2 (hXt (y, t) hq) hΦ0 hx0 hdx hdt hflux
  rw [hdtX, hdyy3, ← hXy_ev.self_of_nhds]
  ring

private theorem differentiableAt_dx_snd_of_contDiffAt_two {Y : ℝ → ℝ → ℝ} {x t : ℝ}
    (hY : ContDiffAt ℝ 2 (fun p : ℝ × ℝ ↦ Y p.1 p.2) (x, t)) :
    DifferentiableAt ℝ (fun τ ↦ dx Y x τ) t :=
  (hasDerivAt_dx_snd_of_contDiffAt_two hY).differentiableAt

/-- **Converse reciprocal transformation (Equation `(2.6)` `⟹` Equations `(2.3)` and `(2.1)`)**:
if `X` solves the extended mKdV equation `(2.6)` on an open spacetime set `Ω_y` with `X_y ≠ 0`,
and `Y` is the `C^2` spatial inverse of `X` mapping `Ω_x` into `Ω_y`, then `Φ(x, t) := Y_x(x, t)`
satisfies the potential system `(2.3)` and solves the reciprocal extended mKdV equation `(2.1)` on
`Ω_x`. -/
theorem converse_reciprocal_extended_mkdv {ν lam μ a : ℝ} {X Y : ℝ → ℝ → ℝ}
    {Ω_x Ω_y : Set (ℝ × ℝ)}
    (hΩ_x : IsOpen Ω_x) (hΩ_y : IsOpen Ω_y)
    (hX : IsExtendedMKdVSolOn ν lam μ a X Ω_y)
    (hX1 : ∀ q ∈ Ω_y, DifferentiableAt ℝ (fun r : ℝ × ℝ ↦ X r.1 r.2) q)
    (hMap : ∀ p ∈ Ω_x, (Y p.1 p.2, p.2) ∈ Ω_y)
    (hXY : ∀ p ∈ Ω_x, X (Y p.1 p.2) p.2 = p.1)
    (hYX : ∀ q ∈ Ω_y, Y (X q.1 q.2) q.2 = q.1)
    (hY2 : ∀ p ∈ Ω_x, ContDiffAt ℝ 2 (fun r : ℝ × ℝ ↦ Y r.1 r.2) p)
    (hY4 : ∀ p ∈ Ω_x, ContDiffAt ℝ 4 (fun ξ ↦ Y ξ p.2) p.1) :
    IsReciprocalPotentialOn ν lam μ a (fun x t ↦ dx Y x t) Y Ω_x ∧
      IsReciprocalExtendedMKdVSolOn ν lam μ a (fun x t ↦ dx Y x t) Ω_x := by
  set Φ : ℝ → ℝ → ℝ := fun x t ↦ dx Y x t
  have hPot : IsReciprocalPotentialOn ν lam μ a Φ Y Ω_x := by
    intro p hp
    rcases p with ⟨x, t⟩
    set y := Y x t
    have hy_mem : (y, t) ∈ Ω_y := hMap (x, t) hp
    rcases hX (y, t) hy_mem with ⟨_, hX3, _, hPDE⟩
    have hxy_id : X y t = x := hXY (x, t) hp
    have hx0 : x ≠ 0 := by rwa [← hxy_id]
    have hΩ_x_nhds : Ω_x ∈ 𝓝 (x, t) := hΩ_x.mem_nhds hp
    have hXY_x : ∀ᶠ ξ in 𝓝 x, X (Y ξ t) t = ξ := by
      filter_upwards [(tendsto_mk_fst x t).eventually hΩ_x_nhds] with ξ hξ
      exact hXY (ξ, t) hξ
    have hXY_t : ∀ᶠ τ in 𝓝 t, X (Y x τ) τ = x := by
      filter_upwards [(tendsto_mk_snd x t).eventually hΩ_x_nhds] with τ hτ
      exact hXY (x, τ) hτ
    have hprod1 : dy X y t * Φ x t = 1 := by
      simpa only [y, Φ, dx_eq_dy] using mul_dx_eq_one_of_comp_eq_id hXY_x
        (hX3.differentiableAt (by decide)) ((hY4 (x, t) hp).differentiableAt (by decide))
    have hΦ0 : Φ x t ≠ 0 := right_ne_zero_of_mul_eq_one hprod1
    have hΦx3 : ContDiffAt ℝ 3 (fun ξ ↦ Φ ξ t) x := by
      simpa [Φ, dx_def] using (hY4 (x, t) hp).derivWithin (m := 3) (by decide)
    have hΦt1 : DifferentiableAt ℝ (fun τ ↦ Φ x τ) t :=
      differentiableAt_dx_snd_of_contDiffAt_two (hY2 (x, t) hp)
    have hYX_y : ∀ᶠ η in 𝓝 y, Y (X η t) t = η := by
      filter_upwards [(tendsto_mk_fst y t).eventually (hΩ_y.mem_nhds hy_mem)] with η hη
      exact hYX (η, t) hη
    have hX_cont : ContinuousAt (fun η ↦ X η t) y := hX3.continuousAt
    have hXd_ev : ∀ᶠ η in 𝓝 y, DifferentiableAt ℝ (fun ζ ↦ X ζ t) η := by
      filter_upwards [hX3.eventually (by decide)] with η hη
      exact hη.differentiableAt (by decide)
    have hX_in_Ωx : ∀ᶠ η in 𝓝 y, (X η t, t) ∈ Ω_x := by
      have htend : Tendsto (fun η ↦ (X η t, t)) (𝓝 y) (𝓝 (x, t)) := by
        rw [← hxy_id]
        exact hX_cont.prodMk (continuousAt_const (y := t))
      exact htend.eventually hΩ_x_nhds
    have hXy_ev : ∀ᶠ η in 𝓝 y, dy X η t = reciprocalDensity Φ X η t := by
      filter_upwards [(eventually_eventually_nhds (p := fun η ↦ Y (X η t) t = η)).2 hYX_y,
        hXd_ev, hX_in_Ωx] with η hYXη hXdη hMη
      have hYdη : DifferentiableAt ℝ (fun ξ ↦ Y ξ t) (X η t) :=
        (hY4 (X η t, t) hMη).differentiableAt (by decide)
      exact dy_eq_reciprocalDensity hYXη hYdη hXdη rfl
    have hΦ_ev : ∀ᶠ ξ in 𝓝 (X y t), ContDiffAt ℝ 3 (fun ζ ↦ Φ ζ t) ξ ∧ Φ ξ t ≠ 0 := by
      have hev_x : ∀ᶠ ξ in 𝓝 x, ContDiffAt ℝ 3 (fun ζ ↦ Φ ζ t) ξ ∧ Φ ξ t ≠ 0 := by
        filter_upwards [(tendsto_mk_fst x t).eventually hΩ_x_nhds] with ξ hξ
        have h3ξ : ContDiffAt ℝ 3 (fun ζ ↦ Φ ζ t) ξ := by
          simpa [Φ, dx_def] using (hY4 (ξ, t) hξ).derivWithin (m := 3) (by decide)
        have hXYξ : ∀ᶠ ξ' in 𝓝 ξ, X (Y ξ' t) t = ξ' := by
          filter_upwards [(tendsto_mk_fst ξ t).eventually (hΩ_x.mem_nhds hξ)] with ξ' hξ'
          exact hXY (ξ', t) hξ'
        have h1ξ := mul_dx_eq_one_of_comp_eq_id hXYξ
          ((hX (Y ξ t, t) (hMap (ξ, t) hξ)).2.1.differentiableAt (by decide))
          ((hY4 (ξ, t) hξ).differentiableAt (by decide))
        exact ⟨h3ξ, right_ne_zero_of_mul_eq_one h1ξ⟩
      simpa [y, hxy_id] using hev_x
    have hhalf_dxx : (1 / 2 : ℝ) * dxx (invSqProfile Φ) x t = Φ x t * dyyy X y t := by
      simpa [y, hxy_id] using half_dxx_invSqProfile_eq_mul_dyyy hΦ_ev hX_cont hXd_ev hXy_ev
    have hYt_d : DifferentiableAt ℝ (fun τ ↦ Y x τ) t :=
      (hasDerivAt_slice_snd
        ((hY2 (x, t) hp).differentiableAt (by decide)).hasFDerivAt).differentiableAt
    have h0_t : dy X y t * dt Y x t + dt X y t = 0 := by
      simpa [y, dx_eq_dy] using chain_rule_snd_eq_zero hXY_t (hX1 (y, t) hy_mem) hYt_d
    refine ⟨hΦ0, hx0, hΦx3, hΦt1, hY2 (x, t) hp, rfl, ?_⟩
    rw [sourceTerm_apply, hhalf_dxx]
    have hdt_elim : dt Y x t = -Φ x t * dt X y t := by
      linear_combination Φ x t * h0_t - dt Y x t * hprod1
    rw [hxy_id] at hPDE
    linear_combination hdt_elim - Φ x t * hPDE +
      ((ν / 2 : ℝ) * x ^ 2 + lam * Real.rpow (t + a) μ * x ^ (-4 : ℤ)) * hprod1
  exact ⟨hPot, isReciprocalExtendedMKdVSol_of_potential hΩ_x hPot⟩

end Papers.arxiv_2608_00681
