module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jeff Murugan, Hendrik J. R. van Zyl, "A
   Schwinger-Keldysh Formulation of Semiclassical Operator Dynamics", arXiv:2602.02106 (v2),
   https://arxiv.org/abs/2602.02106. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Basic.Real.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Semiclassical Limit and Hyperbolic Trajectories

Formalization of the Section 6 introduction, Section 6.1 (*Hyperbolic trajectories*, lines
733--837), and Figure 2 (`Phasediagram.png`; referenced as Figure 1 in prose at line 810) of
Murugan and van Zyl (`arXiv:2602.02106v2`), *A Schwinger-Keldysh Formulation of Semiclassical
Operator Dynamics*, under standard Lean axioms.

## Main Results

- **Effective Krylov Phase-Space Flow**: `semiclassicalHam`, `IsSemiclassicalTrajectory`,
  `keldysh_kinetic_identity`, partial derivatives (`hasDerivAt_semiclassicalHam_p`,
  `hasDerivAt_semiclassicalHam_n`), and exact energy conservation
  (`semiclassicalHam_const_of_trajectory`, `semiclassicalHam_const_of_hasDerivAt`).
- **Linear Chaotic Fixed Point (`b(n) = α * n`)**: level-set conservation
  (`linear_trajectory_invariant`), invariant manifolds at `p = ±π / 2` and uniqueness
  (`linear_growing_manifold_trajectory`, `linear_decaying_manifold_trajectory`,
  `eq_of_linear_manifold`, `eq_of_linear_manifold_decaying`), transverse linearized stability
  (`linearized_angular_eq`, `linearized_angular_tendsto_zero`), and exact 2D closed-form
  trajectories (`linearAngularSol`, `linearRadialSol`, `linear_general_trajectory`,
  `linearRadialSol_pos`, `linearRadialSol_asymptotic`).
- **Phase-Portrait & Turnaround Geometry**: angular and radial flow signs
  (`linear_phase_portrait_angular_sign`, `linear_phase_portrait_radial_sign`), invariant
  strip confinement (`linear_trajectory_cos_sign_preserved`), and U-shaped turnaround minimum
  (`linear_phase_portrait_radial_turnaround`, `linearRadialSol_minimum_at_turnaround`).
-/

public section

noncomputable section

namespace Papers.arxiv_2602_02106

open Filter Real
open scoped Topology

/-! ### Internal Calculus Helpers -/

private theorem exp_mul_hasDerivAt (c s : ℝ) :
    HasDerivAt (fun r ↦ Real.exp (c * r)) (Real.exp (c * s) * c) s := by
  simpa using ((hasDerivAt_id s).const_mul c).exp

private theorem tendsto_exp_neg_mul_atTop {c : ℝ} (hc : 0 < c) :
    Tendsto (fun t ↦ Real.exp (-c * t)) atTop (𝓝 0) := by
  have hcomp : Tendsto (fun t : ℝ ↦ Real.exp (-(c * t))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hc)
  simpa [neg_mul] using hcomp

private theorem monotoneOn_Ici_of_deriv {a : ℝ} {f f' : ℝ → ℝ}
    (hf : ∀ x, a ≤ x → HasDerivAt f (f' x) x) (hf' : ∀ x, a ≤ x → 0 ≤ f' x) :
    MonotoneOn f (Set.Ici a) := by
  refine monotoneOn_of_deriv_nonneg (convex_Ici a)
    (fun x hx ↦ (hf x hx).continuousAt.continuousWithinAt)
    (fun x hx ↦ (hf x (interior_subset hx)).differentiableAt.differentiableWithinAt) ?_
  rw [interior_Ici]
  exact fun x hx ↦ by rw [(hf x hx.le).deriv]; exact hf' x hx.le

private theorem antitoneOn_Ici_of_deriv {a : ℝ} {f f' : ℝ → ℝ}
    (hf : ∀ x, a ≤ x → HasDerivAt f (f' x) x) (hf' : ∀ x, a ≤ x → f' x ≤ 0) :
    AntitoneOn f (Set.Ici a) := by
  refine antitoneOn_of_deriv_nonpos (convex_Ici a)
    (fun x hx ↦ (hf x hx).continuousAt.continuousWithinAt)
    (fun x hx ↦ (hf x (interior_subset hx)).differentiableAt.differentiableWithinAt) ?_
  rw [interior_Ici]
  exact fun x hx ↦ by rw [(hf x hx.le).deriv]; exact hf' x hx.le

/-! ### Effective Hamiltonian, Keldysh Coordinates, and Conservation Laws -/

/-- Effective semiclassical Hamiltonian `H_eff(n, p) = 2 * b(n) * cos p` on Krylov phase space. -/
@[nolint defsWithUnderscore]
def semiclassicalHam (b : ℝ → ℝ) (n p : ℝ) : ℝ := 2 * b n * Real.cos p

@[simp]
theorem semiclassicalHam_apply (b : ℝ → ℝ) (n p : ℝ) :
    semiclassicalHam b n p = 2 * b n * Real.cos p := by rw [semiclassicalHam]

theorem semiclassicalHam_def :
    semiclassicalHam = fun b n p ↦ 2 * b n * Real.cos p := by ext; rw [semiclassicalHam]

/-- Semiclassical Hamilton equations `n' = -2 * b(n) * sin p`, `p' = -2 * b'(n) * cos p`. -/
@[nolint defsWithUnderscore]
def IsSemiclassicalTrajectory (b b' : ℝ → ℝ) (n p : ℝ → ℝ) : Prop :=
  ∀ t : ℝ, HasDerivAt n (-2 * b (n t) * Real.sin (p t)) t ∧
    HasDerivAt p (-2 * b' (n t) * Real.cos (p t)) t

theorem isSemiclassicalTrajectory_iff (b b' : ℝ → ℝ) (n p : ℝ → ℝ) :
    IsSemiclassicalTrajectory b b' n p ↔
      ∀ t : ℝ, HasDerivAt n (-2 * b (n t) * Real.sin (p t)) t ∧
        HasDerivAt p (-2 * b' (n t) * Real.cos (p t)) t := by rw [IsSemiclassicalTrajectory]

/-- Keldysh kinetic term identity `p_+ n_+' - p_- n_-' = p_q n_c' + p_c n_q'`. -/
theorem keldysh_kinetic_identity (pp pm dnp dnm : ℝ) :
    pp * dnp - pm * dnm =
      (pp - pm) * ((dnp + dnm) / 2) + ((pp + pm) / 2) * (dnp - dnm) := by ring

/-- Partial derivative `∂_p H_eff(n, p) = -2 * b(n) * sin p`. -/
theorem hasDerivAt_semiclassicalHam_p (b : ℝ → ℝ) (n p : ℝ) :
    HasDerivAt (fun q ↦ semiclassicalHam b n q) (-2 * b n * Real.sin p) p := by
  simpa [semiclassicalHam_apply, mul_assoc, mul_comm, mul_left_comm] using
    (Real.hasDerivAt_cos p).const_mul (2 * b n)

/-- Partial derivative `∂_n H_eff(n, p) = 2 * b'(n) * cos p`. -/
theorem hasDerivAt_semiclassicalHam_n {b : ℝ → ℝ} {b' n p : ℝ} (hb : HasDerivAt b b' n) :
    HasDerivAt (fun m ↦ semiclassicalHam b m p) (2 * b' * Real.cos p) n := by
  simpa [semiclassicalHam_apply, mul_assoc, mul_comm, mul_left_comm] using
    (hb.const_mul 2).mul_const (Real.cos p)

/-- Conservation of `semiclassicalHam` along any classical trajectory. -/
theorem semiclassicalHam_const_of_trajectory {b b' n p : ℝ → ℝ}
    (hbn : ∀ t : ℝ, HasDerivAt (fun s ↦ b (n s)) (b' (n t) * deriv n t) t)
    (htraj : IsSemiclassicalTrajectory b b' n p) (t : ℝ) :
    semiclassicalHam b (n t) (p t) = semiclassicalHam b (n 0) (p 0) := by
  have hE : ∀ s : ℝ, HasDerivAt (fun r ↦ semiclassicalHam b (n r) (p r)) 0 s := fun s ↦ by
    obtain ⟨hn, hp⟩ := htraj s
    have h1 := hbn s; rw [hn.deriv] at h1
    refine ((h1.const_mul 2).fun_mul hp.cos).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ by simp [semiclassicalHam_apply]) |>.congr_deriv ?_
    ring
  exact is_const_of_deriv_eq_zero (fun s ↦ (hE s).differentiableAt) (fun s ↦ (hE s).deriv) t 0

/-- Conservation of `semiclassicalHam` when `b` is everywhere differentiable with `b'`. -/
theorem semiclassicalHam_const_of_hasDerivAt {b b' n p : ℝ → ℝ}
    (hb : ∀ x : ℝ, HasDerivAt b (b' x) x)
    (htraj : IsSemiclassicalTrajectory b b' n p) (t : ℝ) :
    semiclassicalHam b (n t) (p t) = semiclassicalHam b (n 0) (p 0) :=
  semiclassicalHam_const_of_trajectory (fun s ↦ by
    obtain ⟨hn, _⟩ := htraj s
    have hcomp : HasDerivAt (fun r ↦ b (n r)) (b' (n s) * (-2 * b (n s) * Real.sin (p s))) s :=
      ((hb (n s)).comp s hn).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)
    simpa [hn.deriv] using hcomp) htraj t

/-- Level-set invariant `n(t) * cos(p(t)) = n(0) * cos(p(0))` for linear `b(n) = α * n`. -/
theorem linear_trajectory_invariant {α : ℝ} (hα : α ≠ 0) {n p : ℝ → ℝ}
    (htraj : IsSemiclassicalTrajectory (fun x ↦ α * x) (fun _ ↦ α) n p) (t : ℝ) :
    n t * Real.cos (p t) = n 0 * Real.cos (p 0) := by
  have h := semiclassicalHam_const_of_hasDerivAt
    (fun x ↦ by simpa using (hasDerivAt_id x).const_mul α) htraj t
  simp only [semiclassicalHam_apply] at h
  exact mul_left_cancel₀ (mul_ne_zero two_ne_zero hα) (by nlinarith)

/-! ### Linear Fixed Point `b(n) = α * n` and Hyperbolic Trajectories -/

private theorem linear_ode_unique {c : ℝ} {f : ℝ → ℝ}
    (hf : ∀ t : ℝ, HasDerivAt f (c * f t) t) (t : ℝ) : f t = f 0 * Real.exp (c * t) := by
  have hg : ∀ s : ℝ, HasDerivAt (fun r ↦ f r * Real.exp (-c * r)) 0 s := fun s ↦
    ((hf s).fun_mul (exp_mul_hasDerivAt (-c) s)).congr_deriv (by ring)
  have hconst := is_const_of_deriv_eq_zero (fun s ↦ (hg s).differentiableAt)
    (fun s ↦ (hg s).deriv) t 0
  simp only [mul_zero, Real.exp_zero, mul_one] at hconst
  calc f t = (f t * Real.exp (-c * t)) * Real.exp (c * t) := by
        simp [mul_assoc, ← Real.exp_add]
    _ = f 0 * Real.exp (c * t) := by rw [hconst]

private theorem angular_eq_of_cos_eq_zero {α : ℝ} {p : ℝ → ℝ}
    (hp : ∀ t : ℝ, HasDerivAt p (-2 * α * Real.cos (p t)) t)
    (hp0 : Real.cos (p 0) = 0) (t : ℝ) : p t = p 0 := by
  let w : ℝ → ℝ := fun s ↦ (p s - p 0) ^ 2
  have hw : ∀ s, HasDerivAt w
      (2 * (p s - p 0) * (2 * α * Real.sin (p 0) * Real.sin (p s - p 0))) s := fun s ↦ by
    have hcos : Real.cos (p s) = -Real.sin (p 0) * Real.sin (p s - p 0) := by
      calc Real.cos (p s) = Real.cos ((p s - p 0) + p 0) := congrArg Real.cos (by ring)
        _ = -Real.sin (p 0) * Real.sin (p s - p 0) := by rw [Real.cos_add, hp0]; ring
    simpa [pow_one] using (((hp s).sub_const (p 0)).congr_deriv (by rw [hcos]; ring)).fun_pow 2
  have hbound : ∀ s, |deriv w s| ≤ 4 * |α| * w s := fun s ↦ by
    rw [(hw s).deriv]
    have hsin : |Real.sin (p 0) * Real.sin (p s - p 0)| ≤ |p s - p 0| := by
      rw [abs_mul]
      exact (mul_le_mul (Real.abs_sin_le_one _) Real.abs_sin_le_abs
        (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
    calc |2 * (p s - p 0) * (2 * α * Real.sin (p 0) * Real.sin (p s - p 0))|
        = 4 * |α| * |p s - p 0| * |Real.sin (p 0) * Real.sin (p s - p 0)| := by
          simp only [abs_mul, abs_two]; ring
      _ ≤ 4 * |α| * |p s - p 0| * |p s - p 0| := mul_le_mul_of_nonneg_left hsin (by positivity)
      _ = 4 * |α| * w s := by rw [mul_assoc, ← sq, sq_abs]
  have hwt : w t = 0 := by
    rcases le_total 0 t with ht | ht
    · have hz := antitoneOn_Ici_of_deriv (a := 0) (f := fun s ↦ Real.exp (-(4 * |α|) * s) * w s)
        (f' := fun s ↦ Real.exp (-(4 * |α|) * s) * (deriv w s - 4 * |α| * w s))
        (fun s _ ↦ ((exp_mul_hasDerivAt (-(4 * |α|)) s).fun_mul (hw s)).congr_deriv (by
          rw [(hw s).deriv]; ring))
        (fun s _ ↦ mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
          (sub_nonpos.mpr ((le_abs_self _).trans (hbound s)))) Set.self_mem_Ici ht ht
      simp only [w, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        mul_zero] at hz
      exact le_antisymm (by nlinarith [Real.exp_pos (-(4 * |α|) * t)]) (sq_nonneg _)
    · have hz := monotoneOn_Ici_of_deriv (a := t) (f := fun s ↦ Real.exp (4 * |α| * s) * w s)
        (f' := fun s ↦ Real.exp (4 * |α| * s) * (deriv w s + 4 * |α| * w s))
        (fun s _ ↦ ((exp_mul_hasDerivAt (4 * |α|) s).fun_mul (hw s)).congr_deriv (by
          rw [(hw s).deriv]; ring))
        (fun s _ ↦ mul_nonneg (Real.exp_pos _).le
          (by linarith [neg_le_abs (deriv w s), hbound s])) Set.self_mem_Ici ht ht
      simp only [w, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        mul_zero] at hz
      exact le_antisymm (by nlinarith [Real.exp_pos (4 * |α| * t)]) (sq_nonneg _)
  linarith [sq_eq_zero_iff.mp hwt]

/-- Growing invariant manifold `p = -π / 2`, `n(t) = n₀ * exp(2 * α * t)`. -/
theorem linear_growing_manifold_trajectory (α n₀ : ℝ) :
    IsSemiclassicalTrajectory (fun x ↦ α * x) (fun _ ↦ α)
      (fun t ↦ n₀ * Real.exp (2 * α * t)) (fun _ ↦ -Real.pi / 2) := fun t ↦
  ⟨(((exp_mul_hasDerivAt (2 * α) t).const_mul n₀).congr_deriv (by
    rw [neg_div, Real.sin_neg, Real.sin_pi_div_two]; ring)),
   ((hasDerivAt_const t (-Real.pi / 2)).congr_deriv (by
    rw [neg_div, Real.cos_neg, Real.cos_pi_div_two]; ring))⟩

/-- Decaying invariant manifold `p = π / 2`, `n(t) = n₀ * exp(-2 * α * t)`. -/
theorem linear_decaying_manifold_trajectory (α n₀ : ℝ) :
    IsSemiclassicalTrajectory (fun x ↦ α * x) (fun _ ↦ α)
      (fun t ↦ n₀ * Real.exp (-2 * α * t)) (fun _ ↦ Real.pi / 2) := fun t ↦
  ⟨(((exp_mul_hasDerivAt (-2 * α) t).const_mul n₀).congr_deriv (by
    rw [Real.sin_pi_div_two]; ring)),
   ((hasDerivAt_const t (Real.pi / 2)).congr_deriv (by rw [Real.cos_pi_div_two]; ring))⟩

/-- Uniqueness along the growing invariant manifold `p(0) = -π / 2`. -/
theorem eq_of_linear_manifold {α : ℝ} {n p : ℝ → ℝ}
    (htraj : IsSemiclassicalTrajectory (fun x ↦ α * x) (fun _ ↦ α) n p)
    (hp0 : p 0 = -Real.pi / 2) :
    ∀ t : ℝ, n t = n 0 * Real.exp (2 * α * t) ∧ p t = -Real.pi / 2 := by
  have hp_eq : ∀ t, p t = -Real.pi / 2 := fun t ↦ by
    have h := angular_eq_of_cos_eq_zero (fun s ↦ (htraj s).2)
      (by rw [hp0, neg_div, Real.cos_neg, Real.cos_pi_div_two]) t
    rwa [hp0] at h
  refine fun t ↦ ⟨linear_ode_unique (fun s ↦ ?_) t, hp_eq t⟩
  have hn := (htraj s).1
  rw [hp_eq s, neg_div, Real.sin_neg, Real.sin_pi_div_two] at hn
  exact hn.congr_deriv (by ring)

/-- Uniqueness along the decaying invariant manifold `p(0) = π / 2`. -/
theorem eq_of_linear_manifold_decaying {α : ℝ} {n p : ℝ → ℝ}
    (htraj : IsSemiclassicalTrajectory (fun x ↦ α * x) (fun _ ↦ α) n p)
    (hp0 : p 0 = Real.pi / 2) :
    ∀ t : ℝ, n t = n 0 * Real.exp (-2 * α * t) ∧ p t = Real.pi / 2 := by
  have hp_eq : ∀ t, p t = Real.pi / 2 := fun t ↦ by
    have h := angular_eq_of_cos_eq_zero (fun s ↦ (htraj s).2)
      (by rw [hp0, Real.cos_pi_div_two]) t
    rwa [hp0] at h
  refine fun t ↦ ⟨linear_ode_unique (fun s ↦ ?_) t, hp_eq t⟩
  have hn := (htraj s).1
  rw [hp_eq s, Real.sin_pi_div_two] at hn
  exact hn.congr_deriv (by ring)

/-- Linearized transverse angular equation `δp' = -2 * α * δp` has unique solution
`δp(t) = δp(0) * exp(-2 * α * t)`. -/
theorem linearized_angular_eq {α : ℝ} {δp : ℝ → ℝ}
    (hδp : ∀ t : ℝ, HasDerivAt δp (-2 * α * δp t) t) (t : ℝ) :
    δp t = δp 0 * Real.exp (-2 * α * t) := linear_ode_unique hδp t

/-- Transverse angular fluctuations around `p = -π / 2` decay exponentially to `0` for `α > 0`. -/
theorem linearized_angular_tendsto_zero {α : ℝ} (hα : 0 < α) {δp : ℝ → ℝ}
    (hδp : ∀ t : ℝ, HasDerivAt δp (-2 * α * δp t) t) : Tendsto δp atTop (𝓝 0) := by
  rw [show δp = fun t ↦ δp 0 * Real.exp (-2 * α * t) from funext (linearized_angular_eq hδp)]
  simpa using (tendsto_exp_neg_mul_atTop (by positivity : 0 < 2 * α)).const_mul (δp 0)

/-- Exact nonlinear angular trajectory `p(t)` solving `p' = -2 * α * cos p` with `p(0) = p₀`. -/
@[nolint defsWithUnderscore]
def linearAngularSol (α p₀ t : ℝ) : ℝ :=
  -Real.pi / 2 + 2 * Real.arctan (Real.tan ((p₀ + Real.pi / 2) / 2) * Real.exp (-2 * α * t))

@[simp]
theorem linearAngularSol_apply (α p₀ t : ℝ) :
    linearAngularSol α p₀ t = -Real.pi / 2 +
      2 * Real.arctan (Real.tan ((p₀ + Real.pi / 2) / 2) * Real.exp (-2 * α * t)) := by
  rw [linearAngularSol]

/-- Initial value `linearAngularSol α p₀ 0 = p₀` for `p₀ ∈ (-3π / 2, π / 2)`. -/
theorem linearAngularSol_zero {α p₀ : ℝ} (hlo : -(3 * Real.pi / 2) < p₀)
    (hhi : p₀ < Real.pi / 2) : linearAngularSol α p₀ 0 = p₀ := by
  simp only [linearAngularSol_apply, mul_zero, Real.exp_zero, mul_one]
  rw [Real.arctan_tan (by linarith) (by linarith)]; ring

/-- `linearAngularSol α p₀` solves `p' = -2 * α * cos p` for all `t : ℝ`. -/
theorem linearAngularSol_hasDerivAt (α p₀ t : ℝ) :
    HasDerivAt (linearAngularSol α p₀) (-2 * α * Real.cos (linearAngularSol α p₀ t)) t := by
  set u : ℝ := Real.tan ((p₀ + Real.pi / 2) / 2) * Real.exp (-2 * α * t)
  have hu := (exp_mul_hasDerivAt (-2 * α) t).const_mul (Real.tan ((p₀ + Real.pi / 2) / 2))
  refine ((hu.arctan.const_mul 2).const_add (-Real.pi / 2)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun s ↦ by simp [linearAngularSol_apply]) |>.congr_deriv ?_
  have hcos : Real.cos (-Real.pi / 2 + 2 * Real.arctan u) = 2 * u / (1 + u ^ 2) := by
    rw [show -Real.pi / 2 + 2 * Real.arctan u = 2 * Real.arctan u - Real.pi / 2 by ring,
      Real.cos_sub_pi_div_two, Real.sin_two_mul, Real.sin_arctan, Real.cos_arctan]
    have hsq : √(1 + u ^ 2) * √(1 + u ^ 2) = 1 + u ^ 2 := Real.mul_self_sqrt (by positivity)
    calc 2 * (u / √(1 + u ^ 2)) * (1 / √(1 + u ^ 2))
        = 2 * u / (√(1 + u ^ 2) * √(1 + u ^ 2)) := by ring
      _ = 2 * u / (1 + u ^ 2) := by rw [hsq]
  rw [linearAngularSol_apply]; change _ = -2 * α * Real.cos (-Real.pi / 2 + 2 * Real.arctan u)
  rw [hcos]; dsimp only [u]; ring

/-- For `α > 0`, `linearAngularSol α p₀ t → -π / 2` as `t → ∞`. -/
theorem linearAngularSol_tendsto {α : ℝ} (hα : 0 < α) (p₀ : ℝ) :
    Tendsto (linearAngularSol α p₀) atTop (𝓝 (-Real.pi / 2)) := by
  have hu : Tendsto (fun t ↦ Real.tan ((p₀ + Real.pi / 2) / 2) * Real.exp (-2 * α * t))
      atTop (𝓝 0) := by
    simpa using (tendsto_exp_neg_mul_atTop (by positivity : 0 < 2 * α)).const_mul _
  have harc : Tendsto
      (fun t ↦ Real.arctan (Real.tan ((p₀ + Real.pi / 2) / 2) * Real.exp (-2 * α * t)))
      atTop (𝓝 0) := by
    have hcomp := (Real.continuous_arctan.tendsto 0).comp hu
    simpa [Real.arctan_zero, Function.comp_def] using hcomp
  have hlim : Tendsto (fun t ↦ -Real.pi / 2 +
      2 * Real.arctan (Real.tan ((p₀ + Real.pi / 2) / 2) * Real.exp (-2 * α * t)))
      atTop (𝓝 (-Real.pi / 2)) := by
    simpa using (harc.const_mul 2).const_add (-Real.pi / 2)
  exact hlim.congr fun t ↦ (linearAngularSol_apply α p₀ t).symm

/-- Exact closed-form radial trajectory `n(t) = n₀ * (cosh(2αt) - sin(p₀) * sinh(2αt))`. -/
@[nolint defsWithUnderscore]
def linearRadialSol (α n₀ p₀ t : ℝ) : ℝ :=
  n₀ * (Real.cosh (2 * α * t) - Real.sin p₀ * Real.sinh (2 * α * t))

@[simp]
theorem linearRadialSol_apply (α n₀ p₀ t : ℝ) : linearRadialSol α n₀ p₀ t =
    n₀ * (Real.cosh (2 * α * t) - Real.sin p₀ * Real.sinh (2 * α * t)) := by
  rw [linearRadialSol]

theorem linearRadialSol_zero (α n₀ p₀ : ℝ) : linearRadialSol α n₀ p₀ 0 = n₀ := by
  simp [linearRadialSol_apply]

private theorem sin_eq_tan_half {p₀ : ℝ} (hlo : -(Real.pi / 2) < p₀) (hhi : p₀ < Real.pi / 2) :
    Real.sin p₀ = (Real.tan ((p₀ + Real.pi / 2) / 2) ^ 2 - 1) /
      (Real.tan ((p₀ + Real.pi / 2) / 2) ^ 2 + 1) := by
  set θ : ℝ := (p₀ + Real.pi / 2) / 2
  have hcos : Real.cos θ ≠ 0 :=
    (Real.cos_pos_of_mem_Ioo ⟨by dsimp [θ]; linarith, by dsimp [θ]; linarith⟩).ne'
  rw [show p₀ = 2 * θ - Real.pi / 2 by simp [θ]; ring, Real.sin_sub_pi_div_two,
    Real.cos_two_mul, Real.tan_eq_sin_div_cos]
  have h1 : Real.cos θ ^ 2 = 1 - Real.sin θ ^ 2 := by linarith [Real.sin_sq_add_cos_sq θ]
  field_simp; rw [h1]; ring

private theorem linearRadialSol_hasDerivAt {α n₀ p₀ : ℝ}
    (hlo : -(Real.pi / 2) < p₀) (hhi : p₀ < Real.pi / 2) (t : ℝ) :
    HasDerivAt (linearRadialSol α n₀ p₀)
      (-2 * (α * linearRadialSol α n₀ p₀ t) * Real.sin (linearAngularSol α p₀ t)) t := by
  have hcosh : HasDerivAt (fun s ↦ Real.cosh (2 * α * s))
      (Real.sinh (2 * α * t) * (2 * α)) t := by
    simpa using ((hasDerivAt_id t).const_mul (2 * α)).cosh
  have hsinh : HasDerivAt (fun s ↦ Real.sinh (2 * α * s))
      (Real.cosh (2 * α * t) * (2 * α)) t := by
    simpa using ((hasDerivAt_id t).const_mul (2 * α)).sinh
  refine ((hcosh.fun_sub (hsinh.const_mul (Real.sin p₀))).const_mul n₀).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun s ↦ by simp [linearRadialSol_apply]) |>.congr_deriv ?_
  set c := Real.tan ((p₀ + Real.pi / 2) / 2)
  set E := Real.exp (2 * α * t); have hE : E ≠ 0 := (Real.exp_pos _).ne'
  set u := c * E⁻¹
  have hsin_ang : Real.sin (linearAngularSol α p₀ t) = (u ^ 2 - 1) / (u ^ 2 + 1) := by
    rw [show linearAngularSol α p₀ t = 2 * Real.arctan u - Real.pi / 2 by
        simp [linearAngularSol_apply, u, c, E, Real.exp_neg]; ring,
      Real.sin_sub_pi_div_two, Real.cos_two_mul, Real.cos_arctan, div_pow, one_pow,
      Real.sq_sqrt (by positivity)]
    have : 1 + u ^ 2 ≠ 0 := by positivity
    field_simp; ring
  rw [linearRadialSol_apply, hsin_ang, sin_eq_tan_half hlo hhi, Real.cosh_eq, Real.sinh_eq,
    Real.exp_neg]
  have hc1 : c ^ 2 + 1 ≠ 0 := by positivity
  have hu1 : u ^ 2 + 1 ≠ 0 := by positivity
  change n₀ * ((E - E⁻¹) / 2 * (2 * α) - (c ^ 2 - 1) / (c ^ 2 + 1) * ((E + E⁻¹) / 2 * (2 * α))) =
    -2 * (α * (n₀ * ((E + E⁻¹) / 2 - (c ^ 2 - 1) / (c ^ 2 + 1) * ((E - E⁻¹) / 2)))) *
      ((u ^ 2 - 1) / (u ^ 2 + 1))
  dsimp only [u]; field_simp; ring

/-- Complete closed-form 2D trajectory `(linearRadialSol α n₀ p₀, linearAngularSol α p₀)`
for any initial condition `(n₀, p₀)` with `p₀ ∈ (-π / 2, π / 2)`. -/
theorem linear_general_trajectory (α n₀ : ℝ) {p₀ : ℝ}
    (hlo : -(Real.pi / 2) < p₀) (hhi : p₀ < Real.pi / 2) :
    IsSemiclassicalTrajectory (fun x ↦ α * x) (fun _ ↦ α)
      (linearRadialSol α n₀ p₀) (linearAngularSol α p₀) :=
  fun t ↦ ⟨linearRadialSol_hasDerivAt hlo hhi t, linearAngularSol_hasDerivAt α p₀ t⟩

/-- Positivity `n(t) > 0` for all `t : ℝ` along `linearRadialSol` when `n₀ > 0` and
`p₀ ∈ (-π / 2, π / 2)`. -/
theorem linearRadialSol_pos {α n₀ p₀ : ℝ} (hn₀ : 0 < n₀)
    (hlo : -(Real.pi / 2) < p₀) (hhi : p₀ < Real.pi / 2) (t : ℝ) :
    0 < linearRadialSol α n₀ p₀ t := by
  rw [linearRadialSol_apply]
  refine mul_pos hn₀ ?_
  have hsin : |Real.sin p₀| < 1 := abs_lt.mpr
    ⟨by simpa [Real.sin_neg, Real.sin_pi_div_two] using
        Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith) (by linarith) hlo,
     by simpa [Real.sin_pi_div_two] using
        Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith) le_rfl hhi⟩
  have hsinh : |Real.sinh (2 * α * t)| < Real.cosh (2 * α * t) :=
    abs_lt.mpr (abs_lt_of_sq_lt_sq' (by linarith [Real.cosh_sq_sub_sinh_sq (2 * α * t)])
      (Real.cosh_pos _).le)
  have hprod : Real.sin p₀ * Real.sinh (2 * α * t) ≤ |Real.sinh (2 * α * t)| :=
    (le_abs_self _).trans ((abs_mul _ _).trans_le
      (by simpa using mul_le_mul_of_nonneg_right hsin.le (abs_nonneg _)))
  linarith

/-- Late-time exponential growth `n(t) ~ (n₀ * (1 - sin p₀) / 2) * exp(2 * α * t)` with
Lyapunov exponent `λ_K = 2 * α` for `α > 0`, `n₀ > 0`, `p₀ ∈ (-π / 2, π / 2)`. -/
theorem linearRadialSol_asymptotic {α n₀ p₀ : ℝ} (hα : 0 < α) (hn₀ : 0 < n₀)
    (hlo : -(Real.pi / 2) < p₀) (hhi : p₀ < Real.pi / 2) :
    Tendsto
      (fun t ↦ linearRadialSol α n₀ p₀ t / ((n₀ * (1 - Real.sin p₀) / 2) * Real.exp (2 * α * t)))
      atTop (𝓝 1) := by
  have hsin : Real.sin p₀ < 1 := by
    simpa [Real.sin_pi_div_two] using
      Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith) le_rfl hhi
  have hpre : n₀ * (1 - Real.sin p₀) / 2 ≠ 0 := by positivity
  have hcongr :
      (fun t ↦ linearRadialSol α n₀ p₀ t /
        ((n₀ * (1 - Real.sin p₀) / 2) * Real.exp (2 * α * t))) =
      (fun t ↦ 1 + ((1 + Real.sin p₀) / (1 - Real.sin p₀)) * Real.exp (-4 * α * t)) := by
    ext t
    rw [linearRadialSol_apply, Real.cosh_eq, Real.sinh_eq, Real.exp_neg]
    have hE1 : Real.exp (2 * α * t) ≠ 0 := (Real.exp_pos _).ne'
    have hE3 : Real.exp (-4 * α * t) = (Real.exp (2 * α * t))⁻¹ ^ 2 := by
      rw [show (-4 * α * t : ℝ) = (2 : ℕ) * (-(2 * α * t)) by norm_num; ring,
        Real.exp_nat_mul, Real.exp_neg]
    have h1s : 1 - Real.sin p₀ ≠ 0 := sub_ne_zero.mpr hsin.ne'
    rw [hE3]; field_simp; ring
  rw [hcongr]
  simpa using ((tendsto_exp_neg_mul_atTop (by positivity : 0 < 4 * α)).const_mul
    ((1 + Real.sin p₀) / (1 - Real.sin p₀))).const_add 1

/-- Phase-portrait angular flow sign: for `α > 0`, `p' < 0` on `(-π / 2, π / 2)` and `p' > 0`
on `(-3π / 2, -π / 2)` and `(π / 2, 3π / 2)`. -/
theorem linear_phase_portrait_angular_sign {α : ℝ} (hα : 0 < α) (p : ℝ) :
    ((-(Real.pi / 2) < p ∧ p < Real.pi / 2) → -2 * α * Real.cos p < 0) ∧
      ((Real.pi / 2 < p ∧ p < 3 * Real.pi / 2) → 0 < -2 * α * Real.cos p) ∧
      ((-(3 * Real.pi / 2) < p ∧ p < -(Real.pi / 2)) → 0 < -2 * α * Real.cos p) := by
  refine ⟨fun ⟨h1, h2⟩ ↦ ?_, fun ⟨h1, h2⟩ ↦ ?_, fun ⟨h1, h2⟩ ↦ ?_⟩
  · nlinarith [Real.cos_pos_of_mem_Ioo ⟨h1, h2⟩]
  · nlinarith [Real.cos_pos_of_mem_Ioo (x := p - Real.pi) ⟨by linarith, by linarith⟩,
      show Real.cos (p - Real.pi) = -Real.cos p by
        rw [Real.cos_sub, Real.cos_pi, Real.sin_pi]; ring]
  · nlinarith [Real.cos_pos_of_mem_Ioo (x := p + Real.pi) ⟨by linarith, by linarith⟩,
      show Real.cos (p + Real.pi) = -Real.cos p by
        rw [Real.cos_add, Real.cos_pi, Real.sin_pi]; ring]

/-- Phase-portrait radial flow sign: for `α > 0` and `n > 0`, `n' > 0` on `(-π, 0)` (including
the growing manifold `p = -π / 2`) and `n' < 0` on `(0, π)` (including `p = π / 2`). -/
theorem linear_phase_portrait_radial_sign {α n : ℝ} (hα : 0 < α) (hn : 0 < n) (p : ℝ) :
    ((-(Real.pi) < p ∧ p < 0) → 0 < -2 * α * n * Real.sin p) ∧
      ((0 < p ∧ p < Real.pi) → -2 * α * n * Real.sin p < 0) := by
  refine ⟨fun ⟨h1, h2⟩ ↦ ?_, fun ⟨h1, h2⟩ ↦ ?_⟩
  · have hsin : Real.sin p < 0 := by
      simpa [Real.sin_neg] using Real.sin_pos_of_pos_of_lt_pi (x := -p) (by linarith) (by linarith)
    nlinarith [mul_pos hα hn]
  · have hsin : 0 < Real.sin p := Real.sin_pos_of_pos_of_lt_pi h1 h2
    nlinarith [mul_pos hα hn]

/-- U-shaped trajectory lower bound: for `n₀ > 0` and `p₀ ∈ (-π / 2, π / 2)`, `n(t) ≥ n₀ * cos p₀`
for all `t : ℝ`. -/
theorem linear_phase_portrait_radial_turnaround {α n₀ p₀ : ℝ} (hα : α ≠ 0) (hn₀ : 0 < n₀)
    (hlo : -(Real.pi / 2) < p₀) (hhi : p₀ < Real.pi / 2) (t : ℝ) :
    n₀ * Real.cos p₀ ≤ linearRadialSol α n₀ p₀ t := by
  have hinv := linear_trajectory_invariant hα (linear_general_trajectory α n₀ hlo hhi) t
  simp only [linearRadialSol_zero, linearAngularSol_zero (by linarith [Real.pi_pos]) hhi] at hinv
  have hpos := linearRadialSol_pos (α := α) hn₀ hlo hhi t
  calc n₀ * Real.cos p₀ = linearRadialSol α n₀ p₀ t * Real.cos (linearAngularSol α p₀ t) :=
        hinv.symm
    _ ≤ linearRadialSol α n₀ p₀ t := by
      simpa using mul_le_mul_of_nonneg_left (Real.cos_le_one _) hpos.le

/-- Sign preservation and strip confinement for `b(n) = α * n`: if `n(0) > 0` and
`p(0) ∈ (-π / 2, π / 2)`, then `n(t) > 0`, `cos(p(t)) > 0`, and `p(t) ∈ (-π / 2, π / 2)` for all
`t : ℝ`. -/
theorem linear_trajectory_cos_sign_preserved {α : ℝ} {n p : ℝ → ℝ}
    (htraj : IsSemiclassicalTrajectory (fun x ↦ α * x) (fun _ ↦ α) n p)
    (hn0 : 0 < n 0) (hlo : -(Real.pi / 2) < p 0) (hhi : p 0 < Real.pi / 2) (t : ℝ) :
    0 < n t ∧ 0 < Real.cos (p t) ∧ -(Real.pi / 2) < p t ∧ p t < Real.pi / 2 := by
  by_cases hα : α = 0
  · subst hα
    have hn_c : n t = n 0 := is_const_of_deriv_eq_zero
      (fun s ↦ (htraj s).1.differentiableAt) (fun s ↦ by simpa using (htraj s).1.deriv) t 0
    have hp_c : p t = p 0 := is_const_of_deriv_eq_zero
      (fun s ↦ (htraj s).2.differentiableAt) (fun s ↦ by simpa using (htraj s).2.deriv) t 0
    rw [hn_c, hp_c]
    exact ⟨hn0, Real.cos_pos_of_mem_Ioo ⟨hlo, hhi⟩, hlo, hhi⟩
  · have hinv : ∀ s : ℝ, 0 < n s * Real.cos (p s) := fun s ↦ by
      rw [linear_trajectory_invariant hα htraj s]
      exact mul_pos hn0 (Real.cos_pos_of_mem_Ioo ⟨hlo, hhi⟩)
    have hn_ne : ∀ s : ℝ, n s ≠ 0 := fun s h ↦ by simpa [h] using hinv s
    have hcos_ne : ∀ s : ℝ, Real.cos (p s) ≠ 0 := fun s h ↦ by simpa [h] using hinv s
    have hn_cont : Continuous n := continuous_iff_continuousAt.mpr fun s ↦ (htraj s).1.continuousAt
    have hp_cont : Continuous p := continuous_iff_continuousAt.mpr fun s ↦ (htraj s).2.continuousAt
    have hn_pos : 0 < n t := by
      by_contra hle; push Not at hle
      have hmem : (0 : ℝ) ∈ Set.uIcc (n t) (n 0) := Set.mem_uIcc.mpr (Or.inl ⟨hle, hn0.le⟩)
      obtain ⟨s, _, hs⟩ := intermediate_value_uIcc hn_cont.continuousOn hmem
      exact hn_ne s hs
    have hpt_lo : -(Real.pi / 2) < p t := by
      by_contra hle; push Not at hle
      have hmem : -(Real.pi / 2) ∈ Set.uIcc (p t) (p 0) := Set.mem_uIcc.mpr (Or.inl ⟨hle, hlo.le⟩)
      obtain ⟨s, _, hs⟩ := intermediate_value_uIcc hp_cont.continuousOn hmem
      exact hcos_ne s (by rw [hs, Real.cos_neg, Real.cos_pi_div_two])
    have hpt_hi : p t < Real.pi / 2 := by
      by_contra hle; push Not at hle
      have hmem : Real.pi / 2 ∈ Set.uIcc (p 0) (p t) := Set.mem_uIcc.mpr (Or.inl ⟨hhi.le, hle⟩)
      obtain ⟨s, _, hs⟩ := intermediate_value_uIcc hp_cont.continuousOn hmem
      exact hcos_ne s (by rw [hs, Real.cos_pi_div_two])
    exact ⟨hn_pos, Real.cos_pos_of_mem_Ioo ⟨hpt_lo, hpt_hi⟩, hpt_lo, hpt_hi⟩

/-- Unique global turnaround minimum along `linearRadialSol`: for `α ≠ 0`, `n₀ > 0`, and
`p₀ ∈ (-π / 2, π / 2)`, there exists a turnaround time `tStar` where `p(tStar) = 0` and
`n(tStar) = n₀ * cos p₀` is the strict global minimum of `n` on `ℝ`. -/
theorem linearRadialSol_minimum_at_turnaround {α n₀ p₀ : ℝ} (hα : α ≠ 0) (hn₀ : 0 < n₀)
    (hlo : -(Real.pi / 2) < p₀) (hhi : p₀ < Real.pi / 2) :
    ∃ tStar : ℝ,
      linearAngularSol α p₀ tStar = 0 ∧
      linearRadialSol α n₀ p₀ tStar = n₀ * Real.cos p₀ ∧
      (∀ t : ℝ, linearRadialSol α n₀ p₀ tStar ≤ linearRadialSol α n₀ p₀ t) ∧
      (∀ t : ℝ, t ≠ tStar → linearRadialSol α n₀ p₀ tStar < linearRadialSol α n₀ p₀ t) := by
  set c : ℝ := Real.tan ((p₀ + Real.pi / 2) / 2)
  have hc_pos : 0 < c := by
    dsimp only [c]; rw [Real.tan_eq_sin_div_cos]
    exact div_pos
      (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith))
      (Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩)
  obtain ⟨N, hN⟩ := (Real.tendsto_exp_neg_atTop_nhds_zero.eventually (gt_mem_nhds hc_pos)).exists
  have hc_lt : c < Real.exp c := lt_of_lt_of_le (lt_add_one c) (Real.add_one_le_exp c)
  obtain ⟨r, _, hr⟩ := intermediate_value_uIcc Real.continuous_exp.continuousOn
    (Set.mem_uIcc.mpr (Or.inl ⟨hN.le, hc_lt.le⟩))
  set tStar : ℝ := r / (2 * α)
  have h2α : (2 * α : ℝ) ≠ 0 := mul_ne_zero two_ne_zero hα
  have hexp_star : Real.exp (-2 * α * tStar) = c⁻¹ := by
    rw [show -2 * α * tStar = -r by dsimp [tStar]; field_simp, Real.exp_neg, hr]
  have hp_star : linearAngularSol α p₀ tStar = 0 := by
    rw [linearAngularSol_apply, hexp_star, mul_inv_cancel₀ hc_pos.ne', Real.arctan_one]; ring
  have htraj := linear_general_trajectory α n₀ hlo hhi
  have hp0_eq : linearAngularSol α p₀ 0 = p₀ :=
    linearAngularSol_zero (by linarith [Real.pi_pos]) hhi
  have hn_star : linearRadialSol α n₀ p₀ tStar = n₀ * Real.cos p₀ := by
    have hinv := linear_trajectory_invariant hα htraj tStar
    rw [linearRadialSol_zero, hp0_eq, hp_star, Real.cos_zero, mul_one] at hinv
    exact hinv
  refine ⟨tStar, hp_star, hn_star, fun t ↦ ?_, fun t ht ↦ ?_⟩
  · rw [hn_star]; exact linear_phase_portrait_radial_turnaround hα hn₀ hlo hhi t
  · have hconf := linear_trajectory_cos_sign_preserved htraj
      (by rw [linearRadialSol_zero]; exact hn₀)
      (by rw [hp0_eq]; exact hlo) (by rw [hp0_eq]; exact hhi) t
    have hp_ne : linearAngularSol α p₀ t ≠ 0 := fun hp0 ↦ ht <| by
      have harc : Real.arctan (c * Real.exp (-2 * α * t)) = Real.arctan 1 := by
        rw [Real.arctan_one]; linarith [linearAngularSol_apply α p₀ t]
      have hexp_eq : Real.exp (-2 * α * t) = Real.exp (-2 * α * tStar) := by
        rw [hexp_star]; exact eq_inv_of_mul_eq_one_right (Real.arctan_injective harc)
      exact mul_left_cancel₀ (neg_ne_zero.mpr h2α) (by linarith [Real.exp_injective hexp_eq])
    have hcos_lt : Real.cos (linearAngularSol α p₀ t) < 1 := by
      rcases lt_or_gt_of_ne hp_ne with hneg | hpos
      · have hlt := Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩
          ⟨by linarith [hconf.2.2.1], by linarith⟩ (neg_pos.mpr hneg)
        rwa [Real.cos_neg, Real.cos_zero] at hlt
      · have hlt := Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩
          ⟨hpos.le, by linarith [hconf.2.2.2]⟩ hpos
        rwa [Real.cos_zero] at hlt
    have hinv := linear_trajectory_invariant hα htraj t
    rw [linearRadialSol_zero, hp0_eq] at hinv
    calc linearRadialSol α n₀ p₀ tStar = n₀ * Real.cos p₀ := hn_star
      _ = linearRadialSol α n₀ p₀ t * Real.cos (linearAngularSol α p₀ t) := hinv.symm
      _ < linearRadialSol α n₀ p₀ t * 1 := mul_lt_mul_of_pos_left hcos_lt hconf.1
      _ = linearRadialSol α n₀ p₀ t := mul_one _

end Papers.arxiv_2602_02106

end
end
