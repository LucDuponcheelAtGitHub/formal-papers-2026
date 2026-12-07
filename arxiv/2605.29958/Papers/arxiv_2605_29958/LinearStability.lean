module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ohad Vilk, Baruch Meerson, "Lattice
   Brownian bees with cooperative reproduction: steady states, collapse, and spreading",
   arXiv:2605.29958 (v1), https://arxiv.org/abs/2605.29958. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_29958.Defs

import PaperLib.Analysis.ODE.Sturm
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.ODE.PicardLindelof
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.IntermediateValue
import Papers.arxiv_2605_29958.SteadyStateGeneral
import TauCeti.Analysis.ODE.Gronwall

/-!
# Linear Stability Analysis of Steady States

Linear stability analysis of steady states for cooperative lattice Brownian bees using
standard Lean axioms (`arXiv:2605.29958v2`, Sec. 3.2 `eq:eigenvalue`--`eq:mass_pert` and
Appendix C `eq:v_sigma_ivp`--`eq:J0_mass_slope`):

* `IsLinearEigenmode`, `IsHalfLineEigenSol`, `boundaryDisplacement_compat`, `evenPart`, `oddPart`
  and symmetry decomposition into even and odd sectors on `[0, L]`.
* `odd_eigenvalue_neg`, `isLinearEigenmode_odd_neg`: odd-sector stability (`σ < 0`) for `k ≥ 1`.
* `k1_even_eigenvalues_iff`, `k1_cos_isLinearEigenmode`, `k1_odd_eigenvalues_iff`,
  `k1_linearly_stable`: exact `k = 1` spectrum `σ_n = λ (1 - 4 n^2)` (`n ≥ 1`) and stability.
* `IsShootingPair`, `shootingSol`, `shootingJ`, `shootingJ_continuous`, `shootingJ_zero_eq`,
  `exists_pos_eigenmode_of_three_lt` (`k > 3`), `exists_neg_eigenmode_of_lt_three` (`1 ≤ k < 3`).
-/

namespace Papers.arxiv_2605_29958

public section

open Filter MeasureTheory Set
open scoped NNReal Topology

/-! ### Calculus and norm helpers -/

private lemma hasDerivWithinAt_Icc_piecewise {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {a c b : ℝ} (hac : a ≤ c) (hcb : c ≤ b) {g g₁ g₂ g' : ℝ → F}
    (h1_eq : EqOn g g₁ (Icc a c)) (h2_eq : EqOn g g₂ (Icc c b))
    (h1 : ∀ x ∈ Icc a c, HasDerivWithinAt g₁ (g' x) (Icc a c) x)
    (h2 : ∀ x ∈ Icc c b, HasDerivWithinAt g₂ (g' x) (Icc c b) x) :
    ∀ x ∈ Icc a b, HasDerivWithinAt g (g' x) (Icc a b) x := by
  intro x hx
  rcases lt_trichotomy x c with hxlt | rfl | hxgt
  · exact ((h1 x ⟨hx.1, hxlt.le⟩).congr h1_eq (h1_eq ⟨hx.1, hxlt.le⟩)).mono_of_mem_nhdsWithin
      (Filter.mem_of_superset (inter_mem_nhdsWithin (Icc a b) (Iio_mem_nhds hxlt))
        fun _ hy ↦ ⟨hy.1.1, hy.2.le⟩)
  · rw [← Icc_union_Icc_eq_Icc hac hcb]
    exact ((h1 x ⟨hac, le_rfl⟩).congr h1_eq (h1_eq ⟨hac, le_rfl⟩)).union
      ((h2 x ⟨le_rfl, hcb⟩).congr h2_eq (h2_eq ⟨le_rfl, hcb⟩))
  · exact ((h2 x ⟨hxgt.le, hx.2⟩).congr h2_eq (h2_eq ⟨hxgt.le, hx.2⟩)).mono_of_mem_nhdsWithin
      (Filter.mem_of_superset (inter_mem_nhdsWithin (Icc a b) (Ioi_mem_nhds hxgt))
        fun _ hy ↦ ⟨hy.2.le, hy.1.2⟩)

private lemma integral_eq_sub_of_hasDerivWithinAt_Icc {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [CompleteSpace F] {a b x : ℝ} (hx : x ∈ Icc a b) {g g' : ℝ → F}
    (hg : ∀ s ∈ Icc a b, HasDerivWithinAt g (g' s) (Icc a b) s)
    (hg'_cont : ContinuousOn g' (Icc a b)) : ∫ s in a..x, g' s = g x - g a :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx.1
    (fun s hs ↦ ((hg s ⟨hs.1, hs.2.trans hx.2⟩).continuousWithinAt).mono
      (Icc_subset_Icc_right hx.2))
    (fun s hs ↦ (hg s ⟨hs.1.le, hs.2.le.trans hx.2⟩).hasDerivAt
      (Icc_mem_nhds hs.1 (hs.2.trans_le hx.2)))
    ((hg'_cont.mono (Icc_subset_Icc_right hx.2)).intervalIntegrable_of_Icc (μ := volume) hx.1)

private lemma hasDerivAt_cos_mul (ω x : ℝ) :
    HasDerivAt (fun y ↦ Real.cos (ω * y)) (-ω * Real.sin (ω * x)) x := by
  simpa [Function.comp_def, mul_comm, neg_mul] using
    (Real.hasDerivAt_cos (ω * x)).comp x ((hasDerivAt_id x).const_mul ω)

private lemma hasDerivAt_sin_mul (ω x : ℝ) :
    HasDerivAt (fun y ↦ Real.sin (ω * y)) (ω * Real.cos (ω * x)) x := by
  simpa [Function.comp_def, mul_comm] using
    (Real.hasDerivAt_sin (ω * x)).comp x ((hasDerivAt_id x).const_mul ω)

private lemma hasDerivAt_cosh_mul (r x : ℝ) :
    HasDerivAt (fun y ↦ Real.cosh (r * y)) (r * Real.sinh (r * x)) x := by
  simpa [Function.comp_def, mul_comm] using
    (Real.hasDerivAt_cosh (r * x)).comp x ((hasDerivAt_id x).const_mul r)

private lemma hasDerivAt_sinh_mul (r x : ℝ) :
    HasDerivAt (fun y ↦ Real.sinh (r * y)) (r * Real.cosh (r * x)) x := by
  simpa [Function.comp_def, mul_comm] using
    (Real.hasDerivAt_sinh (r * x)).comp x ((hasDerivAt_id x).const_mul r)

private lemma hasDerivWithinAt_neg_comp_Icc {L : ℝ} {f f' : ℝ → ℝ}
    (hf : ∀ y ∈ Icc (-L) L, HasDerivWithinAt f (f' y) (Icc (-L) L) y)
    {x : ℝ} (hx : x ∈ Icc 0 L) :
    HasDerivWithinAt (fun y ↦ f (-y)) (-f' (-x)) (Icc 0 L) x := by
  have hxneg : -x ∈ Icc (-L) L := ⟨by linarith [hx.2], by linarith [hx.1, hx.2]⟩
  have hmap : MapsTo (fun y : ℝ ↦ -y) (Icc 0 L) (Icc (-L) L) := fun y hy ↦
    ⟨by linarith [hy.2], by linarith [hy.1, hy.2]⟩
  simpa [Function.comp_def] using
    ((hf (-x) hxneg).comp x (hasDerivAt_neg x).hasDerivWithinAt hmap).congr_deriv (by ring)

private lemma prod_rhs_norm_le {K a B : ℝ} (hK1 : 1 ≤ K) (hq : |a| ≤ K) {v₁ v₂ g : ℝ}
    (hg : |g| ≤ B) : ‖(v₂, -a * v₁ + g)‖ ≤ K * ‖(v₁, v₂)‖ + B := by
  have hB : 0 ≤ B := (abs_nonneg g).trans hg
  have hK : 0 ≤ K := zero_le_one.trans hK1
  simp only [Prod.norm_def, Real.norm_eq_abs]
  refine max_le (by nlinarith [le_max_right |v₁| |v₂|, abs_nonneg v₂]) ?_
  calc |-a * v₁ + g| ≤ |a| * |v₁| + |g| := by
        simpa [neg_mul, abs_neg, abs_mul] using abs_add_le (-(a * v₁)) g
    _ ≤ K * |v₁| + B := add_le_add (mul_le_mul_of_nonneg_right hq (abs_nonneg _)) hg
    _ ≤ K * max |v₁| |v₂| + B :=
        add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) hK) le_rfl

/-! ### Linearized eigenvalue problem and boundary displacement -/

/-- Linearized perturbation eigenvalue problem (`eq:eigenvalue`, `eq:bc_compat`, `eq:mass_pert`):
`v` is `C²` on `[-L, L]`, solves `D v'' + k λ u_s(|x|)^(k - 1) v = σ v`, satisfies
`v(L) = v(-L)`, has zero integral `∫_{-L}^L v = 0`, and is nontrivial on `[-L, L]`. -/
def IsLinearEigenmode (D lam : ℝ) (k : ℕ) (L : ℝ) (u_s : ℝ → ℝ) (σ : ℝ) (v : ℝ → ℝ) : Prop :=
  0 < L ∧ (∃ dv ddv : ℝ → ℝ, ContinuousOn ddv (Icc (-L) L) ∧ ∀ x ∈ Icc (-L) L,
    HasDerivWithinAt v (dv x) (Icc (-L) L) x ∧ HasDerivWithinAt dv (ddv x) (Icc (-L) L) x ∧
    D * ddv x + (k : ℝ) * lam * (u_s |x|) ^ (k - 1) * v x = σ * v x) ∧
  v L = v (-L) ∧ (∫ x in (-L)..L, v x) = 0 ∧ ∃ x ∈ Icc (-L) L, v x ≠ 0

theorem isLinearEigenmode_def (D lam : ℝ) (k : ℕ) (L : ℝ) (u_s : ℝ → ℝ) (σ : ℝ) (v : ℝ → ℝ) :
    IsLinearEigenmode D lam k L u_s σ v =
      (0 < L ∧ (∃ dv ddv : ℝ → ℝ, ContinuousOn ddv (Icc (-L) L) ∧ ∀ x ∈ Icc (-L) L,
        HasDerivWithinAt v (dv x) (Icc (-L) L) x ∧ HasDerivWithinAt dv (ddv x) (Icc (-L) L) x ∧
        D * ddv x + (k : ℝ) * lam * (u_s |x|) ^ (k - 1) * v x = σ * v x) ∧
      v L = v (-L) ∧ (∫ x in (-L)..L, v x) = 0 ∧ ∃ x ∈ Icc (-L) L, v x ≠ 0) := by rfl

theorem IsLinearEigenmode.halfWidth_pos {D lam : ℝ} {k : ℕ} {L : ℝ} {u_s : ℝ → ℝ}
    {σ : ℝ} {v : ℝ → ℝ} (h : IsLinearEigenmode D lam k L u_s σ v) : 0 < L :=
  (isLinearEigenmode_def D lam k L u_s σ v ▸ h).1

theorem IsLinearEigenmode.continuousOn {D lam : ℝ} {k : ℕ} {L : ℝ} {u_s : ℝ → ℝ}
    {σ : ℝ} {v : ℝ → ℝ} (h : IsLinearEigenmode D lam k L u_s σ v) :
    ContinuousOn v (Icc (-L) L) := by
  rw [isLinearEigenmode_def] at h; obtain ⟨_, ⟨_, _, _, hode⟩, _⟩ := h
  exact fun x hx ↦ (hode x hx).1.continuousWithinAt

theorem IsLinearEigenmode.boundary_eq {D lam : ℝ} {k : ℕ} {L : ℝ} {u_s : ℝ → ℝ}
    {σ : ℝ} {v : ℝ → ℝ} (h : IsLinearEigenmode D lam k L u_s σ v) : v L = v (-L) :=
  (isLinearEigenmode_def D lam k L u_s σ v ▸ h).2.2.1

theorem IsLinearEigenmode.integral_eq_zero {D lam : ℝ} {k : ℕ} {L : ℝ} {u_s : ℝ → ℝ}
    {σ : ℝ} {v : ℝ → ℝ} (h : IsLinearEigenmode D lam k L u_s σ v) :
    (∫ x in (-L)..L, v x) = 0 :=
  (isLinearEigenmode_def D lam k L u_s σ v ▸ h).2.2.2.1

theorem IsLinearEigenmode.nontrivial {D lam : ℝ} {k : ℕ} {L : ℝ} {u_s : ℝ → ℝ}
    {σ : ℝ} {v : ℝ → ℝ} (h : IsLinearEigenmode D lam k L u_s σ v) :
    ∃ x ∈ Icc (-L) L, v x ≠ 0 :=
  (isLinearEigenmode_def D lam k L u_s σ v ▸ h).2.2.2.2

/-- Half-line linearized eigenvalue ODE on `[0, L]` for a `C²` function `v`. -/
def IsHalfLineEigenSol (D lam : ℝ) (k : ℕ) (L : ℝ) (u_s : ℝ → ℝ) (σ : ℝ) (v : ℝ → ℝ) : Prop :=
  0 < L ∧ (∃ dv ddv : ℝ → ℝ, ContinuousOn ddv (Icc 0 L) ∧ ∀ x ∈ Icc 0 L,
    HasDerivWithinAt v (dv x) (Icc 0 L) x ∧ HasDerivWithinAt dv (ddv x) (Icc 0 L) x ∧
    D * ddv x + (k : ℝ) * lam * (u_s x) ^ (k - 1) * v x = σ * v x)

theorem isHalfLineEigenSol_def (D lam : ℝ) (k : ℕ) (L : ℝ) (u_s : ℝ → ℝ) (σ : ℝ) (v : ℝ → ℝ) :
    IsHalfLineEigenSol D lam k L u_s σ v =
      (0 < L ∧ (∃ dv ddv : ℝ → ℝ, ContinuousOn ddv (Icc 0 L) ∧ ∀ x ∈ Icc 0 L,
        HasDerivWithinAt v (dv x) (Icc 0 L) x ∧ HasDerivWithinAt dv (ddv x) (Icc 0 L) x ∧
        D * ddv x + (k : ℝ) * lam * (u_s x) ^ (k - 1) * v x = σ * v x)) := by rfl

theorem IsHalfLineEigenSol.halfWidth_pos {D lam : ℝ} {k : ℕ} {L : ℝ} {u_s : ℝ → ℝ}
    {σ : ℝ} {v : ℝ → ℝ} (h : IsHalfLineEigenSol D lam k L u_s σ v) : 0 < L :=
  (isHalfLineEigenSol_def D lam k L u_s σ v ▸ h).1

theorem IsHalfLineEigenSol.continuousOn {D lam : ℝ} {k : ℕ} {L : ℝ} {u_s : ℝ → ℝ}
    {σ : ℝ} {v : ℝ → ℝ} (h : IsHalfLineEigenSol D lam k L u_s σ v) :
    ContinuousOn v (Icc 0 L) := by
  rw [isHalfLineEigenSol_def] at h; obtain ⟨_, ⟨_, _, _, hode⟩⟩ := h
  exact fun x hx ↦ (hode x hx).1.continuousWithinAt

theorem IsHalfLineEigenSol.of_hasDerivWithinAt {D lam : ℝ} (hD : D ≠ 0) {k : ℕ} {L : ℝ}
    (hL : 0 < L) {u_s : ℝ → ℝ} (hu : ContinuousOn u_s (Icc 0 L)) {σ : ℝ} {v dv ddv : ℝ → ℝ}
    (hode : ∀ x ∈ Icc 0 L, HasDerivWithinAt v (dv x) (Icc 0 L) x ∧
      HasDerivWithinAt dv (ddv x) (Icc 0 L) x ∧
      D * ddv x + (k : ℝ) * lam * (u_s x) ^ (k - 1) * v x = σ * v x) :
    IsHalfLineEigenSol D lam k L u_s σ v := by
  have hv_cont : ContinuousOn v (Icc 0 L) := fun x hx ↦ (hode x hx).1.continuousWithinAt
  have hddv_eq : EqOn ddv (fun x ↦ ((σ - (k : ℝ) * lam * (u_s x) ^ (k - 1)) * v x) / D)
      (Icc 0 L) := fun x hx ↦ (eq_div_iff_mul_eq hD).mpr (by linarith [(hode x hx).2.2])
  have hddv_cont : ContinuousOn ddv (Icc 0 L) := ContinuousOn.congr
    (((continuousOn_const.sub (continuousOn_const.mul (hu.pow (k - 1)))).mul hv_cont).div_const
      D)
    hddv_eq
  exact (isHalfLineEigenSol_def D lam k L u_s σ v).mpr ⟨hL, ⟨dv, ddv, hddv_cont, hode⟩⟩

/-- Boundary displacement compatibility (`eq:bc_compat`, Sec. 3.2): expanding `u(±L) = 0` at
first order gives `v(L) + δL u_s'(L) = 0` and `v(-L) - δL u_s'(-L) = 0`; with odd `u_s'`
nonzero at `L`, this forces `v(L) = v(-L)` and `δL = -v(L) / u_s'(L)`. -/
theorem boundaryDisplacement_compat {vL vNegL dL duL duNegL : ℝ}
    (hodd : duNegL = -duL) (hne : duL ≠ 0)
    (hpos : vL + dL * duL = 0) (hneg : vNegL - dL * duNegL = 0) :
    vL = vNegL ∧ dL = -vL / duL := by
  rw [hodd, mul_neg, sub_neg_eq_add] at hneg
  exact ⟨by linarith, (eq_div_iff hne).mpr (by linarith)⟩

/-- Boundary displacement formula specialized to `IsSteadyState D lam k L u_s`. -/
theorem steadyState_boundaryDisplacement_compat {D lam : ℝ} (hD : 0 < D) (hlam : 0 < lam)
    {k : ℕ} (hk : 1 ≤ k) {L : ℝ} {u_s : ℝ → ℝ} (hss : IsSteadyState D lam k L u_s)
    {vL vNegL dL duNegL : ℝ} (hodd : duNegL = -derivWithin u_s (Icc 0 L) L)
    (hpos : vL + dL * derivWithin u_s (Icc 0 L) L = 0) (hneg : vNegL - dL * duNegL = 0) :
    vL = vNegL ∧ dL = -vL / derivWithin u_s (Icc 0 L) L :=
  boundaryDisplacement_compat hodd
    (steadyState_derivWithin_neg hD hlam hk hss L (right_mem_Ioc.mpr hss.halfWidth_pos)).ne
    hpos hneg

/-! ### Even/odd decomposition -/

/-- Even part `(v(x) + v(-x)) / 2` of a perturbation mode. -/
noncomputable def evenPart (v : ℝ → ℝ) (x : ℝ) : ℝ := (v x + v (-x)) / 2

theorem evenPart_def (v : ℝ → ℝ) : evenPart v = fun x ↦ (v x + v (-x)) / 2 := by rfl

@[simp]
theorem evenPart_apply (v : ℝ → ℝ) (x : ℝ) : evenPart v x = (v x + v (-x)) / 2 := by rfl

theorem evenPart_neg (v : ℝ → ℝ) (x : ℝ) : evenPart v (-x) = evenPart v x := by
  simp [evenPart_apply, add_comm]

/-- Odd part `(v(x) - v(-x)) / 2` of a perturbation mode. -/
noncomputable def oddPart (v : ℝ → ℝ) (x : ℝ) : ℝ := (v x - v (-x)) / 2

theorem oddPart_def (v : ℝ → ℝ) : oddPart v = fun x ↦ (v x - v (-x)) / 2 := by rfl

@[simp]
theorem oddPart_apply (v : ℝ → ℝ) (x : ℝ) : oddPart v x = (v x - v (-x)) / 2 := by rfl

theorem oddPart_neg (v : ℝ → ℝ) (x : ℝ) : oddPart v (-x) = -oddPart v x := by
  simp [oddPart_apply]; ring

theorem oddPart_zero (v : ℝ → ℝ) : oddPart v 0 = 0 := by simp [oddPart_apply]

theorem evenPart_add_oddPart (v : ℝ → ℝ) (x : ℝ) : evenPart v x + oddPart v x = v x := by
  simp only [evenPart_apply, oddPart_apply]; ring

private lemma symmPart_halfLine {D lam : ℝ} {k : ℕ} {L : ℝ} {u_s : ℝ → ℝ}
    {σ : ℝ} {v : ℝ → ℝ} (h : IsLinearEigenmode D lam k L u_s σ v) (s : ℝ) :
    IsHalfLineEigenSol D lam k L u_s σ (fun x ↦ (v x + s * v (-x)) / 2) ∧
      (s = 1 → derivWithin (fun x ↦ (v x + s * v (-x)) / 2) (Icc 0 L) 0 = 0) := by
  have hL := h.halfWidth_pos; rw [isLinearEigenmode_def] at h
  obtain ⟨_, ⟨dv, ddv, hddv_cont, hode⟩, _, _, _⟩ := h
  set vs : ℝ → ℝ := fun x ↦ (v x + s * v (-x)) / 2
  set dvs : ℝ → ℝ := fun x ↦ (dv x - s * dv (-x)) / 2
  set ddvs : ℝ → ℝ := fun x ↦ (ddv x + s * ddv (-x)) / 2
  have hmap : MapsTo (fun y : ℝ ↦ -y) (Icc 0 L) (Icc (-L) L) := fun y hy ↦
    ⟨by linarith [hy.2], by linarith [hy.1, hy.2]⟩
  have hsub : Icc 0 L ⊆ Icc (-L) L := Icc_subset_Icc (by linarith) le_rfl
  have hddvs_cont : ContinuousOn ddvs (Icc 0 L) :=
    ((hddv_cont.mono hsub).add
      (continuousOn_const.mul (hddv_cont.comp continuous_neg.continuousOn hmap))).div_const 2
  have hode_s : ∀ x ∈ Icc 0 L, HasDerivWithinAt vs (dvs x) (Icc 0 L) x ∧
      HasDerivWithinAt dvs (ddvs x) (Icc 0 L) x ∧
      D * ddvs x + (k : ℝ) * lam * (u_s x) ^ (k - 1) * vs x = σ * vs x := by
    intro x hx
    have h1n := hasDerivWithinAt_neg_comp_Icc (fun y hy ↦ (hode y hy).1) hx
    have h2n := hasDerivWithinAt_neg_comp_Icc (fun y hy ↦ (hode y hy).2.1) hx
    have hp := (hode x (hsub hx)).2.2; have hm := (hode (-x) (hmap hx)).2.2
    rw [abs_of_nonneg hx.1] at hp; rw [abs_neg, abs_of_nonneg hx.1] at hm
    refine ⟨by simpa [vs, dvs, sub_eq_add_neg, mul_neg] using
        (((hode x (hsub hx)).1.mono hsub).add (h1n.const_mul s)).div_const 2,
      by simpa [dvs, ddvs, sub_neg_eq_add, mul_neg] using
        (((hode x (hsub hx)).2.1.mono hsub).sub (h2n.const_mul s)).div_const 2,
      by dsimp [vs, ddvs]; have := congrArg (s * ·) hm; linarith⟩
  refine ⟨(isHalfLineEigenSol_def D lam k L u_s σ vs).mpr
      ⟨hL, ⟨dvs, ddvs, hddvs_cont, hode_s⟩⟩, fun hs1 ↦ ?_⟩
  rw [(hode_s 0 (left_mem_Icc.mpr hL.le)).1.derivWithin
    (uniqueDiffOn_Icc hL 0 (left_mem_Icc.mpr hL.le))]
  simp [dvs, hs1]

/-- The even part of any `IsLinearEigenmode` solves the half-line eigenvalue ODE on `[0, L]`
with Neumann condition `v_even'(0) = 0` and half-line zero integral `∫_0^L v_even = 0`. -/
theorem IsLinearEigenmode.evenPart_halfLine {D lam : ℝ} {k : ℕ} {L : ℝ} {u_s : ℝ → ℝ}
    {σ : ℝ} {v : ℝ → ℝ} (h : IsLinearEigenmode D lam k L u_s σ v) :
    IsHalfLineEigenSol D lam k L u_s σ (evenPart v) ∧
      derivWithin (evenPart v) (Icc 0 L) 0 = 0 ∧ (∫ x in (0 : ℝ)..L, evenPart v x) = 0 := by
  have hL := h.halfWidth_pos; have hcont := h.continuousOn; have hint_full := h.integral_eq_zero
  obtain ⟨hsol, hd0⟩ := symmPart_halfLine h 1
  rw [show (fun x ↦ (v x + 1 * v (-x)) / 2) = evenPart v by ext x; simp] at hsol hd0
  have hint_pos : IntervalIntegrable v volume 0 L :=
    (hcont.mono (Icc_subset_Icc (by linarith) le_rfl)).intervalIntegrable_of_Icc hL.le
  have hint_neg : IntervalIntegrable v volume (-L) 0 :=
    (hcont.mono (Icc_subset_Icc le_rfl hL.le)).intervalIntegrable_of_Icc (by linarith)
  have hint_comp : IntervalIntegrable (fun x ↦ v (-x)) volume 0 L := by
    simpa [neg_one_mul, neg_zero] using (hint_neg.comp_mul_left (c := (-1 : ℝ))).symm
  have hint_e : (∫ x in (0 : ℝ)..L, evenPart v x) = 0 := by
    calc (∫ x in (0 : ℝ)..L, evenPart v x)
        = (2⁻¹ : ℝ) * ∫ x in (0 : ℝ)..L, (v x + v (-x)) := by
          rw [← intervalIntegral.integral_const_mul]
          exact intervalIntegral.integral_congr (fun x _ ↦ by simp [evenPart_apply]; ring)
      _ = (2⁻¹ : ℝ) * ((∫ x in (-L)..0, v x) + (∫ x in (0 : ℝ)..L, v x)) := by
          rw [intervalIntegral.integral_add hint_pos hint_comp,
            intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := L), neg_zero, add_comm]
      _ = (2⁻¹ : ℝ) * (∫ x in (-L)..L, v x) := by
          rw [intervalIntegral.integral_add_adjacent_intervals hint_neg hint_pos]
      _ = 0 := by rw [hint_full, mul_zero]
  exact ⟨hsol, hd0 rfl, hint_e⟩

/-- The odd part of any `IsLinearEigenmode` solves the half-line eigenvalue ODE on `[0, L]`
with Dirichlet boundary conditions `v_odd(0) = 0` and `v_odd(L) = 0`. -/
theorem IsLinearEigenmode.oddPart_halfLine {D lam : ℝ} {k : ℕ} {L : ℝ} {u_s : ℝ → ℝ}
    {σ : ℝ} {v : ℝ → ℝ} (h : IsLinearEigenmode D lam k L u_s σ v) :
    IsHalfLineEigenSol D lam k L u_s σ (oddPart v) ∧ oddPart v 0 = 0 ∧ oddPart v L = 0 := by
  have hsol := (symmPart_halfLine h (-1)).1
  rw [show (fun x ↦ (v x + (-1) * v (-x)) / 2) = oddPart v by
    ext x; simp [oddPart_apply]; ring] at hsol
  exact ⟨hsol, oddPart_zero v, by simp [oddPart_apply, h.boundary_eq]⟩

/-- Any nontrivial eigenmode on `[-L, L]` has nontrivial even part or nontrivial odd part
on `[0, L]`. -/
theorem IsLinearEigenmode.exists_evenPart_or_oddPart_ne_zero {D lam : ℝ} {k : ℕ} {L : ℝ}
    {u_s : ℝ → ℝ} {σ : ℝ} {v : ℝ → ℝ} (h : IsLinearEigenmode D lam k L u_s σ v) :
    (∃ x ∈ Icc 0 L, evenPart v x ≠ 0) ∨ (∃ x ∈ Icc 0 L, oddPart v x ≠ 0) := by
  obtain ⟨x, hx, hvx⟩ := h.nontrivial
  by_cases h0 : 0 ≤ x
  · by_cases he : evenPart v x = 0
    · exact Or.inr ⟨x, ⟨h0, hx.2⟩, fun ho ↦ hvx (by
        rw [← evenPart_add_oddPart v x, he, ho, add_zero])⟩
    · exact Or.inl ⟨x, ⟨h0, hx.2⟩, he⟩
  · have hx0 : -x ∈ Icc 0 L := ⟨by linarith, by linarith [hx.1]⟩
    by_cases he : evenPart v (-x) = 0
    · exact Or.inr ⟨-x, hx0, fun ho ↦ hvx (by
        have hsum := evenPart_add_oddPart v x
        have := oddPart_neg v x; rw [evenPart_neg v x] at he; linarith)⟩
    · exact Or.inl ⟨-x, hx0, he⟩

/-- Reflecting a half-line solution `v` satisfying `v'(0) = 0`, `∫_0^L v = 0`, and
nontriviality produces a genuine `IsLinearEigenmode` on `[-L, L]`. -/
theorem isLinearEigenmode_evenExt {D lam : ℝ} {k : ℕ} {L : ℝ} {u_s : ℝ → ℝ}
    {σ : ℝ} {v : ℝ → ℝ} (h : IsHalfLineEigenSol D lam k L u_s σ v)
    (hd0 : derivWithin v (Icc 0 L) 0 = 0) (hint : (∫ x in (0 : ℝ)..L, v x) = 0)
    (hne : ∃ x ∈ Icc 0 L, v x ≠ 0) :
    IsLinearEigenmode D lam k L u_s σ (evenExt v) := by
  have hL := h.halfWidth_pos; have hv_cont := h.continuousOn
  rw [isHalfLineEigenSol_def] at h; obtain ⟨_, ⟨dv, ddv, hddv_cont, hode⟩⟩ := h
  have hdv0 : dv 0 = 0 := by
    rw [← (hode 0 (left_mem_Icc.mpr hL.le)).1.derivWithin
      (uniqueDiffOn_Icc hL 0 (left_mem_Icc.mpr hL.le)), hd0]
  set dv_ext : ℝ → ℝ := fun x ↦ if 0 ≤ x then dv x else -dv (-x)
  set ddv_ext : ℝ → ℝ := fun x ↦ ddv |x|
  have hmap_neg : MapsTo (fun y : ℝ ↦ -y) (Icc (-L) 0) (Icc 0 L) := fun y hy ↦
    ⟨by linarith [hy.2], by linarith [hy.1]⟩
  have hmap_abs : MapsTo (fun y : ℝ ↦ |y|) (Icc (-L) L) (Icc 0 L) := fun y hy ↦
    ⟨abs_nonneg y, abs_le.mpr hy⟩
  have hpos_v : EqOn (evenExt v) v (Icc 0 L) := fun y hy ↦ by
    rw [evenExt_apply, abs_of_nonneg hy.1]
  have hneg_v : EqOn (evenExt v) (fun y ↦ v (-y)) (Icc (-L) 0) := fun y hy ↦ by
    rw [evenExt_apply, abs_of_nonpos hy.2]
  have hpos_dv : EqOn dv_ext dv (Icc 0 L) := fun y hy ↦ by simp [dv_ext, hy.1]
  have hneg_dv : EqOn dv_ext (fun y ↦ -dv (-y)) (Icc (-L) 0) := fun y hy ↦ by
    rcases eq_or_lt_of_le hy.2 with rfl | hylt
    · simp [dv_ext, hdv0]
    · simp [dv_ext, not_le_of_gt hylt]
  have hneg_d : ∀ x, HasDerivWithinAt (fun y : ℝ ↦ -y) (-1) (Icc (-L) 0) x := fun x ↦
    (hasDerivAt_neg x).hasDerivWithinAt
  have hv_ext_d := hasDerivWithinAt_Icc_piecewise (by linarith : -L ≤ 0) hL.le hneg_v hpos_v
    (g' := dv_ext)
    (fun x hx ↦ by
      simpa [Function.comp_def, hneg_dv hx] using
        (((hode (-x) (hmap_neg hx)).1.comp x (hneg_d x) hmap_neg).congr_deriv
          (by ring : dv (-x) * -1 = -dv (-x))))
    (fun x hx ↦ by simpa [hpos_dv hx] using (hode x hx).1)
  have hdv_ext_d := hasDerivWithinAt_Icc_piecewise (by linarith : -L ≤ 0) hL.le hneg_dv hpos_dv
    (g' := ddv_ext)
    (fun x hx ↦ by
      simpa [Function.comp_def, ddv_ext, abs_of_nonpos hx.2] using
        (((hode (-x) (hmap_neg hx)).2.1.neg.comp x (hneg_d x) hmap_neg).congr_deriv
          (by ring : -ddv (-x) * -1 = ddv (-x))))
    (fun x hx ↦ by simpa [ddv_ext, abs_of_nonneg hx.1] using (hode x hx).2.1)
  rw [isLinearEigenmode_def]
  refine ⟨hL, ⟨dv_ext, ddv_ext, hddv_cont.comp continuous_abs.continuousOn hmap_abs,
      fun x hx ↦ ⟨hv_ext_d x hx, hdv_ext_d x hx, by
        dsimp [ddv_ext]; rw [evenExt_apply]; exact (hode |x| (hmap_abs hx)).2.2⟩⟩,
    evenExt_neg v L ▸ rfl,
    by rw [integral_evenExt hL.le (hv_cont.intervalIntegrable_of_Icc hL.le), hint, mul_zero], ?_⟩
  obtain ⟨x, hx, hvx⟩ := hne
  exact ⟨x, ⟨by linarith [hx.1], hx.2⟩, by rwa [evenExt_apply, abs_of_nonneg hx.1]⟩

/-! ### Odd-sector linear stability for all `k ≥ 1` -/

private lemma isHalfLineEigenSol_to_sturmLiouville {D lam : ℝ} (hD : 0 < D) {k : ℕ} {L : ℝ}
    {u_s : ℝ → ℝ} {σ : ℝ} {v : ℝ → ℝ} (hv : IsHalfLineEigenSol D lam k L u_s σ v) :
    ∃ dv : ℝ → ℝ, ODE.IsSturmLiouvilleSolOn (fun _ ↦ 1)
      (fun x ↦ ((k : ℝ) * lam * (u_s x) ^ (k - 1) - σ) / D) v dv (Icc 0 L) := by
  rw [isHalfLineEigenSol_def] at hv
  obtain ⟨_, ⟨dv, ddv, _, hode⟩⟩ := hv
  refine ⟨dv, (ODE.isSturmLiouvilleSolOn_iff).mpr fun x hx ↦
    ⟨one_pos, by simpa only [div_one] using (hode x hx).1, ?_⟩⟩
  have hddv_eq : ddv x = -((((k : ℝ) * lam * (u_s x) ^ (k - 1) - σ) / D) * v x) := by
    have h1 := (hode x hx).2.2; field_simp [hD.ne']; linarith
  exact hddv_eq ▸ (hode x hx).2.1

private lemma steadyState_deriv_isSturmLiouvilleSolOn {D lam : ℝ} (hD : 0 < D) (hlam : 0 < lam)
    {k : ℕ} (hk : 1 ≤ k) {L : ℝ} {u_s : ℝ → ℝ} (hss : IsSteadyState D lam k L u_s) :
    ∃ du ddu : ℝ → ℝ, du 0 = 0 ∧ (∀ x ∈ Ioc 0 L, du x < 0) ∧
      ODE.IsSturmLiouvilleSolOn (fun _ ↦ 1)
        (fun x ↦ (k : ℝ) * lam / D * (u_s x) ^ (k - 1)) du ddu (Icc 0 L) := by
  have hL := hss.halfWidth_pos; have hneg := steadyState_derivWithin_neg hD hlam hk hss
  rw [isSteadyState_def] at hss; obtain ⟨_, ⟨du, ddu, hdu, hdu0⟩, _, _, _⟩ := hss
  refine ⟨du, ddu, hdu0, fun x hx ↦ ?_, (ODE.isSturmLiouvilleSolOn_iff).mpr fun x hx ↦ ?_⟩
  · rw [← (hdu x (Ioc_subset_Icc_self hx)).1.derivWithin
      (uniqueDiffOn_Icc hL x (Ioc_subset_Icc_self hx))]
    exact hneg x hx
  · refine ⟨one_pos, by simpa only [div_one] using (hdu x hx).2.1, ?_⟩
    have hddu_eq : EqOn ddu (fun y ↦ -(lam / D) * (u_s y) ^ k) (Icc 0 L) := fun y hy ↦ by
      have h1 : ddu y = -(lam * (u_s y) ^ k) / D :=
        (eq_div_iff hD.ne').mpr (by linarith [(hdu y hy).2.2])
      rw [h1]; ring
    exact ((((hdu x hx).1.pow k).const_mul (-(lam / D))).congr hddu_eq
      (hddu_eq hx)).congr_deriv (by ring)

/-- Odd-sector linear stability for all `k ≥ 1` (`Sec. 3.2`): any nontrivial `C²` solution to
`D v'' + k λ u_s^(k-1) v = σ v` on `[0, L]` with `v(0) = v(L) = 0` satisfies `σ < 0`, proved via
Sturm–Picone comparison against `u_s'`. -/
theorem odd_eigenvalue_neg {D lam : ℝ} (hD : 0 < D) (hlam : 0 < lam)
    {k : ℕ} (hk : 1 ≤ k) {L : ℝ} {u_s : ℝ → ℝ} (hss : IsSteadyState D lam k L u_s)
    {σ : ℝ} {v : ℝ → ℝ} (hv : IsHalfLineEigenSol D lam k L u_s σ v)
    (hv0 : v 0 = 0) (hvL : v L = 0) (hne : ∃ x ∈ Icc 0 L, v x ≠ 0) :
    σ < 0 := by
  by_contra! hσ
  have hL := hss.halfWidth_pos; have hu_cont := hss.continuousOn
  obtain ⟨du, _, _, hdu_neg, hdu_sl⟩ := steadyState_deriv_isSturmLiouvilleSolOn hD hlam hk hss
  obtain ⟨_, hv_sl⟩ := isHalfLineEigenSol_to_sturmLiouville hD hv
  set q₁ : ℝ → ℝ := fun x ↦ ((k : ℝ) * lam * (u_s x) ^ (k - 1) - σ) / D
  have hq₁_cont : ContinuousOn q₁ (Icc 0 L) :=
    ((continuousOn_const.mul (hu_cont.pow (k - 1))).sub continuousOn_const).div_const D
  have hq_le : ∀ x ∈ Icc 0 L, q₁ x ≤ (k : ℝ) * lam / D * (u_s x) ^ (k - 1) := fun x _ ↦ by
    have hdiff : (k : ℝ) * lam / D * (u_s x) ^ (k - 1) - q₁ x = σ / D := by
      dsimp [q₁]; field_simp [hD.ne']; ring
    linarith [div_nonneg hσ hD.le]
  obtain ⟨x, hx, hdux⟩ := ODE.exists_mem_Ioo_eq_zero_of_ne_zero_endpoint hL
    continuousOn_const hq₁_cont continuousOn_const (continuousOn_const.mul (hu_cont.pow (k - 1)))
    (fun _ _ ↦ le_rfl) hq_le hv_sl hdu_sl hv0 hvL hne
    (Or.inr (hdu_neg L (right_mem_Ioc.mpr hL)).ne)
  exact (hdu_neg x (Ioo_subset_Ioc_self hx)).ne hdux

/-- Any `IsLinearEigenmode` with nontrivial odd part has strictly negative eigenvalue `σ < 0`. -/
theorem isLinearEigenmode_odd_neg {D lam : ℝ} (hD : 0 < D) (hlam : 0 < lam)
    {k : ℕ} (hk : 1 ≤ k) {L : ℝ} {u_s : ℝ → ℝ} (hss : IsSteadyState D lam k L u_s)
    {σ : ℝ} {v : ℝ → ℝ} (hv : IsLinearEigenmode D lam k L u_s σ v)
    (hodd : ∃ x ∈ Icc 0 L, oddPart v x ≠ 0) : σ < 0 :=
  let ⟨hsol, h0, hL⟩ := hv.oddPart_halfLine
  odd_eigenvalue_neg hD hlam hk hss hsol h0 hL hodd

/-! ### Complete `k = 1` spectrum and linear stability -/

private lemma k1_halfLine_sl {D lam L : ℝ} (hD : 0 < D) {u_s : ℝ → ℝ}
    {σ : ℝ} {v : ℝ → ℝ} (hv : IsHalfLineEigenSol D lam 1 L u_s σ v) :
    ∃ dv : ℝ → ℝ,
      ODE.IsSturmLiouvilleSolOn (fun _ ↦ 1) (fun _ ↦ (lam - σ) / D) v dv (Icc 0 L) := by
  obtain ⟨dv, hv_sl⟩ := isHalfLineEigenSol_to_sturmLiouville hD hv
  exact ⟨dv, by simpa only [Nat.cast_one, one_mul, Nat.sub_self, pow_zero, mul_one] using hv_sl⟩

private lemma k1_sin_zero_eq_spectrum {D lam L ℓ σ ω : ℝ} (hlam : 0 < lam)
    (hL : 0 < L) (hℓ : 0 < ℓ) (hℓ_sq : ℓ ^ 2 = D / lam) (hL_eq : L = Real.pi * ℓ / 2)
    (hω : 0 < ω) (hω_sq : ω ^ 2 = (lam - σ) / D) (hsin : Real.sin (ω * L) = 0) :
    ∃ n : ℕ, 1 ≤ n ∧ ω = 2 * (n : ℝ) / ℓ ∧ σ = lam * (1 - 4 * (n : ℝ) ^ 2) := by
  obtain ⟨m, hm⟩ := Real.sin_eq_zero_iff.mp hsin
  have hm_pos : 0 < m := by
    by_contra! hle
    linarith [mul_pos hω hL,
      mul_nonpos_of_nonpos_of_nonneg (Int.cast_nonpos.mpr hle) Real.pi_pos.le]
  lift m to ℕ using hm_pos.le with n; push_cast at hm
  have hω_eq : ω = 2 * (n : ℝ) / ℓ := by
    have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'; rw [hL_eq] at hm
    calc ω = ω * (Real.pi * ℓ / 2) / (Real.pi * ℓ / 2) := by field_simp
      _ = ((n : ℝ) * Real.pi) / (Real.pi * ℓ / 2) := by rw [hm]
      _ = 2 * (n : ℝ) / ℓ := by field_simp
  have hD_eq : D = lam * ℓ ^ 2 := by rw [hℓ_sq]; field_simp [hlam.ne']
  rw [hω_eq, div_pow, hD_eq] at hω_sq; field_simp [hlam.ne', hℓ.ne'] at hω_sq
  exact ⟨n, by omega, hω_eq, by linarith⟩

private lemma integral_cos_mul {ω L : ℝ} (hω : ω ≠ 0) :
    (∫ x in (0 : ℝ)..L, Real.cos (ω * x)) = Real.sin (ω * L) / ω := by
  have h0 : (∫ x in (0 : ℝ)..L, Real.cos (ω * x)) =
      Real.sin (ω * L) / ω - Real.sin (ω * 0) / ω :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x ↦ Real.sin (ω * x) / ω)
      (f' := fun x ↦ Real.cos (ω * x))
      (fun x _ ↦ ((hasDerivAt_sin_mul ω x).div_const ω).congr_deriv (by field_simp [hω]))
      ((Real.continuous_cos.comp
        (continuous_const.mul continuous_id : Continuous fun x : ℝ ↦ ω * x)).intervalIntegrable
        0 L)
  simpa using h0

private lemma k1_cos_sl {D lam L σ ω c : ℝ} (hω_sq : ω ^ 2 = (lam - σ) / D) :
    ODE.IsSturmLiouvilleSolOn (fun _ ↦ 1) (fun _ ↦ (lam - σ) / D)
      (fun x ↦ c * Real.cos (ω * x)) (fun x ↦ -(c * ω) * Real.sin (ω * x)) (Icc 0 L) := by
  rw [ODE.isSturmLiouvilleSolOn_iff]; intro x _
  exact ⟨one_pos, by simpa only [div_one] using
      (((hasDerivAt_cos_mul ω x).const_mul c).congr_deriv (by ring)).hasDerivWithinAt,
    (((hasDerivAt_sin_mul ω x).const_mul (-(c * ω))).congr_deriv
      (by rw [← hω_sq]; ring)).hasDerivWithinAt⟩

private lemma k1_sin_sl {D lam L σ ω c : ℝ} (hω_sq : ω ^ 2 = (lam - σ) / D) :
    ODE.IsSturmLiouvilleSolOn (fun _ ↦ 1) (fun _ ↦ (lam - σ) / D)
      (fun x ↦ c * Real.sin (ω * x)) (fun x ↦ c * ω * Real.cos (ω * x)) (Icc 0 L) := by
  rw [ODE.isSturmLiouvilleSolOn_iff]; intro x _
  exact ⟨one_pos, by simpa only [div_one] using
      (((hasDerivAt_sin_mul ω x).const_mul c).congr_deriv (by ring)).hasDerivWithinAt,
    (((hasDerivAt_cos_mul ω x).const_mul (c * ω)).congr_deriv
      (by rw [← hω_sq]; ring)).hasDerivWithinAt⟩

private lemma k1_cosh_sl {D lam L σ r c : ℝ} (hr_sq : r ^ 2 = (σ - lam) / D) :
    ODE.IsSturmLiouvilleSolOn (fun _ ↦ 1) (fun _ ↦ (lam - σ) / D)
      (fun x ↦ c * Real.cosh (r * x)) (fun x ↦ c * r * Real.sinh (r * x)) (Icc 0 L) := by
  rw [ODE.isSturmLiouvilleSolOn_iff]; intro x _
  exact ⟨one_pos, by simpa only [div_one] using
      (((hasDerivAt_cosh_mul r x).const_mul c).congr_deriv (by ring)).hasDerivWithinAt,
    (((hasDerivAt_sinh_mul r x).const_mul (c * r)).congr_deriv
      (by rw [show (lam - σ) / D = -(r ^ 2) by rw [hr_sq]; ring]; ring)).hasDerivWithinAt⟩

/-- Complete characterization of even-sector eigenvalues for `k = 1` (`Sec. 3.2`):
for a nontrivial `C²` half-line solution `v` with `v'(0) = 0`, `∫_0^L v = 0` holds iff
`σ = λ (1 - 4 n^2)` for some `n ≥ 1`, with `v(x) = v(0) cos(2 n x / ℓ)`. -/
theorem k1_even_eigenvalues_iff {D lam : ℝ} (hD : 0 < D) (hlam : 0 < lam)
    {L : ℝ} {u_s : ℝ → ℝ} (hss : IsSteadyState D lam 1 L u_s)
    {σ : ℝ} {v : ℝ → ℝ} (hv : IsHalfLineEigenSol D lam 1 L u_s σ v)
    (hd0 : derivWithin v (Icc 0 L) 0 = 0) (hne : ∃ x ∈ Icc 0 L, v x ≠ 0) :
    (∫ x in (0 : ℝ)..L, v x) = 0 ↔
      ∃ n : ℕ, 1 ≤ n ∧ σ = lam * (1 - 4 * (n : ℝ) ^ 2) ∧
        ∀ x ∈ Icc 0 L, v x = v 0 * Real.cos (2 * (n : ℝ) * x / Real.sqrt (D / lam)) := by
  have hL := hss.halfWidth_pos; obtain ⟨hL_eq, _⟩ := isSteadyState_k1_unique hD hlam hss
  set ℓ := Real.sqrt (D / lam); have hℓ : 0 < ℓ := Real.sqrt_pos.mpr (div_pos hD hlam)
  have hℓ_sq : ℓ ^ 2 = D / lam := Real.sq_sqrt (div_pos hD hlam).le
  obtain ⟨dv, hv_sl⟩ := k1_halfLine_sl hD hv
  have hdv0 : dv 0 = 0 := by
    have h0 := (hv_sl.hasDerivWithinAt_left (left_mem_Icc.mpr hL.le)).derivWithin
      (uniqueDiffOn_Icc hL 0 (left_mem_Icc.mpr hL.le))
    rw [div_one] at h0; linarith
  have hv0_ne : v 0 ≠ 0 := fun hv0 ↦ let ⟨x, hx, hvx⟩ := hne
    hvx (ODE.eq_zero_on_Icc_of_isSturmLiouvilleSolOn continuousOn_const
      continuousOn_const hv_sl (left_mem_Icc.mpr hL.le) hv0 hdv0 x hx).1
  constructor
  · intro hint
    have hσ_lt : σ < lam := by
      by_contra! hge
      rcases eq_or_lt_of_le hge with rfl | hgt
      · have hw_sl : ODE.IsSturmLiouvilleSolOn (fun _ ↦ 1) (fun _ ↦ (lam - lam) / D)
            (fun _ ↦ v 0) (fun _ ↦ 0) (Icc 0 L) := (ODE.isSturmLiouvilleSolOn_iff).mpr fun x _ ↦
          ⟨one_pos, by simpa using hasDerivWithinAt_const x (Icc 0 L) (v 0),
            by simpa using hasDerivWithinAt_const x (Icc 0 L) (0 : ℝ)⟩
        have heq := ODE.eq_on_Icc_of_isSturmLiouvilleSolOn continuousOn_const
          continuousOn_const hv_sl hw_sl (left_mem_Icc.mpr hL.le) rfl hdv0
        rw [intervalIntegral.integral_congr (fun x hx ↦ (heq x (uIcc_of_le hL.le ▸ hx)).1),
          intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_eq_zero] at hint
        exact hint.elim hL.ne' hv0_ne
      · set r := Real.sqrt ((σ - lam) / D)
        have heq := ODE.eq_on_Icc_of_isSturmLiouvilleSolOn continuousOn_const
          continuousOn_const hv_sl
          (k1_cosh_sl (L := L) (c := v 0) (Real.sq_sqrt (div_pos (sub_pos.mpr hgt) hD).le))
          (left_mem_Icc.mpr hL.le) (by simp) (by simp [hdv0])
        have hint_cosh : 0 < ∫ x in (0 : ℝ)..L, Real.cosh (r * x) :=
          intervalIntegral.intervalIntegral_pos_of_pos_on
            ((Real.continuous_cosh.comp (continuous_const.mul continuous_id)).intervalIntegrable
              0 L) (fun x _ ↦ Real.cosh_pos _) hL
        rw [intervalIntegral.integral_congr (fun x hx ↦ (heq x (uIcc_of_le hL.le ▸ hx)).1),
          intervalIntegral.integral_const_mul, mul_eq_zero] at hint
        exact hint.elim hv0_ne hint_cosh.ne'
    set ω := Real.sqrt ((lam - σ) / D)
    have hω : 0 < ω := Real.sqrt_pos.mpr (div_pos (sub_pos.mpr hσ_lt) hD)
    have hω_sq : ω ^ 2 = (lam - σ) / D := Real.sq_sqrt (div_pos (sub_pos.mpr hσ_lt) hD).le
    have heq := ODE.eq_on_Icc_of_isSturmLiouvilleSolOn continuousOn_const continuousOn_const
      hv_sl (k1_cos_sl (L := L) (c := v 0) hω_sq) (left_mem_Icc.mpr hL.le) (by simp)
      (by simp [hdv0])
    rw [intervalIntegral.integral_congr (fun x hx ↦ (heq x (uIcc_of_le hL.le ▸ hx)).1),
      intervalIntegral.integral_const_mul, integral_cos_mul hω.ne', mul_eq_zero,
      div_eq_zero_iff] at hint
    have hsin : Real.sin (ω * L) = 0 := hint.elim (fun h0 ↦ absurd h0 hv0_ne)
      fun h ↦ h.elim id (fun h0 ↦ absurd h0 hω.ne')
    obtain ⟨n, hn, hω_eq, hσ_eq⟩ :=
      k1_sin_zero_eq_spectrum hlam hL hℓ hℓ_sq hL_eq hω hω_sq hsin
    exact ⟨n, hn, hσ_eq, fun x hx ↦ by rw [(heq x hx).1, hω_eq]; congr 2; ring⟩
  · rintro ⟨n, hn, _, hv_eq⟩
    set ω := 2 * (n : ℝ) / ℓ
    have hω : 0 < ω := div_pos (mul_pos two_pos (Nat.cast_pos.mpr hn)) hℓ
    have hc : (∫ x in (0 : ℝ)..L, v x) = ∫ x in (0 : ℝ)..L, v 0 * Real.cos (ω * x) :=
      intervalIntegral.integral_congr (fun x hx ↦ by
        rw [hv_eq x (uIcc_of_le hL.le ▸ hx)]; congr 2; dsimp [ω]; ring)
    have hωL : ω * L = (n : ℝ) * Real.pi := by rw [hL_eq]; dsimp [ω]; field_simp [hℓ.ne']
    rw [hc, intervalIntegral.integral_const_mul, integral_cos_mul hω.ne', hωL,
      Real.sin_nat_mul_pi, zero_div, mul_zero]

/-- Explicit cosine eigenmodes `cos(2 n x / ℓ)` for `k = 1` and `n ≥ 1` with eigenvalue
`σ_n = λ (1 - 4 n^2)`. -/
theorem k1_cos_isLinearEigenmode {D lam : ℝ} (hD : 0 < D) (hlam : 0 < lam)
    {L : ℝ} {u_s : ℝ → ℝ} (hss : IsSteadyState D lam 1 L u_s) {n : ℕ} (hn : 1 ≤ n) :
    IsLinearEigenmode D lam 1 L u_s (lam * (1 - 4 * (n : ℝ) ^ 2))
      (fun x ↦ Real.cos (2 * (n : ℝ) * x / Real.sqrt (D / lam))) := by
  have hL := hss.halfWidth_pos; obtain ⟨hL_eq, _⟩ := isSteadyState_k1_unique hD hlam hss
  set ℓ := Real.sqrt (D / lam); have hℓ : 0 < ℓ := Real.sqrt_pos.mpr (div_pos hD hlam)
  have hD_eq : D = lam * ℓ ^ 2 := by rw [Real.sq_sqrt (div_pos hD hlam).le]; field_simp [hlam.ne']
  set ω := 2 * (n : ℝ) / ℓ; have hω : 0 < ω := div_pos (mul_pos two_pos (Nat.cast_pos.mpr hn)) hℓ
  set v : ℝ → ℝ := fun x ↦ Real.cos (ω * x)
  have hv_sol : IsHalfLineEigenSol D lam 1 L u_s (lam * (1 - 4 * (n : ℝ) ^ 2)) v :=
    IsHalfLineEigenSol.of_hasDerivWithinAt hD.ne' hL hss.continuousOn
      (dv := fun x ↦ -ω * Real.sin (ω * x)) (ddv := fun x ↦ -ω ^ 2 * Real.cos (ω * x))
      fun x _ ↦ ⟨(hasDerivAt_cos_mul ω x).hasDerivWithinAt,
        ((hasDerivAt_sin_mul ω x).const_mul (-ω)).congr_deriv (by ring) |>.hasDerivWithinAt,
        by dsimp [v, ω]; simp only [Nat.cast_one, one_mul, pow_zero, mul_one]
           rw [hD_eq]; field_simp [hℓ.ne']; ring⟩
  have hd0 : derivWithin v (Icc 0 L) 0 = 0 :=
    ((hasDerivAt_cos_mul ω 0).congr_deriv (by simp)).hasDerivWithinAt.derivWithin
      (uniqueDiffOn_Icc hL 0 (left_mem_Icc.mpr hL.le))
  have hint : (∫ x in (0 : ℝ)..L, v x) = 0 := by
    change (∫ x in (0 : ℝ)..L, Real.cos (ω * x)) = 0
    rw [integral_cos_mul hω.ne', show ω * L = (n : ℝ) * Real.pi by
      rw [hL_eq]; dsimp [ω]; field_simp [hℓ.ne'], Real.sin_nat_mul_pi, zero_div]
  have hext := isLinearEigenmode_evenExt hv_sol hd0 hint ⟨0, left_mem_Icc.mpr hL.le, by simp [v]⟩
  have hfun : evenExt v = fun x ↦ Real.cos (2 * (n : ℝ) * x / ℓ) := by
    ext x; rw [evenExt_apply]; dsimp [v, ω]
    rw [show 2 * (n : ℝ) / ℓ * |x| = |2 * (n : ℝ) * x / ℓ| by
      simp only [abs_div, abs_mul, abs_two, Nat.abs_cast, abs_of_pos hℓ]; ring, Real.cos_abs]
  rwa [hfun] at hext

/-- Odd-sector eigenvalue classification for `k = 1`: every nontrivial `C²` half-line solution
with `v(0) = v(L) = 0` also satisfies `σ = λ (1 - 4 n^2)` for some `n ≥ 1`. -/
theorem k1_odd_eigenvalues_iff {D lam : ℝ} (hD : 0 < D) (hlam : 0 < lam)
    {L : ℝ} {u_s : ℝ → ℝ} (hss : IsSteadyState D lam 1 L u_s)
    {σ : ℝ} {v : ℝ → ℝ} (hv : IsHalfLineEigenSol D lam 1 L u_s σ v)
    (hv0 : v 0 = 0) (hvL : v L = 0) (hne : ∃ x ∈ Icc 0 L, v x ≠ 0) :
    ∃ n : ℕ, 1 ≤ n ∧ σ = lam * (1 - 4 * (n : ℝ) ^ 2) ∧
      ∃ c : ℝ, c ≠ 0 ∧
        ∀ x ∈ Icc 0 L, v x = c * Real.sin (2 * (n : ℝ) * x / Real.sqrt (D / lam)) := by
  have hL := hss.halfWidth_pos; obtain ⟨hL_eq, _⟩ := isSteadyState_k1_unique hD hlam hss
  set ℓ := Real.sqrt (D / lam); have hℓ : 0 < ℓ := Real.sqrt_pos.mpr (div_pos hD hlam)
  have hℓ_sq : ℓ ^ 2 = D / lam := Real.sq_sqrt (div_pos hD hlam).le
  have hσ_lt := lt_trans (odd_eigenvalue_neg hD hlam (k := 1) le_rfl hss hv hv0 hvL hne) hlam
  obtain ⟨dv, hv_sl⟩ := k1_halfLine_sl hD hv
  have hdv0_ne : dv 0 ≠ 0 := fun hdv0 ↦ let ⟨x, hx, hvx⟩ := hne
    hvx (ODE.eq_zero_on_Icc_of_isSturmLiouvilleSolOn continuousOn_const
      continuousOn_const hv_sl (left_mem_Icc.mpr hL.le) hv0 hdv0 x hx).1
  set ω := Real.sqrt ((lam - σ) / D)
  have hω : 0 < ω := Real.sqrt_pos.mpr (div_pos (sub_pos.mpr hσ_lt) hD)
  have hω_sq : ω ^ 2 = (lam - σ) / D := Real.sq_sqrt (div_pos (sub_pos.mpr hσ_lt) hD).le
  set c := dv 0 / ω; have hc_ne : c ≠ 0 := div_ne_zero hdv0_ne hω.ne'
  have heq := ODE.eq_on_Icc_of_isSturmLiouvilleSolOn continuousOn_const continuousOn_const
    hv_sl (k1_sin_sl (L := L) (c := c) hω_sq) (left_mem_Icc.mpr hL.le) (by simp [hv0])
    (by simp [c, div_mul_cancel₀ _ hω.ne'])
  have hsin : Real.sin (ω * L) = 0 :=
    (mul_eq_zero.mp (by rw [← (heq L (right_mem_Icc.mpr hL.le)).1, hvL])).resolve_left hc_ne
  obtain ⟨n, hn, hω_eq, hσ_eq⟩ :=
    k1_sin_zero_eq_spectrum hlam hL hℓ hℓ_sq hL_eq hω hω_sq hsin
  exact ⟨n, hn, hσ_eq, c, hc_ne, fun x hx ↦ by rw [(heq x hx).1, hω_eq]; congr 2; ring⟩

/-- Every constrained eigenvalue (even or odd) for `k = 1` satisfies `σ ≤ -3 λ < 0`. -/
theorem k1_linearly_stable {D lam : ℝ} (hD : 0 < D) (hlam : 0 < lam)
    {L : ℝ} {u_s : ℝ → ℝ} (hss : IsSteadyState D lam 1 L u_s)
    {σ : ℝ} {v : ℝ → ℝ} (hv : IsLinearEigenmode D lam 1 L u_s σ v) :
    σ ≤ -3 * lam ∧ σ < 0 := by
  have hbound : ∀ n : ℕ, 1 ≤ n → lam * (1 - 4 * (n : ℝ) ^ 2) ≤ -3 * lam := fun n hn ↦ by
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    nlinarith [sq_nonneg ((n : ℝ) - 1)]
  rcases hv.exists_evenPart_or_oddPart_ne_zero with heven | hodd
  · obtain ⟨hsol, hd0, hint⟩ := hv.evenPart_halfLine
    obtain ⟨n, hn, hσ, _⟩ := (k1_even_eigenvalues_iff hD hlam hss hsol hd0 heven).mp hint
    rw [hσ]; exact ⟨hbound n hn, lt_of_le_of_lt (hbound n hn) (by linarith)⟩
  · obtain ⟨hsol, h0, hL⟩ := hv.oddPart_halfLine
    obtain ⟨n, hn, hσ, _⟩ := k1_odd_eigenvalues_iff hD hlam hss hsol h0 hL hodd
    rw [hσ]; exact ⟨hbound n hn, lt_of_le_of_lt (hbound n hn) (by linarith)⟩

/-! ### Shooting solution, continuity of `J(σ)`, and zero-mode mass slope -/

/-- First-order IVP on `[0, L]` corresponding to the shooting problem (`eq:v_sigma_ivp`). -/
def IsShootingPair (D lam : ℝ) (k : ℕ) (L : ℝ) (u_s : ℝ → ℝ) (σ : ℝ) (α : ℝ → ℝ × ℝ) : Prop :=
  α 0 = (1, 0) ∧ ∀ x ∈ Icc 0 L, HasDerivWithinAt α
    ((α x).2, -(((k : ℝ) * lam * (u_s x) ^ (k - 1) - σ) / D) * (α x).1) (Icc 0 L) x

theorem isShootingPair_def (D lam : ℝ) (k : ℕ) (L : ℝ) (u_s : ℝ → ℝ) (σ : ℝ) (α : ℝ → ℝ × ℝ) :
    IsShootingPair D lam k L u_s σ α = (α 0 = (1, 0) ∧ ∀ x ∈ Icc 0 L, HasDerivWithinAt α
      ((α x).2, -(((k : ℝ) * lam * (u_s x) ^ (k - 1) - σ) / D) * (α x).1) (Icc 0 L) x) := by rfl

/-- Uniqueness of solutions to the shooting IVP on `[0, L]` via Grönwall's inequality. -/
theorem isShootingPair_eqOn (D lam : ℝ) {k : ℕ} {L : ℝ} (hL : 0 < L)
    {u_s : ℝ → ℝ} (hu : ContinuousOn u_s (Icc 0 L)) {σ : ℝ} {α β : ℝ → ℝ × ℝ}
    (hα : IsShootingPair D lam k L u_s σ α) (hβ : IsShootingPair D lam k L u_s σ β) :
    EqOn α β (Icc 0 L) := by
  rw [isShootingPair_def] at hα hβ
  set q : ℝ → ℝ := fun x ↦ ((k : ℝ) * lam * (u_s x) ^ (k - 1) - σ) / D
  obtain ⟨s₀, _, hs₀⟩ := isCompact_Icc.exists_isMaxOn ⟨0, left_mem_Icc.mpr hL.le⟩
    (continuous_abs.comp_continuousOn
      (((continuousOn_const.mul (hu.pow (k - 1))).sub continuousOn_const).div_const D))
  let d : ℝ → ℝ × ℝ := fun x ↦ α x - β x
  let d' : ℝ → ℝ × ℝ := fun x ↦ ((d x).2, -(q x) * (d x).1)
  have hd_deriv : ∀ x ∈ Icc 0 L, HasDerivWithinAt d (d' x) (Icc 0 L) x := fun x hx ↦
    ((hα.2 x hx).sub (hβ.2 x hx)).congr_deriv (by
      ext
      · rfl
      · dsimp [d, d', q]; ring)
  have hd_bound : ∀ x ∈ Icc 0 L, ‖d' x‖ ≤ max 1 |q s₀| * ‖d x‖ := fun x hx ↦ by
    have h := prod_rhs_norm_le (le_max_left 1 |q s₀|) ((hs₀ hx).trans (le_max_right _ _))
      (v₁ := (d x).1) (v₂ := (d x).2) (by simp : |(0 : ℝ)| ≤ 0)
    simp only [add_zero, Prod.mk.eta] at h; exact h
  intro x hx
  exact sub_eq_zero.mp (TauCeti.eq_zero_of_norm_deriv_le_mul_norm_self_of_mem_Icc
    hd_deriv hd_bound (left_mem_Icc.mpr hL.le) (by simp [d, hα.1, hβ.1]) x hx)

/-- Existence of a global solution to the shooting IVP on `[0, L]`, constructed by subdividing
`[0, L]` into `N` steps and applying `IsPicardLindelof` / `ODE.FunSpace` on each step. -/
theorem exists_isShootingPair (D lam : ℝ) {k : ℕ} {L : ℝ} (hL : 0 < L)
    {u_s : ℝ → ℝ} (hu : ContinuousOn u_s (Icc 0 L)) (σ : ℝ) :
    ∃ α : ℝ → ℝ × ℝ, IsShootingPair D lam k L u_s σ α := by
  set q : ℝ → ℝ := fun x ↦ ((k : ℝ) * lam * (u_s x) ^ (k - 1) - σ) / D
  have hq_cont : ContinuousOn q (Icc 0 L) :=
    ((continuousOn_const.mul (hu.pow (k - 1))).sub continuousOn_const).div_const D
  obtain ⟨s₀, _, hs₀⟩ := isCompact_Icc.exists_isMaxOn ⟨0, left_mem_Icc.mpr hL.le⟩
    (continuous_abs.comp_continuousOn hq_cont)
  set K₀ : ℝ≥0 := ⟨max 1 |q s₀|, zero_le_one.trans (le_max_left _ _)⟩
  have hK₀_one : (1 : ℝ) ≤ (K₀ : ℝ) := le_max_left _ _
  have hK₀_bound : ∀ x ∈ Icc 0 L, |q x| ≤ (K₀ : ℝ) := fun x hx ↦ (hs₀ hx).trans (le_max_right _ _)
  obtain ⟨M, hM⟩ := exists_nat_ge (4 * (K₀ : ℝ) * L)
  set N := M + 1; have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos M)
  set δ := L / (N : ℝ); have hδ_pos : 0 < δ := div_pos hL hN_pos
  have hKδ : (K₀ : ℝ) * δ ≤ 1 / 4 := by
    have h4 : 4 * (K₀ : ℝ) * L ≤ (N : ℝ) := hM.trans (by exact_mod_cast Nat.le_succ M)
    dsimp [δ]; rw [mul_div_assoc', div_le_iff₀ hN_pos]; linarith
  let f : ℝ → (ℝ × ℝ) → (ℝ × ℝ) := fun t w ↦ (w.2, -(q t) * w.1)
  have hstep : ∀ m ≤ N, ∃ α : ℝ → ℝ × ℝ, α 0 = (1, 0) ∧
      ∀ t ∈ Icc 0 ((m : ℝ) * δ), HasDerivWithinAt α (f t (α t)) (Icc 0 ((m : ℝ) * δ)) t := by
    intro m; induction m with
    | zero =>
      intro _; refine ⟨fun _ ↦ (1, 0), rfl, fun t ht ↦ ?_⟩
      rw [Nat.cast_zero, zero_mul, Icc_self] at ht
      rw [hasDerivWithinAt_iff_hasFDerivWithinAt]; exact .of_subsingleton (by simp)
    | succ m ih =>
      intro hmN; obtain ⟨α, hα0, hα⟩ := ih (Nat.le_of_succ_le hmN)
      set tmin := (m : ℝ) * δ; set tmax := ((m + 1 : ℕ) : ℝ) * δ
      have htmin_nn : 0 ≤ tmin := mul_nonneg (Nat.cast_nonneg m) hδ_pos.le
      have ht_le : tmin ≤ tmax := by dsimp [tmin, tmax]; push_cast; linarith
      have hdiff_δ : tmax - tmin = δ := by dsimp [tmin, tmax]; push_cast; ring
      have htmax_le : tmax ≤ L :=
        (mul_le_mul_of_nonneg_right (by exact_mod_cast hmN) hδ_pos.le).trans_eq
          (mul_div_cancel₀ L hN_pos.ne')
      have hsub : Icc tmin tmax ⊆ Icc 0 L := Icc_subset_Icc htmin_nn htmax_le
      set x₀ := α tmin; set a : ℝ≥0 := ⟨2 * ‖x₀‖ + 2, by positivity⟩
      set L₀ : ℝ≥0 := K₀ * (‖x₀‖₊ + a)
      have hpl : IsPicardLindelof f (tmin := tmin) (tmax := tmax)
          ⟨tmin, left_mem_Icc.mpr ht_le⟩ x₀ a 0 L₀ K₀ := by
        refine ⟨fun t ht ↦ LipschitzWith.lipschitzOnWith
            (LipschitzWith.of_dist_le_mul fun w₁ w₂ ↦ ?_),
          fun _ _ ↦ continuousOn_const.prodMk (((hq_cont.mono hsub).neg).mul continuousOn_const),
          fun t ht w hw ↦ ?_, ?_⟩
        · rw [dist_eq_norm, dist_eq_norm, show f t w₁ - f t w₂ =
            (w₁.2 - w₂.2, -(q t) * (w₁.1 - w₂.1)) from Prod.ext rfl (by dsimp [f]; ring)]
          have h := prod_rhs_norm_le hK₀_one (hK₀_bound t (hsub ht))
            (v₁ := w₁.1 - w₂.1) (v₂ := w₁.2 - w₂.2) (by simp : |(0 : ℝ)| ≤ 0)
          have hw_eq : (w₁.1 - w₂.1, w₁.2 - w₂.2) = w₁ - w₂ := Prod.ext rfl rfl
          simp only [add_zero, hw_eq] at h; exact h
        · have hw_norm : ‖w‖ ≤ ‖x₀‖ + (a : ℝ) := by
            have hd := mem_closedBall_iff_norm.mp hw
            calc ‖w‖ = ‖x₀ + (w - x₀)‖ := by rw [add_sub_cancel]
              _ ≤ ‖x₀‖ + ‖w - x₀‖ := norm_add_le _ _
              _ ≤ ‖x₀‖ + (a : ℝ) := by gcongr
          have h1 := prod_rhs_norm_le hK₀_one (hK₀_bound t (hsub ht))
            (v₁ := w.1) (v₂ := w.2) (by simp : |(0 : ℝ)| ≤ 0)
          simp only [add_zero, Prod.mk.eta] at h1
          exact h1.trans ((mul_le_mul_of_nonneg_left hw_norm K₀.2).trans_eq (by dsimp [L₀]))
        · dsimp only
          rw [NNReal.coe_zero, sub_zero, sub_self, max_eq_left (sub_nonneg.mpr ht_le), hdiff_δ]
          have hnorm_nn : 0 ≤ ‖x₀‖ := norm_nonneg x₀
          have ha_val : (a : ℝ) = 2 * ‖x₀‖ + 2 := rfl
          have hL₀_val : (L₀ : ℝ) = (K₀ : ℝ) * (3 * ‖x₀‖ + 2) := by
            dsimp [L₀]; rw [ha_val]; ring
          rw [hL₀_val, ha_val, mul_assoc, mul_comm (3 * ‖x₀‖ + 2) δ, ← mul_assoc]; nlinarith
      obtain ⟨γ, hγ⟩ := ODE.FunSpace.exists_isFixedPt_next hpl
        (Metric.mem_closedBall_self (0 : ℝ≥0).2)
      set β := γ.compProj
      have hβ_init : β tmin = x₀ := (γ.compProj_val (t := ⟨tmin, left_mem_Icc.mpr ht_le⟩)).trans
        (ODE.FunSpace.apply_of_zero γ)
      have hβ_eq : ∀ t ∈ Icc tmin tmax, β t = ODE.picard f tmin x₀ β t := fun t ht ↦
        (γ.compProj_of_mem ht).trans
          ((ODE.FunSpace.isFixedPt_next_iff hpl
            (Metric.mem_closedBall_self (0 : ℝ≥0).2)).mp hγ ⟨t, ht⟩)
      have hβ_deriv : ∀ t ∈ Icc tmin tmax, HasDerivWithinAt β (f t (β t)) (Icc tmin tmax) t :=
        fun t ht ↦ (ODE.hasDerivWithinAt_picard_Icc (left_mem_Icc.mpr ht_le)
          hpl.continuousOn_uncurry γ.continuous_compProj.continuousOn
          (fun s _ ↦ γ.compProj_mem_closedBall hpl.mul_max_le) x₀ ht).congr hβ_eq (hβ_eq t ht)
      let α' : ℝ → ℝ × ℝ := fun t ↦ if t ≤ tmin then α t else β t
      have h1_eq : EqOn α' α (Icc 0 tmin) := fun t ht ↦ by simp [α', ht.2]
      have h2_eq : EqOn α' β (Icc tmin tmax) := fun t ht ↦ by
        rcases eq_or_lt_of_le ht.1 with rfl | hlt
        · simp [α', hβ_init, x₀]
        · simp [α', not_le_of_gt hlt]
      refine ⟨α', by simp [α', htmin_nn, hα0],
        hasDerivWithinAt_Icc_piecewise htmin_nn ht_le h1_eq h2_eq
          (fun t ht ↦ by rw [h1_eq ht]; exact hα t ht)
          (fun t ht ↦ by rw [h2_eq ht]; exact hβ_deriv t ht)⟩
  obtain ⟨α, hα0, hα⟩ := hstep N le_rfl
  rw [mul_div_cancel₀ L hN_pos.ne'] at hα
  exact ⟨α, (isShootingPair_def D lam k L u_s σ α).mpr ⟨hα0, hα⟩⟩

/-- Canonical solution pair `(v_σ, v_σ')` to the shooting IVP (`eq:v_sigma_ivp`). -/
noncomputable def shootingPair (D lam : ℝ) (k : ℕ) (L : ℝ) (u_s : ℝ → ℝ) (σ : ℝ) : ℝ → ℝ × ℝ := by
  classical
  exact if h : ∃ α, IsShootingPair D lam k L u_s σ α then Classical.choose h else fun _ ↦ (0, 0)

theorem shootingPair_def (D lam : ℝ) (k : ℕ) (L : ℝ) (u_s : ℝ → ℝ) (σ : ℝ) :
    shootingPair D lam k L u_s σ =
      @dite _ (∃ α, IsShootingPair D lam k L u_s σ α) (Classical.propDecidable _)
        (fun h ↦ Classical.choose h) (fun _ ↦ fun _ ↦ (0, 0)) := by rfl

/-- Canonical shooting profile `v_σ` solving `D v_σ'' + (k λ u_s^(k-1) - σ) v_σ = 0` with
`v_σ(0) = 1`, `v_σ'(0) = 0`. -/
noncomputable def shootingSol (D lam : ℝ) (k : ℕ) (L : ℝ) (u_s : ℝ → ℝ) (σ x : ℝ) : ℝ :=
  (shootingPair D lam k L u_s σ x).1

theorem shootingSol_def (D lam : ℝ) (k : ℕ) (L : ℝ) (u_s : ℝ → ℝ) (σ : ℝ) :
    shootingSol D lam k L u_s σ = fun x ↦ (shootingPair D lam k L u_s σ x).1 := by rfl

@[simp]
theorem shootingSol_apply (D lam : ℝ) (k : ℕ) (L : ℝ) (u_s : ℝ → ℝ) (σ x : ℝ) :
    shootingSol D lam k L u_s σ x = (shootingPair D lam k L u_s σ x).1 := by rfl

/-- Derivative component `v_σ'` of `shootingPair`. -/
noncomputable def shootingDeriv (D lam : ℝ) (k : ℕ) (L : ℝ) (u_s : ℝ → ℝ) (σ x : ℝ) : ℝ :=
  (shootingPair D lam k L u_s σ x).2

theorem shootingDeriv_def (D lam : ℝ) (k : ℕ) (L : ℝ) (u_s : ℝ → ℝ) (σ : ℝ) :
    shootingDeriv D lam k L u_s σ = fun x ↦ (shootingPair D lam k L u_s σ x).2 := by rfl

@[simp]
theorem shootingDeriv_apply (D lam : ℝ) (k : ℕ) (L : ℝ) (u_s : ℝ → ℝ) (σ x : ℝ) :
    shootingDeriv D lam k L u_s σ x = (shootingPair D lam k L u_s σ x).2 := by rfl

theorem shootingPair_spec (D lam : ℝ) (k : ℕ) {L : ℝ} (hL : 0 < L)
    {u_s : ℝ → ℝ} (hu : ContinuousOn u_s (Icc 0 L)) (σ : ℝ) :
    IsShootingPair D lam k L u_s σ (shootingPair D lam k L u_s σ) := by
  classical
  have hex := exists_isShootingPair D lam (k := k) hL hu σ
  rw [shootingPair_def, dite_eq_left hex]; exact Classical.choose_spec hex

theorem shootingSol_zero (D lam : ℝ) (k : ℕ) {L : ℝ} (hL : 0 < L)
    {u_s : ℝ → ℝ} (hu : ContinuousOn u_s (Icc 0 L)) (σ : ℝ) :
    shootingSol D lam k L u_s σ 0 = 1 := by
  have h := shootingPair_spec D lam k hL hu σ
  rw [isShootingPair_def] at h; simp [shootingSol_apply, h.1]

theorem shootingDeriv_zero (D lam : ℝ) (k : ℕ) {L : ℝ} (hL : 0 < L)
    {u_s : ℝ → ℝ} (hu : ContinuousOn u_s (Icc 0 L)) (σ : ℝ) :
    shootingDeriv D lam k L u_s σ 0 = 0 := by
  have h := shootingPair_spec D lam k hL hu σ
  rw [isShootingPair_def] at h; simp [shootingDeriv_apply, h.1]

theorem shootingSol_hasDerivWithinAt (D lam : ℝ) (k : ℕ) {L : ℝ} (hL : 0 < L)
    {u_s : ℝ → ℝ} (hu : ContinuousOn u_s (Icc 0 L)) (σ : ℝ) :
    ∀ x ∈ Icc 0 L, HasDerivWithinAt (shootingSol D lam k L u_s σ)
        (shootingDeriv D lam k L u_s σ x) (Icc 0 L) x ∧
      HasDerivWithinAt (shootingDeriv D lam k L u_s σ)
        (-(((k : ℝ) * lam * (u_s x) ^ (k - 1) - σ) / D) * shootingSol D lam k L u_s σ x)
        (Icc 0 L) x := by
  have h := shootingPair_spec D lam k hL hu σ; rw [isShootingPair_def] at h
  intro x hx; have hd := h.2 x hx
  rw [shootingSol_def, shootingDeriv_def]
  exact ⟨by simpa [Function.comp_def] using (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ)
      (p := shootingPair D lam k L u_s σ x)).comp_hasDerivWithinAt x hd,
    by simpa [Function.comp_def] using (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ)
      (p := shootingPair D lam k L u_s σ x)).comp_hasDerivWithinAt x hd⟩

theorem shootingSol_continuousOn (D lam : ℝ) (k : ℕ) {L : ℝ} (hL : 0 < L)
    {u_s : ℝ → ℝ} (hu : ContinuousOn u_s (Icc 0 L)) (σ : ℝ) :
    ContinuousOn (shootingSol D lam k L u_s σ) (Icc 0 L) :=
  fun x hx ↦ (shootingSol_hasDerivWithinAt D lam k hL hu σ x hx).1.continuousWithinAt

theorem shootingDeriv_continuousOn (D lam : ℝ) (k : ℕ) {L : ℝ} (hL : 0 < L)
    {u_s : ℝ → ℝ} (hu : ContinuousOn u_s (Icc 0 L)) (σ : ℝ) :
    ContinuousOn (shootingDeriv D lam k L u_s σ) (Icc 0 L) :=
  fun x hx ↦ (shootingSol_hasDerivWithinAt D lam k hL hu σ x hx).2.continuousWithinAt

theorem derivWithin_shootingSol_zero (D lam : ℝ) (k : ℕ) {L : ℝ} (hL : 0 < L)
    {u_s : ℝ → ℝ} (hu : ContinuousOn u_s (Icc 0 L)) (σ : ℝ) :
    derivWithin (shootingSol D lam k L u_s σ) (Icc 0 L) 0 = 0 := by
  rw [(shootingSol_hasDerivWithinAt D lam k hL hu σ 0 (left_mem_Icc.mpr hL.le)).1.derivWithin
    (uniqueDiffOn_Icc hL 0 (left_mem_Icc.mpr hL.le)), shootingDeriv_zero D lam k hL hu σ]

theorem shootingSol_isHalfLineEigenSol {D : ℝ} (hD : 0 < D) (lam : ℝ) (k : ℕ) {L : ℝ} (hL : 0 < L)
    {u_s : ℝ → ℝ} (hu : ContinuousOn u_s (Icc 0 L)) (σ : ℝ) :
    IsHalfLineEigenSol D lam k L u_s σ (shootingSol D lam k L u_s σ) :=
  IsHalfLineEigenSol.of_hasDerivWithinAt hD.ne' hL hu (dv := shootingDeriv D lam k L u_s σ)
    (ddv := fun x ↦ -(((k : ℝ) * lam * (u_s x) ^ (k - 1) - σ) / D) *
      shootingSol D lam k L u_s σ x)
    fun x hx ↦ let ⟨h1, h2⟩ := shootingSol_hasDerivWithinAt D lam k hL hu σ x hx
      ⟨h1, h2, by field_simp [hD.ne']; ring⟩

theorem shootingSol_eqOn_of_ode (D lam : ℝ) {k : ℕ} {L : ℝ} (hL : 0 < L)
    {u_s : ℝ → ℝ} (hu : ContinuousOn u_s (Icc 0 L)) {σ : ℝ} {v dv : ℝ → ℝ}
    (hv0 : v 0 = 1) (hdv0 : dv 0 = 0)
    (hode : ∀ x ∈ Icc 0 L, HasDerivWithinAt v (dv x) (Icc 0 L) x ∧
      HasDerivWithinAt dv (-(((k : ℝ) * lam * (u_s x) ^ (k - 1) - σ) / D) * v x) (Icc 0 L) x) :
    ∀ x ∈ Icc 0 L,
      v x = shootingSol D lam k L u_s σ x ∧ dv x = shootingDeriv D lam k L u_s σ x := by
  have heq := isShootingPair_eqOn D lam hL hu
    ((isShootingPair_def D lam k L u_s σ _).mpr
      ⟨Prod.ext hv0 hdv0, fun x hx ↦ (hode x hx).1.prodMk (hode x hx).2⟩)
    (shootingPair_spec D lam k hL hu σ)
  exact fun x hx ↦ ⟨congrArg Prod.fst (heq hx), congrArg Prod.snd (heq hx)⟩

/-- Shooting function `J(σ) = ∫_0^L v_σ(x) dx` (`eq:shooting_J`). -/
noncomputable def shootingJ (D lam : ℝ) (k : ℕ) (L : ℝ) (u_s : ℝ → ℝ) (σ : ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..L, shootingSol D lam k L u_s σ x

theorem shootingJ_def (D lam : ℝ) (k : ℕ) (L : ℝ) (u_s : ℝ → ℝ) (σ : ℝ) :
    shootingJ D lam k L u_s σ = ∫ x in (0 : ℝ)..L, shootingSol D lam k L u_s σ x := by rfl

/-- When `J(σ) = 0`, reflecting `shootingSol ... σ` produces a genuine `IsLinearEigenmode`. -/
theorem shootingJ_eq_zero_imp_isLinearEigenmode {D : ℝ} (hD : 0 < D) (lam : ℝ) (k : ℕ) {L : ℝ}
    (hL : 0 < L) {u_s : ℝ → ℝ} (hu : ContinuousOn u_s (Icc 0 L)) {σ : ℝ}
    (hJ : shootingJ D lam k L u_s σ = 0) :
    IsLinearEigenmode D lam k L u_s σ (evenExt (shootingSol D lam k L u_s σ)) :=
  isLinearEigenmode_evenExt (shootingSol_isHalfLineEigenSol hD lam k hL hu σ)
    (derivWithin_shootingSol_zero D lam k hL hu σ) hJ
    ⟨0, left_mem_Icc.mpr hL.le, by rw [shootingSol_zero D lam k hL hu σ]; exact one_ne_zero⟩

/-- Continuity of `J(σ)` with respect to `σ` via Grönwall stability of `shootingPair`. -/
theorem shootingJ_continuous {D : ℝ} (hD : 0 < D) (lam : ℝ) (k : ℕ) {L : ℝ} (hL : 0 < L)
    {u_s : ℝ → ℝ} (hu : ContinuousOn u_s (Icc 0 L)) :
    Continuous (shootingJ D lam k L u_s) := by
  rw [continuous_iff_continuousAt]; intro σ₀
  set α₀ := shootingPair D lam k L u_s σ₀
  have hα₀ := shootingPair_spec D lam k hL hu σ₀; rw [isShootingPair_def] at hα₀
  have hα₀_cont : ContinuousOn (fun x ↦ (α₀ x).1) (Icc 0 L) :=
    continuous_fst.comp_continuousOn fun x hx ↦ (hα₀.2 x hx).continuousWithinAt
  obtain ⟨m₀, _, hm₀⟩ := isCompact_Icc.exists_isMaxOn ⟨0, left_mem_Icc.mpr hL.le⟩
    (continuous_abs.comp_continuousOn hα₀_cont)
  set M₀ := |(α₀ m₀).1|
  set q₀ : ℝ → ℝ := fun x ↦ (k : ℝ) * lam * (u_s x) ^ (k - 1) - σ₀
  obtain ⟨s₀, _, hs₀⟩ := isCompact_Icc.exists_isMaxOn ⟨0, left_mem_Icc.mpr hL.le⟩
    (continuous_abs.comp_continuousOn
      ((continuousOn_const.mul (hu.pow (k - 1))).sub continuousOn_const))
  set K := max 1 ((|q₀ s₀| + 1) / D); have hK : 0 ≤ K := zero_le_one.trans (le_max_left _ _)
  set C := L * (M₀ / D) * Real.exp (K * L)
  have hbound : ∀ σ : ℝ, |σ - σ₀| ≤ 1 →
      |shootingJ D lam k L u_s σ - shootingJ D lam k L u_s σ₀| ≤ L * C * |σ - σ₀| := by
    intro σ hσ1
    set α := shootingPair D lam k L u_s σ
    have hα := shootingPair_spec D lam k hL hu σ; rw [isShootingPair_def] at hα
    let δ : ℝ → ℝ × ℝ := fun x ↦ α x - α₀ x
    let δ' : ℝ → ℝ × ℝ := fun x ↦ ((δ x).2,
      -(((k : ℝ) * lam * (u_s x) ^ (k - 1) - σ) / D) * (δ x).1 + ((σ - σ₀) / D) * (α₀ x).1)
    have hδ_deriv : ∀ x ∈ Icc 0 L, HasDerivWithinAt δ (δ' x) (Icc 0 L) x := fun x hx ↦
      ((hα.2 x hx).sub (hα₀.2 x hx)).congr_deriv (Prod.ext rfl (by dsimp [δ, δ']; ring))
    have hδ_cont : ContinuousOn δ (Icc 0 L) := fun x hx ↦ (hδ_deriv x hx).continuousWithinAt
    have hδ'_cont : ContinuousOn δ' (Icc 0 L) :=
      (continuous_snd.comp_continuousOn hδ_cont).prodMk
        (((((continuousOn_const.mul (hu.pow (k - 1))).sub continuousOn_const).div_const
          D).neg.mul (continuous_fst.comp_continuousOn hδ_cont)).add
          (continuousOn_const.mul hα₀_cont))
    have hδ'_bound : ∀ x ∈ Icc 0 L, ‖δ' x‖ ≤ K * ‖δ x‖ + (M₀ / D) * |σ - σ₀| := fun x hx ↦ by
      have hq_bd : |((k : ℝ) * lam * (u_s x) ^ (k - 1) - σ) / D| ≤ K := by
        have h1 : |q₀ x + (σ₀ - σ)| ≤ |q₀ s₀| + 1 :=
          (abs_add_le _ _).trans (add_le_add (hs₀ hx) (by rw [abs_sub_comm]; exact hσ1))
        rw [show ((k : ℝ) * lam * (u_s x) ^ (k - 1) - σ) / D = (q₀ x + (σ₀ - σ)) / D by
          dsimp [q₀]; ring, abs_div, abs_of_pos hD]
        exact (div_le_div_of_nonneg_right h1 hD.le).trans (le_max_right _ _)
      have hg_bd : |((σ - σ₀) / D) * (α₀ x).1| ≤ (M₀ / D) * |σ - σ₀| := by
        rw [abs_mul, abs_div, abs_of_pos hD]
        calc |σ - σ₀| / D * |(α₀ x).1| ≤ |σ - σ₀| / D * M₀ := by gcongr; exact hm₀ hx
          _ = M₀ / D * |σ - σ₀| := by ring
      exact (prod_rhs_norm_le (le_max_left _ _) hq_bd hg_bd).trans_eq (by rw [Prod.mk.eta])
    let φ : ℝ → ℝ := fun x ↦ ‖δ x‖
    have hφ_cont : ContinuousOn φ (Icc 0 L) := continuous_norm.comp_continuousOn hδ_cont
    have hφ_gron : ∀ x ∈ Icc 0 L, φ x ≤ L * (M₀ / D) * |σ - σ₀| + K * ∫ s in (0 : ℝ)..x, φ s :=
      fun x hx ↦ by
        have hftc := integral_eq_sub_of_hasDerivWithinAt_Icc hx hδ_deriv hδ'_cont
        have hδ0 : δ 0 = 0 := by dsimp [δ, α, α₀]; rw [hα.1, hα₀.1, sub_self]
        rw [hδ0, sub_zero] at hftc
        have hφ_int : IntervalIntegrable φ volume 0 x :=
          (hφ_cont.mono (Icc_subset_Icc_right hx.2)).intervalIntegrable_of_Icc hx.1
        have hle_int := intervalIntegral.integral_mono_on (μ := volume) hx.1
          (((continuous_norm.comp_continuousOn hδ'_cont).mono
            (Icc_subset_Icc_right hx.2)).intervalIntegrable_of_Icc hx.1)
          ((hφ_int.const_mul K).add (intervalIntegrable_const (μ := volume)))
          fun s hs ↦ hδ'_bound s ⟨hs.1, hs.2.trans hx.2⟩
        rw [intervalIntegral.integral_add (hφ_int.const_mul K)
            (intervalIntegrable_const (μ := volume)), intervalIntegral.integral_const_mul,
          intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hle_int
        change (∫ s in (0 : ℝ)..x, ‖δ' s‖) ≤
          K * (∫ s in (0 : ℝ)..x, φ s) + x * (M₀ / D * |σ - σ₀|) at hle_int
        have hxL : x * ((M₀ / D) * |σ - σ₀|) ≤ L * (M₀ / D) * |σ - σ₀| := by
          rw [← mul_assoc]; gcongr; exact hx.2
        calc φ x = ‖∫ s in (0 : ℝ)..x, δ' s‖ := by rw [hftc]
          _ ≤ ∫ s in (0 : ℝ)..x, ‖δ' s‖ := intervalIntegral.norm_integral_le_integral_norm hx.1
          _ ≤ L * (M₀ / D) * |σ - σ₀| + K * ∫ s in (0 : ℝ)..x, φ s := by linarith
    have hgr := TauCeti.le_mul_exp_of_le_add_mul_integral hφ_cont hK hφ_gron
    have hpt : ∀ x ∈ Icc 0 L,
        |shootingSol D lam k L u_s σ x - shootingSol D lam k L u_s σ₀ x| ≤ C * |σ - σ₀| :=
      fun x hx ↦ by
        have h1 : |shootingSol D lam k L u_s σ x - shootingSol D lam k L u_s σ₀ x| ≤ φ x := by
          dsimp [φ, δ]; rw [shootingSol_apply, shootingSol_apply, Prod.norm_def, Real.norm_eq_abs,
            Real.norm_eq_abs]; exact le_max_left _ _
        have hexp : Real.exp (K * (x - 0)) ≤ Real.exp (K * L) :=
          Real.exp_le_exp.mpr (by rw [sub_zero]; exact mul_le_mul_of_nonneg_left hx.2 hK)
        calc |shootingSol D lam k L u_s σ x - shootingSol D lam k L u_s σ₀ x|
            ≤ (L * (M₀ / D) * |σ - σ₀|) * Real.exp (K * (x - 0)) := h1.trans (hgr x hx)
          _ ≤ (L * (M₀ / D) * |σ - σ₀|) * Real.exp (K * L) :=
              mul_le_mul_of_nonneg_left hexp (by positivity)
          _ = C * |σ - σ₀| := by dsimp [C]; ring
    have hs1 : IntervalIntegrable (shootingSol D lam k L u_s σ) volume 0 L :=
      (shootingSol_continuousOn D lam k hL hu σ).intervalIntegrable_of_Icc hL.le
    have hs0 : IntervalIntegrable (shootingSol D lam k L u_s σ₀) volume 0 L :=
      (shootingSol_continuousOn D lam k hL hu σ₀).intervalIntegrable_of_Icc hL.le
    rw [shootingJ_def, shootingJ_def, ← intervalIntegral.integral_sub hs1 hs0]
    calc |∫ x in (0 : ℝ)..L, (shootingSol D lam k L u_s σ x - shootingSol D lam k L u_s σ₀ x)|
        ≤ ∫ x in (0 : ℝ)..L,
            |shootingSol D lam k L u_s σ x - shootingSol D lam k L u_s σ₀ x| := by
          simpa only [Real.norm_eq_abs] using intervalIntegral.norm_integral_le_integral_norm
            (f := fun x ↦ shootingSol D lam k L u_s σ x - shootingSol D lam k L u_s σ₀ x)
            (μ := volume) hL.le
      _ ≤ ∫ _ in (0 : ℝ)..L, C * |σ - σ₀| :=
          intervalIntegral.integral_mono_on hL.le (hs1.sub hs0).abs intervalIntegrable_const hpt
      _ = L * C * |σ - σ₀| := by
          rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]; ring
  rw [Metric.continuousAt_iff]; intro ε hε
  refine ⟨min 1 (ε / (L * C + 1)), lt_min one_pos (by positivity), fun {σ} hσ ↦ ?_⟩
  rw [Real.dist_eq] at hσ ⊢
  calc |shootingJ D lam k L u_s σ - shootingJ D lam k L u_s σ₀|
      ≤ L * C * |σ - σ₀| := hbound σ ((le_of_lt hσ).trans (min_le_left _ _))
    _ ≤ (L * C + 1) * |σ - σ₀| := by gcongr; linarith
    _ < (L * C + 1) * (ε / (L * C + 1)) :=
        mul_lt_mul_of_pos_left (lt_of_lt_of_le hσ (min_le_right _ _)) (by positivity)
    _ = ε := mul_div_cancel₀ ε (by positivity)

/-! ### Unnormalized scaling family and `J(0) = (3 - k) / (4 A_*)` (`eq:J0_mass_slope`) -/

/-- Half-width `L(A) = L₀ (A / A₀)^((1 - k) / 2)` of the unnormalized steady-state family. -/
noncomputable def scaledSteadyHalfWidth (k : ℕ) (L₀ A₀ A : ℝ) : ℝ :=
  L₀ * (A / A₀) ^ (((1 : ℝ) - k) / 2)

theorem scaledSteadyHalfWidth_def (k : ℕ) (L₀ A₀ A : ℝ) :
    scaledSteadyHalfWidth k L₀ A₀ A = L₀ * (A / A₀) ^ (((1 : ℝ) - k) / 2) := by rfl

/-- Unnormalized steady-state family `U_A(x) = (A / A₀) u_s((A / A₀)^((k - 1) / 2) x)`. -/
noncomputable def scaledSteadyProfile (k : ℕ) (u_s : ℝ → ℝ) (A₀ A x : ℝ) : ℝ :=
  (A / A₀) * u_s ((A / A₀) ^ (((k : ℝ) - 1) / 2) * x)

theorem scaledSteadyProfile_def (k : ℕ) (u_s : ℝ → ℝ) (A₀ A : ℝ) :
    scaledSteadyProfile k u_s A₀ A =
      fun x ↦ (A / A₀) * u_s ((A / A₀) ^ (((k : ℝ) - 1) / 2) * x) := by rfl

@[simp]
theorem scaledSteadyProfile_apply (k : ℕ) (u_s : ℝ → ℝ) (A₀ A x : ℝ) :
    scaledSteadyProfile k u_s A₀ A x =
      (A / A₀) * u_s ((A / A₀) ^ (((k : ℝ) - 1) / 2) * x) := by rfl

/-- Total mass `M(A) = (A / A₀)^((3 - k) / 2)` of the unnormalized steady-state family. -/
noncomputable def scaledSteadyMass (k : ℕ) (A₀ A : ℝ) : ℝ := (A / A₀) ^ (((3 : ℝ) - k) / 2)

theorem scaledSteadyMass_def (k : ℕ) (A₀ A : ℝ) :
    scaledSteadyMass k A₀ A = (A / A₀) ^ (((3 : ℝ) - k) / 2) := by rfl

/-- Zero-eigenvalue scaling mode `W_{A_*}(x) = (u_s(x) + ((k - 1)/2) x u_s'(x)) / u_s(0)`. -/
noncomputable def zeroModeProfile (k : ℕ) (L : ℝ) (u_s : ℝ → ℝ) (x : ℝ) : ℝ :=
  (u_s x + (((k : ℝ) - 1) / 2) * x * derivWithin u_s (Icc 0 L) x) / u_s 0

theorem zeroModeProfile_def (k : ℕ) (L : ℝ) (u_s : ℝ → ℝ) : zeroModeProfile k L u_s =
    fun x ↦ (u_s x + (((k : ℝ) - 1) / 2) * x * derivWithin u_s (Icc 0 L) x) / u_s 0 := by rfl

@[simp]
theorem zeroModeProfile_apply (k : ℕ) (L : ℝ) (u_s : ℝ → ℝ) (x : ℝ) :
    zeroModeProfile k L u_s x =
      (u_s x + (((k : ℝ) - 1) / 2) * x * derivWithin u_s (Icc 0 L) x) / u_s 0 := by rfl

private lemma hasDerivAt_div_rpow {u₀ : ℝ} (hu₀ : u₀ ≠ 0) (p : ℝ) :
    HasDerivAt (fun A : ℝ ↦ (A / u₀) ^ p) (p / u₀) u₀ := by
  have hq : HasDerivAt (fun A : ℝ ↦ A / u₀) (1 / u₀) u₀ := by
    simpa using (hasDerivAt_id u₀).div_const u₀
  exact ((Real.hasDerivAt_rpow_const (p := p) (Or.inl one_ne_zero)).comp_of_eq
    u₀ hq (div_self hu₀).symm).congr_deriv (by rw [Real.one_rpow, mul_one]; ring)

/-- Total mass `M(A) = 2 ∫_0^{L(A)} U_A(x) dx` of the unnormalized scaling family. -/
theorem scaledSteadyMass_eq_two_mul_integral {D lam : ℝ} {k : ℕ} {L : ℝ} {u_s : ℝ → ℝ}
    (hss : IsSteadyState D lam k L u_s) {A : ℝ} (hA : 0 < A) :
    scaledSteadyMass k (u_s 0) A = 2 * ∫ x in (0 : ℝ)..(scaledSteadyHalfWidth k L (u_s 0) A),
      scaledSteadyProfile k u_s (u_s 0) A x := by
  have hum := hss.peak_pos; rw [isSteadyState_def] at hss
  set c := A / u_s 0; have hc : 0 < c := div_pos hA hum
  set β := c ^ (((k : ℝ) - 1) / 2); have hβ : 0 < β := Real.rpow_pos_of_pos hc _
  have hβL : β * scaledSteadyHalfWidth k L (u_s 0) A = L := by
    rw [scaledSteadyHalfWidth_def, mul_left_comm, ← Real.rpow_add hc,
      show (((k : ℝ) - 1) / 2 + ((1 : ℝ) - k) / 2) = 0 by ring, Real.rpow_zero, mul_one]
  have hsub := intervalIntegral.integral_comp_mul_left u_s hβ.ne'
    (a := (0 : ℝ)) (b := scaledSteadyHalfWidth k L (u_s 0) A)
  rw [mul_zero, hβL, hss.2.2.2.2, smul_eq_mul] at hsub
  calc scaledSteadyMass k (u_s 0) A = c ^ (1 - (((k : ℝ) - 1) / 2)) := by
        rw [scaledSteadyMass_def]; congr 1; ring
    _ = c / β := by rw [Real.rpow_sub hc, Real.rpow_one]
    _ = 2 * ∫ x in (0 : ℝ)..(scaledSteadyHalfWidth k L (u_s 0) A),
          scaledSteadyProfile k u_s (u_s 0) A x := by
        change _ = 2 * ∫ x in (0 : ℝ)..(scaledSteadyHalfWidth k L (u_s 0) A), c * u_s (β * x)
        rw [intervalIntegral.integral_const_mul, hsub]; field_simp

/-- Differentiating `A ↦ U_A(x)` at `A = u_s(0)` gives `W_{A_*}(x)` on `[0, L)`. -/
theorem hasDerivAt_scaledSteadyProfile {D lam : ℝ} {k : ℕ} {L : ℝ} {u_s : ℝ → ℝ}
    (hss : IsSteadyState D lam k L u_s) {x : ℝ} (hx : x ∈ Ico 0 L) :
    HasDerivAt (fun A ↦ scaledSteadyProfile k u_s (u_s 0) A x)
      (zeroModeProfile k L u_s x) (u_s 0) := by
  have hL := hss.halfWidth_pos; have hum := hss.peak_pos
  rw [isSteadyState_def] at hss; obtain ⟨_, ⟨du, _, hdu, _⟩, _, _, _⟩ := hss
  rcases eq_or_lt_of_le hx.1 with rfl | hx_pos
  · rw [show (fun A ↦ scaledSteadyProfile k u_s (u_s 0) A 0) = id by
      ext A; simp [scaledSteadyProfile_apply, div_mul_cancel₀ A hum.ne']]
    simpa [zeroModeProfile_apply, div_self hum.ne'] using hasDerivAt_id (u_s 0)
  · have hxi : x ∈ Icc 0 L := ⟨hx.1, hx.2.le⟩
    have hu_d : HasDerivAt u_s (derivWithin u_s (Icc 0 L) x) x :=
      ((hdu x hxi).1.hasDerivAt (Icc_mem_nhds hx_pos hx.2)).congr_deriv
        ((hdu x hxi).1.derivWithin (uniqueDiffOn_Icc hL x hxi)).symm
    have hq : HasDerivAt (fun A : ℝ ↦ A / u_s 0) (1 / u_s 0) (u_s 0) := by
      simpa using (hasDerivAt_id (u_s 0)).div_const (u_s 0)
    have harg := (hasDerivAt_div_rpow hum.ne' (((k : ℝ) - 1) / 2)).mul_const x
    have hcomp_u : HasDerivAt (fun A ↦ u_s ((A / u_s 0) ^ (((k : ℝ) - 1) / 2) * x))
        (derivWithin u_s (Icc 0 L) x * ((((k : ℝ) - 1) / 2) / u_s 0 * x)) (u_s 0) := by
      simpa [Function.comp_def] using
        hu_d.comp_of_eq (u_s 0) harg (by simp [div_self hum.ne', Real.one_rpow])
    refine (hq.mul hcomp_u).congr_deriv ?_
    rw [div_self hum.ne', Real.one_rpow, one_mul, zeroModeProfile_apply]; ring

/-- The zero-eigenvalue scaling mode `W_{A_*}` coincides on `[0, L]` with `shootingSol ... 0`. -/
theorem zeroModeProfile_eq_shootingSol_zero {D : ℝ} (hD : 0 < D) (lam : ℝ)
    {k : ℕ} (hk : 1 ≤ k) {L : ℝ} {u_s : ℝ → ℝ} (hss : IsSteadyState D lam k L u_s) :
    ∀ x ∈ Icc 0 L, zeroModeProfile k L u_s x = shootingSol D lam k L u_s 0 x := by
  have hL := hss.halfWidth_pos; have hu_cont := hss.continuousOn; have hum := hss.peak_pos
  rw [isSteadyState_def] at hss; obtain ⟨_, ⟨du, ddu, hdu, hdu0⟩, _, _, _⟩ := hss
  set W := zeroModeProfile k L u_s
  set dW : ℝ → ℝ := fun x ↦ ((((k : ℝ) + 1) / 2) * du x + (((k : ℝ) - 1) / 2) * x * ddu x) / u_s 0
  have hW_eq : EqOn W (fun x ↦ (u_s x + (((k : ℝ) - 1) / 2) * x * du x) / u_s 0) (Icc 0 L) :=
    fun x hx ↦ by
      dsimp [W]; rw [zeroModeProfile_apply, (hdu x hx).1.derivWithin (uniqueDiffOn_Icc hL x hx)]
  have hddu_eq : EqOn ddu (fun y ↦ -(lam / D) * (u_s y) ^ k) (Icc 0 L) := fun y hy ↦ by
    have h1 : ddu y = -(lam * (u_s y) ^ k) / D :=
      (eq_div_iff hD.ne').mpr (by linarith [(hdu y hy).2.2])
    rw [h1]; ring
  have hode : ∀ x ∈ Icc 0 L, HasDerivWithinAt W (dW x) (Icc 0 L) x ∧
      HasDerivWithinAt dW (-(((k : ℝ) * lam * (u_s x) ^ (k - 1) - 0) / D) * W x) (Icc 0 L) x := by
    intro x hx
    have hlin : HasDerivWithinAt (fun y : ℝ ↦ (((k : ℝ) - 1) / 2) * y)
        (((k : ℝ) - 1) / 2) (Icc 0 L) x := by
      simpa using (hasDerivWithinAt_id x (Icc 0 L)).const_mul (((k : ℝ) - 1) / 2)
    have hW1 : HasDerivWithinAt W (dW x) (Icc 0 L) x :=
      ((((hdu x hx).1.add (hlin.mul (hdu x hx).2.1)).div_const (u_s 0)).congr
        hW_eq (hW_eq hx)).congr_deriv (by dsimp [dW]; ring)
    have hddu_d := (((hdu x hx).1.pow k).const_mul (-(lam / D))).congr hddu_eq (hddu_eq hx)
    have hdW1 := (((hdu x hx).2.1.const_mul (((k : ℝ) + 1) / 2)).add
      (hlin.mul hddu_d)).div_const (u_s 0)
    have hpow_k : (u_s x) ^ k = (u_s x) ^ (k - 1) * u_s x := by
      cases k with | zero => omega | succ k' => simp [pow_succ]
    refine ⟨hW1, hdW1.congr_deriv ?_⟩
    rw [hW_eq hx, hddu_eq hx]; dsimp only; rw [hpow_k]; field_simp [hD.ne', hum.ne']; ring
  exact fun x hx ↦ (shootingSol_eqOn_of_ode D lam hL hu_cont
    (by simp [W, div_self hum.ne']) (by simp [dW, hdu0]) hode x hx).1

/-- Exact closed-form evaluation `J(0) = (3 - k) / (4 u_s(0)) = (1/2) M'(u_s(0))`
(`eq:J0_mass_slope`). -/
theorem shootingJ_zero_eq {D : ℝ} (hD : 0 < D) (lam : ℝ)
    {k : ℕ} (hk : 1 ≤ k) {L : ℝ} {u_s : ℝ → ℝ} (hss : IsSteadyState D lam k L u_s) :
    shootingJ D lam k L u_s 0 = ((3 : ℝ) - k) / (4 * u_s 0) ∧
      shootingJ D lam k L u_s 0 = (1 / 2) * deriv (scaledSteadyMass k (u_s 0)) (u_s 0) := by
  have hL := hss.halfWidth_pos; have hu_cont := hss.continuousOn; have hum := hss.peak_pos
  have hw := zeroModeProfile_eq_shootingSol_zero hD lam hk hss
  rw [isSteadyState_def] at hss; obtain ⟨_, ⟨du, _, hdu, _⟩, huL, _, hmass⟩ := hss
  have hdu_cont : ContinuousOn du (Icc 0 L) := fun x hx ↦ (hdu x hx).2.1.continuousWithinAt
  have hftc := integral_eq_sub_of_hasDerivWithinAt_Icc (right_mem_Icc.mpr hL.le)
    (fun x hx ↦ (hasDerivWithinAt_id x (Icc 0 L)).mul (hdu x hx).1)
    ((continuousOn_const.mul hu_cont).add (continuousOn_id.mul hdu_cont))
  simp only [Pi.mul_apply, id_eq, one_mul, huL, mul_zero, zero_mul, sub_zero] at hftc
  have hint_u : IntervalIntegrable u_s volume 0 L := hu_cont.intervalIntegrable_of_Icc hL.le
  have hint_xdu : IntervalIntegrable (fun x ↦ x * du x) volume 0 L :=
    (continuousOn_id.mul hdu_cont).intervalIntegrable_of_Icc hL.le
  have hint_xdu_val : (∫ x in (0 : ℝ)..L, x * du x) = -(1 / 2) := by
    have hadd := intervalIntegral.integral_add hint_u hint_xdu; rw [hftc, hmass] at hadd; linarith
  have hJ_val : shootingJ D lam k L u_s 0 = ((3 : ℝ) - k) / (4 * u_s 0) := by
    have hcongr : (∫ x in (0 : ℝ)..L, shootingSol D lam k L u_s 0 x) =
        ∫ x in (0 : ℝ)..L, (u_s x + (((k : ℝ) - 1) / 2) * (x * du x)) / u_s 0 :=
      intervalIntegral.integral_congr fun x hx ↦ by
        have hxi := uIcc_of_le hL.le ▸ hx
        rw [← hw x hxi, zeroModeProfile_apply,
          (hdu x hxi).1.derivWithin (uniqueDiffOn_Icc hL x hxi)]; ring
    rw [shootingJ_def, hcongr, intervalIntegral.integral_div,
      intervalIntegral.integral_add hint_u (hint_xdu.const_mul _),
      intervalIntegral.integral_const_mul, hmass, hint_xdu_val]
    field_simp [hum.ne']; ring
  have hM_deriv := hasDerivAt_div_rpow hum.ne' (((3 : ℝ) - k) / 2)
  change HasDerivAt (scaledSteadyMass k (u_s 0)) _ (u_s 0) at hM_deriv
  exact ⟨hJ_val, by rw [hJ_val, hM_deriv.deriv]; ring⟩

theorem shootingJ_zero_neg_of_three_lt {D : ℝ} (hD : 0 < D) (lam : ℝ)
    {k : ℕ} (hk : 3 < k) {L : ℝ} {u_s : ℝ → ℝ} (hss : IsSteadyState D lam k L u_s) :
    shootingJ D lam k L u_s 0 < 0 := by
  rw [(shootingJ_zero_eq hD lam (by omega) hss).1]
  exact div_neg_of_neg_of_pos (sub_neg.mpr (by exact_mod_cast hk))
    (mul_pos (by norm_num) hss.peak_pos)

theorem shootingJ_zero_eq_zero_of_three {D : ℝ} (hD : 0 < D) (lam : ℝ)
    {L : ℝ} {u_s : ℝ → ℝ} (hss : IsSteadyState D lam 3 L u_s) :
    shootingJ D lam 3 L u_s 0 = 0 := by
  rw [(shootingJ_zero_eq hD lam (by omega) hss).1]; norm_num

theorem shootingJ_zero_pos_of_lt_three {D : ℝ} (hD : 0 < D) (lam : ℝ)
    {k : ℕ} (hk1 : 1 ≤ k) (hk3 : k < 3) {L : ℝ} {u_s : ℝ → ℝ}
    (hss : IsSteadyState D lam k L u_s) : 0 < shootingJ D lam k L u_s 0 := by
  rw [(shootingJ_zero_eq hD lam hk1 hss).1]
  exact div_pos (sub_pos.mpr (by exact_mod_cast hk3)) (mul_pos (by norm_num) hss.peak_pos)

/-! ### Instability for `k > 3` and negative even eigenmode for `1 ≤ k < 3` -/

/-- For `σ > k λ u_s(0)^(k - 1)`, the shooting solution satisfies `v_σ ≥ 1` on `[0, L]`. -/
theorem shootingSol_ge_one_of_large {D lam : ℝ} (hD : 0 < D) (hlam : 0 < lam)
    {k : ℕ} (hk : 1 ≤ k) {L : ℝ} {u_s : ℝ → ℝ} (hss : IsSteadyState D lam k L u_s)
    {σ : ℝ} (hσ : (k : ℝ) * lam * (u_s 0) ^ (k - 1) < σ) :
    ∀ x ∈ Icc 0 L, 1 ≤ shootingSol D lam k L u_s σ x := by
  have hL := hss.halfWidth_pos; have hu_cont := hss.continuousOn
  have hanti := steadyState_strictAntiOn hD hlam hk hss
  set v := shootingSol D lam k L u_s σ; set dv := shootingDeriv D lam k L u_s σ
  have hv0 : v 0 = 1 := shootingSol_zero D lam k hL hu_cont σ
  have hdv0 : dv 0 = 0 := shootingDeriv_zero D lam k hL hu_cont σ
  have hv_cont := shootingSol_continuousOn D lam k hL hu_cont σ
  have hdv_cont := shootingDeriv_continuousOn D lam k hL hu_cont σ
  have hc_pos : ∀ x ∈ Icc 0 L, 0 < (σ - (k : ℝ) * lam * (u_s x) ^ (k - 1)) / D := fun x hx ↦
    div_pos (by
      have hpow := pow_le_pow_left₀ (hss.nonneg hx)
        (hanti.antitoneOn (left_mem_Icc.mpr hL.le) hx hx.1) (k - 1)
      linarith [mul_le_mul_of_nonneg_left hpow (by positivity : 0 ≤ (k : ℝ) * lam)]) hD
  have hmono_on : ∀ b ∈ Icc 0 L, (∀ t ∈ Icc 0 b, 0 ≤ v t) → MonotoneOn v (Icc 0 b) :=
    fun b hb hv_nn ↦ by
      have hsub : Icc 0 b ⊆ Icc 0 L := Icc_subset_Icc_right hb.2
      have hdv_mono := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 b) (hdv_cont.mono hsub)
        (fun t ht ↦ ((shootingSol_hasDerivWithinAt D lam k hL hu_cont σ t
          (hsub (interior_subset ht))).2).mono (interior_subset.trans hsub))
        (fun t ht ↦ by
          rw [show -(((k : ℝ) * lam * (u_s t) ^ (k - 1) - σ) / D) * v t =
            ((σ - (k : ℝ) * lam * (u_s t) ^ (k - 1)) / D) * v t by ring]
          exact mul_nonneg (hc_pos t (hsub (interior_subset ht))).le
            (hv_nn t (interior_subset ht)))
      exact monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 b) (hv_cont.mono hsub)
        (fun t ht ↦ ((shootingSol_hasDerivWithinAt D lam k hL hu_cont σ t
          (hsub (interior_subset ht))).1).mono (interior_subset.trans hsub))
        (fun t ht ↦ by
          linarith [hdv0, hdv_mono (left_mem_Icc.mpr hb.1) (interior_subset ht)
            (interior_subset ht).1])
  have hv_nn : ∀ x ∈ Icc 0 L, 0 ≤ v x := by
    by_contra! hnot; obtain ⟨x₁, hx₁, hvx₁⟩ := hnot
    obtain ⟨x₀, hx₀, hx₀_min⟩ := (isCompact_Icc.of_isClosed_subset
      (hv_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic)
      fun _ hx ↦ hx.1).exists_isMinOn ⟨x₁, ⟨hx₁, hvx₁.le⟩⟩ continuous_id.continuousOn
    have hx₀_pos : 0 < x₀ := lt_of_le_of_ne hx₀.1.1 fun h0 ↦ by
      have hle0 : v x₀ ≤ 0 := hx₀.2; rw [← h0] at hle0; linarith
    have hv_nn0 : ∀ t ∈ Icc 0 x₀, 0 ≤ v t := fun t ht ↦ by
      rcases eq_or_lt_of_le ht.2 with heq | ht_lt
      · rw [heq]; by_contra! hneg
        obtain ⟨y, hy_oo, hy0⟩ := intermediate_value_Ioo' hx₀_pos.le
          (hv_cont.mono (Icc_subset_Icc_right hx₀.1.2)) ⟨hneg, by linarith⟩
        have hy_min : x₀ ≤ y := hx₀_min ⟨⟨hy_oo.1.le, hy_oo.2.le.trans hx₀.1.2⟩, hy0.le⟩
        linarith [hy_oo.2]
      · by_contra! hneg
        have ht_min : x₀ ≤ t := hx₀_min ⟨⟨ht.1, ht.2.trans hx₀.1.2⟩, hneg.le⟩
        linarith
    have h10 : 1 ≤ v x₀ := hv0 ▸ hmono_on x₀ hx₀.1 hv_nn0
      (left_mem_Icc.mpr hx₀_pos.le) (right_mem_Icc.mpr hx₀_pos.le) hx₀_pos.le
    exact absurd hx₀.2 (not_le_of_gt (by linarith))
  exact fun x hx ↦ hv0 ▸ hmono_on L (right_mem_Icc.mpr hL.le) hv_nn (left_mem_Icc.mpr hL.le)
    hx hx.1

/-- For `σ > k λ u_s(0)^(k - 1)`, `L ≤ J(σ)` and in particular `0 < J(σ)`. -/
theorem shootingJ_pos_of_large {D lam : ℝ} (hD : 0 < D) (hlam : 0 < lam)
    {k : ℕ} (hk : 1 ≤ k) {L : ℝ} {u_s : ℝ → ℝ} (hss : IsSteadyState D lam k L u_s)
    {σ : ℝ} (hσ : (k : ℝ) * lam * (u_s 0) ^ (k - 1) < σ) :
    L ≤ shootingJ D lam k L u_s σ ∧ 0 < shootingJ D lam k L u_s σ := by
  have hL := hss.halfWidth_pos
  have hint : IntervalIntegrable (shootingSol D lam k L u_s σ) volume 0 L :=
    (shootingSol_continuousOn D lam k hL hss.continuousOn σ).intervalIntegrable_of_Icc hL.le
  have hmono := intervalIntegral.integral_mono_on (μ := volume) hL.le
    (intervalIntegrable_const (μ := volume)) hint (shootingSol_ge_one_of_large hD hlam hk hss hσ)
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one, ← shootingJ_def] at hmono
  exact ⟨hmono, lt_of_lt_of_le hL hmono⟩

/-- Analytical instability for `k > 3` (Appendix C): for every `k > 3`, `0 < D`, `0 < λ`, and
steady state `u_s`, there exists `σ₀ > 0` with `J(σ₀) = 0` whose reflected shooting solution is a
genuine `IsLinearEigenmode`. -/
theorem exists_pos_eigenmode_of_three_lt {D lam : ℝ} (hD : 0 < D) (hlam : 0 < lam)
    {k : ℕ} (hk : 3 < k) {L : ℝ} {u_s : ℝ → ℝ} (hss : IsSteadyState D lam k L u_s) :
    ∃ σ₀ : ℝ, 0 < σ₀ ∧ shootingJ D lam k L u_s σ₀ = 0 ∧
      IsLinearEigenmode D lam k L u_s σ₀ (evenExt (shootingSol D lam k L u_s σ₀)) := by
  have hL := hss.halfWidth_pos; have hu_cont := hss.continuousOn; have hum := hss.peak_pos
  set σ₁ := (k : ℝ) * lam * (u_s 0) ^ (k - 1) + 1
  obtain ⟨σ₀, hσ₀_oo, hJσ₀⟩ := intermediate_value_Ioo (by positivity : (0 : ℝ) ≤ σ₁)
    (shootingJ_continuous hD lam k hL hu_cont).continuousOn
    ⟨shootingJ_zero_neg_of_three_lt hD lam hk hss,
      (shootingJ_pos_of_large hD hlam (by omega) hss (lt_add_one _)).2⟩
  exact ⟨σ₀, hσ₀_oo.1, hJσ₀, shootingJ_eq_zero_imp_isLinearEigenmode hD lam k hL hu_cont hJσ₀⟩

/-- Existence of a negative even eigenmode for `1 ≤ k < 3` via energy Grönwall bound and
Duhamel's formula at `ω L = (2n + 3/2) π`. -/
theorem exists_neg_eigenmode_of_lt_three {D lam : ℝ} (hD : 0 < D) (hlam : 0 < lam)
    {k : ℕ} (hk1 : 1 ≤ k) (hk3 : k < 3) {L : ℝ} {u_s : ℝ → ℝ}
    (hss : IsSteadyState D lam k L u_s) :
    ∃ σ₀ : ℝ, σ₀ < 0 ∧ shootingJ D lam k L u_s σ₀ = 0 ∧
      IsLinearEigenmode D lam k L u_s σ₀ (evenExt (shootingSol D lam k L u_s σ₀)) := by
  have hL := hss.halfWidth_pos; have hu_cont := hss.continuousOn
  have hJ0 := shootingJ_zero_pos_of_lt_three hD lam hk1 hk3 hss
  set q : ℝ → ℝ := fun x ↦ (k : ℝ) * lam / D * (u_s x) ^ (k - 1)
  have hq_nn : ∀ x ∈ Icc 0 L, 0 ≤ q x := fun x hx ↦
    mul_nonneg (by positivity) (pow_nonneg (hss.nonneg hx) _)
  have hq_cont : ContinuousOn q (Icc 0 L) := continuousOn_const.mul (hu_cont.pow (k - 1))
  obtain ⟨s₀, _, hs₀⟩ := isCompact_Icc.exists_isMaxOn ⟨0, left_mem_Icc.mpr hL.le⟩ hq_cont
  set Q := max 1 (q s₀); have hQ_pos : 0 < Q := lt_of_lt_of_le one_pos (le_max_left _ _)
  have hQ_bound : ∀ x ∈ Icc 0 L, q x ≤ Q := fun x hx ↦ (hs₀ hx).trans (le_max_right _ _)
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  obtain ⟨n, hn⟩ := exists_nat_ge (max (Q * L ^ 2 / (2 * Real.pi * Real.log 2))
    (4 * Q * L ^ 2 / (2 * Real.pi)) + 1)
  set ω := (2 * (n : ℝ) + 3 / 2) * Real.pi / L
  have hω_pos : 0 < ω := div_pos (mul_pos (by positivity) Real.pi_pos) hL
  have hωL_eq : ω * L = (2 * (n : ℝ) + 3 / 2) * Real.pi := div_mul_cancel₀ _ hL.ne'
  have hω_lower : 2 * (n : ℝ) * Real.pi / L < ω :=
    div_lt_div_of_pos_right (by nlinarith [Real.pi_pos]) hL
  have hω_log : Q * L / ω ≤ Real.log 2 := by
    have hn1 := (le_max_left _ _).trans_lt (lt_of_lt_of_le (lt_add_one _) hn)
    rw [div_lt_iff₀ (by positivity)] at hn1
    have h1 : Q * L < 2 * (n : ℝ) * Real.pi * Real.log 2 / L := by rw [lt_div_iff₀ hL]; linarith
    have h2 := (h1.trans_eq (by ring)).trans (mul_lt_mul_of_pos_right hω_lower hlog2)
    exact (div_le_iff₀ hω_pos).mpr (by linarith)
  have hω_big : 4 * Q * L < ω := by
    have hn2 := (le_max_right _ _).trans_lt (lt_of_lt_of_le (lt_add_one _) hn)
    rw [div_lt_iff₀ (by positivity)] at hn2
    exact (by rw [lt_div_iff₀ hL]; linarith :
      4 * Q * L < 2 * (n : ℝ) * Real.pi / L).trans hω_lower
  set σ₁ := -D * ω ^ 2; have hσ₁_neg : σ₁ < 0 := by linarith [mul_pos hD (sq_pos_of_pos hω_pos)]
  set v := shootingSol D lam k L u_s σ₁; set dv := shootingDeriv D lam k L u_s σ₁
  have hv0 : v 0 = 1 := shootingSol_zero D lam k hL hu_cont σ₁
  have hdv0 : dv 0 = 0 := shootingDeriv_zero D lam k hL hu_cont σ₁
  have hv_cont := shootingSol_continuousOn D lam k hL hu_cont σ₁
  have hdv_cont := shootingDeriv_continuousOn D lam k hL hu_cont σ₁
  have hode_v : ∀ x ∈ Icc 0 L, HasDerivWithinAt v (dv x) (Icc 0 L) x ∧
      HasDerivWithinAt dv (-(ω ^ 2 + q x) * v x) (Icc 0 L) x := fun x hx ↦
    let ⟨h1, h2⟩ := shootingSol_hasDerivWithinAt D lam k hL hu_cont σ₁ x hx
    ⟨h1, h2.congr_deriv (by dsimp [v, q, σ₁]; field_simp [hD.ne']; ring)⟩
  let E : ℝ → ℝ := fun x ↦ v x ^ 2 + (dv x / ω) ^ 2
  let E' : ℝ → ℝ := fun x ↦ -(2 * q x / ω) * v x * (dv x / ω)
  have hE_cont : ContinuousOn E (Icc 0 L) := (hv_cont.pow 2).add ((hdv_cont.div_const ω).pow 2)
  have hE'_cont : ContinuousOn E' (Icc 0 L) :=
    (((hq_cont.const_mul 2).div_const ω).neg.mul hv_cont).mul (hdv_cont.div_const ω)
  have hE_gron : ∀ x ∈ Icc 0 L, E x ≤ 1 + (Q / ω) * ∫ s in (0 : ℝ)..x, E s := fun x hx ↦ by
    have hftc := integral_eq_sub_of_hasDerivWithinAt_Icc hx (fun s hs ↦
      (((hode_v s hs).1.pow 2).add (((hode_v s hs).2.div_const ω).pow 2)).congr_deriv
        (by dsimp [E']; field_simp [hω_pos.ne']; ring)) hE'_cont
    have hE0 : E 0 = 1 := by simp [E, hv0, hdv0]
    have hle := intervalIntegral.integral_mono_on (μ := volume) hx.1
      ((hE'_cont.mono (Icc_subset_Icc_right hx.2)).intervalIntegrable_of_Icc hx.1)
      (((hE_cont.mono (Icc_subset_Icc_right hx.2)).intervalIntegrable_of_Icc hx.1).const_mul
        (Q / ω))
      fun s hs ↦ by
        have hsi : s ∈ Icc 0 L := ⟨hs.1, hs.2.trans hx.2⟩
        have ham : -2 * (v s * (dv s / ω)) ≤ v s ^ 2 + (dv s / ω) ^ 2 := by
          nlinarith [sq_nonneg (v s + dv s / ω)]
        calc E' s = (q s / ω) * (-2 * (v s * (dv s / ω))) := by dsimp [E']; ring
          _ ≤ (q s / ω) * E s :=
              mul_le_mul_of_nonneg_left ham (div_nonneg (hq_nn s hsi) hω_pos.le)
          _ ≤ (Q / ω) * E s := mul_le_mul_of_nonneg_right
              (div_le_div_of_nonneg_right (hQ_bound s hsi) hω_pos.le) (by dsimp [E]; positivity)
    rw [intervalIntegral.integral_const_mul] at hle; dsimp [E] at hftc hE0 ⊢; linarith
  have hE_exp := TauCeti.le_mul_exp_of_le_add_mul_integral hE_cont
    (div_nonneg hQ_pos.le hω_pos.le) hE_gron
  have hv_bound : ∀ x ∈ Icc 0 L, |v x| ≤ 2 := fun x hx ↦ by
    have hexp := Real.exp_le_exp.mpr (show (Q / ω) * (x - 0) ≤ Real.log 2 by
      rw [sub_zero]
      calc (Q / ω) * x ≤ (Q / ω) * L := mul_le_mul_of_nonneg_left hx.2 (by positivity)
        _ = Q * L / ω := by ring
        _ ≤ Real.log 2 := hω_log)
    have h1 := hE_exp x hx; rw [one_mul] at h1
    have hEx : E x ≤ 2 := by simpa [Real.exp_log two_pos] using h1.trans hexp
    have hv_sq : v x ^ 2 ≤ E x := by dsimp [E]; linarith [sq_nonneg (dv x / ω)]
    exact abs_le.mpr (abs_le_of_sq_le_sq' (by linarith) (by norm_num))
  let Φ : ℝ → ℝ := fun s ↦ Real.cos (ω * (L - s)) * dv s - ω * Real.sin (ω * (L - s)) * v s
  let Φ' : ℝ → ℝ := fun s ↦ -Real.cos (ω * (L - s)) * q s * v s
  have hΦ_deriv : ∀ s ∈ Icc 0 L, HasDerivWithinAt Φ (Φ' s) (Icc 0 L) s := fun s hs ↦ by
    obtain ⟨h1, h2⟩ := hode_v s hs
    have harg : HasDerivAt (fun y : ℝ ↦ ω * (L - y)) (-ω) s := by
      simpa using ((hasDerivAt_const s L).sub (hasDerivAt_id s)).const_mul ω
    have hcos_d := ((Real.hasDerivAt_cos (ω * (L - s))).comp s harg).congr_deriv
      (by ring : -Real.sin (ω * (L - s)) * -ω = ω * Real.sin (ω * (L - s)))
    have hsin_d := ((Real.hasDerivAt_sin (ω * (L - s))).comp s harg).congr_deriv
      (by ring : Real.cos (ω * (L - s)) * -ω = -ω * Real.cos (ω * (L - s)))
    exact ((hcos_d.hasDerivWithinAt.mul h2).sub
      ((hsin_d.hasDerivWithinAt.const_mul ω).mul h1)).congr_deriv (by dsimp [Φ']; ring)
  have hc_cos : ContinuousOn (fun s ↦ Real.cos (ω * (L - s))) (Icc 0 L) :=
    (Real.continuous_cos.comp
      (continuous_const.mul (continuous_const.sub continuous_id))).continuousOn
  have hΦ'_cont : ContinuousOn Φ' (Icc 0 L) := ((hc_cos.neg).mul hq_cont).mul hv_cont
  have hduhamel :=
    integral_eq_sub_of_hasDerivWithinAt_Icc (right_mem_Icc.mpr hL.le) hΦ_deriv hΦ'_cont
  have hsin_val : Real.sin (ω * L) = -1 := by
    rw [hωL_eq, show (2 * (n : ℝ) + 3 / 2) * Real.pi =
        (3 * Real.pi / 2) + (n : ℝ) * (2 * Real.pi) by ring, Real.sin_add_nat_mul_two_pi,
      show (3 * Real.pi / 2 : ℝ) = Real.pi + Real.pi / 2 by ring, Real.sin_add]; simp
  have hdvL_eq : dv L = ω + ∫ s in (0 : ℝ)..L, Φ' s := by
    have hΦL : Φ L = dv L := by simp [Φ]
    have hΦ0 : Φ 0 = -ω * Real.sin (ω * L) := by simp [Φ, hv0, hdv0]
    rw [hΦL, hΦ0, hsin_val] at hduhamel; linarith
  have hode_int := integral_eq_sub_of_hasDerivWithinAt_Icc (right_mem_Icc.mpr hL.le)
    (fun x hx ↦ (hode_v x hx).2) ((continuousOn_const.add hq_cont).neg.mul hv_cont)
  rw [hdv0, sub_zero] at hode_int
  have hdv_int_eq :
      dv L = -ω ^ 2 * shootingJ D lam k L u_s σ₁ - ∫ s in (0 : ℝ)..L, q s * v s := by
    have h1 : (fun x ↦ -(ω ^ 2 + q x) * v x) =
        ((fun x ↦ -(ω ^ 2) * v x) - (fun x ↦ q x * v x)) := by ext x; simp; ring
    have hsub_int : (∫ x in (0 : ℝ)..L, (-(ω ^ 2) * v x - q x * v x)) =
        (∫ x in (0 : ℝ)..L, -(ω ^ 2) * v x) - ∫ x in (0 : ℝ)..L, q x * v x :=
      intervalIntegral.integral_sub
        ((hv_cont.intervalIntegrable_of_Icc (μ := volume) hL.le).const_mul (-(ω ^ 2)))
        ((hq_cont.mul hv_cont).intervalIntegrable_of_Icc (μ := volume) hL.le)
    rw [h1] at hode_int
    change (∫ x in (0 : ℝ)..L, (-(ω ^ 2) * v x - q x * v x)) = dv L at hode_int
    rw [hsub_int, intervalIntegral.integral_const_mul, ← shootingJ_def] at hode_int; linarith
  have hint_bd : ∀ g : ℝ → ℝ, ContinuousOn g (Icc 0 L) → (∀ s ∈ Icc 0 L, |g s| ≤ 2 * Q) →
      |∫ s in (0 : ℝ)..L, g s| ≤ 2 * Q * L := fun g hg hg_bd ↦ calc
    |∫ s in (0 : ℝ)..L, g s| ≤ ∫ s in (0 : ℝ)..L, |g s| := by
      simpa only [Real.norm_eq_abs] using
        intervalIntegral.norm_integral_le_integral_norm (f := g) hL.le
    _ ≤ ∫ _ in (0 : ℝ)..L, 2 * Q := intervalIntegral.integral_mono_on (μ := volume) hL.le
        (hg.intervalIntegrable_of_Icc hL.le).abs intervalIntegrable_const hg_bd
    _ = 2 * Q * L := by rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]; ring
  have hqs_bd : ∀ s ∈ Icc 0 L, |q s| ≤ Q := fun s hs ↦
    (abs_of_nonneg (hq_nn s hs)).symm ▸ hQ_bound s hs
  have hΦ'_bound := hint_bd Φ' hΦ'_cont fun s hs ↦ by
    have hcos := Real.abs_cos_le_one (ω * (L - s))
    have hqs := hqs_bd s hs; have hvs := hv_bound s hs
    dsimp [Φ']; rw [abs_mul, abs_mul, abs_neg]
    calc |Real.cos (ω * (L - s))| * |q s| * |v s| ≤ 1 * Q * 2 := by gcongr
      _ = 2 * Q := by ring
  have hqv_bound := hint_bd (fun s ↦ q s * v s) (hq_cont.mul hv_cont) fun s hs ↦ by
    have hqs := hqs_bd s hs; have hvs := hv_bound s hs
    rw [abs_mul]; linarith [mul_le_mul hqs hvs (abs_nonneg _) (by positivity)]
  have hJ1_neg : shootingJ D lam k L u_s σ₁ < 0 := by
    have := (abs_le.mp hΦ'_bound).1; have := (abs_le.mp hqv_bound).1
    have hprod : 0 < ω ^ 2 * (-shootingJ D lam k L u_s σ₁) := by linarith
    linarith [pos_of_mul_pos_right hprod (sq_nonneg ω)]
  obtain ⟨σ₀, hσ₀_oo, hJσ₀⟩ := intermediate_value_Ioo hσ₁_neg.le
    (shootingJ_continuous hD lam k hL hu_cont).continuousOn ⟨hJ1_neg, hJ0⟩
  exact ⟨σ₀, hσ₀_oo.2, hJσ₀, shootingJ_eq_zero_imp_isLinearEigenmode hD lam k hL hu_cont hJσ₀⟩

end

end Papers.arxiv_2605_29958
