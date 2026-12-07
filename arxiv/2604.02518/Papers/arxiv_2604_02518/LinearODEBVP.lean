module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Platon Promyslov, "Viscosity solutions of the integro-differential equation for the
Cramér--Lundberg model with annuity payments and investments", arXiv:2604.02518 (v2),
https://arxiv.org/abs/2604.02518. Original paper copyright (c) 2026 Platon Promyslov, licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied. See
README.md. -/

public import Papers.arxiv_2604_02518.Model

import PaperLib.Analysis.ODE.DirichletBVP
import PaperLib.Dynamics.NonautonomousDichotomy.LinearPropagator
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Local Linearized Dirichlet BVP for the Integro-Differential Equation

Existence and maximum-principle uniqueness of classical $C^2$ solutions to the local linearized
Dirichlet boundary value problem on any compact interval $[u_1, u_2] \subset (0, \infty)$ needed
in Step 3 of Theorem 5 (`\label{thm:smoothness}`):
$$\frac{\sigma^2 u^2}{2} v''(u) + (a u - c) v'(u) - \lambda v(u) = f(u), \quad
  v(u_1) = \alpha_1, \quad v(u_2) = \alpha_2.$$

## Main declarations

* `Papers.«arxiv-2604.02518».le_zero_of_ellipticODE_nonpos_endpoints`: nonpositive maximum
  principle on $[u_1, u_2]$ for linear second-order elliptic inequalities with $\lambda > 0$.
* `Papers.«arxiv-2604.02518».eq_zero_of_ellipticODE_zero_endpoints`: maximum-principle uniqueness
  for homogeneous second-order linear ODEs with nonnegative leading coefficient and $\lambda > 0$.
* `Papers.«arxiv-2604.02518».eq_zero_of_linearODE_zero_endpoints`: maximum-principle uniqueness
  for the homogeneous linearized equation on $[u_1, u_2]$.
* `Papers.«arxiv-2604.02518».eqOn_of_linearODE_eq_endpoints`: uniqueness on $[u_1, u_2]$ for
  two $C^2$ solutions sharing the same continuous forcing $f$ and endpoint values.
* `Papers.«arxiv-2604.02518».exists_contDiff_linearODE_dirichletBVP`: existence of a global
  $C^2(\mathbb{R})$ solution to the Dirichlet BVP on $[u_1, u_2] \subset (0, \infty)$ via the
  nonautonomous propagator and Duhamel variation of constants.
* `Papers.«arxiv-2604.02518».exists_contDiff_uniqueOn_linearODE_dirichletBVP`: combined
  existence and uniqueness on $[u_1, u_2]$.

## Source correspondence

* `Pro_VSandR_L_20260406_1.tex` (`\label{sec:regularity}`):
  - `\label{eq:linearized_ode}` and Step 3 of `\label{thm:smoothness}`:
    `eq_zero_of_linearODE_zero_endpoints`, `eqOn_of_linearODE_eq_endpoints`,
    `exists_contDiff_linearODE_dirichletBVP`,
    `exists_contDiff_uniqueOn_linearODE_dirichletBVP`.
-/

public section

noncomputable section

namespace Papers.arxiv_2604_02518

open Filter MeasureTheory Set Topology

/-! ### Section 1: Interior Derivative Helpers and Maximum-Principle Uniqueness -/

private lemma contDiffOn_Ioo_hasDerivAt {u : ℝ → ℝ} {a b t : ℝ}
    (hu : ContDiffOn ℝ 2 u (Ioo a b)) (ht : t ∈ Ioo a b) :
    HasDerivAt u (deriv u t) t :=
  ((hu.differentiableOn (by decide)).differentiableAt (isOpen_Ioo.mem_nhds ht)).hasDerivAt

private lemma contDiffOn_Ioo_deriv_hasDerivAt {u : ℝ → ℝ} {a b t : ℝ}
    (hu : ContDiffOn ℝ 2 u (Ioo a b)) (ht : t ∈ Ioo a b) :
    HasDerivAt (deriv u) (deriv (deriv u) t) t :=
  (((hu.deriv_of_isOpen (m := 1) isOpen_Ioo (by norm_num)).differentiableOn
    one_ne_zero).differentiableAt (isOpen_Ioo.mem_nhds ht)).hasDerivAt

private lemma contDiff_two_of_hasDerivAt {v w w' : ℝ → ℝ}
    (hv : ∀ t : ℝ, HasDerivAt v (w t) t) (hw : ∀ t : ℝ, HasDerivAt w (w' t) t)
    (hw' : Continuous w') : ContDiff ℝ 2 v := by
  have hdv : deriv v = w := funext fun t ↦ (hv t).deriv
  have hdw : deriv w = w' := funext fun t ↦ (hw t).deriv
  have hw_cd : ContDiff ℝ 1 w := contDiff_one_iff_deriv.mpr
    ⟨fun t ↦ (hw t).differentiableAt, by rwa [hdw]⟩
  rw [show (2 : WithTop ℕ∞) = (1 : ℕ) + 1 from rfl, contDiff_succ_iff_deriv]
  exact ⟨fun t ↦ (hv t).differentiableAt, fun htop ↦ by simp at htop, by rwa [hdv]⟩

/-- Maximum principle on `[u₁, u₂]` for second-order linear differential inequalities
`A(u) v''(u) + B(u) v'(u) - c₀ v(u) ≥ 0` with `A(u) ≥ 0` and `c₀ > 0`: if `v ≤ 0` at both
endpoints `u₁` and `u₂`, then `v ≤ 0` throughout `[u₁, u₂]`. -/
theorem le_zero_of_ellipticODE_nonpos_endpoints {A B : ℝ → ℝ} {c₀ u₁ u₂ : ℝ}
    (hc₀ : 0 < c₀) (hA : ∀ u ∈ Ioo u₁ u₂, 0 ≤ A u)
    {v : ℝ → ℝ} (hcont : ContinuousOn v (Icc u₁ u₂)) (hcd : ContDiffOn ℝ 2 v (Ioo u₁ u₂))
    (hv₁ : v u₁ ≤ 0) (hv₂ : v u₂ ≤ 0)
    (hode : ∀ u ∈ Ioo u₁ u₂, 0 ≤ A u * deriv (deriv v) u + B u * deriv v u - c₀ * v u) :
    ∀ u ∈ Icc u₁ u₂, v u ≤ 0 := by
  intro u hu_mem
  by_contra hpos
  push Not at hpos
  obtain ⟨t₀, ht₀_mem, ht₀_max⟩ := isCompact_Icc.exists_isMaxOn ⟨u, hu_mem⟩ hcont
  have hv_t₀ : 0 < v t₀ := lt_of_lt_of_le hpos (ht₀_max hu_mem)
  have hne₁ : t₀ ≠ u₁ := fun h ↦ by
    rw [h] at hv_t₀
    exact (not_lt_of_ge hv₁) hv_t₀
  have hne₂ : t₀ ≠ u₂ := fun h ↦ by
    rw [h] at hv_t₀
    exact (not_lt_of_ge hv₂) hv_t₀
  have ht₀_oo : t₀ ∈ Ioo u₁ u₂ :=
    ⟨lt_of_le_of_ne ht₀_mem.1 hne₁.symm, lt_of_le_of_ne ht₀_mem.2 hne₂⟩
  have hloc : IsLocalMax v t₀ := ht₀_max.isLocalMax (Icc_mem_nhds ht₀_oo.1 ht₀_oo.2)
  have hd_nhds : ∀ᶠ t in 𝓝 t₀, HasDerivAt v (deriv v t) t :=
    eventually_of_mem (isOpen_Ioo.mem_nhds ht₀_oo) fun _ ht ↦ contDiffOn_Ioo_hasDerivAt hcd ht
  obtain ⟨hd1, hd2⟩ := ODE.deriv_eq_zero_and_deriv2_nonpos_of_isLocalMax hloc hd_nhds
    (contDiffOn_Ioo_deriv_hasDerivAt hcd ht₀_oo)
  have hterm1 : A t₀ * deriv (deriv v) t₀ ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (hA t₀ ht₀_oo) hd2
  have hterm2 : B t₀ * deriv v t₀ = 0 := by rw [hd1, mul_zero]
  have hterm3 : 0 < c₀ * v t₀ := mul_pos hc₀ hv_t₀
  linarith [hode t₀ ht₀_oo]

/-- Maximum-principle uniqueness on `[u₁, u₂]` for homogeneous second-order linear ODEs
`A(u) v''(u) + B(u) v'(u) - c₀ v(u) = 0` with `A(u) ≥ 0` and `c₀ > 0`: if `v(u₁) = v(u₂) = 0`,
then `v` vanishes identically on `[u₁, u₂]`. -/
theorem eq_zero_of_ellipticODE_zero_endpoints {A B : ℝ → ℝ} {c₀ u₁ u₂ : ℝ}
    (hc₀ : 0 < c₀) (hA : ∀ u ∈ Ioo u₁ u₂, 0 ≤ A u)
    {v : ℝ → ℝ} (hcont : ContinuousOn v (Icc u₁ u₂)) (hcd : ContDiffOn ℝ 2 v (Ioo u₁ u₂))
    (hv₁ : v u₁ = 0) (hv₂ : v u₂ = 0)
    (hode : ∀ u ∈ Ioo u₁ u₂, A u * deriv (deriv v) u + B u * deriv v u - c₀ * v u = 0) :
    ∀ u ∈ Icc u₁ u₂, v u = 0 := by
  have hle : ∀ u ∈ Icc u₁ u₂, v u ≤ 0 :=
    le_zero_of_ellipticODE_nonpos_endpoints hc₀ hA hcont hcd hv₁.le hv₂.le
      fun u hu_oo ↦ (hode u hu_oo).ge
  have hge : ∀ u ∈ Icc u₁ u₂, -v u ≤ 0 := by
    refine le_zero_of_ellipticODE_nonpos_endpoints (B := B) hc₀ hA hcont.neg hcd.neg
      (by simp [hv₁]) (by simp [hv₂]) fun u hu_oo ↦ ?_
    have hderiv1 : deriv (fun x ↦ -v x) = fun x ↦ -deriv v x := funext fun _ ↦ deriv.neg
    have hderiv2 : deriv (deriv (fun x ↦ -v x)) u = -deriv (deriv v) u := by
      rw [hderiv1]
      exact deriv.neg
    rw [hderiv2, hderiv1]
    dsimp only
    linarith [hode u hu_oo]
  intro u hu_mem
  exact le_antisymm (hle u hu_mem) (neg_nonpos.mp (hge u hu_mem))

/-- Maximum principle for the homogeneous linearized equation
`(σ^2 u^2 / 2) v''(u) + (a u - c) v'(u) - λ v(u) = 0` on `[u₁, u₂]`: any `C²` solution
vanishing at both endpoints vanishes identically on `[u₁, u₂]`. -/
theorem eq_zero_of_linearODE_zero_endpoints (p : ModelParams) {u₁ u₂ : ℝ}
    {v : ℝ → ℝ} (hv : ContDiffOn ℝ 2 v (Icc u₁ u₂)) (hv₁ : v u₁ = 0) (hv₂ : v u₂ = 0)
    (hode : ∀ u ∈ Ioo u₁ u₂,
      (p.σ ^ 2 * u ^ 2 / 2) * deriv (deriv v) u + (p.a * u - p.c) * deriv v u -
        p.lam * v u = 0) :
    ∀ u ∈ Icc u₁ u₂, v u = 0 :=
  eq_zero_of_ellipticODE_zero_endpoints p.lam_pos (fun u _ ↦ by positivity)
    hv.continuousOn (hv.mono Ioo_subset_Icc_self) hv₁ hv₂ hode

/-- Uniqueness for the local inhomogeneous Dirichlet BVP on `[u₁, u₂]`: any two `C²` solutions
sharing the same right-hand side `f` on `(u₁, u₂)` and matching endpoint values at `u₁` and `u₂`
coincide on `[u₁, u₂]`. -/
theorem eqOn_of_linearODE_eq_endpoints (p : ModelParams) {u₁ u₂ : ℝ}
    {f v₁ v₂ : ℝ → ℝ} (hv₁ : ContDiffOn ℝ 2 v₁ (Icc u₁ u₂))
    (hv₂ : ContDiffOn ℝ 2 v₂ (Icc u₁ u₂)) (h1 : v₁ u₁ = v₂ u₁) (h2 : v₁ u₂ = v₂ u₂)
    (hode₁ : ∀ u ∈ Ioo u₁ u₂,
      (p.σ ^ 2 * u ^ 2 / 2) * deriv (deriv v₁) u + (p.a * u - p.c) * deriv v₁ u -
        p.lam * v₁ u = f u)
    (hode₂ : ∀ u ∈ Ioo u₁ u₂,
      (p.σ ^ 2 * u ^ 2 / 2) * deriv (deriv v₂) u + (p.a * u - p.c) * deriv v₂ u -
        p.lam * v₂ u = f u) :
    EqOn v₁ v₂ (Icc u₁ u₂) := by
  let w : ℝ → ℝ := fun u ↦ v₁ u - v₂ u
  have hw_cd : ContDiffOn ℝ 2 w (Icc u₁ u₂) := hv₁.sub hv₂
  have hv₁_oo : ContDiffOn ℝ 2 v₁ (Ioo u₁ u₂) := hv₁.mono Ioo_subset_Icc_self
  have hv₂_oo : ContDiffOn ℝ 2 v₂ (Ioo u₁ u₂) := hv₂.mono Ioo_subset_Icc_self
  have hdw_eq : ∀ u ∈ Ioo u₁ u₂, deriv w u = deriv v₁ u - deriv v₂ u := fun u hu_oo ↦
    ((contDiffOn_Ioo_hasDerivAt hv₁_oo hu_oo).sub
      (contDiffOn_Ioo_hasDerivAt hv₂_oo hu_oo)).deriv
  have hddw_eq : ∀ u ∈ Ioo u₁ u₂,
      deriv (deriv w) u = deriv (deriv v₁) u - deriv (deriv v₂) u := fun u hu_oo ↦ by
    have hev : deriv w =ᶠ[𝓝 u] fun x ↦ deriv v₁ x - deriv v₂ x :=
      eventually_of_mem (isOpen_Ioo.mem_nhds hu_oo) fun x hx ↦ hdw_eq x hx
    rw [hev.deriv_eq]
    exact ((contDiffOn_Ioo_deriv_hasDerivAt hv₁_oo hu_oo).sub
      (contDiffOn_Ioo_deriv_hasDerivAt hv₂_oo hu_oo)).deriv
  have hw_ode : ∀ u ∈ Ioo u₁ u₂,
      (p.σ ^ 2 * u ^ 2 / 2) * deriv (deriv w) u + (p.a * u - p.c) * deriv w u -
        p.lam * w u = 0 := fun u hu_oo ↦ by
    rw [hddw_eq u hu_oo, hdw_eq u hu_oo]
    dsimp only [w]
    linarith [hode₁ u hu_oo, hode₂ u hu_oo]
  have hw_zero := eq_zero_of_linearODE_zero_endpoints p hw_cd
    (sub_eq_zero.mpr h1) (sub_eq_zero.mpr h2) hw_ode
  intro u hu_mem
  exact sub_eq_zero.mp (hw_zero u hu_mem)

/-! ### Section 2: Extended Linear System and Propagator Construction -/

private def coeffAExt (p : ModelParams) (u₁ t : ℝ) : ℝ :=
  (p.σ ^ 2 / 2) * (max t u₁) ^ 2

private lemma coeffAExt_pos (p : ModelParams) {u₁ : ℝ} (hu₁ : 0 < u₁) (t : ℝ) :
    0 < coeffAExt p u₁ t := by
  have hmax : 0 < max t u₁ := lt_of_lt_of_le hu₁ (le_max_right t u₁)
  have hσ2 : 0 < p.σ ^ 2 / 2 := by
    have : 0 < p.σ ^ 2 := sq_pos_of_pos p.σ_pos
    positivity
  exact mul_pos hσ2 (sq_pos_of_pos hmax)

private lemma coeffAExt_eq_of_le (p : ModelParams) {u₁ t : ℝ} (ht : u₁ ≤ t) :
    coeffAExt p u₁ t = p.σ ^ 2 * t ^ 2 / 2 := by
  simp only [coeffAExt, max_eq_left ht]
  ring

private lemma continuous_coeffAExt (p : ModelParams) (u₁ : ℝ) :
    Continuous (coeffAExt p u₁) :=
  continuous_const.mul ((continuous_id.max continuous_const).pow 2)

private def coeffBExt (p : ModelParams) (t : ℝ) : ℝ :=
  p.a * t - p.c

private lemma continuous_coeffBExt (p : ModelParams) : Continuous (coeffBExt p) :=
  (continuous_const.mul continuous_id).sub continuous_const

private def clampIcc (u₁ u₂ t : ℝ) : ℝ :=
  max u₁ (min t u₂)

private lemma clampIcc_mem {u₁ u₂ : ℝ} (hu : u₁ ≤ u₂) (t : ℝ) :
    clampIcc u₁ u₂ t ∈ Icc u₁ u₂ :=
  ⟨le_max_left u₁ _, max_le hu (min_le_right t u₂)⟩

private lemma clampIcc_eq_of_mem {u₁ u₂ t : ℝ} (ht : t ∈ Icc u₁ u₂) :
    clampIcc u₁ u₂ t = t := by
  simp only [clampIcc, min_eq_left ht.2, max_eq_right ht.1]

private lemma continuous_clampIcc (u₁ u₂ : ℝ) : Continuous (clampIcc u₁ u₂) :=
  continuous_const.max (continuous_id.min continuous_const)

private def linearODEGen (p : ModelParams) (u₁ t : ℝ) : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  ((ContinuousLinearMap.snd ℝ ℝ ℝ).prod 0) +
    (p.lam / coeffAExt p u₁ t) •
      ((0 : (ℝ × ℝ) →L[ℝ] ℝ).prod (ContinuousLinearMap.fst ℝ ℝ ℝ)) -
    (coeffBExt p t / coeffAExt p u₁ t) •
      ((0 : (ℝ × ℝ) →L[ℝ] ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ))

private lemma linearODEGen_apply (p : ModelParams) (u₁ t : ℝ) (x : ℝ × ℝ) :
    linearODEGen p u₁ t x =
      (x.2, -(coeffBExt p t / coeffAExt p u₁ t) * x.2 + (p.lam / coeffAExt p u₁ t) * x.1) := by
  ext <;> simp [linearODEGen]
  ring

private lemma continuous_linearODEGen (p : ModelParams) {u₁ : ℝ} (hu₁ : 0 < u₁) :
    Continuous (linearODEGen p u₁) := by
  have hA_cont : Continuous (coeffAExt p u₁) := continuous_coeffAExt p u₁
  have hA_ne : ∀ t : ℝ, coeffAExt p u₁ t ≠ 0 := fun t ↦ (coeffAExt_pos p hu₁ t).ne'
  have hc₁ : Continuous (fun t : ℝ ↦ p.lam / coeffAExt p u₁ t) :=
    continuous_const.div hA_cont hA_ne
  have hc₂ : Continuous (fun t : ℝ ↦ coeffBExt p t / coeffAExt p u₁ t) :=
    (continuous_coeffBExt p).div hA_cont hA_ne
  exact (continuous_const.add (hc₁.smul continuous_const)).sub (hc₂.smul continuous_const)

private lemma fst_contDiff_two_and_ode_of_hasDerivAt (p : ModelParams) {u₁ : ℝ} (hu₁ : 0 < u₁)
    {q : ℝ → ℝ} (hq : Continuous q) {z : ℝ → ℝ × ℝ}
    (hz : ∀ t : ℝ, HasDerivAt z (linearODEGen p u₁ t (z t) + (0, q t)) t) :
    ContDiff ℝ 2 (fun t ↦ (z t).1) ∧
      (∀ t : ℝ, HasDerivAt (fun s ↦ (z s).1) (z t).2 t) ∧
      (∀ t : ℝ, coeffAExt p u₁ t * deriv (deriv (fun s ↦ (z s).1)) t +
        coeffBExt p t * deriv (fun s ↦ (z s).1) t - p.lam * (z t).1 = coeffAExt p u₁ t * q t) := by
  let v : ℝ → ℝ := fun t ↦ (z t).1
  let w : ℝ → ℝ := fun t ↦ (z t).2
  let w' : ℝ → ℝ := fun t ↦
    -(coeffBExt p t / coeffAExt p u₁ t) * w t + (p.lam / coeffAExt p u₁ t) * v t + q t
  have hv_d : ∀ t : ℝ, HasDerivAt v (w t) t := fun t ↦ by
    have h := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t (hz t)
    simpa only [Function.comp_def, ContinuousLinearMap.coe_fst', Prod.fst_add,
      linearODEGen_apply, add_zero] using h
  have hw_d : ∀ t : ℝ, HasDerivAt w (w' t) t := fun t ↦ by
    have h := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t (hz t)
    simpa only [Function.comp_def, ContinuousLinearMap.coe_snd', Prod.snd_add,
      linearODEGen_apply, w', v, w] using h
  have hv_cont : Continuous v := continuous_iff_continuousAt.mpr fun t ↦ (hv_d t).continuousAt
  have hw_cont : Continuous w := continuous_iff_continuousAt.mpr fun t ↦ (hw_d t).continuousAt
  have hA_cont : Continuous (coeffAExt p u₁) := continuous_coeffAExt p u₁
  have hA_ne : ∀ t : ℝ, coeffAExt p u₁ t ≠ 0 := fun t ↦ (coeffAExt_pos p hu₁ t).ne'
  have hw'_cont : Continuous w' :=
    ((((continuous_coeffBExt p).div hA_cont hA_ne).neg.mul hw_cont).add
      ((continuous_const.div hA_cont hA_ne).mul hv_cont)).add hq
  have hv_cd : ContDiff ℝ 2 v := contDiff_two_of_hasDerivAt hv_d hw_d hw'_cont
  refine ⟨hv_cd, hv_d, fun t ↦ ?_⟩
  have hdv : deriv v = w := funext fun s ↦ (hv_d s).deriv
  have hdw : deriv w t = w' t := (hw_d t).deriv
  rw [hdv, hdw]
  have hAt_ne : coeffAExt p u₁ t ≠ 0 := hA_ne t
  dsimp only [w', v, w]
  field_simp [hAt_ne]
  ring

private lemma pos_snd_basis_at_right (p : ModelParams) {u₁ u₂ : ℝ} (hu₁ : 0 < u₁) (hu : u₁ < u₂) :
    let M := linearODEGen p u₁
    let T := Dynamics.linearODEEvol M
    0 < (T u₂ u₁ (0, 1)).1 := by
  intro M T
  have hM_cont : Continuous M := continuous_linearODEGen p hu₁
  have hT : Dynamics.IsLinearODEEvol M T := Dynamics.isLinearODEEvol_linearODEEvol hM_cont
  let z₂ : ℝ → ℝ × ℝ := fun t ↦ T t u₁ (0, 1)
  have hz₂ : ∀ t : ℝ, HasDerivAt z₂ (M t (z₂ t) + (0, (0 : ℝ))) t := fun t ↦ by
    have h := (hT.hasDerivAt_fst t u₁).clm_apply (hasDerivAt_const t (0, 1))
    simpa only [z₂, ContinuousLinearMap.comp_apply, ← Prod.zero_eq_mk, map_zero, add_zero] using h
  obtain ⟨hv₂_cd, hv₂_d, hv₂_ode⟩ :=
    fst_contDiff_two_and_ode_of_hasDerivAt p hu₁ (q := fun _ ↦ (0 : ℝ)) continuous_const hz₂
  let v₂ : ℝ → ℝ := fun t ↦ (z₂ t).1
  have hv₂_u₁ : v₂ u₁ = 0 := by simp [v₂, z₂, hT.diag u₁]
  have hv₂_at_u₁ : HasDerivAt v₂ 1 u₁ := by
    have h := hv₂_d u₁
    simpa only [v₂, z₂, hT.diag u₁, ContinuousLinearMap.id_apply] using h
  by_contra hle
  push Not at hle
  have hode_oo : ∀ u ∈ Ioo u₁ u₂,
      (p.σ ^ 2 * u ^ 2 / 2) * deriv (deriv v₂) u + (p.a * u - p.c) * deriv v₂ u -
        p.lam * v₂ u = 0 := fun u hu_oo ↦ by
    have heq := hv₂_ode u
    rw [coeffAExt_eq_of_le p hu_oo.1.le, mul_zero] at heq
    exact heq
  have hnonpos : ∀ u ∈ Icc u₁ u₂, v₂ u ≤ 0 :=
    le_zero_of_ellipticODE_nonpos_endpoints p.lam_pos (fun u _ ↦ by positivity)
      hv₂_cd.contDiffOn.continuousOn hv₂_cd.contDiffOn (by rw [hv₂_u₁]) hle
      fun u hu_oo ↦ (hode_oo u hu_oo).ge
  have hev_slope : ∀ᶠ h in 𝓝[>] (0 : ℝ), 0 < h⁻¹ * (v₂ (u₁ + h) - v₂ u₁) := by
    simpa only [smul_eq_mul] using
      hv₂_at_u₁.tendsto_slope_zero_right.eventually (eventually_gt_nhds zero_lt_one)
  have hev_lt : ∀ᶠ h in 𝓝[>] (0 : ℝ), h < u₂ - u₁ :=
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (sub_pos.mpr hu))
  have hev_pos : ∀ᶠ h in 𝓝[>] (0 : ℝ), (0 : ℝ) < h := self_mem_nhdsWithin
  obtain ⟨h, hh_slope, hh_lt, hh_pos⟩ := (hev_slope.and (hev_lt.and hev_pos)).exists
  have hv₂_pos : 0 < v₂ (u₁ + h) := by
    have hmul := mul_pos hh_pos hh_slope
    have hcancel : h * (h⁻¹ * (v₂ (u₁ + h) - v₂ u₁)) = v₂ (u₁ + h) := by
      rw [hv₂_u₁, sub_zero, ← mul_assoc, mul_inv_cancel₀ hh_pos.ne', one_mul]
    linarith
  have hmem : u₁ + h ∈ Icc u₁ u₂ := ⟨by linarith, by linarith⟩
  linarith [hnonpos (u₁ + h) hmem]

/-! ### Section 3: Existence and Combined Existence-Uniqueness for the Local BVP -/

/-- Existence of a global `C²` solution to the local linearized Dirichlet BVP on any compact
interval `[u₁, u₂] ⊂ (0, ∞)`: given `f` continuous on `[u₁, u₂]` and boundary values `α₁, α₂`,
there exists `v : ℝ → ℝ` with `ContDiff ℝ 2 v`, `v u₁ = α₁`, `v u₂ = α₂`, and
`(σ^2 u^2 / 2) v''(u) + (a u - c) v'(u) - λ v(u) = f(u)` for all `u ∈ [u₁, u₂]`. -/
theorem exists_contDiff_linearODE_dirichletBVP (p : ModelParams) {u₁ u₂ : ℝ}
    (hu₁ : 0 < u₁) (hu : u₁ < u₂) {f : ℝ → ℝ} (hf : ContinuousOn f (Icc u₁ u₂))
    (α₁ α₂ : ℝ) :
    ∃ v : ℝ → ℝ,
      ContDiff ℝ 2 v ∧
      v u₁ = α₁ ∧
      v u₂ = α₂ ∧
      ∀ u ∈ Icc u₁ u₂,
        (p.σ ^ 2 * u ^ 2 / 2) * deriv (deriv v) u + (p.a * u - p.c) * deriv v u -
          p.lam * v u = f u := by
  let M : ℝ → (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) := linearODEGen p u₁
  have hM_cont : Continuous M := continuous_linearODEGen p hu₁
  let T : ℝ → ℝ → (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) := Dynamics.linearODEEvol M
  have hT : Dynamics.IsLinearODEEvol M T := Dynamics.isLinearODEEvol_linearODEEvol hM_cont
  let fExt : ℝ → ℝ := fun t ↦ f (clampIcc u₁ u₂ t)
  have hfExt_cont : Continuous fExt :=
    hf.comp_continuous (continuous_clampIcc u₁ u₂) fun t ↦ clampIcc_mem hu.le t
  let q : ℝ → ℝ := fun t ↦ fExt t / coeffAExt p u₁ t
  have hA_cont : Continuous (coeffAExt p u₁) := continuous_coeffAExt p u₁
  have hA_ne : ∀ t : ℝ, coeffAExt p u₁ t ≠ 0 := fun t ↦ (coeffAExt_pos p hu₁ t).ne'
  have hq_cont : Continuous q := hfExt_cont.div hA_cont hA_ne
  let g : ℝ → ℝ × ℝ := fun s ↦ T u₁ s (0, q s)
  have hTsnd_cont : Continuous (fun s : ℝ ↦ T u₁ s) :=
    continuous_iff_continuousAt.mpr fun s ↦ (hT.hasDerivAt_snd hM_cont u₁ s).continuousAt
  have hg_cont : Continuous g := hTsnd_cont.clm_apply (continuous_const.prodMk hq_cont)
  let I : ℝ → ℝ × ℝ := fun t ↦ ∫ s in u₁..t, g s
  have hI_d : ∀ t : ℝ, HasDerivAt I (g t) t := fun t ↦
    intervalIntegral.integral_hasDerivAt_right (hg_cont.intervalIntegrable u₁ t)
      (hg_cont.stronglyMeasurableAtFilter volume (𝓝 t)) hg_cont.continuousAt
  let z₁ : ℝ → ℝ × ℝ := fun t ↦ T t u₁ (1, 0)
  let z₂ : ℝ → ℝ × ℝ := fun t ↦ T t u₁ (0, 1)
  let zp : ℝ → ℝ × ℝ := fun t ↦ T t u₁ (I t)
  have hz₁_d : ∀ t : ℝ, HasDerivAt z₁ (M t (z₁ t)) t := fun t ↦ by
    have h := (hT.hasDerivAt_fst t u₁).clm_apply (hasDerivAt_const t (1, 0))
    simpa only [z₁, ContinuousLinearMap.comp_apply, map_zero, add_zero] using h
  have hz₂_d : ∀ t : ℝ, HasDerivAt z₂ (M t (z₂ t)) t := fun t ↦ by
    have h := (hT.hasDerivAt_fst t u₁).clm_apply (hasDerivAt_const t (0, 1))
    simpa only [z₂, ContinuousLinearMap.comp_apply, map_zero, add_zero] using h
  have hzp_d : ∀ t : ℝ, HasDerivAt zp (M t (zp t) + (0, q t)) t := fun t ↦ by
    have h := (hT.hasDerivAt_fst t u₁).clm_apply (hI_d t)
    have hsymm : T t u₁ (g t) = (0, q t) := hT.comp_symm_apply hM_cont t u₁ (0, q t)
    simpa only [zp, ContinuousLinearMap.comp_apply, hsymm] using h
  have hz₂_pos : 0 < (z₂ u₂).1 := pos_snd_basis_at_right p hu₁ hu
  let k : ℝ := (α₂ - α₁ * (z₁ u₂).1 - (zp u₂).1) / (z₂ u₂).1
  let z : ℝ → ℝ × ℝ := fun t ↦ α₁ • z₁ t + k • z₂ t + zp t
  have hz_d : ∀ t : ℝ, HasDerivAt z (M t (z t) + (0, q t)) t := fun t ↦ by
    have hlin := (((hz₁_d t).const_smul α₁).add ((hz₂_d t).const_smul k)).add (hzp_d t)
    refine hlin.congr_deriv ?_
    simp only [z, map_add, map_smul]
    abel
  obtain ⟨hv_cd, -, hv_ode⟩ := fst_contDiff_two_and_ode_of_hasDerivAt p hu₁ hq_cont hz_d
  let v : ℝ → ℝ := fun t ↦ (z t).1
  have hz₁_u₁ : z₁ u₁ = (1, 0) := by simp [z₁, hT.diag u₁]
  have hz₂_u₁ : z₂ u₁ = (0, 1) := by simp [z₂, hT.diag u₁]
  have hzp_u₁ : zp u₁ = (0, 0) := by
    rw [← Prod.zero_eq_mk]
    simp [zp, I, intervalIntegral.integral_same]
  have hv_u₁ : v u₁ = α₁ := by
    simp [v, z, hz₁_u₁, hz₂_u₁, hzp_u₁]
  have hv_u₂ : v u₂ = α₂ := by
    have hne : (z₂ u₂).1 ≠ 0 := hz₂_pos.ne'
    simp only [v, z, Prod.fst_add, Prod.smul_fst, smul_eq_mul, k]
    field_simp [hne]
    ring
  have hv_ode_Icc : ∀ u ∈ Icc u₁ u₂,
      (p.σ ^ 2 * u ^ 2 / 2) * deriv (deriv v) u + (p.a * u - p.c) * deriv v u -
        p.lam * v u = f u := fun u hu_mem ↦ by
    have heq := hv_ode u
    have hA_eq : coeffAExt p u₁ u = p.σ ^ 2 * u ^ 2 / 2 := coeffAExt_eq_of_le p hu_mem.1
    have hB_eq : coeffBExt p u = p.a * u - p.c := rfl
    have hq_mul : coeffAExt p u₁ u * q u = f u := by
      have hAne : coeffAExt p u₁ u ≠ 0 := hA_ne u
      dsimp only [q, fExt]
      rw [mul_div_cancel₀ _ hAne, clampIcc_eq_of_mem hu_mem]
    rw [hA_eq, hB_eq] at heq
    rw [hA_eq] at hq_mul
    exact heq.trans hq_mul
  exact ⟨v, hv_cd, hv_u₁, hv_u₂, hv_ode_Icc⟩

/-- Combined existence and maximum-principle uniqueness for the local linearized Dirichlet BVP on
`[u₁, u₂] ⊂ (0, ∞)`: there exists a global `C²` solution `v` on `ℝ` solving the Dirichlet BVP on
`[u₁, u₂]`, and any `C²` solution `w` on `[u₁, u₂]` sharing the boundary values agrees with `v`
throughout `[u₁, u₂]`. -/
theorem exists_contDiff_uniqueOn_linearODE_dirichletBVP (p : ModelParams) {u₁ u₂ : ℝ}
    (hu₁ : 0 < u₁) (hu : u₁ < u₂) {f : ℝ → ℝ} (hf : ContinuousOn f (Icc u₁ u₂))
    (α₁ α₂ : ℝ) :
    ∃ v : ℝ → ℝ,
      ContDiff ℝ 2 v ∧
      v u₁ = α₁ ∧
      v u₂ = α₂ ∧
      (∀ u ∈ Icc u₁ u₂,
        (p.σ ^ 2 * u ^ 2 / 2) * deriv (deriv v) u + (p.a * u - p.c) * deriv v u -
          p.lam * v u = f u) ∧
      (∀ w : ℝ → ℝ, ContDiffOn ℝ 2 w (Icc u₁ u₂) → w u₁ = α₁ → w u₂ = α₂ →
        (∀ u ∈ Ioo u₁ u₂,
          (p.σ ^ 2 * u ^ 2 / 2) * deriv (deriv w) u + (p.a * u - p.c) * deriv w u -
            p.lam * w u = f u) →
        EqOn w v (Icc u₁ u₂)) := by
  obtain ⟨v, hv_cd, hv₁, hv₂, hv_ode⟩ :=
    exists_contDiff_linearODE_dirichletBVP p hu₁ hu hf α₁ α₂
  refine ⟨v, hv_cd, hv₁, hv₂, hv_ode, fun w hw_cd hw₁ hw₂ hw_ode ↦ ?_⟩
  exact eqOn_of_linearODE_eq_endpoints p hw_cd hv_cd.contDiffOn (hw₁.trans hv₁.symm)
    (hw₂.trans hv₂.symm) hw_ode fun u hu_oo ↦ hv_ode u (Ioo_subset_Icc_self hu_oo)

end Papers.arxiv_2604_02518
