module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mirza Karamehmedović, Faouzi Triki,
   "Accelerated Born series for high-frequency strong scattering by weakly non-radial media",
   arXiv:2610.23428, https://arxiv.org/abs/2610.23428. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_23428.VolumePotential

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import TauCeti.Analysis.Calculus.ContDiff.ClosedInterval

/-!
# One-Dimensional Helmholtz Green Transform and Lippmann--Schwinger Equivalence

This module formalizes the one-dimensional outgoing Helmholtz Green transform `greenTransform1D`,
the Volterra splitting and continuity of `greenTransform1D`, the classical `C^2([0, L])` outgoing
Helmholtz solver theorem (`greenTransform1D_solves_helmholtz`), Green's representation identity
(`greenIdentity1D`), and the equivalence between the classical 1D outgoing boundary value problem
(`SolvesScatteringPDE1D`) and the Lippmann--Schwinger integral equation (`LippmannSchwinger1D`) in
`arXiv:2610.23428`.

## Main declarations

- `LippmannSchwinger1D`, `lippmannSchwinger1D_def`: the 1D Lippmann--Schwinger integral equation
  `(I - k^2 V_q(k)) u = V_1(k) f` in `L^2(0, L)`.
- `greenTransform1D`, `greenTransform1D_def`, `greenTransform1D_eq_split`: pointwise outgoing 1D
  Green transform `G_k[g](x) = ∫_0^L Φ_k^{(1)}(x - y) g(y) dy` and its Volterra splitting.
- `continuousOn_greenTransform1D_of_intervalIntegrable`: continuity of `G_k[g]` on `[0, L]` for
  any interval-integrable `g`.
- `greenTransform1D_solves_helmholtz`: `C^2([0, L])` regularity, ODE `w'' + k^2 w = -g`, and
  outgoing impedance boundary conditions `-w'(0) = i k w(0)` and `w'(L) = i k w(L)`.
- `greenIdentity1D`: representation formula `u(x) = -G_k[u'' + k^2 u](x)` on `[0, L]`.
- `eqOn_Icc_of_ae_measure1D`, `volumePotential1D_ae_eq_greenTransform1D`: almost-everywhere to
  everywhere identification on `[0, L]` and `L^2` volume-potential bridge.
- `helmholtzFundSol1D_sub_of_le`, `helmholtzFundSol1D_sub_of_ge`, `continuous_cexp_ik`,
  `hasDerivAt_cexp_mul_real`: kernel factorizations and complex exponential continuity/derivatives.
- `solvesScatteringPDE1D_iff_lippmannSchwinger1D`: equivalence between `SolvesScatteringPDE1D` and
  `LippmannSchwinger1D`.

## Source correspondence

- `main.tex`:
  - Section 1 (`lines 53--61`, `97--107`): 1D outgoing boundary value problem Eq. (1),
    Lippmann--Schwinger integral equation Eq. (4), and equivalence via the outgoing 1D
    fundamental solution `\Phi_k^{(1)}`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ContDiff ENNReal Interval

namespace Papers.arxiv_2610_23428

/-! ### Section 1: 1D Lippmann--Schwinger Equation and Green Transform Equivalence -/

/-- The one-dimensional Lippmann--Schwinger integral equation
`(I - k^2 V_q(k)) u = V_1(k) f` in `L^2(0, L)`. -/
def LippmannSchwinger1D (k L : ℝ) (hk : 0 < k) (hL : 0 < L)
    (q : ℝ → ℝ) (hq : MemLp q ⊤ (measure1D L))
    (f : ℝ → ℂ) (hf : MemLp f 2 (measure1D L))
    (u : Lp ℂ 2 (measure1D L)) : Prop :=
  (ContinuousLinearMap.id ℂ (Lp ℂ 2 (measure1D L)) -
      (k : ℂ) ^ 2 • volumePotential1D k L hk hL (fun x ↦ (q x : ℂ)) hq.ofReal) u =
    volumePotential1D k L hk hL (fun _ ↦ 1) (memLp_top_const 1) (hf.toLp f)

/-- Unfolding identity for `LippmannSchwinger1D`. -/
theorem lippmannSchwinger1D_def (k L : ℝ) (hk : 0 < k) (hL : 0 < L)
    (q : ℝ → ℝ) (hq : MemLp q ⊤ (measure1D L))
    (f : ℝ → ℂ) (hf : MemLp f 2 (measure1D L))
    (u : Lp ℂ 2 (measure1D L)) :
    LippmannSchwinger1D k L hk hL q hq f hf u ↔
      (ContinuousLinearMap.id ℂ (Lp ℂ 2 (measure1D L)) -
          (k : ℂ) ^ 2 • volumePotential1D k L hk hL (fun x ↦ (q x : ℂ)) hq.ofReal) u =
        volumePotential1D k L hk hL (fun _ ↦ 1) (memLp_top_const 1) (hf.toLp f) := by
  rw [LippmannSchwinger1D]

/-- Pointwise one-dimensional outgoing Helmholtz Green transform
`G_k[g](x) = ∫_0^L Φ_k^{(1)}(x - y) g(y) dy`. -/
def greenTransform1D (k L : ℝ) (g : ℝ → ℂ) (x : ℝ) : ℂ :=
  ∫ y in (0 : ℝ)..L, helmholtzFundSol1D k (x - y) * g y

/-- Unfolding identity for `greenTransform1D`. -/
theorem greenTransform1D_def (k L : ℝ) (g : ℝ → ℂ) (x : ℝ) :
    greenTransform1D k L g x = ∫ y in (0 : ℝ)..L, helmholtzFundSol1D k (x - y) * g y := by
  rw [greenTransform1D]

/-- Factoring `helmholtzFundSol1D k (x - y)` for `y ≤ x`. -/
theorem helmholtzFundSol1D_sub_of_le {k x y : ℝ} (hyx : y ≤ x) :
    helmholtzFundSol1D k (x - y) =
      (Complex.I / (2 * (k : ℂ))) *
        (Complex.exp (Complex.I * (k : ℂ) * (x : ℂ)) *
          Complex.exp (-Complex.I * (k : ℂ) * (y : ℂ))) := by
  rw [helmholtzFundSol1D_def, abs_of_nonneg (sub_nonneg.mpr hyx), Complex.ofReal_sub,
    ← Complex.exp_add]
  congr 2; ring

/-- Factoring `helmholtzFundSol1D k (x - y)` for `x ≤ y`. -/
theorem helmholtzFundSol1D_sub_of_ge {k x y : ℝ} (hxy : x ≤ y) :
    helmholtzFundSol1D k (x - y) =
      (Complex.I / (2 * (k : ℂ))) *
        (Complex.exp (-Complex.I * (k : ℂ) * (x : ℂ)) *
          Complex.exp (Complex.I * (k : ℂ) * (y : ℂ))) := by
  rw [helmholtzFundSol1D_def, abs_of_nonpos (sub_nonpos.mpr hxy), Complex.ofReal_neg,
    Complex.ofReal_sub, ← Complex.exp_add]
  congr 2; ring

/-- Continuity of `y ↦ exp(c * y)` on `ℝ`. -/
theorem continuous_cexp_ik (c : ℂ) :
    Continuous (fun y : ℝ ↦ Complex.exp (c * (y : ℂ))) :=
  Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)

/-- Derivative of `t ↦ exp(c * t)` on `ℝ`. -/
theorem hasDerivAt_cexp_mul_real (c : ℂ) (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Complex.exp (c * (t : ℂ))) (c * Complex.exp (c * (x : ℂ))) x := by
  have hd : HasDerivAt (fun t : ℝ ↦ c * (t : ℂ)) c x := by
    simpa [mul_one] using (Complex.ofRealCLM.hasDerivAt (x := x)).const_mul c
  simpa [mul_comm] using hd.cexp

/-- Second derivative along an interior interval from a continuous jet of order 2. -/
lemma deriv_deriv_eq_jet_two {L : ℝ} {u : ℝ → ℂ} {J : ℕ → ℝ → ℂ}
    (hzero : Set.EqOn (J 0) u (Set.Icc 0 L))
    (hjet_deriv : ∀ m < 2, ∀ x ∈ Set.Ioo 0 L, HasDerivAt (J m) (J (m + 1) x) x) :
    ∀ y ∈ Set.Ioo 0 L, deriv (deriv u) y = J 2 y := by
  intro y hy
  have hdu : ∀ z ∈ Set.Ioo 0 L, deriv u z = J 1 z := fun z hz ↦
    ((hjet_deriv 0 (by norm_num) z hz).congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem (Icc_mem_nhds hz.1 hz.2) hzero.symm)).deriv
  exact ((hjet_deriv 1 (by norm_num) y hy).congr_of_eventuallyEq
    (Filter.eventuallyEq_of_mem (Ioo_mem_nhds hy.1 hy.2) hdu)).deriv

/-- Piece-by-piece decomposition of `greenTransform1D k L g x` for `x ∈ [0, L]` into left and
right Volterra integrals on `[0, x]` and `[x, L]`. -/
theorem greenTransform1D_eq_split {k L : ℝ} (hL : 0 < L) {g : ℝ → ℂ}
    (hg : IntervalIntegrable g volume 0 L) {x : ℝ} (hx : x ∈ Set.Icc 0 L) :
    greenTransform1D k L g x =
      (Complex.I / (2 * (k : ℂ))) *
        (Complex.exp (Complex.I * (k : ℂ) * (x : ℂ)) *
            (∫ y in (0 : ℝ)..x, Complex.exp (-Complex.I * (k : ℂ) * (y : ℂ)) * g y) +
          Complex.exp (-Complex.I * (k : ℂ) * (x : ℂ)) *
            (∫ y in x..L, Complex.exp (Complex.I * (k : ℂ) * (y : ℂ)) * g y)) := by
  rw [greenTransform1D_def]
  have hx_u : x ∈ [[(0 : ℝ), L]] := Set.uIcc_of_le hL.le ▸ hx
  have hcont_k : Continuous (fun y : ℝ ↦ helmholtzFundSol1D k (x - y)) := by
    have hfun : (fun y : ℝ ↦ helmholtzFundSol1D k (x - y)) = fun y : ℝ ↦
        (Complex.I / (2 * (k : ℂ))) *
          Complex.exp (Complex.I * (k : ℂ) * Complex.ofReal |x - y|) :=
      funext fun y ↦ helmholtzFundSol1D_def k (x - y)
    rw [hfun]
    exact continuous_const.mul (Complex.continuous_exp.comp
      (continuous_const.mul (Complex.continuous_ofReal.comp
        (continuous_abs.comp (continuous_const.sub continuous_id)))))
  have hint_all :
      IntervalIntegrable (fun y : ℝ ↦ helmholtzFundSol1D k (x - y) * g y) volume 0 L :=
    hg.continuousOn_mul hcont_k.continuousOn
  have hsplit : (∫ y in (0 : ℝ)..L, helmholtzFundSol1D k (x - y) * g y) =
      (∫ y in (0 : ℝ)..x, helmholtzFundSol1D k (x - y) * g y) +
        (∫ y in x..L, helmholtzFundSol1D k (x - y) * g y) :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hint_all.mono_set (Set.uIcc_subset_uIcc_left hx_u))
      (hint_all.mono_set (Set.uIcc_subset_uIcc_right hx_u))).symm
  have hleft : (∫ y in (0 : ℝ)..x, helmholtzFundSol1D k (x - y) * g y) =
      (Complex.I / (2 * (k : ℂ))) * Complex.exp (Complex.I * (k : ℂ) * (x : ℂ)) *
        (∫ y in (0 : ℝ)..x, Complex.exp (-Complex.I * (k : ℂ) * (y : ℂ)) * g y) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun y hy ↦ ?_
    rw [Set.uIcc_of_le hx.1] at hy
    rw [helmholtzFundSol1D_sub_of_le hy.2]
    ring
  have hright : (∫ y in x..L, helmholtzFundSol1D k (x - y) * g y) =
      (Complex.I / (2 * (k : ℂ))) * Complex.exp (-Complex.I * (k : ℂ) * (x : ℂ)) *
        (∫ y in x..L, Complex.exp (Complex.I * (k : ℂ) * (y : ℂ)) * g y) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun y hy ↦ ?_
    rw [Set.uIcc_of_le hx.2] at hy
    rw [helmholtzFundSol1D_sub_of_ge hy.1]
    ring
  rw [hsplit, hleft, hright]; ring

private theorem integrableOn_uIcc_of_intervalIntegrable {L : ℝ} (hL : 0 < L) {f : ℝ → ℂ}
    (hf : IntervalIntegrable f volume 0 L) : IntegrableOn f [[(0 : ℝ), L]] volume := by
  rw [Set.uIcc_of_le hL.le]
  exact hf.1.congr_set_ae Ioc_ae_eq_Icc.symm

/-- Continuity of `greenTransform1D k L g` on `[0, L]` for any interval-integrable `g`. -/
theorem continuousOn_greenTransform1D_of_intervalIntegrable {k L : ℝ} (hL : 0 < L) {g : ℝ → ℂ}
    (hg : IntervalIntegrable g volume 0 L) :
    ContinuousOn (greenTransform1D k L g) (Set.Icc 0 L) := by
  let I₁ : ℝ → ℂ := fun x ↦
    ∫ y in (0 : ℝ)..x, Complex.exp (-Complex.I * (k : ℂ) * (y : ℂ)) * g y
  let I₂ : ℝ → ℂ := fun x ↦
    ∫ y in x..L, Complex.exp (Complex.I * (k : ℂ) * (y : ℂ)) * g y
  have h1 : IntervalIntegrable
      (fun y : ℝ ↦ Complex.exp (-Complex.I * (k : ℂ) * (y : ℂ)) * g y) volume 0 L :=
    hg.continuousOn_mul (continuous_cexp_ik _).continuousOn
  have h2 : IntervalIntegrable
      (fun y : ℝ ↦ Complex.exp (Complex.I * (k : ℂ) * (y : ℂ)) * g y) volume 0 L :=
    hg.continuousOn_mul (continuous_cexp_ik _).continuousOn
  have hI₁ : ContinuousOn I₁ (Set.Icc 0 L) :=
    Set.uIcc_of_le hL.le ▸ intervalIntegral.continuousOn_primitive_interval
      (integrableOn_uIcc_of_intervalIntegrable hL h1)
  have hI₂ : ContinuousOn I₂ (Set.Icc 0 L) := by
    have hprim : ContinuousOn (fun x ↦
        ∫ y in (0 : ℝ)..x, Complex.exp (Complex.I * (k : ℂ) * (y : ℂ)) * g y) (Set.Icc 0 L) :=
      Set.uIcc_of_le hL.le ▸
        intervalIntegral.continuousOn_primitive_interval
          (integrableOn_uIcc_of_intervalIntegrable hL h2)
    have heq : EqOn I₂ (fun x ↦
        (∫ y in (0 : ℝ)..L, Complex.exp (Complex.I * (k : ℂ) * (y : ℂ)) * g y) -
          ∫ y in (0 : ℝ)..x, Complex.exp (Complex.I * (k : ℂ) * (y : ℂ)) * g y) (Set.Icc 0 L) := by
      intro x hx
      have hx_u : x ∈ [[(0 : ℝ), L]] := Set.uIcc_of_le hL.le ▸ hx
      dsimp only [I₂]
      have hsub := intervalIntegral.integral_add_adjacent_intervals
        (h2.mono_set (Set.uIcc_subset_uIcc_left hx_u))
        (h2.mono_set (Set.uIcc_subset_uIcc_right hx_u))
      exact eq_sub_of_add_eq' hsub
    exact (continuousOn_const.sub hprim).congr heq
  have hW : ContinuousOn (fun x : ℝ ↦
      (Complex.I / (2 * (k : ℂ))) *
        (Complex.exp (Complex.I * (k : ℂ) * (x : ℂ)) * I₁ x +
          Complex.exp (-Complex.I * (k : ℂ) * (x : ℂ)) * I₂ x)) (Set.Icc 0 L) :=
    continuousOn_const.mul
      (((continuous_cexp_ik _).continuousOn.mul hI₁).add
        ((continuous_cexp_ik _).continuousOn.mul hI₂))
  exact hW.congr fun x hx ↦ greenTransform1D_eq_split hL hg hx

/-- Classical 1D outgoing Green-function solver theorem: for `0 < k`, `0 < L`, and continuous `g`
on `[0, L]`, `w := greenTransform1D k L g` belongs to `C^2([0, L])` and solves
`w'' + k^2 w = -g` on `(0, L)` with `-w'(0) = i k w(0)` and `w'(L) = i k w(L)`. -/
theorem greenTransform1D_solves_helmholtz {k L : ℝ} (hk : 0 < k) (hL : 0 < L)
    {g : ℝ → ℂ} (hg : ContinuousOn g (Set.Icc 0 L)) :
    let w := greenTransform1D k L g
    ContDiffOn ℝ 2 w (Set.Icc 0 L) ∧
      (∀ x ∈ Set.Ioo 0 L, deriv (deriv w) x + (k : ℂ) ^ 2 * w x = -g x) ∧
      -derivWithin w (Set.Icc 0 L) 0 = Complex.I * (k : ℂ) * w 0 ∧
      derivWithin w (Set.Icc 0 L) L = Complex.I * (k : ℂ) * w L := by
  intro w
  have hk_ne : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk.ne'
  have hg_int : IntervalIntegrable g volume 0 L := hg.intervalIntegrable_of_Icc hL.le
  let f₁ : ℝ → ℂ := fun y ↦ Complex.exp (-Complex.I * (k : ℂ) * (y : ℂ)) * g y
  let f₂ : ℝ → ℂ := fun y ↦ Complex.exp (Complex.I * (k : ℂ) * (y : ℂ)) * g y
  have hf₁_cont : ContinuousOn f₁ (Set.Icc 0 L) :=
    (continuous_cexp_ik _).continuousOn.mul hg
  have hf₂_cont : ContinuousOn f₂ (Set.Icc 0 L) :=
    (continuous_cexp_ik _).continuousOn.mul hg
  have hf₁_int : IntervalIntegrable f₁ volume 0 L := hf₁_cont.intervalIntegrable_of_Icc hL.le
  have hf₂_int : IntervalIntegrable f₂ volume 0 L := hf₂_cont.intervalIntegrable_of_Icc hL.le
  let I₁ : ℝ → ℂ := fun x ↦ ∫ y in (0 : ℝ)..x, f₁ y
  let I₂ : ℝ → ℂ := fun x ↦ ∫ y in x..L, f₂ y
  have hI₁_cont : ContinuousOn I₁ (Set.Icc 0 L) :=
    Set.uIcc_of_le hL.le ▸
      intervalIntegral.continuousOn_primitive_interval
        (integrableOn_uIcc_of_intervalIntegrable hL hf₁_int)
  have hI₂_cont : ContinuousOn I₂ (Set.Icc 0 L) := by
    have hprim : ContinuousOn (fun x ↦ ∫ y in (0 : ℝ)..x, f₂ y) (Set.Icc 0 L) :=
      Set.uIcc_of_le hL.le ▸
        intervalIntegral.continuousOn_primitive_interval
          (integrableOn_uIcc_of_intervalIntegrable hL hf₂_int)
    have hsub_cont : ContinuousOn
        (fun x ↦ (∫ y in (0 : ℝ)..L, f₂ y) - ∫ y in (0 : ℝ)..x, f₂ y) (Set.Icc 0 L) :=
      continuousOn_const.sub hprim
    refine hsub_cont.congr fun x hx ↦ ?_
    have hx_u : x ∈ [[(0 : ℝ), L]] := Set.uIcc_of_le hL.le ▸ hx
    exact eq_sub_of_add_eq' (intervalIntegral.integral_add_adjacent_intervals
      (hf₂_int.mono_set (Set.uIcc_subset_uIcc_left hx_u))
      (hf₂_int.mono_set (Set.uIcc_subset_uIcc_right hx_u)))
  let W₀ : ℝ → ℂ := fun x ↦
    (Complex.I / (2 * (k : ℂ))) *
      (Complex.exp (Complex.I * (k : ℂ) * (x : ℂ)) * I₁ x +
        Complex.exp (-Complex.I * (k : ℂ) * (x : ℂ)) * I₂ x)
  let W₁ : ℝ → ℂ := fun x ↦
    -(1 / 2 : ℂ) *
      (Complex.exp (Complex.I * (k : ℂ) * (x : ℂ)) * I₁ x -
        Complex.exp (-Complex.I * (k : ℂ) * (x : ℂ)) * I₂ x)
  let W₂ : ℝ → ℂ := fun x ↦ -(k : ℂ) ^ 2 * W₀ x - g x
  have hW₀_eq : EqOn W₀ w (Set.Icc 0 L) :=
    fun x hx ↦ (greenTransform1D_eq_split hL hg_int hx).symm
  have hW₀_cont : ContinuousOn W₀ (Set.Icc 0 L) :=
    continuousOn_const.mul
      (((continuous_cexp_ik _).continuousOn.mul hI₁_cont).add
        ((continuous_cexp_ik _).continuousOn.mul hI₂_cont))
  have hW₁_cont : ContinuousOn W₁ (Set.Icc 0 L) :=
    continuousOn_const.mul
      (((continuous_cexp_ik _).continuousOn.mul hI₁_cont).sub
        ((continuous_cexp_ik _).continuousOn.mul hI₂_cont))
  have hW₂_cont : ContinuousOn W₂ (Set.Icc 0 L) :=
    (continuousOn_const.mul hW₀_cont).sub hg
  have hI₁_deriv : ∀ x ∈ Set.Ioo 0 L, HasDerivAt I₁ (f₁ x) x := by
    intro x hx
    have hx_u : x ∈ [[(0 : ℝ), L]] := Set.uIcc_of_le hL.le ▸ Set.Ioo_subset_Icc_self hx
    exact intervalIntegral.integral_hasDerivAt_right
      (hf₁_int.mono_set (Set.uIcc_subset_uIcc_left hx_u))
      ((hf₁_cont.mono Set.Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo x hx)
      (hf₁_cont.continuousAt (Icc_mem_nhds hx.1 hx.2))
  have hI₂_deriv : ∀ x ∈ Set.Ioo 0 L, HasDerivAt I₂ (-f₂ x) x := by
    intro x hx
    have hx_u : x ∈ [[(0 : ℝ), L]] := Set.uIcc_of_le hL.le ▸ Set.Ioo_subset_Icc_self hx
    exact intervalIntegral.integral_hasDerivAt_left
      (hf₂_int.mono_set (Set.uIcc_subset_uIcc_right hx_u))
      ((hf₂_cont.mono Set.Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo x hx)
      (hf₂_cont.continuousAt (Icc_mem_nhds hx.1 hx.2))
  have hW₀_deriv : ∀ x ∈ Set.Ioo 0 L, HasDerivAt W₀ (W₁ x) x := by
    intro x hx
    have hd1 := (hasDerivAt_cexp_mul_real (Complex.I * (k : ℂ)) x).mul (hI₁_deriv x hx)
    have hd2 := (hasDerivAt_cexp_mul_real (-Complex.I * (k : ℂ)) x).mul (hI₂_deriv x hx)
    have hsum := (hd1.add hd2).const_mul (Complex.I / (2 * (k : ℂ)))
    convert hsum using 1
    dsimp only [W₁, f₁, f₂]
    have hcancel1 : Complex.exp (Complex.I * (k : ℂ) * (x : ℂ)) *
        Complex.exp (-Complex.I * (k : ℂ) * (x : ℂ)) = 1 := by
      rw [← Complex.exp_add]; convert Complex.exp_zero using 2; ring
    have hcancel2 : Complex.exp (-Complex.I * (k : ℂ) * (x : ℂ)) *
        Complex.exp (Complex.I * (k : ℂ) * (x : ℂ)) = 1 := by
      rw [← Complex.exp_add]; convert Complex.exp_zero using 2; ring
    have h1 : Complex.exp (Complex.I * (k : ℂ) * (x : ℂ)) *
        (Complex.exp (-Complex.I * (k : ℂ) * (x : ℂ)) * g x) = g x := by
      rw [← mul_assoc, hcancel1, one_mul]
    have h2 : Complex.exp (-Complex.I * (k : ℂ) * (x : ℂ)) *
        -(Complex.exp (Complex.I * (k : ℂ) * (x : ℂ)) * g x) = -g x := by
      rw [mul_neg, ← mul_assoc, hcancel2, one_mul]
    rw [h1, h2]
    field_simp [hk_ne]
    ring_nf
    rw [Complex.I_sq]
    ring
  have hW₁_deriv : ∀ x ∈ Set.Ioo 0 L, HasDerivAt W₁ (W₂ x) x := by
    intro x hx
    have hd1 := (hasDerivAt_cexp_mul_real (Complex.I * (k : ℂ)) x).mul (hI₁_deriv x hx)
    have hd2 := (hasDerivAt_cexp_mul_real (-Complex.I * (k : ℂ)) x).mul (hI₂_deriv x hx)
    have hsub := (hd1.sub hd2).const_mul (-(1 / 2 : ℂ))
    convert hsub using 1
    dsimp only [W₂, W₀, f₁, f₂]
    have hcancel1 : Complex.exp (Complex.I * (k : ℂ) * (x : ℂ)) *
        Complex.exp (-Complex.I * (k : ℂ) * (x : ℂ)) = 1 := by
      rw [← Complex.exp_add]; convert Complex.exp_zero using 2; ring
    have hcancel2 : Complex.exp (-Complex.I * (k : ℂ) * (x : ℂ)) *
        Complex.exp (Complex.I * (k : ℂ) * (x : ℂ)) = 1 := by
      rw [← Complex.exp_add]; convert Complex.exp_zero using 2; ring
    have h1 : Complex.exp (Complex.I * (k : ℂ) * (x : ℂ)) *
        (Complex.exp (-Complex.I * (k : ℂ) * (x : ℂ)) * g x) = g x := by
      rw [← mul_assoc, hcancel1, one_mul]
    have h2 : Complex.exp (-Complex.I * (k : ℂ) * (x : ℂ)) *
        -(Complex.exp (Complex.I * (k : ℂ) * (x : ℂ)) * g x) = -g x := by
      rw [mul_neg, ← mul_assoc, hcancel2, one_mul]
    rw [h1, h2]
    field_simp [hk_ne]
    ring
  let J : ℕ → ℝ → ℂ := fun j ↦ match j with
    | 0 => W₀
    | 1 => W₁
    | _ => W₂
  have hjet_cont : ∀ j ≤ 2, ContinuousOn (J j) (Set.Icc 0 L) := by
    intro j hj
    rcases j with _ | _ | _
    · exact hW₀_cont
    · exact hW₁_cont
    · exact hW₂_cont
  have hjet_deriv : ∀ j < 2, ∀ x ∈ Set.Ioo 0 L, HasDerivAt (J j) (J (j + 1) x) x := by
    intro j hj x hx
    rcases j with _ | _ | _
    · exact hW₀_deriv x hx
    · exact hW₁_deriv x hx
    · omega
  have hw_contDiff : ContDiffOn ℝ 2 w (Set.Icc 0 L) :=
    TauCeti.contDiffOn_Icc_of_continuous_jet hW₀_eq hjet_cont hjet_deriv
  have hw_derivWithin : ∀ x ∈ Set.Icc 0 L, derivWithin w (Set.Icc 0 L) x = W₁ x := by
    intro x hx
    have hdw₀ : HasDerivWithinAt W₀ (W₁ x) (Set.Icc 0 L) x :=
      TauCeti.hasDerivWithinAt_Icc_of_continuousOn hW₀_cont hW₁_cont hW₀_deriv hx
    have hdw : HasDerivWithinAt w (W₁ x) (Set.Icc 0 L) x :=
      hdw₀.congr hW₀_eq.symm (hW₀_eq hx).symm
    exact hdw.derivWithin (uniqueDiffOn_Icc hL x hx)
  have hw_ode : ∀ x ∈ Set.Ioo 0 L, deriv (deriv w) x + (k : ℂ) ^ 2 * w x = -g x := by
    intro x hx
    have hderiv_eq : ∀ y ∈ Set.Ioo 0 L, deriv w y = W₁ y := by
      intro y hy
      have hy_nhds : Set.Icc 0 L ∈ 𝓝 y := Icc_mem_nhds hy.1 hy.2
      exact ((hW₀_deriv y hy).congr_of_eventuallyEq
        (Filter.eventuallyEq_of_mem hy_nhds fun z hz ↦ (hW₀_eq hz).symm)).deriv
    have hderiv_nhds : deriv w =ᶠ[𝓝 x] W₁ :=
      Filter.eventuallyEq_of_mem (Ioo_mem_nhds hx.1 hx.2) hderiv_eq
    have hd2_at : HasDerivAt (deriv w) (W₂ x) x :=
      (hW₁_deriv x hx).congr_of_eventuallyEq hderiv_nhds
    rw [hd2_at.deriv, ← hW₀_eq (Set.Ioo_subset_Icc_self hx)]
    dsimp only [W₂]; ring
  have hw_bc0 : -derivWithin w (Set.Icc 0 L) 0 = Complex.I * (k : ℂ) * w 0 := by
    rw [hw_derivWithin 0 (left_mem_Icc.mpr hL.le), ← hW₀_eq (left_mem_Icc.mpr hL.le)]
    have hI₁0 : I₁ 0 = 0 := intervalIntegral.integral_same
    dsimp only [W₁, W₀]
    rw [hI₁0]
    field_simp [hk_ne]
    rw [Complex.I_sq]; ring
  have hw_bcL : derivWithin w (Set.Icc 0 L) L = Complex.I * (k : ℂ) * w L := by
    rw [hw_derivWithin L (right_mem_Icc.mpr hL.le), ← hW₀_eq (right_mem_Icc.mpr hL.le)]
    have hI₂L : I₂ L = 0 := intervalIntegral.integral_same
    dsimp only [W₁, W₀]
    rw [hI₂L]
    field_simp [hk_ne]
    rw [Complex.I_sq]; ring
  exact ⟨hw_contDiff, hw_ode, hw_bc0, hw_bcL⟩

private theorem deriv_cexp_shift_left (k x y : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Complex.exp (Complex.I * (k : ℂ) * ((x : ℂ) - (t : ℂ))))
      (-Complex.I * (k : ℂ) * Complex.exp (Complex.I * (k : ℂ) * ((x : ℂ) - (y : ℂ)))) y := by
  have hd : HasDerivAt (fun t : ℝ ↦ Complex.I * (k : ℂ) * ((x : ℂ) - (t : ℂ)))
      (-Complex.I * (k : ℂ)) y := by
    have hsub : HasDerivAt (fun t : ℝ ↦ (x : ℂ) - (t : ℂ)) (-1 : ℂ) y := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := y)).const_sub (x : ℂ)
    convert hsub.const_mul (Complex.I * (k : ℂ)) using 1; ring
  simpa [mul_comm] using hd.cexp

private theorem deriv_cexp_shift_right (k x y : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Complex.exp (Complex.I * (k : ℂ) * ((t : ℂ) - (x : ℂ))))
      (Complex.I * (k : ℂ) * Complex.exp (Complex.I * (k : ℂ) * ((y : ℂ) - (x : ℂ)))) y := by
  have hd : HasDerivAt (fun t : ℝ ↦ Complex.I * (k : ℂ) * ((t : ℂ) - (x : ℂ)))
      (Complex.I * (k : ℂ)) y := by
    have hsub : HasDerivAt (fun t : ℝ ↦ (t : ℂ) - (x : ℂ)) (1 : ℂ) y := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := y)).sub_const (x : ℂ)
    convert hsub.const_mul (Complex.I * (k : ℂ)) using 1; ring
  simpa [mul_comm] using hd.cexp

/-- Representation formula (Green's identity) in 1D: any `u ∈ C^2([0, L])` satisfying the outgoing
impedance boundary conditions `-u'(0) = i k u(0)` and `u'(L) = i k u(L)` is recovered on `[0, L]`
as `u(x) = -G_k[u'' + k^2 u](x)`. -/
theorem greenIdentity1D {k L : ℝ} (hk : 0 < k) (hL : 0 < L) {u : ℝ → ℂ}
    (hu : ContDiffOn ℝ 2 u (Set.Icc 0 L))
    (hbc0 : -derivWithin u (Set.Icc 0 L) 0 = Complex.I * (k : ℂ) * u 0)
    (hbcL : derivWithin u (Set.Icc 0 L) L = Complex.I * (k : ℂ) * u L) :
    ∀ x ∈ Set.Icc 0 L,
      u x = -greenTransform1D k L (fun y ↦ deriv (deriv u) y + (k : ℂ) ^ 2 * u y) x := by
  have hk_ne : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk.ne'
  obtain ⟨J, hzero, hjet_cont, hjet_deriv⟩ :=
    TauCeti.contDiffOn_Icc_iff_exists_continuous_jet.mp hu
  have hJ0_within : ∀ x ∈ Set.Icc 0 L, HasDerivWithinAt (J 0) (J 1 x) (Set.Icc 0 L) x :=
    fun x hx ↦ TauCeti.hasDerivWithinAt_Icc_of_continuousOn
      (hjet_cont 0 (by norm_num)) (hjet_cont 1 (by norm_num)) (hjet_deriv 0 (by norm_num)) hx
  have hJ1_within : ∀ x ∈ Set.Icc 0 L, HasDerivWithinAt (J 1) (J 2 x) (Set.Icc 0 L) x :=
    fun x hx ↦ TauCeti.hasDerivWithinAt_Icc_of_continuousOn
      (hjet_cont 1 (by norm_num)) (hjet_cont 2 (by norm_num))
      (hjet_deriv 1 (by norm_num)) hx
  have hu_dw : ∀ x ∈ Set.Icc 0 L, derivWithin u (Set.Icc 0 L) x = J 1 x := by
    intro x hx
    exact ((hJ0_within x hx).congr hzero.symm (hzero hx).symm).derivWithin
      (uniqueDiffOn_Icc hL x hx)
  have hu0_eq : u 0 = J 0 0 := (hzero (left_mem_Icc.mpr hL.le)).symm
  have huL_eq : u L = J 0 L := (hzero (right_mem_Icc.mpr hL.le)).symm
  have hJ1_0 : J 1 0 = -Complex.I * (k : ℂ) * J 0 0 := by
    rw [← hu_dw 0 (left_mem_Icc.mpr hL.le), ← hu0_eq]
    calc derivWithin u (Set.Icc 0 L) 0 = -(-derivWithin u (Set.Icc 0 L) 0) := by ring
      _ = -(Complex.I * (k : ℂ) * u 0) := by rw [hbc0]
      _ = -Complex.I * (k : ℂ) * u 0 := by ring
  have hJ1_L : J 1 L = Complex.I * (k : ℂ) * J 0 L := by
    rw [← hu_dw L (right_mem_Icc.mpr hL.le), ← huL_eq, hbcL]
  have hd2_eq := deriv_deriv_eq_jet_two hzero hjet_deriv
  intro x hx
  let c : ℂ := Complex.I / (2 * (k : ℂ))
  let Φ_L : ℝ → ℂ := fun y ↦ c * Complex.exp (Complex.I * (k : ℂ) * ((x : ℂ) - (y : ℂ)))
  let Φ_R : ℝ → ℂ := fun y ↦ c * Complex.exp (Complex.I * (k : ℂ) * ((y : ℂ) - (x : ℂ)))
  have hΦ_L_deriv : ∀ y : ℝ, HasDerivAt Φ_L (-Complex.I * (k : ℂ) * Φ_L y) y := by
    intro y
    convert (deriv_cexp_shift_left k x y).const_mul c using 1
    dsimp only [Φ_L]; ring
  have hΦ_R_deriv : ∀ y : ℝ, HasDerivAt Φ_R (Complex.I * (k : ℂ) * Φ_R y) y := by
    intro y
    convert (deriv_cexp_shift_right k x y).const_mul c using 1
    dsimp only [Φ_R]; ring
  have hΦ_L_cont : Continuous Φ_L :=
    continuous_const.mul (Complex.continuous_exp.comp
      (continuous_const.mul (continuous_const.sub Complex.continuous_ofReal)))
  have hΦ_R_cont : Continuous Φ_R :=
    continuous_const.mul (Complex.continuous_exp.comp
      (continuous_const.mul (Complex.continuous_ofReal.sub continuous_const)))
  have hJ0_int : IntervalIntegrable (J 0) volume 0 L :=
    (hjet_cont 0 (by norm_num)).intervalIntegrable_of_Icc hL.le
  have hJ1_int : IntervalIntegrable (J 1) volume 0 L :=
    (hjet_cont 1 (by norm_num)).intervalIntegrable_of_Icc hL.le
  have hJ2_int : IntervalIntegrable (J 2) volume 0 L :=
    (hjet_cont 2 (by norm_num)).intervalIntegrable_of_Icc hL.le
  have hx_u : x ∈ [[(0 : ℝ), L]] := Set.uIcc_of_le hL.le ▸ hx
  have hsub_L : Set.uIcc 0 x ⊆ Set.Icc 0 L := by
    rw [Set.uIcc_of_le hx.1]; exact Set.Icc_subset_Icc_right hx.2
  have hsub_R : Set.uIcc x L ⊆ Set.Icc 0 L := by
    rw [Set.uIcc_of_le hx.2]; exact Set.Icc_subset_Icc_left hx.1
  have hibp_L1 : (∫ y in (0 : ℝ)..x, J 2 y * Φ_L y) =
      J 1 x * Φ_L x - J 1 0 * Φ_L 0 -
        ∫ y in (0 : ℝ)..x, J 1 y * (-Complex.I * (k : ℂ) * Φ_L y) := by
    have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivWithinAt
      (u := Φ_L) (v := J 1)
      (fun y _ ↦ (hΦ_L_deriv y).hasDerivWithinAt)
      (fun y hy ↦ (hJ1_within y (hsub_L hy)).mono hsub_L)
      ((continuous_const.mul hΦ_L_cont).intervalIntegrable 0 x)
      (hJ2_int.mono_set (Set.uIcc_subset_uIcc_left hx_u))
    have hcomm1 : (∫ y in (0 : ℝ)..x, J 2 y * Φ_L y) =
        ∫ y in (0 : ℝ)..x, Φ_L y * J 2 y :=
      intervalIntegral.integral_congr fun y _ ↦ mul_comm _ _
    have hcomm2 : (∫ y in (0 : ℝ)..x, J 1 y * (-Complex.I * (k : ℂ) * Φ_L y)) =
        ∫ y in (0 : ℝ)..x, (-Complex.I * (k : ℂ) * Φ_L y) * J 1 y :=
      intervalIntegral.integral_congr fun y _ ↦ mul_comm _ _
    rw [hcomm1, h, hcomm2]; ring
  have hibp_L2 : (∫ y in (0 : ℝ)..x, J 1 y * Φ_L y) =
      J 0 x * Φ_L x - J 0 0 * Φ_L 0 -
        ∫ y in (0 : ℝ)..x, J 0 y * (-Complex.I * (k : ℂ) * Φ_L y) := by
    have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivWithinAt
      (u := Φ_L) (v := J 0)
      (fun y _ ↦ (hΦ_L_deriv y).hasDerivWithinAt)
      (fun y hy ↦ (hJ0_within y (hsub_L hy)).mono hsub_L)
      ((continuous_const.mul hΦ_L_cont).intervalIntegrable 0 x)
      (hJ1_int.mono_set (Set.uIcc_subset_uIcc_left hx_u))
    have hcomm1 : (∫ y in (0 : ℝ)..x, J 1 y * Φ_L y) =
        ∫ y in (0 : ℝ)..x, Φ_L y * J 1 y :=
      intervalIntegral.integral_congr fun y _ ↦ mul_comm _ _
    have hcomm2 : (∫ y in (0 : ℝ)..x, J 0 y * (-Complex.I * (k : ℂ) * Φ_L y)) =
        ∫ y in (0 : ℝ)..x, (-Complex.I * (k : ℂ) * Φ_L y) * J 0 y :=
      intervalIntegral.integral_congr fun y _ ↦ mul_comm _ _
    rw [hcomm1, h, hcomm2]; ring
  have hibp_R1 : (∫ y in x..L, J 2 y * Φ_R y) =
      J 1 L * Φ_R L - J 1 x * Φ_R x -
        ∫ y in x..L, J 1 y * (Complex.I * (k : ℂ) * Φ_R y) := by
    have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivWithinAt
      (u := Φ_R) (v := J 1)
      (fun y _ ↦ (hΦ_R_deriv y).hasDerivWithinAt)
      (fun y hy ↦ (hJ1_within y (hsub_R hy)).mono hsub_R)
      ((continuous_const.mul hΦ_R_cont).intervalIntegrable x L)
      (hJ2_int.mono_set (Set.uIcc_subset_uIcc_right hx_u))
    have hcomm1 : (∫ y in x..L, J 2 y * Φ_R y) =
        ∫ y in x..L, Φ_R y * J 2 y :=
      intervalIntegral.integral_congr fun y _ ↦ mul_comm _ _
    have hcomm2 : (∫ y in x..L, J 1 y * (Complex.I * (k : ℂ) * Φ_R y)) =
        ∫ y in x..L, (Complex.I * (k : ℂ) * Φ_R y) * J 1 y :=
      intervalIntegral.integral_congr fun y _ ↦ mul_comm _ _
    rw [hcomm1, h, hcomm2]; ring
  have hibp_R2 : (∫ y in x..L, J 1 y * Φ_R y) =
      J 0 L * Φ_R L - J 0 x * Φ_R x -
        ∫ y in x..L, J 0 y * (Complex.I * (k : ℂ) * Φ_R y) := by
    have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivWithinAt
      (u := Φ_R) (v := J 0)
      (fun y _ ↦ (hΦ_R_deriv y).hasDerivWithinAt)
      (fun y hy ↦ (hJ0_within y (hsub_R hy)).mono hsub_R)
      ((continuous_const.mul hΦ_R_cont).intervalIntegrable x L)
      (hJ1_int.mono_set (Set.uIcc_subset_uIcc_right hx_u))
    have hcomm1 : (∫ y in x..L, J 1 y * Φ_R y) =
        ∫ y in x..L, Φ_R y * J 1 y :=
      intervalIntegral.integral_congr fun y _ ↦ mul_comm _ _
    have hcomm2 : (∫ y in x..L, J 0 y * (Complex.I * (k : ℂ) * Φ_R y)) =
        ∫ y in x..L, (Complex.I * (k : ℂ) * Φ_R y) * J 0 y :=
      intervalIntegral.integral_congr fun y _ ↦ mul_comm _ _
    rw [hcomm1, h, hcomm2]; ring
  have hL_comb : (∫ y in (0 : ℝ)..x, (J 2 y + (k : ℂ) ^ 2 * J 0 y) * Φ_L y) =
      (J 1 x + Complex.I * (k : ℂ) * J 0 x) * c := by
    have hadd : (∫ y in (0 : ℝ)..x, (J 2 y + (k : ℂ) ^ 2 * J 0 y) * Φ_L y) =
        (∫ y in (0 : ℝ)..x, J 2 y * Φ_L y) +
          (k : ℂ) ^ 2 * ∫ y in (0 : ℝ)..x, J 0 y * Φ_L y := by
      have h1 : (fun y : ℝ ↦ (J 2 y + (k : ℂ) ^ 2 * J 0 y) * Φ_L y) =
          fun y : ℝ ↦ J 2 y * Φ_L y + (k : ℂ) ^ 2 * (J 0 y * Φ_L y) := by ext y; ring
      have hint2 : IntervalIntegrable (fun y : ℝ ↦ J 2 y * Φ_L y) volume 0 x := by
        simpa [mul_comm] using
          (hJ2_int.mono_set (Set.uIcc_subset_uIcc_left hx_u)).continuousOn_mul
            hΦ_L_cont.continuousOn
      have hint0 : IntervalIntegrable (fun y : ℝ ↦ J 0 y * Φ_L y) volume 0 x := by
        simpa [mul_comm] using
          (hJ0_int.mono_set (Set.uIcc_subset_uIcc_left hx_u)).continuousOn_mul
            hΦ_L_cont.continuousOn
      rw [h1, intervalIntegral.integral_add
        (f := fun y : ℝ ↦ J 2 y * Φ_L y) (g := fun y : ℝ ↦ (k : ℂ) ^ 2 * (J 0 y * Φ_L y))
        hint2 (hint0.const_mul _), intervalIntegral.integral_const_mul]
    have hc1 : (∫ y in (0 : ℝ)..x, J 1 y * (-Complex.I * (k : ℂ) * Φ_L y)) =
        (-Complex.I * (k : ℂ)) * ∫ y in (0 : ℝ)..x, J 1 y * Φ_L y := by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun y _ ↦ by ring
    have hc0 : (∫ y in (0 : ℝ)..x, J 0 y * (-Complex.I * (k : ℂ) * Φ_L y)) =
        (-Complex.I * (k : ℂ)) * ∫ y in (0 : ℝ)..x, J 0 y * Φ_L y := by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun y _ ↦ by ring
    have hΦx : Φ_L x = c := by simp [Φ_L]
    have hI2 : Complex.I ^ 2 = (-1 : ℂ) := Complex.I_sq
    rw [hadd, hibp_L1, hc1, hibp_L2, hc0, hΦx, hJ1_0]
    ring_nf; rw [hI2]; ring
  have hR_comb : (∫ y in x..L, (J 2 y + (k : ℂ) ^ 2 * J 0 y) * Φ_R y) =
      (-J 1 x + Complex.I * (k : ℂ) * J 0 x) * c := by
    have hadd : (∫ y in x..L, (J 2 y + (k : ℂ) ^ 2 * J 0 y) * Φ_R y) =
        (∫ y in x..L, J 2 y * Φ_R y) +
          (k : ℂ) ^ 2 * ∫ y in x..L, J 0 y * Φ_R y := by
      have h1 : (fun y : ℝ ↦ (J 2 y + (k : ℂ) ^ 2 * J 0 y) * Φ_R y) =
          fun y : ℝ ↦ J 2 y * Φ_R y + (k : ℂ) ^ 2 * (J 0 y * Φ_R y) := by ext y; ring
      have hint2 : IntervalIntegrable (fun y : ℝ ↦ J 2 y * Φ_R y) volume x L := by
        simpa [mul_comm] using
          (hJ2_int.mono_set (Set.uIcc_subset_uIcc_right hx_u)).continuousOn_mul
            hΦ_R_cont.continuousOn
      have hint0 : IntervalIntegrable (fun y : ℝ ↦ J 0 y * Φ_R y) volume x L := by
        simpa [mul_comm] using
          (hJ0_int.mono_set (Set.uIcc_subset_uIcc_right hx_u)).continuousOn_mul
            hΦ_R_cont.continuousOn
      rw [h1, intervalIntegral.integral_add
        (f := fun y : ℝ ↦ J 2 y * Φ_R y) (g := fun y : ℝ ↦ (k : ℂ) ^ 2 * (J 0 y * Φ_R y))
        hint2 (hint0.const_mul _), intervalIntegral.integral_const_mul]
    have hc1 : (∫ y in x..L, J 1 y * (Complex.I * (k : ℂ) * Φ_R y)) =
        (Complex.I * (k : ℂ)) * ∫ y in x..L, J 1 y * Φ_R y := by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun y _ ↦ by ring
    have hc0 : (∫ y in x..L, J 0 y * (Complex.I * (k : ℂ) * Φ_R y)) =
        (Complex.I * (k : ℂ)) * ∫ y in x..L, J 0 y * Φ_R y := by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun y _ ↦ by ring
    have hΦx : Φ_R x = c := by simp [Φ_R]
    have hI2 : Complex.I ^ 2 = (-1 : ℂ) := Complex.I_sq
    rw [hadd, hibp_R1, hc1, hibp_R2, hc0, hΦx, hJ1_L]
    ring_nf; rw [hI2]; ring
  have hgreen_J : greenTransform1D k L (fun y ↦ J 2 y + (k : ℂ) ^ 2 * J 0 y) x =
      (∫ y in (0 : ℝ)..x, (J 2 y + (k : ℂ) ^ 2 * J 0 y) * Φ_L y) +
        (∫ y in x..L, (J 2 y + (k : ℂ) ^ 2 * J 0 y) * Φ_R y) := by
    rw [greenTransform1D_def]
    have hcont_k : Continuous (fun y : ℝ ↦ helmholtzFundSol1D k (x - y)) := by
      have hfun : (fun y : ℝ ↦ helmholtzFundSol1D k (x - y)) = fun y : ℝ ↦
          c * Complex.exp (Complex.I * (k : ℂ) * Complex.ofReal |x - y|) :=
        funext fun y ↦ helmholtzFundSol1D_def k (x - y)
      rw [hfun]
      exact continuous_const.mul (Complex.continuous_exp.comp
        (continuous_const.mul (Complex.continuous_ofReal.comp
          (continuous_abs.comp (continuous_const.sub continuous_id)))))
    have hint_all : IntervalIntegrable
        (fun y : ℝ ↦ helmholtzFundSol1D k (x - y) * (J 2 y + (k : ℂ) ^ 2 * J 0 y)) volume 0 L :=
      (hJ2_int.add (hJ0_int.const_mul _)).continuousOn_mul hcont_k.continuousOn
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hint_all.mono_set (Set.uIcc_subset_uIcc_left hx_u))
      (hint_all.mono_set (Set.uIcc_subset_uIcc_right hx_u))]
    congr 1
    · refine intervalIntegral.integral_congr fun y hy ↦ ?_
      rw [Set.uIcc_of_le hx.1] at hy
      dsimp only [Φ_L, c]
      rw [helmholtzFundSol1D_def, abs_of_nonneg (sub_nonneg.mpr hy.2), Complex.ofReal_sub]
      ring
    · refine intervalIntegral.integral_congr fun y hy ↦ ?_
      rw [Set.uIcc_of_le hx.2] at hy
      dsimp only [Φ_R, c]
      rw [helmholtzFundSol1D_def, abs_of_nonpos (sub_nonpos.mpr hy.1), Complex.ofReal_neg,
        Complex.ofReal_sub, show -((x : ℂ) - (y : ℂ)) = (y : ℂ) - (x : ℂ) by ring]
      ring
  have hgreen_eq : greenTransform1D k L (fun y ↦ deriv (deriv u) y + (k : ℂ) ^ 2 * u y) x =
      greenTransform1D k L (fun y ↦ J 2 y + (k : ℂ) ^ 2 * J 0 y) x := by
    simp only [greenTransform1D_def, intervalIntegral.integral_of_le hL.le,
      MeasureTheory.integral_Ioc_eq_integral_Ioo]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun y hy ↦ ?_
    rw [hd2_eq y hy, hzero (Set.Ioo_subset_Icc_self hy)]
  rw [hgreen_eq, hgreen_J, hL_comb, hR_comb, ← hzero hx]
  dsimp only [c]
  have hI2 : Complex.I * Complex.I = (-1 : ℂ) := Complex.I_mul_I
  field_simp [hk_ne]
  linear_combination (2 * J 0 x * (k : ℂ)) * hI2

/-- Two continuous complex-valued functions on `[0, L]` (`0 < L`) that agree almost everywhere
with respect to `measure1D L` agree pointwise everywhere on `[0, L]`. -/
theorem eqOn_Icc_of_ae_measure1D {L : ℝ} (hL : 0 < L) {f g : ℝ → ℂ}
    (hf : ContinuousOn f (Set.Icc 0 L)) (hg : ContinuousOn g (Set.Icc 0 L))
    (hae : f =ᵐ[measure1D L] g) : Set.EqOn f g (Set.Icc 0 L) := by
  intro x hx
  by_contra hne
  have hcont : ContinuousWithinAt (fun y ↦ ‖f y - g y‖) (Set.Icc 0 L) x :=
    (hf.sub hg).norm x hx
  have hpos : 0 < ‖f x - g x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  obtain ⟨δ, hδ_pos, hδ⟩ :=
    Metric.tendsto_nhdsWithin_nhds.mp hcont (‖f x - g x‖ / 2) (half_pos hpos)
  let V : Set ℝ := Metric.ball x δ
  have hV_open : IsOpen V := Metric.isOpen_ball
  have hxV : x ∈ V := Metric.mem_ball_self hδ_pos
  have hmin_pos : 0 < min (δ / 2) (L / 2) := by positivity
  have hne_inter : (V ∩ domain1D L).Nonempty := by
    by_cases hx0 : x = 0
    · subst x
      let y : ℝ := min (δ / 2) (L / 2)
      refine ⟨y, ?_, ?_⟩
      · rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hmin_pos]
        exact (min_le_left _ _).trans_lt (half_lt_self hδ_pos)
      · rw [mem_domain1D_iff]
        exact ⟨hmin_pos, (min_le_right _ _).trans_lt (half_lt_self hL)⟩
    · by_cases hxL : x = L
      · subst x
        let y : ℝ := L - min (δ / 2) (L / 2)
        refine ⟨y, ?_, ?_⟩
        · rw [Metric.mem_ball, Real.dist_eq, show y - L = -min (δ / 2) (L / 2) by simp [y],
            abs_neg, abs_of_pos hmin_pos]
          exact (min_le_left _ _).trans_lt (half_lt_self hδ_pos)
        · rw [mem_domain1D_iff]
          exact ⟨by linarith [min_le_right (δ / 2) (L / 2), half_lt_self hL], by linarith⟩
      · exact ⟨x, hxV, mem_domain1D_iff.mpr ⟨lt_of_le_of_ne hx.1 (Ne.symm hx0),
          lt_of_le_of_ne hx.2 hxL⟩⟩
  have hsub_null : V ∩ domain1D L ⊆ {z : ℝ | f z ≠ g z} ∩ domain1D L := by
    intro z hz
    refine ⟨fun hfg ↦ ?_, hz.2⟩
    have hz_icc : z ∈ Set.Icc 0 L := Set.Ioo_subset_Icc_self (mem_domain1D_iff.mp hz.2)
    have hd := hδ hz_icc (Metric.mem_ball.mp hz.1)
    rw [hfg, sub_self, norm_zero, Real.dist_eq, zero_sub,
      abs_of_neg (neg_lt_zero.mpr hpos)] at hd
    linarith
  have hnull : volume ({z : ℝ | f z ≠ g z} ∩ domain1D L) = 0 := by
    have h0 : measure1D L {z : ℝ | f z ≠ g z} = 0 := hae
    rw [measure1D_def,
      MeasureTheory.Measure.restrict_apply_eq_zero' (measurableSet_domain1D L).nullMeasurableSet]
      at h0
    exact h0
  have hV_zero : measure1D L V = 0 := by
    rw [measure1D_def, MeasureTheory.Measure.restrict_apply hV_open.measurableSet]
    exact measure_mono_null hsub_null hnull
  exact (measure1D_pos_of_isOpen hV_open hne_inter).ne' hV_zero

/-- Almost-everywhere identification of `volumePotential1D k L hk hL a ha (hg.toLp g)` with the
pointwise `greenTransform1D k L (fun y ↦ a y * g y)`. -/
theorem volumePotential1D_ae_eq_greenTransform1D {k L : ℝ} (hk : 0 < k) (hL : 0 < L)
    {a : ℝ → ℂ} (ha : MemLp a ⊤ (measure1D L)) {g : ℝ → ℂ} (hg : MemLp g 2 (measure1D L)) :
    ∀ᵐ x ∂measure1D L,
      volumePotential1D k L hk hL a ha (hg.toLp g) x =
        greenTransform1D k L (fun y ↦ a y * g y) x := by
  filter_upwards [coeFn_volumePotential1D hk hL ha (hg.toLp g)] with x hx
  rw [hx, greenTransform1D_def, intervalIntegral.integral_of_le hL.le,
    MeasureTheory.integral_Ioc_eq_integral_Ioo, ← domain1D_def, ← measure1D_def]
  refine MeasureTheory.integral_congr_ae ?_
  filter_upwards [hg.coeFn_toLp] with y hy
  rw [hy]

/-- Equivalence between the classical outgoing 1D Helmholtz boundary value problem
`SolvesScatteringPDE1D` and the Lippmann--Schwinger integral equation `LippmannSchwinger1D`. -/
theorem solvesScatteringPDE1D_iff_lippmannSchwinger1D {k L : ℝ} (hk : 0 < k) (hL : 0 < L)
    {q : ℝ → ℝ} (hq : MemLp q ⊤ (measure1D L))
    {f : ℝ → ℂ} (hf : MemLp f 2 (measure1D L))
    {u : ℝ → ℂ} (hu : MemLp u 2 (measure1D L))
    (hq_cont : ContinuousOn q (Set.Icc 0 L))
    (hf_cont : ContinuousOn f (Set.Icc 0 L))
    (hu_cont : ContinuousOn u (Set.Icc 0 L)) :
    SolvesScatteringPDE1D k L q f u ↔ LippmannSchwinger1D k L hk hL q hq f hf (hu.toLp u) := by
  let w : ℝ → ℂ := fun x ↦
    (k : ℂ) ^ 2 * greenTransform1D k L (fun y ↦ (q y : ℂ) * u y) x + greenTransform1D k L f x
  have hw_ae :
      (((k : ℂ) ^ 2 • volumePotential1D k L hk hL (fun x ↦ (q x : ℂ)) hq.ofReal) (hu.toLp u) +
        volumePotential1D k L hk hL (fun _ ↦ 1) (memLp_top_const 1)
          (hf.toLp f)) =ᵐ[measure1D L] w := by
    have h1 := volumePotential1D_ae_eq_greenTransform1D
      (a := fun x ↦ (q x : ℂ)) hk hL hq.ofReal hu
    have h2 := volumePotential1D_ae_eq_greenTransform1D hk hL
      (memLp_top_const (1 : ℂ)) hf
    filter_upwards [Lp.coeFn_add
        ((k : ℂ) ^ 2 • volumePotential1D k L hk hL (fun x ↦ (q x : ℂ)) hq.ofReal (hu.toLp u))
        (volumePotential1D k L hk hL (fun _ ↦ 1) (memLp_top_const 1) (hf.toLp f)),
      Lp.coeFn_smul ((k : ℂ) ^ 2)
        (volumePotential1D k L hk hL (fun x ↦ (q x : ℂ)) hq.ofReal (hu.toLp u)),
      h1, h2] with x hadd hsmul hx1 hx2
    rw [smul_apply, hadd, Pi.add_apply, hsmul, Pi.smul_apply, smul_eq_mul, hx1, hx2]
    simp only [w, one_mul]
  have hqu_cont : ContinuousOn (fun y : ℝ ↦ (q y : ℂ) * u y) (Set.Icc 0 L) :=
    (Complex.continuous_ofReal.comp_continuousOn hq_cont).mul hu_cont
  have hw_pde := greenTransform1D_solves_helmholtz hk hL hqu_cont
  have hf_pde := greenTransform1D_solves_helmholtz hk hL hf_cont
  have hw_contDiff : ContDiffOn ℝ 2 w (Set.Icc 0 L) :=
    (hw_pde.1.const_smul ((k : ℂ) ^ 2)).add hf_pde.1
  constructor
  · intro hpde
    obtain ⟨_, hu_cd, hu_ode, hu_bc0, hu_bcL⟩ := (solvesScatteringPDE1D_def k L q f u).mp hpde
    have hid := greenIdentity1D hk hL hu_cd hu_bc0 hu_bcL
    have hu_eq_w : ∀ x ∈ Set.Icc 0 L, u x = w x := by
      intro x hx
      rw [hid x hx]
      have hcongr : greenTransform1D k L (fun y ↦ deriv (deriv u) y + (k : ℂ) ^ 2 * u y) x =
          greenTransform1D k L (fun y ↦ -((k : ℂ) ^ 2 * ((q y : ℂ) * u y) + f y)) x := by
        simp only [greenTransform1D_def, intervalIntegral.integral_of_le hL.le,
          MeasureTheory.integral_Ioc_eq_integral_Ioo]
        refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun y hy ↦ ?_
        have hode_y := hu_ode y hy
        congr 1
        linear_combination hode_y
      have hlin : greenTransform1D k L (fun y ↦ -((k : ℂ) ^ 2 * ((q y : ℂ) * u y) + f y)) x =
          -w x := by
        dsimp only [w, greenTransform1D]
        have h1 : IntervalIntegrable
            (fun y : ℝ ↦ helmholtzFundSol1D k (x - y) * ((q y : ℂ) * u y)) volume 0 L :=
          (hqu_cont.intervalIntegrable_of_Icc hL.le).continuousOn_mul (by
            have hfun : (fun y : ℝ ↦ helmholtzFundSol1D k (x - y)) = fun y : ℝ ↦
                (Complex.I / (2 * (k : ℂ))) *
                  Complex.exp (Complex.I * (k : ℂ) * Complex.ofReal |x - y|) :=
              funext fun y ↦ helmholtzFundSol1D_def k (x - y)
            rw [hfun]
            exact (continuous_const.mul (Complex.continuous_exp.comp
              (continuous_const.mul (Complex.continuous_ofReal.comp
                (continuous_abs.comp (continuous_const.sub continuous_id)))))).continuousOn)
        have h2 : IntervalIntegrable
            (fun y : ℝ ↦ helmholtzFundSol1D k (x - y) * f y) volume 0 L :=
          (hf_cont.intervalIntegrable_of_Icc hL.le).continuousOn_mul (by
            have hfun : (fun y : ℝ ↦ helmholtzFundSol1D k (x - y)) = fun y : ℝ ↦
                (Complex.I / (2 * (k : ℂ))) *
                  Complex.exp (Complex.I * (k : ℂ) * Complex.ofReal |x - y|) :=
              funext fun y ↦ helmholtzFundSol1D_def k (x - y)
            rw [hfun]
            exact (continuous_const.mul (Complex.continuous_exp.comp
              (continuous_const.mul (Complex.continuous_ofReal.comp
                (continuous_abs.comp (continuous_const.sub continuous_id)))))).continuousOn)
        have hfun_eq : (fun y : ℝ ↦
            helmholtzFundSol1D k (x - y) * -((k : ℂ) ^ 2 * ((q y : ℂ) * u y) + f y)) =
            fun y : ℝ ↦ -((k : ℂ) ^ 2 * (helmholtzFundSol1D k (x - y) * ((q y : ℂ) * u y)) +
              helmholtzFundSol1D k (x - y) * f y) := by
          ext y; ring
        rw [hfun_eq, intervalIntegral.integral_neg,
          intervalIntegral.integral_add
            (f := fun y : ℝ ↦ (k : ℂ) ^ 2 * (helmholtzFundSol1D k (x - y) * ((q y : ℂ) * u y)))
            (g := fun y : ℝ ↦ helmholtzFundSol1D k (x - y) * f y)
            (h1.const_mul _) h2,
          intervalIntegral.integral_const_mul]
      rw [hcongr, hlin, neg_neg]
    have hx_dom : ∀ᵐ x ∂measure1D L, x ∈ domain1D L := by
      rw [measure1D_def]; exact ae_restrict_mem (measurableSet_domain1D L)
    rw [lippmannSchwinger1D_def, FunLike.coe_sub, Pi.sub_apply,
      ContinuousLinearMap.id_apply, sub_eq_iff_eq_add, Lp.ext_iff]
    filter_upwards [hu.coeFn_toLp, hw_ae, hx_dom] with x hux hwx hxD
    rw [hux,
      add_comm (volumePotential1D k L hk hL (fun _ ↦ 1) (memLp_top_const 1) (hf.toLp f)),
      hwx, hu_eq_w x (Set.Ioo_subset_Icc_self (mem_domain1D_iff.mp hxD))]
  · intro hls
    rw [lippmannSchwinger1D_def, FunLike.coe_sub, Pi.sub_apply,
      ContinuousLinearMap.id_apply, sub_eq_iff_eq_add, Lp.ext_iff] at hls
    have hu_ae_w : u =ᵐ[measure1D L] w := by
      filter_upwards [hu.coeFn_toLp, hls, hw_ae] with x hux hlsx hwx
      rw [add_comm (volumePotential1D k L hk hL (fun _ ↦ 1) (memLp_top_const 1)
        (hf.toLp f))] at hlsx
      rw [← hux, hlsx, hwx]
    have hu_eq_w : Set.EqOn u w (Set.Icc 0 L) :=
      eqOn_Icc_of_ae_measure1D hL hu_cont hw_contDiff.continuousOn hu_ae_w
    let Gqu := greenTransform1D k L (fun y ↦ (q y : ℂ) * u y)
    let Gf := greenTransform1D k L f
    have hGqu_d1 : ∀ x ∈ Set.Icc 0 L, DifferentiableWithinAt ℝ Gqu (Set.Icc 0 L) x :=
      fun x hx ↦ (hw_pde.1.differentiableOn (by decide)) x hx
    have hGf_d1 : ∀ x ∈ Set.Icc 0 L, DifferentiableWithinAt ℝ Gf (Set.Icc 0 L) x :=
      fun x hx ↦ (hf_pde.1.differentiableOn (by decide)) x hx
    have hw_dw : ∀ x ∈ Set.Icc 0 L,
        derivWithin w (Set.Icc 0 L) x =
          (k : ℂ) ^ 2 * derivWithin Gqu (Set.Icc 0 L) x + derivWithin Gf (Set.Icc 0 L) x := by
      intro x hx
      have hfn : w = (fun y ↦ (k : ℂ) ^ 2 * Gqu y) + Gf := rfl
      rw [hfn, derivWithin_add ((hGqu_d1 x hx).const_mul _) (hGf_d1 x hx),
        derivWithin_const_mul _ (hGqu_d1 x hx)]
    rw [solvesScatteringPDE1D_def]
    refine ⟨hL, hw_contDiff.congr hu_eq_w, ?_, ?_, ?_⟩
    · intro x hx
      have hx_nhds : Set.Icc 0 L ∈ 𝓝 x := Icc_mem_nhds hx.1 hx.2
      have hu_nhds : u =ᶠ[𝓝 x] w := Filter.eventuallyEq_of_mem hx_nhds hu_eq_w
      have hd1_u : deriv u =ᶠ[𝓝 x] deriv w := hu_nhds.deriv
      have hd2_u : deriv (deriv u) x = deriv (deriv w) x := hd1_u.deriv_eq
      have hd1_w : deriv w =ᶠ[𝓝 x] fun y ↦ (k : ℂ) ^ 2 * deriv Gqu y + deriv Gf y := by
        filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
        have hy_nhds : Set.Icc 0 L ∈ 𝓝 y := Icc_mem_nhds hy.1 hy.2
        have h1 : DifferentiableAt ℝ Gqu y :=
          (hGqu_d1 y (Set.Ioo_subset_Icc_self hy)).differentiableAt hy_nhds
        have h2 : DifferentiableAt ℝ Gf y :=
          (hGf_d1 y (Set.Ioo_subset_Icc_self hy)).differentiableAt hy_nhds
        change deriv ((fun z ↦ (k : ℂ) ^ 2 * Gqu z) + Gf) y = _
        rw [deriv_add (h1.const_mul _) h2, deriv_const_mul _ h1]
      have hd1_Gqu : DifferentiableAt ℝ (deriv Gqu) x := by
        have h1 : ContDiffOn ℝ (1 + 1) Gqu (Set.Ioo 0 L) :=
          hw_pde.1.mono Set.Ioo_subset_Icc_self
        have hcd1 : ContDiffOn ℝ 1 (deriv Gqu) (Set.Ioo 0 L) :=
          (((contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo).mp h1).2).2
        exact (hcd1.differentiableOn one_ne_zero x hx).differentiableAt (Ioo_mem_nhds hx.1 hx.2)
      have hd1_Gf : DifferentiableAt ℝ (deriv Gf) x := by
        have h1 : ContDiffOn ℝ (1 + 1) Gf (Set.Ioo 0 L) :=
          hf_pde.1.mono Set.Ioo_subset_Icc_self
        have hcd1 : ContDiffOn ℝ 1 (deriv Gf) (Set.Ioo 0 L) :=
          (((contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo).mp h1).2).2
        exact (hcd1.differentiableOn one_ne_zero x hx).differentiableAt (Ioo_mem_nhds hx.1 hx.2)
      have hd2_w : deriv (deriv w) x =
          (k : ℂ) ^ 2 * deriv (deriv Gqu) x + deriv (deriv Gf) x := by
        rw [hd1_w.deriv_eq]
        change deriv ((fun y ↦ (k : ℂ) ^ 2 * deriv Gqu y) + deriv Gf) x = _
        rw [deriv_add (hd1_Gqu.const_mul _) hd1_Gf, deriv_const_mul _ hd1_Gqu]
      have h1 := hw_pde.2.1 x hx
      have h2 := hf_pde.2.1 x hx
      have hux_eq := hu_eq_w (Set.Ioo_subset_Icc_self hx)
      rw [hd2_u, hd2_w, hux_eq]
      dsimp only [w]
      linear_combination (k : ℂ) ^ 2 * h1 + h2 - (k : ℂ) ^ 2 * (q x : ℂ) * hux_eq
    · have h0 : (0 : ℝ) ∈ Set.Icc 0 L := left_mem_Icc.mpr hL.le
      rw [derivWithin_congr hu_eq_w (hu_eq_w h0), hu_eq_w h0, hw_dw 0 h0]
      dsimp only [w]
      have h1 := hw_pde.2.2.1
      have h2 := hf_pde.2.2.1
      dsimp only [Gqu, Gf] at h1 h2 ⊢
      linear_combination (k : ℂ) ^ 2 * h1 + h2
    · have hL_mem : L ∈ Set.Icc 0 L := right_mem_Icc.mpr hL.le
      rw [derivWithin_congr hu_eq_w (hu_eq_w hL_mem), hu_eq_w hL_mem, hw_dw L hL_mem]
      dsimp only [w]
      have h1 := hw_pde.2.2.2
      have h2 := hf_pde.2.2.2
      dsimp only [Gqu, Gf] at h1 h2 ⊢
      linear_combination (k : ℂ) ^ 2 * h1 + h2

end Papers.arxiv_2610_23428
