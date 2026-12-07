module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Z. Ali, Yu. L. Sachkov, "The Lorentzian
   Problem on the Group $SU(2)$", arXiv:2607.11592, https://arxiv.org/abs/2607.11592. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.SemidirectProduct.OneParameterSubgroup
public import Mathlib.Algebra.Ring.Periodic
public import Mathlib.NumberTheory.Real.Irrational
public import Papers.arxiv_2607_11592.Extremals

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# The Lorentzian Problem on $SU(2)$: One-Parameter Subgroups and Trigonometric Periodicity

Classification of normal Lorentzian extremals on $\mathrm{SU}(2)$ (`TauCeti.SU2`) that form
one-parameter subgroups, their $4\pi$-periodicity, and two-frequency trigonometric periodicity and
irrational non-periodicity criteria:
1. Equivalence between `IsOneParameterSubgroup` and the homomorphism law on groups, reduction of
   `normalExtremalSU2 0 φ₀ 1` to `oneParameterSubgroup (pauliDeriv ![1, 0, 0])`, the $(0, 0)$
   product coefficient formula, and classification of normal extremal one-parameter subgroups by
   $q_0 = 1 \wedge \theta_0 = 0$.
2. Explicit real-coordinate formulas at $\theta_0 = 0$, $4\pi$-periodicity of normal extremals at
   $\theta_0 = 0$, exact period lattice $4\pi \mathbb{Z}$, and minimal positive period $4\pi$.
3. Simultaneous periodicity of $\cos$ and $\sin$ under integer and rational frequency ratios, the
   two-frequency combination `twoFreqTrig`, and non-periodicity under irrational frequency ratios
   for general two-, three-, and four-term combinations.

## Main declarations

* `normalExtremalSU2_zero_theta_one`, `normalExtremalSU2_zero_theta_one_eq_oneParameterSubgroup`:
  identification of `normalExtremalSU2 0 φ₀ 1` with `t ↦ lieExp (t • pauliDeriv ![1, 0, 0])`.
* `isOneParameterSubgroup_normalExtremalSU2_iff`,
  `isOneParameterSubgroup_normalExtremalSU2_one_iff`, `mul_normalExtremalSU2_one_iff`:
  classification of normal extremals that are one-parameter subgroups.
* `normalExtremalRealCoords_zero_theta`, `periodic_normalExtremalSU2_zero`,
  `periodic_normalExtremalSU2_of_isOneParameterSubgroup`,
  `periodic_normalExtremalSU2_zero_iff`, `not_periodic_normalExtremalSU2_zero_of_mem_Ioo`:
  explicit $\theta_0 = 0$ coordinates and minimal positive period $4\pi$.
* `periodic_trig_of_int_mul`, `periodic_trig_of_rat_mul`: simultaneous trigonometric periodicity
  for integer and rational frequency relations.
* `twoFreqTrig`, `not_periodic_twoFreqTrig_of_irrational`,
  `not_exists_period_add_trig_of_irrational`, `not_exists_period_sub_trig_of_irrational`,
  `not_exists_period_twoFreqTrig_of_irrational`: irrational-ratio non-periodicity theorems.

## Source correspondence

* `main.tex`, Sections 4.4--4.5:
  - Proposition 3 (`main.tex:1241--1399`):
    `isOneParameterSubgroup_iff_map_add`, `isOneParameterSubgroup_iff_mul_eq`,
    `normalExtremalSU2_zero_theta_one`,
    `normalExtremalSU2_zero_theta_one_eq_oneParameterSubgroup`,
    `coe_normalExtremalSU2_zero_theta_one`, `normalAlpha3SqCoeff_eq`,
    `normalAlpha2SqCoeff_eq`, `normalAlpha2SqCoeff_eq_one_iff`,
    `isOneParameterSubgroup_normalExtremalSU2_one_iff`,
    `mul_normalExtremalSU2_one_iff`, `isOneParameterSubgroup_normalExtremalSU2_iff`,
    `mul_normalExtremalSU2_iff`.
  - Proposition 4 (`main.tex:1403--1437`): `normalExtremalRealCoords_zero_theta`,
    `periodic_normalExtremalRealCoords_zero`, `periodic_normalExtremalSU2_zero`,
    `periodic_normalExtremalSU2_of_isOneParameterSubgroup`,
    `periodic_normalExtremalSU2_zero_iff`, `not_periodic_normalExtremalSU2_zero_of_mem_Ioo`.
  - Lemma 1 (`main.tex:1562--1603`): `periodic_trig_of_int_mul`,
    `periodic_trig_of_rat_mul`, `periodic_twoFreqTrig_of_rat_mul`.
  - Lemma 2 (`main.tex:1605--1878`):
    `not_exists_period_add_trig_of_irrational`, `not_exists_period_sub_trig_of_irrational`.
  - Lemma 3 (`main.tex:1880--1999`): `twoFreqTrig`,
    `not_periodic_twoFreqTrig_of_irrational`, `not_exists_period_twoFreqTrig_of_irrational`.
-/

public section

open Filter Function Set Topology
open scoped ContDiff Manifold Matrix

noncomputable section

namespace Papers.arxiv_2607_11592

open PaperLib TauCeti TauCeti.Lie TauCeti.Manifold
open scoped Papers.arxiv_2607_11592

/-! ### 1. One-Parameter Subgroups Among Normal Extremals -/

/-- A map from an additive type with zero into a group is a one-parameter subgroup if and only if
it converts addition into group multiplication. -/
theorem isOneParameterSubgroup_iff_map_add {k G : Type*} [AddZeroClass k] [Group G]
    {γ : k → G} :
    IsOneParameterSubgroup γ ↔ ∀ t₁ t₂ : k, γ (t₁ + t₂) = γ t₁ * γ t₂ := by
  rw [isOneParameterSubgroup_iff]
  refine ⟨fun h ↦ h.2, fun h ↦ ⟨?_, h⟩⟩
  have h0 : γ 0 * 1 = γ 0 * γ 0 := by rw [mul_one, ← h 0 0, zero_add]
  exact (mul_left_cancel h0).symm

/-- Symmetric multiplicative-law characterization $\gamma(t_1)\gamma(t_2) = \gamma(t_1 + t_2)$ of
`IsOneParameterSubgroup` for group-valued curves. -/
theorem isOneParameterSubgroup_iff_mul_eq {k G : Type*} [AddZeroClass k] [Group G]
    {γ : k → G} :
    IsOneParameterSubgroup γ ↔ ∀ t₁ t₂ : k, γ t₁ * γ t₂ = γ (t₁ + t₂) := by
  rw [isOneParameterSubgroup_iff_map_add]
  exact ⟨fun h t₁ t₂ ↦ (h t₁ t₂).symm, fun h t₁ t₂ ↦ (h t₁ t₂).symm⟩

/-- Evaluation of `normalParamM` at $\theta_0 = 0$. -/
@[simp] theorem normalParamM_zero : normalParamM 0 = 1 := by
  rw [normalParamM_def, mul_zero, Real.cosh_zero, Real.sqrt_one]

/-- For $\theta_0 = 0$ and $q_0 = 1$, `normalExtremalSU2 0 φ₀ 1 t` reduces to the Lie exponential
`lieExp (t • pauliDeriv ![1, 0, 0])` along the first Pauli generator. -/
theorem normalExtremalSU2_zero_theta_one (φ₀ t : ℝ) :
    normalExtremalSU2 0 φ₀ 1 t = lieExp (t • pauliDeriv ![1, 0, 0]) := by
  rw [normalExtremalSU2_def, Real.cosh_zero, Real.sinh_zero, mul_zero, mul_zero, one_mul]
  have h1 : t • pauliDeriv ![-1, 0, 0] = (-t) • pauliDeriv ![1, 0, 0] := by
    rw [← pauliDeriv.map_smul, ← pauliDeriv.map_smul]
    congr 1; ext i; fin_cases i <;> simp
  have h2 : (-t) • pauliDeriv ![2 * (-1), 0, 0] = (2 * t) • pauliDeriv ![1, 0, 0] := by
    rw [← pauliDeriv.map_smul, ← pauliDeriv.map_smul]
    congr 1; ext i; fin_cases i <;> simp [mul_comm]
  rw [h1, h2, ← lieExp_add_smul, show -t + 2 * t = t by ring]

/-- Identification of `normalExtremalSU2 0 φ₀ 1` with the Lie-group one-parameter subgroup
`oneParameterSubgroup (pauliDeriv ![1, 0, 0])`. -/
theorem normalExtremalSU2_zero_theta_one_eq_oneParameterSubgroup (φ₀ t : ℝ) :
    normalExtremalSU2 0 φ₀ 1 t =
      oneParameterSubgroup (pauliDeriv ![1, 0, 0]) (Multiplicative.ofAdd t) := by
  rw [normalExtremalSU2_zero_theta_one, oneParameterSubgroup_apply]

/-- For $\theta_0 = 0$, `normalExtremalSU2 0 φ₀ q₀ t` is the left translate
`q₀ * lieExp (t • pauliDeriv ![1, 0, 0])`. -/
theorem normalExtremalSU2_zero_theta (φ₀ : ℝ) (q₀ : SU2) (t : ℝ) :
    normalExtremalSU2 0 φ₀ q₀ t = q₀ * lieExp (t • pauliDeriv ![1, 0, 0]) := by
  rw [normalExtremalSU2_mul_left, normalExtremalSU2_zero_theta_one]

/-- Explicit $2 \times 2$ matrix of `normalExtremalSU2 0 φ₀ 1 t`. -/
theorem coe_normalExtremalSU2_zero_theta_one (φ₀ t : ℝ) :
    ((normalExtremalSU2 0 φ₀ 1 t : SU2) : Matrix (Fin 2) (Fin 2) ℂ) =
      Matrix.of ![![(Real.cos (t / 2) : ℂ), -Complex.I * Real.sin (t / 2)],
        ![-Complex.I * Real.sin (t / 2), (Real.cos (t / 2) : ℂ)]] := by
  have hdot : (![1, 0, 0] : Fin 3 → ℝ) ⬝ᵥ ![1, 0, 0] = (1 : ℝ) ^ 2 := by
    simp [dotProduct, Fin.sum_univ_three]
  rw [normalExtremalSU2_zero_theta_one,
    coe_lieExp_smul_pauliDeriv_of_dot_eq (m := 1) one_ne_zero hdot t, mul_one]
  ext i j; fin_cases i <;> fin_cases j <;> simp [pauli_apply]

/-- Simplification $-\frac{a^2 + c^2 + h_1^2}{m^2} = -1$ for the $\alpha_3(t_1)\alpha_3(t_2)$
product coefficient in the $(0, 0)$ matrix entry of a normal extremal. -/
theorem normalAlpha3SqCoeff_eq (θ₀ φ₀ : ℝ) :
    let h₁ : ℂ := -Real.cosh θ₀
    let a : ℂ := Real.sin φ₀ * Real.sinh θ₀
    let c : ℂ := Real.cos φ₀ * Real.sinh θ₀
    let m : ℂ := normalParamM θ₀;
    -(a ^ 2 / m ^ 2) - c ^ 2 / m ^ 2 - h₁ ^ 2 / m ^ 2 = -1 := by
  dsimp only
  have hm : (normalParamM θ₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (normalParamM_ne_zero θ₀)
  have hsq : (-Real.cosh θ₀ : ℂ) ^ 2 +
      ((Real.sin φ₀ : ℂ) * (Real.sinh θ₀ : ℂ)) ^ 2 +
      ((Real.cos φ₀ : ℂ) * (Real.sinh θ₀ : ℂ)) ^ 2 = (normalParamM θ₀ : ℂ) ^ 2 := by
    have hR := normalParam_sq_sum θ₀ φ₀
    exact_mod_cast hR
  field_simp [hm]
  linear_combination -hsq

/-- Closed-form identity $\frac{h_1^2 - 2 i h_1 c - c^2 - a^2}{m^2} =
\frac{1 + i \sinh(2\theta_0)\cos\varphi_0}{\cosh(2\theta_0)}$ for the $\alpha_2(t_1)\alpha_2(t_2)$
product coefficient in the $(0, 0)$ matrix entry of a normal extremal. -/
theorem normalAlpha2SqCoeff_eq (θ₀ φ₀ : ℝ) :
    let h₁ : ℂ := -Real.cosh θ₀
    let a : ℂ := Real.sin φ₀ * Real.sinh θ₀
    let c : ℂ := Real.cos φ₀ * Real.sinh θ₀
    let m : ℂ := normalParamM θ₀;
    h₁ ^ 2 / m ^ 2 - 2 * Complex.I * (h₁ * c / m ^ 2) - c ^ 2 / m ^ 2 - a ^ 2 / m ^ 2 =
      (1 + Complex.I * Real.sinh (2 * θ₀) * Real.cos φ₀) / Real.cosh (2 * θ₀) := by
  dsimp only
  have hm_sq : (normalParamM θ₀ : ℂ) ^ 2 = (Real.cosh (2 * θ₀) : ℂ) := by
    exact_mod_cast normalParamM_sq θ₀
  have hcosh_ne : (Real.cosh (2 * θ₀) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.cosh_pos _).ne'
  have hhyp : (Real.cosh θ₀ : ℂ) ^ 2 -
      ((Real.cos φ₀ : ℂ) ^ 2 + (Real.sin φ₀ : ℂ) ^ 2) * (Real.sinh θ₀ : ℂ) ^ 2 = 1 := by
    have h1 : Real.cosh θ₀ ^ 2 - (Real.cos φ₀ ^ 2 + Real.sin φ₀ ^ 2) * Real.sinh θ₀ ^ 2 = 1 := by
      rw [Real.cos_sq_add_sin_sq, one_mul]; exact Real.cosh_sq_sub_sinh_sq θ₀
    exact_mod_cast h1
  have hsinh2 : (Real.sinh (2 * θ₀) : ℂ) = 2 * Real.sinh θ₀ * Real.cosh θ₀ := by
    exact_mod_cast Real.sinh_two_mul θ₀
  rw [hm_sq, hsinh2]
  field_simp [hcosh_ne]
  linear_combination hhyp

/-- The $(0, 0)$ product coefficient $\frac{1 + i \sinh(2\theta_0)\cos\varphi_0}{\cosh(2\theta_0)}$
equals $1$ if and only if $\theta_0 = 0$. -/
theorem normalAlpha2SqCoeff_eq_one_iff (θ₀ φ₀ : ℝ) :
    (1 + Complex.I * (Real.sinh (2 * θ₀) : ℂ) * (Real.cos φ₀ : ℂ)) /
        (Real.cosh (2 * θ₀) : ℂ) = 1 ↔ θ₀ = 0 := by
  have hc_pos : 0 < Real.cosh (2 * θ₀) := Real.cosh_pos (2 * θ₀)
  constructor
  · intro h
    have hmul : 1 + Complex.I * (Real.sinh (2 * θ₀) : ℂ) * (Real.cos φ₀ : ℂ) =
        (Real.cosh (2 * θ₀) : ℂ) := by
      rwa [div_eq_iff (Complex.ofReal_ne_zero.mpr hc_pos.ne'), one_mul] at h
    have hre : (1 : ℝ) = Real.cosh (2 * θ₀) := by
      have hr := congrArg Complex.re hmul
      simpa only [Complex.add_re, Complex.one_re, Complex.mul_re, Complex.mul_im, Complex.I_re,
        Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, mul_zero, one_mul, sub_zero,
        add_zero] using hr
    have hsq : Real.sinh (2 * θ₀) ^ 2 = 0 := by
      linarith [Real.cosh_sq_sub_sinh_sq (2 * θ₀),
        show Real.cosh (2 * θ₀) ^ 2 = 1 by nlinarith [hre]]
    have h2 : 2 * θ₀ = 0 :=
      Real.sinh_strictMono.injective ((sq_eq_zero_iff.mp hsq).trans Real.sinh_zero.symm)
    linarith
  · rintro rfl
    simp

private theorem eq_zero_of_normalExtremalSU2_one_map_add {θ₀ φ₀ : ℝ}
    (hmul : ∀ s t : ℝ,
      normalExtremalSU2 θ₀ φ₀ 1 (s + t) =
        normalExtremalSU2 θ₀ φ₀ 1 s * normalExtremalSU2 θ₀ φ₀ 1 t) :
    θ₀ = 0 := by
  let γ := normalExtremalSU2 θ₀ φ₀ 1
  have hmd (r : ℝ) : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin 3 → ℝ) γ r :=
    ((contMDiff_normalExtremalSU2 θ₀ φ₀ 1).mdifferentiable (by simp)).mdifferentiableAt
  have hent (r : ℝ) : ∀ i j : Fin 2, HasDerivAt (fun τ ↦ (γ τ).1 i j)
      (((γ r).1 * ((-Complex.I / 2) • pauli (normalControl θ₀ φ₀ r))) i j) r :=
    (curveVelocity_eq_pauliVectorField_iff_hasDerivAt_entries (hmd r)).mp
      (curveVelocity_normalExtremalSU2 θ₀ φ₀ 1 r)
  have hpauli_eq (s : ℝ) :
      ((-Complex.I / 2) • pauli (normalControl θ₀ φ₀ s)) =
        ((-Complex.I / 2) • pauli (normalControl θ₀ φ₀ 0)) := by
    have hmul_mat :
        (γ s).1 * ((-Complex.I / 2) • pauli (normalControl θ₀ φ₀ s)) =
          (γ s).1 * ((-Complex.I / 2) • pauli (normalControl θ₀ φ₀ 0)) := by
      ext i j
      have hdL : HasDerivAt (fun t ↦ (γ (s + t)).1 i j)
          (((γ s).1 * ((-Complex.I / 2) • pauli (normalControl θ₀ φ₀ s))) i j) 0 := by
        have hbase : HasDerivAt (fun τ ↦ (γ τ).1 i j)
            (((γ s).1 * ((-Complex.I / 2) • pauli (normalControl θ₀ φ₀ s))) i j) (s + (0 : ℝ)) := by
          simpa only [add_zero] using hent s i j
        simpa only [one_smul, Function.comp_def] using
          hbase.scomp (0 : ℝ) ((hasDerivAt_id' (0 : ℝ)).const_add s)
      have hdR : HasDerivAt (fun t ↦ ((γ s).1 * (γ t).1) i j)
          (((γ s).1 * ((-Complex.I / 2) • pauli (normalControl θ₀ φ₀ 0))) i j) 0 := by
        have hsum := HasDerivAt.sum fun k (_ : k ∈ Finset.univ) ↦
          (hasDerivAt_const (0 : ℝ) ((γ s).1 i k)).mul (hent 0 k j)
        refine hsum.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ by
          simp [Matrix.mul_apply]) |>.congr_deriv ?_
        have hγ0 : (γ 0).1 = 1 := by
          change (normalExtremalSU2 θ₀ φ₀ 1 0).1 = 1; rw [normalExtremalSU2_zero]; rfl
        simp [hγ0, Matrix.mul_apply, Fin.sum_univ_two]
      have hfun : (fun t ↦ (γ (s + t)).1 i j) = fun t ↦ ((γ s).1 * (γ t).1) i j :=
        funext fun t ↦ congrFun₂ (congrArg Subtype.val (hmul s t)) i j
      rw [hfun] at hdL
      exact hdL.unique hdR
    calc ((-Complex.I / 2) • pauli (normalControl θ₀ φ₀ s))
        = (star (γ s).1 * (γ s).1) * ((-Complex.I / 2) • pauli (normalControl θ₀ φ₀ s)) := by
          rw [(γ s).2.1.1, Matrix.one_mul]
      _ = star (γ s).1 * ((γ s).1 * ((-Complex.I / 2) • pauli (normalControl θ₀ φ₀ s))) := by
          rw [Matrix.mul_assoc]
      _ = star (γ s).1 * ((γ s).1 * ((-Complex.I / 2) • pauli (normalControl θ₀ φ₀ 0))) := by
          rw [hmul_mat]
      _ = (star (γ s).1 * (γ s).1) * ((-Complex.I / 2) • pauli (normalControl θ₀ φ₀ 0)) := by
          rw [← Matrix.mul_assoc]
      _ = ((-Complex.I / 2) • pauli (normalControl θ₀ φ₀ 0)) := by
          rw [(γ s).2.1.1, Matrix.one_mul]
  let s₀ : ℝ := Real.pi / (2 * Real.cosh θ₀)
  have hs_arg : -2 * s₀ * Real.cosh θ₀ + φ₀ = φ₀ - Real.pi := by
    have hc_ne : Real.cosh θ₀ ≠ 0 := (Real.cosh_pos θ₀).ne'
    dsimp only [s₀]; field_simp [hc_ne]; ring
  have hc_eq : normalControl θ₀ φ₀ s₀ 1 = normalControl θ₀ φ₀ 0 1 := by
    have h01 := congrArg Complex.re (congrFun₂ (hpauli_eq s₀) 0 1)
    simp only [Matrix.smul_apply, smul_eq_mul, pauli_apply, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Fin.isValue, Complex.mul_re, Complex.mul_im, Complex.div_ofNat_re,
      Complex.div_ofNat_im, Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im,
      Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im] at h01
    linarith
  have hs_eq : normalControl θ₀ φ₀ s₀ 2 = normalControl θ₀ φ₀ 0 2 := by
    have h00 := congrArg Complex.im (congrFun₂ (hpauli_eq s₀) 0 0)
    simp only [Matrix.smul_apply, smul_eq_mul, pauli_apply, Matrix.of_apply, Matrix.cons_val_zero,
      Fin.isValue, Complex.mul_im, Complex.div_ofNat_re, Complex.div_ofNat_im, Complex.neg_re,
      Complex.neg_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im] at h00
    linarith
  rw [normalControl_def, normalControl_def, extremalControl_apply_one, extremalControl_apply_one,
    normalVertical_def, normalVertical_def, hs_arg,
    show -2 * (0 : ℝ) * Real.cosh θ₀ + φ₀ = φ₀ by ring,
    normalVerticalCoords_def, normalVerticalCoords_def] at hc_eq
  rw [normalControl_def, normalControl_def, extremalControl_apply_two, extremalControl_apply_two,
    normalVertical_def, normalVertical_def, hs_arg,
    show -2 * (0 : ℝ) * Real.cosh θ₀ + φ₀ = φ₀ by ring,
    normalVerticalCoords_def, normalVerticalCoords_def] at hs_eq
  dsimp only [Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.cons_val] at hc_eq hs_eq
  rw [Real.cos_sub_pi] at hc_eq
  rw [Real.sin_sub_pi] at hs_eq
  have hcos0 : Real.cos φ₀ * Real.sinh θ₀ = 0 := by linarith
  have hsin0 : Real.sin φ₀ * Real.sinh θ₀ = 0 := by linarith
  have hsinh_sq : Real.sinh θ₀ ^ 2 = 0 := by
    have hsc := Real.cos_sq_add_sin_sq φ₀
    linear_combination -Real.sinh θ₀ ^ 2 * hsc +
      Real.cos φ₀ * Real.sinh θ₀ * hcos0 + Real.sin φ₀ * Real.sinh θ₀ * hsin0
  exact Real.sinh_strictMono.injective ((sq_eq_zero_iff.mp hsinh_sq).trans Real.sinh_zero.symm)

/-- A normal extremal starting at the identity `1 : SU2` is a one-parameter subgroup if and only if
$\theta_0 = 0$. -/
theorem isOneParameterSubgroup_normalExtremalSU2_one_iff (θ₀ φ₀ : ℝ) :
    IsOneParameterSubgroup (normalExtremalSU2 θ₀ φ₀ 1) ↔ θ₀ = 0 := by
  constructor
  · intro h
    exact eq_zero_of_normalExtremalSU2_one_map_add h.map_add
  · rintro rfl
    have hfn : normalExtremalSU2 0 φ₀ 1 =
        fun t ↦ (oneParameterSubgroup (pauliDeriv ![1, 0, 0])).toMonoidHom
          (Multiplicative.ofAdd t) :=
      funext fun t ↦ normalExtremalSU2_zero_theta_one_eq_oneParameterSubgroup φ₀ t
    rw [hfn]
    exact IsOneParameterSubgroup.of_multiplicativeMonoidHom _

/-- Multiplicative-law form of the one-parameter subgroup characterization for
`normalExtremalSU2 θ₀ φ₀ 1`. -/
theorem mul_normalExtremalSU2_one_iff (θ₀ φ₀ : ℝ) :
    (∀ t₁ t₂ : ℝ, normalExtremalSU2 θ₀ φ₀ 1 t₁ * normalExtremalSU2 θ₀ φ₀ 1 t₂ =
      normalExtremalSU2 θ₀ φ₀ 1 (t₁ + t₂)) ↔ θ₀ = 0 := by
  rw [← isOneParameterSubgroup_iff_mul_eq, isOneParameterSubgroup_normalExtremalSU2_one_iff]

/-- A normal extremal trajectory `normalExtremalSU2 θ₀ φ₀ q₀` on `SU2` is a one-parameter subgroup
if and only if $q_0 = 1$ and $\theta_0 = 0$. -/
theorem isOneParameterSubgroup_normalExtremalSU2_iff (θ₀ φ₀ : ℝ) (q₀ : SU2) :
    IsOneParameterSubgroup (normalExtremalSU2 θ₀ φ₀ q₀) ↔ q₀ = 1 ∧ θ₀ = 0 := by
  constructor
  · intro h
    have hq₀ : q₀ = 1 := by
      have h0 := h.map_zero
      rwa [normalExtremalSU2_zero] at h0
    subst hq₀
    exact ⟨rfl, (isOneParameterSubgroup_normalExtremalSU2_one_iff θ₀ φ₀).mp h⟩
  · rintro ⟨rfl, rfl⟩
    exact (isOneParameterSubgroup_normalExtremalSU2_one_iff 0 φ₀).mpr rfl

/-- Multiplicative-law characterization of `normalExtremalSU2 θ₀ φ₀ q₀` for arbitrary initial
point `q₀ : SU2`. -/
theorem mul_normalExtremalSU2_iff (θ₀ φ₀ : ℝ) (q₀ : SU2) :
    (∀ t₁ t₂ : ℝ, normalExtremalSU2 θ₀ φ₀ q₀ t₁ * normalExtremalSU2 θ₀ φ₀ q₀ t₂ =
      normalExtremalSU2 θ₀ φ₀ q₀ (t₁ + t₂)) ↔ q₀ = 1 ∧ θ₀ = 0 := by
  rw [← isOneParameterSubgroup_iff_mul_eq, isOneParameterSubgroup_normalExtremalSU2_iff]

/-! ### 2. Explicit $\theta_0 = 0$ Real Coordinates and $4\pi$-Periodicity -/

/-- Explicit four real-coordinate functions of `normalExtremalRealCoords` at $\theta_0 = 0$. -/
theorem normalExtremalRealCoords_zero_theta (φ₀ x₁₀ y₁₀ x₂₀ y₂₀ t : ℝ) :
    normalExtremalRealCoords 0 φ₀ x₁₀ y₁₀ x₂₀ y₂₀ t =
      ![x₁₀ * Real.cos (t / 2) + y₂₀ * Real.sin (t / 2),
        y₁₀ * Real.cos (t / 2) - x₂₀ * Real.sin (t / 2),
        y₁₀ * Real.sin (t / 2) + x₂₀ * Real.cos (t / 2),
        -x₁₀ * Real.sin (t / 2) + y₂₀ * Real.cos (t / 2)] := by
  rw [normalExtremalRealCoords_def, Real.cosh_zero, Real.sinh_zero, mul_zero, mul_zero,
    normalParamM_zero, extremalRealCoordsOfParams_def, extremalAlpha1_def, extremalAlpha2_def,
    extremalAlpha3_def, extremalAlpha4_def]
  have hcos : Real.cos t * Real.cos (t / 2) + Real.sin t * Real.sin (t / 2) = Real.cos (t / 2) := by
    rw [← Real.cos_sub]; ring_nf
  have hsin : Real.sin t * Real.cos (t / 2) - Real.cos t * Real.sin (t / 2) = Real.sin (t / 2) := by
    rw [← Real.sin_sub]; ring_nf
  dsimp only
  simp only [neg_one_mul, Real.cos_neg, Real.sin_neg, mul_one, div_one, zero_mul,
    add_zero, sub_zero, neg_zero]
  congr 1
  · linear_combination x₁₀ * hcos + y₂₀ * hsin
  · congr 1
    · linear_combination y₁₀ * hcos - x₂₀ * hsin
    · congr 1
      · linear_combination y₁₀ * hsin + x₂₀ * hcos
      · congr 1
        linear_combination -x₁₀ * hsin + y₂₀ * hcos

/-- Periodicity with period $4\pi$ of the real-coordinate map `normalExtremalRealCoords` at
$\theta_0 = 0$. -/
theorem periodic_normalExtremalRealCoords_zero (φ₀ x₁₀ y₁₀ x₂₀ y₂₀ : ℝ) :
    Function.Periodic (normalExtremalRealCoords 0 φ₀ x₁₀ y₁₀ x₂₀ y₂₀) (4 * Real.pi) := by
  intro t
  rw [normalExtremalRealCoords_zero_theta, normalExtremalRealCoords_zero_theta,
    show (t + 4 * Real.pi) / 2 = t / 2 + 2 * Real.pi by ring,
    Real.cos_add_two_pi, Real.sin_add_two_pi]

/-- Every normal extremal at $\theta_0 = 0$ is periodic with period $4\pi$. -/
theorem periodic_normalExtremalSU2_zero (φ₀ : ℝ) (q₀ : SU2) :
    Function.Periodic (normalExtremalSU2 0 φ₀ q₀) (4 * Real.pi) := by
  intro t
  rw [normalExtremalSU2_mul_left 0 φ₀ q₀ (t + 4 * Real.pi),
    normalExtremalSU2_mul_left 0 φ₀ q₀ t]
  congr 1
  apply Subtype.ext
  rw [coe_normalExtremalSU2_zero_theta_one, coe_normalExtremalSU2_zero_theta_one,
    show (t + 4 * Real.pi) / 2 = t / 2 + 2 * Real.pi by ring,
    Real.cos_add_two_pi, Real.sin_add_two_pi]

/-- Every normal extremal trajectory that is a one-parameter subgroup is periodic with period
$T = 4\pi$. -/
theorem periodic_normalExtremalSU2_of_isOneParameterSubgroup {θ₀ φ₀ : ℝ} {q₀ : SU2}
    (h : IsOneParameterSubgroup (normalExtremalSU2 θ₀ φ₀ q₀)) :
    Function.Periodic (normalExtremalSU2 θ₀ φ₀ q₀) (4 * Real.pi) := by
  obtain ⟨_, rfl⟩ := (isOneParameterSubgroup_normalExtremalSU2_iff θ₀ φ₀ q₀).mp h
  exact periodic_normalExtremalSU2_zero φ₀ q₀

/-- Every left translate of a one-parameter-subgroup normal extremal is periodic with period
$T = 4\pi$. -/
theorem periodic_normalExtremalSU2_of_isOneParameterSubgroup_one {θ₀ φ₀ : ℝ} (q₀ : SU2)
    (h : IsOneParameterSubgroup (normalExtremalSU2 θ₀ φ₀ 1)) :
    Function.Periodic (normalExtremalSU2 θ₀ φ₀ q₀) (4 * Real.pi) := by
  obtain rfl := (isOneParameterSubgroup_normalExtremalSU2_one_iff θ₀ φ₀).mp h
  exact periodic_normalExtremalSU2_zero φ₀ q₀

/-- Exact period lattice of `normalExtremalSU2 0 φ₀ q₀`: a real number $T$ is a period if and only
if $T$ is an integer multiple of $4\pi$. -/
theorem periodic_normalExtremalSU2_zero_iff (φ₀ : ℝ) (q₀ : SU2) (T : ℝ) :
    Function.Periodic (normalExtremalSU2 0 φ₀ q₀) T ↔ ∃ k : ℤ, T = (k : ℝ) * (4 * Real.pi) := by
  constructor
  · intro hper
    have h0 : normalExtremalSU2 0 φ₀ q₀ T = q₀ := by
      simpa [zero_add, normalExtremalSU2_zero] using hper 0
    rw [normalExtremalSU2_mul_left] at h0
    have h1 : normalExtremalSU2 0 φ₀ 1 T = 1 :=
      mul_left_cancel (h0.trans (mul_one q₀).symm)
    have hmat := congrFun₂ (congrArg Subtype.val h1) 0 0
    rw [coe_normalExtremalSU2_zero_theta_one] at hmat
    have hcos : Real.cos (T / 2) = 1 := by
      have hr := congrArg Complex.re hmat
      simpa only [Matrix.of_apply, Matrix.cons_val_zero, Complex.ofReal_re, OneMemClass.coe_one,
        Matrix.one_apply_eq, Complex.one_re] using hr
    obtain ⟨k, hk⟩ := (Real.cos_eq_one_iff (T / 2)).mp hcos
    exact ⟨k, by linarith⟩
  · rintro ⟨k, rfl⟩
    exact (periodic_normalExtremalSU2_zero φ₀ q₀).int_mul k

/-- Minimal positive period $4\pi$: no $T \in (0, 4\pi)$ is a period of
`normalExtremalSU2 0 φ₀ q₀`. -/
theorem not_periodic_normalExtremalSU2_zero_of_mem_Ioo (φ₀ : ℝ) (q₀ : SU2) {T : ℝ}
    (hT : T ∈ Set.Ioo 0 (4 * Real.pi)) :
    ¬ Function.Periodic (normalExtremalSU2 0 φ₀ q₀) T := by
  rw [periodic_normalExtremalSU2_zero_iff]
  rintro ⟨k, rfl⟩
  have hpi : 0 < 4 * Real.pi := by positivity
  rcases le_or_gt k 0 with hk | hk
  · have hkR : (k : ℝ) ≤ 0 := Int.cast_nonpos.mpr hk
    nlinarith [hT.1]
  · have hkR : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hk
    nlinarith [hT.2]

/-! ### 3. Trigonometric Periodicity and Irrational Non-Periodicity -/

private theorem trig_mem_add_int_mul_two_pi {h : ℝ → ℝ}
    (hh : h ∈ ({Real.cos, Real.sin} : Set (ℝ → ℝ))) (x : ℝ) (m : ℤ) :
    h (x + (m : ℝ) * (2 * Real.pi)) = h x := by
  rcases hh with rfl | rfl
  · exact (Real.cos_periodic.int_mul m) x
  · exact (Real.sin_periodic.int_mul m) x

/-- If $v \ne 0$ and $u = k v$ for an integer $k \in \mathbb{Z}$, then $T = \frac{2\pi}{|v|} > 0$
satisfies $f((t + T) u) = f(u t)$ and $g((t + T) v) = g(v t)$ for all
$f, g \in \{\cos, \sin\}$ and $t \in \mathbb{R}$. -/
theorem periodic_trig_of_int_mul {u v : ℝ} (hv : v ≠ 0) (k : ℤ) (hu : u = (k : ℝ) * v) :
    let T := 2 * Real.pi / |v|
    0 < T ∧ ∀ f ∈ ({Real.cos, Real.sin} : Set (ℝ → ℝ)),
      ∀ g ∈ ({Real.cos, Real.sin} : Set (ℝ → ℝ)), ∀ t : ℝ,
      f ((t + T) * u) = f (u * t) ∧ g ((t + T) * v) = g (v * t) := by
  dsimp only
  set T := 2 * Real.pi / |v|
  have hT_pos : 0 < T := div_pos (by positivity) (abs_pos.mpr hv)
  let sv : ℤ := if 0 < v then 1 else -1
  have hsv : v = (sv : ℝ) * |v| := by
    dsimp only [sv]
    split_ifs with hpos
    · simp [abs_of_pos hpos]
    · have hneg : v < 0 := lt_of_le_of_ne (not_lt.mp hpos) hv
      simp [abs_of_neg hneg]
  have hTv : T * v = (sv : ℝ) * (2 * Real.pi) := by
    have habs : |v| ≠ 0 := (abs_pos.mpr hv).ne'
    calc (2 * Real.pi / |v|) * v = (2 * Real.pi / |v|) * ((sv : ℝ) * |v|) := by rw [← hsv]
      _ = (sv : ℝ) * (2 * Real.pi) := by field_simp [habs]
  have hTu : T * u = ((k * sv : ℤ) : ℝ) * (2 * Real.pi) := by
    rw [hu, ← mul_assoc, mul_comm T (k : ℝ), mul_assoc, hTv, Int.cast_mul, mul_assoc]
  refine ⟨hT_pos, fun f hf g hg t ↦ ⟨?_, ?_⟩⟩
  · rw [show (t + T) * u = u * t + T * u by ring, hTu]
    exact trig_mem_add_int_mul_two_pi hf (u * t) (k * sv)
  · rw [show (t + T) * v = v * t + T * v by ring, hTv]
    exact trig_mem_add_int_mul_two_pi hg (v * t) sv

/-- If $v \ne 0$, $n \ne 0$, and $u = \frac{k}{n} v$ for integers $k, n \in \mathbb{Z}$, then
$T = \frac{2 |n| \pi}{|v|} > 0$ satisfies $f((t + T) u) = f(u t)$ and $g((t + T) v) = g(v t)$ for
all $f, g \in \{\cos, \sin\}$ and $t \in \mathbb{R}$. -/
theorem periodic_trig_of_rat_mul {u v : ℝ} (hv : v ≠ 0) {k n : ℤ} (hn : n ≠ 0)
    (hu : u = ((k : ℝ) / (n : ℝ)) * v) :
    let T := (2 * |(n : ℝ)| * Real.pi) / |v|
    0 < T ∧ ∀ f ∈ ({Real.cos, Real.sin} : Set (ℝ → ℝ)),
      ∀ g ∈ ({Real.cos, Real.sin} : Set (ℝ → ℝ)), ∀ t : ℝ,
      f ((t + T) * u) = f (u * t) ∧ g ((t + T) * v) = g (v * t) := by
  dsimp only
  set T := (2 * |(n : ℝ)| * Real.pi) / |v|
  have hnR : (n : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hn
  have hT_pos : 0 < T := by
    have hn_abs : 0 < |(n : ℝ)| := abs_pos.mpr hnR
    have hv_abs : 0 < |v| := abs_pos.mpr hv
    positivity
  let sv : ℤ := if 0 < v then 1 else -1
  have hsv : v = (sv : ℝ) * |v| := by
    dsimp only [sv]
    split_ifs with hpos
    · simp [abs_of_pos hpos]
    · have hneg : v < 0 := lt_of_le_of_ne (not_lt.mp hpos) hv
      simp [abs_of_neg hneg]
  let sn : ℤ := if 0 < n then 1 else -1
  have hsn : |(n : ℝ)| = (sn : ℝ) * (n : ℝ) := by
    dsimp only [sn]
    split_ifs with hpos
    · have hposR : (0 : ℝ) < (n : ℝ) := Int.cast_pos.mpr hpos
      simp [abs_of_pos hposR]
    · have hneg : n < 0 := lt_of_le_of_ne (not_lt.mp hpos) hn
      have hnegR : (n : ℝ) < 0 := Int.cast_lt_zero.mpr hneg
      simp [abs_of_neg hnegR]
  have hTv : T * v = ((sn * n * sv : ℤ) : ℝ) * (2 * Real.pi) := by
    have habs : |v| ≠ 0 := (abs_pos.mpr hv).ne'
    calc ((2 * |(n : ℝ)| * Real.pi) / |v|) * v
        = ((2 * ((sn : ℝ) * (n : ℝ)) * Real.pi) / |v|) * ((sv : ℝ) * |v|) := by rw [← hsv, hsn]
      _ = ((sn * n * sv : ℤ) : ℝ) * (2 * Real.pi) := by
        rw [Int.cast_mul, Int.cast_mul]; field_simp [habs]
  have hTu : T * u = ((k * sn * sv : ℤ) : ℝ) * (2 * Real.pi) := by
    have hTv' : T * (((k : ℝ) / (n : ℝ)) * v) = ((k : ℝ) / (n : ℝ)) * (T * v) := by ring
    rw [hu, hTv', hTv, Int.cast_mul, Int.cast_mul, Int.cast_mul, Int.cast_mul]
    field_simp [hnR]
  refine ⟨hT_pos, fun f hf g hg t ↦ ⟨?_, ?_⟩⟩
  · rw [show (t + T) * u = u * t + T * u by ring, hTu]
    exact trig_mem_add_int_mul_two_pi hf (u * t) (k * sn * sv)
  · rw [show (t + T) * v = v * t + T * v by ring, hTv]
    exact trig_mem_add_int_mul_two_pi hg (v * t) (sn * n * sv)

/-- General two-frequency trigonometric combination
$F(t) = a \cos(u t) + b \cos(v t) + c \sin(u t) + d \sin(v t)$. -/
def twoFreqTrig (a b c d u v t : ℝ) : ℝ :=
  a * Real.cos (u * t) + b * Real.cos (v * t) + c * Real.sin (u * t) + d * Real.sin (v * t)

/-- Definitional unfolding of `twoFreqTrig`. -/
theorem twoFreqTrig_def (a b c d u v t : ℝ) :
    twoFreqTrig a b c d u v t =
      a * Real.cos (u * t) + b * Real.cos (v * t) +
        c * Real.sin (u * t) + d * Real.sin (v * t) := by
  rw [twoFreqTrig]

/-- Simultaneous periodicity of $\cos$ and $\sin$ at frequencies $u$ and $v$ implies periodicity
of `twoFreqTrig a b c d u v`. -/
theorem periodic_twoFreqTrig_of_trig_eq (a b c d : ℝ) {u v T : ℝ}
    (hcos_u : ∀ t : ℝ, Real.cos ((t + T) * u) = Real.cos (u * t))
    (hcos_v : ∀ t : ℝ, Real.cos ((t + T) * v) = Real.cos (v * t))
    (hsin_u : ∀ t : ℝ, Real.sin ((t + T) * u) = Real.sin (u * t))
    (hsin_v : ∀ t : ℝ, Real.sin ((t + T) * v) = Real.sin (v * t)) :
    Function.Periodic (twoFreqTrig a b c d u v) T := by
  intro t
  rw [twoFreqTrig_def, twoFreqTrig_def,
    show u * (t + T) = (t + T) * u by ring,
    show v * (t + T) = (t + T) * v by ring,
    hcos_u t, hcos_v t, hsin_u t, hsin_v t]

/-- Rational frequency relation $u = \frac{k}{n} v$ yields an explicit positive period
$T = \frac{2 |n| \pi}{|v|}$ of `twoFreqTrig a b c d u v` for arbitrary coefficients
$a, b, c, d \in \mathbb{R}$. -/
theorem periodic_twoFreqTrig_of_rat_mul (a b c d : ℝ) {u v : ℝ} (hv : v ≠ 0) {k n : ℤ}
    (hn : n ≠ 0) (hu : u = ((k : ℝ) / (n : ℝ)) * v) :
    let T := (2 * |(n : ℝ)| * Real.pi) / |v|
    0 < T ∧ Function.Periodic (twoFreqTrig a b c d u v) T := by
  obtain ⟨hT_pos, htrig⟩ := periodic_trig_of_rat_mul hv hn hu
  refine ⟨hT_pos, periodic_twoFreqTrig_of_trig_eq a b c d ?_ ?_ ?_ ?_⟩
  · exact fun t ↦ (htrig Real.cos (by simp) Real.cos (by simp) t).1
  · exact fun t ↦ (htrig Real.cos (by simp) Real.cos (by simp) t).2
  · exact fun t ↦ (htrig Real.sin (by simp) Real.sin (by simp) t).1
  · exact fun t ↦ (htrig Real.sin (by simp) Real.sin (by simp) t).2

private theorem periodic_of_hasDerivAt {g g' : ℝ → ℝ} {T : ℝ}
    (hper : Function.Periodic g T) (hd : ∀ t : ℝ, HasDerivAt g (g' t) t) :
    Function.Periodic g' T := fun t ↦
  (((hd (t + T)).comp t ((hasDerivAt_id t).add_const T)).congr_of_eventuallyEq
    (Eventually.of_forall fun s ↦ (hper s).symm) |>.congr_deriv (mul_one _)).unique (hd t)

private theorem hasDerivAt_lin_cos (p w t : ℝ) :
    HasDerivAt (fun s ↦ p * Real.cos (w * s)) (-p * w * Real.sin (w * t)) t := by
  have hw : HasDerivAt (fun s : ℝ ↦ w * s) w t := by
    simpa using (hasDerivAt_id t).const_mul w
  exact (((Real.hasDerivAt_cos (w * t)).comp t hw).const_mul p).congr_deriv (by ring)

private theorem hasDerivAt_mul_sin (p w t : ℝ) :
    HasDerivAt (fun s ↦ p * Real.sin (w * s)) (p * w * Real.cos (w * t)) t := by
  have hw : HasDerivAt (fun s : ℝ ↦ w * s) w t := by
    simpa using (hasDerivAt_id t).const_mul w
  exact (((Real.hasDerivAt_sin (w * t)).comp t hw).const_mul p).congr_deriv (by ring)

private theorem cos_eq_one_of_rot_fixed {p q θ : ℝ} (hpq : 0 < p ^ 2 + q ^ 2)
    (h1 : p * Real.cos θ + q * Real.sin θ = p)
    (h2 : -p * Real.sin θ + q * Real.cos θ = q) :
    Real.cos θ = 1 := by
  have hcomb : (p ^ 2 + q ^ 2) * (Real.cos θ - 1) = 0 := by
    linear_combination p * h1 + q * h2
  rcases mul_eq_zero.mp hcomb with hbad | hcos
  · linarith
  · linarith

private theorem not_periodic_twoFreqTrig_of_pos_sq {a b c d u v α : ℝ}
    (hac : 0 < a ^ 2 + c ^ 2) (hbd : 0 < b ^ 2 + d ^ 2) (hv : v ≠ 0)
    (hα : Irrational α) (hu : u = α * v) :
    ¬ ∃ T : ℝ, T ≠ 0 ∧ Function.Periodic (twoFreqTrig a b c d u v) T := by
  rintro ⟨T, hT, hper0⟩
  let F₀ : ℝ → ℝ := twoFreqTrig a b c d u v
  let F₁ : ℝ → ℝ := fun t ↦
    -a * u * Real.sin (u * t) - b * v * Real.sin (v * t) +
      c * u * Real.cos (u * t) + d * v * Real.cos (v * t)
  let F₂ : ℝ → ℝ := fun t ↦
    -a * u ^ 2 * Real.cos (u * t) - b * v ^ 2 * Real.cos (v * t) -
      c * u ^ 2 * Real.sin (u * t) - d * v ^ 2 * Real.sin (v * t)
  let F₃ : ℝ → ℝ := fun t ↦
    a * u ^ 3 * Real.sin (u * t) + b * v ^ 3 * Real.sin (v * t) -
      c * u ^ 3 * Real.cos (u * t) - d * v ^ 3 * Real.cos (v * t)
  have hd0 (t : ℝ) : HasDerivAt F₀ (F₁ t) t := by
    refine (((hasDerivAt_lin_cos a u t).add (hasDerivAt_lin_cos b v t)).add
      (hasDerivAt_mul_sin c u t) |>.add (hasDerivAt_mul_sin d v t)).congr_of_eventuallyEq
      (Eventually.of_forall fun s ↦ by
        simp only [F₀, twoFreqTrig_def, Pi.add_apply]) |>.congr_deriv ?_
    dsimp only [F₁]; ring
  have hd1 (t : ℝ) : HasDerivAt F₁ (F₂ t) t := by
    refine (((hasDerivAt_mul_sin (-a * u) u t).sub (hasDerivAt_mul_sin (b * v) v t)).add
      (hasDerivAt_lin_cos (c * u) u t) |>.add
      (hasDerivAt_lin_cos (d * v) v t)).congr_of_eventuallyEq
      (Eventually.of_forall fun s ↦ by simp only [F₁, Pi.add_apply, Pi.sub_apply]) |>.congr_deriv ?_
    dsimp only [F₂]; ring
  have hd2 (t : ℝ) : HasDerivAt F₂ (F₃ t) t := by
    refine (((hasDerivAt_lin_cos (-a * u ^ 2) u t).sub
      (hasDerivAt_lin_cos (b * v ^ 2) v t)).sub
      (hasDerivAt_mul_sin (c * u ^ 2) u t) |>.sub
      (hasDerivAt_mul_sin (d * v ^ 2) v t)).congr_of_eventuallyEq
      (Eventually.of_forall fun s ↦ by simp only [F₂, Pi.sub_apply]) |>.congr_deriv ?_
    dsimp only [F₃]; ring
  have hper1 : Function.Periodic F₁ T := periodic_of_hasDerivAt hper0 hd0
  have hper2 : Function.Periodic F₂ T := periodic_of_hasDerivAt hper1 hd1
  have hper3 : Function.Periodic F₃ T := periodic_of_hasDerivAt hper2 hd2
  have e₀ : F₀ T = F₀ 0 := by simpa [zero_add] using hper0 0
  have e₁ : F₁ T = F₁ 0 := by simpa [zero_add] using hper1 0
  have e₂ : F₂ T = F₂ 0 := by simpa [zero_add] using hper2 0
  have e₃ : F₃ T = F₃ 0 := by simpa [zero_add] using hper3 0
  simp only [F₀, twoFreqTrig_def, F₁, F₂, F₃, mul_zero, Real.cos_zero, Real.sin_zero,
    mul_one, add_zero, sub_zero] at e₀ e₁ e₂ e₃
  have hα0 : α ≠ 0 := hα.ne_zero
  have hα1 : α ≠ 1 := by simpa using hα.ne_rat 1
  have hαm1 : α ≠ -1 := by simpa using hα.ne_rat (-1)
  have hu0 : u ≠ 0 := by rw [hu]; exact mul_ne_zero hα0 hv
  have hdiff : v ^ 2 - u ^ 2 ≠ 0 := by
    rw [hu, show v ^ 2 - (α * v) ^ 2 = v ^ 2 * (1 - α) * (1 + α) by ring]
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hv) (sub_ne_zero.mpr hα1.symm))
      (fun h ↦ hαm1 (by linarith))
  have hu_rot1 : a * Real.cos (u * T) + c * Real.sin (u * T) = a := by
    have hc : (v ^ 2 - u ^ 2) * (a * Real.cos (u * T) + c * Real.sin (u * T) - a) = 0 := by
      linear_combination v ^ 2 * e₀ + e₂
    rcases mul_eq_zero.mp hc with hbad | hok
    · exact (hdiff hbad).elim
    · linarith
  have hu_rot2 : -a * Real.sin (u * T) + c * Real.cos (u * T) = c := by
    have hc : ((v ^ 2 - u ^ 2) * u) * (-a * Real.sin (u * T) + c * Real.cos (u * T) - c) = 0 := by
      linear_combination v ^ 2 * e₁ + e₃
    rcases mul_eq_zero.mp hc with hbad | hok
    · exact (mul_ne_zero hdiff hu0 hbad).elim
    · linarith
  have hv_rot1 : b * Real.cos (v * T) + d * Real.sin (v * T) = b := by
    have hc : (v ^ 2 - u ^ 2) * (b * Real.cos (v * T) + d * Real.sin (v * T) - b) = 0 := by
      linear_combination -(u ^ 2 * e₀ + e₂)
    rcases mul_eq_zero.mp hc with hbad | hok
    · exact (hdiff hbad).elim
    · linarith
  have hv_rot2 : -b * Real.sin (v * T) + d * Real.cos (v * T) = d := by
    have hc : ((v ^ 2 - u ^ 2) * v) * (-b * Real.sin (v * T) + d * Real.cos (v * T) - d) = 0 := by
      linear_combination -(u ^ 2 * e₁ + e₃)
    rcases mul_eq_zero.mp hc with hbad | hok
    · exact (mul_ne_zero hdiff hv hbad).elim
    · linarith
  obtain ⟨l, hl⟩ := (Real.cos_eq_one_iff (u * T)).mp (cos_eq_one_of_rot_fixed hac hu_rot1 hu_rot2)
  obtain ⟨m, hm⟩ := (Real.cos_eq_one_iff (v * T)).mp (cos_eq_one_of_rot_fixed hbd hv_rot1 hv_rot2)
  have hvT : v * T ≠ 0 := mul_ne_zero hv hT
  have hmR : (m : ℝ) ≠ 0 := by
    intro hm0
    rw [hm0, zero_mul] at hm
    exact hvT hm.symm
  have hpi : 2 * Real.pi ≠ 0 := by positivity
  have hrel : (l : ℝ) * (2 * Real.pi) = (α * (m : ℝ)) * (2 * Real.pi) := by
    calc (l : ℝ) * (2 * Real.pi) = u * T := hl
      _ = α * (v * T) := by rw [hu, mul_assoc]
      _ = α * ((m : ℝ) * (2 * Real.pi)) := by rw [← hm]
      _ = (α * (m : ℝ)) * (2 * Real.pi) := by ring
  have hl_eq : (l : ℝ) = α * (m : ℝ) := mul_right_cancel₀ hpi hrel
  have hrat : α = (((l : ℚ) / (m : ℚ) : ℚ) : ℝ) := by
    rw [Rat.cast_div, Rat.cast_intCast, Rat.cast_intCast, eq_div_iff hmR]
    exact hl_eq.symm
  exact hα.ne_rat ((l : ℚ) / (m : ℚ)) hrat

/-- Unified irrational-ratio non-periodicity theorem: if $(a, c) \ne (0, 0)$, $(b, d) \ne (0, 0)$,
$v \ne 0$, and $u = \alpha v$ with $\alpha \in \mathbb{R} \setminus \mathbb{Q}$, then
`twoFreqTrig a b c d u v` has no nonzero period $T$. -/
theorem not_periodic_twoFreqTrig_of_irrational {a b c d u v α : ℝ}
    (hac : a ≠ 0 ∨ c ≠ 0) (hbd : b ≠ 0 ∨ d ≠ 0) (hv : v ≠ 0)
    (hα : Irrational α) (hu : u = α * v) :
    ¬ ∃ T : ℝ, T ≠ 0 ∧ Function.Periodic (twoFreqTrig a b c d u v) T := by
  have hac_pos : 0 < a ^ 2 + c ^ 2 := by
    rcases hac with ha | hc
    · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero ha) (sq_nonneg c)
    · exact add_pos_of_nonneg_of_pos (sq_nonneg a) (sq_pos_of_ne_zero hc)
  have hbd_pos : 0 < b ^ 2 + d ^ 2 := by
    rcases hbd with hb | hd
    · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hb) (sq_nonneg d)
    · exact add_pos_of_nonneg_of_pos (sq_nonneg b) (sq_pos_of_ne_zero hd)
  exact not_periodic_twoFreqTrig_of_pos_sq hac_pos hbd_pos hv hα hu

/-- Non-periodicity of $t \mapsto a f(t u) + b g(t v)$ for $f, g \in \{\cos, \sin\}$,
$a \ne 0$, $b \ne 0$, $v \ne 0$, and $u = \alpha v$ with $\alpha$ irrational. -/
theorem not_exists_period_add_trig_of_irrational {a b u v α : ℝ} {f g : ℝ → ℝ}
    (hf : f ∈ ({Real.cos, Real.sin} : Set (ℝ → ℝ)))
    (hg : g ∈ ({Real.cos, Real.sin} : Set (ℝ → ℝ)))
    (ha : a ≠ 0) (hb : b ≠ 0) (hv : v ≠ 0) (hα : Irrational α) (hu : u = α * v) :
    ¬ ∃ T : ℝ, T ≠ 0 ∧ Function.Periodic (fun t ↦ a * f (t * u) + b * g (t * v)) T := by
  rcases hf with rfl | rfl <;> rcases hg with rfl | rfl
  · have hfn : (fun t ↦ a * Real.cos (t * u) + b * Real.cos (t * v)) =
        twoFreqTrig a b 0 0 u v := by
      funext t; rw [twoFreqTrig_def]; ring_nf
    rw [hfn]
    exact not_periodic_twoFreqTrig_of_irrational (Or.inl ha) (Or.inl hb) hv hα hu
  · have hfn : (fun t ↦ a * Real.cos (t * u) + b * Real.sin (t * v)) =
        twoFreqTrig a 0 0 b u v := by
      funext t; rw [twoFreqTrig_def]; ring_nf
    rw [hfn]
    exact not_periodic_twoFreqTrig_of_irrational (Or.inl ha) (Or.inr hb) hv hα hu
  · have hfn : (fun t ↦ a * Real.sin (t * u) + b * Real.cos (t * v)) =
        twoFreqTrig 0 b a 0 u v := by
      funext t; rw [twoFreqTrig_def]; ring_nf
    rw [hfn]
    exact not_periodic_twoFreqTrig_of_irrational (Or.inr ha) (Or.inl hb) hv hα hu
  · have hfn : (fun t ↦ a * Real.sin (t * u) + b * Real.sin (t * v)) =
        twoFreqTrig 0 0 a b u v := by
      funext t; rw [twoFreqTrig_def]; ring_nf
    rw [hfn]
    exact not_periodic_twoFreqTrig_of_irrational (Or.inr ha) (Or.inr hb) hv hα hu

/-- Non-periodicity of $t \mapsto a f(t u) - b g(t v)$ for $f, g \in \{\cos, \sin\}$,
$a \ne 0$, $b \ne 0$, $v \ne 0$, and $u = \alpha v$ with $\alpha$ irrational. -/
theorem not_exists_period_sub_trig_of_irrational {a b u v α : ℝ} {f g : ℝ → ℝ}
    (hf : f ∈ ({Real.cos, Real.sin} : Set (ℝ → ℝ)))
    (hg : g ∈ ({Real.cos, Real.sin} : Set (ℝ → ℝ)))
    (ha : a ≠ 0) (hb : b ≠ 0) (hv : v ≠ 0) (hα : Irrational α) (hu : u = α * v) :
    ¬ ∃ T : ℝ, T ≠ 0 ∧ Function.Periodic (fun t ↦ a * f (t * u) - b * g (t * v)) T := by
  have hfn : (fun t ↦ a * f (t * u) - b * g (t * v)) =
      fun t ↦ a * f (t * u) + (-b) * g (t * v) := funext fun t ↦ by ring
  rw [hfn]
  exact not_exists_period_add_trig_of_irrational hf hg ha (neg_ne_zero.mpr hb) hv hα hu

/-- Non-periodicity of the four-term combination `twoFreqTrig a b c d u v` when $a, b, c, d, v$
are all nonzero and $u = \alpha v$ with $\alpha \in \mathbb{R} \setminus \mathbb{Q}$. -/
theorem not_exists_period_twoFreqTrig_of_irrational {a b c d u v α : ℝ}
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0) (hv : v ≠ 0)
    (hα : Irrational α) (hu : u = α * v) :
    ¬ ∃ T : ℝ, T ≠ 0 ∧ Function.Periodic (twoFreqTrig a b c d u v) T :=
  not_periodic_twoFreqTrig_of_pos_sq
    (add_pos (sq_pos_of_ne_zero ha) (sq_pos_of_ne_zero hc))
    (add_pos (sq_pos_of_ne_zero hb) (sq_pos_of_ne_zero hd))
    hv hα hu

end Papers.arxiv_2607_11592

end
