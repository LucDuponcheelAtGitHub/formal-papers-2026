module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dušan Božić, Anubhav Dwivedi, Mihailo R.
   Jovanović, "From oblique-wave forcing to streak reinforcement: A perturbation-based
   frequency-response framework", arXiv:2602.09137 (v3), https://arxiv.org/abs/2602.09137, DOI:
   https://doi.org/10.1103/sgrw-g148. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_09137.ChannelOperators
public import Papers.arxiv_2602_09137.OrrSommerfeldSquire
public import Papers.arxiv_2602_09137.PerturbationHierarchy

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Oblique-Wave Fields, Streak Fields, and Nonlinear Streak Forcing

Formalization of the `O(ε)` oblique-wave and `O(ε²)` streak velocity representations
(`tab.ow-ss`, `eq.u-eps2`, `eq.psi-u-eps2`) and the exact streamwise/spanwise harmonic averaging
derivation of the nonlinear oblique-to-streak forcing components (`app.stream-const`,
`eq.dpsi-du-eps2`, `eq.dpsi2-du2-2kz`) of Dušan Božić, Anubhav Dwivedi, and Mihailo R.
Jovanović (`arXiv:2602.09137v3`), under standard Lean axioms.

## Main declarations

* Oblique-wave and streak spatial fields (`tab.ow-ss`, `eq.u-eps2`, `eq.psi-u-eps2`):
  `obliqueVelocityField`, `obliqueVelocityField_eq_re_fourierPair`, `streakStreamFn`,
  `streakVelocityField`, `streakCrossVelocityFromPsi`, `streakVelocityFromPsi_partial_div_eq_zero`,
  `isClassicalDivergenceFreeOn_streakVelocityFromPsi`.
* Appendix E nonlinear oblique-to-streak forcing (`eq.dpsi-du-eps2`, `eq.dpsi2-du2-2kz`):
  `obliqueStreakDu2kz`, `obliqueStreakDv2kz`, `obliqueStreakDw2kz`, `obliqueStreakDPsiNum2kz`,
  `streakDPsi2kzL2`, `obliqueVelocityField_nlSelf_streamwiseAvg`,
  `obliqueVelocityField_nlSelf_harmonic2kz`, `obliqueStreakDPsiNum2kz_eq_vorticity_forcing`.

## Source correspondence

* Section 3.1–3.2 (`\label{eq.u-eps2}`, `\label{tab.ow-ss}`, `\label{eq.psi-u-eps2}`) and
  Appendix E (`\label{app.stream-const}`, `\label{eq.dpsi-du-eps2}`, `\label{eq.dpsi2-du2-2kz}`)
  of `arXiv:2602.09137v3`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2602_09137

open Complex Filter MeasureTheory Set TopologicalSpace intervalIntegral
open scoped ContDiff ENNReal InnerProductSpace Interval Topology

/-! ### Section 1: Oblique-Wave and Streak Spatial Fields (`tab.ow-ss`, `eq.u-eps2`) -/

section SpatialFields

/-- Real 3D oblique-wave velocity field `u^{(1)}(x̄, y, z)` (`tab.ow-ss`). -/
def obliqueVelocityField (k_x k_z : ℝ) (uHat vHat wHat : ℝ → ℂ) (xBar y z : ℝ) : Fin 3 → ℝ :=
  ![2 * (uHat y * Complex.exp (Complex.I * (k_x * xBar : ℂ))).re * Real.cos (k_z * z),
    2 * (vHat y * Complex.exp (Complex.I * (k_x * xBar : ℂ))).re * Real.cos (k_z * z),
    -2 * (wHat y * Complex.exp (Complex.I * (k_x * xBar : ℂ))).im * Real.sin (k_z * z)]

/-- Pointwise evaluation formula for `obliqueVelocityField`. -/
@[simp, grind =]
theorem obliqueVelocityField_apply (k_x k_z : ℝ) (uHat vHat wHat : ℝ → ℂ) (xBar y z : ℝ) :
    obliqueVelocityField k_x k_z uHat vHat wHat xBar y z =
      ![2 * (uHat y * Complex.exp (Complex.I * (k_x * xBar : ℂ))).re * Real.cos (k_z * z),
        2 * (vHat y * Complex.exp (Complex.I * (k_x * xBar : ℂ))).re * Real.cos (k_z * z),
        -2 * (wHat y * Complex.exp (Complex.I * (k_x * xBar : ℂ))).im * Real.sin (k_z * z)] :=
  rfl

private lemma exp_i_ofReal (r : ℝ) :
    Complex.exp (Complex.I * (r : ℂ)) = ⟨Real.cos r, Real.sin r⟩ := by
  rw [mul_comm, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  rw [Complex.ext_iff]
  constructor <;>
    simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      mul_zero, mul_one, sub_zero, add_zero, zero_add]

private lemma re_pair_mul_exp_iz (a : ℂ) (θ φ : ℝ) :
    ((a * Complex.exp (Complex.I * (θ : ℂ)) +
      star a * Complex.exp (-Complex.I * (θ : ℂ))) *
      Complex.exp (Complex.I * (φ : ℂ))).re =
    2 * (a * Complex.exp (Complex.I * (θ : ℂ))).re * Real.cos φ := by
  have hc : star a * Complex.exp (-Complex.I * (θ : ℂ)) =
      star (a * Complex.exp (Complex.I * (θ : ℂ))) := by
    rw [star_mul']
    congr 1
    rw [Complex.star_def, ← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal,
      neg_mul]
  set Z : ℂ := a * Complex.exp (Complex.I * (θ : ℂ))
  have hs : Z + star Z = ((2 * Z.re : ℝ) : ℂ) := by apply Complex.ext <;> simp [two_mul]
  rw [hc, hs, exp_i_ofReal]; simp [Complex.mul_re]

private lemma im_pair_mul_exp_iz (a : ℂ) (θ φ : ℝ) :
    ((a * Complex.exp (Complex.I * (θ : ℂ)) +
      (-star a) * Complex.exp (-Complex.I * (θ : ℂ))) *
      Complex.exp (Complex.I * (φ : ℂ))).re =
    -2 * (a * Complex.exp (Complex.I * (θ : ℂ))).im * Real.sin φ := by
  have hc : (-star a) * Complex.exp (-Complex.I * (θ : ℂ)) =
      -star (a * Complex.exp (Complex.I * (θ : ℂ))) := by
    rw [neg_mul, star_mul']
    congr 1
    congr 1
    rw [Complex.star_def, ← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal,
      neg_mul]
  set Z : ℂ := a * Complex.exp (Complex.I * (θ : ℂ))
  have hd : Z + -star Z = Complex.I * ((2 * Z.im : ℝ) : ℂ) := by
    apply Complex.ext <;> simp [two_mul]
  rw [hc, hd, exp_i_ofReal]; simp [Complex.mul_re]

/-- Equivalence between `obliqueVelocityField` and the real part of the `±k_x` Fourier pair
under `u_{-k_x} = conj u_{k_x}`, `v_{-k_x} = conj v_{k_x}`, `w_{-k_x} = -conj w_{k_x}`
(`eq.u-eps2`, `tab.ow-ss`). -/
theorem obliqueVelocityField_eq_re_fourierPair (k_x k_z xBar y z : ℝ)
    (uHat vHat wHat : ℝ → ℂ) (j : Fin 3) :
    let uPlus : ℝ → Fin 3 → ℂ := fun s ↦ ![uHat s, vHat s, wHat s]
    let uMinus : ℝ → Fin 3 → ℂ := fun s ↦ ![star (uHat s), star (vHat s), -star (wHat s)]
    ((uPlus y j * Complex.exp (Complex.I * (k_x * xBar : ℂ)) +
      uMinus y j * Complex.exp (-Complex.I * (k_x * xBar : ℂ))) *
      Complex.exp (Complex.I * (k_z * z : ℂ))).re =
      obliqueVelocityField k_x k_z uHat vHat wHat xBar y z j := by
  intro uPlus uMinus; fin_cases j
  · simpa [uPlus, uMinus] using re_pair_mul_exp_iz (uHat y) (k_x * xBar) (k_z * z)
  · simpa [uPlus, uMinus] using re_pair_mul_exp_iz (vHat y) (k_x * xBar) (k_z * z)
  · simpa [uPlus, uMinus] using im_pair_mul_exp_iz (wHat y) (k_x * xBar) (k_z * z)

/-- Spanwise-harmonic streak stream function `ψ_s^{(2)}(y, z) = ψ_{s, 2k_z}(y) sin(2 k_z z)`
(`eq.psi-u-eps2`). -/
def streakStreamFn (psiS2kz : ℝ → ℝ) (k_z y z : ℝ) : ℝ :=
  psiS2kz y * Real.sin (2 * k_z * z)

/-- Evaluation formula for `streakStreamFn`. -/
@[simp, grind =]
theorem streakStreamFn_apply (psiS2kz : ℝ → ℝ) (k_z y z : ℝ) :
    streakStreamFn psiS2kz k_z y z = psiS2kz y * Real.sin (2 * k_z * z) := rfl

/-- Spanwise-harmonic 3D streak velocity field `(u_s cos(2k_z z), v_s cos(2k_z z), w_s sin(2k_z z))`
(`tab.ow-ss`). -/
def streakVelocityField (uS2kz vS2kz wS2kz : ℝ → ℝ) (k_z y z : ℝ) : Fin 3 → ℝ :=
  ![uS2kz y * Real.cos (2 * k_z * z),
    vS2kz y * Real.cos (2 * k_z * z),
    wS2kz y * Real.sin (2 * k_z * z)]

/-- Evaluation formula for `streakVelocityField`. -/
@[simp, grind =]
theorem streakVelocityField_apply (uS2kz vS2kz wS2kz : ℝ → ℝ) (k_z y z : ℝ) :
    streakVelocityField uS2kz vS2kz wS2kz k_z y z =
      ![uS2kz y * Real.cos (2 * k_z * z),
        vS2kz y * Real.cos (2 * k_z * z),
        wS2kz y * Real.sin (2 * k_z * z)] := rfl

/-- Cross-sectional velocity `(v, w) = (2 k_z ψ(y) cos(2 k_z z), -ψ'(y) sin(2 k_z z))`
associated with `streakStreamFn psi k_z`. -/
def streakCrossVelocityFromPsi (psi : ℝ → ℝ) (k_z y z : ℝ) : ℝ × ℝ :=
  (2 * k_z * psi y * Real.cos (2 * k_z * z), -deriv psi y * Real.sin (2 * k_z * z))

/-- Evaluation formula for `streakCrossVelocityFromPsi`. -/
@[simp, grind =]
theorem streakCrossVelocityFromPsi_apply (psi : ℝ → ℝ) (k_z y z : ℝ) :
    streakCrossVelocityFromPsi psi k_z y z =
      (2 * k_z * psi y * Real.cos (2 * k_z * z), -deriv psi y * Real.sin (2 * k_z * z)) := rfl

/-- Stream-function relation `(v, w) = (∂_z ψ, -∂_y ψ)` for `streakCrossVelocityFromPsi`. -/
theorem streakCrossVelocityFromPsi_eq_deriv (psi : ℝ → ℝ) {k_z y z : ℝ}
    (hpsi : DifferentiableAt ℝ psi y) :
    (deriv (fun z' ↦ streakStreamFn psi k_z y z') z,
      -deriv (fun y' ↦ streakStreamFn psi k_z y' z) y) =
      streakCrossVelocityFromPsi psi k_z y z := by
  ext
  · have hz := (((hasDerivAt_id' z).const_mul (2 * k_z)).sin).const_mul (psi y)
    simpa [streakStreamFn_apply] using hz.deriv.trans (by ring)
  · have hy := hpsi.hasDerivAt.mul_const (Real.sin (2 * k_z * z))
    simp [streakStreamFn_apply, hy.deriv]

/-- Exact partial-derivative divergence-free identity `∂_x u + ∂_y v + ∂_z w = 0` for
`(u_s(y) cos(2k_z z), 2 k_z ψ(y) cos(2k_z z), -ψ'(y) sin(2k_z z))` when `psi` is differentiable at
`y`. -/
theorem streakVelocityFromPsi_partial_div_eq_zero (uS psi : ℝ → ℝ) {k_z x y z : ℝ}
    (hpsi : DifferentiableAt ℝ psi y) :
    deriv (fun _ : ℝ ↦ streakVelocityField uS (fun s ↦ 2 * k_z * psi s)
      (fun s ↦ -deriv psi s) k_z y z 0) x +
    deriv (fun y' ↦ streakVelocityField uS (fun s ↦ 2 * k_z * psi s)
      (fun s ↦ -deriv psi s) k_z y' z 1) y +
    deriv (fun z' ↦ streakVelocityField uS (fun s ↦ 2 * k_z * psi s)
      (fun s ↦ -deriv psi s) k_z y z' 2) z = 0 := by
  have hy := (hpsi.hasDerivAt.const_mul (2 * k_z)).mul_const (Real.cos (2 * k_z * z))
  have hz := (((hasDerivAt_id' z).const_mul (2 * k_z)).sin).const_mul (-deriv psi y)
  simp only [streakVelocityField_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, deriv_const] at hy hz ⊢
  rw [hy.deriv, hz.deriv]; ring

private lemma euclideanFin3_fderiv_div {U0 U1 U2 : EuclideanSpace ℝ (Fin 3) → ℝ}
    {x : EuclideanSpace ℝ (Fin 3)} {d0 d1 d2 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ}
    (h0 : HasFDerivAt U0 d0 x) (h1 : HasFDerivAt U1 d1 x) (h2 : HasFDerivAt U2 d2 x) :
    let U : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun q ↦
      WithLp.toLp 2 ![U0 q, U1 q, U2 q]
    HasFDerivAt U (d0.smulRight (EuclideanSpace.single 0 1) +
      d1.smulRight (EuclideanSpace.single 1 1) +
      d2.smulRight (EuclideanSpace.single 2 1)) x ∧
    TauCeti.PDE.pointwiseDiv U x =
      d0 (EuclideanSpace.single 0 1) + d1 (EuclideanSpace.single 1 1) +
        d2 (EuclideanSpace.single 2 1) := by
  intro U
  have hUeq : U = fun q ↦ U0 q • EuclideanSpace.single (0 : Fin 3) 1 +
      U1 q • EuclideanSpace.single (1 : Fin 3) 1 +
      U2 q • EuclideanSpace.single (2 : Fin 3) 1 := by
    ext q i; fin_cases i <;> simp [U]
  have hfd : HasFDerivAt U (d0.smulRight (EuclideanSpace.single 0 1) +
      d1.smulRight (EuclideanSpace.single 1 1) +
      d2.smulRight (EuclideanSpace.single 2 1)) x := by
    rw [hUeq]
    exact ((h0.smul_const (EuclideanSpace.single 0 1)).add
      (h1.smul_const (EuclideanSpace.single 1 1))).add
      (h2.smul_const (EuclideanSpace.single 2 1))
  refine ⟨hfd, ?_⟩
  rw [TauCeti.PDE.pointwiseDiv_apply, hfd.fderiv]
  change LinearMap.trace ℝ (EuclideanSpace ℝ (Fin 3))
    (((d0.smulRight (EuclideanSpace.single 0 1) + d1.smulRight (EuclideanSpace.single 1 1) +
      d2.smulRight (EuclideanSpace.single 2 1) :
      EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) :
      EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3))) = _
  simp [ContinuousLinearMap.coe_smulRight, LinearMap.trace_smulRight]

/-- 3D classical divergence-freeness `TauCeti.PDE.IsClassicalDivergenceFreeOn` on `Ω ⊆ ℝ³` for the
streamwise-constant streak velocity field reconstructed from `(u_s, ψ)`. -/
theorem isClassicalDivergenceFreeOn_streakVelocityFromPsi (uS psi : ℝ → ℝ) (k_z : ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin 3)))
    (huS : ∀ x ∈ Ω, DifferentiableAt ℝ uS (x 1))
    (hpsi : ∀ x ∈ Ω, DifferentiableAt ℝ psi (x 1))
    (hpsi' : ∀ x ∈ Ω, DifferentiableAt ℝ (deriv psi) (x 1)) :
    TauCeti.PDE.IsClassicalDivergenceFreeOn Ω
      (fun x : EuclideanSpace ℝ (Fin 3) ↦
        WithLp.toLp 2 (streakVelocityField uS (fun s ↦ 2 * k_z * psi s)
          (fun s ↦ -deriv psi s) k_z (x 1) (x 2))) := by
  let p1 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)
  let p2 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)
  have step : ∀ x ∈ Ω, ∃ d0 d1 d2 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ,
      HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 3) ↦
        WithLp.toLp 2 (streakVelocityField uS (fun s ↦ 2 * k_z * psi s)
          (fun s ↦ -deriv psi s) k_z (q 1) (q 2)))
        (d0.smulRight (EuclideanSpace.single 0 1) +
          d1.smulRight (EuclideanSpace.single 1 1) +
          d2.smulRight (EuclideanSpace.single 2 1)) x ∧
      d0 (EuclideanSpace.single 0 1) + d1 (EuclideanSpace.single 1 1) +
        d2 (EuclideanSpace.single 2 1) = 0 := by
    intro x hx
    have hp1 : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 3) ↦ q 1) p1 x :=
      p1.hasFDerivAt
    have hp2 : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 3) ↦ q 2) p2 x :=
      p2.hasFDerivAt
    have hcos : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 3) ↦ Real.cos (2 * k_z * q 2))
        ((-Real.sin (2 * k_z * x 2) * (2 * k_z)) • p2) x :=
      ((hp2.const_mul (2 * k_z)).cos).congr_fderiv (by ext v; simp [p2, smul_smul])
    have hsin : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 3) ↦ Real.sin (2 * k_z * q 2))
        ((Real.cos (2 * k_z * x 2) * (2 * k_z)) • p2) x :=
      ((hp2.const_mul (2 * k_z)).sin).congr_fderiv (by ext v; simp [p2, smul_smul])
    have hu_fd := (huS x hx).hasDerivAt.hasFDerivAt.comp x hp1
    have hp_fd := ((hpsi x hx).hasDerivAt.hasFDerivAt.const_mul (2 * k_z)).comp x hp1
    have hdp_fd := ((hpsi' x hx).hasDerivAt.hasFDerivAt.neg).comp x hp1
    obtain ⟨hfd, -⟩ := euclideanFin3_fderiv_div
      (hu_fd.mul hcos) (hp_fd.mul hcos) (hdp_fd.mul hsin)
    change HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 3) ↦
        WithLp.toLp 2 (streakVelocityField uS (fun s ↦ 2 * k_z * psi s)
          (fun s ↦ -deriv psi s) k_z (q 1) (q 2))) _ x at hfd
    refine ⟨_, _, _, hfd, ?_⟩
    · simp only [add_apply, smul_apply, smul_eq_mul, ContinuousLinearMap.comp_apply, p1, p2]
      simp [EuclideanSpace.proj]; ring
  refine ⟨fun x hx ↦
      (step x hx).choose_spec.choose_spec.choose_spec.1.differentiableAt.differentiableWithinAt,
    fun x hx ↦ ?_⟩
  obtain ⟨d0, d1, d2, hfd, hsum⟩ := step x hx
  rw [TauCeti.PDE.pointwiseDiv_apply, hfd.fderiv]
  change LinearMap.trace ℝ (EuclideanSpace ℝ (Fin 3))
    (((d0.smulRight (EuclideanSpace.single 0 1) + d1.smulRight (EuclideanSpace.single 1 1) +
      d2.smulRight (EuclideanSpace.single 2 1) :
      EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) :
      EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3))) = 0
  simp only [ContinuousLinearMap.toLinearMap_add, LinearMap.map_add,
    ContinuousLinearMap.coe_smulRight, LinearMap.trace_smulRight]
  exact hsum

end SpatialFields

/-! ### Section 2: Appendix E Nonlinear Oblique-to-Streak Forcing (`eq.dpsi-du-eps2`) -/

section AppendixEForcing

/-- Streamwise forcing component `d_{u, 2k_z}^{(2)}(y)` generated by quadratic self-interaction
of `O(ε)` oblique waves (`eq.dpsi2-du2-2kz`). -/
def obliqueStreakDu2kz (k_z : ℝ) (uHat vHat wHat : ℝ → ℂ) (y : ℝ) : ℝ :=
  -deriv (fun s ↦ (uHat s * star (vHat s)).re) y - 2 * k_z * (uHat y * star (wHat y)).im

/-- Evaluation formula for `obliqueStreakDu2kz`. -/
theorem obliqueStreakDu2kz_apply (k_z : ℝ) (uHat vHat wHat : ℝ → ℂ) (y : ℝ) :
    obliqueStreakDu2kz k_z uHat vHat wHat y =
      -deriv (fun s ↦ (uHat s * star (vHat s)).re) y - 2 * k_z * (uHat y * star (wHat y)).im := rfl

/-- Wall-normal forcing component `d_{v, 2k_z}^{(2)}(y)` at the `2 k_z` harmonic (`App. E`). -/
def obliqueStreakDv2kz (k_z : ℝ) (vHat wHat : ℝ → ℂ) (y : ℝ) : ℝ :=
  -deriv (fun s ↦ ‖vHat s‖ ^ 2) y - 2 * k_z * (vHat y * star (wHat y)).im

/-- Evaluation formula for `obliqueStreakDv2kz`. -/
theorem obliqueStreakDv2kz_apply (k_z : ℝ) (vHat wHat : ℝ → ℂ) (y : ℝ) :
    obliqueStreakDv2kz k_z vHat wHat y =
      -deriv (fun s ↦ ‖vHat s‖ ^ 2) y - 2 * k_z * (vHat y * star (wHat y)).im := rfl

/-- Spanwise forcing component `d_{w, 2k_z}^{(2)}(y)` at the `2 k_z` harmonic (`App. E`). -/
def obliqueStreakDw2kz (k_z : ℝ) (vHat wHat : ℝ → ℂ) (y : ℝ) : ℝ :=
  -deriv (fun s ↦ (vHat s * star (wHat s)).im) y - 2 * k_z * ‖wHat y‖ ^ 2

/-- Evaluation formula for `obliqueStreakDw2kz`. -/
theorem obliqueStreakDw2kz_apply (k_z : ℝ) (vHat wHat : ℝ → ℂ) (y : ℝ) :
    obliqueStreakDw2kz k_z vHat wHat y =
      -deriv (fun s ↦ (vHat s * star (wHat s)).im) y - 2 * k_z * ‖wHat y‖ ^ 2 := rfl

/-- Vorticity-streamfunction numerator `Δ_{2k_z} d_{ψ, 2k_z}^{(2)}(y)` (`eq.dpsi2-du2-2kz`). -/
def obliqueStreakDPsiNum2kz (k_z : ℝ) (vHat wHat : ℝ → ℂ) (y : ℝ) : ℝ :=
  (deriv (deriv (fun s ↦ (vHat s * star (wHat s)).im)) y +
    (2 * k_z) ^ 2 * (vHat y * star (wHat y)).im) +
    2 * k_z * deriv (fun s ↦ ‖vHat s‖ ^ 2 + ‖wHat s‖ ^ 2) y

/-- Evaluation formula for `obliqueStreakDPsiNum2kz`. -/
theorem obliqueStreakDPsiNum2kz_apply (k_z : ℝ) (vHat wHat : ℝ → ℂ) (y : ℝ) :
    obliqueStreakDPsiNum2kz k_z vHat wHat y =
      (deriv (deriv (fun s ↦ (vHat s * star (wHat s)).im)) y +
        (2 * k_z) ^ 2 * (vHat y * star (wHat y)).im) +
        2 * k_z * deriv (fun s ↦ ‖vHat s‖ ^ 2 + ‖wHat s‖ ^ 2) y := rfl

/-- Streamwise-constant streamfunction forcing `d_{ψ, 2k_z}^{(2)} = Δ_{2k_z}^{-1} (...)` in
`CrossSectionL2` (`eq.dpsi2-du2-2kz`). -/
def streakDPsi2kzL2 (k_z : ℝ) (dPsiNumL2 : TauCeti.PDE.ChannelStokes.CrossSectionL2) :
    TauCeti.PDE.ChannelStokes.CrossSectionL2 :=
  squireInv (2 * k_z) dPsiNumL2

/-- Evaluation formula for `streakDPsi2kzL2`. -/
theorem streakDPsi2kzL2_apply (k_z : ℝ) (dPsiNumL2 : TauCeti.PDE.ChannelStokes.CrossSectionL2) :
    streakDPsi2kzL2 k_z dPsiNumL2 = squireInv (2 * k_z) dPsiNumL2 := rfl

private lemma avg_trig_quad {k : ℝ} (hk : k ≠ 0) (A B C : ℝ) :
    (k / (2 * Real.pi)) * ∫ x in (0 : ℝ)..(2 * Real.pi / k),
      (A * (Real.cos (k * x) * Real.cos (k * x)) + B * (Real.sin (k * x) * Real.sin (k * x)) +
        C * (Real.cos (k * x) * Real.sin (k * x))) = (A + B) / 2 := by
  have hc2 : ∫ x in (0 : ℝ)..(2 * Real.pi / k), Real.cos (k * x) * Real.cos (k * x) =
      k⁻¹ * Real.pi := by
    have h1 := intervalIntegral.integral_comp_mul_left (fun u ↦ Real.cos u ^ 2) hk
      (a := 0) (b := 2 * Real.pi / k)
    rw [mul_zero, mul_div_cancel₀ _ hk] at h1
    have h2 : ∫ u in (0 : ℝ)..(2 * Real.pi), Real.cos u ^ 2 = Real.pi := by
      rw [integral_cos_sq]; simp [Real.sin_two_pi]
    simp only [← sq]; rw [h1, h2, smul_eq_mul]
  have hs2 : ∫ x in (0 : ℝ)..(2 * Real.pi / k), Real.sin (k * x) * Real.sin (k * x) =
      k⁻¹ * Real.pi := by
    have h1 := intervalIntegral.integral_comp_mul_left (fun u ↦ Real.sin u ^ 2) hk
      (a := 0) (b := 2 * Real.pi / k)
    rw [mul_zero, mul_div_cancel₀ _ hk] at h1
    have h2 : ∫ u in (0 : ℝ)..(2 * Real.pi), Real.sin u ^ 2 = Real.pi := by
      rw [integral_sin_sq]; simp [Real.sin_two_pi]
    simp only [← sq]; rw [h1, h2, smul_eq_mul]
  have hcs : ∫ x in (0 : ℝ)..(2 * Real.pi / k), Real.cos (k * x) * Real.sin (k * x) = 0 := by
    have h1 : ∫ x in (0 : ℝ)..(2 * Real.pi / k), Real.sin (k * x) * Real.cos (k * x) =
        k⁻¹ * ∫ u in (0 : ℝ)..(2 * Real.pi), Real.sin u * Real.cos u := by
      simpa [mul_zero, mul_div_cancel₀ _ hk, smul_eq_mul] using
        (intervalIntegral.integral_comp_mul_left (fun u ↦ Real.sin u * Real.cos u) hk
          (a := 0) (b := 2 * Real.pi / k))
    have h2 : ∫ u in (0 : ℝ)..(2 * Real.pi), Real.sin u * Real.cos u = 0 := by
      rw [integral_sin_mul_cos₁]; simp [Real.sin_two_pi]
    simpa [mul_comm (Real.cos _)] using h1.trans (by rw [h2, mul_zero])
  have i1 : IntervalIntegrable (fun x ↦ A * (Real.cos (k * x) * Real.cos (k * x)))
      volume 0 (2 * Real.pi / k) := (by fun_prop : Continuous _).intervalIntegrable _ _
  have i2 : IntervalIntegrable (fun x ↦ B * (Real.sin (k * x) * Real.sin (k * x)))
      volume 0 (2 * Real.pi / k) := (by fun_prop : Continuous _).intervalIntegrable _ _
  have i3 : IntervalIntegrable (fun x ↦ C * (Real.cos (k * x) * Real.sin (k * x)))
      volume 0 (2 * Real.pi / k) := (by fun_prop : Continuous _).intervalIntegrable _ _
  rw [intervalIntegral.integral_add (i1.add i2) i3, intervalIntegral.integral_add i1 i2,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, hc2, hs2, hcs]
  field_simp [hk, Real.pi_ne_zero]; ring

private lemma avg_re_im_pairs {k : ℝ} (hk : k ≠ 0) (a b : ℂ) :
    ((k / (2 * Real.pi)) * ∫ x in (0 : ℝ)..(2 * Real.pi / k),
      (a * Complex.exp (Complex.I * (k * x : ℂ))).re *
      (b * Complex.exp (Complex.I * (k * x : ℂ))).re = (a * star b).re / 2) ∧
    ((k / (2 * Real.pi)) * ∫ x in (0 : ℝ)..(2 * Real.pi / k),
      (a * Complex.exp (Complex.I * (k * x : ℂ))).re *
      (b * Complex.exp (Complex.I * (k * x : ℂ))).im = -(a * star b).im / 2) ∧
    ((k / (2 * Real.pi)) * ∫ x in (0 : ℝ)..(2 * Real.pi / k),
      (a * Complex.exp (Complex.I * (k * x : ℂ))).im *
      (b * Complex.exp (Complex.I * (k * x : ℂ))).im = (a * star b).re / 2) := by
  have he : ∀ x : ℝ, Complex.exp (Complex.I * (k * x : ℂ)) =
      ⟨Real.cos (k * x), Real.sin (k * x)⟩ := fun x ↦ by
    simpa using exp_i_ofReal (k * x)
  refine ⟨?_, ?_, ?_⟩
  · have hfn : (fun x : ℝ ↦ (a * Complex.exp (Complex.I * (k * x : ℂ))).re *
        (b * Complex.exp (Complex.I * (k * x : ℂ))).re) = fun x ↦
        (a.re * b.re) * (Real.cos (k * x) * Real.cos (k * x)) +
        (a.im * b.im) * (Real.sin (k * x) * Real.sin (k * x)) +
        (-(a.re * b.im) - a.im * b.re) * (Real.cos (k * x) * Real.sin (k * x)) :=
      funext fun x ↦ by rw [he x]; simp only [Complex.mul_re]; ring
    rw [hfn, avg_trig_quad hk]; simp [Complex.mul_re]
  · have hfn : (fun x : ℝ ↦ (a * Complex.exp (Complex.I * (k * x : ℂ))).re *
        (b * Complex.exp (Complex.I * (k * x : ℂ))).im) = fun x ↦
        (a.re * b.im) * (Real.cos (k * x) * Real.cos (k * x)) +
        (-(a.im * b.re)) * (Real.sin (k * x) * Real.sin (k * x)) +
        (a.re * b.re - a.im * b.im) * (Real.cos (k * x) * Real.sin (k * x)) :=
      funext fun x ↦ by rw [he x]; simp only [Complex.mul_re, Complex.mul_im]; ring
    rw [hfn, avg_trig_quad hk]; simp [Complex.mul_im]; ring
  · have hfn : (fun x : ℝ ↦ (a * Complex.exp (Complex.I * (k * x : ℂ))).im *
        (b * Complex.exp (Complex.I * (k * x : ℂ))).im) = fun x ↦
        (a.im * b.im) * (Real.cos (k * x) * Real.cos (k * x)) +
        (a.re * b.re) * (Real.sin (k * x) * Real.sin (k * x)) +
        (a.re * b.im + a.im * b.re) * (Real.cos (k * x) * Real.sin (k * x)) :=
      funext fun x ↦ by rw [he x]; simp only [Complex.mul_im]; ring
    rw [hfn, avg_trig_quad hk]; simp [Complex.mul_re]; ring

private lemma deriv_complex_re {f : ℝ → ℂ} {y : ℝ} (hf : DifferentiableAt ℝ f y) :
    deriv (fun s ↦ (f s).re) y = (deriv f y).re :=
  (Complex.reCLM.hasFDerivAt.comp_hasDerivAt y hf.hasDerivAt).deriv

private lemma deriv_complex_im {f : ℝ → ℂ} {y : ℝ} (hf : DifferentiableAt ℝ f y) :
    deriv (fun s ↦ (f s).im) y = (deriv f y).im :=
  (Complex.imCLM.hasFDerivAt.comp_hasDerivAt y hf.hasDerivAt).deriv

private lemma deriv_complex_star {f : ℝ → ℂ} {y : ℝ} (hf : DifferentiableAt ℝ f y) :
    deriv (fun s ↦ star (f s)) y = star (deriv f y) := by
  simpa [Function.comp_def, Complex.star_def] using
    (Complex.conjCLE.hasFDerivAt.comp_hasDerivAt y hf.hasDerivAt).deriv

private lemma deriv_norm_sq_complex {f : ℝ → ℂ} {y : ℝ} (hf : DifferentiableAt ℝ f y) :
    deriv (fun s ↦ ‖f s‖ ^ 2) y = 2 * (deriv f y * star (f y)).re := by
  have heq : (fun s ↦ ‖f s‖ ^ 2) = fun s ↦ (f s * star (f s)).re := funext fun s ↦ by
    rw [Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]
  have hs : DifferentiableAt ℝ (fun s ↦ star (f s)) y :=
    (Complex.conjCLE.hasFDerivAt.comp_hasDerivAt y hf.hasDerivAt).differentiableAt
  have hmul : HasDerivAt (fun s ↦ f s * star (f s))
      (deriv f y * star (f y) + f y * deriv (fun s ↦ star (f s)) y) y :=
    hf.hasDerivAt.fun_mul hs.hasDerivAt
  rw [heq, deriv_complex_re hmul.differentiableAt, hmul.deriv, deriv_complex_star hf,
    Complex.add_re]
  have hc : (f y * star (deriv f y)).re = (deriv f y * star (f y)).re := by
    simp [mul_comm]
  linarith

private lemma deriv_mul_star_re {f g : ℝ → ℂ} {y : ℝ}
    (hf : DifferentiableAt ℝ f y) (hg : DifferentiableAt ℝ g y) :
    deriv (fun s ↦ (f s * star (g s)).re) y =
      (deriv f y * star (g y)).re + (f y * star (deriv g y)).re := by
  have hs : DifferentiableAt ℝ (fun s ↦ star (g s)) y :=
    (Complex.conjCLE.hasFDerivAt.comp_hasDerivAt y hg.hasDerivAt).differentiableAt
  have hmul : HasDerivAt (fun s ↦ f s * star (g s))
      (deriv f y * star (g y) + f y * deriv (fun s ↦ star (g s)) y) y :=
    hf.hasDerivAt.fun_mul hs.hasDerivAt
  rw [deriv_complex_re hmul.differentiableAt, hmul.deriv, deriv_complex_star hg, Complex.add_re]

private lemma deriv_mul_star_im {f g : ℝ → ℂ} {y : ℝ}
    (hf : DifferentiableAt ℝ f y) (hg : DifferentiableAt ℝ g y) :
    deriv (fun s ↦ (f s * star (g s)).im) y =
      (deriv f y * star (g y)).im + (f y * star (deriv g y)).im := by
  have hs : DifferentiableAt ℝ (fun s ↦ star (g s)) y :=
    (Complex.conjCLE.hasFDerivAt.comp_hasDerivAt y hg.hasDerivAt).differentiableAt
  have hmul : HasDerivAt (fun s ↦ f s * star (g s))
      (deriv f y * star (g y) + f y * deriv (fun s ↦ star (g s)) y) y :=
    hf.hasDerivAt.fun_mul hs.hasDerivAt
  rw [deriv_complex_im hmul.differentiableAt, hmul.deriv, deriv_complex_star hg, Complex.add_im]

private lemma nlSelf_oblique_eval (k_x k_z : ℝ) {uHat vHat wHat : ℝ → ℂ} {xBar y z : ℝ}
    (hu : DifferentiableAt ℝ uHat y) (hv : DifferentiableAt ℝ vHat y)
    (hw : DifferentiableAt ℝ wHat y) :
    let u1 : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun q ↦
      WithLp.toLp 2 (obliqueVelocityField k_x k_z uHat vHat wHat (q 0) (q 1) (q 2))
    let p : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![xBar, y, z]
    let E_x := Complex.exp (Complex.I * (k_x * xBar : ℂ))
    let u0 := 2 * (uHat y * E_x).re * Real.cos (k_z * z)
    let v0 := 2 * (vHat y * E_x).re * Real.cos (k_z * z)
    let w0 := -2 * (wHat y * E_x).im * Real.sin (k_z * z)
    nlSelf u1 p 0 = -(
      u0 * (2 * (Complex.I * (k_x : ℂ) * uHat y * E_x).re * Real.cos (k_z * z)) +
      v0 * (2 * (deriv uHat y * E_x).re * Real.cos (k_z * z)) +
      w0 * (-2 * k_z * (uHat y * E_x).re * Real.sin (k_z * z))) ∧
    nlSelf u1 p 1 = -(
      u0 * (2 * (Complex.I * (k_x : ℂ) * vHat y * E_x).re * Real.cos (k_z * z)) +
      v0 * (2 * (deriv vHat y * E_x).re * Real.cos (k_z * z)) +
      w0 * (-2 * k_z * (vHat y * E_x).re * Real.sin (k_z * z))) ∧
    nlSelf u1 p 2 = -(
      u0 * (-2 * (Complex.I * (k_x : ℂ) * wHat y * E_x).im * Real.sin (k_z * z)) +
      v0 * (-2 * (deriv wHat y * E_x).im * Real.sin (k_z * z)) +
      w0 * (-2 * k_z * (wHat y * E_x).im * Real.cos (k_z * z))) := by
  intro u1 p E_x u0 v0 w0
  let p0 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)
  let p1 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)
  let p2 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)
  have hp0 : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 3) ↦ q 0) p0 p := p0.hasFDerivAt
  have hp1 : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 3) ↦ q 1) p1 p := p1.hasFDerivAt
  have hp2 : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 3) ↦ q 2) p2 p := p2.hasFDerivAt
  have hE : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 3) ↦
      Complex.exp (Complex.I * (k_x * q 0 : ℂ)))
      ((Complex.I * (k_x : ℂ) * E_x) • (Complex.ofRealCLM.comp p0)) p := by
    have hk0 : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 3) ↦ Complex.I * (k_x * q 0 : ℂ))
        ((Complex.I * (k_x : ℂ)) • (Complex.ofRealCLM.comp p0)) p := by
      have hc := ((Complex.ofRealCLM.hasFDerivAt.comp p hp0).const_mul (k_x : ℂ)).const_mul
        Complex.I
      refine hc.congr_fderiv ?_
      ext v
      simp [p0, EuclideanSpace.proj, Complex.real_smul]; ring
    exact hk0.cexp.congr_fderiv <| by
      ext v
      simp [E_x, p, p0, EuclideanSpace.proj]; ring
  have re_fd : ∀ (f : ℝ → ℂ), DifferentiableAt ℝ f y →
      HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 3) ↦
        2 * (f (q 1) * Complex.exp (Complex.I * (k_x * q 0 : ℂ))).re * Real.cos (k_z * q 2))
        (((2 * (Complex.I * (k_x : ℂ) * f y * E_x).re * Real.cos (k_z * z)) • p0) +
         ((2 * (deriv f y * E_x).re * Real.cos (k_z * z)) • p1) +
         ((-2 * k_z * (f y * E_x).re * Real.sin (k_z * z)) • p2)) p := fun f hf ↦ by
    have hf1 := hf.hasFDerivAt.comp p hp1
    have hre := (Complex.reCLM.hasFDerivAt.comp p (hf1.mul hE)).const_mul 2
    have hp2_p : p 2 = z := rfl
    have hp2_q : ∀ q : EuclideanSpace ℝ (Fin 3), p2 q = q 2 := fun _ ↦ rfl
    have hcos : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 3) ↦ Real.cos (k_z * q 2))
        ((-k_z * Real.sin (k_z * z)) • p2) p :=
      ((hp2.const_mul k_z).cos).congr_fderiv <| by
        ext q
        simp only [smul_apply, smul_eq_mul, hp2_q]
        rw [hp2_p]
        ring
    have hfun : (fun q : EuclideanSpace ℝ (Fin 3) ↦
        2 * (f (q 1) * Complex.exp (Complex.I * (k_x * q 0 : ℂ))).re * Real.cos (k_z * q 2)) =
        fun q ↦ (2 * (f (q 1) * Complex.exp (Complex.I * (k_x * q 0 : ℂ))).re) *
          Real.cos (k_z * q 2) := funext fun q ↦ rfl
    rw [hfun]
    exact (hre.mul hcos).congr_fderiv <| by
      ext q
      simp [p0, p1, p2, EuclideanSpace.proj, p, E_x, Complex.mul_re, Complex.mul_im]
      ring
  have im_fd :
      HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 3) ↦
        -2 * (wHat (q 1) * Complex.exp (Complex.I * (k_x * q 0 : ℂ))).im * Real.sin (k_z * q 2))
        (((-2 * (Complex.I * (k_x : ℂ) * wHat y * E_x).im * Real.sin (k_z * z)) • p0) +
         ((-2 * (deriv wHat y * E_x).im * Real.sin (k_z * z)) • p1) +
         ((-2 * k_z * (wHat y * E_x).im * Real.cos (k_z * z)) • p2)) p := by
    have hw1 := hw.hasFDerivAt.comp p hp1
    have him := (Complex.imCLM.hasFDerivAt.comp p (hw1.mul hE)).const_mul (-2)
    have hp2_p : p 2 = z := rfl
    have hp2_q : ∀ q : EuclideanSpace ℝ (Fin 3), p2 q = q 2 := fun _ ↦ rfl
    have hsin : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 3) ↦ Real.sin (k_z * q 2))
        ((k_z * Real.cos (k_z * z)) • p2) p :=
      ((hp2.const_mul k_z).sin).congr_fderiv <| by
        ext q
        simp only [smul_apply, smul_eq_mul, hp2_q]
        rw [hp2_p]
        ring
    have hfun : (fun q : EuclideanSpace ℝ (Fin 3) ↦
        -2 * (wHat (q 1) * Complex.exp (Complex.I * (k_x * q 0 : ℂ))).im * Real.sin (k_z * q 2)) =
        fun q ↦ (-2 * (wHat (q 1) * Complex.exp (Complex.I * (k_x * q 0 : ℂ))).im) *
          Real.sin (k_z * q 2) := funext fun q ↦ rfl
    rw [hfun]
    exact (him.mul hsin).congr_fderiv <| by
      ext q
      simp [p0, p1, p2, EuclideanSpace.proj, p, E_x, Complex.mul_re, Complex.mul_im]
      ring
  obtain ⟨hfd, -⟩ := euclideanFin3_fderiv_div (re_fd uHat hu) (re_fd vHat hv) im_fd
  have hU : fderiv ℝ u1 p = _ := hfd.fderiv
  have hp_eq : u1 p = WithLp.toLp 2 ![u0, v0, w0] := by
    ext i; fin_cases i <;> simp [u1, p, obliqueVelocityField_apply, u0, v0, w0, E_x]
  refine ⟨?_, ?_, ?_⟩ <;>
    · rw [nlSelf_apply, TauCeti.PDE.directionalConvection_apply, hU, hp_eq]
      simp [p0, p1, p2, EuclideanSpace.proj]; ring

/-- Exact Appendix E derivation of the streamwise-averaged quadratic Reynolds stress / advection
forcing from `-(u^{(1)} · ∇) u^{(1)}` (`nlSelf`) of `obliqueVelocityField`: for `k_x ≠ 0`,
`C^2` mode profiles `(uHat, vHat, wHat)`, and Fourier divergence-free condition
`modeDiv (k_x, k_z) ![uHat, vHat, wHat] = 0`, the `(k_x / (2π)) ∫_0^{2π/k_x}` streamwise average
isolates the mean-flow forcing and exact `2 k_z` harmonic streak forcings `(d_u, d_v, d_w)`. -/
theorem obliqueVelocityField_nlSelf_streamwiseAvg {k_x : ℝ} (hkx : k_x ≠ 0) (k_z : ℝ)
    (uHat vHat wHat : ℝ → ℂ)
    (hu : ContDiff ℝ 2 uHat) (hv : ContDiff ℝ 2 vHat) (hw : ContDiff ℝ 2 wHat)
    (hdiv : ∀ y, modeDiv (k_x, k_z) (fun s ↦ ![uHat s, vHat s, wHat s]) y = 0) (y z : ℝ) :
    let u1 : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun q ↦
      WithLp.toLp 2 (obliqueVelocityField k_x k_z uHat vHat wHat (q 0) (q 1) (q 2))
    let avg : (ℝ → ℝ) → ℝ :=
      fun g ↦ (k_x / (2 * Real.pi)) * ∫ xBar in (0 : ℝ)..(2 * Real.pi / k_x), g xBar
    avg (fun xBar ↦ nlSelf u1 (WithLp.toLp 2 ![xBar, y, z]) 0) =
      -deriv (fun s ↦ (uHat s * star (vHat s)).re) y +
        obliqueStreakDu2kz k_z uHat vHat wHat y * Real.cos (2 * k_z * z) ∧
    avg (fun xBar ↦ nlSelf u1 (WithLp.toLp 2 ![xBar, y, z]) 1) =
      -deriv (fun s ↦ ‖vHat s‖ ^ 2) y +
        obliqueStreakDv2kz k_z vHat wHat y * Real.cos (2 * k_z * z) ∧
    avg (fun xBar ↦ nlSelf u1 (WithLp.toLp 2 ![xBar, y, z]) 2) =
      obliqueStreakDw2kz k_z vHat wHat y * Real.sin (2 * k_z * z) := by
  intro u1 avg
  have hu1 := (hu.differentiable (by norm_num)) y
  have hv1 := (hv.differentiable (by norm_num)) y
  have hw1 := (hw.differentiable (by norm_num)) y
  have hdiv_y := hdiv y
  rw [modeDiv_apply] at hdiv_y
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons] at hdiv_y
  have hv_eq : deriv vHat y =
      -Complex.I * (k_x : ℂ) * uHat y - Complex.I * (k_z : ℂ) * wHat y := by
    linear_combination hdiv_y
  have ikx_u_eq : Complex.I * (k_x : ℂ) * uHat y =
      -deriv vHat y - Complex.I * (k_z : ℂ) * wHat y := by linear_combination hdiv_y
  have hc2 : Real.cos (k_z * z) * Real.cos (k_z * z) = (1 + Real.cos (2 * k_z * z)) / 2 := by
    rw [← sq, show 2 * k_z * z = 2 * (k_z * z) by ring, Real.cos_sq]; ring
  have hs2 : Real.sin (k_z * z) * Real.sin (k_z * z) = (1 - Real.cos (2 * k_z * z)) / 2 := by
    have hpy : Real.sin (k_z * z) ^ 2 + Real.cos (k_z * z) ^ 2 = 1 :=
      Real.sin_sq_add_cos_sq (k_z * z)
    linarith [show Real.sin (k_z * z) ^ 2 = Real.sin (k_z * z) * Real.sin (k_z * z) from sq _,
      show Real.cos (k_z * z) ^ 2 = Real.cos (k_z * z) * Real.cos (k_z * z) from sq _, hc2]
  have hcs : Real.cos (k_z * z) * Real.sin (k_z * z) = Real.sin (2 * k_z * z) / 2 := by
    rw [show 2 * k_z * z = 2 * (k_z * z) by ring, Real.sin_two_mul]; ring
  have avg_rr : ∀ (c : ℝ) (a b : ℂ),
      avg (fun xBar : ℝ ↦ c * ((a * Complex.exp (Complex.I * (k_x * xBar : ℂ))).re *
        (b * Complex.exp (Complex.I * (k_x * xBar : ℂ))).re)) = c * ((a * star b).re / 2) :=
    fun c a b ↦ by
      dsimp only [avg]
      rw [intervalIntegral.integral_const_mul, ← mul_assoc, mul_comm _ c, mul_assoc,
        (avg_re_im_pairs hkx a b).1]
  have avg_ri : ∀ (c : ℝ) (a b : ℂ),
      avg (fun xBar : ℝ ↦ c * ((a * Complex.exp (Complex.I * (k_x * xBar : ℂ))).re *
        (b * Complex.exp (Complex.I * (k_x * xBar : ℂ))).im)) = c * (-(a * star b).im / 2) :=
    fun c a b ↦ by
      dsimp only [avg]
      rw [intervalIntegral.integral_const_mul, ← mul_assoc, mul_comm _ c, mul_assoc,
        (avg_re_im_pairs hkx a b).2.1]
  have avg_ii : ∀ (c : ℝ) (a b : ℂ),
      avg (fun xBar : ℝ ↦ c * ((a * Complex.exp (Complex.I * (k_x * xBar : ℂ))).im *
        (b * Complex.exp (Complex.I * (k_x * xBar : ℂ))).im)) = c * ((a * star b).re / 2) :=
    fun c a b ↦ by
      dsimp only [avg]
      rw [intervalIntegral.integral_const_mul, ← mul_assoc, mul_comm _ c, mul_assoc,
        (avg_re_im_pairs hkx a b).2.2]
  have avg_add3 : ∀ {f1 f2 f3 : ℝ → ℝ}, Continuous f1 → Continuous f2 → Continuous f3 →
      avg (fun xBar ↦ -(f1 xBar + f2 xBar + f3 xBar)) = -(avg f1 + avg f2 + avg f3) := by
    intro f1 f2 f3 h1 h2 h3
    dsimp only [avg]
    rw [intervalIntegral.integral_neg, intervalIntegral.integral_add
      ((h1.intervalIntegrable _ _).add (h2.intervalIntegrable _ _)) (h3.intervalIntegrable _ _),
      intervalIntegral.integral_add (h1.intervalIntegrable _ _) (h2.intervalIntegrable _ _)]
    ring
  have h_re_ik : ∀ A : ℂ, (A * star (Complex.I * (k_x : ℂ) * A)).re = 0 := fun A ↦ by
    simp [Complex.mul_re, Complex.mul_im]; ring
  refine ⟨?_, ?_, ?_⟩
  · have hfn : (fun xBar : ℝ ↦ nlSelf u1 (WithLp.toLp 2 ![xBar, y, z]) 0) = fun xBar : ℝ ↦ -(
        (4 * Real.cos (k_z * z) * Real.cos (k_z * z)) *
          ((uHat y * Complex.exp (Complex.I * (k_x * xBar : ℂ))).re *
            (Complex.I * (k_x : ℂ) * uHat y *
              Complex.exp (Complex.I * (k_x * xBar : ℂ))).re) +
        (4 * Real.cos (k_z * z) * Real.cos (k_z * z)) *
          ((vHat y * Complex.exp (Complex.I * (k_x * xBar : ℂ))).re *
            (deriv uHat y * Complex.exp (Complex.I * (k_x * xBar : ℂ))).re) +
        (4 * k_z * Real.sin (k_z * z) * Real.sin (k_z * z)) *
          ((uHat y * Complex.exp (Complex.I * (k_x * xBar : ℂ))).re *
            (wHat y * Complex.exp (Complex.I * (k_x * xBar : ℂ))).im)) :=
      funext fun xBar ↦ by rw [(nlSelf_oblique_eval k_x k_z hu1 hv1 hw1).1]; ring
    rw [hfn, avg_add3 (by fun_prop) (by fun_prop) (by fun_prop), avg_rr, avg_rr, avg_ri,
      h_re_ik (uHat y), zero_div, mul_zero, zero_add]
    have h1 : (vHat y * star (deriv uHat y)).re = (deriv uHat y * star (vHat y)).re := by
      simp [mul_comm]
    have h2 : (uHat y * star (deriv vHat y)).re = -k_z * (uHat y * star (wHat y)).im := by
      rw [hv_eq]
      simp [Complex.mul_re, Complex.mul_im]; ring
    rw [h1, obliqueStreakDu2kz, deriv_mul_star_re hu1 hv1, h2]
    simp only [mul_assoc, hc2, hs2]
    ring
  · have hfn : (fun xBar : ℝ ↦ nlSelf u1 (WithLp.toLp 2 ![xBar, y, z]) 1) = fun xBar : ℝ ↦ -(
        (4 * Real.cos (k_z * z) * Real.cos (k_z * z)) *
          ((uHat y * Complex.exp (Complex.I * (k_x * xBar : ℂ))).re *
            (Complex.I * (k_x : ℂ) * vHat y *
              Complex.exp (Complex.I * (k_x * xBar : ℂ))).re) +
        (4 * Real.cos (k_z * z) * Real.cos (k_z * z)) *
          ((vHat y * Complex.exp (Complex.I * (k_x * xBar : ℂ))).re *
            (deriv vHat y * Complex.exp (Complex.I * (k_x * xBar : ℂ))).re) +
        (4 * k_z * Real.sin (k_z * z) * Real.sin (k_z * z)) *
          ((vHat y * Complex.exp (Complex.I * (k_x * xBar : ℂ))).re *
            (wHat y * Complex.exp (Complex.I * (k_x * xBar : ℂ))).im)) :=
      funext fun xBar ↦ by rw [(nlSelf_oblique_eval k_x k_z hu1 hv1 hw1).2.1]; ring
    rw [hfn, avg_add3 (by fun_prop) (by fun_prop) (by fun_prop), avg_rr, avg_rr, avg_ri]
    have h1 : (uHat y * star (Complex.I * (k_x : ℂ) * vHat y)).re =
        (deriv vHat y * star (vHat y)).re + k_z * (vHat y * star (wHat y)).im := by
      have ha : uHat y * star (Complex.I * (k_x : ℂ) * vHat y) =
          -(Complex.I * (k_x : ℂ) * uHat y) * star (vHat y) := by
        simp only [star_mul', Complex.star_def, Complex.conj_I, Complex.conj_ofReal]; ring
      rw [ha, ikx_u_eq, show -(-deriv vHat y - Complex.I * (k_z : ℂ) * wHat y) * star (vHat y) =
        deriv vHat y * star (vHat y) + Complex.I * (k_z : ℂ) * wHat y * star (vHat y) by ring,
        Complex.add_re]
      simp [Complex.mul_re, Complex.mul_im]; ring
    have h2 : (vHat y * star (deriv vHat y)).re = (deriv vHat y * star (vHat y)).re := by
      simp [mul_comm]
    rw [h1, h2, obliqueStreakDv2kz, deriv_norm_sq_complex hv1]
    simp only [mul_assoc, hc2, hs2]
    ring
  · have hfn : (fun xBar : ℝ ↦ nlSelf u1 (WithLp.toLp 2 ![xBar, y, z]) 2) = fun xBar : ℝ ↦ -(
        (-4 * Real.cos (k_z * z) * Real.sin (k_z * z)) *
          ((uHat y * Complex.exp (Complex.I * (k_x * xBar : ℂ))).re *
            (Complex.I * (k_x : ℂ) * wHat y *
              Complex.exp (Complex.I * (k_x * xBar : ℂ))).im) +
        (-4 * Real.cos (k_z * z) * Real.sin (k_z * z)) *
          ((vHat y * Complex.exp (Complex.I * (k_x * xBar : ℂ))).re *
            (deriv wHat y * Complex.exp (Complex.I * (k_x * xBar : ℂ))).im) +
        (4 * k_z * Real.sin (k_z * z) * Real.cos (k_z * z)) *
          ((wHat y * Complex.exp (Complex.I * (k_x * xBar : ℂ))).im *
            (wHat y * Complex.exp (Complex.I * (k_x * xBar : ℂ))).im)) :=
      funext fun xBar ↦ by rw [(nlSelf_oblique_eval k_x k_z hu1 hv1 hw1).2.2]; ring
    rw [hfn, avg_add3 (by fun_prop) (by fun_prop) (by fun_prop), avg_ri, avg_ri, avg_ii]
    have h1 : (uHat y * star (Complex.I * (k_x : ℂ) * wHat y)).im =
        (deriv vHat y * star (wHat y)).im + k_z * ‖wHat y‖ ^ 2 := by
      have ha : uHat y * star (Complex.I * (k_x : ℂ) * wHat y) =
          -(Complex.I * (k_x : ℂ) * uHat y) * star (wHat y) := by
        simp only [star_mul', Complex.star_def, Complex.conj_I, Complex.conj_ofReal]; ring
      rw [ha, ikx_u_eq, show -(-deriv vHat y - Complex.I * (k_z : ℂ) * wHat y) * star (wHat y) =
        deriv vHat y * star (wHat y) + Complex.I * (k_z : ℂ) * wHat y * star (wHat y) by ring,
        Complex.add_im]
      have hc : (Complex.I * (k_z : ℂ) * wHat y * star (wHat y)).im = k_z * ‖wHat y‖ ^ 2 := by
        rw [mul_assoc, mul_assoc, ← Complex.normSq_eq_norm_sq]
        simp [Complex.mul_im, Complex.mul_re, Complex.normSq_apply]
      rw [hc]
    have hww : (wHat y * star (wHat y)).re = ‖wHat y‖ ^ 2 := by
      rw [Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]
    rw [h1, hww, obliqueStreakDw2kz, deriv_mul_star_im hv1 hw1]
    simp only [mul_assoc, hcs, mul_comm (Real.sin (k_z * z)) (Real.cos (k_z * z))]
    ring

/-- Exact `2 k_z` spanwise-harmonic projection `(k_z / π) ∫_0^{2π/k_z}` isolating
`d_{u, 2k_z}^{(2)}`, `d_{v, 2k_z}^{(2)}`, and `d_{w, 2k_z}^{(2)}` from the streamwise-averaged
`nlSelf` forcing of `obliqueVelocityField` for `k_x ≠ 0` and `k_z ≠ 0`. -/
theorem obliqueVelocityField_nlSelf_harmonic2kz {k_x k_z : ℝ} (hkx : k_x ≠ 0) (hkz : k_z ≠ 0)
    (uHat vHat wHat : ℝ → ℂ)
    (hu : ContDiff ℝ 2 uHat) (hv : ContDiff ℝ 2 vHat) (hw : ContDiff ℝ 2 wHat)
    (hdiv : ∀ y, modeDiv (k_x, k_z) (fun s ↦ ![uHat s, vHat s, wHat s]) y = 0) (y : ℝ) :
    let u1 : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun q ↦
      WithLp.toLp 2 (obliqueVelocityField k_x k_z uHat vHat wHat (q 0) (q 1) (q 2))
    let avgX : (ℝ → ℝ) → ℝ :=
      fun g ↦ (k_x / (2 * Real.pi)) * ∫ xBar in (0 : ℝ)..(2 * Real.pi / k_x), g xBar
    (k_z / Real.pi) * ∫ z in (0 : ℝ)..(2 * Real.pi / k_z),
        avgX (fun xBar ↦ nlSelf u1 (WithLp.toLp 2 ![xBar, y, z]) 0) * Real.cos (2 * k_z * z) =
      obliqueStreakDu2kz k_z uHat vHat wHat y ∧
    (k_z / Real.pi) * ∫ z in (0 : ℝ)..(2 * Real.pi / k_z),
        avgX (fun xBar ↦ nlSelf u1 (WithLp.toLp 2 ![xBar, y, z]) 1) * Real.cos (2 * k_z * z) =
      obliqueStreakDv2kz k_z vHat wHat y ∧
    (k_z / Real.pi) * ∫ z in (0 : ℝ)..(2 * Real.pi / k_z),
        avgX (fun xBar ↦ nlSelf u1 (WithLp.toLp 2 ![xBar, y, z]) 2) * Real.sin (2 * k_z * z) =
      obliqueStreakDw2kz k_z vHat wHat y := by
  intro u1 avgX
  have h2kz : 2 * k_z ≠ 0 := mul_ne_zero two_ne_zero hkz
  have hb : 2 * Real.pi / k_z = 2 * (2 * Real.pi / (2 * k_z)) := by field_simp [hkz]
  have hcos1 : ∫ z in (0 : ℝ)..(2 * Real.pi / k_z), Real.cos (2 * k_z * z) = 0 := by
    have h1 : ∫ z in (0 : ℝ)..(2 * Real.pi / k_z), Real.cos (2 * k_z * z) =
        (2 * k_z)⁻¹ * ∫ u in (0 : ℝ)..(4 * Real.pi), Real.cos u := by
      have hbd : (2 * k_z) * (2 * Real.pi / k_z) = 4 * Real.pi := by field_simp [hkz]; ring
      simpa [mul_zero, hbd, smul_eq_mul] using
        (intervalIntegral.integral_comp_mul_left Real.cos h2kz (a := 0) (b := 2 * Real.pi / k_z))
    rw [h1, integral_cos]
    simp [show (4 * Real.pi : ℝ) = ((4 : ℕ) : ℝ) * Real.pi by norm_num, Real.sin_nat_mul_pi]
  have hz_quad : ∀ A B : ℝ,
      (k_z / Real.pi) * ∫ z in (0 : ℝ)..(2 * Real.pi / k_z),
        (A * (Real.cos (2 * k_z * z) * Real.cos (2 * k_z * z)) +
         B * (Real.sin (2 * k_z * z) * Real.sin (2 * k_z * z))) = A + B := by
    intro A B
    have hq := avg_trig_quad h2kz A B 0
    have hs : (2 * Real.pi / k_z) = 2 * (2 * Real.pi / (2 * k_z)) := hb
    have hc_fn : Continuous fun z ↦ A * (Real.cos (2 * k_z * z) * Real.cos (2 * k_z * z)) +
        B * (Real.sin (2 * k_z * z) * Real.sin (2 * k_z * z)) := by fun_prop
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (hc_fn.intervalIntegrable (μ := volume) 0 (2 * Real.pi / (2 * k_z)))
      (hc_fn.intervalIntegrable (μ := volume) (2 * Real.pi / (2 * k_z)) (2 * Real.pi / k_z))
    have hshift : ∫ z in (2 * Real.pi / (2 * k_z))..(2 * Real.pi / k_z),
        (A * (Real.cos (2 * k_z * z) * Real.cos (2 * k_z * z)) +
         B * (Real.sin (2 * k_z * z) * Real.sin (2 * k_z * z))) =
        ∫ z in (0 : ℝ)..(2 * Real.pi / (2 * k_z)),
          (A * (Real.cos (2 * k_z * z) * Real.cos (2 * k_z * z)) +
           B * (Real.sin (2 * k_z * z) * Real.sin (2 * k_z * z))) := by
      have hc := intervalIntegral.integral_comp_add_right
        (fun z ↦ A * (Real.cos (2 * k_z * z) * Real.cos (2 * k_z * z)) +
          B * (Real.sin (2 * k_z * z) * Real.sin (2 * k_z * z))) (2 * Real.pi / (2 * k_z))
          (a := 0) (b := 2 * Real.pi / (2 * k_z))
      simp only [zero_add, ← two_mul, ← hs] at hc
      rw [← hc]; refine intervalIntegral.integral_congr fun z _ ↦ ?_
      have harg : 2 * k_z * (z + 2 * Real.pi / (2 * k_z)) = 2 * k_z * z + 2 * Real.pi := by
        field_simp [hkz]
      rw [harg, Real.cos_add_two_pi, Real.sin_add_two_pi]
    rw [← hsplit, hshift]
    have hcalc : (k_z / Real.pi) *
        ((∫ z in (0 : ℝ)..(2 * Real.pi / (2 * k_z)),
            A * (Real.cos (2 * k_z * z) * Real.cos (2 * k_z * z)) +
            B * (Real.sin (2 * k_z * z) * Real.sin (2 * k_z * z))) +
         (∫ z in (0 : ℝ)..(2 * Real.pi / (2 * k_z)),
            A * (Real.cos (2 * k_z * z) * Real.cos (2 * k_z * z)) +
            B * (Real.sin (2 * k_z * z) * Real.sin (2 * k_z * z)))) =
        2 * ((2 * k_z / (2 * Real.pi)) *
          ∫ z in (0 : ℝ)..(2 * Real.pi / (2 * k_z)),
            A * (Real.cos (2 * k_z * z) * Real.cos (2 * k_z * z)) +
            B * (Real.sin (2 * k_z * z) * Real.sin (2 * k_z * z)) +
            0 * (Real.cos (2 * k_z * z) * Real.sin (2 * k_z * z))) := by
      simp only [zero_mul, add_zero]; ring
    rw [hcalc, hq]; ring
  have havg := fun z ↦
    obliqueVelocityField_nlSelf_streamwiseAvg hkx k_z uHat vHat wHat hu hv hw hdiv y z
  refine ⟨?_, ?_, ?_⟩
  · have hfn : (fun z ↦ avgX (fun xBar ↦ nlSelf u1 (WithLp.toLp 2 ![xBar, y, z]) 0) *
        Real.cos (2 * k_z * z)) = fun z ↦
        (-deriv (fun s ↦ (uHat s * star (vHat s)).re) y) * Real.cos (2 * k_z * z) +
        (obliqueStreakDu2kz k_z uHat vHat wHat y *
          (Real.cos (2 * k_z * z) * Real.cos (2 * k_z * z)) +
         0 * (Real.sin (2 * k_z * z) * Real.sin (2 * k_z * z))) :=
      funext fun z ↦ by
        have h0 := (havg z).1
        dsimp only at h0
        dsimp only [avgX, u1]
        rw [h0]; ring
    rw [hfn, intervalIntegral.integral_add ((by fun_prop : Continuous _).intervalIntegrable _ _)
        ((by fun_prop : Continuous _).intervalIntegrable _ _),
      intervalIntegral.integral_const_mul, hcos1, mul_zero, zero_add, hz_quad, add_zero]
  · have hfn : (fun z ↦ avgX (fun xBar ↦ nlSelf u1 (WithLp.toLp 2 ![xBar, y, z]) 1) *
        Real.cos (2 * k_z * z)) = fun z ↦
        (-deriv (fun s ↦ ‖vHat s‖ ^ 2) y) * Real.cos (2 * k_z * z) +
        (obliqueStreakDv2kz k_z vHat wHat y * (Real.cos (2 * k_z * z) * Real.cos (2 * k_z * z)) +
         0 * (Real.sin (2 * k_z * z) * Real.sin (2 * k_z * z))) :=
      funext fun z ↦ by
        have h0 := (havg z).2.1
        dsimp only at h0
        dsimp only [avgX, u1]
        rw [h0]; ring
    rw [hfn, intervalIntegral.integral_add ((by fun_prop : Continuous _).intervalIntegrable _ _)
        ((by fun_prop : Continuous _).intervalIntegrable _ _),
      intervalIntegral.integral_const_mul, hcos1, mul_zero, zero_add, hz_quad, add_zero]
  · have hfn : (fun z ↦ avgX (fun xBar ↦ nlSelf u1 (WithLp.toLp 2 ![xBar, y, z]) 2) *
        Real.sin (2 * k_z * z)) = fun z ↦
        0 * (Real.cos (2 * k_z * z) * Real.cos (2 * k_z * z)) +
        obliqueStreakDw2kz k_z vHat wHat y * (Real.sin (2 * k_z * z) * Real.sin (2 * k_z * z)) :=
      funext fun z ↦ by
        have h0 := (havg z).2.2
        dsimp only at h0
        dsimp only [avgX, u1]
        rw [h0]; ring
    rw [hfn, hz_quad, zero_add]

/-- Vorticity-streamfunction forcing identity (`eq.dpsi2-du2-2kz`):
`∂_z (d_{v, 2k_z} cos(2 k_z z)) - ∂_y (d_{w, 2k_z} sin(2 k_z z))` equals
`obliqueStreakDPsiNum2kz * sin(2 k_z z)`. -/
theorem obliqueStreakDPsiNum2kz_eq_vorticity_forcing (k_z : ℝ) (vHat wHat : ℝ → ℂ)
    (hv : ContDiff ℝ 2 vHat) (hw : ContDiff ℝ 2 wHat) (y z : ℝ) :
    deriv (fun z' ↦ obliqueStreakDv2kz k_z vHat wHat y * Real.cos (2 * k_z * z')) z -
    deriv (fun y' ↦ obliqueStreakDw2kz k_z vHat wHat y' * Real.sin (2 * k_z * z)) y =
      obliqueStreakDPsiNum2kz k_z vHat wHat y * Real.sin (2 * k_z * z) := by
  have hstar_w : ContDiff ℝ 2 fun s ↦ star (wHat s) := Complex.conjCLE.contDiff.comp hw
  have hvw_cd : ContDiff ℝ 2 fun s ↦ (vHat s * star (wHat s)).im :=
    Complex.imCLM.contDiff.comp (hv.mul hstar_w)
  have hnorm_v : ContDiff ℝ 2 fun s ↦ ‖vHat s‖ ^ 2 := by
    have heq : (fun s ↦ ‖vHat s‖ ^ 2) = fun s ↦ (vHat s * star (vHat s)).re := funext fun s ↦ by
      rw [Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]
    rw [heq]; exact Complex.reCLM.contDiff.comp (hv.mul (Complex.conjCLE.contDiff.comp hv))
  have hnorm_w : ContDiff ℝ 2 fun s ↦ ‖wHat s‖ ^ 2 := by
    have heq : (fun s ↦ ‖wHat s‖ ^ 2) = fun s ↦ (wHat s * star (wHat s)).re := funext fun s ↦ by
      rw [Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]
    rw [heq]; exact Complex.reCLM.contDiff.comp (hw.mul hstar_w)
  have hd_vw' : DifferentiableAt ℝ (deriv fun s ↦ (vHat s * star (wHat s)).im) y :=
    ((hvw_cd.deriv' (n := 1)).differentiable one_ne_zero) y
  have hd_nw : DifferentiableAt ℝ (fun s ↦ ‖wHat s‖ ^ 2) y :=
    (hnorm_w.differentiable (by norm_num)) y
  have hd_nv : DifferentiableAt ℝ (fun s ↦ ‖vHat s‖ ^ 2) y :=
    (hnorm_v.differentiable (by norm_num)) y
  have hdw_diff : DifferentiableAt ℝ (obliqueStreakDw2kz k_z vHat wHat) y :=
    hd_vw'.neg.sub (hd_nw.const_mul (2 * k_z))
  have hdz := (((hasDerivAt_id' z).const_mul (2 * k_z)).cos).const_mul
    (obliqueStreakDv2kz k_z vHat wHat y)
  have hdy := hdw_diff.hasDerivAt.mul_const (Real.sin (2 * k_z * z))
  have hdw_deriv : deriv (obliqueStreakDw2kz k_z vHat wHat) y =
      -deriv (deriv fun s ↦ (vHat s * star (wHat s)).im) y -
      2 * k_z * deriv (fun s ↦ ‖wHat s‖ ^ 2) y := by
    have hfun : obliqueStreakDw2kz k_z vHat wHat =
        fun s ↦ -(deriv fun t ↦ (vHat t * star (wHat t)).im) s - 2 * k_z * ‖wHat s‖ ^ 2 := rfl
    rw [hfun]
    exact ((hd_vw'.hasDerivAt.neg).sub ((hd_nw.hasDerivAt).const_mul (2 * k_z))).deriv
  rw [hdz.deriv, hdy.deriv, hdw_deriv, obliqueStreakDv2kz, obliqueStreakDPsiNum2kz,
    deriv_fun_add hd_nv hd_nw]
  ring

end AppendixEForcing

end Papers.arxiv_2602_09137

end
