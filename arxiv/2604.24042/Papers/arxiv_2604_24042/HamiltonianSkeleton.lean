module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stephen Wiggins, "Lobe Dynamics,
   Phase-Space Transport, and Non-Adiabatic Leakage Thresholds in the Nonautonomous Kerr-Cat
   Qubit", arXiv:2604.24042 (v1), https://arxiv.org/abs/2604.24042. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Dynamics.Melnikov.AperiodicSection
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2604_24042.Model
public import TauCeti.Geometry.Symplectic.Hamiltonian.Basic
public import TauCeti.Geometry.Symplectic.Hamiltonian.Standard
public import TauCeti.Geometry.Symplectic.StandardCompatible
public import TauCeti.Geometry.Symplectic.SymplecticTransport

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# Undamped Hamiltonian Skeleton, Bounded Lemniscate Geometry, and Homoclinic Orbit

Formalizes Section 3 and the homoclinic / lobe-area calculations of Appendix A.2 of Stephen
Wiggins, *Lobe Dynamics, Phase-Space Transport, and Non-Adiabatic Leakage Thresholds in the
Nonautonomous Kerr-Cat Qubit* (`arXiv:2604.24042v1`) under standard Lean axioms, together with
refutations and exact repairs for three localized discrepancies in the source preprint:

1. **Effective Hamiltonian & undamped pitchfork (`Kerr_cat_qubit_Arxiv.tex:245-285`)**:
   `effectiveHamiltonian Δ K p₀`, smoothness (`ContDiff ℝ ⊤`), Fréchet derivative, equality of
   `TauCeti.stdSymplecticForm.hamiltonianVectorField` with `planarKpoField 0 Δ K p₀`, energy
   conservation, the origin pitchfork (`|p₀| < |Δ|` purely imaginary vs. `|Δ| < p₀`
   `Dynamics.IsPlanarHyperbolicSaddle`), and elliptic centers `undampedCenterPos`/`Neg`.
2. **Symplectic rotated frame & bounded lemniscate (`Kerr_cat_qubit_Arxiv.tex:286-368`)**:
   symplectomorphism `rotatedFrameEquiv`, `rotatedHamiltonian`, centers `(0, ±√(p₀ / K))`, polar
   representation on `(π / 4, 3 π / 4) ∪ (5 π / 4, 7 π / 4)`, and `u.1² + u.2² ≤ 2 p₀ / K`.
3. **Canonical homoclinic orbit and localized source discrepancy repairs
   (`Kerr_cat_qubit_Arxiv.tex:369-397, 1452-1499`)**:
   `canonicalHomoclinic K p₀` solves `H = 0` and `u_h' = X_H(u_h)`, decays exponentially,
   satisfies `Dynamics.IsHomoclinicOrbit`, and has `X_H(u_h t) ≠ 0`.
   * **Note 1 (hardware-frame parity)** (`370-379`): `(x_h(-t), y_h(-t)) = (-y_h(t), -x_h(t))`,
     whereas `y_h(-t) = -y_h(t)` on `H = 0` (`K > 0`) forces `u_h 0 = (0, 0)`.
   * **Note 2 (resonant lobe area)** (`1461`): polar area and negated line integral give
     `p₀ / K ≠ 4 p₀ / (3 K)`.
   * **Note 3 (homoclinic time orientation)** (`1488-1495`):
     `paperHomoclinicAnsatz K p₀ t = canonicalHomoclinic K p₀ (-t)` lies on `H = 0` and vanishes at
     `±∞`, yet solves `u' = -X_H(u)` and has area `+p₀ / K`.
-/

public section

namespace Papers.arxiv_2604_24042

open Filter MeasureTheory Set Topology
open scoped InnerProductSpace

/-! ### 1. Effective Hamiltonian and Undamped Pitchfork Bifurcation -/

section EffectiveHamiltonian

/-- Effective autonomous Hamiltonian `H(x, y) = (Δ/2)(x² + y²) + (K/4)(x² + y²)² + p₀ x y` for
the undamped (`κ = 0`) Kerr-nonlinear parametric oscillator. -/
noncomputable def effectiveHamiltonian (Δ K p₀ : ℝ) (u : ℝ × ℝ) : ℝ :=
  (Δ / 2) * (u.1 ^ 2 + u.2 ^ 2) + (K / 4) * (u.1 ^ 2 + u.2 ^ 2) ^ 2 + p₀ * u.1 * u.2

/-- Defining function equation for `effectiveHamiltonian`. -/
theorem effectiveHamiltonian_def (Δ K p₀ : ℝ) :
    effectiveHamiltonian Δ K p₀ = fun u ↦
      (Δ / 2) * (u.1 ^ 2 + u.2 ^ 2) + (K / 4) * (u.1 ^ 2 + u.2 ^ 2) ^ 2 + p₀ * u.1 * u.2 := by
  unfold effectiveHamiltonian; rfl

/-- Applied evaluation formula for `effectiveHamiltonian`. -/
@[simp]
theorem effectiveHamiltonian_apply (Δ K p₀ : ℝ) (u : ℝ × ℝ) :
    effectiveHamiltonian Δ K p₀ u =
      (Δ / 2) * (u.1 ^ 2 + u.2 ^ 2) + (K / 4) * (u.1 ^ 2 + u.2 ^ 2) ^ 2 + p₀ * u.1 * u.2 := by
  unfold effectiveHamiltonian; rfl

/-- The effective Hamiltonian vanishes at the origin `(0, 0)`. -/
theorem effectiveHamiltonian_zero (Δ K p₀ : ℝ) :
    effectiveHamiltonian Δ K p₀ (0, 0) = 0 := by simp

/-- Inversion symmetry `H(-u) = H(u)` of the effective Hamiltonian. -/
theorem effectiveHamiltonian_neg (Δ K p₀ : ℝ) (u : ℝ × ℝ) :
    effectiveHamiltonian Δ K p₀ (-u) = effectiveHamiltonian Δ K p₀ u := by simp

/-- `effectiveHamiltonian Δ K p₀` is analytic (`ContDiff ℝ ⊤`). -/
theorem contDiff_effectiveHamiltonian (Δ K p₀ : ℝ) :
    ContDiff ℝ ⊤ (effectiveHamiltonian Δ K p₀) := by
  rw [effectiveHamiltonian_def]
  have hr2 : ContDiff ℝ ⊤ (fun u : ℝ × ℝ ↦ u.1 ^ 2 + u.2 ^ 2) :=
    (contDiff_fst.pow 2).add (contDiff_snd.pow 2)
  exact ((contDiff_const.mul hr2).add (contDiff_const.mul (hr2.pow 2))).add
    ((contDiff_const.mul contDiff_fst).mul contDiff_snd)

private lemma hasFDerivAt_sq_sum (u : ℝ × ℝ) :
    HasFDerivAt (fun v : ℝ × ℝ ↦ v.1 ^ 2 + v.2 ^ 2)
      ((2 * u.1) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (2 * u.2) • ContinuousLinearMap.snd ℝ ℝ ℝ) u := by
  refine ((hasFDerivAt_fst.pow 2).add (hasFDerivAt_snd.pow 2)).congr_fderiv ?_
  ext <;> simp

/-- Explicit partial-gradient Fréchet derivative of `effectiveHamiltonian Δ K p₀` at `u`. -/
theorem hasFDerivAt_effectiveHamiltonian (Δ K p₀ : ℝ) (u : ℝ × ℝ) :
    HasFDerivAt (effectiveHamiltonian Δ K p₀)
      ((innerSL ℝ (Δ * u.1 + K * u.1 * (u.1 ^ 2 + u.2 ^ 2) + p₀ * u.2)).coprod
        (innerSL ℝ (Δ * u.2 + K * u.2 * (u.1 ^ 2 + u.2 ^ 2) + p₀ * u.1))) u := by
  rw [effectiveHamiltonian_def]
  have hr2 := hasFDerivAt_sq_sum u
  have hsum := ((hr2.const_mul (Δ / 2)).add ((hr2.pow 2).const_mul (K / 4))).add
    ((hasFDerivAt_fst.const_mul p₀).mul hasFDerivAt_snd)
  refine hsum.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
  simp [coe_innerSL_apply]
  ring

/-- `effectiveHamiltonian Δ K p₀` is everywhere differentiable. -/
theorem differentiableAt_effectiveHamiltonian (Δ K p₀ : ℝ) (u : ℝ × ℝ) :
    DifferentiableAt ℝ (effectiveHamiltonian Δ K p₀) u :=
  (hasFDerivAt_effectiveHamiltonian Δ K p₀ u).differentiableAt

/-- The standard Hamiltonian vector field of `effectiveHamiltonian Δ K p₀` agrees with the
undamped (`κ = 0`) planar KPO vector field `planarKpoField 0 Δ K p₀`. -/
theorem hamiltonianVectorField_effectiveHamiltonian (Δ K p₀ : ℝ) (u : ℝ × ℝ) :
    TauCeti.stdSymplecticForm.hamiltonianVectorField (effectiveHamiltonian Δ K p₀) u =
      planarKpoField 0 Δ K p₀ u := by
  rw [TauCeti.stdSymplecticForm_hamiltonianVectorField (hasFDerivAt_effectiveHamiltonian Δ K p₀ u),
    planarKpoField_apply]
  ext <;> ring

/-- Function-level equality `X_{effectiveHamiltonian Δ K p₀} = planarKpoField 0 Δ K p₀`. -/
theorem hamiltonianVectorField_effectiveHamiltonian_eq (Δ K p₀ : ℝ) :
    TauCeti.stdSymplecticForm.hamiltonianVectorField (effectiveHamiltonian Δ K p₀) =
      planarKpoField 0 Δ K p₀ :=
  funext (hamiltonianVectorField_effectiveHamiltonian Δ K p₀)

/-- Conservation of energy along any local integral curve of `X_{effectiveHamiltonian Δ K p₀}` on
a preconnected set of times `s`. -/
theorem effectiveHamiltonian_const_along_orbitWithin {Δ K p₀ : ℝ} {γ : ℝ → ℝ × ℝ} {s : Set ℝ}
    (hs : IsPreconnected s)
    (hγ : ∀ t ∈ s, HasDerivWithinAt γ
      (TauCeti.stdSymplecticForm.hamiltonianVectorField (effectiveHamiltonian Δ K p₀) (γ t)) s t)
    {t₀ t : ℝ} (ht₀ : t₀ ∈ s) (ht : t ∈ s) :
    effectiveHamiltonian Δ K p₀ (γ t) = effectiveHamiltonian Δ K p₀ (γ t₀) :=
  TauCeti.stdSymplecticForm.apply_eq_of_hasDerivWithinAt_hamiltonianVectorField hs hγ
    (fun r _ ↦ differentiableAt_effectiveHamiltonian Δ K p₀ (γ r)) ht₀ ht

/-- Global energy conservation along any trajectory `γ : ℝ → ℝ × ℝ` of
`X_{effectiveHamiltonian Δ K p₀}`. -/
theorem effectiveHamiltonian_const_along_orbit {Δ K p₀ : ℝ} {γ : ℝ → ℝ × ℝ}
    (hγ : ∀ t : ℝ, HasDerivAt γ
      (TauCeti.stdSymplecticForm.hamiltonianVectorField (effectiveHamiltonian Δ K p₀) (γ t)) t)
    (t t₀ : ℝ) :
    effectiveHamiltonian Δ K p₀ (γ t) = effectiveHamiltonian Δ K p₀ (γ t₀) :=
  effectiveHamiltonian_const_along_orbitWithin isPreconnected_univ
    (fun r _ ↦ (hγ r).hasDerivWithinAt) (mem_univ t₀) (mem_univ t)

private lemma purely_imaginary_of_sq_eq_neg {d : ℝ} (hd : 0 < d) {lam : ℂ}
    (hsq : lam ^ 2 = -((d : ℝ) : ℂ)) :
    lam ^ 2 = -((d : ℝ) : ℂ) ∧ lam.re = 0 ∧ lam.im ≠ 0 := by
  have hre : lam.re ^ 2 - lam.im ^ 2 = -d := by
    have h := congrArg Complex.re hsq
    simpa [sq, Complex.mul_re] using h
  have him : 2 * lam.re * lam.im = 0 := by
    have h := congrArg Complex.im hsq
    simp only [sq, Complex.mul_im, Complex.neg_im, Complex.ofReal_im, neg_zero] at h
    linarith
  have him_ne : lam.im ≠ 0 := by
    intro him0
    rw [him0, zero_pow two_ne_zero, sub_zero] at hre
    linarith [sq_nonneg lam.re]
  have hre0 : lam.re = 0 :=
    (mul_eq_zero.mp him).elim (fun h ↦ by linarith) (fun h ↦ absurd h him_ne)
  exact ⟨hsq, hre0, him_ne⟩

/-- Characteristic root equation `(λ : ℂ)^2 = -(Δ^2 - p₀^2)` for the undamped origin
linearization `kpoOriginJacobian 0 Δ p₀`. -/
theorem undampedOrigin_eigenvalue_sq (Δ p₀ : ℝ) (lam : ℂ) :
    ((kpoOriginJacobian 0 Δ p₀).map Complex.ofReal).charpoly.eval lam = 0 ↔
      lam ^ 2 = -((Δ ^ 2 - p₀ ^ 2 : ℝ) : ℂ) := by
  rw [kpoOriginJacobian_complex_charpoly_eval]
  have h1 : lam ^ 2 + ((0 : ℝ) : ℂ) * lam + ((Δ ^ 2 + (0 / 2) ^ 2 - p₀ ^ 2 : ℝ) : ℂ) =
      lam ^ 2 + ((Δ ^ 2 - p₀ ^ 2 : ℝ) : ℂ) := by
    push_cast; ring
  rw [h1, add_eq_zero_iff_eq_neg]

/-- Below the parametric threshold (`|p₀| < |Δ|`), every complex eigenvalue of the undamped origin
linearization is nonzero and purely imaginary (`lam.re = 0`, `lam.im ≠ 0`). -/
theorem undampedOrigin_purely_imaginary {Δ p₀ : ℝ} (hp : |p₀| < |Δ|) {lam : ℂ}
    (hlam : ((kpoOriginJacobian 0 Δ p₀).map Complex.ofReal).charpoly.eval lam = 0) :
    lam ^ 2 = -((Δ ^ 2 - p₀ ^ 2 : ℝ) : ℂ) ∧ lam.re = 0 ∧ lam.im ≠ 0 := by
  have hlt : p₀ ^ 2 < Δ ^ 2 := by
    rw [← sq_abs p₀, ← sq_abs Δ]
    exact pow_lt_pow_left₀ hp (abs_nonneg p₀) two_ne_zero
  exact purely_imaginary_of_sq_eq_neg (sub_pos.mpr hlt)
    ((undampedOrigin_eigenvalue_sq Δ p₀ lam).mp hlam)

/-- Above the undamped threshold (`|Δ| < p₀`), the origin `(0, 0)` is a planar hyperbolic saddle of
`X_{effectiveHamiltonian Δ K p₀}`. -/
theorem isPlanarHyperbolicSaddle_effectiveHamiltonian_zero {Δ K p₀ : ℝ} (hΔ : |Δ| < p₀) :
    Dynamics.IsPlanarHyperbolicSaddle
      (TauCeti.stdSymplecticForm.hamiltonianVectorField (effectiveHamiltonian Δ K p₀)) (0, 0) := by
  rw [hamiltonianVectorField_effectiveHamiltonian_eq]
  obtain ⟨hfd, hs_neg, hs_pos, _, _, _, ⟨e, _, _, hconj⟩, _⟩ :=
    origin_saddle_undamped (K := K) hΔ
  rw [Dynamics.isPlanarHyperbolicSaddle_iff]
  refine ⟨planarKpoField_zero 0 Δ K p₀, hfd.differentiableAt, e,
    -Real.sqrt (p₀ ^ 2 - Δ ^ 2), Real.sqrt (p₀ ^ 2 - Δ ^ 2), hs_neg, hs_pos, fun v ↦ ?_⟩
  simpa using hconj v

/-- Positive-`x` undamped elliptic center `(√((p₀ - Δ) / (2 K)), -√((p₀ - Δ) / (2 K)))` born in
the pitchfork bifurcation when `K > 0` and `|Δ| < p₀`. -/
noncomputable def undampedCenterPos (Δ K p₀ : ℝ) : ℝ × ℝ :=
  (Real.sqrt ((p₀ - Δ) / (2 * K)), -Real.sqrt ((p₀ - Δ) / (2 * K)))

/-- Negative-`x` undamped elliptic center `-undampedCenterPos Δ K p₀`. -/
noncomputable def undampedCenterNeg (Δ K p₀ : ℝ) : ℝ × ℝ :=
  -undampedCenterPos Δ K p₀

/-- Defining equation for `undampedCenterPos`. -/
theorem undampedCenterPos_def (Δ K p₀ : ℝ) :
    undampedCenterPos Δ K p₀ =
      (Real.sqrt ((p₀ - Δ) / (2 * K)), -Real.sqrt ((p₀ - Δ) / (2 * K))) := by
  unfold undampedCenterPos; rfl

/-- Defining equation for `undampedCenterNeg`. -/
theorem undampedCenterNeg_def (Δ K p₀ : ℝ) :
    undampedCenterNeg Δ K p₀ = -undampedCenterPos Δ K p₀ := by
  unfold undampedCenterNeg; rfl

/-- Explicit coordinate formula for `undampedCenterNeg`. -/
theorem undampedCenterNeg_eq (Δ K p₀ : ℝ) :
    undampedCenterNeg Δ K p₀ =
      (-Real.sqrt ((p₀ - Δ) / (2 * K)), Real.sqrt ((p₀ - Δ) / (2 * K))) := by
  rw [undampedCenterNeg_def, undampedCenterPos_def]
  ext <;> simp

/-- Squared radius `(p₀ - Δ) / K` of `undampedCenterPos` when `0 < K` and `Δ ≤ p₀`. -/
theorem undampedCenterPos_radiusSq {Δ K p₀ : ℝ} (hK : 0 < K) (hΔ : Δ ≤ p₀) :
    (undampedCenterPos Δ K p₀).1 ^ 2 + (undampedCenterPos Δ K p₀).2 ^ 2 = (p₀ - Δ) / K := by
  rw [undampedCenterPos_def]
  dsimp
  have hnn : 0 ≤ (p₀ - Δ) / (2 * K) := div_nonneg (sub_nonneg.mpr hΔ) (by linarith)
  rw [neg_sq, Real.sq_sqrt hnn]
  field_simp [hK.ne']
  ring

/-- `undampedCenterPos` is nonzero when `0 < K` and `Δ < p₀`. -/
theorem undampedCenterPos_ne_zero {Δ K p₀ : ℝ} (hK : 0 < K) (hΔ : Δ < p₀) :
    undampedCenterPos Δ K p₀ ≠ (0, 0) := by
  intro h
  have h1 := congrArg Prod.fst h
  rw [undampedCenterPos_def] at h1
  dsimp at h1
  exact (Real.sqrt_pos.mpr (div_pos (sub_pos.mpr hΔ) (by linarith))).ne' h1

/-- `undampedCenterNeg` is nonzero when `0 < K` and `Δ < p₀`. -/
theorem undampedCenterNeg_ne_zero {Δ K p₀ : ℝ} (hK : 0 < K) (hΔ : Δ < p₀) :
    undampedCenterNeg Δ K p₀ ≠ (0, 0) := by
  rw [undampedCenterNeg_def]
  exact neg_ne_zero.mpr (undampedCenterPos_ne_zero hK hΔ)

/-- `undampedCenterPos` is an equilibrium of `X_{effectiveHamiltonian Δ K p₀}` for `0 < K` and
`Δ ≤ p₀`. -/
theorem hamiltonianVectorField_undampedCenterPos {Δ K p₀ : ℝ} (hK : 0 < K) (hΔ : Δ ≤ p₀) :
    TauCeti.stdSymplecticForm.hamiltonianVectorField (effectiveHamiltonian Δ K p₀)
      (undampedCenterPos Δ K p₀) = (0, 0) := by
  rw [hamiltonianVectorField_effectiveHamiltonian, planarKpoField_apply,
    undampedCenterPos_radiusSq hK hΔ]
  have hy : (undampedCenterPos Δ K p₀).2 = -(undampedCenterPos Δ K p₀).1 := by
    rw [undampedCenterPos_def]
  rw [hy]
  ext <;> dsimp <;> simp only [zero_div, sub_zero, add_zero] <;>
    field_simp [hK.ne'] <;> ring

/-- `undampedCenterNeg` is an equilibrium of `X_{effectiveHamiltonian Δ K p₀}` for `0 < K` and
`Δ ≤ p₀`. -/
theorem hamiltonianVectorField_undampedCenterNeg {Δ K p₀ : ℝ} (hK : 0 < K) (hΔ : Δ ≤ p₀) :
    TauCeti.stdSymplecticForm.hamiltonianVectorField (effectiveHamiltonian Δ K p₀)
      (undampedCenterNeg Δ K p₀) = (0, 0) := by
  rw [undampedCenterNeg_def, hamiltonianVectorField_effectiveHamiltonian, planarKpoField_neg,
    ← hamiltonianVectorField_effectiveHamiltonian, hamiltonianVectorField_undampedCenterPos hK hΔ]
  ext <;> simp

/-- Degenerate common energy `-((p₀ - Δ)^2 / (4 K))` of `undampedCenterPos` and
`undampedCenterNeg`. -/
theorem effectiveHamiltonian_undampedCenterPos {Δ K p₀ : ℝ} (hK : 0 < K) (hΔ : Δ ≤ p₀) :
    effectiveHamiltonian Δ K p₀ (undampedCenterPos Δ K p₀) = -((p₀ - Δ) ^ 2 / (4 * K)) := by
  have hnn : 0 ≤ (p₀ - Δ) / (2 * K) := div_nonneg (sub_nonneg.mpr hΔ) (by linarith)
  have hxy : (undampedCenterPos Δ K p₀).1 * (undampedCenterPos Δ K p₀).2 =
      -((p₀ - Δ) / (2 * K)) := by
    rw [undampedCenterPos_def]; dsimp; rw [mul_neg, ← sq, Real.sq_sqrt hnn]
  rw [effectiveHamiltonian_apply, undampedCenterPos_radiusSq hK hΔ, mul_assoc p₀, hxy]
  field_simp [hK.ne']; ring

/-- `undampedCenterNeg` has the exact same degenerate energy `-((p₀ - Δ)^2 / (4 K))` as
`undampedCenterPos`. -/
theorem effectiveHamiltonian_undampedCenterNeg {Δ K p₀ : ℝ} (hK : 0 < K) (hΔ : Δ ≤ p₀) :
    effectiveHamiltonian Δ K p₀ (undampedCenterNeg Δ K p₀) = -((p₀ - Δ) ^ 2 / (4 * K)) := by
  rw [undampedCenterNeg_def, effectiveHamiltonian_neg,
    effectiveHamiltonian_undampedCenterPos hK hΔ]

/-- At resonance (`Δ = 0`), `undampedCenterPos` coincides with `frozenResonantEqPos 0 K p₀`. -/
theorem undampedCenterPos_zero_detuning {K p₀ : ℝ} (hp₀ : 0 ≤ p₀) :
    undampedCenterPos 0 K p₀ = frozenResonantEqPos 0 K p₀ := by
  rw [undampedCenterPos_def, frozenResonantEqPos_def, frozenResonantRadiusSq_def]
  simp only [sub_zero, zero_div, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    Real.sqrt_sq hp₀, add_zero]
  by_cases hp : p₀ = 0
  · subst hp; simp
  · have hrat : p₀ / (2 * K) = p₀ / K * p₀ / (2 * p₀) := by field_simp [hp]
    ext <;> dsimp <;> rw [hrat]

/-- At resonance (`Δ = 0`), `undampedCenterNeg` coincides with `frozenResonantEqNeg 0 K p₀`. -/
theorem undampedCenterNeg_zero_detuning {K p₀ : ℝ} (hp₀ : 0 ≤ p₀) :
    undampedCenterNeg 0 K p₀ = frozenResonantEqNeg 0 K p₀ := by
  rw [undampedCenterNeg_def, frozenResonantEqNeg_eq_neg, undampedCenterPos_zero_detuning hp₀]

/-- Determinant of `kpoJacobianAt 0 Δ K p₀` at `undampedCenterPos` equals `4 * p₀ * (p₀ - Δ)`. -/
theorem undampedCenterPos_jacobian_det {Δ K p₀ : ℝ} (hK : 0 < K) (hΔ : Δ ≤ p₀) :
    Matrix.det (kpoJacobianAt 0 Δ K p₀ (undampedCenterPos Δ K p₀)) = 4 * p₀ * (p₀ - Δ) := by
  set u := undampedCenterPos Δ K p₀
  have hnn : 0 ≤ (p₀ - Δ) / (2 * K) := div_nonneg (sub_nonneg.mpr hΔ) (by linarith)
  have hx2 : u.1 ^ 2 = (p₀ - Δ) / (2 * K) := by
    simp only [u, undampedCenterPos_def, Real.sq_sqrt hnn]
  have hy2 : u.2 ^ 2 = (p₀ - Δ) / (2 * K) := by
    simp only [u, undampedCenterPos_def, neg_sq, Real.sq_sqrt hnn]
  have hxy : u.1 * u.2 = -((p₀ - Δ) / (2 * K)) := by
    simp only [u, undampedCenterPos_def, mul_neg, ← sq, Real.sq_sqrt hnn]
  rw [kpoJacobianAt_def, Matrix.det_fin_two]; dsimp; simp only [mul_assoc]
  rw [hx2, hy2, hxy]; field_simp [hK.ne']; ring

/-- Determinant of `kpoJacobianAt 0 Δ K p₀` at `undampedCenterNeg` equals `4 * p₀ * (p₀ - Δ)`. -/
theorem undampedCenterNeg_jacobian_det {Δ K p₀ : ℝ} (hK : 0 < K) (hΔ : Δ ≤ p₀) :
    Matrix.det (kpoJacobianAt 0 Δ K p₀ (undampedCenterNeg Δ K p₀)) = 4 * p₀ * (p₀ - Δ) := by
  have hmat : kpoJacobianAt 0 Δ K p₀ (undampedCenterNeg Δ K p₀) =
      kpoJacobianAt 0 Δ K p₀ (undampedCenterPos Δ K p₀) := by
    rw [undampedCenterNeg_def, kpoJacobianAt_def, kpoJacobianAt_def]
    ext i j; fin_cases i <;> fin_cases j <;> simp
  rw [hmat, undampedCenterPos_jacobian_det hK hΔ]

private lemma purely_imaginary_of_trace_zero_det_pos {M : Matrix (Fin 2) (Fin 2) ℝ}
    (htr : M.trace = 0) {d : ℝ} (hdet : M.det = d) (hd : 0 < d) {lam : ℂ}
    (hlam : (M.map Complex.ofReal).charpoly.eval lam = 0) :
    lam ^ 2 = -((d : ℝ) : ℂ) ∧ lam.re = 0 ∧ lam.im ≠ 0 := by
  rw [ODE.isPlanarCharRoot_iff_charpoly, ODE.isPlanarCharRoot_iff,
    ← Matrix.trace_fin_two, htr, ← Matrix.det_fin_two, hdet] at hlam
  simp only [Complex.ofReal_zero, zero_mul, sub_zero] at hlam
  exact purely_imaginary_of_sq_eq_neg hd (add_eq_zero_iff_eq_neg.mp hlam)

/-- Linearization at `undampedCenterPos` for `0 < K` and `|Δ| < p₀`: trace `0`, strictly positive
determinant `4 * p₀ * (p₀ - Δ) > 0`, and purely imaginary nonzero eigenvalues. -/
theorem undampedCenterPos_elliptic {Δ K p₀ : ℝ} (hK : 0 < K) (hΔ : |Δ| < p₀) :
    Matrix.trace (kpoJacobianAt 0 Δ K p₀ (undampedCenterPos Δ K p₀)) = 0 ∧
      0 < Matrix.det (kpoJacobianAt 0 Δ K p₀ (undampedCenterPos Δ K p₀)) ∧
      Matrix.det (kpoJacobianAt 0 Δ K p₀ (undampedCenterPos Δ K p₀)) = 4 * p₀ * (p₀ - Δ) ∧
      ∀ lam : ℂ,
        ((kpoJacobianAt 0 Δ K p₀ (undampedCenterPos Δ K p₀)).map Complex.ofReal).charpoly.eval lam
          = 0 →
        lam ^ 2 = -((4 * p₀ * (p₀ - Δ) : ℝ) : ℂ) ∧ lam.re = 0 ∧ lam.im ≠ 0 := by
  have hp₀_pos : 0 < p₀ := (abs_nonneg Δ).trans_lt hΔ
  have hΔ_lt : Δ < p₀ := (le_abs_self Δ).trans_lt hΔ
  have hdet_eq := undampedCenterPos_jacobian_det hK hΔ_lt.le
  have hdet_pos : 0 < 4 * p₀ * (p₀ - Δ) := mul_pos (by linarith) (sub_pos.mpr hΔ_lt)
  exact ⟨by simp, hdet_eq ▸ hdet_pos, hdet_eq, fun _ hlam ↦
    purely_imaginary_of_trace_zero_det_pos (by simp) hdet_eq hdet_pos hlam⟩

/-- Linearization at `undampedCenterNeg` for `0 < K` and `|Δ| < p₀`: trace `0`, strictly positive
determinant `4 * p₀ * (p₀ - Δ) > 0`, and purely imaginary nonzero eigenvalues. -/
theorem undampedCenterNeg_elliptic {Δ K p₀ : ℝ} (hK : 0 < K) (hΔ : |Δ| < p₀) :
    Matrix.trace (kpoJacobianAt 0 Δ K p₀ (undampedCenterNeg Δ K p₀)) = 0 ∧
      0 < Matrix.det (kpoJacobianAt 0 Δ K p₀ (undampedCenterNeg Δ K p₀)) ∧
      Matrix.det (kpoJacobianAt 0 Δ K p₀ (undampedCenterNeg Δ K p₀)) = 4 * p₀ * (p₀ - Δ) ∧
      ∀ lam : ℂ,
        ((kpoJacobianAt 0 Δ K p₀ (undampedCenterNeg Δ K p₀)).map Complex.ofReal).charpoly.eval lam
          = 0 →
        lam ^ 2 = -((4 * p₀ * (p₀ - Δ) : ℝ) : ℂ) ∧ lam.re = 0 ∧ lam.im ≠ 0 := by
  have hp₀_pos : 0 < p₀ := (abs_nonneg Δ).trans_lt hΔ
  have hΔ_lt : Δ < p₀ := (le_abs_self Δ).trans_lt hΔ
  have hdet_eq := undampedCenterNeg_jacobian_det hK hΔ_lt.le
  have hdet_pos : 0 < 4 * p₀ * (p₀ - Δ) := mul_pos (by linarith) (sub_pos.mpr hΔ_lt)
  exact ⟨by simp, hdet_eq ▸ hdet_pos, hdet_eq, fun _ hlam ↦
    purely_imaginary_of_trace_zero_det_pos (by simp) hdet_eq hdet_pos hlam⟩

end EffectiveHamiltonian

/-! ### 2. Symplectic Rotated Frame and Bounded Lemniscate Topology -/

section RotatedFrameAndLemniscate

/-- Continuous linear equivalence `(x, y) ↦ ((x + y) / √2, (-x + y) / √2)` mapping the physical
hardware frame `(x, y)` to the symplectic rotated frame `(X, Y)`. -/
noncomputable def rotatedFrameEquiv : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) :=
  let s : ℝ := 1 / Real.sqrt 2
  let fwd : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ match i, j with
    | 0, 0 => s | 0, 1 => s | 1, 0 => -s | 1, 1 => s
  let inv : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ match i, j with
    | 0, 0 => s | 0, 1 => -s | 1, 0 => s | 1, 1 => s
  ContinuousLinearEquiv.equivOfInverse (ODE.prodMatrixCLM fwd) (ODE.prodMatrixCLM inv)
    (fun u ↦ by
      have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      simp only [ODE.prodMatrixCLM_apply, Matrix.of_apply, fwd, inv, s]
      ext <;> dsimp
      · calc (1 / Real.sqrt 2) * (1 / Real.sqrt 2 * u.1 + 1 / Real.sqrt 2 * u.2) +
              -(1 / Real.sqrt 2) * (-(1 / Real.sqrt 2) * u.1 + 1 / Real.sqrt 2 * u.2)
            = (2 / Real.sqrt 2 ^ 2) * u.1 := by ring
          _ = u.1 := by rw [hs2]; norm_num
      · calc (1 / Real.sqrt 2) * (1 / Real.sqrt 2 * u.1 + 1 / Real.sqrt 2 * u.2) +
              (1 / Real.sqrt 2) * (-(1 / Real.sqrt 2) * u.1 + 1 / Real.sqrt 2 * u.2)
            = (2 / Real.sqrt 2 ^ 2) * u.2 := by ring
          _ = u.2 := by rw [hs2]; norm_num)
    (fun U ↦ by
      have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      simp only [ODE.prodMatrixCLM_apply, Matrix.of_apply, fwd, inv, s]
      ext <;> dsimp
      · calc (1 / Real.sqrt 2) * (1 / Real.sqrt 2 * U.1 + -(1 / Real.sqrt 2) * U.2) +
              (1 / Real.sqrt 2) * (1 / Real.sqrt 2 * U.1 + 1 / Real.sqrt 2 * U.2)
            = (2 / Real.sqrt 2 ^ 2) * U.1 := by ring
          _ = U.1 := by rw [hs2]; norm_num
      · calc -(1 / Real.sqrt 2) * (1 / Real.sqrt 2 * U.1 + -(1 / Real.sqrt 2) * U.2) +
              (1 / Real.sqrt 2) * (1 / Real.sqrt 2 * U.1 + 1 / Real.sqrt 2 * U.2)
            = (2 / Real.sqrt 2 ^ 2) * U.2 := by ring
          _ = U.2 := by rw [hs2]; norm_num)

/-- Evaluation formula for `rotatedFrameEquiv`. -/
@[simp]
theorem rotatedFrameEquiv_apply (u : ℝ × ℝ) :
    rotatedFrameEquiv u = ((u.1 + u.2) / Real.sqrt 2, (-u.1 + u.2) / Real.sqrt 2) := by
  change (ODE.prodMatrixCLM _) u = _; rw [ODE.prodMatrixCLM_apply]; ext <;> dsimp <;> ring

/-- Inverse evaluation formula for `rotatedFrameEquiv`. -/
@[simp]
theorem rotatedFrameEquiv_symm_apply (U : ℝ × ℝ) :
    rotatedFrameEquiv.symm U = ((U.1 - U.2) / Real.sqrt 2, (U.1 + U.2) / Real.sqrt 2) := by
  change (ODE.prodMatrixCLM _) U = _; rw [ODE.prodMatrixCLM_apply]; ext <;> dsimp <;> ring

/-- Defining function equation for `rotatedFrameEquiv`. -/
theorem rotatedFrameEquiv_def :
    (rotatedFrameEquiv : (ℝ × ℝ) → (ℝ × ℝ)) = fun u ↦
      ((u.1 + u.2) / Real.sqrt 2, (-u.1 + u.2) / Real.sqrt 2) :=
  funext rotatedFrameEquiv_apply

/-- `rotatedFrameEquiv` preserves the squared Euclidean radius `x² + y²`. -/
theorem rotatedFrameEquiv_sq_sum (u : ℝ × ℝ) :
    (rotatedFrameEquiv u).1 ^ 2 + (rotatedFrameEquiv u).2 ^ 2 = u.1 ^ 2 + u.2 ^ 2 := by
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  rw [rotatedFrameEquiv_apply]; dsimp
  calc ((u.1 + u.2) / Real.sqrt 2) ^ 2 + ((-u.1 + u.2) / Real.sqrt 2) ^ 2
      = (2 * (u.1 ^ 2 + u.2 ^ 2)) / Real.sqrt 2 ^ 2 := by ring
    _ = u.1 ^ 2 + u.2 ^ 2 := by rw [hs2]; ring

/-- `rotatedFrameEquiv.symm` preserves the squared Euclidean radius `X² + Y²`. -/
theorem rotatedFrameEquiv_symm_sq_sum (U : ℝ × ℝ) :
    (rotatedFrameEquiv.symm U).1 ^ 2 + (rotatedFrameEquiv.symm U).2 ^ 2 = U.1 ^ 2 + U.2 ^ 2 := by
  have h := (rotatedFrameEquiv_sq_sum (rotatedFrameEquiv.symm U)).symm
  rwa [ContinuousLinearEquiv.apply_symm_apply] at h

/-- `rotatedFrameEquiv` is an orthogonal isometry for `Dynamics.euclidNorm2D`. -/
theorem euclidNorm2D_rotatedFrameEquiv (u : ℝ × ℝ) :
    Dynamics.euclidNorm2D (rotatedFrameEquiv u) = Dynamics.euclidNorm2D u := by
  rw [Dynamics.euclidNorm2D_def, Dynamics.euclidNorm2D_def, rotatedFrameEquiv_sq_sum]

/-- `rotatedFrameEquiv` is a linear symplectomorphism with respect to
`TauCeti.stdSymplecticForm`. -/
theorem isSymplectomorphism_rotatedFrameEquiv :
    TauCeti.SymplecticForm.IsSymplectomorphism TauCeti.stdSymplecticForm TauCeti.stdSymplecticForm
      rotatedFrameEquiv.toLinearEquiv := by
  rw [TauCeti.SymplecticForm.isSymplectomorphism_iff]
  intro u w
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  simp only [ContinuousLinearEquiv.coe_toLinearEquiv, rotatedFrameEquiv_apply,
    TauCeti.stdSymplecticForm_apply, RCLike.inner_apply, conj_trivial]
  calc ((-w.1 + w.2) / Real.sqrt 2) * ((u.1 + u.2) / Real.sqrt 2) -
        ((w.1 + w.2) / Real.sqrt 2) * ((-u.1 + u.2) / Real.sqrt 2)
      = (2 * (w.2 * u.1 - w.1 * u.2)) / Real.sqrt 2 ^ 2 := by ring
    _ = w.2 * u.1 - w.1 * u.2 := by rw [hs2]; ring

/-- Decoupled resonant (`Δ = 0`) Hamiltonian `H(X, Y) = (K/4)(X² + Y²)² + (p₀/2)(X² - Y²)` in
rotated coordinates. -/
noncomputable def rotatedHamiltonian (K p₀ : ℝ) (U : ℝ × ℝ) : ℝ :=
  (K / 4) * (U.1 ^ 2 + U.2 ^ 2) ^ 2 + (p₀ / 2) * (U.1 ^ 2 - U.2 ^ 2)

/-- Defining function equation for `rotatedHamiltonian`. -/
theorem rotatedHamiltonian_def (K p₀ : ℝ) :
    rotatedHamiltonian K p₀ = fun U ↦
      (K / 4) * (U.1 ^ 2 + U.2 ^ 2) ^ 2 + (p₀ / 2) * (U.1 ^ 2 - U.2 ^ 2) := by
  unfold rotatedHamiltonian; rfl

/-- Applied evaluation formula for `rotatedHamiltonian`. -/
@[simp]
theorem rotatedHamiltonian_apply (K p₀ : ℝ) (U : ℝ × ℝ) :
    rotatedHamiltonian K p₀ U =
      (K / 4) * (U.1 ^ 2 + U.2 ^ 2) ^ 2 + (p₀ / 2) * (U.1 ^ 2 - U.2 ^ 2) := by
  unfold rotatedHamiltonian; rfl

/-- `effectiveHamiltonian 0 K p₀` pulls back along `rotatedFrameEquiv.symm` to
`rotatedHamiltonian K p₀`. -/
theorem effectiveHamiltonian_rotated (K p₀ : ℝ) (U : ℝ × ℝ) :
    effectiveHamiltonian 0 K p₀ (rotatedFrameEquiv.symm U) = rotatedHamiltonian K p₀ U := by
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hxy : (rotatedFrameEquiv.symm U).1 * (rotatedFrameEquiv.symm U).2 =
      (U.1 ^ 2 - U.2 ^ 2) / 2 := by
    rw [rotatedFrameEquiv_symm_apply]; dsimp
    calc ((U.1 - U.2) / Real.sqrt 2) * ((U.1 + U.2) / Real.sqrt 2)
        = (U.1 ^ 2 - U.2 ^ 2) / Real.sqrt 2 ^ 2 := by ring
      _ = (U.1 ^ 2 - U.2 ^ 2) / 2 := by rw [hs2]
  rw [effectiveHamiltonian_apply, rotatedFrameEquiv_symm_sq_sum, mul_assoc p₀, hxy,
    rotatedHamiltonian_apply]; ring

/-- `effectiveHamiltonian 0 K p₀ u` equals `rotatedHamiltonian K p₀ (rotatedFrameEquiv u)`. -/
theorem effectiveHamiltonian_eq_rotated (K p₀ : ℝ) (u : ℝ × ℝ) :
    effectiveHamiltonian 0 K p₀ u = rotatedHamiltonian K p₀ (rotatedFrameEquiv u) := by
  have h := effectiveHamiltonian_rotated K p₀ (rotatedFrameEquiv u)
  rwa [ContinuousLinearEquiv.symm_apply_apply] at h

/-- Explicit Fréchet derivative of `rotatedHamiltonian K p₀` at `U`. -/
theorem hasFDerivAt_rotatedHamiltonian (K p₀ : ℝ) (U : ℝ × ℝ) :
    HasFDerivAt (rotatedHamiltonian K p₀)
      ((innerSL ℝ (K * U.1 * (U.1 ^ 2 + U.2 ^ 2) + p₀ * U.1)).coprod
        (innerSL ℝ (K * U.2 * (U.1 ^ 2 + U.2 ^ 2) - p₀ * U.2))) U := by
  rw [rotatedHamiltonian_def]
  have hr2 := hasFDerivAt_sq_sum U
  have hdiff : HasFDerivAt (fun V : ℝ × ℝ ↦ V.1 ^ 2 - V.2 ^ 2)
      ((2 * U.1) • ContinuousLinearMap.fst ℝ ℝ ℝ -
        (2 * U.2) • ContinuousLinearMap.snd ℝ ℝ ℝ) U := by
    refine ((hasFDerivAt_fst.pow 2).sub (hasFDerivAt_snd.pow 2)).congr_fderiv ?_
    ext <;> simp
  refine (((hr2.pow 2).const_mul (K / 4)).add
    (hdiff.const_mul (p₀ / 2))).congr_fderiv (ContinuousLinearMap.ext fun V ↦ ?_)
  simp [coe_innerSL_apply]
  ring

/-- Explicit Hamiltonian vector field of `rotatedHamiltonian K p₀` at `U`. -/
theorem hamiltonianVectorField_rotatedHamiltonian (K p₀ : ℝ) (U : ℝ × ℝ) :
    TauCeti.stdSymplecticForm.hamiltonianVectorField (rotatedHamiltonian K p₀) U =
      (K * U.2 * (U.1 ^ 2 + U.2 ^ 2) - p₀ * U.2,
        -(K * U.1 * (U.1 ^ 2 + U.2 ^ 2) + p₀ * U.1)) := by
  rw [TauCeti.stdSymplecticForm_hamiltonianVectorField (hasFDerivAt_rotatedHamiltonian K p₀ U)]

/-- Upper rotated coherent-state center `(0, √(p₀ / K))`. -/
noncomputable def rotatedCenterPos (K p₀ : ℝ) : ℝ × ℝ := (0, Real.sqrt (p₀ / K))

/-- Lower rotated coherent-state center `(0, -√(p₀ / K))`. -/
noncomputable def rotatedCenterNeg (K p₀ : ℝ) : ℝ × ℝ := (0, -Real.sqrt (p₀ / K))

/-- Defining equation for `rotatedCenterPos`. -/
theorem rotatedCenterPos_def (K p₀ : ℝ) :
    rotatedCenterPos K p₀ = (0, Real.sqrt (p₀ / K)) := by unfold rotatedCenterPos; rfl

/-- Defining equation for `rotatedCenterNeg`. -/
theorem rotatedCenterNeg_def (K p₀ : ℝ) :
    rotatedCenterNeg K p₀ = (0, -Real.sqrt (p₀ / K)) := by unfold rotatedCenterNeg; rfl

/-- The upper rotated center `(0, √(p₀ / K))` maps back to `(-√(p₀ / (2 K)), √(p₀ / (2 K)))`. -/
theorem rotatedFrameEquiv_symm_rotatedCenterPos (K p₀ : ℝ) :
    rotatedFrameEquiv.symm (rotatedCenterPos K p₀) =
      (-Real.sqrt (p₀ / (2 * K)), Real.sqrt (p₀ / (2 * K))) := by
  rw [rotatedCenterPos_def, rotatedFrameEquiv_symm_apply]; dsimp
  have hs : Real.sqrt (p₀ / K) / Real.sqrt 2 = Real.sqrt (p₀ / (2 * K)) := by
    rw [← Real.sqrt_div' (p₀ / K) (by norm_num), div_div, mul_comm K 2]
  ext <;> dsimp
  · rw [zero_sub, neg_div, hs]
  · rw [zero_add, hs]

/-- The lower rotated center `(0, -√(p₀ / K))` maps back to `(√(p₀ / (2 K)), -√(p₀ / (2 K)))`. -/
theorem rotatedFrameEquiv_symm_rotatedCenterNeg (K p₀ : ℝ) :
    rotatedFrameEquiv.symm (rotatedCenterNeg K p₀) =
      (Real.sqrt (p₀ / (2 * K)), -Real.sqrt (p₀ / (2 * K))) := by
  rw [rotatedCenterNeg_def, rotatedFrameEquiv_symm_apply]; dsimp
  have hs : Real.sqrt (p₀ / K) / Real.sqrt 2 = Real.sqrt (p₀ / (2 * K)) := by
    rw [← Real.sqrt_div' (p₀ / K) (by norm_num), div_div, mul_comm K 2]
  ext <;> dsimp
  · rw [sub_neg_eq_add, zero_add, hs]
  · rw [zero_add, neg_div, hs]

/-- Equilibria of `rotatedHamiltonian` for `0 < K`, `0 < p₀` are precisely `(0, 0)` and
`(0, ±√(p₀ / K))`. -/
theorem hamiltonianVectorField_rotatedHamiltonian_eq_zero_iff {K p₀ : ℝ}
    (hK : 0 < K) (hp₀ : 0 < p₀) (U : ℝ × ℝ) :
    TauCeti.stdSymplecticForm.hamiltonianVectorField (rotatedHamiltonian K p₀) U = (0, 0) ↔
      U = (0, 0) ∨ U = rotatedCenterPos K p₀ ∨ U = rotatedCenterNeg K p₀ := by
  rw [hamiltonianVectorField_rotatedHamiltonian]
  constructor
  · intro h
    have h1 : K * U.2 * (U.1 ^ 2 + U.2 ^ 2) - p₀ * U.2 = 0 := congrArg Prod.fst h
    have h2 : -(K * U.1 * (U.1 ^ 2 + U.2 ^ 2) + p₀ * U.1) = 0 := congrArg Prod.snd h
    have hpos : 0 < K * (U.1 ^ 2 + U.2 ^ 2) + p₀ := by positivity
    have hU1 : U.1 = 0 := (mul_eq_zero.mp (by linear_combination -h2)).resolve_left hpos.ne'
    rw [hU1, zero_pow two_ne_zero, zero_add] at h1
    rcases mul_eq_zero.mp (by linear_combination h1 : U.2 * (K * U.2 ^ 2 - p₀) = 0) with
        hU2 | hsq
    · exact Or.inl (Prod.ext hU1 hU2)
    · have hy2 : U.2 ^ 2 = p₀ / K := by
        have : K * U.2 ^ 2 = p₀ := sub_eq_zero.mp hsq; field_simp [hK.ne']; linarith
      have habs : |U.2| = Real.sqrt (p₀ / K) := by rw [← Real.sqrt_sq_eq_abs, hy2]
      rcases le_or_gt 0 U.2 with hge | hlt
      · exact Or.inr (Or.inl (Prod.ext hU1
          (by rw [rotatedCenterPos_def]; dsimp; rw [← habs, abs_of_nonneg hge])))
      · exact Or.inr (Or.inr (Prod.ext hU1
          (by rw [rotatedCenterNeg_def]; dsimp; rw [← habs, abs_of_neg hlt, neg_neg])))
  · rintro (rfl | rfl | rfl)
    · simp
    · rw [rotatedCenterPos_def]; ext <;> dsimp
      · rw [zero_pow two_ne_zero, zero_add, Real.sq_sqrt (div_pos hp₀ hK).le]
        field_simp [hK.ne']; ring
      · ring
    · rw [rotatedCenterNeg_def]; ext <;> dsimp
      · rw [zero_pow two_ne_zero, zero_add, neg_sq, Real.sq_sqrt (div_pos hp₀ hK).le]
        field_simp [hK.ne']; ring
      · ring

/-- Polar-coordinate expression `H(R cos θ, R sin θ) = R² ((K / 4) R² + (p₀ / 2) cos (2 θ))`
for `rotatedHamiltonian`. -/
theorem rotatedHamiltonian_polar (K p₀ R θ : ℝ) :
    rotatedHamiltonian K p₀ (R * Real.cos θ, R * Real.sin θ) =
      R ^ 2 * ((K / 4) * R ^ 2 + (p₀ / 2) * Real.cos (2 * θ)) := by
  rw [rotatedHamiltonian_apply]
  dsimp
  have h1 : (R * Real.cos θ) ^ 2 + (R * Real.sin θ) ^ 2 = R ^ 2 := by
    calc (R * Real.cos θ) ^ 2 + (R * Real.sin θ) ^ 2
        = R ^ 2 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by ring
      _ = R ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]
  have h2 : (R * Real.cos θ) ^ 2 - (R * Real.sin θ) ^ 2 = R ^ 2 * Real.cos (2 * θ) := by
    rw [Real.cos_two_mul']; ring
  rw [h1, h2]
  ring

/-- Polar-coordinate expression for `effectiveHamiltonian 0 K p₀` via `rotatedFrameEquiv.symm`. -/
theorem effectiveHamiltonian_polar (K p₀ R θ : ℝ) :
    effectiveHamiltonian 0 K p₀ (rotatedFrameEquiv.symm (R * Real.cos θ, R * Real.sin θ)) =
      R ^ 2 * ((K / 4) * R ^ 2 + (p₀ / 2) * Real.cos (2 * θ)) := by
  rw [effectiveHamiltonian_rotated, rotatedHamiltonian_polar]

private lemma cos_nonneg_of_cos_two_sector_compl {θ : ℝ} (hθ0 : 0 < θ) (hθ2 : θ < 2 * Real.pi)
    (hcos : Real.cos (2 * θ) < 0) :
    θ ∈ Set.Ioo (Real.pi / 4) (3 * Real.pi / 4) ∪
      Set.Ioo (5 * Real.pi / 4) (7 * Real.pi / 4) := by
  set φ : ℝ := 2 * θ
  have hnot : ¬ (φ ≤ Real.pi / 2 ∨ (3 * Real.pi / 2 ≤ φ ∧ φ ≤ 5 * Real.pi / 2) ∨
      7 * Real.pi / 2 ≤ φ) := by
    rintro (h | ⟨h1, h2⟩ | h)
    · have := Real.cos_nonneg_of_mem_Icc (x := φ) ⟨by linarith, h⟩; linarith
    · have : 0 ≤ Real.cos φ := by
        rw [← Real.cos_sub_two_pi]
        exact Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
      linarith
    · have : 0 ≤ Real.cos φ := by
        rw [show φ = (φ - 4 * Real.pi) + 2 * Real.pi + 2 * Real.pi by ring,
          Real.cos_add_two_pi, Real.cos_add_two_pi]
        exact Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
      linarith
  push Not at hnot
  rcases hnot with ⟨ha, hb, hc⟩
  rcases lt_or_ge φ (3 * Real.pi / 2) with hlt | hge
  · exact Or.inl ⟨by linarith, by linarith⟩
  · have := hb hge; exact Or.inr ⟨by linarith, by linarith⟩

/-- Polar lemniscate characterization on `H = 0`: every nonzero point `u` on the `H = 0` contour
(`0 < K`, `0 < p₀`) has rotated angle `θ ∈ (π / 4, 3 π / 4) ∪ (5 π / 4, 7 π / 4)` with
`cos (2 θ) < 0` and `u.1² + u.2² = -(2 p₀ / K) cos (2 θ)`. -/
theorem lemniscate_polar_of_effectiveHamiltonian_eq_zero {K p₀ : ℝ}
    (hK : 0 < K) (hp₀ : 0 < p₀) {u : ℝ × ℝ} (hu : u ≠ (0, 0))
    (hH : effectiveHamiltonian 0 K p₀ u = 0) :
    ∃ θ ∈ Set.Ioo (Real.pi / 4) (3 * Real.pi / 4) ∪
        Set.Ioo (5 * Real.pi / 4) (7 * Real.pi / 4),
      Real.cos (2 * θ) < 0 ∧
      rotatedFrameEquiv u =
        (Real.sqrt (u.1 ^ 2 + u.2 ^ 2) * Real.cos θ,
          Real.sqrt (u.1 ^ 2 + u.2 ^ 2) * Real.sin θ) ∧
      u.1 ^ 2 + u.2 ^ 2 = -(2 * p₀ / K) * Real.cos (2 * θ) := by
  set U := rotatedFrameEquiv u
  have hU_sq : U.1 ^ 2 + U.2 ^ 2 = u.1 ^ 2 + u.2 ^ 2 := rotatedFrameEquiv_sq_sum u
  have hR2_pos : 0 < u.1 ^ 2 + u.2 ^ 2 := by
    rcases not_and_or.mp (fun h ↦ hu (Prod.ext h.1 h.2)) with hx | hy
    · exact lt_of_lt_of_le (sq_pos_iff.mpr hx) (le_add_of_nonneg_right (sq_nonneg u.2))
    · exact lt_of_lt_of_le (sq_pos_iff.mpr hy) (le_add_of_nonneg_left (sq_nonneg u.1))
  set R : ℝ := Real.sqrt (u.1 ^ 2 + u.2 ^ 2)
  have hR_pos : 0 < R := Real.sqrt_pos.mpr hR2_pos
  set z : ℂ := (U.1 : ℂ) + Complex.I * (U.2 : ℂ)
  have hz_re : z.re = U.1 := by simp [z]
  have hz_im : z.im = U.2 := by simp [z]
  have hz_norm : ‖z‖ = R := by
    refine (sq_eq_sq₀ (norm_nonneg z) hR_pos.le).mp ?_
    rw [Complex.sq_norm, Complex.normSq_apply, hz_re, hz_im, ← sq, ← sq, hU_sq,
      Real.sq_sqrt hR2_pos.le]
  have hz_ne : z ≠ 0 := fun h0 ↦ hR_pos.ne (by rwa [h0, norm_zero] at hz_norm)
  set θ₀ : ℝ := Complex.arg z
  have hθ₀_mem := Complex.arg_mem_Ioc z
  set θ : ℝ := if 0 < θ₀ then θ₀ else θ₀ + 2 * Real.pi
  have hcos_eq : Real.cos θ = U.1 / R := by
    have hc : Real.cos θ = Real.cos θ₀ := by
      by_cases h : 0 < θ₀ <;> simp [θ, h, Real.cos_add_two_pi]
    rw [hc, Complex.cos_arg hz_ne, hz_re, hz_norm]
  have hsin_eq : Real.sin θ = U.2 / R := by
    have hs : Real.sin θ = Real.sin θ₀ := by
      by_cases h : 0 < θ₀ <;> simp [θ, h, Real.sin_add_two_pi]
    rw [hs, Complex.sin_arg, hz_im, hz_norm]
  have hU_polar : U = (R * Real.cos θ, R * Real.sin θ) := by
    ext <;> dsimp
    · rw [hcos_eq, mul_div_cancel₀ _ hR_pos.ne']
    · rw [hsin_eq, mul_div_cancel₀ _ hR_pos.ne']
  have hH_rot : R ^ 2 * ((K / 4) * R ^ 2 + (p₀ / 2) * Real.cos (2 * θ)) = 0 := by
    have hrot := effectiveHamiltonian_eq_rotated K p₀ u
    change effectiveHamiltonian 0 K p₀ u = rotatedHamiltonian K p₀ U at hrot
    rw [hH, hU_polar, rotatedHamiltonian_polar] at hrot
    exact hrot.symm
  have h_eq0 : (K / 4) * R ^ 2 + (p₀ / 2) * Real.cos (2 * θ) = 0 :=
    (mul_eq_zero.mp hH_rot).resolve_left (pow_ne_zero 2 hR_pos.ne')
  have hcos_neg : Real.cos (2 * θ) < 0 := by
    have : 0 < (K / 4) * R ^ 2 := by positivity
    nlinarith
  have hθ_pos : 0 < θ := by
    by_cases h : 0 < θ₀
    · simp [θ, h]
    · simp only [θ, h, ↓reduceIte]; linarith [hθ₀_mem.1]
  have hθ_lt : θ < 2 * Real.pi := by
    by_cases h : 0 < θ₀
    · simp only [θ, h, ↓reduceIte]; linarith [hθ₀_mem.2, Real.pi_pos]
    · simp only [θ, h, ↓reduceIte]
      have hle : θ₀ + 2 * Real.pi ≤ 2 * Real.pi := by linarith [not_lt.mp h]
      rcases lt_or_eq_of_le hle with hlt | heq
      · exact hlt
      · exfalso
        have hθ2 : θ = 2 * Real.pi := by simp [θ, h, heq]
        rw [hθ2, show 2 * (2 * Real.pi) = 0 + 2 * Real.pi + 2 * Real.pi by ring,
          Real.cos_add_two_pi, Real.cos_add_two_pi, Real.cos_zero] at hcos_neg
        linarith
  have hR2_eq : u.1 ^ 2 + u.2 ^ 2 = -(2 * p₀ / K) * Real.cos (2 * θ) := by
    rw [Real.sq_sqrt hR2_pos.le] at h_eq0
    field_simp [hK.ne']
    linarith
  exact ⟨θ, cos_nonneg_of_cos_two_sector_compl hθ_pos hθ_lt hcos_neg, hcos_neg, hU_polar, hR2_eq⟩

/-- Global energy-surface bound on `H = 0`: `u.1 ^ 2 + u.2 ^ 2 ≤ 2 * p₀ / K` for `0 < K`,
`0 ≤ p₀`. -/
theorem norm_sq_le_of_effectiveHamiltonian_eq_zero {K p₀ : ℝ} (hK : 0 < K) (hp₀ : 0 ≤ p₀)
    {u : ℝ × ℝ} (hH : effectiveHamiltonian 0 K p₀ u = 0) :
    u.1 ^ 2 + u.2 ^ 2 ≤ 2 * p₀ / K := by
  set U := rotatedFrameEquiv u
  have hsq : U.1 ^ 2 + U.2 ^ 2 = u.1 ^ 2 + u.2 ^ 2 := rotatedFrameEquiv_sq_sum u
  have hrot : (K / 4) * (U.1 ^ 2 + U.2 ^ 2) ^ 2 + (p₀ / 2) * (U.1 ^ 2 - U.2 ^ 2) = 0 := by
    have h := effectiveHamiltonian_eq_rotated K p₀ u
    rw [hH, rotatedHamiltonian_apply] at h
    exact h.symm
  have hdiff_ge : -(U.1 ^ 2 + U.2 ^ 2) ≤ U.1 ^ 2 - U.2 ^ 2 := by linarith [sq_nonneg U.1]
  have hineq : (K / 4) * (u.1 ^ 2 + u.2 ^ 2) ^ 2 ≤ (p₀ / 2) * (u.1 ^ 2 + u.2 ^ 2) := by
    rw [← hsq]
    nlinarith [mul_le_mul_of_nonneg_left hdiff_ge (by positivity : 0 ≤ p₀ / 2)]
  rcases eq_or_lt_of_le (add_nonneg (sq_nonneg u.1) (sq_nonneg u.2)) with hr0 | hr_pos
  · rw [← hr0]; positivity
  · have hfac : (u.1 ^ 2 + u.2 ^ 2) * ((K / 4) * (u.1 ^ 2 + u.2 ^ 2) - p₀ / 2) ≤ 0 := by
      linarith
    have hcancel : (K / 4) * (u.1 ^ 2 + u.2 ^ 2) ≤ p₀ / 2 :=
      (mul_nonpos_iff.mp hfac).elim (fun h ↦ sub_nonpos.mp h.2) (fun h ↦ by linarith)
    rw [le_div_iff₀ hK]
    linarith

/-- Euclidean norm bound `Dynamics.euclidNorm2D u ≤ √(2 p₀ / K)` on the `H = 0` contour. -/
theorem euclidNorm2D_le_of_effectiveHamiltonian_eq_zero {K p₀ : ℝ} (hK : 0 < K) (hp₀ : 0 ≤ p₀)
    {u : ℝ × ℝ} (hH : effectiveHamiltonian 0 K p₀ u = 0) :
    Dynamics.euclidNorm2D u ≤ Real.sqrt (2 * p₀ / K) := by
  rw [Dynamics.euclidNorm2D_def]
  exact Real.sqrt_le_sqrt (norm_sq_le_of_effectiveHamiltonian_eq_zero hK hp₀ hH)

/-- Product-norm bound `‖u‖ ≤ √(2 p₀ / K)` on the `H = 0` contour. -/
theorem norm_le_of_effectiveHamiltonian_eq_zero {K p₀ : ℝ} (hK : 0 < K) (hp₀ : 0 ≤ p₀)
    {u : ℝ × ℝ} (hH : effectiveHamiltonian 0 K p₀ u = 0) :
    ‖u‖ ≤ Real.sqrt (2 * p₀ / K) := by
  have hsq : ‖u‖ ^ 2 ≤ u.1 ^ 2 + u.2 ^ 2 := by
    change max |u.1| |u.2| ^ 2 ≤ u.1 ^ 2 + u.2 ^ 2
    rcases max_cases |u.1| |u.2| with ⟨hm, _⟩ | ⟨hm, _⟩ <;> rw [hm, sq_abs] <;>
      nlinarith [sq_nonneg u.1, sq_nonneg u.2]
  have hle : ‖u‖ ^ 2 ≤ Real.sqrt (2 * p₀ / K) ^ 2 := by
    rw [Real.sq_sqrt (div_nonneg (by linarith) hK.le)]
    exact hsq.trans (norm_sq_le_of_effectiveHamiltonian_eq_zero hK hp₀ hH)
  exact le_of_sq_le_sq hle (Real.sqrt_nonneg _)

/-- The maximum lemniscate radius `R_max = √(2 p₀ / K)` is achieved on `H = 0` at `(0, ±R_max)`
in the rotated frame. -/
theorem lemniscate_max_radius_achieved {K p₀ : ℝ} (hK : 0 < K) (hp₀ : 0 ≤ p₀) :
    let uPlus := rotatedFrameEquiv.symm (0, Real.sqrt (2 * p₀ / K))
    let uMinus := rotatedFrameEquiv.symm (0, -Real.sqrt (2 * p₀ / K))
    effectiveHamiltonian 0 K p₀ uPlus = 0 ∧ uPlus.1 ^ 2 + uPlus.2 ^ 2 = 2 * p₀ / K ∧
      effectiveHamiltonian 0 K p₀ uMinus = 0 ∧ uMinus.1 ^ 2 + uMinus.2 ^ 2 = 2 * p₀ / K := by
  have hR2 : Real.sqrt (2 * p₀ / K) ^ 2 = 2 * p₀ / K :=
    Real.sq_sqrt (div_nonneg (by linarith) hK.le)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [effectiveHamiltonian_rotated, rotatedHamiltonian_apply]
    dsimp; rw [zero_pow two_ne_zero, zero_add, zero_sub, hR2]; field_simp [hK.ne']; ring
  · rw [rotatedFrameEquiv_symm_sq_sum]; dsimp; rw [zero_pow two_ne_zero, zero_add, hR2]
  · rw [effectiveHamiltonian_rotated, rotatedHamiltonian_apply]
    dsimp; rw [zero_pow two_ne_zero, zero_add, zero_sub, neg_sq, hR2]; field_simp [hK.ne']; ring
  · rw [rotatedFrameEquiv_symm_sq_sum]; dsimp; rw [zero_pow two_ne_zero, zero_add, neg_sq, hR2]

end RotatedFrameAndLemniscate

/-! ### 3. Canonical Resonant Homoclinic Orbit and Localized Source Repairs -/

section HomoclinicAndErrata

/-- Canonical positively time-oriented resonant homoclinic orbit `(x_h(t), y_h(t))` on `H = 0`
around the positive-`x` lobe:
`x_h(t) = √(p₀ / K) exp(-p₀ t) / cosh(2 p₀ t)`, `y_h(t) = -√(p₀ / K) exp(p₀ t) / cosh(2 p₀ t)`. -/
noncomputable def canonicalHomoclinic (K p₀ t : ℝ) : ℝ × ℝ :=
  (Real.sqrt (p₀ / K) * Real.exp (-p₀ * t) / Real.cosh (2 * p₀ * t),
    -Real.sqrt (p₀ / K) * Real.exp (p₀ * t) / Real.cosh (2 * p₀ * t))

/-- Defining function equation for `canonicalHomoclinic`. -/
theorem canonicalHomoclinic_def (K p₀ : ℝ) :
    canonicalHomoclinic K p₀ = fun t ↦
      (Real.sqrt (p₀ / K) * Real.exp (-p₀ * t) / Real.cosh (2 * p₀ * t),
        -Real.sqrt (p₀ / K) * Real.exp (p₀ * t) / Real.cosh (2 * p₀ * t)) := by
  unfold canonicalHomoclinic; rfl

/-- Applied evaluation formula for `canonicalHomoclinic`. -/
@[simp]
theorem canonicalHomoclinic_apply (K p₀ t : ℝ) :
    canonicalHomoclinic K p₀ t =
      (Real.sqrt (p₀ / K) * Real.exp (-p₀ * t) / Real.cosh (2 * p₀ * t),
        -Real.sqrt (p₀ / K) * Real.exp (p₀ * t) / Real.cosh (2 * p₀ * t)) := by
  unfold canonicalHomoclinic; rfl

/-- Along `canonicalHomoclinic K p₀`, `x_h(t) > 0` for `0 < K`, `0 < p₀`. -/
theorem canonicalHomoclinic_fst_pos {K p₀ : ℝ} (hK : 0 < K) (hp₀ : 0 < p₀) (t : ℝ) :
    0 < (canonicalHomoclinic K p₀ t).1 := by
  rw [canonicalHomoclinic_apply]
  exact div_pos (mul_pos (Real.sqrt_pos.mpr (div_pos hp₀ hK)) (Real.exp_pos _)) (Real.cosh_pos _)

/-- Along `canonicalHomoclinic K p₀`, `y_h(t) < 0` for `0 < K`, `0 < p₀`. -/
theorem canonicalHomoclinic_snd_neg {K p₀ : ℝ} (hK : 0 < K) (hp₀ : 0 < p₀) (t : ℝ) :
    (canonicalHomoclinic K p₀ t).2 < 0 := by
  rw [canonicalHomoclinic_apply]; dsimp
  have h1 := Real.sqrt_pos.mpr (div_pos hp₀ hK)
  have h2 := Real.exp_pos (p₀ * t)
  exact div_neg_of_neg_of_pos (by nlinarith) (Real.cosh_pos _)

/-- `canonicalHomoclinic K p₀ t ≠ (0, 0)` for `0 < K`, `0 < p₀`, and every `t : ℝ`. -/
theorem canonicalHomoclinic_ne_zero {K p₀ : ℝ} (hK : 0 < K) (hp₀ : 0 < p₀) (t : ℝ) :
    canonicalHomoclinic K p₀ t ≠ (0, 0) :=
  fun h ↦ (canonicalHomoclinic_fst_pos hK hp₀ t).ne' (congrArg Prod.fst h)

/-- Exact squared norm `x_h(t)² + y_h(t)² = (2 p₀ / K) / cosh(2 p₀ t)` for `0 < K`, `0 ≤ p₀`. -/
theorem canonicalHomoclinic_norm_sq {K p₀ : ℝ} (hK : 0 < K) (hp₀ : 0 ≤ p₀) (t : ℝ) :
    (canonicalHomoclinic K p₀ t).1 ^ 2 + (canonicalHomoclinic K p₀ t).2 ^ 2 =
      (2 * p₀ / K) / Real.cosh (2 * p₀ * t) := by
  have hc : Real.cosh (2 * p₀ * t) ≠ 0 := (Real.cosh_pos _).ne'
  have hsq : Real.sqrt (p₀ / K) ^ 2 = p₀ / K := Real.sq_sqrt (div_nonneg hp₀ hK.le)
  have hexp_sum : Real.exp (-p₀ * t) ^ 2 + Real.exp (p₀ * t) ^ 2 =
      2 * Real.cosh (2 * p₀ * t) := by
    rw [Real.cosh_eq, ← Real.exp_nat_mul, ← Real.exp_nat_mul]; ring_nf
  rw [canonicalHomoclinic_apply]; dsimp
  rw [show (Real.sqrt (p₀ / K) * Real.exp (-p₀ * t) / Real.cosh (2 * p₀ * t)) ^ 2 +
      (-Real.sqrt (p₀ / K) * Real.exp (p₀ * t) / Real.cosh (2 * p₀ * t)) ^ 2 =
      (Real.sqrt (p₀ / K) ^ 2 * (Real.exp (-p₀ * t) ^ 2 + Real.exp (p₀ * t) ^ 2)) /
        Real.cosh (2 * p₀ * t) ^ 2 by ring, hsq, hexp_sum]
  field_simp [hc, hK.ne']

/-- Exact product formula `x_h(t) * y_h(t) = -(p₀ / K) / cosh(2 p₀ t)²` for `0 < K`, `0 ≤ p₀`. -/
theorem canonicalHomoclinic_prod {K p₀ : ℝ} (hK : 0 < K) (hp₀ : 0 ≤ p₀) (t : ℝ) :
    (canonicalHomoclinic K p₀ t).1 * (canonicalHomoclinic K p₀ t).2 =
      -(p₀ / K) / Real.cosh (2 * p₀ * t) ^ 2 := by
  have hsq : Real.sqrt (p₀ / K) ^ 2 = p₀ / K := Real.sq_sqrt (div_nonneg hp₀ hK.le)
  have hexp : Real.exp (-p₀ * t) * Real.exp (p₀ * t) = 1 := by rw [← Real.exp_add]; simp
  rw [canonicalHomoclinic_apply]; dsimp
  rw [show (Real.sqrt (p₀ / K) * Real.exp (-p₀ * t) / Real.cosh (2 * p₀ * t)) *
      (-Real.sqrt (p₀ / K) * Real.exp (p₀ * t) / Real.cosh (2 * p₀ * t)) =
      -(Real.sqrt (p₀ / K) ^ 2 * (Real.exp (-p₀ * t) * Real.exp (p₀ * t))) /
        Real.cosh (2 * p₀ * t) ^ 2 by ring, hsq, hexp, mul_one]

/-- `canonicalHomoclinic K p₀ t` lies identically on `effectiveHamiltonian 0 K p₀ = 0`. -/
theorem effectiveHamiltonian_canonicalHomoclinic_eq_zero {K p₀ : ℝ} (hK : 0 < K) (hp₀ : 0 ≤ p₀)
    (t : ℝ) :
    effectiveHamiltonian 0 K p₀ (canonicalHomoclinic K p₀ t) = 0 := by
  rw [effectiveHamiltonian_apply, zero_div, zero_mul, zero_add, mul_assoc p₀,
    canonicalHomoclinic_norm_sq hK hp₀ t, canonicalHomoclinic_prod hK hp₀ t]
  have hc : Real.cosh (2 * p₀ * t) ≠ 0 := (Real.cosh_pos _).ne'
  field_simp [hc, hK.ne']; ring

private lemma cosh_two_mul_exp_identity (a t : ℝ) :
    Real.exp (-a * t) * Real.cosh (2 * a * t) - 2 * Real.exp (a * t) =
      Real.exp (-a * t) * (-Real.cosh (2 * a * t) - 2 * Real.sinh (2 * a * t)) := by
  rw [Real.cosh_eq, Real.sinh_eq]
  have h1 : Real.exp (-a * t) * Real.exp (2 * a * t) = Real.exp (a * t) := by
    rw [← Real.exp_add]; ring_nf
  linear_combination 2 * h1

private lemma cosh_two_mul_exp_identity_snd (a t : ℝ) :
    Real.exp (a * t) * Real.cosh (2 * a * t) - 2 * Real.exp (-a * t) =
      Real.exp (a * t) * (-Real.cosh (2 * a * t) + 2 * Real.sinh (2 * a * t)) := by
  rw [Real.cosh_eq, Real.sinh_eq]
  have h2 : Real.exp (a * t) * Real.exp (-(2 * a * t)) = Real.exp (-a * t) := by
    rw [← Real.exp_add]; ring_nf
  linear_combination 2 * h2

/-- `canonicalHomoclinic K p₀` solves the undamped resonant Hamiltonian ODE
`u_h'(t) = X_{effectiveHamiltonian 0 K p₀}(u_h(t))` at every `t : ℝ`. -/
theorem canonicalHomoclinic_hasDerivAt {K p₀ : ℝ} (hK : 0 < K) (hp₀ : 0 ≤ p₀) (t : ℝ) :
    HasDerivAt (canonicalHomoclinic K p₀)
      (TauCeti.stdSymplecticForm.hamiltonianVectorField (effectiveHamiltonian 0 K p₀)
        (canonicalHomoclinic K p₀ t)) t := by
  have hc : Real.cosh (2 * p₀ * t) ≠ 0 := (Real.cosh_pos _).ne'
  have h_cosh : HasDerivAt (fun s : ℝ ↦ Real.cosh (2 * p₀ * s))
      (Real.sinh (2 * p₀ * t) * (2 * p₀)) t :=
    (Real.hasDerivAt_cosh (2 * p₀ * t)).comp t
      (by simpa using (hasDerivAt_id t).const_mul (2 * p₀))
  have h_exp_neg : HasDerivAt (fun s : ℝ ↦ Real.exp (-p₀ * s))
      (Real.exp (-p₀ * t) * (-p₀)) t :=
    (Real.hasDerivAt_exp (-p₀ * t)).comp t
      (by simpa only [id_eq, mul_one] using (hasDerivAt_id t).const_mul (-p₀))
  have h_exp_pos : HasDerivAt (fun s : ℝ ↦ Real.exp (p₀ * s))
      (Real.exp (p₀ * t) * p₀) t :=
    (Real.hasDerivAt_exp (p₀ * t)).comp t
      (by simpa using (hasDerivAt_id t).const_mul p₀)
  have h1_deriv : HasDerivAt (fun s : ℝ ↦ (canonicalHomoclinic K p₀ s).1)
      (Real.sqrt (p₀ / K) * p₀ *
        (Real.exp (-p₀ * t) * (-Real.cosh (2 * p₀ * t) - 2 * Real.sinh (2 * p₀ * t))) /
        Real.cosh (2 * p₀ * t) ^ 2) t := by
    simp only [canonicalHomoclinic_apply]
    convert (h_exp_neg.const_mul (Real.sqrt (p₀ / K))).div h_cosh hc using 1
    ring
  have h2_deriv : HasDerivAt (fun s : ℝ ↦ (canonicalHomoclinic K p₀ s).2)
      (Real.sqrt (p₀ / K) * p₀ *
        (Real.exp (p₀ * t) * (-Real.cosh (2 * p₀ * t) + 2 * Real.sinh (2 * p₀ * t))) /
        Real.cosh (2 * p₀ * t) ^ 2) t := by
    simp only [canonicalHomoclinic_apply]
    convert (h_exp_pos.const_mul (-Real.sqrt (p₀ / K))).div h_cosh hc using 1
    ring
  refine (h1_deriv.prodMk h2_deriv).congr_deriv ?_
  rw [hamiltonianVectorField_effectiveHamiltonian, planarKpoField_apply,
    canonicalHomoclinic_norm_sq hK hp₀ t, canonicalHomoclinic_apply]
  ext <;> dsimp
  · simp only [zero_div, sub_zero, zero_mul, add_zero]
    rw [← cosh_two_mul_exp_identity p₀ t]
    field_simp [hc, hK.ne']; ring
  · simp only [zero_div, add_zero, zero_mul, sub_zero]
    rw [← cosh_two_mul_exp_identity_snd p₀ t]
    field_simp [hc, hK.ne']

private lemma inv_cosh_le_two_exp_neg_abs (a t : ℝ) :
    (Real.cosh (2 * a * t))⁻¹ ≤ 2 * Real.exp (-(2 * a * |t|)) := by
  have hc_pos : 0 < Real.cosh (2 * a * t) := Real.cosh_pos _
  have hcosh_lb : Real.exp (2 * a * |t|) ≤ 2 * Real.cosh (2 * a * t) := by
    rw [Real.cosh_eq]
    rcases le_or_gt 0 t with ht | ht
    · rw [abs_of_nonneg ht]; linarith [Real.exp_pos (-(2 * a * t))]
    · rw [abs_of_neg ht, show 2 * a * -t = -(2 * a * t) by ring]
      linarith [Real.exp_pos (2 * a * t)]
  rw [inv_eq_one_div, div_le_iff₀ hc_pos, Real.exp_neg]
  calc (1 : ℝ) = (Real.exp (2 * a * |t|))⁻¹ * Real.exp (2 * a * |t|) := by
          rw [inv_mul_cancel₀ (Real.exp_pos _).ne']
    _ ≤ (Real.exp (2 * a * |t|))⁻¹ * (2 * Real.cosh (2 * a * t)) := by gcongr
    _ = 2 * (Real.exp (2 * a * |t|))⁻¹ * Real.cosh (2 * a * t) := by ring

/-- Exponential decay bound `‖canonicalHomoclinic K p₀ t‖ ≤ 2 √(p₀ / K) exp (-p₀ |t|)`. -/
theorem canonicalHomoclinic_exp_decay {K p₀ : ℝ} (_hK : 0 ≤ K) (hp₀ : 0 ≤ p₀) (t : ℝ) :
    ‖canonicalHomoclinic K p₀ t‖ ≤ 2 * Real.sqrt (p₀ / K) * Real.exp (-p₀ * |t|) := by
  have hc_pos : 0 < Real.cosh (2 * p₀ * t) := Real.cosh_pos _
  have hexp_inv := inv_cosh_le_two_exp_neg_abs p₀ t
  have hbd_comp : ∀ s : ℝ, |s| ≤ |t| →
      Real.sqrt (p₀ / K) * Real.exp (p₀ * s) / Real.cosh (2 * p₀ * t) ≤
        2 * Real.sqrt (p₀ / K) * Real.exp (-p₀ * |t|) := by
    intro s hs
    have h1 : Real.exp (p₀ * s) ≤ Real.exp (p₀ * |t|) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (le_trans (le_abs_self s) hs) hp₀)
    have h2 : Real.exp (p₀ * |t|) * (2 * Real.exp (-(2 * p₀ * |t|))) =
        2 * Real.exp (-p₀ * |t|) := by
      rw [mul_left_comm, ← Real.exp_add]; ring_nf
    rw [div_eq_mul_inv]
    calc Real.sqrt (p₀ / K) * Real.exp (p₀ * s) * (Real.cosh (2 * p₀ * t))⁻¹
        ≤ Real.sqrt (p₀ / K) * Real.exp (p₀ * |t|) * (2 * Real.exp (-(2 * p₀ * |t|))) := by gcongr
      _ = 2 * Real.sqrt (p₀ / K) * Real.exp (-p₀ * |t|) := by
            rw [mul_assoc (Real.sqrt (p₀ / K)), h2]; ring
  have h1 : |(canonicalHomoclinic K p₀ t).1| ≤ 2 * Real.sqrt (p₀ / K) * Real.exp (-p₀ * |t|) := by
    rw [canonicalHomoclinic_apply]; dsimp
    rw [abs_of_nonneg (div_nonneg
      (mul_nonneg (Real.sqrt_nonneg _) (Real.exp_pos _).le) hc_pos.le)]
    simpa [neg_mul] using hbd_comp (-t) (by simp)
  have h2 : |(canonicalHomoclinic K p₀ t).2| ≤ 2 * Real.sqrt (p₀ / K) * Real.exp (-p₀ * |t|) := by
    rw [canonicalHomoclinic_apply]; dsimp
    rw [abs_of_nonpos (div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Real.sqrt_nonneg _)) (Real.exp_pos _).le)
      hc_pos.le)]
    convert hbd_comp t le_rfl using 1; ring
  change max |(canonicalHomoclinic K p₀ t).1| |(canonicalHomoclinic K p₀ t).2| ≤ _
  exact max_le h1 h2

/-- Euclidean-norm exponential decay bound for `canonicalHomoclinic`. -/
theorem canonicalHomoclinic_euclidNorm2D_le {K p₀ : ℝ} (hK : 0 < K) (hp₀ : 0 ≤ p₀) (t : ℝ) :
    Dynamics.euclidNorm2D (canonicalHomoclinic K p₀ t) ≤
      2 * Real.sqrt (p₀ / K) * Real.exp (-p₀ * |t|) := by
  rw [Dynamics.euclidNorm2D_def, canonicalHomoclinic_norm_sq hK hp₀ t]
  have hexp_inv := inv_cosh_le_two_exp_neg_abs p₀ t
  have hsq_le : (2 * p₀ / K) / Real.cosh (2 * p₀ * t) ≤
      (2 * Real.sqrt (p₀ / K) * Real.exp (-p₀ * |t|)) ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (div_nonneg hp₀ hK.le), ← Real.exp_nat_mul, div_eq_mul_inv]
    calc (2 * p₀ / K) * (Real.cosh (2 * p₀ * t))⁻¹
        ≤ (2 * p₀ / K) * (2 * Real.exp (-(2 * p₀ * |t|))) := by gcongr
      _ = 2 ^ 2 * (p₀ / K) * Real.exp (2 * (-p₀ * |t|)) := by ring_nf
  exact (Real.sqrt_le_sqrt hsq_le).trans_eq (Real.sqrt_sq (by positivity))

/-- `canonicalHomoclinic K p₀ t` converges to `(0, 0)` as `t → +∞` and as `t → -∞`. -/
theorem canonicalHomoclinic_tendsto_atTop_atBot (K : ℝ) {p₀ : ℝ} (hp₀ : 0 < p₀) :
    Tendsto (canonicalHomoclinic K p₀) atTop (𝓝 (0, 0)) ∧
      Tendsto (canonicalHomoclinic K p₀) atBot (𝓝 (0, 0)) := by
  have h_exp : Tendsto (fun t : ℝ ↦ 2 * Real.sqrt (p₀ / K) * Real.exp (-p₀ * t))
      atTop (𝓝 0) := by
    simpa [Function.comp_def, mul_zero] using
      (tendsto_const_nhds (x := 2 * Real.sqrt (p₀ / K))).mul
        (Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hp₀))
  have h_pos_norm : Tendsto (fun t : ℝ ↦ 2 * Real.sqrt (p₀ / K) * Real.exp (-p₀ * |t|))
      atTop (𝓝 0) :=
    h_exp.congr' (by
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht; rw [abs_of_nonneg ht])
  have h_neg_norm : Tendsto (fun t : ℝ ↦ 2 * Real.sqrt (p₀ / K) * Real.exp (-p₀ * |t|))
      atBot (𝓝 0) :=
    (h_exp.comp tendsto_neg_atBot_atTop).congr' (by
      filter_upwards [eventually_le_atBot (0 : ℝ)] with t ht; dsimp; rw [abs_of_nonpos ht])
  rcases lt_or_ge K 0 with hK_neg | hK_nn
  · have hsqrt : Real.sqrt (p₀ / K) = 0 :=
      Real.sqrt_eq_zero_of_nonpos (div_nonpos_of_nonneg_of_nonpos hp₀.le hK_neg.le)
    have hzero : canonicalHomoclinic K p₀ = fun _ ↦ (0, 0) := by
      funext t; simp [canonicalHomoclinic_apply, hsqrt]
    rw [hzero]; exact ⟨tendsto_const_nhds, tendsto_const_nhds⟩
  · constructor
    · change Tendsto _ _ (𝓝 0); rw [tendsto_zero_iff_norm_tendsto_zero]
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h_pos_norm
        (fun _ ↦ norm_nonneg _) (fun t ↦ canonicalHomoclinic_exp_decay hK_nn hp₀.le t)
    · change Tendsto _ _ (𝓝 0); rw [tendsto_zero_iff_norm_tendsto_zero]
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h_neg_norm
        (fun _ ↦ norm_nonneg _) (fun t ↦ canonicalHomoclinic_exp_decay hK_nn hp₀.le t)

/-- `canonicalHomoclinic K p₀` satisfies `Dynamics.IsHomoclinicOrbit` to `(0, 0)` for the
undamped resonant Hamiltonian vector field whenever `0 < K` and `0 < p₀`. -/
theorem isHomoclinicOrbit_canonicalHomoclinic {K p₀ : ℝ} (hK : 0 < K) (hp₀ : 0 < p₀) :
    Dynamics.IsHomoclinicOrbit
      (TauCeti.stdSymplecticForm.hamiltonianVectorField (effectiveHamiltonian 0 K p₀))
      (0, 0) (canonicalHomoclinic K p₀) := by
  rw [Dynamics.isHomoclinicOrbit_iff]
  have hlim := canonicalHomoclinic_tendsto_atTop_atBot K hp₀
  exact ⟨canonicalHomoclinic_hasDerivAt hK hp₀.le, hlim.1, hlim.2,
    canonicalHomoclinic_ne_zero hK hp₀ 0⟩

/-- `X_H (canonicalHomoclinic K p₀ t) ≠ 0` at every time `t : ℝ` for `0 < K`, `0 < p₀`. -/
theorem canonicalHomoclinic_nonzero_vel {K p₀ : ℝ} (hK : 0 < K) (hp₀ : 0 < p₀) (t : ℝ) :
    TauCeti.stdSymplecticForm.hamiltonianVectorField (effectiveHamiltonian 0 K p₀)
      (canonicalHomoclinic K p₀ t) ≠ 0 := by
  intro hzero
  set u := canonicalHomoclinic K p₀ t
  rw [hamiltonianVectorField_effectiveHamiltonian, planarKpoField_apply] at hzero
  have heq1 : p₀ * u.1 + K * u.2 * (u.1 ^ 2 + u.2 ^ 2) = 0 := by
    simpa using congrArg Prod.fst hzero
  have heq2 : -p₀ * u.2 - K * u.1 * (u.1 ^ 2 + u.2 ^ 2) = 0 := by
    simpa using congrArg Prod.snd hzero
  have hH : (K / 4) * (u.1 ^ 2 + u.2 ^ 2) ^ 2 + p₀ * u.1 * u.2 = 0 := by
    have h := effectiveHamiltonian_canonicalHomoclinic_eq_zero hK hp₀.le t
    change effectiveHamiltonian 0 K p₀ u = 0 at h
    rw [effectiveHamiltonian_apply] at h
    simpa using h
  have hr4 : (K / 2) * (u.1 ^ 2 + u.2 ^ 2) ^ 2 = 0 := by
    linear_combination u.2 * heq1 - u.1 * heq2 - 2 * hH
  have hr2 : u.1 ^ 2 + u.2 ^ 2 = 0 :=
    eq_zero_of_pow_eq_zero ((mul_eq_zero.mp hr4).resolve_left (by positivity))
  have hx0 : u.1 = 0 := sq_eq_zero_iff.mp (by nlinarith [sq_nonneg u.1, sq_nonneg u.2])
  have hy0 : u.2 = 0 := sq_eq_zero_iff.mp (by nlinarith [sq_nonneg u.1, sq_nonneg u.2])
  exact canonicalHomoclinic_ne_zero hK hp₀ t (Prod.ext hx0 hy0)

/-- Nondegeneracy `X_H(u_h 0) ≠ 0` at `t = 0` for
`Dynamics.malhotraWiggins_aperiodic_melnikov_splitting`. -/
theorem canonicalHomoclinic_nonzero_vel_zero {K p₀ : ℝ} (hK : 0 < K) (hp₀ : 0 < p₀) :
    TauCeti.stdSymplecticForm.hamiltonianVectorField (effectiveHamiltonian 0 K p₀)
      (canonicalHomoclinic K p₀ 0) ≠ 0 :=
  canonicalHomoclinic_nonzero_vel hK hp₀ 0

/-- Tube containment for `canonicalHomoclinic K p₀` inside an open ball around `(0, 0)` of radius
`√(2 p₀ / K) + δ₀ + 1`. -/
theorem canonicalHomoclinic_closedBall_subset_ball {K p₀ δ₀ : ℝ} (hK : 0 < K) (hp₀ : 0 ≤ p₀)
    (t : ℝ) :
    Metric.closedBall (canonicalHomoclinic K p₀ t) δ₀ ⊆
      Metric.ball (0, 0) (Real.sqrt (2 * p₀ / K) + δ₀ + 1) := by
  intro u hu
  rw [Metric.mem_closedBall, dist_eq_norm] at hu
  change u ∈ Metric.ball (0 : ℝ × ℝ) (Real.sqrt (2 * p₀ / K) + δ₀ + 1)
  rw [Metric.mem_ball, dist_eq_norm, sub_zero]
  have hbd : ‖canonicalHomoclinic K p₀ t‖ ≤ Real.sqrt (2 * p₀ / K) :=
    norm_le_of_effectiveHamiltonian_eq_zero hK hp₀
      (effectiveHamiltonian_canonicalHomoclinic_eq_zero hK hp₀ t)
  calc ‖u‖ = ‖(u - canonicalHomoclinic K p₀ t) + canonicalHomoclinic K p₀ t‖ := by abel_nf
    _ ≤ ‖u - canonicalHomoclinic K p₀ t‖ + ‖canonicalHomoclinic K p₀ t‖ := norm_add_le _ _
    _ ≤ δ₀ + Real.sqrt (2 * p₀ / K) := add_le_add hu hbd
    _ < Real.sqrt (2 * p₀ / K) + δ₀ + 1 := by linarith

/-! #### Hardware-Frame Time-Reversal Symmetry (`Kerr_cat_qubit_Arxiv.tex:370-379`) -/

/-- Exact time-reversal symmetry of `canonicalHomoclinic`:
`canonicalHomoclinic K p₀ (-t) = (-y_h(t), -x_h(t))`. -/
theorem canonicalHomoclinic_neg_time (K p₀ t : ℝ) :
    canonicalHomoclinic K p₀ (-t) =
      (-(canonicalHomoclinic K p₀ t).2, -(canonicalHomoclinic K p₀ t).1) := by
  have h1 : -p₀ * -t = p₀ * t := by ring
  have h2 : p₀ * -t = -p₀ * t := by ring
  have h3 : 2 * p₀ * -t = -(2 * p₀ * t) := by ring
  rw [canonicalHomoclinic_apply, canonicalHomoclinic_apply]
  ext <;> dsimp
  · rw [h1, h3, Real.cosh_neg]; ring
  · rw [h2, h3, Real.cosh_neg]; ring

/-- Rotated-frame parity of `canonicalHomoclinic`: `X_h` is odd in `t` and `Y_h` is even in `t`. -/
theorem rotatedFrameEquiv_canonicalHomoclinic_neg_time (K p₀ t : ℝ) :
    (rotatedFrameEquiv (canonicalHomoclinic K p₀ (-t))).1 =
      -(rotatedFrameEquiv (canonicalHomoclinic K p₀ t)).1 ∧
    (rotatedFrameEquiv (canonicalHomoclinic K p₀ (-t))).2 =
      (rotatedFrameEquiv (canonicalHomoclinic K p₀ t)).2 := by
  rw [canonicalHomoclinic_neg_time, rotatedFrameEquiv_apply, rotatedFrameEquiv_apply]; dsimp
  constructor <;> ring

/-- Evenness of the product `x_h(t) * y_h(t)` along `canonicalHomoclinic`. -/
theorem canonicalHomoclinic_prod_even (K p₀ t : ℝ) :
    (canonicalHomoclinic K p₀ (-t)).1 * (canonicalHomoclinic K p₀ (-t)).2 =
      (canonicalHomoclinic K p₀ t).1 * (canonicalHomoclinic K p₀ t).2 := by
  rw [canonicalHomoclinic_neg_time]; dsimp; ring

/-- Hardware-frame parity obstruction: any trajectory `u_h` on `H = 0` (`0 < K`) satisfying
`∀ t, (u_h (-t)).2 = -(u_h t).2` must satisfy `u_h 0 = (0, 0)`. -/
theorem eq_zero_at_zero_of_effectiveHamiltonian_eq_zero_of_odd_snd {K p₀ : ℝ} (hK : 0 < K)
    {u_h : ℝ → ℝ × ℝ} (hH : effectiveHamiltonian 0 K p₀ (u_h 0) = 0)
    (hodd : ∀ t : ℝ, (u_h (-t)).2 = -(u_h t).2) :
    u_h 0 = (0, 0) := by
  have hy0 : (u_h 0).2 = 0 := by have h0 := hodd 0; rw [neg_zero] at h0; linarith
  have hH0 : (K / 4) * (u_h 0).1 ^ 4 = 0 := by rw [effectiveHamiltonian_apply, hy0] at hH; linarith
  have hx0 : (u_h 0).1 = 0 :=
    eq_zero_of_pow_eq_zero ((mul_eq_zero.mp hH0).resolve_left (by positivity))
  exact Prod.ext hx0 hy0

/-- Hardware-frame parity refutation: no nonconstant `H = 0` curve (`0 < K`) can satisfy
`x_h(-t) = x_h(t)` and `y_h(-t) = -y_h(t)`. -/
theorem not_even_fst_of_nonconstant_homoclinic {K p₀ : ℝ} (hK : 0 < K) {u_h : ℝ → ℝ × ℝ}
    (hH : ∀ t : ℝ, effectiveHamiltonian 0 K p₀ (u_h t) = 0) (hne : u_h 0 ≠ (0, 0)) :
    ¬ ((∀ t : ℝ, (u_h (-t)).1 = (u_h t).1) ∧ (∀ t : ℝ, (u_h (-t)).2 = -(u_h t).2)) :=
  fun ⟨_, hodd⟩ ↦ hne (eq_zero_at_zero_of_effectiveHamiltonian_eq_zero_of_odd_snd hK (hH 0) hodd)

/-- Homoclinic parity obstruction: no `Dynamics.IsHomoclinicOrbit` to `(0, 0)` of
`X_{effectiveHamiltonian 0 K p₀}` (`0 < K`) can have odd `y_h`. -/
theorem not_odd_snd_of_isHomoclinicOrbit {K p₀ : ℝ} (hK : 0 < K) {u_h : ℝ → ℝ × ℝ}
    (hhom : Dynamics.IsHomoclinicOrbit
      (TauCeti.stdSymplecticForm.hamiltonianVectorField (effectiveHamiltonian 0 K p₀))
      (0, 0) u_h) :
    ¬ (∀ t : ℝ, (u_h (-t)).2 = -(u_h t).2) := by
  intro hodd
  have hconst : ∀ t : ℝ, effectiveHamiltonian 0 K p₀ (u_h t) =
      effectiveHamiltonian 0 K p₀ (u_h 0) :=
    fun t ↦ effectiveHamiltonian_const_along_orbit hhom.hasDerivAt t 0
  have hlim : Tendsto (fun t ↦ effectiveHamiltonian 0 K p₀ (u_h t)) atTop
      (𝓝 (effectiveHamiltonian 0 K p₀ (0, 0))) :=
    ((contDiff_effectiveHamiltonian 0 K p₀).continuous.tendsto (0, 0)).comp hhom.tendsto_atTop
  rw [effectiveHamiltonian_zero] at hlim
  simp only [hconst] at hlim
  exact hhom.at_zero_ne
    (eq_zero_at_zero_of_effectiveHamiltonian_eq_zero_of_odd_snd hK
      (tendsto_const_nhds_iff.mp hlim) hodd)

/-! #### Exact Resonant Lobe Area `p₀ / K` (`Kerr_cat_qubit_Arxiv.tex:1461`) -/

/-- Exact positive geometric area `A_lobe = p₀ / K` enclosed by one lobe of the resonant
lemniscate separatrix. -/
noncomputable def canonicalLobeArea (K p₀ : ℝ) : ℝ :=
  p₀ / K

/-- Defining equation for `canonicalLobeArea`. -/
theorem canonicalLobeArea_def (K p₀ : ℝ) :
    canonicalLobeArea K p₀ = p₀ / K := by unfold canonicalLobeArea; rfl

/-- Strict positivity of `canonicalLobeArea` for `0 < K`, `0 < p₀`. -/
theorem canonicalLobeArea_pos {K p₀ : ℝ} (hK : 0 < K) (hp₀ : 0 < p₀) :
    0 < canonicalLobeArea K p₀ :=
  div_pos hp₀ hK

/-- Polar integral verification of the lobe area on `θ ∈ [π / 4, 3 π / 4]`:
`(1 / 2) * ∫ θ in (π / 4)..(3 * π / 4), -(2 * p₀ / K) * cos (2 θ) = p₀ / K`. -/
theorem canonicalLobeArea_eq_polar_integral (K p₀ : ℝ) :
    (1 / 2 : ℝ) * ∫ θ in (Real.pi / 4)..(3 * Real.pi / 4),
        (-(2 * p₀ / K) * Real.cos (2 * θ)) =
      canonicalLobeArea K p₀ := by
  let F : ℝ → ℝ := fun θ ↦ -(p₀ / K) * Real.sin (2 * θ)
  have hderiv : ∀ θ ∈ uIcc (Real.pi / 4) (3 * Real.pi / 4),
      HasDerivAt F (-(2 * p₀ / K) * Real.cos (2 * θ)) θ := fun θ _ ↦ by
    have hsin : HasDerivAt (fun φ : ℝ ↦ Real.sin (2 * φ)) (Real.cos (2 * θ) * 2) θ :=
      (Real.hasDerivAt_sin (2 * θ)).comp θ (by simpa using (hasDerivAt_id θ).const_mul 2)
    convert hsin.const_mul (-(p₀ / K)) using 1; ring
  have hint : IntervalIntegrable (fun θ ↦ -(2 * p₀ / K) * Real.cos (2 * θ)) volume
      (Real.pi / 4) (3 * Real.pi / 4) :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint, canonicalLobeArea_def]
  have hs1 : Real.sin (2 * (3 * Real.pi / 4)) = -1 := by
    rw [show 2 * (3 * Real.pi / 4) = Real.pi + Real.pi / 2 by ring, Real.sin_add, Real.sin_pi,
      zero_mul, zero_add, Real.cos_pi, Real.sin_pi_div_two]; ring
  have hs2 : Real.sin (2 * (Real.pi / 4)) = 1 := by
    rw [show 2 * (Real.pi / 4) = Real.pi / 2 by ring, Real.sin_pi_div_two]
  dsimp [F]; rw [hs1, hs2]; ring

/-- Simplification of the symplectic line integrand `x_h y_h' - y_h x_h' = 2 p₀ x_h y_h =
-(2 p₀² / K) / cosh(2 p₀ t)²` along `canonicalHomoclinic`. -/
theorem canonicalHomoclinic_symplectic_integrand {K p₀ : ℝ} (hK : 0 < K) (hp₀ : 0 ≤ p₀)
    (t : ℝ) :
    (canonicalHomoclinic K p₀ t).1 * deriv (fun s ↦ (canonicalHomoclinic K p₀ s).2) t -
        (canonicalHomoclinic K p₀ t).2 * deriv (fun s ↦ (canonicalHomoclinic K p₀ s).1) t =
      2 * p₀ * ((canonicalHomoclinic K p₀ t).1 * (canonicalHomoclinic K p₀ t).2) ∧
    (canonicalHomoclinic K p₀ t).1 * deriv (fun s ↦ (canonicalHomoclinic K p₀ s).2) t -
        (canonicalHomoclinic K p₀ t).2 * deriv (fun s ↦ (canonicalHomoclinic K p₀ s).1) t =
      -(2 * p₀ ^ 2 / K) / Real.cosh (2 * p₀ * t) ^ 2 := by
  have hder := canonicalHomoclinic_hasDerivAt hK hp₀ t
  have hx : HasDerivAt (fun s ↦ (canonicalHomoclinic K p₀ s).1) _ t :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hder
  have hy : HasDerivAt (fun s ↦ (canonicalHomoclinic K p₀ s).2) _ t :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hder
  rw [hx.deriv, hy.deriv, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    hamiltonianVectorField_effectiveHamiltonian, planarKpoField_apply]
  have hH := effectiveHamiltonian_canonicalHomoclinic_eq_zero hK hp₀ t
  rw [effectiveHamiltonian_apply] at hH
  have h1 : (canonicalHomoclinic K p₀ t).1 *
        (-(p₀ + 0 / 2) * (canonicalHomoclinic K p₀ t).2 - 0 * (canonicalHomoclinic K p₀ t).1 -
          K * (canonicalHomoclinic K p₀ t).1 *
            ((canonicalHomoclinic K p₀ t).1 ^ 2 + (canonicalHomoclinic K p₀ t).2 ^ 2)) -
      (canonicalHomoclinic K p₀ t).2 *
        ((p₀ - 0 / 2) * (canonicalHomoclinic K p₀ t).1 + 0 * (canonicalHomoclinic K p₀ t).2 +
          K * (canonicalHomoclinic K p₀ t).2 *
            ((canonicalHomoclinic K p₀ t).1 ^ 2 + (canonicalHomoclinic K p₀ t).2 ^ 2)) =
      2 * p₀ * ((canonicalHomoclinic K p₀ t).1 * (canonicalHomoclinic K p₀ t).2) := by
    simp only [zero_div, sub_zero, add_zero, zero_mul]
    linear_combination -4 * hH
  refine ⟨h1, ?_⟩
  rw [h1, canonicalHomoclinic_prod hK hp₀ t]; ring

private lemma integrable_sech_sq {a : ℝ} (ha : 0 < a) :
    Integrable (fun t : ℝ ↦ (1 : ℝ) / Real.cosh (2 * a * t) ^ 2) volume := by
  have hint_pos : IntegrableOn (fun t : ℝ ↦ 4 * Real.exp (-(4 * a) * |t|)) (Ioi 0) volume :=
    MeasureTheory.IntegrableOn.congr_fun
      ((integrableOn_exp_mul_Ioi (a := -(4 * a)) (by linarith) 0).const_mul 4)
      (fun t ht ↦ by rw [abs_of_pos (mem_Ioi.mp ht)]) measurableSet_Ioi
  have hint_neg : IntegrableOn (fun t : ℝ ↦ 4 * Real.exp (-(4 * a) * |t|)) (Iic 0) volume :=
    MeasureTheory.IntegrableOn.congr_fun
      ((integrableOn_exp_mul_Iic (a := 4 * a) (by linarith) 0).const_mul 4)
      (fun t ht ↦ by rw [abs_of_nonpos (mem_Iic.mp ht)]; ring_nf) measurableSet_Iic
  have hint_bd : Integrable (fun t : ℝ ↦ 4 * Real.exp (-(4 * a) * |t|)) volume := by
    rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ))]; exact hint_neg.union hint_pos
  refine hint_bd.mono ?_ (Filter.Eventually.of_forall fun t ↦ ?_)
  · exact (Continuous.aestronglyMeasurable
      (continuous_const.div ((Real.continuous_cosh.comp (continuous_const.mul continuous_id)).pow 2)
        fun t ↦ pow_ne_zero 2 (Real.cosh_pos _).ne'))
  · rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity),
      one_div, ← inv_pow]
    calc (Real.cosh (2 * a * t))⁻¹ ^ 2
        ≤ (2 * Real.exp (-(2 * a * |t|))) ^ 2 :=
          pow_le_pow_left₀ (by positivity) (inv_cosh_le_two_exp_neg_abs a t) 2
      _ = 4 * Real.exp (-(4 * a) * |t|) := by rw [mul_pow, ← Real.exp_nat_mul]; ring_nf

/-- Integrability of the symplectic line integrand along `canonicalHomoclinic K p₀` for `0 < K`,
`0 < p₀`. -/
theorem canonicalHomoclinic_signed_area_integrable {K p₀ : ℝ} (hK : 0 < K) (hp₀ : 0 < p₀) :
    Integrable (fun t : ℝ ↦
      (canonicalHomoclinic K p₀ t).1 * deriv (fun s ↦ (canonicalHomoclinic K p₀ s).2) t -
        (canonicalHomoclinic K p₀ t).2 * deriv (fun s ↦ (canonicalHomoclinic K p₀ s).1) t)
      volume := by
  have heq : (fun t : ℝ ↦
      (canonicalHomoclinic K p₀ t).1 * deriv (fun s ↦ (canonicalHomoclinic K p₀ s).2) t -
        (canonicalHomoclinic K p₀ t).2 * deriv (fun s ↦ (canonicalHomoclinic K p₀ s).1) t) =
      fun t : ℝ ↦ -(2 * p₀ ^ 2 / K) * ((1 : ℝ) / Real.cosh (2 * p₀ * t) ^ 2) := by
    funext t; rw [(canonicalHomoclinic_symplectic_integrand hK hp₀.le t).2]; ring
  rw [heq]; exact (integrable_sech_sq hp₀).const_mul _

/-- Signed symplectic area (improper line integral): along `canonicalHomoclinic K p₀`
(`0 < K`, `0 < p₀`), `(1 / 2) * ∫ t, (x_h t * deriv y_h t - y_h t * deriv x_h t)` equals
`-canonicalLobeArea K p₀` (`-(p₀ / K)`). -/
theorem canonicalHomoclinic_signed_area {K p₀ : ℝ} (hK : 0 < K) (hp₀ : 0 < p₀) :
    (1 / 2 : ℝ) * ∫ t : ℝ,
        ((canonicalHomoclinic K p₀ t).1 * deriv (fun s ↦ (canonicalHomoclinic K p₀ s).2) t -
          (canonicalHomoclinic K p₀ t).2 * deriv (fun s ↦ (canonicalHomoclinic K p₀ s).1) t) =
      -canonicalLobeArea K p₀ := by
  have hcongr : ∫ t : ℝ,
      ((canonicalHomoclinic K p₀ t).1 * deriv (fun s ↦ (canonicalHomoclinic K p₀ s).2) t -
        (canonicalHomoclinic K p₀ t).2 * deriv (fun s ↦ (canonicalHomoclinic K p₀ s).1) t) =
      ∫ t : ℝ, -(2 * p₀ ^ 2 / K) / Real.cosh (2 * p₀ * t) ^ 2 :=
    MeasureTheory.integral_congr_ae
      (Filter.Eventually.of_forall fun t ↦ (canonicalHomoclinic_symplectic_integrand hK hp₀.le t).2)
  let F : ℝ → ℝ := fun t ↦ -(p₀ / K) * Real.tanh (2 * p₀ * t)
  have hderiv : ∀ t : ℝ,
      HasDerivAt F (-(2 * p₀ ^ 2 / K) / Real.cosh (2 * p₀ * t) ^ 2) t := fun t ↦ by
    have htanh : HasDerivAt (fun s : ℝ ↦ Real.tanh (2 * p₀ * s))
        ((1 / Real.cosh (2 * p₀ * t) ^ 2) * (2 * p₀)) t :=
      (Real.hasDerivAt_tanh (2 * p₀ * t)).comp t
        (by simpa using (hasDerivAt_id t).const_mul (2 * p₀))
    convert htanh.const_mul (-(p₀ / K)) using 1; ring
  have hint : Integrable (fun t : ℝ ↦ -(2 * p₀ ^ 2 / K) / Real.cosh (2 * p₀ * t) ^ 2) volume := by
    have heq : (fun t : ℝ ↦ -(2 * p₀ ^ 2 / K) / Real.cosh (2 * p₀ * t) ^ 2) =
        fun t : ℝ ↦ -(2 * p₀ ^ 2 / K) * ((1 : ℝ) / Real.cosh (2 * p₀ * t) ^ 2) := by
      funext t; ring
    rw [heq]; exact (integrable_sech_sq hp₀).const_mul _
  have hbot : Tendsto F atBot (𝓝 (p₀ / K)) := by
    have h1 : Tendsto (fun t : ℝ ↦ -(p₀ / K) * Real.tanh (2 * p₀ * t))
        atBot (𝓝 (-(p₀ / K) * -1)) :=
      tendsto_const_nhds.mul
        (Real.tendsto_tanh_atBot.comp (tendsto_id.const_mul_atBot (by positivity : 0 < 2 * p₀)))
    change Tendsto F atBot (𝓝 (-(p₀ / K) * -1)) at h1
    rwa [mul_neg_one, neg_neg] at h1
  have htop : Tendsto F atTop (𝓝 (-(p₀ / K))) := by
    have h1 : Tendsto (fun t : ℝ ↦ -(p₀ / K) * Real.tanh (2 * p₀ * t))
        atTop (𝓝 (-(p₀ / K) * 1)) :=
      tendsto_const_nhds.mul
        (Real.tendsto_tanh_atTop.comp (tendsto_id.const_mul_atTop (by positivity : 0 < 2 * p₀)))
    change Tendsto F atTop (𝓝 (-(p₀ / K) * 1)) at h1
    rwa [mul_one] at h1
  rw [hcongr, MeasureTheory.integral_of_hasDerivAt_of_tendsto hderiv hint hbot htop,
    canonicalLobeArea_def]
  ring

/-- Resonant lobe-area refutation: for `0 < K` and `0 < p₀`,
`canonicalLobeArea K p₀ ≠ 4 * p₀ / (3 * K)` (`Kerr_cat_qubit_Arxiv.tex:1461`). -/
theorem canonicalLobeArea_ne_paper_claim {K p₀ : ℝ} (hK : 0 < K) (hp₀ : 0 < p₀) :
    canonicalLobeArea K p₀ ≠ 4 * p₀ / (3 * K) := by
  rw [canonicalLobeArea_def]
  intro h
  have hpos : 0 < p₀ / K := div_pos hp₀ hK
  rw [show 4 * p₀ / (3 * K) = (4 / 3 : ℝ) * (p₀ / K) by ring] at h
  linarith

/-! #### Appendix A.2 Homoclinic Time Orientation (`Kerr_cat_qubit_Arxiv.tex:1488-1495`) -/

/-- The Appendix A.2 homoclinic ansatz (`Kerr_cat_qubit_Arxiv.tex:1488-1495`) with reversed
exponential signs: `paperHomoclinicAnsatz K p₀ t = canonicalHomoclinic K p₀ (-t)`. -/
noncomputable def paperHomoclinicAnsatz (K p₀ t : ℝ) : ℝ × ℝ :=
  (Real.sqrt (p₀ / K) * Real.exp (p₀ * t) / Real.cosh (2 * p₀ * t),
    -Real.sqrt (p₀ / K) * Real.exp (-p₀ * t) / Real.cosh (2 * p₀ * t))

/-- Defining function equation for `paperHomoclinicAnsatz`. -/
theorem paperHomoclinicAnsatz_def (K p₀ : ℝ) :
    paperHomoclinicAnsatz K p₀ = fun t ↦
      (Real.sqrt (p₀ / K) * Real.exp (p₀ * t) / Real.cosh (2 * p₀ * t),
        -Real.sqrt (p₀ / K) * Real.exp (-p₀ * t) / Real.cosh (2 * p₀ * t)) := by
  unfold paperHomoclinicAnsatz; rfl

/-- Applied evaluation formula for `paperHomoclinicAnsatz`. -/
@[simp]
theorem paperHomoclinicAnsatz_apply (K p₀ t : ℝ) :
    paperHomoclinicAnsatz K p₀ t =
      (Real.sqrt (p₀ / K) * Real.exp (p₀ * t) / Real.cosh (2 * p₀ * t),
        -Real.sqrt (p₀ / K) * Real.exp (-p₀ * t) / Real.cosh (2 * p₀ * t)) := by
  unfold paperHomoclinicAnsatz; rfl

/-- `paperHomoclinicAnsatz K p₀ t` is the time reversal `canonicalHomoclinic K p₀ (-t)`. -/
theorem paperHomoclinicAnsatz_eq_neg_time (K p₀ t : ℝ) :
    paperHomoclinicAnsatz K p₀ t = canonicalHomoclinic K p₀ (-t) := by
  have h1 : -p₀ * -t = p₀ * t := by ring
  have h2 : p₀ * -t = -p₀ * t := by ring
  have h3 : 2 * p₀ * -t = -(2 * p₀ * t) := by ring
  rw [paperHomoclinicAnsatz_apply, canonicalHomoclinic_apply]
  ext <;> dsimp
  · rw [h1, h3, Real.cosh_neg]
  · rw [h2, h3, Real.cosh_neg]

/-- `paperHomoclinicAnsatz K p₀ t` lies on the zero-energy contour `H = 0`. -/
theorem effectiveHamiltonian_paperHomoclinicAnsatz_eq_zero {K p₀ : ℝ} (hK : 0 < K)
    (hp₀ : 0 ≤ p₀) (t : ℝ) :
    effectiveHamiltonian 0 K p₀ (paperHomoclinicAnsatz K p₀ t) = 0 := by
  rw [paperHomoclinicAnsatz_eq_neg_time]
  exact effectiveHamiltonian_canonicalHomoclinic_eq_zero hK hp₀ (-t)

/-- `paperHomoclinicAnsatz K p₀` vanishes as `t → ±∞`. -/
theorem paperHomoclinicAnsatz_tendsto_atTop_atBot (K : ℝ) {p₀ : ℝ} (hp₀ : 0 < p₀) :
    Tendsto (paperHomoclinicAnsatz K p₀) atTop (𝓝 (0, 0)) ∧
      Tendsto (paperHomoclinicAnsatz K p₀) atBot (𝓝 (0, 0)) := by
  have heq : paperHomoclinicAnsatz K p₀ = fun t ↦ canonicalHomoclinic K p₀ (-t) :=
    funext (paperHomoclinicAnsatz_eq_neg_time K p₀)
  have hlim := canonicalHomoclinic_tendsto_atTop_atBot K hp₀
  rw [heq]
  exact ⟨hlim.2.comp tendsto_neg_atTop_atBot, hlim.1.comp tendsto_neg_atBot_atTop⟩

/-- Reversed-time ODE: `paperHomoclinicAnsatz K p₀` solves `u'(t) = -X_H(u(t))` at every
`t : ℝ`. -/
theorem paperHomoclinicAnsatz_hasDerivAt_neg {K p₀ : ℝ} (hK : 0 < K) (hp₀ : 0 ≤ p₀) (t : ℝ) :
    HasDerivAt (paperHomoclinicAnsatz K p₀)
      (-(TauCeti.stdSymplecticForm.hamiltonianVectorField (effectiveHamiltonian 0 K p₀)
        (paperHomoclinicAnsatz K p₀ t))) t := by
  have hd : HasDerivAt (canonicalHomoclinic K p₀ ∘ Neg.neg)
      (-(TauCeti.stdSymplecticForm.hamiltonianVectorField (effectiveHamiltonian 0 K p₀)
        (paperHomoclinicAnsatz K p₀ t))) t := by
    refine ((canonicalHomoclinic_hasDerivAt hK hp₀ (-t)).scomp t (hasDerivAt_neg t)).congr_deriv ?_
    rw [paperHomoclinicAnsatz_eq_neg_time]; simp
  exact hd.congr_of_eventuallyEq
    (Filter.Eventually.of_forall (paperHomoclinicAnsatz_eq_neg_time K p₀))

/-- Forward-ODE failure at `t = 0`: `paperHomoclinicAnsatz K p₀` fails `u'(0) = X_H(u(0))` for
`0 < K`, `0 < p₀`. -/
theorem paperHomoclinicAnsatz_not_hasDerivAt_zero {K p₀ : ℝ} (hK : 0 < K) (hp₀ : 0 < p₀) :
    ¬ HasDerivAt (paperHomoclinicAnsatz K p₀)
      (TauCeti.stdSymplecticForm.hamiltonianVectorField (effectiveHamiltonian 0 K p₀)
        (paperHomoclinicAnsatz K p₀ 0)) 0 := by
  intro hpos
  have heq := hpos.unique (paperHomoclinicAnsatz_hasDerivAt_neg hK hp₀.le 0)
  have hfst := congrArg Prod.fst heq
  have hsnd := congrArg Prod.snd heq
  simp only [Prod.fst_neg, Prod.snd_neg] at hfst hsnd
  have h0 : TauCeti.stdSymplecticForm.hamiltonianVectorField (effectiveHamiltonian 0 K p₀)
      (paperHomoclinicAnsatz K p₀ 0) = 0 := by
    ext <;> simp only [Prod.fst_zero, Prod.snd_zero] <;> linarith
  rw [paperHomoclinicAnsatz_eq_neg_time, neg_zero] at h0
  exact canonicalHomoclinic_nonzero_vel_zero hK hp₀ h0

/-- Reversed signed area: along `paperHomoclinicAnsatz K p₀` (`0 < K`, `0 < p₀`),
`(1 / 2) * ∫ t, (x_h t * deriv y_h t - y_h t * deriv x_h t) = +canonicalLobeArea K p₀ > 0`. -/
theorem paperHomoclinicAnsatz_signed_area {K p₀ : ℝ} (hK : 0 < K) (hp₀ : 0 < p₀) :
    (1 / 2 : ℝ) * ∫ t : ℝ,
        ((paperHomoclinicAnsatz K p₀ t).1 * deriv (fun s ↦ (paperHomoclinicAnsatz K p₀ s).2) t -
          (paperHomoclinicAnsatz K p₀ t).2 * deriv (fun s ↦ (paperHomoclinicAnsatz K p₀ s).1) t) =
      canonicalLobeArea K p₀ := by
  let g : ℝ → ℝ := fun t ↦
    (canonicalHomoclinic K p₀ t).1 * deriv (fun s ↦ (canonicalHomoclinic K p₀ s).2) t -
      (canonicalHomoclinic K p₀ t).2 * deriv (fun s ↦ (canonicalHomoclinic K p₀ s).1) t
  have hpt : ∀ t : ℝ,
      ((paperHomoclinicAnsatz K p₀ t).1 * deriv (fun s ↦ (paperHomoclinicAnsatz K p₀ s).2) t -
        (paperHomoclinicAnsatz K p₀ t).2 * deriv (fun s ↦ (paperHomoclinicAnsatz K p₀ s).1) t) =
      -g (-t) := fun t ↦ by
    dsimp [g]
    have hder := canonicalHomoclinic_hasDerivAt hK hp₀.le (-t)
    have hder_p := paperHomoclinicAnsatz_hasDerivAt_neg hK hp₀.le t
    have hxc : HasDerivAt (fun s ↦ (canonicalHomoclinic K p₀ s).1) _ (-t) :=
      (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt (-t) hder
    have hyc : HasDerivAt (fun s ↦ (canonicalHomoclinic K p₀ s).2) _ (-t) :=
      (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt (-t) hder
    have hxp : HasDerivAt (fun s ↦ (paperHomoclinicAnsatz K p₀ s).1) _ t :=
      (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hder_p
    have hyp : HasDerivAt (fun s ↦ (paperHomoclinicAnsatz K p₀ s).2) _ t :=
      (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hder_p
    rw [hxc.deriv, hyc.deriv, hxp.deriv, hyp.deriv, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd', paperHomoclinicAnsatz_eq_neg_time]
    simp only [Prod.fst_neg, Prod.snd_neg]
    ring
  have hcongr : ∫ t : ℝ,
      ((paperHomoclinicAnsatz K p₀ t).1 * deriv (fun s ↦ (paperHomoclinicAnsatz K p₀ s).2) t -
        (paperHomoclinicAnsatz K p₀ t).2 * deriv (fun s ↦ (paperHomoclinicAnsatz K p₀ s).1) t) =
      -∫ t : ℝ, g t := by
    rw [MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall hpt), integral_neg,
      MeasureTheory.integral_neg_eq_self]
  rw [hcongr, mul_neg]; dsimp [g]
  rw [canonicalHomoclinic_signed_area hK hp₀, neg_neg]

end HomoclinicAndErrata

end Papers.arxiv_2604_24042

end
