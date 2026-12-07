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

public import PaperLib.Analysis.ODE.PlanarEquilibrium
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-!
# Nonautonomous Kerr-Cat Qubit Model, Baseline Origin Stability, and Frozen Equilibria

Formalizes Section 2 and Appendix A.1 of Stephen Wiggins, *Lobe Dynamics, Phase-Space Transport,
and Non-Adiabatic Leakage Thresholds in the Nonautonomous Kerr-Cat Qubit* (`arXiv:2604.24042v1`)
under standard Lean axioms:

1. **Complex KPO and Cartesian planar vector field**: the rotating-frame Kerr-nonlinear parametric
   oscillator right-hand side `complexKpoRHS`, its Cartesian planar vector field `planarKpoField`,
   the exact ODE equivalence between complex and planar trajectories, and `ContDiff ℝ ⊤`
   smoothness.
2. **Autonomous baseline at the origin**: the vacuum fixed point `(0, 0)`, the origin Jacobian
   matrix `kpoOriginJacobian` and continuous linear map `kpoOriginJacobianCLM`, Fréchet
   differentiability at `(0, 0)` (and at arbitrary points), trace `-κ`, determinant
   `Δ ^ 2 + (κ / 2) ^ 2 - p₀ ^ 2`, exact characteristic polynomial roots, threshold
   `kpoThreshold κ Δ = √(Δ ^ 2 + (κ / 2) ^ 2)`, sub-threshold linear and nonlinear asymptotic
   stability (`ODE.IsLocallyAsymptoticallyStable`), and super-threshold hyperbolic saddle
   eigenstructure (`lamNeg < 0 < lamPos`, linearly independent eigenvectors, diagonalizing linear
   equivalence, and Lyapunov instability), including the undamped limit `κ = 0`.
3. **Appendix A.1 frozen-time resonant nonzero equilibria**: the radius squared
   `frozenResonantRadiusSq` and symmetric equilibrium branches `frozenResonantEqPos` and
   `frozenResonantEqNeg` for `Δ = 0` and `κ / 2 < pVal`, together with a complete characterization
   of all equilibria of `planarKpoField κ 0 K pVal`.

## Main declarations

* `complexKpoRHS`, `planarKpoField`, `complexKpoRHS_eq_planarKpoField`,
  `hasDerivAt_complexKpo_iff_planarKpoField`, `contDiff_planarKpoField`.
* `planarKpoField_zero`, `kpoOriginJacobian`, `kpoOriginJacobianCLM`,
  `hasFDerivAt_planarKpoField_zero`, `kpoOriginJacobian_trace`, `kpoOriginJacobian_det`,
  `kpoOriginJacobian_charpoly_roots`, `kpoThreshold`,
  `origin_linear_stable_of_lt_threshold`, `origin_locallyAsymptoticallyStable_of_lt_threshold`,
  `origin_saddle_of_gt_threshold`, `origin_saddle_undamped`.
* `frozenResonantRadiusSq`, `frozenResonantEqPos`, `frozenResonantEqNeg`,
  `planarKpoField_frozenResonantEqPos`, `planarKpoField_frozenResonantEqNeg`,
  `frozenResonantEq_complete`, `planarKpoField_resonant_eq_zero_iff`.

## Source correspondence

- `Kerr_cat_qubit_Arxiv.tex:116-170` (Eqs. (1)–(3)): `complexKpoRHS`, `planarKpoField`,
  `complexKpoRHS_eq_planarKpoField`, `hasDerivAt_complexKpo_iff_planarKpoField`,
  `hasDerivAt_complexKpo_iff_coords`, `contDiff_planarKpoField`.
- `Kerr_cat_qubit_Arxiv.tex:171-209`: `planarKpoField_zero`, `kpoOriginJacobian`,
  `kpoOriginJacobianCLM`, `hasFDerivAt_planarKpoField_zero`, `kpoOriginJacobian_trace`,
  `kpoOriginJacobian_det`, `kpoOriginJacobian_charpoly_roots`, `kpoThreshold`,
  `origin_linear_stable_of_lt_threshold`, `origin_locallyAsymptoticallyStable_of_lt_threshold`,
  `origin_saddle_of_gt_threshold`, `origin_not_isLyapunovStable_of_gt_threshold`,
  `origin_saddle_undamped`.
- `Kerr_cat_qubit_Arxiv.tex:1436-1450`: `frozenResonantRadiusSq`, `frozenResonantEqPos`,
  `frozenResonantEqNeg`, `frozenResonantEqPos_radiusSq`, `frozenResonantEqPos_quartic`,
  `frozenResonantEqPos_snd_eq`, `planarKpoField_frozenResonantEqPos`,
  `frozenResonantEqNeg_radiusSq`, `frozenResonantEqNeg_quartic`,
  `frozenResonantEqNeg_snd_eq`, `planarKpoField_frozenResonantEqNeg`,
  `frozenResonantEq_complete`, `planarKpoField_resonant_eq_zero_iff`.
-/

public section

namespace Papers.arxiv_2604_24042

/-! ### 1. Complex KPO and Cartesian Planar Vector Field -/

section ComplexAndPlanar

/-- Complex rotating-frame Kerr-nonlinear parametric oscillator (KPO) vector field at
instantaneous pump amplitude `pVal`:
`-(κ / 2 + i * Δ) * α - i * K * |α|^2 * α + pVal * conj α`. -/
noncomputable def complexKpoRHS (κ Δ K pVal : ℝ) (α : ℂ) : ℂ :=
  -((κ : ℂ) / 2 + Complex.I * (Δ : ℂ)) * α -
    Complex.I * (K : ℂ) * (Complex.normSq α : ℂ) * α + (pVal : ℂ) * star α

/-- Defining function equation for `complexKpoRHS`. -/
theorem complexKpoRHS_def (κ Δ K pVal : ℝ) :
    complexKpoRHS κ Δ K pVal = fun α ↦
      -((κ : ℂ) / 2 + Complex.I * (Δ : ℂ)) * α -
        Complex.I * (K : ℂ) * (Complex.normSq α : ℂ) * α + (pVal : ℂ) * star α := by
  unfold complexKpoRHS; rfl

/-- Applied defining equation for `complexKpoRHS`. -/
theorem complexKpoRHS_apply (κ Δ K pVal : ℝ) (α : ℂ) :
    complexKpoRHS κ Δ K pVal α =
      -((κ : ℂ) / 2 + Complex.I * (Δ : ℂ)) * α -
        Complex.I * (K : ℂ) * (Complex.normSq α : ℂ) * α + (pVal : ℂ) * star α := by
  unfold complexKpoRHS; rfl

/-- Real part of `complexKpoRHS`, matching the `ẋ` equation in Cartesian coordinates. -/
@[simp]
theorem complexKpoRHS_re (κ Δ K pVal : ℝ) (α : ℂ) :
    (complexKpoRHS κ Δ K pVal α).re =
      (pVal - κ / 2) * α.re + Δ * α.im + K * α.im * (α.re ^ 2 + α.im ^ 2) := by
  rw [complexKpoRHS_apply, show (κ : ℂ) / 2 = ((κ / 2 : ℝ) : ℂ) by push_cast; rfl]
  simp [Complex.normSq_apply]
  ring

/-- Imaginary part of `complexKpoRHS`, matching the `ẏ` equation in Cartesian coordinates. -/
@[simp]
theorem complexKpoRHS_im (κ Δ K pVal : ℝ) (α : ℂ) :
    (complexKpoRHS κ Δ K pVal α).im =
      -(pVal + κ / 2) * α.im - Δ * α.re - K * α.re * (α.re ^ 2 + α.im ^ 2) := by
  rw [complexKpoRHS_apply, show (κ : ℂ) / 2 = ((κ / 2 : ℝ) : ℂ) by push_cast; rfl]
  simp [Complex.normSq_apply]
  ring

/-- The complex KPO right-hand side vanishes at `α = 0`. -/
@[simp]
theorem complexKpoRHS_zero (κ Δ K pVal : ℝ) : complexKpoRHS κ Δ K pVal 0 = 0 := by
  apply Complex.ext <;> simp

/-- Odd inversion symmetry of `complexKpoRHS`: `complexKpoRHS (-α) = -complexKpoRHS α`. -/
theorem complexKpoRHS_neg (κ Δ K pVal : ℝ) (α : ℂ) :
    complexKpoRHS κ Δ K pVal (-α) = -complexKpoRHS κ Δ K pVal α := by
  apply Complex.ext <;> simp <;> ring

/-- Cartesian planar KPO vector field on `(x, y) : ℝ × ℝ` at instantaneous pump amplitude
`pVal`. -/
noncomputable def planarKpoField (κ Δ K pVal : ℝ) (u : ℝ × ℝ) : ℝ × ℝ :=
  ((pVal - κ / 2) * u.1 + Δ * u.2 + K * u.2 * (u.1 ^ 2 + u.2 ^ 2),
    -(pVal + κ / 2) * u.2 - Δ * u.1 - K * u.1 * (u.1 ^ 2 + u.2 ^ 2))

/-- Defining function equation for `planarKpoField`. -/
theorem planarKpoField_def (κ Δ K pVal : ℝ) :
    planarKpoField κ Δ K pVal = fun u ↦
      ((pVal - κ / 2) * u.1 + Δ * u.2 + K * u.2 * (u.1 ^ 2 + u.2 ^ 2),
        -(pVal + κ / 2) * u.2 - Δ * u.1 - K * u.1 * (u.1 ^ 2 + u.2 ^ 2)) := by
  unfold planarKpoField; rfl

/-- Applied evaluation formula for `planarKpoField`. -/
@[simp]
theorem planarKpoField_apply (κ Δ K pVal : ℝ) (u : ℝ × ℝ) :
    planarKpoField κ Δ K pVal u =
      ((pVal - κ / 2) * u.1 + Δ * u.2 + K * u.2 * (u.1 ^ 2 + u.2 ^ 2),
        -(pVal + κ / 2) * u.2 - Δ * u.1 - K * u.1 * (u.1 ^ 2 + u.2 ^ 2)) := by
  unfold planarKpoField; rfl

/-- First component of `planarKpoField`. -/
theorem planarKpoField_fst (κ Δ K pVal : ℝ) (u : ℝ × ℝ) :
    (planarKpoField κ Δ K pVal u).1 =
      (pVal - κ / 2) * u.1 + Δ * u.2 + K * u.2 * (u.1 ^ 2 + u.2 ^ 2) := by
  rw [planarKpoField_apply]

/-- Second component of `planarKpoField`. -/
theorem planarKpoField_snd (κ Δ K pVal : ℝ) (u : ℝ × ℝ) :
    (planarKpoField κ Δ K pVal u).2 =
      -(pVal + κ / 2) * u.2 - Δ * u.1 - K * u.1 * (u.1 ^ 2 + u.2 ^ 2) := by
  rw [planarKpoField_apply]

/-- Odd inversion symmetry of `planarKpoField`: `planarKpoField (-u) = -planarKpoField u`. -/
theorem planarKpoField_neg (κ Δ K pVal : ℝ) (u : ℝ × ℝ) :
    planarKpoField κ Δ K pVal (-u) = -planarKpoField κ Δ K pVal u := by
  ext <;> simp <;> ring

/-- Exact Cartesian equivalence of `complexKpoRHS` evaluated at `u.1 + i * u.2` and
`planarKpoField`. -/
theorem complexKpoRHS_eq_planarKpoField (κ Δ K pVal : ℝ) (u : ℝ × ℝ) :
    ((complexKpoRHS κ Δ K pVal ((u.1 : ℂ) + Complex.I * (u.2 : ℂ))).re,
      (complexKpoRHS κ Δ K pVal ((u.1 : ℂ) + Complex.I * (u.2 : ℂ))).im) =
      planarKpoField κ Δ K pVal u := by
  ext <;> simp

/-- Real/imaginary coordinate pair of `complexKpoRHS` equals `planarKpoField (α.re, α.im)`. -/
theorem complexKpoRHS_toPair (κ Δ K pVal : ℝ) (α : ℂ) :
    ((complexKpoRHS κ Δ K pVal α).re, (complexKpoRHS κ Δ K pVal α).im) =
      planarKpoField κ Δ K pVal (α.re, α.im) := by
  ext <;> simp

/-- Exact ODE equivalence between the complex nonautonomous KPO equation and the planar Cartesian
vector field `planarKpoField` at time `t`. -/
theorem hasDerivAt_complexKpo_iff_planarKpoField (κ Δ K : ℝ) (p : ℝ → ℝ) (α : ℝ → ℂ) (t : ℝ) :
    HasDerivAt α (complexKpoRHS κ Δ K (p t) (α t)) t ↔
      HasDerivAt (fun s ↦ ((α s).re, (α s).im))
        (planarKpoField κ Δ K (p t) ((α t).re, (α t).im)) t := by
  rw [← complexKpoRHS_toPair]
  constructor
  · intro h
    exact (Complex.reCLM.hasFDerivAt.comp_hasDerivAt t h).prodMk
      (Complex.imCLM.hasFDerivAt.comp_hasDerivAt t h)
  · intro h
    have hre : HasDerivAt (fun s ↦ (α s).re) (complexKpoRHS κ Δ K (p t) (α t)).re t :=
      (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t h
    have him : HasDerivAt (fun s ↦ (α s).im) (complexKpoRHS κ Δ K (p t) (α t)).im t :=
      (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t h
    have hcomb := (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t hre).add
      ((Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t him).mul_const Complex.I)
    convert hcomb using 1
    · ext s
      simp only [Pi.add_apply, Function.comp_apply, Complex.ofRealCLM_apply, Complex.re_add_im]
    · simp only [Complex.ofRealCLM_apply, Complex.re_add_im]

/-- Componentwise Cartesian ODE equivalence matching the `ẋ` and `ẏ` equations. -/
theorem hasDerivAt_complexKpo_iff_coords (κ Δ K : ℝ) (p : ℝ → ℝ) (α : ℝ → ℂ) (t : ℝ) :
    HasDerivAt α (complexKpoRHS κ Δ K (p t) (α t)) t ↔
      HasDerivAt (fun s ↦ (α s).re)
        ((p t - κ / 2) * (α t).re + Δ * (α t).im +
          K * (α t).im * ((α t).re ^ 2 + (α t).im ^ 2)) t ∧
      HasDerivAt (fun s ↦ (α s).im)
        (-(p t + κ / 2) * (α t).im - Δ * (α t).re -
          K * (α t).re * ((α t).re ^ 2 + (α t).im ^ 2)) t := by
  rw [hasDerivAt_complexKpo_iff_planarKpoField]
  constructor
  · intro h
    exact ⟨(ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t h,
      (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t h⟩
  · rintro ⟨h1, h2⟩
    exact h1.prodMk h2

/-- Smoothness (`ContDiff ℝ ⊤`) of the polynomial planar KPO vector field. -/
theorem contDiff_planarKpoField (κ Δ K pVal : ℝ) :
    ContDiff ℝ ⊤ (planarKpoField κ Δ K pVal) := by
  rw [planarKpoField_def]
  have hf1 : ContDiff ℝ ⊤ (fun u : ℝ × ℝ ↦
      (pVal - κ / 2) * u.1 + Δ * u.2 + K * u.2 * (u.1 ^ 2 + u.2 ^ 2)) :=
    ((contDiff_const.mul contDiff_fst).add (contDiff_const.mul contDiff_snd)).add
      ((contDiff_const.mul contDiff_snd).mul
        ((contDiff_fst.pow 2).add (contDiff_snd.pow 2)))
  have hf2 : ContDiff ℝ ⊤ (fun u : ℝ × ℝ ↦
      -(pVal + κ / 2) * u.2 - Δ * u.1 - K * u.1 * (u.1 ^ 2 + u.2 ^ 2)) :=
    ((contDiff_const.mul contDiff_snd).sub (contDiff_const.mul contDiff_fst)).sub
      ((contDiff_const.mul contDiff_fst).mul
        ((contDiff_fst.pow 2).add (contDiff_snd.pow 2)))
  exact hf1.prodMk hf2

end ComplexAndPlanar

/-! ### 2. Autonomous Baseline at the Origin, Linear Stability, and Saddle Structure -/

section OriginBaseline

/-- The vacuum state `(0, 0)` is an equilibrium of `planarKpoField` for every choice of
parameters `(κ, Δ, K, p₀)`. -/
theorem planarKpoField_zero (κ Δ K p₀ : ℝ) : planarKpoField κ Δ K p₀ (0, 0) = (0, 0) := by
  simp

/-- Jacobian matrix `J₀` of the autonomous planar KPO vector field at the origin `(0, 0)`. -/
noncomputable def kpoOriginJacobian (κ Δ p₀ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => p₀ - κ / 2
    | 0, 1 => Δ
    | 1, 0 => -Δ
    | 1, 1 => -(p₀ + κ / 2)

/-- Defining formula for `kpoOriginJacobian`. -/
theorem kpoOriginJacobian_def (κ Δ p₀ : ℝ) :
    kpoOriginJacobian κ Δ p₀ = Matrix.of fun i j ↦ match i, j with
      | 0, 0 => p₀ - κ / 2
      | 0, 1 => Δ
      | 1, 0 => -Δ
      | 1, 1 => -(p₀ + κ / 2) := by
  unfold kpoOriginJacobian; rfl

/-- Entry `(0, 0)` of `kpoOriginJacobian`. -/
@[simp]
theorem kpoOriginJacobian_zero_zero (κ Δ p₀ : ℝ) :
    kpoOriginJacobian κ Δ p₀ 0 0 = p₀ - κ / 2 := by
  unfold kpoOriginJacobian; rfl

/-- Entry `(0, 1)` of `kpoOriginJacobian`. -/
@[simp]
theorem kpoOriginJacobian_zero_one (κ Δ p₀ : ℝ) :
    kpoOriginJacobian κ Δ p₀ 0 1 = Δ := by
  unfold kpoOriginJacobian; rfl

/-- Entry `(1, 0)` of `kpoOriginJacobian`. -/
@[simp]
theorem kpoOriginJacobian_one_zero (κ Δ p₀ : ℝ) :
    kpoOriginJacobian κ Δ p₀ 1 0 = -Δ := by
  unfold kpoOriginJacobian; rfl

/-- Entry `(1, 1)` of `kpoOriginJacobian`. -/
@[simp]
theorem kpoOriginJacobian_one_one (κ Δ p₀ : ℝ) :
    kpoOriginJacobian κ Δ p₀ 1 1 = -(p₀ + κ / 2) := by
  unfold kpoOriginJacobian; rfl

/-- Trace of the origin Jacobian `J₀` equals `-κ`. -/
@[simp]
theorem kpoOriginJacobian_trace (κ Δ p₀ : ℝ) :
    Matrix.trace (kpoOriginJacobian κ Δ p₀) = -κ := by
  rw [Matrix.trace_fin_two]
  simp only [kpoOriginJacobian_zero_zero, kpoOriginJacobian_one_one]
  ring

/-- Determinant of the origin Jacobian `J₀` equals `Δ ^ 2 + (κ / 2) ^ 2 - p₀ ^ 2`. -/
@[simp]
theorem kpoOriginJacobian_det (κ Δ p₀ : ℝ) :
    Matrix.det (kpoOriginJacobian κ Δ p₀) = Δ ^ 2 + (κ / 2) ^ 2 - p₀ ^ 2 := by
  rw [Matrix.det_fin_two]
  simp only [kpoOriginJacobian_zero_zero, kpoOriginJacobian_zero_one,
    kpoOriginJacobian_one_zero, kpoOriginJacobian_one_one]
  ring

/-- Continuous linear map on `ℝ × ℝ` induced by `kpoOriginJacobian κ Δ p₀`. -/
noncomputable def kpoOriginJacobianCLM (κ Δ p₀ : ℝ) : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  ODE.prodMatrixCLM (kpoOriginJacobian κ Δ p₀)

/-- Defining equation for `kpoOriginJacobianCLM`. -/
theorem kpoOriginJacobianCLM_def (κ Δ p₀ : ℝ) :
    kpoOriginJacobianCLM κ Δ p₀ = ODE.prodMatrixCLM (kpoOriginJacobian κ Δ p₀) := by
  unfold kpoOriginJacobianCLM; rfl

/-- Applied evaluation formula for `kpoOriginJacobianCLM`. -/
@[simp]
theorem kpoOriginJacobianCLM_apply (κ Δ p₀ : ℝ) (u : ℝ × ℝ) :
    kpoOriginJacobianCLM κ Δ p₀ u =
      ((p₀ - κ / 2) * u.1 + Δ * u.2, -Δ * u.1 - (p₀ + κ / 2) * u.2) := by
  rw [kpoOriginJacobianCLM_def, ODE.prodMatrixCLM_apply]
  simp only [kpoOriginJacobian_zero_zero, kpoOriginJacobian_zero_one,
    kpoOriginJacobian_one_zero, kpoOriginJacobian_one_one]
  ext <;> ring

/-- Jacobian matrix of `planarKpoField κ Δ K pVal` at an arbitrary point `u : ℝ × ℝ`. -/
noncomputable def kpoJacobianAt (κ Δ K pVal : ℝ) (u : ℝ × ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => pVal - κ / 2 + 2 * K * u.1 * u.2
    | 0, 1 => Δ + K * (u.1 ^ 2 + 3 * u.2 ^ 2)
    | 1, 0 => -Δ - K * (3 * u.1 ^ 2 + u.2 ^ 2)
    | 1, 1 => -(pVal + κ / 2) - 2 * K * u.1 * u.2

/-- Defining formula for `kpoJacobianAt`. -/
theorem kpoJacobianAt_def (κ Δ K pVal : ℝ) (u : ℝ × ℝ) :
    kpoJacobianAt κ Δ K pVal u = Matrix.of fun i j ↦ match i, j with
      | 0, 0 => pVal - κ / 2 + 2 * K * u.1 * u.2
      | 0, 1 => Δ + K * (u.1 ^ 2 + 3 * u.2 ^ 2)
      | 1, 0 => -Δ - K * (3 * u.1 ^ 2 + u.2 ^ 2)
      | 1, 1 => -(pVal + κ / 2) - 2 * K * u.1 * u.2 := by
  unfold kpoJacobianAt; rfl

/-- At `(0, 0)`, `kpoJacobianAt` reduces to `kpoOriginJacobian`. -/
@[simp]
theorem kpoJacobianAt_zero (κ Δ K p₀ : ℝ) :
    kpoJacobianAt κ Δ K p₀ (0, 0) = kpoOriginJacobian κ Δ p₀ := by
  rw [kpoJacobianAt_def, kpoOriginJacobian_def]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- Planar divergence (Jacobian trace) is identically `-κ` everywhere in phase space. -/
@[simp]
theorem kpoJacobianAt_trace (κ Δ K pVal : ℝ) (u : ℝ × ℝ) :
    Matrix.trace (kpoJacobianAt κ Δ K pVal u) = -κ := by
  rw [kpoJacobianAt_def, Matrix.trace_fin_two]
  dsimp
  ring

private lemma hasFDerivAt_planarKpoField_fst (κ Δ K pVal : ℝ) (u : ℝ × ℝ) :
    HasFDerivAt (fun v : ℝ × ℝ ↦
        (pVal - κ / 2) * v.1 + Δ * v.2 + K * v.2 * (v.1 ^ 2 + v.2 ^ 2))
      ((pVal - κ / 2 + 2 * K * u.1 * u.2) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (Δ + K * (u.1 ^ 2 + 3 * u.2 ^ 2)) • ContinuousLinearMap.snd ℝ ℝ ℝ) u := by
  have h1 : HasFDerivAt (fun v : ℝ × ℝ ↦ v.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) u :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt
  have h2 : HasFDerivAt (fun v : ℝ × ℝ ↦ v.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) u :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt
  have hlin1 := h1.const_mul (pVal - κ / 2)
  have hlin2 := h2.const_mul Δ
  have hsq : HasFDerivAt (fun v : ℝ × ℝ ↦ v.1 ^ 2 + v.2 ^ 2)
      ((2 * u.1) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (2 * u.2) • ContinuousLinearMap.snd ℝ ℝ ℝ) u := by
    have hp1 : HasFDerivAt (fun v : ℝ × ℝ ↦ v.1 ^ 2)
        ((2 * u.1) • ContinuousLinearMap.fst ℝ ℝ ℝ) u :=
      (h1.pow 2).congr_fderiv (ContinuousLinearMap.ext fun v ↦ by simp)
    have hp2 : HasFDerivAt (fun v : ℝ × ℝ ↦ v.2 ^ 2)
        ((2 * u.2) • ContinuousLinearMap.snd ℝ ℝ ℝ) u :=
      (h2.pow 2).congr_fderiv (ContinuousLinearMap.ext fun v ↦ by simp)
    exact hp1.add hp2
  have hcub := (h2.const_mul K).mul hsq
  have hsum := (hlin1.add hlin2).add hcub
  refine hsum.congr_fderiv ?_
  exact ContinuousLinearMap.ext fun v ↦ by simp; ring

private lemma hasFDerivAt_planarKpoField_snd (κ Δ K pVal : ℝ) (u : ℝ × ℝ) :
    HasFDerivAt (fun v : ℝ × ℝ ↦
        -(pVal + κ / 2) * v.2 - Δ * v.1 - K * v.1 * (v.1 ^ 2 + v.2 ^ 2))
      ((-Δ - K * (3 * u.1 ^ 2 + u.2 ^ 2)) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (-(pVal + κ / 2) - 2 * K * u.1 * u.2) • ContinuousLinearMap.snd ℝ ℝ ℝ) u := by
  have h1 : HasFDerivAt (fun v : ℝ × ℝ ↦ v.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) u :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt
  have h2 : HasFDerivAt (fun v : ℝ × ℝ ↦ v.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) u :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt
  have hlin1 := h2.const_mul (-(pVal + κ / 2))
  have hlin2 := h1.const_mul Δ
  have hsq : HasFDerivAt (fun v : ℝ × ℝ ↦ v.1 ^ 2 + v.2 ^ 2)
      ((2 * u.1) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (2 * u.2) • ContinuousLinearMap.snd ℝ ℝ ℝ) u := by
    have hp1 : HasFDerivAt (fun v : ℝ × ℝ ↦ v.1 ^ 2)
        ((2 * u.1) • ContinuousLinearMap.fst ℝ ℝ ℝ) u :=
      (h1.pow 2).congr_fderiv (ContinuousLinearMap.ext fun v ↦ by simp)
    have hp2 : HasFDerivAt (fun v : ℝ × ℝ ↦ v.2 ^ 2)
        ((2 * u.2) • ContinuousLinearMap.snd ℝ ℝ ℝ) u :=
      (h2.pow 2).congr_fderiv (ContinuousLinearMap.ext fun v ↦ by simp)
    exact hp1.add hp2
  have hcub := (h1.const_mul K).mul hsq
  have hdiff := (hlin1.sub hlin2).sub hcub
  refine hdiff.congr_fderiv ?_
  exact ContinuousLinearMap.ext fun v ↦ by simp; ring

/-- Fréchet derivative of `planarKpoField κ Δ K pVal` at an arbitrary phase-space point `u`. -/
theorem hasFDerivAt_planarKpoField (κ Δ K pVal : ℝ) (u : ℝ × ℝ) :
    HasFDerivAt (planarKpoField κ Δ K pVal)
      (ODE.prodMatrixCLM (kpoJacobianAt κ Δ K pVal u)) u := by
  rw [planarKpoField_def]
  have hprod := (hasFDerivAt_planarKpoField_fst κ Δ K pVal u).prodMk
    (hasFDerivAt_planarKpoField_snd κ Δ K pVal u)
  refine hprod.congr_fderiv ?_
  exact ContinuousLinearMap.ext fun v ↦ by
    rw [ODE.prodMatrixCLM_apply, kpoJacobianAt_def]
    ext <;> simp

/-- Fréchet derivative of `planarKpoField κ Δ K p₀` at the origin `(0, 0)` equals
`kpoOriginJacobianCLM κ Δ p₀`. -/
theorem hasFDerivAt_planarKpoField_zero (κ Δ K p₀ : ℝ) :
    HasFDerivAt (planarKpoField κ Δ K p₀) (kpoOriginJacobianCLM κ Δ p₀) (0, 0) := by
  simpa only [kpoJacobianAt_zero, kpoOriginJacobianCLM_def] using
    hasFDerivAt_planarKpoField κ Δ K p₀ (0, 0)

/-- Evaluation of `fderiv ℝ (planarKpoField κ Δ K p₀) (0, 0)`. -/
theorem fderiv_planarKpoField_zero (κ Δ K p₀ : ℝ) :
    fderiv ℝ (planarKpoField κ Δ K p₀) (0, 0) = kpoOriginJacobianCLM κ Δ p₀ :=
  (hasFDerivAt_planarKpoField_zero κ Δ K p₀).fderiv

/-- Explicit formula for the real characteristic polynomial of `kpoOriginJacobian`. -/
theorem kpoOriginJacobian_charpoly_eval (κ Δ p₀ lam : ℝ) :
    (kpoOriginJacobian κ Δ p₀).charpoly.eval lam =
      lam ^ 2 + κ * lam + (Δ ^ 2 + (κ / 2) ^ 2 - p₀ ^ 2) := by
  rw [Matrix.charpoly_fin_two]
  simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_mul, Polynomial.eval_C, kpoOriginJacobian_trace, kpoOriginJacobian_det]
  ring

/-- Complex characteristic polynomial root condition for `kpoOriginJacobian`. -/
theorem kpoOriginJacobian_complex_charpoly_eval (κ Δ p₀ : ℝ) (lam : ℂ) :
    ((kpoOriginJacobian κ Δ p₀).map Complex.ofReal).charpoly.eval lam = 0 ↔
      lam ^ 2 + (κ : ℂ) * lam + ((Δ ^ 2 + (κ / 2) ^ 2 - p₀ ^ 2 : ℝ) : ℂ) = 0 := by
  rw [ODE.isPlanarCharRoot_iff_charpoly, ODE.isPlanarCharRoot_iff]
  simp only [kpoOriginJacobian_zero_zero, kpoOriginJacobian_zero_one,
    kpoOriginJacobian_one_zero, kpoOriginJacobian_one_one]
  have h1 : (p₀ - κ / 2) + -(p₀ + κ / 2) = -κ := by ring
  have h2 : (p₀ - κ / 2) * -(p₀ + κ / 2) - Δ * -Δ = Δ ^ 2 + (κ / 2) ^ 2 - p₀ ^ 2 := by ring
  rw [h1, h2]
  simp only [Complex.ofReal_neg, neg_mul, sub_neg_eq_add]

/-- Completing-the-square equivalence for the complex characteristic quadratic of `J₀`. -/
theorem kpoOriginJacobian_charpoly_roots (κ Δ p₀ : ℝ) (lam : ℂ) :
    lam ^ 2 + (κ : ℂ) * lam + ((Δ ^ 2 + (κ / 2) ^ 2 - p₀ ^ 2 : ℝ) : ℂ) = 0 ↔
      (lam + (κ : ℂ) / 2) ^ 2 = ((p₀ ^ 2 - Δ ^ 2 : ℝ) : ℂ) := by
  have halg :
      lam ^ 2 + (κ : ℂ) * lam + ((Δ ^ 2 + (κ / 2) ^ 2 - p₀ ^ 2 : ℝ) : ℂ) =
        (lam + (κ : ℂ) / 2) ^ 2 - ((p₀ ^ 2 - Δ ^ 2 : ℝ) : ℂ) := by
    push_cast
    ring
  rw [halg, sub_eq_zero]

/-- Explicit real eigenvalues `λ_± = -κ/2 ± √(p₀^2 - Δ^2)` when `|Δ| ≤ |p₀|`. -/
theorem kpoOriginJacobian_charpoly_roots_real {κ Δ p₀ : ℝ} (hΔ : |Δ| ≤ |p₀|) (lam : ℝ) :
    lam ^ 2 + κ * lam + (Δ ^ 2 + (κ / 2) ^ 2 - p₀ ^ 2) = 0 ↔
      lam = -κ / 2 + Real.sqrt (p₀ ^ 2 - Δ ^ 2) ∨
        lam = -κ / 2 - Real.sqrt (p₀ ^ 2 - Δ ^ 2) := by
  have hsq_le : Δ ^ 2 ≤ p₀ ^ 2 := sq_le_sq.mpr hΔ
  have hs_sq : Real.sqrt (p₀ ^ 2 - Δ ^ 2) ^ 2 = p₀ ^ 2 - Δ ^ 2 :=
    Real.sq_sqrt (sub_nonneg.mpr hsq_le)
  have hfac :
      lam ^ 2 + κ * lam + (Δ ^ 2 + (κ / 2) ^ 2 - p₀ ^ 2) =
        (lam + κ / 2 - Real.sqrt (p₀ ^ 2 - Δ ^ 2)) *
          (lam + κ / 2 + Real.sqrt (p₀ ^ 2 - Δ ^ 2)) := by
    linear_combination hs_sq
  rw [hfac, mul_eq_zero, sub_eq_zero, add_eq_zero_iff_eq_neg]
  constructor
  · rintro (h | h)
    · left; linarith
    · right; linarith
  · rintro (h | h)
    · left; linarith
    · right; linarith

/-- Linearized parametric threshold `p_c = √(Δ^2 + (κ/2)^2)` for the origin instability. -/
noncomputable def kpoThreshold (κ Δ : ℝ) : ℝ :=
  Real.sqrt (Δ ^ 2 + (κ / 2) ^ 2)

/-- Defining equation for `kpoThreshold`. -/
theorem kpoThreshold_def (κ Δ : ℝ) :
    kpoThreshold κ Δ = Real.sqrt (Δ ^ 2 + (κ / 2) ^ 2) := by
  unfold kpoThreshold; rfl

/-- Nonnegativity of `kpoThreshold`. -/
theorem kpoThreshold_nonneg (κ Δ : ℝ) : 0 ≤ kpoThreshold κ Δ := by
  rw [kpoThreshold_def]
  exact Real.sqrt_nonneg _

/-- Square of `kpoThreshold`. -/
@[simp]
theorem kpoThreshold_sq (κ Δ : ℝ) : kpoThreshold κ Δ ^ 2 = Δ ^ 2 + (κ / 2) ^ 2 := by
  rw [kpoThreshold_def]
  exact Real.sq_sqrt (by positivity)

/-- On resonance (`Δ = 0`), `kpoThreshold κ 0 = |κ / 2|`. -/
theorem kpoThreshold_zero_detuning (κ : ℝ) : kpoThreshold κ 0 = |κ / 2| := by
  rw [kpoThreshold_def, zero_pow two_ne_zero, zero_add, Real.sqrt_sq_eq_abs]

/-- In the undamped limit (`κ = 0`), `kpoThreshold 0 Δ = |Δ|`. -/
theorem kpoThreshold_zero_dissipation (Δ : ℝ) : kpoThreshold 0 Δ = |Δ| := by
  rw [kpoThreshold_def, zero_div, zero_pow two_ne_zero, add_zero, Real.sqrt_sq_eq_abs]

/-- `|κ / 2| ≤ kpoThreshold κ Δ`. -/
theorem abs_half_le_kpoThreshold (κ Δ : ℝ) : |κ / 2| ≤ kpoThreshold κ Δ := by
  rw [kpoThreshold_def, ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (by linarith [sq_nonneg Δ])

/-- `|Δ| ≤ kpoThreshold κ Δ`. -/
theorem abs_detuning_le_kpoThreshold (κ Δ : ℝ) : |Δ| ≤ kpoThreshold κ Δ := by
  rw [kpoThreshold_def, ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (by linarith [sq_nonneg (κ / 2)])

/-- Sub-threshold pump implies positive determinant of `J₀`. -/
theorem kpoOriginJacobian_det_pos_of_lt_threshold {κ Δ p₀ : ℝ}
    (hp₀ : |p₀| < kpoThreshold κ Δ) :
    0 < (kpoOriginJacobian κ Δ p₀).det := by
  rw [kpoOriginJacobian_det]
  have hsq : p₀ ^ 2 < kpoThreshold κ Δ ^ 2 := by
    rw [← sq_abs p₀]
    exact pow_lt_pow_left₀ hp₀ (abs_nonneg p₀) two_ne_zero
  rw [kpoThreshold_sq] at hsq
  linarith

/-- Super-threshold pump implies negative determinant of `J₀`. -/
theorem kpoOriginJacobian_det_neg_of_gt_threshold {κ Δ p₀ : ℝ}
    (hp₀ : kpoThreshold κ Δ < |p₀|) :
    (kpoOriginJacobian κ Δ p₀).det < 0 := by
  rw [kpoOriginJacobian_det]
  have hsq : kpoThreshold κ Δ ^ 2 < p₀ ^ 2 := by
    rw [← sq_abs p₀]
    exact pow_lt_pow_left₀ hp₀ (kpoThreshold_nonneg κ Δ) two_ne_zero
  rw [kpoThreshold_sq] at hsq
  linarith

/-- At exact threshold `|p₀| = kpoThreshold κ Δ`, `det J₀ = 0`. -/
theorem kpoOriginJacobian_det_eq_zero_of_eq_threshold {κ Δ p₀ : ℝ}
    (hp₀ : |p₀| = kpoThreshold κ Δ) :
    (kpoOriginJacobian κ Δ p₀).det = 0 := by
  rw [kpoOriginJacobian_det]
  have hsq : p₀ ^ 2 = kpoThreshold κ Δ ^ 2 := by
    rw [← sq_abs p₀, hp₀]
  rw [kpoThreshold_sq] at hsq
  linarith

/-- Linear asymptotic stability at the origin below threshold (`0 < κ`, `0 ≤ p₀ < p_c`): every
complex characteristic root has strictly negative real part. -/
theorem origin_linear_stable_of_lt_threshold {κ Δ p₀ : ℝ}
    (hκ : 0 < κ) (hp₀_nn : 0 ≤ p₀) (hp₀ : p₀ < kpoThreshold κ Δ)
    (lam : ℂ) (hlam : lam ^ 2 + (κ : ℂ) * lam + ((Δ ^ 2 + (κ / 2) ^ 2 - p₀ ^ 2 : ℝ) : ℂ) = 0) :
    lam.re < 0 := by
  have hdet : 0 < Δ ^ 2 + (κ / 2) ^ 2 - p₀ ^ 2 := by
    simpa only [kpoOriginJacobian_det] using
      kpoOriginJacobian_det_pos_of_lt_threshold (by rwa [abs_of_nonneg hp₀_nn])
  exact (ODE.forall_re_neg_of_quadratic_iff κ (Δ ^ 2 + (κ / 2) ^ 2 - p₀ ^ 2)).mpr
    ⟨hκ, hdet⟩ lam hlam

/-- Sub-threshold complexified characteristic roots of `kpoOriginJacobian` have strictly negative
real parts. -/
theorem origin_charpoly_re_neg_of_lt_threshold {κ Δ p₀ : ℝ}
    (hκ : 0 < κ) (hp₀_nn : 0 ≤ p₀) (hp₀ : p₀ < kpoThreshold κ Δ) (lam : ℂ)
    (hlam : ((kpoOriginJacobian κ Δ p₀).map Complex.ofReal).charpoly.eval lam = 0) :
    lam.re < 0 :=
  origin_linear_stable_of_lt_threshold hκ hp₀_nn hp₀ lam
    ((kpoOriginJacobian_complex_charpoly_eval κ Δ p₀ lam).mp hlam)

/-- Full nonlinear local asymptotic stability (`ODE.IsLocallyAsymptoticallyStable`) of the origin
for `planarKpoField κ Δ K p₀` when `0 < κ` and `0 ≤ p₀ < kpoThreshold κ Δ`. -/
theorem origin_locallyAsymptoticallyStable_of_lt_threshold {κ Δ K p₀ : ℝ}
    (hκ : 0 < κ) (hp₀_nn : 0 ≤ p₀) (hp₀ : p₀ < kpoThreshold κ Δ) :
    ODE.IsLocallyAsymptoticallyStable (planarKpoField κ Δ K p₀) (0, 0) :=
  ODE.isLocallyAsymptoticallyStable_of_hasFDerivAt_hurwitz
    (planarKpoField_zero κ Δ K p₀) (hasFDerivAt_planarKpoField_zero κ Δ K p₀)
    (by simp [hκ]) (kpoOriginJacobian_det_pos_of_lt_threshold (by rwa [abs_of_nonneg hp₀_nn]))

private lemma linearIndependent_fin2_of_det_ne_zero {v₀ v₁ : ℝ × ℝ}
    (hdet : v₀.1 * v₁.2 - v₁.1 * v₀.2 ≠ 0) :
    LinearIndependent ℝ ![v₀, v₁] := by
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  have hg1 := congrArg Prod.fst hg
  have hg2 := congrArg Prod.snd hg
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Prod.fst_add,
    Prod.smul_fst, smul_eq_mul, Prod.fst_zero, Prod.snd_add, Prod.smul_snd, Prod.snd_zero]
    at hg1 hg2
  have h0 : g 0 = 0 := by
    have hmul : (v₀.1 * v₁.2 - v₁.1 * v₀.2) * g 0 = 0 := by
      linear_combination v₁.2 * hg1 - v₁.1 * hg2
    exact (mul_eq_zero.mp hmul).resolve_left hdet
  have h1 : g 1 = 0 := by
    have hmul : (v₀.1 * v₁.2 - v₁.1 * v₀.2) * g 1 = 0 := by
      linear_combination -v₀.2 * hg1 + v₀.1 * hg2
    exact (mul_eq_zero.mp hmul).resolve_left hdet
  fin_cases i <;> assumption

/-- Super-threshold hyperbolic saddle eigenstructure at the origin when `kpoThreshold κ Δ < p₀`
(valid both for `0 < κ` and for the undamped limit `κ = 0` where `kpoThreshold 0 Δ = |Δ|`):
the real eigenvalues `lamNeg = -κ/2 - √(p₀^2 - Δ^2)` and `lamPos = -κ/2 + √(p₀^2 - Δ^2)`
satisfy `lamNeg < 0 < lamPos`, carry explicit linearly independent eigenvectors `vNeg` and `vPos`,
and induce a diagonalizing continuous linear equivalence `e : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ)` conjugating
`fderiv ℝ (planarKpoField κ Δ K p₀) (0, 0)` to `(w₁, w₂) ↦ (lamNeg * w₁, lamPos * w₂)`. -/
theorem origin_saddle_of_gt_threshold {κ Δ K p₀ : ℝ} (hp₀ : kpoThreshold κ Δ < p₀) :
    let lamNeg : ℝ := -κ / 2 - Real.sqrt (p₀ ^ 2 - Δ ^ 2)
    let lamPos : ℝ := -κ / 2 + Real.sqrt (p₀ ^ 2 - Δ ^ 2)
    let vNeg : ℝ × ℝ := (-Δ, p₀ + Real.sqrt (p₀ ^ 2 - Δ ^ 2))
    let vPos : ℝ × ℝ := (p₀ + Real.sqrt (p₀ ^ 2 - Δ ^ 2), -Δ)
    lamNeg < 0 ∧ 0 < lamPos ∧
      kpoOriginJacobianCLM κ Δ p₀ vNeg = lamNeg • vNeg ∧
      kpoOriginJacobianCLM κ Δ p₀ vPos = lamPos • vPos ∧
      LinearIndependent ℝ ![vNeg, vPos] ∧
      ∃ e : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ),
        e (1, 0) = vNeg ∧ e (0, 1) = vPos ∧
        ∀ w : ℝ × ℝ,
          fderiv ℝ (planarKpoField κ Δ K p₀) (0, 0) (e w) = e (lamNeg * w.1, lamPos * w.2) := by
  intro lamNeg lamPos vNeg vPos
  have hp₀_pos : 0 < p₀ := (kpoThreshold_nonneg κ Δ).trans_lt hp₀
  have hsq_gt : Δ ^ 2 + (κ / 2) ^ 2 < p₀ ^ 2 := by
    have hlt := pow_lt_pow_left₀ hp₀ (kpoThreshold_nonneg κ Δ) two_ne_zero
    rwa [kpoThreshold_sq] at hlt
  have hκ_lt : (κ / 2) ^ 2 < p₀ ^ 2 - Δ ^ 2 := by linarith
  have hs_pos : 0 < Real.sqrt (p₀ ^ 2 - Δ ^ 2) :=
    Real.sqrt_pos.mpr (by linarith [sq_nonneg (κ / 2)])
  have hs_sq : Real.sqrt (p₀ ^ 2 - Δ ^ 2) ^ 2 = p₀ ^ 2 - Δ ^ 2 :=
    Real.sq_sqrt (by linarith [sq_nonneg (κ / 2)])
  have hhalf_lt : |κ / 2| < Real.sqrt (p₀ ^ 2 - Δ ^ 2) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) hκ_lt
  have hlam_neg : lamNeg < 0 := by
    dsimp [lamNeg]
    linarith [(abs_lt.mp hhalf_lt).1]
  have hlam_pos : 0 < lamPos := by
    dsimp [lamPos]
    linarith [(abs_lt.mp hhalf_lt).2]
  have hv_neg : kpoOriginJacobianCLM κ Δ p₀ vNeg = lamNeg • vNeg := by
    simp only [kpoOriginJacobianCLM_apply, vNeg, lamNeg, Prod.smul_mk, smul_eq_mul]
    ext <;> dsimp
    · ring
    · linear_combination hs_sq
  have hv_pos : kpoOriginJacobianCLM κ Δ p₀ vPos = lamPos • vPos := by
    simp only [kpoOriginJacobianCLM_apply, vPos, lamPos, Prod.smul_mk, smul_eq_mul]
    ext <;> dsimp
    · linear_combination -hs_sq
    · ring
  have hΔ_lt : |Δ| < p₀ := (abs_detuning_le_kpoThreshold κ Δ).trans_lt hp₀
  have hD_pos : 0 < (p₀ + Real.sqrt (p₀ ^ 2 - Δ ^ 2)) ^ 2 - Δ ^ 2 := by
    have hsum : |Δ| < p₀ + Real.sqrt (p₀ ^ 2 - Δ ^ 2) := by linarith
    have hsq := pow_lt_pow_left₀ hsum (abs_nonneg Δ) two_ne_zero
    rw [sq_abs] at hsq
    linarith
  have hv_det : vNeg.1 * vPos.2 - vPos.1 * vNeg.2 ≠ 0 := by
    dsimp [vNeg, vPos]
    nlinarith
  let D : ℝ := (p₀ + Real.sqrt (p₀ ^ 2 - Δ ^ 2)) ^ 2 - Δ ^ 2
  let P : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ match i, j with
    | 0, 0 => -Δ
    | 0, 1 => p₀ + Real.sqrt (p₀ ^ 2 - Δ ^ 2)
    | 1, 0 => p₀ + Real.sqrt (p₀ ^ 2 - Δ ^ 2)
    | 1, 1 => -Δ
  let Q : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ match i, j with
    | 0, 0 => Δ / D
    | 0, 1 => (p₀ + Real.sqrt (p₀ ^ 2 - Δ ^ 2)) / D
    | 1, 0 => (p₀ + Real.sqrt (p₀ ^ 2 - Δ ^ 2)) / D
    | 1, 1 => Δ / D
  let e : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) := ContinuousLinearEquiv.equivOfInverse
    (ODE.prodMatrixCLM P) (ODE.prodMatrixCLM Q)
    (fun w ↦ by
      simp only [ODE.prodMatrixCLM_apply, P, Q, Matrix.of_apply]
      ext <;> dsimp [D] <;> field_simp [hD_pos.ne'] <;> ring)
    (fun z ↦ by
      simp only [ODE.prodMatrixCLM_apply, P, Q, Matrix.of_apply]
      ext <;> dsimp [D] <;> field_simp [hD_pos.ne'] <;> ring)
  refine ⟨hlam_neg, hlam_pos, hv_neg, hv_pos, linearIndependent_fin2_of_det_ne_zero hv_det,
    e, ?_, ?_, fun w ↦ ?_⟩
  · simp [e, P, vNeg]
  · simp [e, P, vPos]
  · rw [fderiv_planarKpoField_zero]
    have hew : e w = w.1 • vNeg + w.2 • vPos := by
      ext <;> simp [e, P, vNeg, vPos, mul_comm]
    have hel : e (lamNeg * w.1, lamPos * w.2) = (lamNeg * w.1) • vNeg + (lamPos * w.2) • vPos := by
      ext <;> simp [e, P, vNeg, vPos] <;> ring
    rw [hew, map_add, map_smul, map_smul, hv_neg, hv_pos, hel, smul_smul, smul_smul]
    simp [mul_comm]

/-- Nonlinear Lyapunov instability at the origin whenever `kpoThreshold κ Δ < |p₀|`. -/
theorem origin_not_isLyapunovStable_of_gt_threshold {κ Δ K p₀ : ℝ}
    (hp₀ : kpoThreshold κ Δ < |p₀|) :
    ¬ ODE.IsLyapunovStable (planarKpoField κ Δ K p₀) (0, 0) :=
  ODE.not_isLyapunovStable_of_contDiffAt_det_neg
    (planarKpoField_zero κ Δ K p₀)
    ((contDiff_planarKpoField κ Δ K p₀).of_le le_top).contDiffAt
    (hasFDerivAt_planarKpoField_zero κ Δ K p₀)
    (kpoOriginJacobian_det_neg_of_gt_threshold hp₀)

/-- Undamped (`κ = 0`) hyperbolic saddle at the origin when `|Δ| < p₀`: gives `HasFDerivAt`,
the real saddle eigenvalues `± √(p₀^2 - Δ^2)`, linearly independent eigenvectors, diagonalizing
conjugation, and Lyapunov instability. -/
theorem origin_saddle_undamped {Δ K p₀ : ℝ} (hΔ : |Δ| < p₀) :
    let s : ℝ := Real.sqrt (p₀ ^ 2 - Δ ^ 2)
    let vNeg : ℝ × ℝ := (-Δ, p₀ + s)
    let vPos : ℝ × ℝ := (p₀ + s, -Δ)
    HasFDerivAt (planarKpoField 0 Δ K p₀) (kpoOriginJacobianCLM 0 Δ p₀) (0, 0) ∧
      -s < 0 ∧ 0 < s ∧
      kpoOriginJacobianCLM 0 Δ p₀ vNeg = (-s) • vNeg ∧
      kpoOriginJacobianCLM 0 Δ p₀ vPos = s • vPos ∧
      LinearIndependent ℝ ![vNeg, vPos] ∧
      (∃ e : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ),
        e (1, 0) = vNeg ∧ e (0, 1) = vPos ∧
        ∀ w : ℝ × ℝ,
          fderiv ℝ (planarKpoField 0 Δ K p₀) (0, 0) (e w) = e (-s * w.1, s * w.2)) ∧
      ¬ ODE.IsLyapunovStable (planarKpoField 0 Δ K p₀) (0, 0) := by
  have hp₀ : kpoThreshold 0 Δ < p₀ := by rwa [kpoThreshold_zero_dissipation]
  have hsad := origin_saddle_of_gt_threshold (κ := 0) (Δ := Δ) (K := K) (p₀ := p₀) hp₀
  have hinstab : ¬ ODE.IsLyapunovStable (planarKpoField 0 Δ K p₀) (0, 0) :=
    origin_not_isLyapunovStable_of_gt_threshold
      (hp₀.trans_le (le_abs_self p₀))
  simp only [zero_div, neg_zero, zero_sub, zero_add] at hsad
  exact ⟨hasFDerivAt_planarKpoField_zero 0 Δ K p₀, hsad.1, hsad.2.1, hsad.2.2.1, hsad.2.2.2.1,
    hsad.2.2.2.2.1, hsad.2.2.2.2.2, hinstab⟩

end OriginBaseline

/-! ### 3. Appendix A.1 Frozen-Time Resonant Nonzero Equilibria at `Δ = 0` -/

section FrozenResonantEquilibria

/-- Squared radius `r ^ 2 = √(pVal ^ 2 - (κ / 2) ^ 2) / K` of the frozen-time nonzero
equilibria on resonance (`Δ = 0`). -/
noncomputable def frozenResonantRadiusSq (κ K pVal : ℝ) : ℝ :=
  Real.sqrt (pVal ^ 2 - (κ / 2) ^ 2) / K

/-- Defining formula for `frozenResonantRadiusSq`. -/
theorem frozenResonantRadiusSq_def (κ K pVal : ℝ) :
    frozenResonantRadiusSq κ K pVal = Real.sqrt (pVal ^ 2 - (κ / 2) ^ 2) / K := by
  unfold frozenResonantRadiusSq; rfl

/-- Strict positivity of `frozenResonantRadiusSq` for `0 < K` and `|κ / 2| < pVal`. -/
theorem frozenResonantRadiusSq_pos {κ K pVal : ℝ} (hK : 0 < K) (hp : |κ / 2| < pVal) :
    0 < frozenResonantRadiusSq κ K pVal := by
  rw [frozenResonantRadiusSq_def]
  have hsq : (κ / 2) ^ 2 < pVal ^ 2 := by
    rw [← sq_abs (κ / 2)]
    exact pow_lt_pow_left₀ hp (abs_nonneg _) two_ne_zero
  exact div_pos (Real.sqrt_pos.mpr (sub_pos.mpr hsq)) hK

/-- Positive-`x` frozen-time resonant equilibrium branch (`x > 0`, `y ≤ 0`). -/
noncomputable def frozenResonantEqPos (κ K pVal : ℝ) : ℝ × ℝ :=
  (Real.sqrt (frozenResonantRadiusSq κ K pVal * (pVal + κ / 2) / (2 * pVal)),
    -Real.sqrt (frozenResonantRadiusSq κ K pVal * (pVal - κ / 2) / (2 * pVal)))

/-- Negative-`x` frozen-time resonant equilibrium branch (`x < 0`, `y ≥ 0`). -/
noncomputable def frozenResonantEqNeg (κ K pVal : ℝ) : ℝ × ℝ :=
  (-Real.sqrt (frozenResonantRadiusSq κ K pVal * (pVal + κ / 2) / (2 * pVal)),
    Real.sqrt (frozenResonantRadiusSq κ K pVal * (pVal - κ / 2) / (2 * pVal)))

/-- Defining formula for `frozenResonantEqPos`. -/
theorem frozenResonantEqPos_def (κ K pVal : ℝ) :
    frozenResonantEqPos κ K pVal =
      (Real.sqrt (frozenResonantRadiusSq κ K pVal * (pVal + κ / 2) / (2 * pVal)),
        -Real.sqrt (frozenResonantRadiusSq κ K pVal * (pVal - κ / 2) / (2 * pVal))) := by
  unfold frozenResonantEqPos; rfl

/-- Defining formula for `frozenResonantEqNeg`. -/
theorem frozenResonantEqNeg_def (κ K pVal : ℝ) :
    frozenResonantEqNeg κ K pVal =
      (-Real.sqrt (frozenResonantRadiusSq κ K pVal * (pVal + κ / 2) / (2 * pVal)),
        Real.sqrt (frozenResonantRadiusSq κ K pVal * (pVal - κ / 2) / (2 * pVal))) := by
  unfold frozenResonantEqNeg; rfl

/-- `frozenResonantEqNeg` is the negation of `frozenResonantEqPos`. -/
theorem frozenResonantEqNeg_eq_neg (κ K pVal : ℝ) :
    frozenResonantEqNeg κ K pVal = -frozenResonantEqPos κ K pVal := by
  ext <;> simp [frozenResonantEqPos_def, frozenResonantEqNeg_def]

private lemma abs_half_lt_of_nonneg {κ pVal : ℝ} (hκ : 0 ≤ κ) (hp : κ / 2 < pVal) :
    |κ / 2| < pVal :=
  abs_lt.mpr ⟨by linarith, hp⟩

/-- Strict sign `0 < x` for `frozenResonantEqPos`. -/
theorem frozenResonantEqPos_fst_pos {κ K pVal : ℝ}
    (hK : 0 < K) (hκ : 0 ≤ κ) (hp : κ / 2 < pVal) :
    0 < (frozenResonantEqPos κ K pVal).1 := by
  have hr := frozenResonantRadiusSq_pos hK (abs_half_lt_of_nonneg hκ hp)
  have h1 : 0 < pVal + κ / 2 := by linarith
  have h2 : 0 < 2 * pVal := by linarith
  rw [frozenResonantEqPos_def]
  exact Real.sqrt_pos.mpr (div_pos (mul_pos hr h1) h2)

/-- Strict sign `y < 0` for `frozenResonantEqPos` when `0 ≤ κ` and `κ / 2 < pVal`. -/
theorem frozenResonantEqPos_snd_neg {κ K pVal : ℝ}
    (hK : 0 < K) (hκ : 0 ≤ κ) (hp : κ / 2 < pVal) :
    (frozenResonantEqPos κ K pVal).2 < 0 := by
  have hr := frozenResonantRadiusSq_pos hK (abs_half_lt_of_nonneg hκ hp)
  have h1 : 0 < pVal - κ / 2 := sub_pos.mpr hp
  have h2 : 0 < 2 * pVal := by linarith
  rw [frozenResonantEqPos_def]
  exact neg_lt_zero.mpr (Real.sqrt_pos.mpr (div_pos (mul_pos hr h1) h2))

/-- `frozenResonantEqPos` is nonzero for `0 < K`, `0 ≤ κ`, and `κ / 2 < pVal`. -/
theorem frozenResonantEqPos_ne_zero {κ K pVal : ℝ}
    (hK : 0 < K) (hκ : 0 ≤ κ) (hp : κ / 2 < pVal) :
    frozenResonantEqPos κ K pVal ≠ (0, 0) :=
  fun h ↦ (frozenResonantEqPos_fst_pos hK hκ hp).ne' (congrArg Prod.fst h)

/-- `frozenResonantEqNeg` is nonzero for `0 < K`, `0 ≤ κ`, and `κ / 2 < pVal`. -/
theorem frozenResonantEqNeg_ne_zero {κ K pVal : ℝ}
    (hK : 0 < K) (hκ : 0 ≤ κ) (hp : κ / 2 < pVal) :
    frozenResonantEqNeg κ K pVal ≠ (0, 0) := by
  intro h
  have hpos : frozenResonantEqPos κ K pVal = (0, 0) := by
    rw [frozenResonantEqNeg_eq_neg] at h
    exact neg_eq_zero.mp h
  exact frozenResonantEqPos_ne_zero hK hκ hp hpos

/-- Exact squared-radius identity `x^2 + y^2 = frozenResonantRadiusSq κ K pVal` for
`frozenResonantEqPos`. -/
theorem frozenResonantEqPos_radiusSq {κ K pVal : ℝ}
    (hK : 0 < K) (hκ : 0 ≤ κ) (hp : κ / 2 < pVal) :
    (frozenResonantEqPos κ K pVal).1 ^ 2 + (frozenResonantEqPos κ K pVal).2 ^ 2 =
      frozenResonantRadiusSq κ K pVal := by
  have hr := frozenResonantRadiusSq_pos hK (abs_half_lt_of_nonneg hκ hp)
  have hp_pos : 0 < pVal := by linarith
  have h1 : 0 ≤ frozenResonantRadiusSq κ K pVal * (pVal + κ / 2) / (2 * pVal) := by
    have : 0 ≤ pVal + κ / 2 := by linarith
    positivity
  have h2 : 0 ≤ frozenResonantRadiusSq κ K pVal * (pVal - κ / 2) / (2 * pVal) := by
    have : 0 ≤ pVal - κ / 2 := by linarith
    positivity
  rw [frozenResonantEqPos_def]
  dsimp
  rw [neg_sq, Real.sq_sqrt h1, Real.sq_sqrt h2]
  field_simp [hp_pos.ne']
  ring

/-- Exact squared-radius identity `x^2 + y^2 = frozenResonantRadiusSq κ K pVal` for
`frozenResonantEqNeg`. -/
theorem frozenResonantEqNeg_radiusSq {κ K pVal : ℝ}
    (hK : 0 < K) (hκ : 0 ≤ κ) (hp : κ / 2 < pVal) :
    (frozenResonantEqNeg κ K pVal).1 ^ 2 + (frozenResonantEqNeg κ K pVal).2 ^ 2 =
      frozenResonantRadiusSq κ K pVal := by
  rw [frozenResonantEqNeg_eq_neg]
  simpa using frozenResonantEqPos_radiusSq hK hκ hp

/-- Quartic relation `K^2 * r^4 = pVal^2 - (κ/2)^2` for `frozenResonantEqPos`. -/
theorem frozenResonantEqPos_quartic {κ K pVal : ℝ}
    (hK : 0 < K) (hκ : 0 ≤ κ) (hp : κ / 2 < pVal) :
    K ^ 2 * ((frozenResonantEqPos κ K pVal).1 ^ 2 +
      (frozenResonantEqPos κ K pVal).2 ^ 2) ^ 2 = pVal ^ 2 - (κ / 2) ^ 2 := by
  rw [frozenResonantEqPos_radiusSq hK hκ hp, frozenResonantRadiusSq_def, div_pow,
    Real.sq_sqrt (by nlinarith)]
  field_simp [hK.ne']

/-- Quartic relation `K^2 * r^4 = pVal^2 - (κ/2)^2` for `frozenResonantEqNeg`. -/
theorem frozenResonantEqNeg_quartic {κ K pVal : ℝ}
    (hK : 0 < K) (hκ : 0 ≤ κ) (hp : κ / 2 < pVal) :
    K ^ 2 * ((frozenResonantEqNeg κ K pVal).1 ^ 2 +
      (frozenResonantEqNeg κ K pVal).2 ^ 2) ^ 2 = pVal ^ 2 - (κ / 2) ^ 2 := by
  rw [frozenResonantEqNeg_eq_neg]
  simpa using frozenResonantEqPos_quartic hK hκ hp

/-- Transverse-coordinate ratio `y = -((pVal - κ/2) / (K * r^2)) * x` for
`frozenResonantEqPos`. -/
theorem frozenResonantEqPos_snd_eq {κ K pVal : ℝ}
    (hK : 0 < K) (hκ : 0 ≤ κ) (hp : κ / 2 < pVal) :
    (frozenResonantEqPos κ K pVal).2 =
      -((pVal - κ / 2) / (K * ((frozenResonantEqPos κ K pVal).1 ^ 2 +
        (frozenResonantEqPos κ K pVal).2 ^ 2))) * (frozenResonantEqPos κ K pVal).1 := by
  rw [frozenResonantEqPos_radiusSq hK hκ hp]
  set r2 := frozenResonantRadiusSq κ K pVal
  have hr2 : 0 < r2 := frozenResonantRadiusSq_pos hK (abs_half_lt_of_nonneg hκ hp)
  have hKr2 : K * r2 = Real.sqrt (pVal ^ 2 - (κ / 2) ^ 2) := by
    dsimp [r2]
    rw [frozenResonantRadiusSq_def]
    field_simp [hK.ne']
  have hKr2_sq : (K * r2) ^ 2 = (pVal - κ / 2) * (pVal + κ / 2) := by
    rw [hKr2, Real.sq_sqrt (by nlinarith)]
    ring
  have hp_pos : 0 < pVal := by linarith
  have h_pos1 : 0 < pVal - κ / 2 := sub_pos.mpr hp
  have h_pos2 : 0 < pVal + κ / 2 := by linarith
  have hKr2_pos : 0 < K * r2 := mul_pos hK hr2
  have hsq_eq :
      (Real.sqrt (r2 * (pVal - κ / 2) / (2 * pVal))) ^ 2 =
        (((pVal - κ / 2) / (K * r2)) *
          Real.sqrt (r2 * (pVal + κ / 2) / (2 * pVal))) ^ 2 := by
    rw [Real.sq_sqrt (by positivity), mul_pow, Real.sq_sqrt (by positivity)]
    have hmul : (pVal - κ / 2) ^ 2 * (pVal + κ / 2) =
        (pVal - κ / 2) * ((K * r2) ^ 2) := by
      rw [hKr2_sq]
      ring
    field_simp [hp_pos.ne', hKr2_pos.ne']
    nlinarith
  have h_eq : Real.sqrt (r2 * (pVal - κ / 2) / (2 * pVal)) =
      ((pVal - κ / 2) / (K * r2)) * Real.sqrt (r2 * (pVal + κ / 2) / (2 * pVal)) :=
    (sq_eq_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp hsq_eq
  rw [frozenResonantEqPos_def]
  dsimp
  rw [neg_mul]
  exact congrArg Neg.neg h_eq

/-- Transverse-coordinate ratio `y = -((pVal - κ/2) / (K * r^2)) * x` for
`frozenResonantEqNeg`. -/
theorem frozenResonantEqNeg_snd_eq {κ K pVal : ℝ}
    (hK : 0 < K) (hκ : 0 ≤ κ) (hp : κ / 2 < pVal) :
    (frozenResonantEqNeg κ K pVal).2 =
      -((pVal - κ / 2) / (K * ((frozenResonantEqNeg κ K pVal).1 ^ 2 +
        (frozenResonantEqNeg κ K pVal).2 ^ 2))) * (frozenResonantEqNeg κ K pVal).1 := by
  have h := frozenResonantEqPos_snd_eq hK hκ hp
  rw [frozenResonantEqNeg_eq_neg]
  simp only [Prod.snd_neg, Prod.fst_neg, neg_sq]
  linarith

/-- Verification that `frozenResonantEqPos` is a fixed point of `planarKpoField κ 0 K pVal`
when `0 < K`, `0 ≤ κ`, and `κ / 2 < pVal`. -/
theorem planarKpoField_frozenResonantEqPos {κ K pVal : ℝ}
    (hK : 0 < K) (hκ : 0 ≤ κ) (hp : κ / 2 < pVal) :
    planarKpoField κ 0 K pVal (frozenResonantEqPos κ K pVal) = (0, 0) := by
  set u := frozenResonantEqPos κ K pVal
  have hr2 := frozenResonantEqPos_radiusSq hK hκ hp
  have hquart := frozenResonantEqPos_quartic hK hκ hp
  have hy' : u.2 = -((pVal - κ / 2) / (K * (u.1 ^ 2 + u.2 ^ 2))) * u.1 :=
    frozenResonantEqPos_snd_eq hK hκ hp
  have hKr2 : K * (u.1 ^ 2 + u.2 ^ 2) ≠ 0 :=
    (mul_pos hK (hr2 ▸ frozenResonantRadiusSq_pos hK (abs_half_lt_of_nonneg hκ hp))).ne'
  have hy_mul : K * (u.1 ^ 2 + u.2 ^ 2) * u.2 = -(pVal - κ / 2) * u.1 := by
    conv_lhs => rhs; rw [hy']
    rw [neg_mul, mul_neg, ← mul_assoc, mul_div_cancel₀ _ hKr2, neg_mul]
  rw [planarKpoField_apply]
  ext
  · simp only [zero_mul, add_zero]
    linear_combination hy_mul
  · simp only [zero_mul, sub_zero]
    have hmul : K * (u.1 ^ 2 + u.2 ^ 2) *
        (-(pVal + κ / 2) * u.2 - K * u.1 * (u.1 ^ 2 + u.2 ^ 2)) = 0 := by
      have h1 : K * (u.1 ^ 2 + u.2 ^ 2) * (-(pVal + κ / 2) * u.2) =
          -(pVal + κ / 2) * (K * (u.1 ^ 2 + u.2 ^ 2) * u.2) := by ring
      rw [mul_sub, h1, hy_mul]
      linear_combination -u.1 * hquart
    exact (mul_eq_zero.mp hmul).resolve_left hKr2

/-- Verification that `frozenResonantEqNeg` is a fixed point of `planarKpoField κ 0 K pVal`
when `0 < K`, `0 ≤ κ`, and `κ / 2 < pVal`. -/
theorem planarKpoField_frozenResonantEqNeg {κ K pVal : ℝ}
    (hK : 0 < K) (hκ : 0 ≤ κ) (hp : κ / 2 < pVal) :
    planarKpoField κ 0 K pVal (frozenResonantEqNeg κ K pVal) = (0, 0) := by
  rw [frozenResonantEqNeg_eq_neg, planarKpoField_neg,
    planarKpoField_frozenResonantEqPos hK hκ hp]
  ext <;> simp

/-- Completeness of the frozen-time resonant equilibrium classification: any nonzero equilibrium
`(x, y)` of `planarKpoField κ 0 K pVal` with `0 < K` and `κ / 2 < pVal` satisfies
`r^2 = √(pVal^2 - (κ/2)^2) / K`, `K^2 r^4 = pVal^2 - (κ/2)^2`, `y = -((pVal - κ/2)/(K r^2)) * x`,
and equals `frozenResonantEqPos` or `frozenResonantEqNeg`. -/
theorem frozenResonantEq_complete {κ K pVal : ℝ}
    (hK : 0 < K) (hp : κ / 2 < pVal) {u : ℝ × ℝ} (hu : u ≠ (0, 0))
    (heq : planarKpoField κ 0 K pVal u = (0, 0)) :
    u.1 ^ 2 + u.2 ^ 2 = frozenResonantRadiusSq κ K pVal ∧
      K ^ 2 * (u.1 ^ 2 + u.2 ^ 2) ^ 2 = pVal ^ 2 - (κ / 2) ^ 2 ∧
      u.2 = -((pVal - κ / 2) / (K * (u.1 ^ 2 + u.2 ^ 2))) * u.1 ∧
      (u = frozenResonantEqPos κ K pVal ∨ u = frozenResonantEqNeg κ K pVal) := by
  have heq1 : (pVal - κ / 2) * u.1 + K * u.2 * (u.1 ^ 2 + u.2 ^ 2) = 0 := by
    have h := congrArg Prod.fst heq
    simpa [planarKpoField_apply] using h
  have heq2 : -(pVal + κ / 2) * u.2 - K * u.1 * (u.1 ^ 2 + u.2 ^ 2) = 0 := by
    have h := congrArg Prod.snd heq
    simpa [planarKpoField_apply] using h
  set r2 : ℝ := u.1 ^ 2 + u.2 ^ 2
  have hr2_pos : 0 < r2 := by
    rcases not_and_or.mp (fun h ↦ hu (Prod.ext h.1 h.2)) with hx | hy
    · exact lt_of_lt_of_le (sq_pos_iff.mpr hx) (le_add_of_nonneg_right (sq_nonneg u.2))
    · exact lt_of_lt_of_le (sq_pos_iff.mpr hy) (le_add_of_nonneg_left (sq_nonneg u.1))
  have hKr2_pos : 0 < K * r2 := mul_pos hK hr2_pos
  have hx_ne : u.1 ≠ 0 := by
    intro hx0
    rw [hx0, mul_zero, zero_add] at heq1
    have hy0 : u.2 = 0 := (mul_eq_zero.mp (by linear_combination heq1)).resolve_left hKr2_pos.ne'
    exact hu (Prod.ext hx0 hy0)
  have hquart_mul : (K ^ 2 * r2 ^ 2 - (pVal ^ 2 - (κ / 2) ^ 2)) * u.1 = 0 := by
    linear_combination -(pVal + κ / 2) * heq1 - K * r2 * heq2
  have hquart : K ^ 2 * r2 ^ 2 = pVal ^ 2 - (κ / 2) ^ 2 :=
    sub_eq_zero.mp ((mul_eq_zero.mp hquart_mul).resolve_right hx_ne)
  have hr2_eq : r2 = frozenResonantRadiusSq κ K pVal := by
    rw [frozenResonantRadiusSq_def, ← hquart]
    have hprod : 0 ≤ K * r2 := hKr2_pos.le
    rw [show K ^ 2 * r2 ^ 2 = (K * r2) ^ 2 by ring, Real.sqrt_sq hprod]
    field_simp [hK.ne']
  have hy_eq : u.2 = -((pVal - κ / 2) / (K * r2)) * u.1 := by
    have hmul : K * r2 * u.2 = -(pVal - κ / 2) * u.1 := by linear_combination heq1
    field_simp [hKr2_pos.ne']
    linarith
  have hdiff_pos : 0 < pVal - κ / 2 := sub_pos.mpr hp
  have hsum_pos : 0 < pVal + κ / 2 := by
    have hprod_pos : 0 < (pVal - κ / 2) * (pVal + κ / 2) := by
      have : 0 < K ^ 2 * r2 ^ 2 := mul_pos (sq_pos_of_pos hK) (sq_pos_of_pos hr2_pos)
      linarith
    exact (mul_pos_iff_of_pos_left hdiff_pos).mp hprod_pos
  have hp_pos : 0 < pVal := by linarith
  have hx_sq : u.1 ^ 2 = r2 * (pVal + κ / 2) / (2 * pVal) := by
    have hsum_r2 : u.1 ^ 2 + u.2 ^ 2 = r2 := rfl
    have hy_sq : u.2 ^ 2 = (pVal - κ / 2) ^ 2 / (K ^ 2 * r2 ^ 2) * u.1 ^ 2 := by
      rw [hy_eq]
      field_simp [hKr2_pos.ne']
    rw [hquart] at hy_sq
    have hfac : pVal ^ 2 - (κ / 2) ^ 2 = (pVal - κ / 2) * (pVal + κ / 2) := by ring
    have h1 : (pVal - κ / 2) ^ 2 / ((pVal - κ / 2) * (pVal + κ / 2)) =
        (pVal - κ / 2) / (pVal + κ / 2) := by
      field_simp [hdiff_pos.ne', hsum_pos.ne']
    rw [hfac, h1] at hy_sq
    have hstep : 2 * pVal * u.1 ^ 2 = r2 * (pVal + κ / 2) := by
      have hmul : (pVal + κ / 2) * u.2 ^ 2 = (pVal - κ / 2) * u.1 ^ 2 := by
        rw [hy_sq, ← mul_assoc, mul_div_cancel₀ _ hsum_pos.ne']
      linear_combination (pVal + κ / 2) * hsum_r2 - hmul
    field_simp [hp_pos.ne']
    linarith
  have h_abs_x :
      |u.1| = Real.sqrt (frozenResonantRadiusSq κ K pVal * (pVal + κ / 2) / (2 * pVal)) := by
    rw [← hr2_eq, ← hx_sq, Real.sqrt_sq_eq_abs]
  have h_y_pos_branch :
      Real.sqrt (frozenResonantRadiusSq κ K pVal * (pVal - κ / 2) / (2 * pVal)) =
        ((pVal - κ / 2) / (K * r2)) *
          Real.sqrt (frozenResonantRadiusSq κ K pVal * (pVal + κ / 2) / (2 * pVal)) := by
    have hsq_eq :
        (Real.sqrt (frozenResonantRadiusSq κ K pVal * (pVal - κ / 2) / (2 * pVal))) ^ 2 =
          (((pVal - κ / 2) / (K * r2)) *
            Real.sqrt (frozenResonantRadiusSq κ K pVal * (pVal + κ / 2) / (2 * pVal))) ^ 2 := by
      rw [← hr2_eq, Real.sq_sqrt (by positivity), mul_pow, Real.sq_sqrt (by positivity)]
      field_simp [hp_pos.ne', hKr2_pos.ne']
      have : K ^ 2 * r2 ^ 2 = (pVal - κ / 2) * (pVal + κ / 2) := by linarith
      nlinarith
    exact (sq_eq_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp hsq_eq
  refine ⟨hr2_eq, hquart, hy_eq, ?_⟩
  rcases lt_or_gt_of_ne hx_ne with hx_lt | hx_gt
  · right
    have hx_eq :
        u.1 = -Real.sqrt (frozenResonantRadiusSq κ K pVal * (pVal + κ / 2) / (2 * pVal)) := by
      rw [← h_abs_x, abs_of_neg hx_lt, neg_neg]
    rw [frozenResonantEqNeg_def]
    ext
    · exact hx_eq
    · dsimp
      rw [hy_eq, hx_eq, h_y_pos_branch]
      ring
  · left
    have hx_eq :
        u.1 = Real.sqrt (frozenResonantRadiusSq κ K pVal * (pVal + κ / 2) / (2 * pVal)) := by
      rw [← h_abs_x, abs_of_pos hx_gt]
    rw [frozenResonantEqPos_def]
    ext
    · exact hx_eq
    · dsimp
      rw [hy_eq, hx_eq, h_y_pos_branch]
      ring

/-- Full equilibrium characterization on resonance (`Δ = 0`) above threshold (`0 < K`, `0 ≤ κ`,
`κ / 2 < pVal`): the equilibria are precisely `(0, 0)`, `frozenResonantEqPos κ K pVal`, and
`frozenResonantEqNeg κ K pVal`. -/
theorem planarKpoField_resonant_eq_zero_iff {κ K pVal : ℝ}
    (hK : 0 < K) (hκ : 0 ≤ κ) (hp : κ / 2 < pVal) (u : ℝ × ℝ) :
    planarKpoField κ 0 K pVal u = (0, 0) ↔
      u = (0, 0) ∨ u = frozenResonantEqPos κ K pVal ∨ u = frozenResonantEqNeg κ K pVal := by
  constructor
  · intro heq
    by_cases hu : u = (0, 0)
    · exact Or.inl hu
    · exact Or.inr (frozenResonantEq_complete hK hp hu heq).2.2.2
  · rintro (rfl | rfl | rfl)
    · exact planarKpoField_zero κ 0 K pVal
    · exact planarKpoField_frozenResonantEqPos hK hκ hp
    · exact planarKpoField_frozenResonantEqNeg hK hκ hp

/-- On resonance (`Δ = 0`) at or below threshold (`0 < K`, `0 ≤ pVal ≤ κ / 2`), `(0, 0)`
is the unique equilibrium of `planarKpoField κ 0 K pVal`. -/
theorem planarKpoField_resonant_unique_zero_of_le {κ K pVal : ℝ}
    (hK : 0 < K) (hp0 : 0 ≤ pVal) (hp : pVal ≤ κ / 2) (u : ℝ × ℝ) :
    planarKpoField κ 0 K pVal u = (0, 0) ↔ u = (0, 0) := by
  constructor
  · intro heq
    by_contra hu
    have heq1 : (pVal - κ / 2) * u.1 + K * u.2 * (u.1 ^ 2 + u.2 ^ 2) = 0 := by
      have h := congrArg Prod.fst heq
      simpa [planarKpoField_apply] using h
    have heq2 : -(pVal + κ / 2) * u.2 - K * u.1 * (u.1 ^ 2 + u.2 ^ 2) = 0 := by
      have h := congrArg Prod.snd heq
      simpa [planarKpoField_apply] using h
    set r2 : ℝ := u.1 ^ 2 + u.2 ^ 2
    have hr2_pos : 0 < r2 := by
      rcases not_and_or.mp (fun h ↦ hu (Prod.ext h.1 h.2)) with hx | hy
      · exact lt_of_lt_of_le (sq_pos_iff.mpr hx) (le_add_of_nonneg_right (sq_nonneg u.2))
      · exact lt_of_lt_of_le (sq_pos_iff.mpr hy) (le_add_of_nonneg_left (sq_nonneg u.1))
    have hx_ne : u.1 ≠ 0 := by
      intro hx0
      rw [hx0, mul_zero, zero_add] at heq1
      have hy0 : u.2 = 0 :=
        (mul_eq_zero.mp (by linear_combination heq1)).resolve_left (mul_pos hK hr2_pos).ne'
      exact hu (Prod.ext hx0 hy0)
    have hquart_mul : (K ^ 2 * r2 ^ 2 - (pVal ^ 2 - (κ / 2) ^ 2)) * u.1 = 0 := by
      linear_combination -(pVal + κ / 2) * heq1 - K * r2 * heq2
    have hquart : K ^ 2 * r2 ^ 2 = pVal ^ 2 - (κ / 2) ^ 2 :=
      sub_eq_zero.mp ((mul_eq_zero.mp hquart_mul).resolve_right hx_ne)
    have hpos : 0 < K ^ 2 * r2 ^ 2 := mul_pos (sq_pos_of_pos hK) (sq_pos_of_pos hr2_pos)
    have hle : pVal ^ 2 ≤ (κ / 2) ^ 2 := pow_le_pow_left₀ hp0 hp 2
    linarith
  · rintro rfl
    exact planarKpoField_zero κ 0 K pVal

end FrozenResonantEquilibria

end Papers.arxiv_2604_24042

end
