module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hao Wang, Chi-Wang Shu, Qi Tang,
   "LGNO: A Local-Global Neural Operator for Hyperbolic Conservation Laws",
   arXiv:2606.18221 (v1), https://arxiv.org/abs/2606.18221. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_18221.Defs
public import Papers.arxiv_2606_18221.ConservationLaw

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Integral.DivergenceTheorem.CompactSupport

/-!
# Compressible Euler Equations: Classical PDEs, Weak Solutions, and Soundness

Mathematical formalization of the 1D and 2D ideal-gas compressible Euler systems from Sections 4.4,
4.6, and 4.7 of Hao Wang, Chi-Wang Shu, and Qi Tang, *LGNO: A Local--Global Neural Operator for
Hyperbolic Conservation Laws* (`arXiv:2606.18221v2`), proved under standard Lean axioms:

1. **Conserved state vectors, sound speeds, flow speeds, and Mach numbers (§4.4, §4.6)**:
   `eulerConsVec1D`, `eulerConsVec2D`, `soundSpeed1D`, `soundSpeed2D`, `flowSpeed2D`,
   `machNumber1D`, and `machNumber2D`, with positivity on `IsPhysical` and square-root-free Mach
   threshold characterizations.
2. **Domain-parameterized classical 1D and 2D Euler PDEs (§4.4, §4.6–4.7, Appendix A)**:
   `unitInterval1D`, `unitSquare2D`, `IsClassicalEuler1D`, and `IsClassicalEuler2D` over arbitrary
   spatial domains $\Omega$, domain monotonicity, non-solution witnesses, and equivalences
   `isClassicalEuler1D_iff_conservationSolution` and `isClassicalEuler2D_iff_conservationSolution`
   on open $\Omega$.
3. **Distributional weak 1D and 2D Euler solutions and moving entropy-wave witnesses**:
   `IsWeakEuler1D` and `IsWeakEuler2D` over spatial domains $\Omega$, bridges to
   `NumericalAnalysis.FiniteVolume.IsWeakConservationSolution`, classical-to-weak soundness
   (`isWeakEuler1D_of_classical`, `isWeakEuler2D_of_classical`), and smooth non-constant moving
   physically admissible traveling entropy waves (`entropyWave1D`, `entropyWave2D`) on both
   bounded outflow domains (`unitInterval1D`, `unitSquare2D`) and whole space.

## Main declarations

- `Papers.arxiv_2606_18221.Euler`: `eulerConsVec1D`, `eulerConsVec2D`, `soundSpeed1D`,
  `soundSpeed2D`, `flowSpeed2D`, `machNumber1D`, `machNumber2D`, `unitInterval1D`, `unitSquare2D`,
  `IsClassicalEuler1D`, `IsClassicalEuler2D`, `eulerFluxFamily1D`, `eulerFluxFamily2D`,
  `isClassicalEuler1D_iff_conservationSolution`, `isClassicalEuler2D_iff_conservationSolution`,
  `IsWeakEuler1D`, `IsWeakEuler2D`, `isWeakEuler1D_iff_forall_isWeakConservationSolution`,
  `isWeakEuler2D_iff_forall_isWeakConservationSolution`, `isWeakEuler1D_of_classical`,
  `isWeakEuler2D_of_classical`, `entropyWave1D`, `isClassicalEuler1D_entropyWave1D`,
  `isWeakEuler1D_entropyWave1D`, `entropyWave2D`, `isClassicalEuler2D_entropyWave2D`,
  `isWeakEuler2D_entropyWave2D`, `entropyWave2D_nonconstant_on_unitSquare2D`.

## Source correspondence

- `secs/results.tex`: Section 4.4 (`\eqref{eq:euler1d_pde}`, lines
  253–270) and Sections 4.6–4.7 (`\eqref{eq:euler2d_system}`–`\eqref{eq:euler2d_pressure}`, lines
  413–440, 553–559).
- `secs/appendix.tex`: Appendix A (`\label{app:euler2d_shock_tests}`,
  lines 128–165).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_18221

namespace Euler

open Filter MeasureTheory NumericalAnalysis.FiniteVolume Set Topology

/-! ### 1. Conserved State Vectors, Flux Components, Sound Speeds, and Mach Numbers -/

/-- Conserved 3-vector $(\rho, \rho u, E)$ associated with a 1D primitive state `w`. -/
noncomputable def eulerConsVec1D (γ : ℝ) (w : EulerPrim1D) : Fin 3 → ℝ := (primToCons1D γ w).toVec
theorem eulerConsVec1D_def (γ : ℝ) (w : EulerPrim1D) :
    eulerConsVec1D γ w = (primToCons1D γ w).toVec := by rfl
@[simp, grind =] theorem eulerConsVec1D_zero (γ : ℝ) (w : EulerPrim1D) :
    eulerConsVec1D γ w 0 = w.rho := by rw [eulerConsVec1D_def]; simp
@[simp, grind =] theorem eulerConsVec1D_one (γ : ℝ) (w : EulerPrim1D) :
    eulerConsVec1D γ w 1 = w.rho * w.u := by rw [eulerConsVec1D_def]; simp
@[simp, grind =] theorem eulerConsVec1D_two (γ : ℝ) (w : EulerPrim1D) :
    eulerConsVec1D γ w 2 = totalEnergy1D γ w := by rw [eulerConsVec1D_def]; simp
@[grind =] theorem toVec_symm_eulerConsVec1D (γ : ℝ) (w : EulerPrim1D) :
    EulerCons1D.toVec.symm (eulerConsVec1D γ w) = primToCons1D γ w :=
  EulerCons1D.toVec.symm_apply_apply (primToCons1D γ w)

/-- Conserved 4-vector $(\rho, \rho u, \rho v, E)$ associated with a 2D primitive state `w`. -/
noncomputable def eulerConsVec2D (γ : ℝ) (w : EulerPrim2D) : Fin 4 → ℝ := (primToCons2D γ w).toVec
theorem eulerConsVec2D_def (γ : ℝ) (w : EulerPrim2D) :
    eulerConsVec2D γ w = (primToCons2D γ w).toVec := by rfl
@[simp, grind =] theorem eulerConsVec2D_zero (γ : ℝ) (w : EulerPrim2D) :
    eulerConsVec2D γ w 0 = w.rho := by rw [eulerConsVec2D_def]; simp
@[simp, grind =] theorem eulerConsVec2D_one (γ : ℝ) (w : EulerPrim2D) :
    eulerConsVec2D γ w 1 = w.rho * w.u := by rw [eulerConsVec2D_def]; simp
@[simp, grind =] theorem eulerConsVec2D_two (γ : ℝ) (w : EulerPrim2D) :
    eulerConsVec2D γ w 2 = w.rho * w.v := by rw [eulerConsVec2D_def]; simp
@[simp, grind =] theorem eulerConsVec2D_three (γ : ℝ) (w : EulerPrim2D) :
    eulerConsVec2D γ w 3 = totalEnergy2D γ w := by rw [eulerConsVec2D_def]; simp
@[grind =] theorem toVec_symm_eulerConsVec2D (γ : ℝ) (w : EulerPrim2D) :
    EulerCons2D.toVec.symm (eulerConsVec2D γ w) = primToCons2D γ w :=
  EulerCons2D.toVec.symm_apply_apply (primToCons2D γ w)

@[simp, grind =] theorem fluxF2D_zero (γ : ℝ) (U : EulerCons2D) :
    fluxF2D γ U 0 = U.mx := by rw [fluxF2D_def]; rfl
@[simp, grind =] theorem fluxF2D_one (γ : ℝ) (U : EulerCons2D) :
    fluxF2D γ U 1 = U.mx ^ 2 / U.rho + pressureFromCons2D γ U := by rw [fluxF2D_def]; rfl
@[simp, grind =] theorem fluxF2D_two (γ : ℝ) (U : EulerCons2D) :
    fluxF2D γ U 2 = U.mx * U.my / U.rho := by rw [fluxF2D_def]; rfl
@[simp, grind =] theorem fluxF2D_three (γ : ℝ) (U : EulerCons2D) :
    fluxF2D γ U 3 = (U.energy + pressureFromCons2D γ U) * (U.mx / U.rho) := by rw [fluxF2D_def]; rfl
@[simp, grind =] theorem fluxG2D_zero (γ : ℝ) (U : EulerCons2D) :
    fluxG2D γ U 0 = U.my := by rw [fluxG2D_def]; rfl
@[simp, grind =] theorem fluxG2D_one (γ : ℝ) (U : EulerCons2D) :
    fluxG2D γ U 1 = U.mx * U.my / U.rho := by rw [fluxG2D_def]; rfl
@[simp, grind =] theorem fluxG2D_two (γ : ℝ) (U : EulerCons2D) :
    fluxG2D γ U 2 = U.my ^ 2 / U.rho + pressureFromCons2D γ U := by rw [fluxG2D_def]; rfl
@[simp, grind =] theorem fluxG2D_three (γ : ℝ) (U : EulerCons2D) :
    fluxG2D γ U 3 = (U.energy + pressureFromCons2D γ U) * (U.my / U.rho) := by rw [fluxG2D_def]; rfl
@[simp, grind =] theorem fluxFPrim2D_zero (γ : ℝ) (w : EulerPrim2D) :
    fluxFPrim2D γ w 0 = w.rho * w.u := by rw [fluxFPrim2D_def]; rfl
@[simp, grind =] theorem fluxFPrim2D_one (γ : ℝ) (w : EulerPrim2D) :
    fluxFPrim2D γ w 1 = w.rho * w.u ^ 2 + w.p := by rw [fluxFPrim2D_def]; rfl
@[simp, grind =] theorem fluxFPrim2D_two (γ : ℝ) (w : EulerPrim2D) :
    fluxFPrim2D γ w 2 = w.rho * w.u * w.v := by rw [fluxFPrim2D_def]; rfl
@[simp, grind =] theorem fluxFPrim2D_three (γ : ℝ) (w : EulerPrim2D) :
    fluxFPrim2D γ w 3 = (totalEnergy2D γ w + w.p) * w.u := by rw [fluxFPrim2D_def]; rfl
@[simp, grind =] theorem fluxGPrim2D_zero (γ : ℝ) (w : EulerPrim2D) :
    fluxGPrim2D γ w 0 = w.rho * w.v := by rw [fluxGPrim2D_def]; rfl
@[simp, grind =] theorem fluxGPrim2D_one (γ : ℝ) (w : EulerPrim2D) :
    fluxGPrim2D γ w 1 = w.rho * w.u * w.v := by rw [fluxGPrim2D_def]; rfl
@[simp, grind =] theorem fluxGPrim2D_two (γ : ℝ) (w : EulerPrim2D) :
    fluxGPrim2D γ w 2 = w.rho * w.v ^ 2 + w.p := by rw [fluxGPrim2D_def]; rfl
@[simp, grind =] theorem fluxGPrim2D_three (γ : ℝ) (w : EulerPrim2D) :
    fluxGPrim2D γ w 3 = (totalEnergy2D γ w + w.p) * w.v := by rw [fluxGPrim2D_def]; rfl

/-- Ideal-gas acoustic sound speed $c = \sqrt{\gamma p / \rho}$ for a 1D primitive state. -/
noncomputable def soundSpeed1D (γ : ℝ) (w : EulerPrim1D) : ℝ := Real.sqrt (γ * w.p / w.rho)
theorem soundSpeed1D_def (γ : ℝ) (w : EulerPrim1D) :
    soundSpeed1D γ w = Real.sqrt (γ * w.p / w.rho) := by rfl
theorem soundSpeed1D_nonneg (γ : ℝ) (w : EulerPrim1D) : 0 ≤ soundSpeed1D γ w := Real.sqrt_nonneg _
theorem soundSpeed1D_pos {γ : ℝ} (hγ : 0 < γ) {w : EulerPrim1D} (hw : w.IsPhysical) :
    0 < soundSpeed1D γ w := by
  rcases (EulerPrim1D.isPhysical_iff w).mp hw with ⟨hρ, hp⟩
  exact Real.sqrt_pos.mpr (div_pos (mul_pos hγ hp) hρ)
theorem soundSpeed1D_sq {γ : ℝ} (hγ : 0 ≤ γ) {w : EulerPrim1D} (hw : w.IsPhysical) :
    soundSpeed1D γ w ^ 2 = γ * w.p / w.rho := by
  rcases (EulerPrim1D.isPhysical_iff w).mp hw with ⟨hρ, hp⟩
  exact Real.sq_sqrt (div_nonneg (mul_nonneg hγ hp.le) hρ.le)

/-- Ideal-gas acoustic sound speed $c = \sqrt{\gamma p / \rho}$ for a 2D primitive state. -/
noncomputable def soundSpeed2D (γ : ℝ) (w : EulerPrim2D) : ℝ := Real.sqrt (γ * w.p / w.rho)
theorem soundSpeed2D_def (γ : ℝ) (w : EulerPrim2D) :
    soundSpeed2D γ w = Real.sqrt (γ * w.p / w.rho) := by rfl
theorem soundSpeed2D_nonneg (γ : ℝ) (w : EulerPrim2D) : 0 ≤ soundSpeed2D γ w := Real.sqrt_nonneg _
theorem soundSpeed2D_pos {γ : ℝ} (hγ : 0 < γ) {w : EulerPrim2D} (hw : w.IsPhysical) :
    0 < soundSpeed2D γ w := by
  rcases (EulerPrim2D.isPhysical_iff w).mp hw with ⟨hρ, hp⟩
  exact Real.sqrt_pos.mpr (div_pos (mul_pos hγ hp) hρ)
theorem soundSpeed2D_sq {γ : ℝ} (hγ : 0 ≤ γ) {w : EulerPrim2D} (hw : w.IsPhysical) :
    soundSpeed2D γ w ^ 2 = γ * w.p / w.rho := by
  rcases (EulerPrim2D.isPhysical_iff w).mp hw with ⟨hρ, hp⟩
  exact Real.sq_sqrt (div_nonneg (mul_nonneg hγ hp.le) hρ.le)

/-- Two-dimensional Euclidean flow speed $|\mathbf{u}| = \sqrt{u^2 + v^2}$. -/
noncomputable def flowSpeed2D (w : EulerPrim2D) : ℝ := Real.sqrt (w.u ^ 2 + w.v ^ 2)
theorem flowSpeed2D_def (w : EulerPrim2D) : flowSpeed2D w = Real.sqrt (w.u ^ 2 + w.v ^ 2) := by rfl
theorem flowSpeed2D_nonneg (w : EulerPrim2D) : 0 ≤ flowSpeed2D w := Real.sqrt_nonneg _
theorem flowSpeed2D_sq (w : EulerPrim2D) : flowSpeed2D w ^ 2 = w.u ^ 2 + w.v ^ 2 :=
  Real.sq_sqrt (by positivity)
@[simp, grind =] theorem flowSpeed2D_zero_vel (ρ p : ℝ) : flowSpeed2D ⟨ρ, 0, 0, p⟩ = 0 := by
  simp [flowSpeed2D_def]
theorem flowSpeed2D_pos_iff (w : EulerPrim2D) :
    0 < flowSpeed2D w ↔ w.u ≠ 0 ∨ w.v ≠ 0 := by
  rw [flowSpeed2D_def, Real.sqrt_pos]
  refine ⟨fun h ↦ ?_, ?_⟩
  · by_contra h0; push Not at h0; simp [h0.1, h0.2] at h
  · rintro (hu | hv)
    · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hu) (sq_nonneg w.v)
    · exact add_pos_of_nonneg_of_pos (sq_nonneg w.u) (sq_pos_of_ne_zero hv)

/-- Local 1D Mach number $\mathrm{Ma} = |u| / c$ for a 1D primitive state. -/
noncomputable def machNumber1D (γ : ℝ) (w : EulerPrim1D) : ℝ := |w.u| / soundSpeed1D γ w
theorem machNumber1D_def (γ : ℝ) (w : EulerPrim1D) :
    machNumber1D γ w = |w.u| / soundSpeed1D γ w := by rfl
@[simp, grind =] theorem machNumber1D_zero_u (γ ρ p : ℝ) : machNumber1D γ ⟨ρ, 0, p⟩ = 0 := by
  simp [machNumber1D_def]
theorem machNumber1D_nonneg (γ : ℝ) (w : EulerPrim1D) : 0 ≤ machNumber1D γ w :=
  div_nonneg (abs_nonneg w.u) (soundSpeed1D_nonneg γ w)
theorem machNumber1D_pos {γ : ℝ} (hγ : 0 < γ) {w : EulerPrim1D} (hw : w.IsPhysical)
    (hu : w.u ≠ 0) : 0 < machNumber1D γ w :=
  div_pos (abs_pos.mpr hu) (soundSpeed1D_pos hγ hw)

/-- Square-root-free characterization of `machNumber1D γ w < mMax` on physical states. -/
theorem machNumber1D_lt_iff {γ mMax : ℝ} (hγ : 0 < γ) (hm : 0 ≤ mMax) {w : EulerPrim1D}
    (hw : w.IsPhysical) :
    machNumber1D γ w < mMax ↔ w.u ^ 2 < mMax ^ 2 * (γ * w.p / w.rho) := by
  rw [machNumber1D_def, div_lt_iff₀ (soundSpeed1D_pos hγ hw), soundSpeed1D_def]
  have hrhs : mMax * Real.sqrt (γ * w.p / w.rho) = Real.sqrt (mMax ^ 2 * (γ * w.p / w.rho)) := by
    rw [Real.sqrt_mul (sq_nonneg mMax), Real.sqrt_sq hm]
  rw [← Real.sqrt_sq_eq_abs w.u, hrhs, Real.sqrt_lt_sqrt_iff (sq_nonneg w.u)]

theorem machNumber1D_le_iff {γ mMax : ℝ} (hγ : 0 < γ) (hm : 0 ≤ mMax) {w : EulerPrim1D}
    (hw : w.IsPhysical) :
    machNumber1D γ w ≤ mMax ↔ w.u ^ 2 ≤ mMax ^ 2 * (γ * w.p / w.rho) := by
  rcases (EulerPrim1D.isPhysical_iff w).mp hw with ⟨hρ, hp⟩
  rw [machNumber1D_def, div_le_iff₀ (soundSpeed1D_pos hγ hw), soundSpeed1D_def]
  have hrhs : mMax * Real.sqrt (γ * w.p / w.rho) = Real.sqrt (mMax ^ 2 * (γ * w.p / w.rho)) := by
    rw [Real.sqrt_mul (sq_nonneg mMax), Real.sqrt_sq hm]
  rw [← Real.sqrt_sq_eq_abs w.u, hrhs, Real.sqrt_le_sqrt_iff (by positivity)]

/-- Local 2D Mach number $\mathrm{Ma} = \sqrt{u^2 + v^2} / c$ for a 2D primitive state. -/
noncomputable def machNumber2D (γ : ℝ) (w : EulerPrim2D) : ℝ := flowSpeed2D w / soundSpeed2D γ w
theorem machNumber2D_def (γ : ℝ) (w : EulerPrim2D) :
    machNumber2D γ w = flowSpeed2D w / soundSpeed2D γ w := by rfl
theorem machNumber2D_eq_sqrt_div (γ : ℝ) (w : EulerPrim2D) :
    machNumber2D γ w = Real.sqrt (w.u ^ 2 + w.v ^ 2) / soundSpeed2D γ w := by rfl
@[simp, grind =] theorem machNumber2D_zero_vel (γ ρ p : ℝ) : machNumber2D γ ⟨ρ, 0, 0, p⟩ = 0 := by
  simp [machNumber2D_def]
theorem machNumber2D_nonneg (γ : ℝ) (w : EulerPrim2D) : 0 ≤ machNumber2D γ w :=
  div_nonneg (flowSpeed2D_nonneg w) (soundSpeed2D_nonneg γ w)
theorem machNumber2D_pos {γ : ℝ} (hγ : 0 < γ) {w : EulerPrim2D} (hw : w.IsPhysical)
    (hvel : w.u ≠ 0 ∨ w.v ≠ 0) : 0 < machNumber2D γ w :=
  div_pos ((flowSpeed2D_pos_iff w).mpr hvel) (soundSpeed2D_pos hγ hw)

/-- Square-root-free characterization of `machNumber2D γ w < mMax` on physical states. -/
theorem machNumber2D_lt_iff {γ mMax : ℝ} (hγ : 0 < γ) (hm : 0 ≤ mMax) {w : EulerPrim2D}
    (hw : w.IsPhysical) :
    machNumber2D γ w < mMax ↔ w.u ^ 2 + w.v ^ 2 < mMax ^ 2 * (γ * w.p / w.rho) := by
  rw [machNumber2D_eq_sqrt_div, div_lt_iff₀ (soundSpeed2D_pos hγ hw), soundSpeed2D_def]
  have hrhs : mMax * Real.sqrt (γ * w.p / w.rho) = Real.sqrt (mMax ^ 2 * (γ * w.p / w.rho)) := by
    rw [Real.sqrt_mul (sq_nonneg mMax), Real.sqrt_sq hm]
  rw [hrhs, Real.sqrt_lt_sqrt_iff (by positivity)]

theorem machNumber2D_le_iff {γ mMax : ℝ} (hγ : 0 < γ) (hm : 0 ≤ mMax) {w : EulerPrim2D}
    (hw : w.IsPhysical) :
    machNumber2D γ w ≤ mMax ↔ w.u ^ 2 + w.v ^ 2 ≤ mMax ^ 2 * (γ * w.p / w.rho) := by
  rcases (EulerPrim2D.isPhysical_iff w).mp hw with ⟨hρ, hp⟩
  rw [machNumber2D_eq_sqrt_div, div_le_iff₀ (soundSpeed2D_pos hγ hw), soundSpeed2D_def]
  have hrhs : mMax * Real.sqrt (γ * w.p / w.rho) = Real.sqrt (mMax ^ 2 * (γ * w.p / w.rho)) := by
    rw [Real.sqrt_mul (sq_nonneg mMax), Real.sqrt_sq hm]
  rw [hrhs, Real.sqrt_le_sqrt_iff (by positivity)]

/-! ### 2. Classical 1D and 2D Euler PDEs on Spatial Domains $\Omega$ -/

/-- Bounded open 1D spatial domain $(0, 1) \subset \mathbb{R}$. -/
def unitInterval1D : Set ℝ := Set.Ioo 0 1
theorem unitInterval1D_def : unitInterval1D = Set.Ioo 0 1 := by rfl
theorem isOpen_unitInterval1D : IsOpen unitInterval1D := isOpen_Ioo
theorem nonempty_unitInterval1D : unitInterval1D.Nonempty := ⟨1 / 2, by norm_num [unitInterval1D]⟩

/-- Bounded open 2D outflow spatial domain $(0, 1)^2 \subset \mathbb{R}^2$ (Section 4.7,
Appendix A). -/
def unitSquare2D : Set (Fin 2 → ℝ) := Set.pi Set.univ fun _ ↦ Set.Ioo (0 : ℝ) 1
theorem unitSquare2D_def : unitSquare2D = Set.pi Set.univ fun _ ↦ Set.Ioo (0 : ℝ) 1 := by rfl
@[simp, grind =] theorem mem_unitSquare2D_iff {x : Fin 2 → ℝ} :
    x ∈ unitSquare2D ↔ (0 < x 0 ∧ x 0 < 1) ∧ (0 < x 1 ∧ x 1 < 1) := by
  simp [unitSquare2D_def, Fin.forall_fin_two]
theorem isOpen_unitSquare2D : IsOpen unitSquare2D := isOpen_set_pi finite_univ fun _ _ ↦ isOpen_Ioo
theorem nonempty_unitSquare2D : unitSquare2D.Nonempty :=
  ⟨fun _ ↦ 1 / 2, by simp [mem_unitSquare2D_iff]; norm_num⟩

/-- Classical solution predicate for the 1D compressible Euler system on
$(0, \infty) \times \Omega$ for spatial domain $\Omega \subseteq \mathbb{R}$. -/
def IsClassicalEuler1D (γ : ℝ) (Ω : Set ℝ) (W : ℝ → ℝ → EulerPrim1D) : Prop :=
  (∀ t > 0, ∀ x ∈ Ω, ∀ c, DifferentiableAt ℝ (fun τ ↦ eulerConsVec1D γ (W τ x) c) t) ∧
  (∀ t > 0, ∀ x ∈ Ω, ∀ c, DifferentiableAt ℝ (fun y ↦ fluxPrim1D γ (W t y) c) x) ∧
  ∀ t > 0, ∀ x ∈ Ω, ∀ c,
    deriv (fun τ ↦ eulerConsVec1D γ (W τ x) c) t + deriv (fun y ↦ fluxPrim1D γ (W t y) c) x = 0
theorem isClassicalEuler1D_def (γ : ℝ) (Ω : Set ℝ) (W : ℝ → ℝ → EulerPrim1D) :
    IsClassicalEuler1D γ Ω W =
      ((∀ t > 0, ∀ x ∈ Ω, ∀ c, DifferentiableAt ℝ (fun τ ↦ eulerConsVec1D γ (W τ x) c) t) ∧
      (∀ t > 0, ∀ x ∈ Ω, ∀ c, DifferentiableAt ℝ (fun y ↦ fluxPrim1D γ (W t y) c) x) ∧
      ∀ t > 0, ∀ x ∈ Ω, ∀ c, deriv (fun τ ↦ eulerConsVec1D γ (W τ x) c) t +
        deriv (fun y ↦ fluxPrim1D γ (W t y) c) x = 0) := by rfl
@[simp, grind =] theorem isClassicalEuler1D_iff {γ : ℝ} {Ω : Set ℝ} {W : ℝ → ℝ → EulerPrim1D} :
    IsClassicalEuler1D γ Ω W ↔
      (∀ t > 0, ∀ x ∈ Ω, ∀ c, DifferentiableAt ℝ (fun τ ↦ eulerConsVec1D γ (W τ x) c) t) ∧
      (∀ t > 0, ∀ x ∈ Ω, ∀ c, DifferentiableAt ℝ (fun y ↦ fluxPrim1D γ (W t y) c) x) ∧
      ∀ t > 0, ∀ x ∈ Ω, ∀ c, deriv (fun τ ↦ eulerConsVec1D γ (W τ x) c) t +
        deriv (fun y ↦ fluxPrim1D γ (W t y) c) x = 0 := by rfl
theorem IsClassicalEuler1D.mono {γ : ℝ} {Ω₁ Ω₂ : Set ℝ} (hΩ : Ω₁ ⊆ Ω₂) {W : ℝ → ℝ → EulerPrim1D}
    (hW : IsClassicalEuler1D γ Ω₂ W) : IsClassicalEuler1D γ Ω₁ W :=
  ⟨fun t ht x hx ↦ hW.1 t ht x (hΩ hx), fun t ht x hx ↦ hW.2.1 t ht x (hΩ hx),
    fun t ht x hx ↦ hW.2.2 t ht x (hΩ hx)⟩
theorem isClassicalEuler1D_const (γ : ℝ) (Ω : Set ℝ) (w : EulerPrim1D) :
    IsClassicalEuler1D γ Ω (fun _ _ ↦ w) :=
  ⟨fun _ _ _ _ _ ↦ differentiableAt_const _, fun _ _ _ _ _ ↦ differentiableAt_const _,
    fun _ _ _ _ _ ↦ by simp⟩
theorem not_isClassicalEuler1D_linear_rho (γ : ℝ) {Ω : Set ℝ} (hΩ : Ω.Nonempty) :
    ¬ IsClassicalEuler1D γ Ω (fun t _ ↦ ⟨1 + t, 0, 1⟩) := by
  rcases hΩ with ⟨x₀, hx₀⟩; intro h
  have hpde := (isClassicalEuler1D_iff.mp h).2.2 1 one_pos x₀ hx₀ 0
  have hdt : deriv (fun τ : ℝ ↦ 1 + τ) 1 = 1 := ((hasDerivAt_id (1 : ℝ)).const_add 1).deriv
  simp only [eulerConsVec1D_zero, fluxPrim1D_zero, mul_zero, deriv_const, add_zero] at hpde
  linarith

/-- Flux family `Fin 1 → (Fin 3 → ℝ) → (Fin 3 → ℝ)` of the 1D Euler system. -/
noncomputable def eulerFluxFamily1D (γ : ℝ) : Fin 1 → (Fin 3 → ℝ) → (Fin 3 → ℝ) :=
  fun _ v ↦ flux1D γ (EulerCons1D.toVec.symm v)
theorem eulerFluxFamily1D_def (γ : ℝ) (α : Fin 1) (v : Fin 3 → ℝ) :
    eulerFluxFamily1D γ α v = flux1D γ (EulerCons1D.toVec.symm v) := by rfl

private lemma hasFDerivAt_comp_fin1_proj {g : ℝ → ℝ} {x : Fin 1 → ℝ}
    (hg : DifferentiableAt ℝ g (x 0)) :
    HasFDerivAt (fun y : Fin 1 → ℝ ↦ g (y 0))
      (deriv g (x 0) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0) x :=
  hg.hasDerivAt.comp_hasFDerivAt x
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0).hasFDerivAt
private lemma differentiableAt_comp_fin1_proj_iff {g : ℝ → ℝ} {x : Fin 1 → ℝ} :
    DifferentiableAt ℝ (fun y : Fin 1 → ℝ ↦ g (y 0)) x ↔ DifferentiableAt ℝ g (x 0) := by
  refine ⟨fun h ↦ ?_, fun h ↦ (hasFDerivAt_comp_fin1_proj h).differentiableAt⟩
  have hconst : DifferentiableAt ℝ (fun r : ℝ ↦ (fun _ : Fin 1 ↦ r)) (x 0) :=
    differentiableAt_pi.mpr fun _ ↦ differentiableAt_id
  have hx : (fun _ : Fin 1 ↦ x 0) = x := by ext i; fin_cases i; rfl
  simpa [Function.comp_def] using DifferentiableAt.comp (x 0) (hx.symm ▸ h) hconst
private lemma fderiv_comp_fin1_proj {g : ℝ → ℝ} {x : Fin 1 → ℝ}
    (hg : DifferentiableAt ℝ g (x 0)) :
    fderiv ℝ (fun y : Fin 1 → ℝ ↦ g (y 0)) x (Pi.single 0 1) = deriv g (x 0) := by
  rw [(hasFDerivAt_comp_fin1_proj hg).fderiv]; simp

/-- Exact equivalence between `IsClassicalEuler1D` and `IsClassicalConservationSolution` on any
open spatial domain $\Omega \subseteq \mathbb{R}$ for physically admissible trajectories ($\gamma
\ne 1$). -/
theorem isClassicalEuler1D_iff_conservationSolution {γ : ℝ} (hγ : γ ≠ 1)
    {Ω : Set ℝ} (hΩ : IsOpen Ω)
    {W : ℝ → ℝ → EulerPrim1D} (hphys : ∀ t > 0, ∀ x ∈ Ω, (W t x).IsPhysical) :
    IsClassicalEuler1D γ Ω W ↔
      IsClassicalConservationSolution (eulerFluxFamily1D γ) {x : Fin 1 → ℝ | x 0 ∈ Ω}
        (fun x : Fin 1 → ℝ ↦ eulerConsVec1D γ (W 0 (x 0)))
        (fun (x : Fin 1 → ℝ) (t : ℝ) ↦ eulerConsVec1D γ (W t (x 0))) := by
  rw [isClassicalEuler1D_iff, isClassicalConservationSolution_iff]
  have hflux_ev : ∀ {t : ℝ}, t > 0 → ∀ (α : Fin 1) {x : Fin 1 → ℝ}, x 0 ∈ Ω →
      (fun y : Fin 1 → ℝ ↦ eulerFluxFamily1D γ α (eulerConsVec1D γ (W t (y 0)))) =ᶠ[𝓝 x]
        fun y : Fin 1 → ℝ ↦ fluxPrim1D γ (W t (y 0)) := fun {t} ht _ {x} hx ↦ by
    filter_upwards [(hΩ.preimage (continuous_apply 0)).mem_nhds hx] with y hy
    rw [eulerFluxFamily1D_def, toVec_symm_eulerConsVec1D,
      flux1D_primToCons1D hγ ((EulerPrim1D.isPhysical_iff _).mp (hphys _ ht (y 0) hy)).1.ne']
  constructor
  · rintro ⟨hUt, hFx, hpde⟩
    refine ⟨fun _ _ ↦ rfl,
      fun x hx t ht ↦ ⟨differentiableAt_pi.mpr fun c ↦ hUt t ht (x 0) hx c, ?_⟩,
      fun x hx t ht c ↦ ?_⟩
    · intro α; rw [(hflux_ev ht α hx).differentiableAt_iff]
      exact differentiableAt_pi.mpr fun c ↦
        (differentiableAt_comp_fin1_proj_iff (g := fun z ↦ fluxPrim1D γ (W t z) c) (x := x)).mpr
          (hFx t ht (x 0) hx c)
    · simp only [Fin.sum_univ_one]
      have hcev : (fun y : Fin 1 → ℝ ↦ eulerFluxFamily1D γ 0 (eulerConsVec1D γ (W t (y 0))) c)
          =ᶠ[𝓝 x] fun y : Fin 1 → ℝ ↦ fluxPrim1D γ (W t (y 0)) c :=
        (hflux_ev ht 0 hx).mono fun _ hy ↦ congrFun hy c
      rw [hcev.fderiv_eq,
        fderiv_comp_fin1_proj (g := fun z ↦ fluxPrim1D γ (W t z) c) (x := x) (hFx t ht (x 0) hx c)]
      exact hpde t ht (x 0) hx c
  · rintro ⟨_, hdiff, hpde⟩
    have hFx : ∀ t > 0, ∀ r ∈ Ω, ∀ c, DifferentiableAt ℝ (fun y ↦ fluxPrim1D γ (W t y) c) r := by
      intro t ht r hr c
      have hd := (hdiff (fun _ ↦ r) hr t ht).2 0
      rw [(hflux_ev ht 0 (x := fun _ ↦ r) hr).differentiableAt_iff] at hd
      exact (differentiableAt_comp_fin1_proj_iff (g := fun z ↦ fluxPrim1D γ (W t z) c)
        (x := fun _ ↦ r)).mp (differentiableAt_pi.mp hd c)
    refine ⟨fun t ht r hr c ↦ differentiableAt_pi.mp (hdiff (fun _ ↦ r) hr t ht).1 c, hFx, ?_⟩
    intro t ht r hr c
    have hp := hpde (fun _ ↦ r) hr t ht c
    simp only [Fin.sum_univ_one] at hp
    have hcev : (fun y : Fin 1 → ℝ ↦ eulerFluxFamily1D γ 0 (eulerConsVec1D γ (W t (y 0))) c)
        =ᶠ[𝓝 (fun _ : Fin 1 ↦ r)] fun y : Fin 1 → ℝ ↦ fluxPrim1D γ (W t (y 0)) c :=
      (hflux_ev ht 0 (x := fun _ ↦ r) hr).mono fun _ hy ↦ congrFun hy c
    rwa [hcev.fderiv_eq, fderiv_comp_fin1_proj (g := fun z ↦ fluxPrim1D γ (W t z) c)
      (x := fun _ ↦ r) (hFx t ht r hr c)] at hp

/-- Classical solution predicate for the 2D compressible Euler system on
$(0, \infty) \times \Omega$ for spatial domain $\Omega \subseteq \mathbb{R}^2$. -/
def IsClassicalEuler2D (γ : ℝ) (Ω : Set (Fin 2 → ℝ))
    (W : ℝ → (Fin 2 → ℝ) → EulerPrim2D) : Prop :=
  (∀ t > 0, ∀ x ∈ Ω, ∀ c, DifferentiableAt ℝ (fun τ ↦ eulerConsVec2D γ (W τ x) c) t) ∧
  (∀ t > 0, ∀ x ∈ Ω, ∀ c, DifferentiableAt ℝ (fun y ↦ fluxFPrim2D γ (W t y) c) x) ∧
  (∀ t > 0, ∀ x ∈ Ω, ∀ c, DifferentiableAt ℝ (fun y ↦ fluxGPrim2D γ (W t y) c) x) ∧
  ∀ t > 0, ∀ x ∈ Ω, ∀ c, deriv (fun τ ↦ eulerConsVec2D γ (W τ x) c) t +
    fderiv ℝ (fun y ↦ fluxFPrim2D γ (W t y) c) x (Pi.single 0 1) +
    fderiv ℝ (fun y ↦ fluxGPrim2D γ (W t y) c) x (Pi.single 1 1) = 0

theorem isClassicalEuler2D_def (γ : ℝ) (Ω : Set (Fin 2 → ℝ))
    (W : ℝ → (Fin 2 → ℝ) → EulerPrim2D) :
    IsClassicalEuler2D γ Ω W =
      ((∀ t > 0, ∀ x ∈ Ω, ∀ c, DifferentiableAt ℝ (fun τ ↦ eulerConsVec2D γ (W τ x) c) t) ∧
      (∀ t > 0, ∀ x ∈ Ω, ∀ c, DifferentiableAt ℝ (fun y ↦ fluxFPrim2D γ (W t y) c) x) ∧
      (∀ t > 0, ∀ x ∈ Ω, ∀ c, DifferentiableAt ℝ (fun y ↦ fluxGPrim2D γ (W t y) c) x) ∧
      ∀ t > 0, ∀ x ∈ Ω, ∀ c, deriv (fun τ ↦ eulerConsVec2D γ (W τ x) c) t +
        fderiv ℝ (fun y ↦ fluxFPrim2D γ (W t y) c) x (Pi.single 0 1) +
        fderiv ℝ (fun y ↦ fluxGPrim2D γ (W t y) c) x (Pi.single 1 1) = 0) := by rfl
@[simp, grind =] theorem isClassicalEuler2D_iff {γ : ℝ} {Ω : Set (Fin 2 → ℝ)}
    {W : ℝ → (Fin 2 → ℝ) → EulerPrim2D} :
    IsClassicalEuler2D γ Ω W ↔
      (∀ t > 0, ∀ x ∈ Ω, ∀ c, DifferentiableAt ℝ (fun τ ↦ eulerConsVec2D γ (W τ x) c) t) ∧
      (∀ t > 0, ∀ x ∈ Ω, ∀ c, DifferentiableAt ℝ (fun y ↦ fluxFPrim2D γ (W t y) c) x) ∧
      (∀ t > 0, ∀ x ∈ Ω, ∀ c, DifferentiableAt ℝ (fun y ↦ fluxGPrim2D γ (W t y) c) x) ∧
      ∀ t > 0, ∀ x ∈ Ω, ∀ c, deriv (fun τ ↦ eulerConsVec2D γ (W τ x) c) t +
        fderiv ℝ (fun y ↦ fluxFPrim2D γ (W t y) c) x (Pi.single 0 1) +
        fderiv ℝ (fun y ↦ fluxGPrim2D γ (W t y) c) x (Pi.single 1 1) = 0 := by rfl
theorem IsClassicalEuler2D.mono {γ : ℝ} {Ω₁ Ω₂ : Set (Fin 2 → ℝ)} (hΩ : Ω₁ ⊆ Ω₂)
    {W : ℝ → (Fin 2 → ℝ) → EulerPrim2D} (hW : IsClassicalEuler2D γ Ω₂ W) :
    IsClassicalEuler2D γ Ω₁ W :=
  ⟨fun t ht x hx ↦ hW.1 t ht x (hΩ hx), fun t ht x hx ↦ hW.2.1 t ht x (hΩ hx),
    fun t ht x hx ↦ hW.2.2.1 t ht x (hΩ hx), fun t ht x hx ↦ hW.2.2.2 t ht x (hΩ hx)⟩
theorem isClassicalEuler2D_const (γ : ℝ) (Ω : Set (Fin 2 → ℝ)) (w : EulerPrim2D) :
    IsClassicalEuler2D γ Ω (fun _ _ ↦ w) :=
  ⟨fun _ _ _ _ _ ↦ differentiableAt_const _, fun _ _ _ _ _ ↦ differentiableAt_const _,
    fun _ _ _ _ _ ↦ differentiableAt_const _, fun _ _ _ _ _ ↦ by simp⟩
theorem not_isClassicalEuler2D_linear_rho (γ : ℝ) {Ω : Set (Fin 2 → ℝ)} (hΩ : Ω.Nonempty) :
    ¬ IsClassicalEuler2D γ Ω (fun t _ ↦ ⟨1 + t, 0, 0, 1⟩) := by
  rcases hΩ with ⟨x₀, hx₀⟩; intro h
  have hpde := (isClassicalEuler2D_iff.mp h).2.2.2 1 one_pos x₀ hx₀ 0
  have hdt : deriv (fun τ : ℝ ↦ 1 + τ) 1 = 1 := ((hasDerivAt_id (1 : ℝ)).const_add 1).deriv
  simp only [eulerConsVec2D_zero, fluxFPrim2D_zero, fluxGPrim2D_zero, mul_zero,
    fderiv_const_apply, zero_apply, add_zero] at hpde; linarith

/-- Directional flux family `Fin 2 → (Fin 4 → ℝ) → (Fin 4 → ℝ)` of the 2D Euler system. -/
noncomputable def eulerFluxFamily2D (γ : ℝ) : Fin 2 → (Fin 4 → ℝ) → (Fin 4 → ℝ)
  | 0, v => fluxF2D γ (EulerCons2D.toVec.symm v)
  | 1, v => fluxG2D γ (EulerCons2D.toVec.symm v)
@[simp, grind =] theorem eulerFluxFamily2D_zero (γ : ℝ) (v : Fin 4 → ℝ) :
    eulerFluxFamily2D γ 0 v = fluxF2D γ (EulerCons2D.toVec.symm v) := by rfl
@[simp, grind =] theorem eulerFluxFamily2D_one (γ : ℝ) (v : Fin 4 → ℝ) :
    eulerFluxFamily2D γ 1 v = fluxG2D γ (EulerCons2D.toVec.symm v) := by rfl

/-- Exact equivalence between `IsClassicalEuler2D` and `IsClassicalConservationSolution` on any
open spatial domain $\Omega \subseteq \mathbb{R}^2$ for physically admissible trajectories
($\gamma \ne 1$). -/
theorem isClassicalEuler2D_iff_conservationSolution {γ : ℝ} (hγ : γ ≠ 1)
    {Ω : Set (Fin 2 → ℝ)} (hΩ : IsOpen Ω)
    {W : ℝ → (Fin 2 → ℝ) → EulerPrim2D} (hphys : ∀ t > 0, ∀ x ∈ Ω, (W t x).IsPhysical) :
    IsClassicalEuler2D γ Ω W ↔
      IsClassicalConservationSolution (eulerFluxFamily2D γ) Ω
        (fun x : Fin 2 → ℝ ↦ eulerConsVec2D γ (W 0 x))
        (fun (x : Fin 2 → ℝ) (t : ℝ) ↦ eulerConsVec2D γ (W t x)) := by
  rw [isClassicalEuler2D_iff, isClassicalConservationSolution_iff]
  have hF_ev : ∀ {t : ℝ}, t > 0 → ∀ {x : Fin 2 → ℝ}, x ∈ Ω →
      (fun y : Fin 2 → ℝ ↦ eulerFluxFamily2D γ 0 (eulerConsVec2D γ (W t y))) =ᶠ[𝓝 x]
        fun y : Fin 2 → ℝ ↦ fluxFPrim2D γ (W t y) := fun {t} ht {x} hx ↦ by
    filter_upwards [hΩ.mem_nhds hx] with y hy
    rw [eulerFluxFamily2D_zero, toVec_symm_eulerConsVec2D,
      fluxF2D_primToCons2D hγ ((EulerPrim2D.isPhysical_iff _).mp (hphys _ ht y hy)).1.ne']
  have hG_ev : ∀ {t : ℝ}, t > 0 → ∀ {x : Fin 2 → ℝ}, x ∈ Ω →
      (fun y : Fin 2 → ℝ ↦ eulerFluxFamily2D γ 1 (eulerConsVec2D γ (W t y))) =ᶠ[𝓝 x]
        fun y : Fin 2 → ℝ ↦ fluxGPrim2D γ (W t y) := fun {t} ht {x} hx ↦ by
    filter_upwards [hΩ.mem_nhds hx] with y hy
    rw [eulerFluxFamily2D_one, toVec_symm_eulerConsVec2D,
      fluxG2D_primToCons2D hγ ((EulerPrim2D.isPhysical_iff _).mp (hphys _ ht y hy)).1.ne']
  constructor
  · rintro ⟨hUt, hFx, hGy, hpde⟩
    refine ⟨fun _ _ ↦ rfl, fun x hx t ht ↦ ⟨differentiableAt_pi.mpr fun c ↦ hUt t ht x hx c, ?_⟩,
      fun x hx t ht c ↦ ?_⟩
    · intro α; rcases Fin.exists_fin_two.mp ⟨α, rfl⟩ with rfl | rfl
      · rw [(hF_ev ht hx).differentiableAt_iff]
        exact differentiableAt_pi.mpr fun c ↦ hFx t ht x hx c
      · rw [(hG_ev ht hx).differentiableAt_iff]
        exact differentiableAt_pi.mpr fun c ↦ hGy t ht x hx c
    · simp only [Fin.sum_univ_two]
      have hFc : (fun y ↦ eulerFluxFamily2D γ 0 (eulerConsVec2D γ (W t y)) c) =ᶠ[𝓝 x]
          fun y ↦ fluxFPrim2D γ (W t y) c := (hF_ev ht hx).mono fun _ hy ↦ congrFun hy c
      have hGc : (fun y ↦ eulerFluxFamily2D γ 1 (eulerConsVec2D γ (W t y)) c) =ᶠ[𝓝 x]
          fun y ↦ fluxGPrim2D γ (W t y) c := (hG_ev ht hx).mono fun _ hy ↦ congrFun hy c
      rw [hFc.fderiv_eq, hGc.fderiv_eq, ← add_assoc]; exact hpde t ht x hx c
  · rintro ⟨_, hdiff, hpde⟩
    refine ⟨fun t ht x hx c ↦ differentiableAt_pi.mp (hdiff x hx t ht).1 c,
      fun t ht x hx c ↦ ?_, fun t ht x hx c ↦ ?_, fun t ht x hx c ↦ ?_⟩
    · have hd := (hdiff x hx t ht).2 0
      rw [(hF_ev ht hx).differentiableAt_iff] at hd; exact differentiableAt_pi.mp hd c
    · have hd := (hdiff x hx t ht).2 1
      rw [(hG_ev ht hx).differentiableAt_iff] at hd; exact differentiableAt_pi.mp hd c
    · have hp := hpde x hx t ht c; simp only [Fin.sum_univ_two] at hp
      have hFc : (fun y ↦ eulerFluxFamily2D γ 0 (eulerConsVec2D γ (W t y)) c) =ᶠ[𝓝 x]
          fun y ↦ fluxFPrim2D γ (W t y) c := (hF_ev ht hx).mono fun _ hy ↦ congrFun hy c
      have hGc : (fun y ↦ eulerFluxFamily2D γ 1 (eulerConsVec2D γ (W t y)) c) =ᶠ[𝓝 x]
          fun y ↦ fluxGPrim2D γ (W t y) c := (hG_ev ht hx).mono fun _ hy ↦ congrFun hy c
      rwa [hFc.fderiv_eq, hGc.fderiv_eq, ← add_assoc] at hp

/-! ### 3. Distributional Weak Solutions and Classical-to-Weak Soundness on $\Omega$ -/

/-- Distributional weak solution predicate for the 1D compressible Euler equations on
$(0, \infty) \times \Omega$ with initial primitive profile `W₀`, tested against $C_c^1$ functions
spatially supported inside $\Omega$. -/
def IsWeakEuler1D (γ : ℝ) (Ω : Set ℝ) (W₀ : ℝ → EulerPrim1D) (W : ℝ → ℝ → EulerPrim1D) : Prop :=
  ∀ (c : Fin 3) (φ : ℝ → (Fin 1 → ℝ) → ℝ),
    ContDiff ℝ 1 (Function.uncurry φ) → HasCompactSupport (Function.uncurry φ) →
    tsupport (Function.uncurry φ) ⊆ Set.univ ×ˢ {x : Fin 1 → ℝ | x 0 ∈ Ω} →
    (∫ x : Fin 1 → ℝ, eulerConsVec1D γ (W₀ (x 0)) c * φ 0 x) +
      ∫ t in Set.Ioi (0 : ℝ), ∫ x : Fin 1 → ℝ,
        (eulerConsVec1D γ (W t (x 0)) c * deriv (fun τ ↦ φ τ x) t +
          fluxPrim1D γ (W t (x 0)) c * fderiv ℝ (φ t) x (Pi.single 0 1)) = 0
theorem isWeakEuler1D_def (γ : ℝ) (Ω : Set ℝ) (W₀ : ℝ → EulerPrim1D) (W : ℝ → ℝ → EulerPrim1D) :
    IsWeakEuler1D γ Ω W₀ W = ∀ (c : Fin 3) (φ : ℝ → (Fin 1 → ℝ) → ℝ),
      ContDiff ℝ 1 (Function.uncurry φ) → HasCompactSupport (Function.uncurry φ) →
      tsupport (Function.uncurry φ) ⊆ Set.univ ×ˢ {x : Fin 1 → ℝ | x 0 ∈ Ω} →
      (∫ x : Fin 1 → ℝ, eulerConsVec1D γ (W₀ (x 0)) c * φ 0 x) +
        ∫ t in Set.Ioi (0 : ℝ), ∫ x : Fin 1 → ℝ,
          (eulerConsVec1D γ (W t (x 0)) c * deriv (fun τ ↦ φ τ x) t +
            fluxPrim1D γ (W t (x 0)) c * fderiv ℝ (φ t) x (Pi.single 0 1)) = 0 := by rfl
@[simp, grind =] theorem isWeakEuler1D_iff {γ : ℝ} {Ω : Set ℝ} {W₀ : ℝ → EulerPrim1D}
    {W : ℝ → ℝ → EulerPrim1D} :
    IsWeakEuler1D γ Ω W₀ W ↔ ∀ (c : Fin 3) (φ : ℝ → (Fin 1 → ℝ) → ℝ),
      ContDiff ℝ 1 (Function.uncurry φ) → HasCompactSupport (Function.uncurry φ) →
      tsupport (Function.uncurry φ) ⊆ Set.univ ×ˢ {x : Fin 1 → ℝ | x 0 ∈ Ω} →
      (∫ x : Fin 1 → ℝ, eulerConsVec1D γ (W₀ (x 0)) c * φ 0 x) +
        ∫ t in Set.Ioi (0 : ℝ), ∫ x : Fin 1 → ℝ,
          (eulerConsVec1D γ (W t (x 0)) c * deriv (fun τ ↦ φ τ x) t +
            fluxPrim1D γ (W t (x 0)) c * fderiv ℝ (φ t) x (Pi.single 0 1)) = 0 := by rfl
theorem IsWeakEuler1D.mono {γ : ℝ} {Ω₁ Ω₂ : Set ℝ} (hΩ : Ω₁ ⊆ Ω₂) {W₀ : ℝ → EulerPrim1D}
    {W : ℝ → ℝ → EulerPrim1D} (hW : IsWeakEuler1D γ Ω₂ W₀ W) : IsWeakEuler1D γ Ω₁ W₀ W :=
  fun c φ hφ hs hsub ↦ hW c φ hφ hs (hsub.trans (Set.prod_mono subset_rfl fun _ hx ↦ hΩ hx))

/-- Componentwise equivalence between whole-space `IsWeakEuler1D γ Set.univ` and
`IsWeakConservationSolution`. -/
theorem isWeakEuler1D_iff_forall_isWeakConservationSolution {γ : ℝ}
    {W₀ : ℝ → EulerPrim1D} {W : ℝ → ℝ → EulerPrim1D} {f : Fin 3 → ℝ → (Fin 1 → ℝ)}
    (hf : ∀ t x c, fluxPrim1D γ (W t x) c = f c (eulerConsVec1D γ (W t x) c) 0) :
    IsWeakEuler1D γ Set.univ W₀ W ↔
      ∀ c : Fin 3, NumericalAnalysis.FiniteVolume.IsWeakConservationSolution (f c)
        (fun x : Fin 1 → ℝ ↦ eulerConsVec1D γ (W₀ (x 0)) c)
        (fun (t : ℝ) (x : Fin 1 → ℝ) ↦ eulerConsVec1D γ (W t (x 0)) c) := by
  simp only [isWeakEuler1D_iff, NumericalAnalysis.FiniteVolume.isWeakConservationSolution_iff,
    Fin.sum_univ_one]
  exact ⟨fun h c φ hφ hs ↦
      by simpa only [← hf _ _ c] using h c φ hφ hs fun _ _ ↦ ⟨trivial, trivial⟩,
    fun h c φ hφ hs _ ↦ by simpa only [hf _ _ c] using h c φ hφ hs⟩
theorem isWeakEuler1D_const (γ : ℝ) (Ω : Set ℝ) (w : EulerPrim1D) :
    IsWeakEuler1D γ Ω (fun _ ↦ w) (fun _ _ ↦ w) := by
  refine IsWeakEuler1D.mono (Set.subset_univ Ω) ?_
  rw [isWeakEuler1D_iff_forall_isWeakConservationSolution
    (f := fun c _ _ ↦ fluxPrim1D γ w c) (fun _ _ _ ↦ rfl)]
  exact fun _ ↦ NumericalAnalysis.FiniteVolume.isWeakConservationSolution_const _ _
theorem not_isWeakEuler1D_const_mismatch {γ : ℝ} {w₀ w₁ : EulerPrim1D}
    (hne : eulerConsVec1D γ w₀ ≠ eulerConsVec1D γ w₁) :
    ¬ IsWeakEuler1D γ Set.univ (fun _ ↦ w₀) (fun _ _ ↦ w₁) := by
  rw [isWeakEuler1D_iff_forall_isWeakConservationSolution
    (f := fun c _ _ ↦ fluxPrim1D γ w₁ c) (fun _ _ _ ↦ rfl)]; intro hall
  obtain ⟨c, hc⟩ : ∃ c : Fin 3, eulerConsVec1D γ w₀ c ≠ eulerConsVec1D γ w₁ c := by
    by_contra h; push Not at h; exact hne (funext h)
  exact NumericalAnalysis.FiniteVolume.not_isWeakConservationSolution_const_mismatch _ hc (hall c)

/-- Distributional weak solution predicate for the 2D compressible Euler equations on
$(0, \infty) \times \Omega$ with initial primitive field `W₀`, tested against $C_c^1$ functions
spatially supported inside $\Omega$. -/
def IsWeakEuler2D (γ : ℝ) (Ω : Set (Fin 2 → ℝ)) (W₀ : (Fin 2 → ℝ) → EulerPrim2D)
    (W : ℝ → (Fin 2 → ℝ) → EulerPrim2D) : Prop :=
  ∀ (c : Fin 4) (φ : ℝ → (Fin 2 → ℝ) → ℝ),
    ContDiff ℝ 1 (Function.uncurry φ) → HasCompactSupport (Function.uncurry φ) →
    tsupport (Function.uncurry φ) ⊆ Set.univ ×ˢ Ω →
    (∫ x : Fin 2 → ℝ, eulerConsVec2D γ (W₀ x) c * φ 0 x) +
      ∫ t in Set.Ioi (0 : ℝ), ∫ x : Fin 2 → ℝ,
        (eulerConsVec2D γ (W t x) c * deriv (fun τ ↦ φ τ x) t +
          fluxFPrim2D γ (W t x) c * fderiv ℝ (φ t) x (Pi.single 0 1) +
          fluxGPrim2D γ (W t x) c * fderiv ℝ (φ t) x (Pi.single 1 1)) = 0
theorem isWeakEuler2D_def (γ : ℝ) (Ω : Set (Fin 2 → ℝ)) (W₀ : (Fin 2 → ℝ) → EulerPrim2D)
    (W : ℝ → (Fin 2 → ℝ) → EulerPrim2D) :
    IsWeakEuler2D γ Ω W₀ W = ∀ (c : Fin 4) (φ : ℝ → (Fin 2 → ℝ) → ℝ),
      ContDiff ℝ 1 (Function.uncurry φ) → HasCompactSupport (Function.uncurry φ) →
      tsupport (Function.uncurry φ) ⊆ Set.univ ×ˢ Ω →
      (∫ x : Fin 2 → ℝ, eulerConsVec2D γ (W₀ x) c * φ 0 x) +
        ∫ t in Set.Ioi (0 : ℝ), ∫ x : Fin 2 → ℝ,
          (eulerConsVec2D γ (W t x) c * deriv (fun τ ↦ φ τ x) t +
            fluxFPrim2D γ (W t x) c * fderiv ℝ (φ t) x (Pi.single 0 1) +
            fluxGPrim2D γ (W t x) c * fderiv ℝ (φ t) x (Pi.single 1 1)) = 0 := by rfl
@[simp, grind =] theorem isWeakEuler2D_iff {γ : ℝ} {Ω : Set (Fin 2 → ℝ)}
    {W₀ : (Fin 2 → ℝ) → EulerPrim2D} {W : ℝ → (Fin 2 → ℝ) → EulerPrim2D} :
    IsWeakEuler2D γ Ω W₀ W ↔ ∀ (c : Fin 4) (φ : ℝ → (Fin 2 → ℝ) → ℝ),
      ContDiff ℝ 1 (Function.uncurry φ) → HasCompactSupport (Function.uncurry φ) →
      tsupport (Function.uncurry φ) ⊆ Set.univ ×ˢ Ω →
      (∫ x : Fin 2 → ℝ, eulerConsVec2D γ (W₀ x) c * φ 0 x) +
        ∫ t in Set.Ioi (0 : ℝ), ∫ x : Fin 2 → ℝ,
          (eulerConsVec2D γ (W t x) c * deriv (fun τ ↦ φ τ x) t +
            fluxFPrim2D γ (W t x) c * fderiv ℝ (φ t) x (Pi.single 0 1) +
            fluxGPrim2D γ (W t x) c * fderiv ℝ (φ t) x (Pi.single 1 1)) = 0 := by rfl
theorem IsWeakEuler2D.mono {γ : ℝ} {Ω₁ Ω₂ : Set (Fin 2 → ℝ)} (hΩ : Ω₁ ⊆ Ω₂)
    {W₀ : (Fin 2 → ℝ) → EulerPrim2D} {W : ℝ → (Fin 2 → ℝ) → EulerPrim2D}
    (hW : IsWeakEuler2D γ Ω₂ W₀ W) : IsWeakEuler2D γ Ω₁ W₀ W :=
  fun c φ hφ hs hsub ↦ hW c φ hφ hs (hsub.trans (Set.prod_mono subset_rfl hΩ))

/-- Componentwise equivalence between whole-space `IsWeakEuler2D γ Set.univ` and
`IsWeakConservationSolution`. -/
theorem isWeakEuler2D_iff_forall_isWeakConservationSolution {γ : ℝ}
    {W₀ : (Fin 2 → ℝ) → EulerPrim2D} {W : ℝ → (Fin 2 → ℝ) → EulerPrim2D}
    {f : Fin 4 → ℝ → (Fin 2 → ℝ)}
    (hfF : ∀ t x c, fluxFPrim2D γ (W t x) c = f c (eulerConsVec2D γ (W t x) c) 0)
    (hfG : ∀ t x c, fluxGPrim2D γ (W t x) c = f c (eulerConsVec2D γ (W t x) c) 1) :
    IsWeakEuler2D γ Set.univ W₀ W ↔
      ∀ c : Fin 4, NumericalAnalysis.FiniteVolume.IsWeakConservationSolution (f c)
        (fun x : Fin 2 → ℝ ↦ eulerConsVec2D γ (W₀ x) c)
        (fun (t : ℝ) (x : Fin 2 → ℝ) ↦ eulerConsVec2D γ (W t x) c) := by
  simp only [isWeakEuler2D_iff, NumericalAnalysis.FiniteVolume.isWeakConservationSolution_iff,
    Fin.sum_univ_two]
  exact ⟨fun h c φ hφ hs ↦ by
      simpa only [← hfF _ _ c, ← hfG _ _ c, ← add_assoc] using
        h c φ hφ hs fun _ _ ↦ ⟨trivial, trivial⟩,
    fun h c φ hφ hs _ ↦ by simpa only [hfF _ _ c, hfG _ _ c, add_assoc] using h c φ hφ hs⟩
theorem isWeakEuler2D_const (γ : ℝ) (Ω : Set (Fin 2 → ℝ)) (w : EulerPrim2D) :
    IsWeakEuler2D γ Ω (fun _ ↦ w) (fun _ _ ↦ w) := by
  refine IsWeakEuler2D.mono (Set.subset_univ Ω) ?_
  rw [isWeakEuler2D_iff_forall_isWeakConservationSolution
    (f := fun c _ ↦ ![fluxFPrim2D γ w c, fluxGPrim2D γ w c])
    (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl)]
  exact fun _ ↦ NumericalAnalysis.FiniteVolume.isWeakConservationSolution_const _ _
theorem not_isWeakEuler2D_const_mismatch {γ : ℝ} {w₀ w₁ : EulerPrim2D}
    (hne : eulerConsVec2D γ w₀ ≠ eulerConsVec2D γ w₁) :
    ¬ IsWeakEuler2D γ Set.univ (fun _ ↦ w₀) (fun _ _ ↦ w₁) := by
  rw [isWeakEuler2D_iff_forall_isWeakConservationSolution
    (f := fun c _ ↦ ![fluxFPrim2D γ w₁ c, fluxGPrim2D γ w₁ c])
    (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl)]
  intro hall
  obtain ⟨c, hc⟩ : ∃ c : Fin 4, eulerConsVec2D γ w₀ c ≠ eulerConsVec2D γ w₁ c := by
    by_contra h; push Not at h; exact hne (funext h)
  exact NumericalAnalysis.FiniteVolume.not_isWeakConservationSolution_const_mismatch _ hc (hall c)

private lemma integral_fderiv_single_eq_zero_euler {d : ℕ} [NeZero d] {ψ : (Fin d → ℝ) → ℝ}
    (hψ : ContDiff ℝ 1 ψ) (hsupp : HasCompactSupport ψ) (i : Fin d) :
    ∫ x : Fin d → ℝ, fderiv ℝ ψ x (Pi.single i 1) = 0 := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne d)
  let V : (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ) := fun x j ↦ if j = i then ψ x else 0
  have hV : ContDiff ℝ 1 V := contDiff_pi.mpr fun j ↦ by
    by_cases hj : j = i
    · subst hj; simpa [V] using hψ
    · simpa [V, hj] using (contDiff_const : ContDiff ℝ 1 fun _ : Fin (n + 1) → ℝ ↦ (0 : ℝ))
  have hVs : HasCompactSupport V :=
    HasCompactSupport.of_support_subset_isCompact hsupp fun x hx ↦ by
      by_contra hnot
      exact hx (funext fun j ↦ by simp [V, image_eq_zero_of_notMem_tsupport hnot])
  have hdiv := (MeasureTheory.integral_divergence_eq_zero (f := V) hV hVs).2
  have hpt : ∀ x : Fin (n + 1) → ℝ,
      (∑ j : Fin (n + 1), fderiv ℝ V x (Pi.single j 1) j) = fderiv ℝ ψ x (Pi.single i 1) :=
    fun x ↦ by
      have hVj : ∀ j : Fin (n + 1), fderiv ℝ V x (Pi.single j 1) j =
          if j = i then fderiv ℝ ψ x (Pi.single i 1) else 0 := fun j ↦ by
        let pr := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 1) ↦ ℝ) j
        have hcomp : HasFDerivAt (fun y ↦ V y j) (pr.comp (fderiv ℝ V x)) x :=
          pr.hasFDerivAt.comp x (hV.differentiable one_ne_zero x).hasFDerivAt
        have h1 : fderiv ℝ (fun y ↦ V y j) x (Pi.single j 1) = fderiv ℝ V x (Pi.single j 1) j := by
          rw [hcomp.fderiv]; rfl
        rw [← h1]; by_cases hj : j = i <;> simp [V, hj]
      simp [hVj]
  simpa [hpt] using hdiv

private lemma integrable_prod_Ioi_euler {d : ℕ} {A B : ℝ × (Fin d → ℝ) → ℝ}
    (hA : Continuous A) (hB : Continuous B) (hsB : HasCompactSupport B) :
    Integrable (fun p ↦ A p * B p) ((volume.restrict (Set.Ioi (0 : ℝ))).prod volume) :=
  ((hA.mul hB).integrable_of_hasCompactSupport hsB.mul_left).mono_measure
    (Measure.prod_mono Measure.restrict_le_self le_rfl)

private lemma space_ibp_euler {d : ℕ} [NeZero d] {H φ : ℝ → (Fin d → ℝ) → ℝ}
    (hH : ContDiff ℝ 1 (Function.uncurry H)) (hφ : ContDiff ℝ 1 (Function.uncurry φ))
    (hsupp : HasCompactSupport (Function.uncurry φ)) (i : Fin d) (t : ℝ) :
    Integrable (fun x ↦ H t x * fderiv ℝ (φ t) x (Pi.single i 1)) ∧
    Integrable (fun x ↦ fderiv ℝ (H t) x (Pi.single i 1) * φ t x) ∧
    ∫ x : Fin d → ℝ, H t x * fderiv ℝ (φ t) x (Pi.single i 1) =
      -(∫ x : Fin d → ℝ, fderiv ℝ (H t) x (Pi.single i 1) * φ t x) := by
  have hHt : ContDiff ℝ 1 (H t) := hH.comp (contDiff_const.prodMk contDiff_id)
  have hψ := testFun_slice_contDiff hφ t
  have hψs := testFun_slice_hasCompactSupport hsupp t
  have hi1 : Integrable (fun x ↦ H t x * fderiv ℝ (φ t) x (Pi.single i 1)) :=
    (hHt.continuous.mul ((hψ.continuous_fderiv one_ne_zero).clm_apply
      continuous_const)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact hψs fun x hx ↦ by
        by_contra hnot; exact hx (by simp [fderiv_of_notMem_tsupport ℝ hnot]))
  have hi2 : Integrable (fun x ↦ fderiv ℝ (H t) x (Pi.single i 1) * φ t x) :=
    (((hHt.continuous_fderiv one_ne_zero).clm_apply continuous_const).mul
      hψ.continuous).integrable_of_hasCompactSupport hψs.mul_left
  refine ⟨hi1, hi2, ?_⟩
  have h0 := integral_fderiv_single_eq_zero_euler (hHt.mul hψ) hψs.mul_left i
  have hleib : ∀ x : Fin d → ℝ, fderiv ℝ (fun y ↦ H t y * φ t y) x (Pi.single i 1) =
      fderiv ℝ (H t) x (Pi.single i 1) * φ t x + H t x * fderiv ℝ (φ t) x (Pi.single i 1) :=
    fun x ↦ by
      rw [(((hHt.differentiable one_ne_zero x).hasFDerivAt).fun_mul
        ((hψ.differentiable one_ne_zero x).hasFDerivAt)).fderiv]
      simp [add_comm, mul_comm]
  simp_rw [hleib] at h0; rw [integral_add hi2 hi1] at h0; linarith

private lemma time_ibp_euler {d : ℕ} {U φ : ℝ → (Fin d → ℝ) → ℝ}
    (hU : ContDiff ℝ 1 (Function.uncurry U)) (hφ : ContDiff ℝ 1 (Function.uncurry φ))
    (hsupp : HasCompactSupport (Function.uncurry φ)) (x : Fin d → ℝ) :
    ∫ t in Set.Ioi (0 : ℝ), U t x * deriv (fun τ ↦ φ τ x) t =
      -(U 0 x * φ 0 x) - ∫ t in Set.Ioi (0 : ℝ), deriv (fun τ ↦ U τ x) t * φ t x := by
  have hUx : ContDiff ℝ 1 (fun τ ↦ U τ x) := hU.comp (contDiff_id.prodMk contDiff_const)
  have hφx := testFun_timeSlice_contDiff hφ x
  have hφxs := testFun_timeSlice_hasCompactSupport hsupp x
  have hi1 : IntegrableOn (fun t ↦ U t x * deriv (fun τ ↦ φ τ x) t) (Set.Ioi 0) :=
    ((hUx.continuous.mul (hφx.continuous_deriv le_rfl)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact hφxs fun t ht ↦ by
        by_contra hnot; exact ht (by simp [deriv_of_notMem_tsupport hnot]))).integrableOn
  have hi2 : IntegrableOn (fun t ↦ deriv (fun τ ↦ U τ x) t * φ t x) (Set.Ioi 0) :=
    (((hUx.continuous_deriv le_rfl).mul hφx.continuous).integrable_of_hasCompactSupport
      hφxs.mul_left).integrableOn
  have htop : Tendsto (fun t ↦ U t x * φ t x) atTop (𝓝 0) := by
    obtain ⟨T, hTpos, hT⟩ := hφxs.isBounded.exists_pos_norm_lt
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop T] with t ht
    have hn : t ∉ tsupport (fun τ ↦ φ τ x) := fun hm ↦ by
      have hbd := hT t hm; rw [Real.norm_eq_abs, abs_of_pos (lt_trans hTpos ht)] at hbd; linarith
    simp [image_eq_zero_of_notMem_tsupport hn]
  simpa using integral_Ioi_mul_deriv_eq_deriv_mul
    (fun t _ ↦ (hUx.differentiable one_ne_zero t).hasDerivAt)
    (fun t _ ↦ (hφx.differentiable one_ne_zero t).hasDerivAt)
    hi1 hi2 (hUx.continuous.mul hφx.continuous).continuousWithinAt.tendsto htop

private lemma weak_ibp_of_classical_euler {d : ℕ} [NeZero d] {Ω : Set (Fin d → ℝ)}
    {U φ : ℝ → (Fin d → ℝ) → ℝ} {F : Fin d → ℝ → (Fin d → ℝ) → ℝ}
    (hUc : ContDiff ℝ 1 (Function.uncurry U)) (hFc : ∀ i, ContDiff ℝ 1 (Function.uncurry (F i)))
    (hφ : ContDiff ℝ 1 (Function.uncurry φ)) (hsupp : HasCompactSupport (Function.uncurry φ))
    (hsuppΩ : tsupport (Function.uncurry φ) ⊆ Set.univ ×ˢ Ω)
    (hpde : ∀ t > 0, ∀ x ∈ Ω, deriv (fun τ ↦ U τ x) t +
      ∑ i : Fin d, fderiv ℝ (F i t) x (Pi.single i 1) = 0) :
    (∫ x : Fin d → ℝ, U 0 x * φ 0 x) +
      ∫ t in Set.Ioi (0 : ℝ), ∫ x : Fin d → ℝ,
        (U t x * deriv (fun τ ↦ φ τ x) t +
          ∑ i : Fin d, F i t x * fderiv ℝ (φ t) x (Pi.single i 1)) = 0 := by
  have hprod_U : Integrable (fun p : ℝ × (Fin d → ℝ) ↦ U p.1 p.2 * deriv (fun τ ↦ φ τ p.2) p.1)
      ((volume.restrict (Set.Ioi (0 : ℝ))).prod volume) :=
    integrable_prod_Ioi_euler hUc.continuous (testFun_continuous_deriv_time hφ)
      (testFun_hasCompactSupport_deriv_time hφ hsupp)
  have hprod_dU : Integrable (fun p : ℝ × (Fin d → ℝ) ↦ deriv (fun τ ↦ U τ p.2) p.1 * φ p.1 p.2)
      ((volume.restrict (Set.Ioi (0 : ℝ))).prod volume) :=
    integrable_prod_Ioi_euler (testFun_continuous_deriv_time hUc) hφ.continuous hsupp
  have hprod_F : Integrable (fun p : ℝ × (Fin d → ℝ) ↦
      ∑ i : Fin d, F i p.1 p.2 * fderiv ℝ (φ p.1) p.2 (Pi.single i 1))
      ((volume.restrict (Set.Ioi (0 : ℝ))).prod volume) :=
    MeasureTheory.integrable_finsetSum Finset.univ fun i _ ↦
      integrable_prod_Ioi_euler (hFc i).continuous (testFun_continuous_fderiv_space hφ i)
        (testFun_hasCompactSupport_fderiv_space hφ hsupp i)
  have hsplit : ∀ t : ℝ, ∫ x : Fin d → ℝ,
      (U t x * deriv (fun τ ↦ φ τ x) t +
        ∑ i : Fin d, F i t x * fderiv ℝ (φ t) x (Pi.single i 1)) =
      (∫ x : Fin d → ℝ, U t x * deriv (fun τ ↦ φ τ x) t) +
        ∫ x : Fin d → ℝ, ∑ i : Fin d, F i t x * fderiv ℝ (φ t) x (Pi.single i 1) := fun t ↦
    integral_add (((hUc.continuous.comp (continuous_const.prodMk continuous_id)).mul
      ((testFun_continuous_deriv_time hφ).comp
        (continuous_const.prodMk continuous_id))).integrable_of_hasCompactSupport
      ((testFun_hasCompactSupport_slice_deriv_time hφ hsupp t).mul_left))
      (MeasureTheory.integrable_finsetSum Finset.univ fun i _ ↦
        (space_ibp_euler (hFc i) hφ hsupp i t).1)
  simp_rw [hsplit]
  rw [integral_add hprod_U.integral_prod_left hprod_F.integral_prod_left]
  have htermU : ∫ t in Set.Ioi (0 : ℝ), ∫ x : Fin d → ℝ, U t x * deriv (fun τ ↦ φ τ x) t =
      -(∫ x : Fin d → ℝ, U 0 x * φ 0 x) -
        ∫ t in Set.Ioi (0 : ℝ), ∫ x : Fin d → ℝ, deriv (fun τ ↦ U τ x) t * φ t x := by
    rw [integral_integral_swap hprod_U]; simp_rw [time_ibp_euler hUc hφ hsupp]
    have hU0_int : Integrable (fun x : Fin d → ℝ ↦ -(U 0 x * φ 0 x)) :=
      (((hUc.continuous.comp (continuous_const.prodMk continuous_id)).mul
        (testFun_slice_contDiff hφ 0).continuous).integrable_of_hasCompactSupport
        (testFun_slice_hasCompactSupport hsupp 0).mul_left).neg
    rw [integral_sub hU0_int hprod_dU.integral_prod_right, integral_neg,
      ← integral_integral_swap hprod_dU]
  have htermF : ∫ t in Set.Ioi (0 : ℝ), ∫ x : Fin d → ℝ,
        (∑ i : Fin d, F i t x * fderiv ℝ (φ t) x (Pi.single i 1)) =
      ∫ t in Set.Ioi (0 : ℝ), ∫ x : Fin d → ℝ, deriv (fun τ ↦ U τ x) t * φ t x := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
    rw [MeasureTheory.integral_finsetSum Finset.univ fun i _ ↦
      (space_ibp_euler (hFc i) hφ hsupp i t).1]
    simp_rw [(space_ibp_euler (hFc _) hφ hsupp _ t).2.2, Finset.sum_neg_distrib]
    rw [← MeasureTheory.integral_finsetSum Finset.univ fun i _ ↦
      (space_ibp_euler (hFc i) hφ hsupp i t).2.1, ← integral_neg]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only
    by_cases hx : x ∈ Ω
    · rw [← Finset.sum_mul]; linear_combination -(hpde t ht x hx) * φ t x
    · have hnot : (t, x) ∉ tsupport (Function.uncurry φ) := fun hm ↦ hx (hsuppΩ hm).2
      have hφ0 : φ t x = 0 := image_eq_zero_of_notMem_tsupport (f := Function.uncurry φ) hnot
      simp [hφ0]
  rw [htermU, htermF]; ring

private lemma contDiff_euler1D_of_toVec (γ : ℝ) {W : ℝ → ℝ → EulerPrim1D}
    (hW : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ (W p.1 p.2).toVec)) (c : Fin 3) :
    ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ eulerConsVec1D γ (W p.1 p.2) c) ∧
    ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ fluxPrim1D γ (W p.1 p.2) c) := by
  have hρ : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ (W p.1 p.2).rho) := by
    simpa only [EulerPrim1D.toVec_zero] using contDiff_pi.mp hW 0
  have hu : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ (W p.1 p.2).u) := by
    simpa only [EulerPrim1D.toVec_one] using contDiff_pi.mp hW 1
  have hp : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ (W p.1 p.2).p) := by
    simpa only [EulerPrim1D.toVec_two] using contDiff_pi.mp hW 2
  have hE : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ totalEnergy1D γ (W p.1 p.2)) := by
    simp only [totalEnergy1D_def]
    exact (hp.div_const (γ - 1)).add ((contDiff_const.mul hρ).mul (hu.pow 2))
  fin_cases c
  · exact ⟨by simpa only [Fin.zero_eta, eulerConsVec1D_zero] using hρ,
      by simpa only [Fin.zero_eta, fluxPrim1D_zero] using hρ.mul hu⟩
  · exact ⟨by simpa only [Fin.mk_one, eulerConsVec1D_one] using hρ.mul hu,
      by simpa only [Fin.mk_one, fluxPrim1D_one] using (hρ.mul (hu.pow 2)).add hp⟩
  · exact ⟨by simpa only [Fin.reduceFinMk, eulerConsVec1D_two] using hE,
      by simpa only [Fin.reduceFinMk, fluxPrim1D_two] using (hE.add hp).mul hu⟩

/-- Classical-to-weak soundness for the 1D compressible Euler equations on any spatial domain
$\Omega \subseteq \mathbb{R}$. -/
theorem isWeakEuler1D_of_classical {γ : ℝ} {Ω : Set ℝ} {W : ℝ → ℝ → EulerPrim1D}
    (hW : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ (W p.1 p.2).toVec)) (hcl : IsClassicalEuler1D γ Ω W) :
    IsWeakEuler1D γ Ω (W 0) W := by
  intro c φ hφ hsupp hsuppΩ
  have hcoord : ContDiff ℝ 1 (fun p : ℝ × (Fin 1 → ℝ) ↦ (p.1, p.2 0)) :=
    contDiff_fst.prodMk ((contDiff_apply ℝ (fun _ : Fin 1 ↦ ℝ) 0).comp contDiff_snd)
  obtain ⟨hUc, hFc⟩ := contDiff_euler1D_of_toVec γ hW c
  have hcl' := isClassicalEuler1D_iff.mp hcl
  have hibp := weak_ibp_of_classical_euler (d := 1) (Ω := {x : Fin 1 → ℝ | x 0 ∈ Ω})
    (U := fun t x ↦ eulerConsVec1D γ (W t (x 0)) c)
    (F := fun _ t x ↦ fluxPrim1D γ (W t (x 0)) c)
    (hUc.comp hcoord) (fun _ ↦ hFc.comp hcoord) hφ hsupp hsuppΩ fun t ht x hx ↦ by
      simp only [Fin.sum_univ_one]
      rw [fderiv_comp_fin1_proj (g := fun z ↦ fluxPrim1D γ (W t z) c) (x := x)
        (hcl'.2.1 t ht (x 0) hx c)]
      exact hcl'.2.2 t ht (x 0) hx c
  simpa only [Fin.sum_univ_one] using hibp

private lemma contDiff_euler2D_of_toVec (γ : ℝ) {W : ℝ → (Fin 2 → ℝ) → EulerPrim2D}
    (hW : ContDiff ℝ 1 (fun p : ℝ × (Fin 2 → ℝ) ↦ (W p.1 p.2).toVec)) (c : Fin 4) :
    ContDiff ℝ 1 (fun p : ℝ × (Fin 2 → ℝ) ↦ eulerConsVec2D γ (W p.1 p.2) c) ∧
    ContDiff ℝ 1 (fun p : ℝ × (Fin 2 → ℝ) ↦ fluxFPrim2D γ (W p.1 p.2) c) ∧
    ContDiff ℝ 1 (fun p : ℝ × (Fin 2 → ℝ) ↦ fluxGPrim2D γ (W p.1 p.2) c) := by
  have hρ : ContDiff ℝ 1 (fun p : ℝ × (Fin 2 → ℝ) ↦ (W p.1 p.2).rho) := by
    simpa only [EulerPrim1D.toVec_zero, EulerPrim2D.toVec_zero] using contDiff_pi.mp hW 0
  have hu : ContDiff ℝ 1 (fun p : ℝ × (Fin 2 → ℝ) ↦ (W p.1 p.2).u) := by
    simpa only [EulerPrim2D.toVec_one] using contDiff_pi.mp hW 1
  have hv : ContDiff ℝ 1 (fun p : ℝ × (Fin 2 → ℝ) ↦ (W p.1 p.2).v) := by
    simpa only [EulerPrim2D.toVec_two] using contDiff_pi.mp hW 2
  have hp : ContDiff ℝ 1 (fun p : ℝ × (Fin 2 → ℝ) ↦ (W p.1 p.2).p) := by
    simpa only [EulerPrim2D.toVec_three] using contDiff_pi.mp hW 3
  have hE : ContDiff ℝ 1 (fun p : ℝ × (Fin 2 → ℝ) ↦ totalEnergy2D γ (W p.1 p.2)) := by
    simp only [totalEnergy2D_def]
    exact (hp.div_const (γ - 1)).add ((contDiff_const.mul hρ).mul ((hu.pow 2).add (hv.pow 2)))
  fin_cases c
  · exact ⟨by simpa only [Fin.zero_eta, eulerConsVec2D_zero] using hρ,
      by simpa only [Fin.zero_eta, fluxFPrim2D_zero] using hρ.mul hu,
      by simpa only [Fin.zero_eta, fluxGPrim2D_zero] using hρ.mul hv⟩
  · exact ⟨by simpa only [Fin.mk_one, eulerConsVec2D_one] using hρ.mul hu,
      by simpa only [Fin.mk_one, fluxFPrim2D_one] using (hρ.mul (hu.pow 2)).add hp,
      by simpa only [Fin.mk_one, fluxGPrim2D_one] using (hρ.mul hu).mul hv⟩
  · exact ⟨by simpa only [Fin.reduceFinMk, eulerConsVec2D_two] using hρ.mul hv,
      by simpa only [Fin.reduceFinMk, fluxFPrim2D_two] using (hρ.mul hu).mul hv,
      by simpa only [Fin.reduceFinMk, fluxGPrim2D_two] using (hρ.mul (hv.pow 2)).add hp⟩
  · exact ⟨by simpa only [Fin.reduceFinMk, eulerConsVec2D_three] using hE,
      by simpa only [Fin.reduceFinMk, fluxFPrim2D_three] using (hE.add hp).mul hu,
      by simpa only [Fin.reduceFinMk, fluxGPrim2D_three] using (hE.add hp).mul hv⟩

/-- Classical-to-weak soundness for the 2D compressible Euler equations on any spatial domain
$\Omega \subseteq \mathbb{R}^2$. -/
theorem isWeakEuler2D_of_classical {γ : ℝ} {Ω : Set (Fin 2 → ℝ)}
    {W : ℝ → (Fin 2 → ℝ) → EulerPrim2D}
    (hW : ContDiff ℝ 1 (fun p : ℝ × (Fin 2 → ℝ) ↦ (W p.1 p.2).toVec))
    (hcl : IsClassicalEuler2D γ Ω W) :
    IsWeakEuler2D γ Ω (W 0) W := by
  intro c φ hφ hsupp hsuppΩ
  obtain ⟨hUc, hFc, hGc⟩ := contDiff_euler2D_of_toVec γ hW c
  let FG : Fin 2 → ℝ → (Fin 2 → ℝ) → ℝ :=
    ![fun t x ↦ fluxFPrim2D γ (W t x) c, fun t x ↦ fluxGPrim2D γ (W t x) c]
  have hcl' := isClassicalEuler2D_iff.mp hcl
  have hibp := weak_ibp_of_classical_euler (d := 2) (Ω := Ω)
    (U := fun t x ↦ eulerConsVec2D γ (W t x) c) (F := FG) hUc
    (fun i ↦ by rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl; exacts [hFc, hGc])
    hφ hsupp hsuppΩ fun t ht x hx ↦ by
      simp only [Fin.sum_univ_two, FG, Matrix.cons_val_zero, Matrix.cons_val_one, ← add_assoc]
      exact hcl'.2.2.2 t ht x hx c
  simpa only [Fin.sum_univ_two, FG, Matrix.cons_val_zero, Matrix.cons_val_one, ← add_assoc]
    using hibp

/-! ### 4. Smooth Non-Constant Moving Traveling Entropy-Wave Solutions (1D & 2D) -/

/-- Smooth moving 1D density wave $\rho(t, x) = 2 + \frac{1}{2}\sin(2\pi(x - u_0 t))$ advected at
constant velocity $u_0$ and constant pressure $p_0$. -/
noncomputable def entropyWave1D (u₀ p₀ t x : ℝ) : EulerPrim1D :=
  ⟨2 + (1 / 2) * Real.sin (2 * Real.pi * (x - u₀ * t)), u₀, p₀⟩

theorem entropyWave1D_def (u₀ p₀ t x : ℝ) :
    entropyWave1D u₀ p₀ t x = ⟨2 + (1 / 2) * Real.sin (2 * Real.pi * (x - u₀ * t)), u₀, p₀⟩ := by
  rfl

/-- Strict physical admissibility of `entropyWave1D u₀ p₀` everywhere when $0 < p_0$. -/
theorem isPhysical_entropyWave1D {u₀ p₀ : ℝ} (hp₀ : 0 < p₀) (t x : ℝ) :
    (entropyWave1D u₀ p₀ t x).IsPhysical := by
  rw [EulerPrim1D.isPhysical_iff, entropyWave1D_def]
  exact ⟨by linarith [Real.neg_one_le_sin (2 * Real.pi * (x - u₀ * t))], hp₀⟩

/-- Global $C^1$ regularity of `entropyWave1D u₀ p₀`. -/
theorem contDiff_entropyWave1D (u₀ p₀ : ℝ) :
    ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ (entropyWave1D u₀ p₀ p.1 p.2).toVec) := by
  refine contDiff_pi.mpr fun i ↦ ?_
  fin_cases i
  · simp only [Fin.zero_eta, EulerPrim1D.toVec_zero, entropyWave1D_def]
    exact contDiff_const.add (contDiff_const.mul (Real.contDiff_sin.comp
      (contDiff_const.mul (contDiff_snd.sub (contDiff_const.mul contDiff_fst)))))
  · simp only [Fin.mk_one, EulerPrim1D.toVec_one, entropyWave1D_def]; exact contDiff_const
  · simp only [Fin.reduceFinMk, EulerPrim1D.toVec_two, entropyWave1D_def]; exact contDiff_const

private lemma hasDerivAt_entropyWave1D_rho_time (u₀ t x : ℝ) :
    HasDerivAt (fun τ ↦ (entropyWave1D u₀ 0 τ x).rho)
      (-(Real.pi * u₀ * Real.cos (2 * Real.pi * (x - u₀ * t)))) t := by
  have hlin : HasDerivAt (fun τ : ℝ ↦ 2 * Real.pi * (x - u₀ * τ))
      (2 * Real.pi * (0 - u₀ * 1)) t :=
    ((hasDerivAt_const t x).sub ((hasDerivAt_id t).const_mul u₀)).const_mul (2 * Real.pi)
  exact ((hlin.sin.const_mul (1 / 2)).const_add 2).congr_deriv (by ring)

private lemma hasDerivAt_entropyWave1D_rho_space (u₀ t x : ℝ) :
    HasDerivAt (fun y ↦ (entropyWave1D u₀ 0 t y).rho)
      (Real.pi * Real.cos (2 * Real.pi * (x - u₀ * t))) x := by
  have hlin : HasDerivAt (fun y : ℝ ↦ 2 * Real.pi * (y - u₀ * t)) (2 * Real.pi * 1) x :=
    ((hasDerivAt_id x).sub_const (u₀ * t)).const_mul (2 * Real.pi)
  exact ((hlin.sin.const_mul (1 / 2)).const_add 2).congr_deriv (by ring)

/-- `entropyWave1D u₀ p₀` solves `IsClassicalEuler1D γ Ω` on every spatial domain $\Omega$. -/
theorem isClassicalEuler1D_entropyWave1D (γ : ℝ) (Ω : Set ℝ) (u₀ p₀ : ℝ) :
    IsClassicalEuler1D γ Ω (entropyWave1D u₀ p₀) := by
  let A : Fin 3 → ℝ := ![1, u₀, (1 / 2) * u₀ ^ 2]
  let B : Fin 3 → ℝ := ![0, 0, p₀ / (γ - 1)]
  let C : Fin 3 → ℝ := ![0, p₀, (p₀ / (γ - 1) + p₀) * u₀]
  have hU : ∀ τ y c, eulerConsVec1D γ (entropyWave1D u₀ p₀ τ y) c =
      A c * (entropyWave1D u₀ 0 τ y).rho + B c := fun τ y c ↦ by
    fin_cases c <;> simp [A, B, entropyWave1D_def, totalEnergy1D_def] <;> ring
  have hF : ∀ τ y c, fluxPrim1D γ (entropyWave1D u₀ p₀ τ y) c =
      (A c * u₀) * (entropyWave1D u₀ 0 τ y).rho + C c := fun τ y c ↦ by
    fin_cases c <;> simp [A, C, entropyWave1D_def, totalEnergy1D_def] <;> ring
  have hdt : ∀ t x c, HasDerivAt (fun τ ↦ eulerConsVec1D γ (entropyWave1D u₀ p₀ τ x) c)
      (A c * -(Real.pi * u₀ * Real.cos (2 * Real.pi * (x - u₀ * t)))) t := fun t x c ↦ by
    simp_rw [hU _ x c]
    exact ((hasDerivAt_entropyWave1D_rho_time u₀ t x).const_mul (A c)).add_const _
  have hdx : ∀ t x c, HasDerivAt (fun y ↦ fluxPrim1D γ (entropyWave1D u₀ p₀ t y) c)
      ((A c * u₀) * (Real.pi * Real.cos (2 * Real.pi * (x - u₀ * t)))) x := fun t x c ↦ by
    simp_rw [hF t _ c]
    exact ((hasDerivAt_entropyWave1D_rho_space u₀ t x).const_mul (A c * u₀)).add_const _
  exact ⟨fun t _ x _ c ↦ (hdt t x c).differentiableAt,
    fun t _ x _ c ↦ (hdx t x c).differentiableAt,
    fun t _ x _ c ↦ by rw [(hdt t x c).deriv, (hdx t x c).deriv]; ring⟩

/-- `entropyWave1D u₀ p₀` satisfies `IsWeakEuler1D γ Ω` on every spatial domain $\Omega$. -/
theorem isWeakEuler1D_entropyWave1D (γ : ℝ) (Ω : Set ℝ) (u₀ p₀ : ℝ) :
    IsWeakEuler1D γ Ω (entropyWave1D u₀ p₀ 0) (entropyWave1D u₀ p₀) :=
  isWeakEuler1D_of_classical (contDiff_entropyWave1D u₀ p₀)
    (isClassicalEuler1D_entropyWave1D γ Ω u₀ p₀)

/-- Smooth moving 2D traveling entropy wave
$\rho(t, x) = 2 + \frac{1}{2}\sin\bigl(2\pi(x_0 + x_1 - (u_0 + v_0)t)\bigr)$ with constant
velocity $(u_0, v_0)$ and constant pressure $p_0$. -/
noncomputable def entropyWave2D (u₀ v₀ p₀ t : ℝ) (x : Fin 2 → ℝ) : EulerPrim2D :=
  ⟨2 + (1 / 2) * Real.sin (2 * Real.pi * (x 0 + x 1 - (u₀ + v₀) * t)), u₀, v₀, p₀⟩

theorem entropyWave2D_def (u₀ v₀ p₀ t : ℝ) (x : Fin 2 → ℝ) :
    entropyWave2D u₀ v₀ p₀ t x =
      ⟨2 + (1 / 2) * Real.sin (2 * Real.pi * (x 0 + x 1 - (u₀ + v₀) * t)), u₀, v₀, p₀⟩ := by rfl

/-- Strict physical admissibility of `entropyWave2D u₀ v₀ p₀` everywhere when $0 < p_0$. -/
theorem isPhysical_entropyWave2D {u₀ v₀ p₀ : ℝ} (hp₀ : 0 < p₀) (t : ℝ) (x : Fin 2 → ℝ) :
    (entropyWave2D u₀ v₀ p₀ t x).IsPhysical := by
  rw [EulerPrim2D.isPhysical_iff, entropyWave2D_def]
  exact ⟨by linarith [Real.neg_one_le_sin (2 * Real.pi * (x 0 + x 1 - (u₀ + v₀) * t))], hp₀⟩

/-- Global $C^1$ regularity of `entropyWave2D u₀ v₀ p₀`. -/
theorem contDiff_entropyWave2D (u₀ v₀ p₀ : ℝ) :
    ContDiff ℝ 1 (fun p : ℝ × (Fin 2 → ℝ) ↦ (entropyWave2D u₀ v₀ p₀ p.1 p.2).toVec) := by
  refine contDiff_pi.mpr fun i ↦ ?_
  have hx0 : ContDiff ℝ 1 (fun p : ℝ × (Fin 2 → ℝ) ↦ p.2 0) :=
    (contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) 0).comp contDiff_snd
  have hx1 : ContDiff ℝ 1 (fun p : ℝ × (Fin 2 → ℝ) ↦ p.2 1) :=
    (contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) 1).comp contDiff_snd
  fin_cases i
  · simp only [Fin.zero_eta, EulerPrim2D.toVec_zero, entropyWave2D_def]
    exact contDiff_const.add (contDiff_const.mul (Real.contDiff_sin.comp
      (contDiff_const.mul ((hx0.add hx1).sub (contDiff_const.mul contDiff_fst)))))
  · simp only [Fin.mk_one, EulerPrim2D.toVec_one, entropyWave2D_def]; exact contDiff_const
  · simp only [Fin.reduceFinMk, EulerPrim2D.toVec_two, entropyWave2D_def]; exact contDiff_const
  · simp only [Fin.reduceFinMk, EulerPrim2D.toVec_three, entropyWave2D_def]; exact contDiff_const

private lemma hasDerivAt_entropyWave2D_rho_time (u₀ v₀ t : ℝ) (x : Fin 2 → ℝ) :
    HasDerivAt (fun τ ↦ (entropyWave2D u₀ v₀ 0 τ x).rho)
      (-(Real.pi * (u₀ + v₀) * Real.cos (2 * Real.pi * (x 0 + x 1 - (u₀ + v₀) * t)))) t := by
  have hlin : HasDerivAt (fun τ : ℝ ↦ 2 * Real.pi * (x 0 + x 1 - (u₀ + v₀) * τ))
      (2 * Real.pi * (0 - (u₀ + v₀) * 1)) t :=
    ((hasDerivAt_const t (x 0 + x 1)).sub
      ((hasDerivAt_id t).const_mul (u₀ + v₀))).const_mul (2 * Real.pi)
  exact ((hlin.sin.const_mul (1 / 2)).const_add 2).congr_deriv (by ring)

private lemma hasFDerivAt_entropyWave2D_rho_space (u₀ v₀ t : ℝ) (x : Fin 2 → ℝ) :
    HasFDerivAt (fun y : Fin 2 → ℝ ↦ (entropyWave2D u₀ v₀ 0 t y).rho)
      ((Real.pi * Real.cos (2 * Real.pi * (x 0 + x 1 - (u₀ + v₀) * t))) •
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0 +
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1)) x := by
  let Lsum := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0 +
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1
  have hlin : HasFDerivAt (fun y : Fin 2 → ℝ ↦ 2 * Real.pi * (y 0 + y 1 - (u₀ + v₀) * t))
      ((2 * Real.pi) • Lsum) x :=
    (Lsum.hasFDerivAt.sub_const ((u₀ + v₀) * t)).const_mul (2 * Real.pi)
  refine ((hlin.sin.const_mul (1 / 2)).const_add 2).congr_fderiv ?_
  ext y; simp [Lsum]; ring

/-- `entropyWave2D u₀ v₀ p₀` solves `IsClassicalEuler2D γ Ω` on every spatial domain $\Omega$
(including both bounded `unitSquare2D = (0, 1)^2` and `Set.univ`). -/
theorem isClassicalEuler2D_entropyWave2D (γ : ℝ) (Ω : Set (Fin 2 → ℝ)) (u₀ v₀ p₀ : ℝ) :
    IsClassicalEuler2D γ Ω (entropyWave2D u₀ v₀ p₀) := by
  let A : Fin 4 → ℝ := ![1, u₀, v₀, (1 / 2) * (u₀ ^ 2 + v₀ ^ 2)]
  let B : Fin 4 → ℝ := ![0, 0, 0, p₀ / (γ - 1)]
  let CF : Fin 4 → ℝ := ![0, p₀, 0, (p₀ / (γ - 1) + p₀) * u₀]
  let CG : Fin 4 → ℝ := ![0, 0, p₀, (p₀ / (γ - 1) + p₀) * v₀]
  have hU : ∀ τ y c, eulerConsVec2D γ (entropyWave2D u₀ v₀ p₀ τ y) c =
      A c * (entropyWave2D u₀ v₀ 0 τ y).rho + B c := fun τ y c ↦ by
    fin_cases c <;> simp [A, B, entropyWave2D_def, totalEnergy2D_def] <;> ring
  have hF : ∀ τ y c, fluxFPrim2D γ (entropyWave2D u₀ v₀ p₀ τ y) c =
      (A c * u₀) * (entropyWave2D u₀ v₀ 0 τ y).rho + CF c := fun τ y c ↦ by
    fin_cases c <;> simp [A, CF, entropyWave2D_def, totalEnergy2D_def] <;> ring
  have hG : ∀ τ y c, fluxGPrim2D γ (entropyWave2D u₀ v₀ p₀ τ y) c =
      (A c * v₀) * (entropyWave2D u₀ v₀ 0 τ y).rho + CG c := fun τ y c ↦ by
    fin_cases c <;> simp [A, CG, entropyWave2D_def, totalEnergy2D_def] <;> ring
  have hdt : ∀ t x c, HasDerivAt (fun τ ↦ eulerConsVec2D γ (entropyWave2D u₀ v₀ p₀ τ x) c)
      (A c * -(Real.pi * (u₀ + v₀) * Real.cos (2 * Real.pi * (x 0 + x 1 - (u₀ + v₀) * t)))) t :=
    fun t x c ↦ by
      simp_rw [hU _ x c]
      exact ((hasDerivAt_entropyWave2D_rho_time u₀ v₀ t x).const_mul (A c)).add_const _
  let Lsum := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0 +
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1
  have hdxF : ∀ t x c, HasFDerivAt (fun y ↦ fluxFPrim2D γ (entropyWave2D u₀ v₀ p₀ t y) c)
      ((A c * u₀) • ((Real.pi * Real.cos (2 * Real.pi * (x 0 + x 1 - (u₀ + v₀) * t))) • Lsum)) x :=
    fun t x c ↦ by
      simp_rw [hF t _ c]
      exact ((hasFDerivAt_entropyWave2D_rho_space u₀ v₀ t x).const_mul (A c * u₀)).add_const _
  have hdxG : ∀ t x c, HasFDerivAt (fun y ↦ fluxGPrim2D γ (entropyWave2D u₀ v₀ p₀ t y) c)
      ((A c * v₀) • ((Real.pi * Real.cos (2 * Real.pi * (x 0 + x 1 - (u₀ + v₀) * t))) • Lsum)) x :=
    fun t x c ↦ by
      simp_rw [hG t _ c]
      exact ((hasFDerivAt_entropyWave2D_rho_space u₀ v₀ t x).const_mul (A c * v₀)).add_const _
  refine ⟨fun t _ x _ c ↦ (hdt t x c).differentiableAt,
    fun t _ x _ c ↦ (hdxF t x c).differentiableAt,
    fun t _ x _ c ↦ (hdxG t x c).differentiableAt, fun t _ x _ c ↦ ?_⟩
  rw [(hdt t x c).deriv, (hdxF t x c).fderiv, (hdxG t x c).fderiv]
  simp only [smul_apply, add_apply, ContinuousLinearMap.proj_apply, Lsum, Pi.single_eq_same,
    Pi.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0),
    Pi.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1), smul_eq_mul]
  ring

/-- `entropyWave2D u₀ v₀ p₀` satisfies `IsWeakEuler2D γ Ω` on every spatial domain $\Omega$
(including both bounded `unitSquare2D = (0, 1)^2` and `Set.univ`). -/
theorem isWeakEuler2D_entropyWave2D (γ : ℝ) (Ω : Set (Fin 2 → ℝ)) (u₀ v₀ p₀ : ℝ) :
    IsWeakEuler2D γ Ω (entropyWave2D u₀ v₀ p₀ 0) (entropyWave2D u₀ v₀ p₀) :=
  isWeakEuler2D_of_classical (contDiff_entropyWave2D u₀ v₀ p₀)
    (isClassicalEuler2D_entropyWave2D γ Ω u₀ v₀ p₀)

/-- Intended-domain non-constancy and non-stationary time evolution of the concrete physical
moving solution `entropyWave2D 1 (1 / 2) 1` inside the bounded outflow domain
`unitSquare2D = (0, 1)^2`. -/
theorem entropyWave2D_nonconstant_on_unitSquare2D :
    (![(1 / 8 : ℝ), 1 / 8] ∈ unitSquare2D) ∧
      (![(3 / 8 : ℝ), 3 / 8] ∈ unitSquare2D) ∧
      (![(1 / 4 : ℝ), 1 / 4] ∈ unitSquare2D) ∧
      (∀ t x, (entropyWave2D 1 (1 / 2) 1 t x).IsPhysical) ∧
      IsClassicalEuler2D idealGasGamma unitSquare2D (entropyWave2D 1 (1 / 2) 1) ∧
      IsWeakEuler2D idealGasGamma unitSquare2D
        (entropyWave2D 1 (1 / 2) 1 0) (entropyWave2D 1 (1 / 2) 1) ∧
      entropyWave2D 1 (1 / 2) 1 0 ![(1 / 8 : ℝ), 1 / 8] ≠
        entropyWave2D 1 (1 / 2) 1 0 ![(3 / 8 : ℝ), 3 / 8] ∧
      deriv (fun τ ↦ (entropyWave2D 1 (1 / 2) 1 τ ![(1 / 4 : ℝ), 1 / 4]).rho) (1 / 3) ≠ 0 := by
  refine ⟨by simp [mem_unitSquare2D_iff]; norm_num, by simp [mem_unitSquare2D_iff]; norm_num,
    by simp [mem_unitSquare2D_iff]; norm_num, fun t x ↦ isPhysical_entropyWave2D one_pos t x,
    isClassicalEuler2D_entropyWave2D _ _ _ _ _, isWeakEuler2D_entropyWave2D _ _ _ _ _, ?_, ?_⟩
  · intro h
    have hρ := congrArg EulerPrim2D.rho h
    simp only [entropyWave2D_def, Matrix.cons_val_zero, Matrix.cons_val_one] at hρ
    have h1 : (2 : ℝ) * Real.pi * (1 / 8 + 1 / 8 - (1 + 1 / 2) * 0) = Real.pi / 2 := by ring
    have h2 : (2 : ℝ) * Real.pi * (3 / 8 + 3 / 8 - (1 + 1 / 2) * 0) = Real.pi / 2 + Real.pi := by
      ring
    rw [h1, h2, Real.sin_add_pi, Real.sin_pi_div_two] at hρ; linarith
  · have hdt := hasDerivAt_entropyWave2D_rho_time 1 (1 / 2) (1 / 3) ![(1 / 4 : ℝ), 1 / 4]
    have heq : (fun τ ↦ (entropyWave2D 1 (1 / 2) 1 τ ![(1 / 4 : ℝ), 1 / 4]).rho) =
        fun τ ↦ (entropyWave2D 1 (1 / 2) 0 τ ![(1 / 4 : ℝ), 1 / 4]).rho := rfl
    rw [heq, hdt.deriv]
    have harg : (2 : ℝ) * Real.pi * (![(1 / 4 : ℝ), 1 / 4] 0 + ![(1 / 4 : ℝ), 1 / 4] 1 -
        (1 + 1 / 2) * (1 / 3)) = 0 := by simp; ring
    rw [harg, Real.cos_zero]
    linarith [Real.pi_pos]

end Euler

end Papers.arxiv_2606_18221
