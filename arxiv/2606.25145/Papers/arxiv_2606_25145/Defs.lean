module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. M. Escobar-Ruiz, R. Azuaje, "Nonlinear
   Lissajous orbits and particular superintegrability", arXiv:2606.25145 (v2),
   https://arxiv.org/abs/2606.25145. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Geometry.Symplectic.Hamiltonian.Standard

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.LinearCombination

/-!
# Shared Phase Space, Hamiltonians, and Global Partial-Energy Integrals

Foundations (under standard Lean axioms) for the 2D separable polynomial oscillator family
`H^{(N)}(x, y, p_x, p_y) = (p_x^2 + p_y^2)/(2m) + (x^{2N} + A y^{2N})/2` on canonical symplectic
phase space `EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)` equipped with
`TauCeti.stdSymplecticForm`.

## Main declarations

- `Papers.arxiv_2606_25145.PhaseSpace`, `phasePoint`, `posX`, `posY`, `momX`, `momY`: canonical
  4D phase-space coordinates `(x, y, p_x, p_y)`.
- `Papers.arxiv_2606_25145.anisoPowerHamiltonian`, `partialEnergyX`, `partialEnergyY`,
  `angularMomentum`: the Hamiltonian `H^{(N)}`, partial energies `H_x^{(N)}`, `H_y^{(N)}`, and
  angular momentum `L_z`.
- `Papers.arxiv_2606_25145.IsHamiltonianTrajectory`, `isHamiltonianTrajectory_iff`,
  `secondDeriv_posX_of_trajectory`, `secondDeriv_posY_of_trajectory`,
  `trajectory_unique_of_eq_zero`: Hamilton's first-order and second-order equations of motion and
  global trajectory uniqueness on invariant energy sublevels.
- `Papers.arxiv_2606_25145.poissonBracket_anisoPowerHamiltonian_partialEnergyX`,
  `poissonBracket_anisoPowerHamiltonian_partialEnergyY`,
  `poissonBracket_partialEnergyX_partialEnergyY`: global Liouville involution of the partial
  energies.
- `Papers.arxiv_2606_25145.poissonBracket_anisoPowerHamiltonian_angularMomentum`,
  `poissonBracket_anisoPowerHamiltonian_one_angularMomentum_ne_zero`,
  `diagPos_invariant_of_trajectory`, `diagNeg_invariant_of_trajectory`: angular momentum bracket
  `{H^{(N)}, L_z}`, its non-vanishing for `N ≥ 2`, and invariance of the diagonal lines
  `x = ±y, p_x = ±p_y`.

## Source correspondence

From `arXiv:2606.25145v2` (`main.tex`):
- Eq. (1) / `\label{eq:generalH}`, `\label{eq:Hxy_gen}`:
  `anisoPowerHamiltonian`, `partialEnergyX`, `partialEnergyY`, `anisoPowerHamiltonian_eq_add`.
- Section 4.1:
  `isHamiltonianTrajectory_iff`, `secondDeriv_posX_of_trajectory`, `secondDeriv_posY_of_trajectory`,
  `deriv_posX_sq_of_trajectory`, `deriv_posY_sq_of_trajectory`, `abs_posX_le_turningPoint`,
  `abs_posY_le_turningPoint`.
- Eq. `\label{eq:H_Lz_quartic_correct}`,
  `\label{eq:HLz_general_correct}`: `angularMomentum`,
  `poissonBracket_anisoPowerHamiltonian_angularMomentum`,
  `poissonBracket_anisoPowerHamiltonian_one_angularMomentum`,
  `poissonBracket_anisoPowerHamiltonian_one_angularMomentum_ne_zero`,
  `diagPos_invariant_of_trajectory`, `diagNeg_invariant_of_trajectory`.

## Formalization Notes

None for the definitions and identities in this module.
-/

public section

namespace Papers.arxiv_2606_25145

open TauCeti
open scoped InnerProductSpace

/-- Canonical 4-dimensional symplectic phase space `ℝ² × ℝ²` for positions `(x, y)` and
conjugate momenta `(p_x, p_y)`. -/
abbrev PhaseSpace : Type := EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)

/-- Construct a point of `PhaseSpace` from planar coordinates `(x, y, p_x, p_y)`. -/
def phasePoint (x y px py : ℝ) : PhaseSpace :=
  (WithLp.toLp 2 ![x, y], WithLp.toLp 2 ![px, py])

/-- Unfolding lemma for `phasePoint`. -/
theorem phasePoint_def (x y px py : ℝ) :
    phasePoint x y px py = (WithLp.toLp 2 ![x, y], WithLp.toLp 2 ![px, py]) := by
  rw [phasePoint]

/-- First configuration coordinate `x`. -/
def posX (z : PhaseSpace) : ℝ := z.1.ofLp 0

/-- Second configuration coordinate `y`. -/
def posY (z : PhaseSpace) : ℝ := z.1.ofLp 1

/-- First momentum coordinate `p_x`. -/
def momX (z : PhaseSpace) : ℝ := z.2.ofLp 0

/-- Second momentum coordinate `p_y`. -/
def momY (z : PhaseSpace) : ℝ := z.2.ofLp 1

/-- Unfolding lemma for `posX`. -/
theorem posX_def (z : PhaseSpace) : posX z = z.1.ofLp 0 := by
  rw [posX]

/-- Unfolding lemma for `posY`. -/
theorem posY_def (z : PhaseSpace) : posY z = z.1.ofLp 1 := by
  rw [posY]

/-- Unfolding lemma for `momX`. -/
theorem momX_def (z : PhaseSpace) : momX z = z.2.ofLp 0 := by
  rw [momX]

/-- Unfolding lemma for `momY`. -/
theorem momY_def (z : PhaseSpace) : momY z = z.2.ofLp 1 := by
  rw [momY]

@[simp, grind =]
theorem posX_phasePoint (x y px py : ℝ) : posX (phasePoint x y px py) = x := by
  rw [posX_def, phasePoint_def]; rfl

@[simp, grind =]
theorem posY_phasePoint (x y px py : ℝ) : posY (phasePoint x y px py) = y := by
  rw [posY_def, phasePoint_def]; rfl

@[simp, grind =]
theorem momX_phasePoint (x y px py : ℝ) : momX (phasePoint x y px py) = px := by
  rw [momX_def, phasePoint_def]; rfl

@[simp, grind =]
theorem momY_phasePoint (x y px py : ℝ) : momY (phasePoint x y px py) = py := by
  rw [momY_def, phasePoint_def]; rfl

@[simp]
theorem posX_sub (z w : PhaseSpace) : posX (z - w) = posX z - posX w := by
  rw [posX_def, posX_def, posX_def]; rfl

@[simp]
theorem posY_sub (z w : PhaseSpace) : posY (z - w) = posY z - posY w := by
  rw [posY_def, posY_def, posY_def]; rfl

@[simp]
theorem momX_sub (z w : PhaseSpace) : momX (z - w) = momX z - momX w := by
  rw [momX_def, momX_def, momX_def]; rfl

@[simp]
theorem momY_sub (z w : PhaseSpace) : momY (z - w) = momY z - momY w := by
  rw [momY_def, momY_def, momY_def]; rfl

/-- Every point of `PhaseSpace` reconstructs from its four coordinates. -/
@[simp]
theorem phasePoint_coords (z : PhaseSpace) :
    phasePoint (posX z) (posY z) (momX z) (momY z) = z := by
  rw [phasePoint_def, posX_def, posY_def, momX_def, momY_def]
  ext i <;> fin_cases i <;> rfl

/-- Extensionality of `PhaseSpace` in coordinates `(x, y, p_x, p_y)`. -/
theorem phasePoint_ext {z w : PhaseSpace}
    (hx : posX z = posX w) (hy : posY z = posY w)
    (hpx : momX z = momX w) (hpy : momY z = momY w) : z = w := by
  rw [← phasePoint_coords z, ← phasePoint_coords w, hx, hy, hpx, hpy]

/-- Coordinate equality characterization for `phasePoint`. -/
@[simp]
theorem phasePoint_eq_iff (x₁ y₁ px₁ py₁ x₂ y₂ px₂ py₂ : ℝ) :
    phasePoint x₁ y₁ px₁ py₁ = phasePoint x₂ y₂ px₂ py₂ ↔
      x₁ = x₂ ∧ y₁ = y₂ ∧ px₁ = px₂ ∧ py₁ = py₂ := by
  constructor
  · intro h
    refine ⟨?_, ?_, ?_, ?_⟩
    · simpa using congrArg posX h
    · simpa using congrArg posY h
    · simpa using congrArg momX h
    · simpa using congrArg momY h
  · rintro ⟨rfl, rfl, rfl, rfl⟩
    rfl

/-- Coordinatewise subtraction of `phasePoint`. -/
theorem phasePoint_sub (x₁ y₁ px₁ py₁ x₂ y₂ px₂ py₂ : ℝ) :
    phasePoint x₁ y₁ px₁ py₁ - phasePoint x₂ y₂ px₂ py₂ =
      phasePoint (x₁ - x₂) (y₁ - y₂) (px₁ - px₂) (py₁ - py₂) := by
  apply phasePoint_ext <;> simp

/-- `posX` as a continuous linear projection on `PhaseSpace`. -/
noncomputable def posXCLM : PhaseSpace →L[ℝ] ℝ :=
  (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).comp (ContinuousLinearMap.fst ℝ _ _)

/-- `posY` as a continuous linear projection on `PhaseSpace`. -/
noncomputable def posYCLM : PhaseSpace →L[ℝ] ℝ :=
  (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).comp (ContinuousLinearMap.fst ℝ _ _)

/-- `momX` as a continuous linear projection on `PhaseSpace`. -/
noncomputable def momXCLM : PhaseSpace →L[ℝ] ℝ :=
  (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).comp (ContinuousLinearMap.snd ℝ _ _)

/-- `momY` as a continuous linear projection on `PhaseSpace`. -/
noncomputable def momYCLM : PhaseSpace →L[ℝ] ℝ :=
  (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).comp (ContinuousLinearMap.snd ℝ _ _)

@[simp]
theorem posXCLM_apply (z : PhaseSpace) : posXCLM z = posX z := by
  rw [posXCLM, posX_def]; rfl

@[simp]
theorem posYCLM_apply (z : PhaseSpace) : posYCLM z = posY z := by
  rw [posYCLM, posY_def]; rfl

@[simp]
theorem momXCLM_apply (z : PhaseSpace) : momXCLM z = momX z := by
  rw [momXCLM, momX_def]; rfl

@[simp]
theorem momYCLM_apply (z : PhaseSpace) : momYCLM z = momY z := by
  rw [momYCLM, momY_def]; rfl

/-- `HasFDerivAt` for `posX`. -/
theorem hasFDerivAt_posX (z : PhaseSpace) : HasFDerivAt posX posXCLM z := by
  have h : posX = (posXCLM : PhaseSpace → ℝ) := funext fun w ↦ (posXCLM_apply w).symm
  rw [h]
  exact posXCLM.hasFDerivAt

/-- `HasFDerivAt` for `posY`. -/
theorem hasFDerivAt_posY (z : PhaseSpace) : HasFDerivAt posY posYCLM z := by
  have h : posY = (posYCLM : PhaseSpace → ℝ) := funext fun w ↦ (posYCLM_apply w).symm
  rw [h]
  exact posYCLM.hasFDerivAt

/-- `HasFDerivAt` for `momX`. -/
theorem hasFDerivAt_momX (z : PhaseSpace) : HasFDerivAt momX momXCLM z := by
  have h : momX = (momXCLM : PhaseSpace → ℝ) := funext fun w ↦ (momXCLM_apply w).symm
  rw [h]
  exact momXCLM.hasFDerivAt

/-- `HasFDerivAt` for `momY`. -/
theorem hasFDerivAt_momY (z : PhaseSpace) : HasFDerivAt momY momYCLM z := by
  have h : momY = (momYCLM : PhaseSpace → ℝ) := funext fun w ↦ (momYCLM_apply w).symm
  rw [h]
  exact momYCLM.hasFDerivAt

/-- Coordinate differentiability rule along a curve `t ↦ phasePoint (x t) (y t) (px t) (py t)`. -/
theorem hasDerivAt_phasePoint {x y px py : ℝ → ℝ} {x' y' px' py' t : ℝ}
    (hx : HasDerivAt x x' t) (hy : HasDerivAt y y' t)
    (hpx : HasDerivAt px px' t) (hpy : HasDerivAt py py' t) :
    HasDerivAt (fun s ↦ phasePoint (x s) (y s) (px s) (py s))
      (phasePoint x' y' px' py') t := by
  have hp : ∀ (u v : ℝ → ℝ) (u' v' : ℝ),
      HasDerivAt u u' t → HasDerivAt v v' t →
      HasDerivAt (fun s ↦ WithLp.toLp 2 ![u s, v s]) (WithLp.toLp 2 ![u', v']) t := by
    intro u v u' v' hu hv
    have hpi : HasDerivAt (fun s ↦ ![u s, v s]) ![u', v'] t := by
      refine hasDerivAt_pi.2 fun i ↦ ?_
      fin_cases i
      · simpa using hu
      · simpa using hv
    let L : (Fin 2 → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
      (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).symm.toContinuousLinearMap
    exact L.hasFDerivAt.comp_hasDerivAt t hpi
  simp only [phasePoint_def]
  exact (hp x y x' y' hx hy).prodMk (hp px py px' py' hpx hpy)

/-- Extracting coordinate derivatives from a derivative of a curve in `PhaseSpace`. -/
theorem hasDerivAt_coords_of_phaseSpace {γ : ℝ → PhaseSpace} {v : PhaseSpace} {t : ℝ}
    (hγ : HasDerivAt γ v t) :
    HasDerivAt (posX ∘ γ) (posX v) t ∧ HasDerivAt (posY ∘ γ) (posY v) t ∧
      HasDerivAt (momX ∘ γ) (momX v) t ∧ HasDerivAt (momY ∘ γ) (momY v) t :=
  ⟨(hasFDerivAt_posX (γ t)).comp_hasDerivAt t hγ,
   (hasFDerivAt_posY (γ t)).comp_hasDerivAt t hγ,
   (hasFDerivAt_momX (γ t)).comp_hasDerivAt t hγ,
   (hasFDerivAt_momY (γ t)).comp_hasDerivAt t hγ⟩

/-- Express a linear functional given by partial derivatives `(ax, ay, bx, by)` in the canonical
`innerSL` coprod form consumed by `TauCeti.stdSymplecticForm_hamiltonianVectorField` and
`TauCeti.stdSymplecticForm_poissonBracket`. -/
theorem hasFDerivAt_of_partials {F : PhaseSpace → ℝ} {z : PhaseSpace} {ax ay bx by_ : ℝ}
    (hF : HasFDerivAt F
      (ax • posXCLM + ay • posYCLM + bx • momXCLM + by_ • momYCLM) z) :
    HasFDerivAt F
      ((innerSL ℝ (WithLp.toLp 2 ![ax, ay])).coprod
        (innerSL ℝ (WithLp.toLp 2 ![bx, by_]))) z := by
  refine hF.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
  simp only [ContinuousLinearMap.coprod_apply, innerSL_apply_apply,
    PiLp.inner_apply, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    RCLike.inner_apply, conj_trivial, add_apply, smul_apply,
    posXCLM_apply, posYCLM_apply, momXCLM_apply, momYCLM_apply,
    posX_def, posY_def, momX_def, momY_def, smul_eq_mul]
  ring

/-- The separable 2D polynomial oscillator Hamiltonian
`H^{(N)}(x, y, p_x, p_y) = (p_x^2 + p_y^2)/(2m) + (x^{2N} + A y^{2N})/2`. -/
noncomputable def anisoPowerHamiltonian (N : ℕ) (m A : ℝ) (z : PhaseSpace) : ℝ :=
  (momX z ^ 2 + momY z ^ 2) / (2 * m) + (posX z ^ (2 * N) + A * posY z ^ (2 * N)) / 2

/-- Unfolding lemma for `anisoPowerHamiltonian`. -/
theorem anisoPowerHamiltonian_def (N : ℕ) (m A : ℝ) (z : PhaseSpace) :
    anisoPowerHamiltonian N m A z =
      (momX z ^ 2 + momY z ^ 2) / (2 * m) + (posX z ^ (2 * N) + A * posY z ^ (2 * N)) / 2 := by
  rw [anisoPowerHamiltonian]

@[simp]
theorem anisoPowerHamiltonian_phasePoint (N : ℕ) (m A x y px py : ℝ) :
    anisoPowerHamiltonian N m A (phasePoint x y px py) =
      (px ^ 2 + py ^ 2) / (2 * m) + (x ^ (2 * N) + A * y ^ (2 * N)) / 2 := by
  rw [anisoPowerHamiltonian_def, posX_phasePoint, posY_phasePoint,
    momX_phasePoint, momY_phasePoint]

/-- Partial energy in the `x`-coordinate: `H_x^{(N)} = p_x^2/(2m) + x^{2N}/2`. -/
noncomputable def partialEnergyX (N : ℕ) (m : ℝ) (z : PhaseSpace) : ℝ :=
  momX z ^ 2 / (2 * m) + posX z ^ (2 * N) / 2

/-- Unfolding lemma for `partialEnergyX`. -/
theorem partialEnergyX_def (N : ℕ) (m : ℝ) (z : PhaseSpace) :
    partialEnergyX N m z = momX z ^ 2 / (2 * m) + posX z ^ (2 * N) / 2 := by
  rw [partialEnergyX]

@[simp]
theorem partialEnergyX_phasePoint (N : ℕ) (m x y px py : ℝ) :
    partialEnergyX N m (phasePoint x y px py) = px ^ 2 / (2 * m) + x ^ (2 * N) / 2 := by
  rw [partialEnergyX_def, posX_phasePoint, momX_phasePoint]

/-- Partial energy in the `y`-coordinate: `H_y^{(N)} = p_y^2/(2m) + A y^{2N}/2`. -/
noncomputable def partialEnergyY (N : ℕ) (m A : ℝ) (z : PhaseSpace) : ℝ :=
  momY z ^ 2 / (2 * m) + A * posY z ^ (2 * N) / 2

/-- Unfolding lemma for `partialEnergyY`. -/
theorem partialEnergyY_def (N : ℕ) (m A : ℝ) (z : PhaseSpace) :
    partialEnergyY N m A z = momY z ^ 2 / (2 * m) + A * posY z ^ (2 * N) / 2 := by
  rw [partialEnergyY]

@[simp]
theorem partialEnergyY_phasePoint (N : ℕ) (m A x y px py : ℝ) :
    partialEnergyY N m A (phasePoint x y px py) = py ^ 2 / (2 * m) + A * y ^ (2 * N) / 2 := by
  rw [partialEnergyY_def, posY_phasePoint, momY_phasePoint]

/-- Separability decomposition `H^{(N)} = H_x^{(N)} + H_y^{(N)}`. -/
theorem anisoPowerHamiltonian_eq_add (N : ℕ) (m A : ℝ) (z : PhaseSpace) :
    anisoPowerHamiltonian N m A z = partialEnergyX N m z + partialEnergyY N m A z := by
  rw [anisoPowerHamiltonian_def, partialEnergyX_def, partialEnergyY_def]
  ring

/-- Planar angular momentum `L_z = x p_y - y p_x`. -/
def angularMomentum (z : PhaseSpace) : ℝ := posX z * momY z - posY z * momX z

/-- Unfolding lemma for `angularMomentum`. -/
theorem angularMomentum_def (z : PhaseSpace) :
    angularMomentum z = posX z * momY z - posY z * momX z := by
  rw [angularMomentum]

@[simp]
theorem angularMomentum_phasePoint (x y px py : ℝ) :
    angularMomentum (phasePoint x y px py) = x * py - y * px := by
  rw [angularMomentum_def, posX_phasePoint, posY_phasePoint, momX_phasePoint, momY_phasePoint]

/-- Fréchet derivative of `partialEnergyX` in `innerSL` coprod form. -/
theorem hasFDerivAt_partialEnergyX (N : ℕ) (m : ℝ) (z : PhaseSpace) :
    HasFDerivAt (partialEnergyX N m)
      ((innerSL ℝ (WithLp.toLp 2 ![(N : ℝ) * posX z ^ (2 * N - 1), 0])).coprod
        (innerSL ℝ (WithLp.toLp 2 ![momX z / m, 0]))) z := by
  refine hasFDerivAt_of_partials ?_
  have hxpow : HasFDerivAt (fun w ↦ posX w ^ (2 * N) / 2)
      (((N : ℝ) * posX z ^ (2 * N - 1)) • posXCLM) z := by
    have h1 := ((hasFDerivAt_posX z).pow (2 * N)).const_mul (1 / 2 : ℝ)
    refine (h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun w ↦ by ring)).congr_fderiv
      (ContinuousLinearMap.ext fun v ↦ ?_)
    simp only [smul_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat]
    ring
  have hpxsq : HasFDerivAt (fun w ↦ momX w ^ 2 / (2 * m))
      ((momX z / m) • momXCLM) z := by
    have h1 := ((hasFDerivAt_momX z).pow 2).const_mul (1 / (2 * m))
    refine (h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun w ↦ by ring)).congr_fderiv
      (ContinuousLinearMap.ext fun v ↦ ?_)
    simp only [smul_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat]
    ring
  have hsum := hpxsq.add hxpow
  refine (hsum.congr_of_eventuallyEq (Filter.Eventually.of_forall fun w ↦ ?_)).congr_fderiv
    (ContinuousLinearMap.ext fun v ↦ ?_)
  · simp [partialEnergyX_def]
  · simp only [add_apply, smul_apply, smul_eq_mul, zero_mul, add_zero]
    ring

/-- Fréchet derivative of `partialEnergyY` in `innerSL` coprod form. -/
theorem hasFDerivAt_partialEnergyY (N : ℕ) (m A : ℝ) (z : PhaseSpace) :
    HasFDerivAt (partialEnergyY N m A)
      ((innerSL ℝ (WithLp.toLp 2 ![0, A * (N : ℝ) * posY z ^ (2 * N - 1)])).coprod
        (innerSL ℝ (WithLp.toLp 2 ![0, momY z / m]))) z := by
  refine hasFDerivAt_of_partials ?_
  have hypow : HasFDerivAt (fun w ↦ A * posY w ^ (2 * N) / 2)
      ((A * (N : ℝ) * posY z ^ (2 * N - 1)) • posYCLM) z := by
    have h1 := (((hasFDerivAt_posY z).pow (2 * N)).const_mul A).const_mul (1 / 2 : ℝ)
    refine (h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun w ↦ by ring)).congr_fderiv
      (ContinuousLinearMap.ext fun v ↦ ?_)
    simp only [smul_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat]
    ring
  have hpysq : HasFDerivAt (fun w ↦ momY w ^ 2 / (2 * m))
      ((momY z / m) • momYCLM) z := by
    have h1 := ((hasFDerivAt_momY z).pow 2).const_mul (1 / (2 * m))
    refine (h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun w ↦ by ring)).congr_fderiv
      (ContinuousLinearMap.ext fun v ↦ ?_)
    simp only [smul_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat]
    ring
  have hsum := hpysq.add hypow
  refine (hsum.congr_of_eventuallyEq (Filter.Eventually.of_forall fun w ↦ ?_)).congr_fderiv
    (ContinuousLinearMap.ext fun v ↦ ?_)
  · simp [partialEnergyY_def]
  · simp only [add_apply, smul_apply, smul_eq_mul, zero_mul, add_zero, zero_add]
    ring

/-- Fréchet derivative of `anisoPowerHamiltonian` in `innerSL` coprod form. -/
theorem hasFDerivAt_anisoPowerHamiltonian (N : ℕ) (m A : ℝ) (z : PhaseSpace) :
    HasFDerivAt (anisoPowerHamiltonian N m A)
      ((innerSL ℝ (WithLp.toLp 2
        ![(N : ℝ) * posX z ^ (2 * N - 1), A * (N : ℝ) * posY z ^ (2 * N - 1)])).coprod
        (innerSL ℝ (WithLp.toLp 2 ![momX z / m, momY z / m]))) z := by
  have hadd := (hasFDerivAt_partialEnergyX N m z).add (hasFDerivAt_partialEnergyY N m A z)
  refine (hadd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun w ↦ ?_)).congr_fderiv
    (ContinuousLinearMap.ext fun v ↦ ?_)
  · simp [anisoPowerHamiltonian_eq_add]
  · simp only [add_apply, ContinuousLinearMap.coprod_apply, innerSL_apply_apply,
      PiLp.inner_apply, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      RCLike.inner_apply, conj_trivial]
    ring

/-- Fréchet derivative of `angularMomentum` in `innerSL` coprod form. -/
theorem hasFDerivAt_angularMomentum (z : PhaseSpace) :
    HasFDerivAt angularMomentum
      ((innerSL ℝ (WithLp.toLp 2 ![momY z, -momX z])).coprod
        (innerSL ℝ (WithLp.toLp 2 ![-posY z, posX z]))) z := by
  refine hasFDerivAt_of_partials ?_
  have h1 := (hasFDerivAt_posX z).mul (hasFDerivAt_momY z)
  have h2 := (hasFDerivAt_posY z).mul (hasFDerivAt_momX z)
  have hsub := h1.sub h2
  refine (hsub.congr_of_eventuallyEq (Filter.Eventually.of_forall fun w ↦ ?_)).congr_fderiv
    (ContinuousLinearMap.ext fun v ↦ ?_)
  · simp [angularMomentum_def]
  · simp only [sub_apply, add_apply, smul_apply, smul_eq_mul]
    ring

/-- Explicit formula for the Hamiltonian vector field of `H^{(N)}` on `PhaseSpace`. -/
theorem hamiltonianVectorField_anisoPowerHamiltonian (N : ℕ) (m A : ℝ) (z : PhaseSpace) :
    (stdSymplecticForm (V := EuclideanSpace ℝ (Fin 2))).hamiltonianVectorField
        (anisoPowerHamiltonian N m A) z =
      phasePoint (momX z / m) (momY z / m)
        (-((N : ℝ) * posX z ^ (2 * N - 1))) (-(A * (N : ℝ) * posY z ^ (2 * N - 1))) := by
  rw [stdSymplecticForm_hamiltonianVectorField (hasFDerivAt_anisoPowerHamiltonian N m A z),
    phasePoint_def]
  ext i <;> fin_cases i <;> simp

/-- Predicate for a curve `γ : ℝ → PhaseSpace` to be a global integral curve of `H^{(N)}`. -/
def IsHamiltonianTrajectory (N : ℕ) (m A : ℝ) (γ : ℝ → PhaseSpace) : Prop :=
  ∀ t : ℝ, HasDerivAt γ
    ((stdSymplecticForm (V := EuclideanSpace ℝ (Fin 2))).hamiltonianVectorField
      (anisoPowerHamiltonian N m A) (γ t)) t

/-- Unfolding lemma for `IsHamiltonianTrajectory`. -/
theorem isHamiltonianTrajectory_def (N : ℕ) (m A : ℝ) (γ : ℝ → PhaseSpace) :
    IsHamiltonianTrajectory N m A γ =
      (∀ t : ℝ, HasDerivAt γ
        ((stdSymplecticForm (V := EuclideanSpace ℝ (Fin 2))).hamiltonianVectorField
          (anisoPowerHamiltonian N m A) (γ t)) t) := by
  rw [IsHamiltonianTrajectory]

/-- Characterization of `IsHamiltonianTrajectory` by Hamilton's four scalar ODEs:
`x' = p_x / m`, `y' = p_y / m`, `p_x' = -N x^{2N-1}`, `p_y' = -A N y^{2N-1}`. -/
theorem isHamiltonianTrajectory_iff {N : ℕ} {m A : ℝ} {γ : ℝ → PhaseSpace} :
    IsHamiltonianTrajectory N m A γ ↔
      (∀ t : ℝ, HasDerivAt (posX ∘ γ) (momX (γ t) / m) t) ∧
      (∀ t : ℝ, HasDerivAt (posY ∘ γ) (momY (γ t) / m) t) ∧
      (∀ t : ℝ, HasDerivAt (momX ∘ γ) (-((N : ℝ) * posX (γ t) ^ (2 * N - 1))) t) ∧
      (∀ t : ℝ, HasDerivAt (momY ∘ γ) (-(A * (N : ℝ) * posY (γ t) ^ (2 * N - 1))) t) := by
  rw [isHamiltonianTrajectory_def]
  constructor
  · intro hγ
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro t
      have ht := (hasDerivAt_coords_of_phaseSpace (hγ t)).1
      rwa [hamiltonianVectorField_anisoPowerHamiltonian, posX_phasePoint] at ht
    · intro t
      have ht := (hasDerivAt_coords_of_phaseSpace (hγ t)).2.1
      rwa [hamiltonianVectorField_anisoPowerHamiltonian, posY_phasePoint] at ht
    · intro t
      have ht := (hasDerivAt_coords_of_phaseSpace (hγ t)).2.2.1
      rwa [hamiltonianVectorField_anisoPowerHamiltonian, momX_phasePoint] at ht
    · intro t
      have ht := (hasDerivAt_coords_of_phaseSpace (hγ t)).2.2.2
      rwa [hamiltonianVectorField_anisoPowerHamiltonian, momY_phasePoint] at ht
  · rintro ⟨hx, hy, hpx, hpy⟩ t
    rw [hamiltonianVectorField_anisoPowerHamiltonian]
    have hcomp := hasDerivAt_phasePoint (hx t) (hy t) (hpx t) (hpy t)
    simpa only [Function.comp_def, phasePoint_coords] using hcomp

/-- Second-order `x`-ODE along a Hamiltonian trajectory: `x'' = -(N/m) x^{2N-1}`. -/
theorem secondDeriv_posX_of_trajectory {N : ℕ} {m A : ℝ} {γ : ℝ → PhaseSpace}
    (hγ : IsHamiltonianTrajectory N m A γ) (t : ℝ) :
    HasDerivAt (deriv (posX ∘ γ)) (-((N : ℝ) / m) * posX (γ t) ^ (2 * N - 1)) t := by
  obtain ⟨hx, _, hpx, _⟩ := isHamiltonianTrajectory_iff.1 hγ
  have hderiv : deriv (posX ∘ γ) = fun s ↦ momX (γ s) / m :=
    funext fun s ↦ (hx s).deriv
  rw [hderiv]
  refine (((hpx t).const_mul m⁻¹).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun s ↦ by dsimp; ring)).congr_deriv (by ring)

/-- Second-order `y`-ODE along a Hamiltonian trajectory: `y'' = -(AN/m) y^{2N-1}`. -/
theorem secondDeriv_posY_of_trajectory {N : ℕ} {m A : ℝ} {γ : ℝ → PhaseSpace}
    (hγ : IsHamiltonianTrajectory N m A γ) (t : ℝ) :
    HasDerivAt (deriv (posY ∘ γ)) (-(A * (N : ℝ) / m) * posY (γ t) ^ (2 * N - 1)) t := by
  obtain ⟨_, hy, _, hpy⟩ := isHamiltonianTrajectory_iff.1 hγ
  have hderiv : deriv (posY ∘ γ) = fun s ↦ momY (γ s) / m :=
    funext fun s ↦ (hy s).deriv
  rw [hderiv]
  refine (((hpy t).const_mul m⁻¹).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun s ↦ by dsimp; ring)).congr_deriv (by ring)

/-- Poisson involution `{H^{(N)}, H_x^{(N)}} = 0` identically on phase space. -/
theorem poissonBracket_anisoPowerHamiltonian_partialEnergyX
    (N : ℕ) (m A : ℝ) (z : PhaseSpace) :
    (stdSymplecticForm (V := EuclideanSpace ℝ (Fin 2))).poissonBracket
      (anisoPowerHamiltonian N m A) (partialEnergyX N m) z = 0 := by
  rw [stdSymplecticForm_poissonBracket
    (hasFDerivAt_anisoPowerHamiltonian N m A z) (hasFDerivAt_partialEnergyX N m z)]
  simp only [PiLp.inner_apply, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    RCLike.inner_apply, conj_trivial]
  ring

/-- Poisson involution `{H^{(N)}, H_y^{(N)}} = 0` identically on phase space. -/
theorem poissonBracket_anisoPowerHamiltonian_partialEnergyY
    (N : ℕ) (m A : ℝ) (z : PhaseSpace) :
    (stdSymplecticForm (V := EuclideanSpace ℝ (Fin 2))).poissonBracket
      (anisoPowerHamiltonian N m A) (partialEnergyY N m A) z = 0 := by
  rw [stdSymplecticForm_poissonBracket
    (hasFDerivAt_anisoPowerHamiltonian N m A z) (hasFDerivAt_partialEnergyY N m A z)]
  simp only [PiLp.inner_apply, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    RCLike.inner_apply, conj_trivial]
  ring

/-- Poisson involution `{H_x^{(N)}, H_y^{(N)}} = 0` identically on phase space. -/
theorem poissonBracket_partialEnergyX_partialEnergyY
    (N : ℕ) (m A : ℝ) (z : PhaseSpace) :
    (stdSymplecticForm (V := EuclideanSpace ℝ (Fin 2))).poissonBracket
      (partialEnergyX N m) (partialEnergyY N m A) z = 0 := by
  rw [stdSymplecticForm_poissonBracket
    (hasFDerivAt_partialEnergyX N m z) (hasFDerivAt_partialEnergyY N m A z)]
  simp only [PiLp.inner_apply, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    RCLike.inner_apply, conj_trivial]
  ring

/-- Along any Hamiltonian trajectory of `H^{(N)}`, the time derivative of an observable `F`
equals `-{H^{(N)}, F}`. -/
theorem hasDerivAt_comp_trajectory_eq_neg_poissonBracket {N : ℕ} {m A : ℝ}
    {γ : ℝ → PhaseSpace} {F : PhaseSpace → ℝ} {t : ℝ}
    (hγ : IsHamiltonianTrajectory N m A γ) (hF : DifferentiableAt ℝ F (γ t)) :
    HasDerivAt (F ∘ γ)
      (-((stdSymplecticForm (V := EuclideanSpace ℝ (Fin 2))).poissonBracket
        (anisoPowerHamiltonian N m A) F (γ t))) t := by
  rw [SymplecticForm.poissonBracket_eq_neg_fderiv, neg_neg]
  exact hF.hasFDerivAt.comp_hasDerivAt t (hγ t)

/-- Conservation of `H_x^{(N)}` along every Hamiltonian trajectory. -/
theorem partialEnergyX_const_of_trajectory {N : ℕ} {m A : ℝ} {γ : ℝ → PhaseSpace}
    (hγ : IsHamiltonianTrajectory N m A γ) (t : ℝ) :
    partialEnergyX N m (γ t) = partialEnergyX N m (γ 0) := by
  have hd : ∀ s : ℝ, HasDerivAt (partialEnergyX N m ∘ γ) 0 s := fun s ↦ by
    have h0 := hasDerivAt_comp_trajectory_eq_neg_poissonBracket hγ
      (hasFDerivAt_partialEnergyX N m (γ s)).differentiableAt
    rwa [poissonBracket_anisoPowerHamiltonian_partialEnergyX, neg_zero] at h0
  exact is_const_of_deriv_eq_zero (fun s ↦ (hd s).differentiableAt) (fun s ↦ (hd s).deriv) t 0

/-- Conservation of `H_y^{(N)}` along every Hamiltonian trajectory. -/
theorem partialEnergyY_const_of_trajectory {N : ℕ} {m A : ℝ} {γ : ℝ → PhaseSpace}
    (hγ : IsHamiltonianTrajectory N m A γ) (t : ℝ) :
    partialEnergyY N m A (γ t) = partialEnergyY N m A (γ 0) := by
  have hd : ∀ s : ℝ, HasDerivAt (partialEnergyY N m A ∘ γ) 0 s := fun s ↦ by
    have h0 := hasDerivAt_comp_trajectory_eq_neg_poissonBracket hγ
      (hasFDerivAt_partialEnergyY N m A (γ s)).differentiableAt
    rwa [poissonBracket_anisoPowerHamiltonian_partialEnergyY, neg_zero] at h0
  exact is_const_of_deriv_eq_zero (fun s ↦ (hd s).differentiableAt) (fun s ↦ (hd s).deriv) t 0

/-- Conservation of total energy `H^{(N)}` along every Hamiltonian trajectory. -/
theorem anisoPowerHamiltonian_const_of_trajectory {N : ℕ} {m A : ℝ} {γ : ℝ → PhaseSpace}
    (hγ : IsHamiltonianTrajectory N m A γ) (t : ℝ) :
    anisoPowerHamiltonian N m A (γ t) = anisoPowerHamiltonian N m A (γ 0) := by
  simp only [anisoPowerHamiltonian_eq_add,
    partialEnergyX_const_of_trajectory hγ t, partialEnergyY_const_of_trajectory hγ t]

/-- First-order `x`-energy relation `x'(t)^2 = (2 E_x - x(t)^{2N}) / m` along a trajectory. -/
theorem deriv_posX_sq_of_trajectory {N : ℕ} {m A : ℝ} (hm : m ≠ 0) {γ : ℝ → PhaseSpace}
    (hγ : IsHamiltonianTrajectory N m A γ) (t : ℝ) :
    deriv (posX ∘ γ) t ^ 2 = (2 * partialEnergyX N m (γ 0) - posX (γ t) ^ (2 * N)) / m := by
  obtain ⟨hx, _, _, _⟩ := isHamiltonianTrajectory_iff.1 hγ
  have hEx := partialEnergyX_const_of_trajectory hγ t
  rw [partialEnergyX_def] at hEx
  rw [(hx t).deriv, ← hEx]
  field_simp
  ring

/-- First-order `y`-energy relation `y'(t)^2 = (2 E_y - A y(t)^{2N}) / m` along a trajectory. -/
theorem deriv_posY_sq_of_trajectory {N : ℕ} {m A : ℝ} (hm : m ≠ 0) {γ : ℝ → PhaseSpace}
    (hγ : IsHamiltonianTrajectory N m A γ) (t : ℝ) :
    deriv (posY ∘ γ) t ^ 2 = (2 * partialEnergyY N m A (γ 0) - A * posY (γ t) ^ (2 * N)) / m := by
  obtain ⟨_, hy, _, _⟩ := isHamiltonianTrajectory_iff.1 hγ
  have hEy := partialEnergyY_const_of_trajectory hγ t
  rw [partialEnergyY_def] at hEy
  rw [(hy t).deriv, ← hEy]
  field_simp
  ring

/-- Turning-point bound `|x(t)| ≤ (2 E_x)^{1/(2N)}` for `m > 0`, `N ≥ 1`, and `E_x ≥ 0`. -/
theorem abs_posX_le_turningPoint {N : ℕ} (hN : 1 ≤ N) {m A : ℝ} (hm : 0 < m)
    {γ : ℝ → PhaseSpace} (hγ : IsHamiltonianTrajectory N m A γ) (t : ℝ) :
    |posX (γ t)| ≤ (2 * partialEnergyX N m (γ 0)) ^ (1 / (2 * (N : ℝ))) := by
  have hEx := partialEnergyX_const_of_trajectory hγ t
  have hpow : posX (γ t) ^ (2 * N) ≤ 2 * partialEnergyX N m (γ 0) := by
    rw [← hEx, partialEnergyX_def]
    have hmom : 0 ≤ momX (γ t) ^ 2 / (2 * m) := div_nonneg (sq_nonneg _) (by positivity)
    linarith
  have h2N : (0 : ℝ) < 2 * (N : ℝ) := by positivity
  have habs_pow : |posX (γ t)| ^ (2 * N) ≤ 2 * partialEnergyX N m (γ 0) := by
    rwa [pow_mul, sq_abs, ← pow_mul]
  calc |posX (γ t)|
      = (|posX (γ t)| ^ (2 * N)) ^ (1 / (2 * (N : ℝ))) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg _), Nat.cast_mul, Nat.cast_ofNat,
          mul_one_div_cancel h2N.ne', Real.rpow_one]
    _ ≤ (2 * partialEnergyX N m (γ 0)) ^ (1 / (2 * (N : ℝ))) :=
        Real.rpow_le_rpow (pow_nonneg (abs_nonneg _) _) habs_pow (by positivity)

/-- Turning-point bound `|y(t)| ≤ (2 E_y / A)^{1/(2N)}` for `m > 0`, `A > 0`, `N ≥ 1`. -/
theorem abs_posY_le_turningPoint {N : ℕ} (hN : 1 ≤ N) {m A : ℝ} (hm : 0 < m) (hA : 0 < A)
    {γ : ℝ → PhaseSpace} (hγ : IsHamiltonianTrajectory N m A γ) (t : ℝ) :
    |posY (γ t)| ≤ (2 * partialEnergyY N m A (γ 0) / A) ^ (1 / (2 * (N : ℝ))) := by
  have hEy := partialEnergyY_const_of_trajectory hγ t
  have hpow : posY (γ t) ^ (2 * N) ≤ 2 * partialEnergyY N m A (γ 0) / A := by
    rw [← hEy, partialEnergyY_def, le_div_iff₀ hA]
    have hmom : 0 ≤ momY (γ t) ^ 2 / (2 * m) := div_nonneg (sq_nonneg _) (by positivity)
    linarith
  have h2N : (0 : ℝ) < 2 * (N : ℝ) := by positivity
  have habs_pow : |posY (γ t)| ^ (2 * N) ≤ 2 * partialEnergyY N m A (γ 0) / A := by
    rwa [pow_mul, sq_abs, ← pow_mul]
  calc |posY (γ t)|
      = (|posY (γ t)| ^ (2 * N)) ^ (1 / (2 * (N : ℝ))) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg _), Nat.cast_mul, Nat.cast_ofNat,
          mul_one_div_cancel h2N.ne', Real.rpow_one]
    _ ≤ (2 * partialEnergyY N m A (γ 0) / A) ^ (1 / (2 * (N : ℝ))) :=
        Real.rpow_le_rpow (pow_nonneg (abs_nonneg _) _) habs_pow (by positivity)

private lemma abs_coord_sub_le_norm (z w : PhaseSpace) :
    |posX z - posX w| ≤ ‖z - w‖ ∧ |posY z - posY w| ≤ ‖z - w‖ ∧
      |momX z - momX w| ≤ ‖z - w‖ ∧ |momY z - momY w| ≤ ‖z - w‖ := by
  have h1 : ‖z.1 - w.1‖ ≤ ‖z - w‖ := le_max_left _ _
  have h2 : ‖z.2 - w.2‖ ≤ ‖z - w‖ := le_max_right _ _
  have hpi : ∀ (u v : EuclideanSpace ℝ (Fin 2)) (i : Fin 2), |u.ofLp i - v.ofLp i| ≤ ‖u - v‖ :=
    fun u v i ↦ by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (u - v) i
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [posX_def, posX_def]; exact (hpi z.1 w.1 0).trans h1
  · rw [posY_def, posY_def]; exact (hpi z.1 w.1 1).trans h1
  · rw [momX_def, momX_def]; exact (hpi z.2 w.2 0).trans h2
  · rw [momY_def, momY_def]; exact (hpi z.2 w.2 1).trans h2

private lemma norm_phasePoint_le (x y px py : ℝ) :
    ‖phasePoint x y px py‖ ≤ |x| + |y| + |px| + |py| := by
  rw [phasePoint_def, Prod.norm_def]
  have hp : ∀ a b : ℝ, ‖WithLp.toLp 2 ![a, b]‖ ≤ |a| + |b| := fun a b ↦ by
    rw [EuclideanSpace.norm_eq]
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs,
      sq_abs]
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    nlinarith [abs_nonneg a, abs_nonneg b, sq_abs a, sq_abs b]
  refine max_le ?_ ?_
  · exact (hp x y).trans (by linarith [abs_nonneg px, abs_nonneg py])
  · exact (hp px py).trans (by linarith [abs_nonneg x, abs_nonneg y])

private lemma abs_pow_sub_pow_le :
    ∀ (k : ℕ) {R u v : ℝ}, 0 ≤ R → |u| ≤ R → |v| ≤ R →
      |u ^ k - v ^ k| ≤ (k : ℝ) * R ^ (k - 1) * |u - v|
  | 0, R, u, v, _, _, _ => by simp
  | 1, R, u, v, _, _, _ => by simp
  | k + 2, R, u, v, hR, hu, hv => by
    have ih := abs_pow_sub_pow_le (k + 1) hR hu hv
    simp only [Nat.add_sub_cancel] at ih
    have hpow : |u| ^ (k + 1) ≤ R ^ (k + 1) := pow_le_pow_left₀ (abs_nonneg _) hu _
    have hsplit : u ^ (k + 2) - v ^ (k + 2) =
        (u - v) * u ^ (k + 1) + v * (u ^ (k + 1) - v ^ (k + 1)) := by
      ring
    have hRmul : |v| * (((k + 1 : ℕ) : ℝ) * R ^ k * |u - v|) ≤
        ((k + 1 : ℕ) : ℝ) * R ^ (k + 1) * |u - v| := by
      calc |v| * (((k + 1 : ℕ) : ℝ) * R ^ k * |u - v|)
          ≤ R * (((k + 1 : ℕ) : ℝ) * R ^ k * |u - v|) :=
            mul_le_mul_of_nonneg_right hv (by positivity)
        _ = ((k + 1 : ℕ) : ℝ) * R ^ (k + 1) * |u - v| := by
            rw [pow_succ]; ring
    calc |u ^ (k + 2) - v ^ (k + 2)|
        = |(u - v) * u ^ (k + 1) + v * (u ^ (k + 1) - v ^ (k + 1))| := by rw [hsplit]
      _ ≤ |(u - v) * u ^ (k + 1)| + |v * (u ^ (k + 1) - v ^ (k + 1))| := abs_add_le _ _
      _ = |u - v| * |u| ^ (k + 1) + |v| * |u ^ (k + 1) - v ^ (k + 1)| := by
            rw [abs_mul, abs_mul, abs_pow]
      _ ≤ |u - v| * R ^ (k + 1) + |v| * (((k + 1 : ℕ) : ℝ) * R ^ k * |u - v|) := by
            gcongr
      _ ≤ |u - v| * R ^ (k + 1) + ((k + 1 : ℕ) : ℝ) * R ^ (k + 1) * |u - v| := by gcongr
      _ = ((k + 2 : ℕ) : ℝ) * R ^ (k + 2 - 1) * |u - v| := by
            have hsub : k + 2 - 1 = k + 1 := by omega
            rw [hsub]
            simp only [Nat.cast_add, Nat.cast_ofNat]
            ring

/-- Global uniqueness of trajectories of `H^{(N)}` with identical initial data at `t = 0`
for `N ≥ 1`, `m > 0`, and `A > 0`. -/
theorem trajectory_unique_of_eq_zero {N : ℕ} (hN : 1 ≤ N) {m A : ℝ} (hm : 0 < m) (hA : 0 < A)
    {γ₁ γ₂ : ℝ → PhaseSpace} (hγ₁ : IsHamiltonianTrajectory N m A γ₁)
    (hγ₂ : IsHamiltonianTrajectory N m A γ₂) (h0 : γ₁ 0 = γ₂ 0) :
    γ₁ = γ₂ := by
  let Rx : ℝ := (2 * partialEnergyX N m (γ₁ 0)) ^ (1 / (2 * (N : ℝ)))
  let Ry : ℝ := (2 * partialEnergyY N m A (γ₁ 0) / A) ^ (1 / (2 * (N : ℝ)))
  have hEx0 : 0 ≤ partialEnergyX N m (γ₁ 0) := by
    rw [partialEnergyX_def]
    exact add_nonneg (div_nonneg (sq_nonneg _) (by positivity))
      (div_nonneg (Even.pow_nonneg ⟨N, by omega⟩ _) zero_le_two)
  have hEy0 : 0 ≤ partialEnergyY N m A (γ₁ 0) := by
    rw [partialEnergyY_def]
    exact add_nonneg (div_nonneg (sq_nonneg _) (by positivity))
      (div_nonneg (mul_nonneg hA.le (Even.pow_nonneg ⟨N, by omega⟩ _)) zero_le_two)
  have hRx : 0 ≤ Rx := Real.rpow_nonneg (by positivity) _
  have hRy : 0 ≤ Ry := Real.rpow_nonneg (div_nonneg (by positivity) hA.le) _
  let R : ℝ := max Rx Ry
  have hR : 0 ≤ R := le_trans hRx (le_max_left _ _)
  let S : Set PhaseSpace := {z | |posX z| ≤ R ∧ |posY z| ≤ R}
  have hmem₁ : ∀ t : ℝ, γ₁ t ∈ S := fun t ↦
    ⟨(abs_posX_le_turningPoint hN hm hγ₁ t).trans (le_max_left _ _),
     (abs_posY_le_turningPoint hN hm hA hγ₁ t).trans (le_max_right _ _)⟩
  have hmem₂ : ∀ t : ℝ, γ₂ t ∈ S := fun t ↦ by
    have hx := abs_posX_le_turningPoint hN hm hγ₂ t
    have hy := abs_posY_le_turningPoint hN hm hA hγ₂ t
    rw [← h0] at hx hy
    exact ⟨hx.trans (le_max_left _ _), hy.trans (le_max_right _ _)⟩
  let X_H : PhaseSpace → PhaseSpace :=
    (stdSymplecticForm (V := EuclideanSpace ℝ (Fin 2))).hamiltonianVectorField
      (anisoPowerHamiltonian N m A)
  let K : ℝ := 2 / m + (1 + A) * (N : ℝ) * ((2 * N - 1 : ℕ) : ℝ) * R ^ (2 * N - 2)
  have hK : 0 ≤ K := by positivity
  have hLip : LipschitzOnWith K.toNNReal X_H S := by
    rw [lipschitzOnWith_iff_dist_le_mul]
    intro z₁ hz₁ z₂ hz₂
    rw [Real.coe_toNNReal K hK]
    simp only [X_H, hamiltonianVectorField_anisoPowerHamiltonian, dist_eq_norm, phasePoint_sub]
    obtain ⟨hcx, hcy, hcpx, hcpy⟩ := abs_coord_sub_le_norm z₁ z₂
    have hpowx := abs_pow_sub_pow_le (2 * N - 1) hR hz₁.1 hz₂.1
    have hpowy := abs_pow_sub_pow_le (2 * N - 1) hR hz₁.2 hz₂.2
    have h2N : (2 * N - 1) - 1 = 2 * N - 2 := rfl
    rw [h2N] at hpowx hpowy
    have hn1 : |momX z₁ / m - momX z₂ / m| ≤ (1 / m) * ‖z₁ - z₂‖ := by
      rw [← sub_div, abs_div, abs_of_pos hm, div_eq_inv_mul, one_div]
      exact mul_le_mul_of_nonneg_left hcpx (inv_nonneg.mpr hm.le)
    have hn2 : |momY z₁ / m - momY z₂ / m| ≤ (1 / m) * ‖z₁ - z₂‖ := by
      rw [← sub_div, abs_div, abs_of_pos hm, div_eq_inv_mul, one_div]
      exact mul_le_mul_of_nonneg_left hcpy (inv_nonneg.mpr hm.le)
    have hn3 :
        |-((N : ℝ) * posX z₁ ^ (2 * N - 1)) - -((N : ℝ) * posX z₂ ^ (2 * N - 1))| ≤
          (N : ℝ) * ((2 * N - 1 : ℕ) : ℝ) * R ^ (2 * N - 2) * ‖z₁ - z₂‖ := by
      have heq :
          -((N : ℝ) * posX z₁ ^ (2 * N - 1)) - -((N : ℝ) * posX z₂ ^ (2 * N - 1)) =
            -((N : ℝ) * (posX z₁ ^ (2 * N - 1) - posX z₂ ^ (2 * N - 1))) := by
        ring
      rw [heq, abs_neg, abs_mul, abs_of_nonneg (Nat.cast_nonneg N)]
      calc (N : ℝ) * |posX z₁ ^ (2 * N - 1) - posX z₂ ^ (2 * N - 1)|
          ≤ (N : ℝ) * (((2 * N - 1 : ℕ) : ℝ) * R ^ (2 * N - 2) * |posX z₁ - posX z₂|) :=
            mul_le_mul_of_nonneg_left hpowx (Nat.cast_nonneg N)
        _ ≤ (N : ℝ) * (((2 * N - 1 : ℕ) : ℝ) * R ^ (2 * N - 2) * ‖z₁ - z₂‖) := by
            gcongr
        _ = (N : ℝ) * ((2 * N - 1 : ℕ) : ℝ) * R ^ (2 * N - 2) * ‖z₁ - z₂‖ := by ring
    have hn4 :
        |-(A * (N : ℝ) * posY z₁ ^ (2 * N - 1)) - -(A * (N : ℝ) * posY z₂ ^ (2 * N - 1))| ≤
          A * (N : ℝ) * ((2 * N - 1 : ℕ) : ℝ) * R ^ (2 * N - 2) * ‖z₁ - z₂‖ := by
      have heq :
          -(A * (N : ℝ) * posY z₁ ^ (2 * N - 1)) - -(A * (N : ℝ) * posY z₂ ^ (2 * N - 1)) =
            -(A * (N : ℝ) * (posY z₁ ^ (2 * N - 1) - posY z₂ ^ (2 * N - 1))) := by
        ring
      rw [heq, abs_neg, abs_mul, abs_of_nonneg (mul_nonneg hA.le (Nat.cast_nonneg N))]
      calc A * (N : ℝ) * |posY z₁ ^ (2 * N - 1) - posY z₂ ^ (2 * N - 1)|
          ≤ A * (N : ℝ) * (((2 * N - 1 : ℕ) : ℝ) * R ^ (2 * N - 2) * |posY z₁ - posY z₂|) :=
            mul_le_mul_of_nonneg_left hpowy (by positivity)
        _ ≤ A * (N : ℝ) * (((2 * N - 1 : ℕ) : ℝ) * R ^ (2 * N - 2) * ‖z₁ - z₂‖) := by
            gcongr
        _ = A * (N : ℝ) * ((2 * N - 1 : ℕ) : ℝ) * R ^ (2 * N - 2) * ‖z₁ - z₂‖ := by ring
    refine (norm_phasePoint_le _ _ _ _).trans ?_
    have hsum :
        (1 / m) * ‖z₁ - z₂‖ + (1 / m) * ‖z₁ - z₂‖ +
            (N : ℝ) * ((2 * N - 1 : ℕ) : ℝ) * R ^ (2 * N - 2) * ‖z₁ - z₂‖ +
            A * (N : ℝ) * ((2 * N - 1 : ℕ) : ℝ) * R ^ (2 * N - 2) * ‖z₁ - z₂‖ =
          K * ‖z₁ - z₂‖ := by
      simp only [K]; ring
    linarith
  exact ODE_solution_unique_univ (v := fun _ ↦ X_H) (s := fun _ ↦ S) (t₀ := 0)
    (fun _ ↦ hLip) (fun t ↦ ⟨hγ₁ t, hmem₁ t⟩) (fun t ↦ ⟨hγ₂ t, hmem₂ t⟩) h0

/-- General Poisson bracket with angular momentum for `N ≥ 1`:
`{H^{(N)}, L_z} = N x y (A y^{2N-2} - x^{2N-2})`. -/
theorem poissonBracket_anisoPowerHamiltonian_angularMomentum
    {N : ℕ} (hN : 1 ≤ N) (m A : ℝ) (z : PhaseSpace) :
    (stdSymplecticForm (V := EuclideanSpace ℝ (Fin 2))).poissonBracket
        (anisoPowerHamiltonian N m A) angularMomentum z =
      (N : ℝ) * posX z * posY z * (A * posY z ^ (2 * N - 2) - posX z ^ (2 * N - 2)) := by
  rw [stdSymplecticForm_poissonBracket
    (hasFDerivAt_anisoPowerHamiltonian N m A z) (hasFDerivAt_angularMomentum z)]
  simp only [PiLp.inner_apply, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    RCLike.inner_apply, conj_trivial]
  have h2N : 2 * N - 1 = (2 * N - 2) + 1 := by omega
  rw [h2N, pow_succ, pow_succ]
  ring

/-- Isotropic (`A = 1`) Poisson bracket with angular momentum:
`{H^{(N)}_{A=1}, L_z} = N x y (y^{2N-2} - x^{2N-2})`. -/
theorem poissonBracket_anisoPowerHamiltonian_one_angularMomentum
    {N : ℕ} (hN : 1 ≤ N) (m : ℝ) (z : PhaseSpace) :
    (stdSymplecticForm (V := EuclideanSpace ℝ (Fin 2))).poissonBracket
        (anisoPowerHamiltonian N m 1) angularMomentum z =
      (N : ℝ) * posX z * posY z * (posY z ^ (2 * N - 2) - posX z ^ (2 * N - 2)) := by
  simpa using poissonBracket_anisoPowerHamiltonian_angularMomentum hN m 1 z

/-- Quartic isotropic (`N = 2, A = 1`) specialization `{H^{(2)}_{A=1}, L_z} = 2 x y (y^2 - x^2)`. -/
theorem poissonBracket_quartic_one_angularMomentum (m : ℝ) (z : PhaseSpace) :
    (stdSymplecticForm (V := EuclideanSpace ℝ (Fin 2))).poissonBracket
        (anisoPowerHamiltonian 2 m 1) angularMomentum z =
      2 * posX z * posY z * (posY z ^ 2 - posX z ^ 2) := by
  simpa using poissonBracket_anisoPowerHamiltonian_one_angularMomentum (N := 2) (by decide) m z

/-- For every `N ≥ 2` and `A = 1`, `L_z` is NOT a global integral of `H^{(N)}_{A=1}`:
`{H^{(N)}_{A=1}, L_z}` is nonzero at `(x, y, p_x, p_y) = (1, 2, 0, 0)`. -/
theorem poissonBracket_anisoPowerHamiltonian_one_angularMomentum_ne_zero
    {N : ℕ} (hN : 2 ≤ N) (m : ℝ) :
    (stdSymplecticForm (V := EuclideanSpace ℝ (Fin 2))).poissonBracket
      (anisoPowerHamiltonian N m 1) angularMomentum (phasePoint 1 2 0 0) ≠ 0 := by
  rw [poissonBracket_anisoPowerHamiltonian_one_angularMomentum (by omega)]
  simp only [posX_phasePoint, posY_phasePoint, one_pow, mul_one]
  have hpos : (1 : ℝ) < (2 : ℝ) ^ (2 * N - 2) :=
    one_lt_pow₀ (by norm_num) (by omega)
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  nlinarith

/-- On the diagonal `x = y, p_x = p_y`, angular momentum vanishes. -/
theorem angularMomentum_eq_zero_of_diag {z : PhaseSpace}
    (hx : posX z = posY z) (hp : momX z = momY z) :
    angularMomentum z = 0 := by
  rw [angularMomentum_def, hx, hp, sub_self]

/-- On the anti-diagonal `x = -y, p_x = -p_y`, angular momentum vanishes. -/
theorem angularMomentum_eq_zero_of_antiDiag {z : PhaseSpace}
    (hx : posX z = -posY z) (hp : momX z = -momY z) :
    angularMomentum z = 0 := by
  rw [angularMomentum_def, hx, hp]
  ring

/-- Along `x = ±y`, `{H^{(N)}_{A=1}, L_z} = 0` for all `N ≥ 1`. -/
theorem poissonBracket_anisoPowerHamiltonian_one_angularMomentum_eq_zero_of_abs_eq
    {N : ℕ} (hN : 1 ≤ N) (m : ℝ) {z : PhaseSpace}
    (hxy : posX z = posY z ∨ posX z = -posY z) :
    (stdSymplecticForm (V := EuclideanSpace ℝ (Fin 2))).poissonBracket
      (anisoPowerHamiltonian N m 1) angularMomentum z = 0 := by
  rw [poissonBracket_anisoPowerHamiltonian_one_angularMomentum hN]
  rcases hxy with h | h
  · rw [h, sub_self, mul_zero]
  · have heven : Even (2 * N - 2) := ⟨N - 1, by omega⟩
    rw [h, heven.neg_pow, sub_self, mul_zero]

/-- The diagonal manifold `{z | posX z = posY z ∧ momX z = momY z}` is invariant under the
isotropic (`A = 1`) Hamiltonian flow, so `L_z` is a particular integral there. -/
theorem diagPos_invariant_of_trajectory {N : ℕ} (hN : 1 ≤ N) {m : ℝ} (hm : 0 < m)
    {γ : ℝ → PhaseSpace} (hγ : IsHamiltonianTrajectory N m 1 γ)
    (hx0 : posX (γ 0) = posY (γ 0)) (hp0 : momX (γ 0) = momY (γ 0)) (t : ℝ) :
    posX (γ t) = posY (γ t) ∧ momX (γ t) = momY (γ t) ∧ angularMomentum (γ t) = 0 := by
  let γ' : ℝ → PhaseSpace := fun s ↦ phasePoint (posY (γ s)) (posX (γ s)) (momY (γ s)) (momX (γ s))
  obtain ⟨hx, hy, hpx, hpy⟩ := isHamiltonianTrajectory_iff.1 hγ
  have hγ' : IsHamiltonianTrajectory N m 1 γ' := by
    rw [isHamiltonianTrajectory_iff]
    refine ⟨fun s ↦ ?_, fun s ↦ ?_, fun s ↦ ?_, fun s ↦ ?_⟩
    · simpa [γ', Function.comp_def] using hy s
    · simpa [γ', Function.comp_def] using hx s
    · simpa [γ', Function.comp_def] using hpy s
    · simpa [γ', Function.comp_def] using hpx s
  have h0 : γ 0 = γ' 0 := by
    apply phasePoint_ext <;> simp [γ', hx0, hp0]
  have heq : γ = γ' := trajectory_unique_of_eq_zero hN hm one_pos hγ hγ' h0
  have hxy : posX (γ t) = posY (γ t) := by
    have := congrArg posX (congrFun heq t)
    simpa [γ'] using this
  have hpxy : momX (γ t) = momY (γ t) := by
    have := congrArg momX (congrFun heq t)
    simpa [γ'] using this
  exact ⟨hxy, hpxy, angularMomentum_eq_zero_of_diag hxy hpxy⟩

/-- The anti-diagonal manifold `{z | posX z = -posY z ∧ momX z = -momY z}` is invariant under the
isotropic (`A = 1`) Hamiltonian flow, so `L_z` is a particular integral there. -/
theorem diagNeg_invariant_of_trajectory {N : ℕ} (hN : 1 ≤ N) {m : ℝ} (hm : 0 < m)
    {γ : ℝ → PhaseSpace} (hγ : IsHamiltonianTrajectory N m 1 γ)
    (hx0 : posX (γ 0) = -posY (γ 0)) (hp0 : momX (γ 0) = -momY (γ 0)) (t : ℝ) :
    posX (γ t) = -posY (γ t) ∧ momX (γ t) = -momY (γ t) ∧ angularMomentum (γ t) = 0 := by
  let γ' : ℝ → PhaseSpace :=
    fun s ↦ phasePoint (-posY (γ s)) (-posX (γ s)) (-momY (γ s)) (-momX (γ s))
  obtain ⟨hx, hy, hpx, hpy⟩ := isHamiltonianTrajectory_iff.1 hγ
  have hodd : Odd (2 * N - 1) := ⟨N - 1, by omega⟩
  have hγ' : IsHamiltonianTrajectory N m 1 γ' := by
    rw [isHamiltonianTrajectory_iff]
    refine ⟨fun s ↦ ?_, fun s ↦ ?_, fun s ↦ ?_, fun s ↦ ?_⟩
    · refine ((hy s).neg.congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
      simp only [γ', momX_phasePoint]; ring
    · refine ((hx s).neg.congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
      simp only [γ', momY_phasePoint]; ring
    · refine ((hpy s).neg.congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
      simp only [γ', posX_phasePoint]; rw [hodd.neg_pow]; ring
    · refine ((hpx s).neg.congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
      simp only [γ', posY_phasePoint]; rw [hodd.neg_pow]; ring
  have h0 : γ 0 = γ' 0 := by
    apply phasePoint_ext <;> simp [γ', hx0, hp0]
  have heq : γ = γ' := trajectory_unique_of_eq_zero hN hm one_pos hγ hγ' h0
  have hxy : posX (γ t) = -posY (γ t) := by
    have := congrArg posX (congrFun heq t)
    simpa [γ'] using this
  have hpxy : momX (γ t) = -momY (γ t) := by
    have := congrArg momX (congrFun heq t)
    simpa [γ'] using this
  exact ⟨hxy, hpxy, angularMomentum_eq_zero_of_antiDiag hxy hpxy⟩

end Papers.arxiv_2606_25145
