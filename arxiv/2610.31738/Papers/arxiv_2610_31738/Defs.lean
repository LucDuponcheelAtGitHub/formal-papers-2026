module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sebastiano Cominelli, Régis Cottereau,
   Sergey Gavrilyuk, Bruno Lombard, Fabien Petitpas, "Strongly non-linear continuous model for
   wave propagation in 2D granular media: derivation and hyperbolicity analysis",
   arXiv:2610.31738 (v2), https://arxiv.org/abs/2610.31738. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.SqrtDeriv
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Matrix.Basic

/-!
# Physical and Continuum Definitions for 2D Granular Wave Model

Core definitions on `EuclideanSpace ℝ (Fin 2)` and `Matrix` for the homogenized
second-gradient granular continuum model, leading-order Eulerian stress, and 2x2 acoustic
tensor of arXiv:2610.31738v2.

## Main declarations
- `Papers.«arxiv-2610.31738».vec2`, `Papers.«arxiv-2610.31738».matVec2`:
  2D Euclidean vector constructor and 2x2 matrix action.
- `Papers.«arxiv-2610.31738».linearSpherePackingDensity`,
  `Papers.«arxiv-2610.31738».hexSpherePackingDensity`: effective reference densities.
- `Papers.«arxiv-2610.31738».hertzForce`, `Papers.«arxiv-2610.31738».contactEnergy`,
  `Papers.«arxiv-2610.31738».hertzConstant`: Hertzian contact force, energy, and constant.
- `Papers.«arxiv-2610.31738».chainPotential`, `Papers.«arxiv-2610.31738».chainPotentialGrad`,
  `Papers.«arxiv-2610.31738».chainPotentialHess`: contact energy and its first two derivatives.
- `Papers.«arxiv-2610.31738».boussinesqKinetic`,
  `Papers.«arxiv-2610.31738».boussinesqLagrangian`,
  `Papers.«arxiv-2610.31738».stackKinetic2D`, `Papers.«arxiv-2610.31738».stackPotential2D`:
  Boussinesq-regularized 1-direction and 2D stack functionals.
- `Papers.«arxiv-2610.31738».cauchyStress`, `Papers.«arxiv-2610.31738».stiffnessParallel`,
  `Papers.«arxiv-2610.31738».stiffnessTransverse`,
  `Papers.«arxiv-2610.31738».acousticTensor`: Cauchy stress and 2x2 acoustic tensor.

## Source correspondence
- `main_text.tex` (`arXiv:2610.31738v2`), Sections 2–3.

## Formalization notes
- See `Papers/arxiv-2610.31738/README.md` (`## Formalization Notes`) for minor formula repairs.
-/

public section

namespace Papers.arxiv_2610_31738

open scoped InnerProductSpace

/-- Construct a 2D Euclidean vector `(x, y)` in `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def vec2 (x y : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then x else y)

lemma vec2_def (x y : ℝ) :
    vec2 x y = WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then x else y) := by rfl

@[simp]
lemma vec2_zero (x y : ℝ) : vec2 x y 0 = x := by rfl

@[simp]
lemma vec2_one (x y : ℝ) : vec2 x y 1 = y := by rfl

lemma vec2_ext_iff {u v : EuclideanSpace ℝ (Fin 2)} :
    u = v ↔ u 0 = v 0 ∧ u 1 = v 1 := by
  constructor
  · rintro rfl; exact ⟨rfl, rfl⟩
  · rintro ⟨h0, h1⟩
    ext i
    fin_cases i <;> assumption

/-- Linear action of a 2x2 real matrix `F` on a 2D Euclidean vector `a`. -/
noncomputable def matVec2 (F : Matrix (Fin 2) (Fin 2) ℝ)
    (a : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  Matrix.toEuclideanLin F a

lemma matVec2_def (F : Matrix (Fin 2) (Fin 2) ℝ) (a : EuclideanSpace ℝ (Fin 2)) :
    matVec2 F a = Matrix.toEuclideanLin F a := by rfl

@[simp]
lemma matVec2_zero (F : Matrix (Fin 2) (Fin 2) ℝ) (a : EuclideanSpace ℝ (Fin 2)) :
    matVec2 F a 0 = F 0 0 * a 0 + F 0 1 * a 1 := by
  rw [matVec2_def, Matrix.toEuclideanLin, Matrix.toLpLin_apply]
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

@[simp]
lemma matVec2_one (F : Matrix (Fin 2) (Fin 2) ℝ) (a : EuclideanSpace ℝ (Fin 2)) :
    matVec2 F a 1 = F 1 0 * a 0 + F 1 1 * a 1 := by
  rw [matVec2_def, Matrix.toEuclideanLin, Matrix.toLpLin_apply]
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- Orthogonal rotation `(x, y) ↦ (-y, x)` in `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def perp2 (v : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  vec2 (-v 1) (v 0)

lemma perp2_def (v : EuclideanSpace ℝ (Fin 2)) : perp2 v = vec2 (-v 1) (v 0) := by rfl

@[simp]
lemma perp2_zero (v : EuclideanSpace ℝ (Fin 2)) : perp2 v 0 = -v 1 := by rfl

@[simp]
lemma perp2_one (v : EuclideanSpace ℝ (Fin 2)) : perp2 v 1 = v 0 := by rfl

/-- 2D determinant / scalar cross product `u₀ v₁ - u₁ v₀`. -/
def cross2 (u v : EuclideanSpace ℝ (Fin 2)) : ℝ := u 0 * v 1 - u 1 * v 0

lemma cross2_def (u v : EuclideanSpace ℝ (Fin 2)) :
    cross2 u v = u 0 * v 1 - u 1 * v 0 := by rfl

/-- Effective reference density of a 1D chain of spheres of intrinsic density `ρp`. -/
noncomputable def linearSpherePackingDensity (ρp : ℝ) : ℝ := (Real.pi / 6) * ρp

lemma linearSpherePackingDensity_def (ρp : ℝ) :
    linearSpherePackingDensity ρp = (Real.pi / 6) * ρp := by rfl

/-- Effective reference density of a 2D hexagonal packing of spheres of density `ρp`. -/
noncomputable def hexSpherePackingDensity (ρp : ℝ) : ℝ :=
  (Real.sqrt 3 * Real.pi / 9) * ρp

lemma hexSpherePackingDensity_def (ρp : ℝ) :
    hexSpherePackingDensity ρp = (Real.sqrt 3 * Real.pi / 9) * ρp := by rfl

/-- 2D area filling fraction of a 1D chain of disks. -/
noncomputable def linearDiskPackingFraction : ℝ := Real.pi / 4

lemma linearDiskPackingFraction_def : linearDiskPackingFraction = Real.pi / 4 := by rfl

/-- 2D area filling fraction of a hexagonal packing of disks. -/
noncomputable def hexDiskPackingFraction : ℝ := Real.pi / (2 * Real.sqrt 3)

lemma hexDiskPackingFraction_def :
    hexDiskPackingFraction = Real.pi / (2 * Real.sqrt 3) := by rfl

/-- Leading-order effective kinetic energy density `1/2 * ρ₀ * ‖v‖²`. -/
noncomputable def kineticEnergyDensity (ρ₀ : ℝ) (v : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (1 / 2 : ℝ) * ρ₀ * ‖v‖ ^ 2

lemma kineticEnergyDensity_def (ρ₀ : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    kineticEnergyDensity ρ₀ v = (1 / 2 : ℝ) * ρ₀ * ‖v‖ ^ 2 := by rfl

/-- Generalized power-law normal contact force between identical spheres of radius `R`. -/
noncomputable def contactForce (Ep νp R n δ : ℝ) : ℝ :=
  (Real.sqrt 2 * Ep / (3 * (1 - νp ^ 2))) * Real.sqrt R * (max δ 0) ^ n

lemma contactForce_def (Ep νp R n δ : ℝ) :
    contactForce Ep νp R n δ =
      (Real.sqrt 2 * Ep / (3 * (1 - νp ^ 2))) * Real.sqrt R * (max δ 0) ^ n := by rfl

/-- Hertzian normal contact force (`n = 3/2`) between two identical spheres. -/
noncomputable def hertzForce (Ep νp R δ : ℝ) : ℝ :=
  contactForce Ep νp R (3 / 2 : ℝ) δ

lemma hertzForce_def (Ep νp R δ : ℝ) :
    hertzForce Ep νp R δ = contactForce Ep νp R (3 / 2 : ℝ) δ := by rfl

/-- Potential energy stored in a single power-law contact of overlap `δ`. -/
noncomputable def contactEnergy (Ep νp R n δ : ℝ) : ℝ :=
  (Real.sqrt 2 * Ep / (3 * (1 - νp ^ 2))) * Real.sqrt R *
    ((max δ 0) ^ (n + 1) / (n + 1))

lemma contactEnergy_def (Ep νp R n δ : ℝ) :
    contactEnergy Ep νp R n δ =
      (Real.sqrt 2 * Ep / (3 * (1 - νp ^ 2))) * Real.sqrt R *
        ((max δ 0) ^ (n + 1) / (n + 1)) := by rfl

/-- Effective Hertzian stiffness constant `k_H` normalized by grain mass. -/
noncomputable def hertzConstant (Ep ρp νp R : ℝ) : ℝ :=
  Real.sqrt 2 * Ep / (4 * Real.pi * ρp * (1 - νp ^ 2) * R ^ (5 / 2 : ℝ))

lemma hertzConstant_def (Ep ρp νp R : ℝ) :
    hertzConstant Ep ρp νp R =
      Real.sqrt 2 * Ep / (4 * Real.pi * ρp * (1 - νp ^ 2) * R ^ (5 / 2 : ℝ)) := by rfl

/-- Specific contact energy per unit mass of the two colliding spheres. -/
noncomputable def specificContactEnergy (kH n δ : ℝ) : ℝ :=
  (kH / (2 * (n + 1))) * (max δ 0) ^ (n + 1)

lemma specificContactEnergy_def (kH n δ : ℝ) :
    specificContactEnergy kH n δ = (kH / (2 * (n + 1))) * (max δ 0) ^ (n + 1) := by rfl

/-- Discrete contact energy of particle `i` interacting with left and right neighbours. -/
noncomputable def particleContactEnergy (kH n : ℝ)
    (a uPrev uCurr uNext : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (kH / (2 * (n + 1))) *
    ((max (‖a‖ - ‖a + uCurr - uPrev‖) 0) ^ (n + 1) +
      (max (‖a‖ - ‖a + uNext - uCurr‖) 0) ^ (n + 1))

lemma particleContactEnergy_def (kH n : ℝ)
    (a uPrev uCurr uNext : EuclideanSpace ℝ (Fin 2)) :
    particleContactEnergy kH n a uPrev uCurr uNext =
      (kH / (2 * (n + 1))) *
        ((max (‖a‖ - ‖a + uCurr - uPrev‖) 0) ^ (n + 1) +
          (max (‖a‖ - ‖a + uNext - uCurr‖) 0) ^ (n + 1)) := by rfl

/-- Non-negative compression amount `ξ = (‖a‖ - ‖b‖)_+` along a contact branch. -/
noncomputable def compression (a b : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  max (‖a‖ - ‖b‖) 0

lemma compression_def (a b : EuclideanSpace ℝ (Fin 2)) :
    compression a b = max (‖a‖ - ‖b‖) 0 := by rfl

/-- Leading-order single-direction potential energy `h(b) = k_H / (n + 1) * ξ^{n+1}`. -/
noncomputable def chainPotential (kH n : ℝ) (a b : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (kH / (n + 1)) * (compression a b) ^ (n + 1)

lemma chainPotential_def (kH n : ℝ) (a b : EuclideanSpace ℝ (Fin 2)) :
    chainPotential kH n a b = (kH / (n + 1)) * (compression a b) ^ (n + 1) := by rfl

/-- First derivative vector `h = ∂h/∂b = -k_H * ξ^n / ‖b‖ * b`. -/
noncomputable def chainPotentialGrad (kH n : ℝ)
    (a b : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  (-kH * (compression a b) ^ n / ‖b‖) • b

lemma chainPotentialGrad_def (kH n : ℝ) (a b : EuclideanSpace ℝ (Fin 2)) :
    chainPotentialGrad kH n a b = (-kH * (compression a b) ^ n / ‖b‖) • b := by rfl

@[simp]
lemma chainPotentialGrad_apply (kH n : ℝ) (a b : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    chainPotentialGrad kH n a b i = (-kH * (compression a b) ^ n / ‖b‖) * b i := by rfl

/-- Second derivative matrix `H = ∂²h/∂b²` as a `Matrix (Fin 2) (Fin 2) ℝ`. -/
noncomputable def chainPotentialHess (kH n : ℝ)
    (a b : EuclideanSpace ℝ (Fin 2)) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    kH * (n * (compression a b) ^ (n - 1) / ‖b‖ ^ 2 * (b i * b j) -
      (compression a b) ^ n / ‖b‖ * (if i = j then 1 else 0) +
      (compression a b) ^ n / ‖b‖ ^ 3 * (b i * b j))

lemma chainPotentialHess_def (kH n : ℝ) (a b : EuclideanSpace ℝ (Fin 2)) :
    chainPotentialHess kH n a b =
      Matrix.of fun i j ↦
        kH * (n * (compression a b) ^ (n - 1) / ‖b‖ ^ 2 * (b i * b j) -
          (compression a b) ^ n / ‖b‖ * (if i = j then 1 else 0) +
          (compression a b) ^ n / ‖b‖ ^ 3 * (b i * b j)) := by rfl

@[simp]
lemma chainPotentialHess_apply (kH n : ℝ) (a b : EuclideanSpace ℝ (Fin 2)) (i j : Fin 2) :
    chainPotentialHess kH n a b i j =
      kH * (n * (compression a b) ^ (n - 1) / ‖b‖ ^ 2 * (b i * b j) -
        (compression a b) ^ n / ‖b‖ * (if i = j then 1 else 0) +
        (compression a b) ^ n / ‖b‖ ^ 3 * (b i * b j)) := by rfl

/-- Third-gradient homogenized potential energy density before integration by parts. -/
noncomputable def thirdGradEnergy (kH n : ℝ)
    (a b gradAb grad2Ab : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  chainPotential kH n a b +
    (1 / 6 : ℝ) * ⟪chainPotentialGrad kH n a b, grad2Ab⟫_ℝ +
    (1 / 8 : ℝ) * ⟪Matrix.toEuclideanLin (chainPotentialHess kH n a b) gradAb, gradAb⟫_ℝ

lemma thirdGradEnergy_def (kH n : ℝ) (a b gradAb grad2Ab : EuclideanSpace ℝ (Fin 2)) :
    thirdGradEnergy kH n a b gradAb grad2Ab =
      chainPotential kH n a b +
        (1 / 6 : ℝ) * ⟪chainPotentialGrad kH n a b, grad2Ab⟫_ℝ +
        (1 / 8 : ℝ) * ⟪Matrix.toEuclideanLin (chainPotentialHess kH n a b) gradAb, gradAb⟫_ℝ := by
  rfl

/-- Second-gradient energy density after spatial integration by parts. -/
noncomputable def secondGradEnergy (kH n : ℝ)
    (a b gradAb : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  chainPotential kH n a b -
    (1 / 24 : ℝ) * ⟪Matrix.toEuclideanLin (chainPotentialHess kH n a b) gradAb, gradAb⟫_ℝ

lemma secondGradEnergy_def (kH n : ℝ) (a b gradAb : EuclideanSpace ℝ (Fin 2)) :
    secondGradEnergy kH n a b gradAb =
      chainPotential kH n a b -
        (1 / 24 : ℝ) * ⟪Matrix.toEuclideanLin (chainPotentialHess kH n a b) gradAb, gradAb⟫_ℝ := by
  rfl

/-- Regularized kinetic energy density obtained via the Boussinesq trick. -/
noncomputable def boussinesqKinetic (ρ₀ : ℝ)
    (v FdotA : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (1 / 2 : ℝ) * ρ₀ * ‖v‖ ^ 2 + (1 / 24 : ℝ) * ρ₀ * ‖FdotA‖ ^ 2

lemma boussinesqKinetic_def (ρ₀ : ℝ) (v FdotA : EuclideanSpace ℝ (Fin 2)) :
    boussinesqKinetic ρ₀ v FdotA =
      (1 / 2 : ℝ) * ρ₀ * ‖v‖ ^ 2 + (1 / 24 : ℝ) * ρ₀ * ‖FdotA‖ ^ 2 := by rfl

/-- Regularized Lagrangian density for a single 2D contact direction. -/
noncomputable def boussinesqLagrangian (ρ₀ kH n : ℝ)
    (a v b FdotA : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  boussinesqKinetic ρ₀ v FdotA - ρ₀ * chainPotential kH n a b

lemma boussinesqLagrangian_def (ρ₀ kH n : ℝ) (a v b FdotA : EuclideanSpace ℝ (Fin 2)) :
    boussinesqLagrangian ρ₀ kH n a v b FdotA =
      boussinesqKinetic ρ₀ v FdotA - ρ₀ * chainPotential kH n a b := by rfl

/-- Multi-direction regularized kinetic energy density of a 2D stack of grains. -/
noncomputable def stackKinetic2D {m : ℕ} (ρ₀ : ℝ) (v : EuclideanSpace ℝ (Fin 2))
    (FdotA : Fin m → EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (1 / 2 : ℝ) * ρ₀ * ‖v‖ ^ 2 + (1 / 24 : ℝ) * ρ₀ * ∑ i : Fin m, ‖FdotA i‖ ^ 2

lemma stackKinetic2D_def {m : ℕ} (ρ₀ : ℝ) (v : EuclideanSpace ℝ (Fin 2))
    (FdotA : Fin m → EuclideanSpace ℝ (Fin 2)) :
    stackKinetic2D ρ₀ v FdotA =
      (1 / 2 : ℝ) * ρ₀ * ‖v‖ ^ 2 + (1 / 24 : ℝ) * ρ₀ * ∑ i : Fin m, ‖FdotA i‖ ^ 2 := by rfl

/-- Multi-direction potential energy density `V = ρ₀ ∑ᵢ h(F aᵢ)`. -/
noncomputable def stackPotential2D {m : ℕ} (ρ₀ kH n : ℝ)
    (a b : Fin m → EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ρ₀ * ∑ i : Fin m, chainPotential kH n (a i) (b i)

lemma stackPotential2D_def {m : ℕ} (ρ₀ kH n : ℝ)
    (a b : Fin m → EuclideanSpace ℝ (Fin 2)) :
    stackPotential2D ρ₀ kH n a b =
      ρ₀ * ∑ i : Fin m, chainPotential kH n (a i) (b i) := by rfl

/-- Standard `π/3`-symmetric lattice vectors of common length `len` rotated by `θ`. -/
noncomputable def isotropicHexVectors (len θ : ℝ) : Fin 3 → EuclideanSpace ℝ (Fin 2)
  | 0 => vec2 (len * Real.cos θ) (len * Real.sin θ)
  | 1 => vec2 (len * Real.cos (θ + Real.pi / 3)) (len * Real.sin (θ + Real.pi / 3))
  | 2 => vec2 (len * Real.cos (θ + 2 * Real.pi / 3)) (len * Real.sin (θ + 2 * Real.pi / 3))

@[simp]
lemma isotropicHexVectors_zero (len θ : ℝ) :
    isotropicHexVectors len θ 0 = vec2 (len * Real.cos θ) (len * Real.sin θ) := by rfl

@[simp]
lemma isotropicHexVectors_one (len θ : ℝ) :
    isotropicHexVectors len θ 1 =
      vec2 (len * Real.cos (θ + Real.pi / 3)) (len * Real.sin (θ + Real.pi / 3)) := by rfl

@[simp]
lemma isotropicHexVectors_two (len θ : ℝ) :
    isotropicHexVectors len θ 2 =
      vec2 (len * Real.cos (θ + 2 * Real.pi / 3)) (len * Real.sin (θ + 2 * Real.pi / 3)) := by
  rfl

/-- Leading-order specific energy `e(F) = ∑ᵢ k_H / (n + 1) * (‖aᵢ‖ - ‖F aᵢ‖)_+^{n+1}`. -/
noncomputable def leadingEnergy {m : ℕ} (kH n : ℝ)
    (a : Fin m → EuclideanSpace ℝ (Fin 2)) (F : Matrix (Fin 2) (Fin 2) ℝ) : ℝ :=
  ∑ i : Fin m, chainPotential kH n (a i) (matVec2 F (a i))

lemma leadingEnergy_def {m : ℕ} (kH n : ℝ)
    (a : Fin m → EuclideanSpace ℝ (Fin 2)) (F : Matrix (Fin 2) (Fin 2) ℝ) :
    leadingEnergy kH n a F = ∑ i : Fin m, chainPotential kH n (a i) (matVec2 F (a i)) := by rfl

/-- Cauchy stress tensor `σ = -k_H * ρ * ∑ᵢ (ξᵢ^n / ‖bᵢ‖) bᵢ ⊗ bᵢ`. -/
noncomputable def cauchyStress {m : ℕ} (ρ kH n : ℝ)
    (a : Fin m → EuclideanSpace ℝ (Fin 2)) (F : Matrix (Fin 2) (Fin 2) ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun p q ↦
    -kH * ρ * ∑ i : Fin m,
      let b := matVec2 F (a i)
      (compression (a i) b) ^ n / ‖b‖ * (b p * b q)

lemma cauchyStress_def {m : ℕ} (ρ kH n : ℝ)
    (a : Fin m → EuclideanSpace ℝ (Fin 2)) (F : Matrix (Fin 2) (Fin 2) ℝ) :
    cauchyStress ρ kH n a F =
      Matrix.of fun p q ↦
        -kH * ρ * ∑ i : Fin m,
          let b := matVec2 F (a i)
          (compression (a i) b) ^ n / ‖b‖ * (b p * b q) := by rfl

@[simp]
lemma cauchyStress_apply {m : ℕ} (ρ kH n : ℝ)
    (a : Fin m → EuclideanSpace ℝ (Fin 2)) (F : Matrix (Fin 2) (Fin 2) ℝ)
    (p q : Fin 2) :
    cauchyStress ρ kH n a F p q =
      -kH * ρ * ∑ i : Fin m,
        let b := matVec2 F (a i)
        (compression (a i) b) ^ n / ‖b‖ * (b p * b q) := by rfl

/-- Longitudinal wave stiffness quantity `Aᵢ = n * (bᵢˣ)² * ξᵢ^{n-1}`. -/
noncomputable def stiffnessParallel (n : ℝ) (a b : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  n * (b 0) ^ 2 * (compression a b) ^ (n - 1)

lemma stiffnessParallel_def (n : ℝ) (a b : EuclideanSpace ℝ (Fin 2)) :
    stiffnessParallel n a b = n * (b 0) ^ 2 * (compression a b) ^ (n - 1) := by rfl

/-- Transverse instability quantity `Bᵢ = ((bᵢˣ)² / ‖bᵢ‖) * ξᵢ^n`. -/
noncomputable def stiffnessTransverse (n : ℝ) (a b : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ((b 0) ^ 2 / ‖b‖) * (compression a b) ^ n

lemma stiffnessTransverse_def (n : ℝ) (a b : EuclideanSpace ℝ (Fin 2)) :
    stiffnessTransverse n a b = ((b 0) ^ 2 / ‖b‖) * (compression a b) ^ n := by rfl

/-- Symmetric 2x2 matrix `M = ∑ᵢ (Aᵢ + Bᵢ) (bᵢ ⊗ bᵢ) / ‖bᵢ‖²`. -/
noncomputable def acousticSymPart {m : ℕ} (n : ℝ)
    (a : Fin m → EuclideanSpace ℝ (Fin 2)) (F : Matrix (Fin 2) (Fin 2) ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun p q ↦
    ∑ i : Fin m,
      let b := matVec2 F (a i)
      (stiffnessParallel n (a i) b + stiffnessTransverse n (a i) b) *
        (b p * b q) / ‖b‖ ^ 2

lemma acousticSymPart_def {m : ℕ} (n : ℝ)
    (a : Fin m → EuclideanSpace ℝ (Fin 2)) (F : Matrix (Fin 2) (Fin 2) ℝ) :
    acousticSymPart n a F =
      Matrix.of fun p q ↦
        ∑ i : Fin m,
          let b := matVec2 F (a i)
          (stiffnessParallel n (a i) b + stiffnessTransverse n (a i) b) *
            (b p * b q) / ‖b‖ ^ 2 := by rfl

@[simp]
lemma acousticSymPart_apply {m : ℕ} (n : ℝ)
    (a : Fin m → EuclideanSpace ℝ (Fin 2)) (F : Matrix (Fin 2) (Fin 2) ℝ)
    (p q : Fin 2) :
    acousticSymPart n a F p q =
      ∑ i : Fin m,
        let b := matVec2 F (a i)
        (stiffnessParallel n (a i) b + stiffnessTransverse n (a i) b) *
          (b p * b q) / ‖b‖ ^ 2 := by rfl

/-- Reduced 2x2 acoustic tensor `K = M - (∑ᵢ Bᵢ) I₂`. -/
noncomputable def acousticTensor {m : ℕ} (n : ℝ)
    (a : Fin m → EuclideanSpace ℝ (Fin 2)) (F : Matrix (Fin 2) (Fin 2) ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  acousticSymPart n a F -
    (∑ i : Fin m, stiffnessTransverse n (a i) (matVec2 F (a i))) • (1 : Matrix (Fin 2) (Fin 2) ℝ)

lemma acousticTensor_def {m : ℕ} (n : ℝ)
    (a : Fin m → EuclideanSpace ℝ (Fin 2)) (F : Matrix (Fin 2) (Fin 2) ℝ) :
    acousticTensor n a F =
      acousticSymPart n a F -
        (∑ i : Fin m, stiffnessTransverse n (a i) (matVec2 F (a i))) •
          (1 : Matrix (Fin 2) (Fin 2) ℝ) := by rfl

@[simp]
lemma acousticTensor_apply {m : ℕ} (n : ℝ)
    (a : Fin m → EuclideanSpace ℝ (Fin 2)) (F : Matrix (Fin 2) (Fin 2) ℝ)
    (p q : Fin 2) :
    acousticTensor n a F p q =
      acousticSymPart n a F p q -
        (if p = q then ∑ i : Fin m, stiffnessTransverse n (a i) (matVec2 F (a i)) else 0) := by
  rw [acousticTensor_def, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  split_ifs <;> simp

end Papers.arxiv_2610_31738
