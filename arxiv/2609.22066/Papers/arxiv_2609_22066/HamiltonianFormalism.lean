module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ali Pazarci, Nadir Ghazanfari, Ilmar
   Gahramanov, "Generalized Hamiltonian formalism for spatially nonlocal nonlinear differential
   equations", arXiv:2609.22066 (v1), https://arxiv.org/abs/2609.22066. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Papers.arxiv_2609_22066.JetSpaces
public import Papers.arxiv_2609_22066.FunctionalDerivative

import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Analysis.Calculus.SecondDerivative

/-!
# Generalized Poisson Bracket, Velocity Hessian, and Legendre Transforms

Formalizes phase-space packing, the generalized canonical Poisson bracket, smeared canonical
brackets (lines 287–288), generalized
canonical momenta, velocity Hessian, and standard/symmetric Legendre
transforms (lines 270, 274) from Sections 2–3 of Pazarci, Ghazanfari, and Gahramanov
(`arXiv:2609.22066v1`).

## Main declarations

* `Papers.arxiv_2609_22066.packPhase`, `Papers.arxiv_2609_22066.genFuncDerivPhiNonAut`,
  `Papers.arxiv_2609_22066.genFuncDerivPiNonAut`, `Papers.arxiv_2609_22066.genFuncDerivPhi`,
  `Papers.arxiv_2609_22066.genFuncDerivPi`: phase-space packing and functional derivatives.
* `Papers.arxiv_2609_22066.poissonBracketOfDeriv`,
  `Papers.arxiv_2609_22066.genPoissonBracketNonAut`,
  `Papers.arxiv_2609_22066.genPoissonBracket`,
  `Papers.arxiv_2609_22066.genPoissonBracketNonAut_smearPhi_smearPi`: generalized Poisson
  bracket and smeared canonical commutation relations.
* `Papers.arxiv_2609_22066.genVelocityMomentum`, `Papers.arxiv_2609_22066.velocityHessian`,
  `Papers.arxiv_2609_22066.genVelocityHessian`, `Papers.arxiv_2609_22066.genVelocityHessianDiag`,
  `Papers.arxiv_2609_22066.genVelocityHessianRefl`,
  `Papers.arxiv_2609_22066.genVelocityHessian_eq_zero_of_affineVel`,
  `Papers.arxiv_2609_22066.legendreHamStd`, `Papers.arxiv_2609_22066.legendreHamSym`,
  `Papers.arxiv_2609_22066.integral_legendreHamSym_eq_std`: canonical momenta, full generalized
  velocity Hessian, and standard/symmetrized Legendre transforms under standard Lean axioms.

## Source correspondence

Section 2 (Part II, lines 176–196) and Section 3 (lines 242–290) of
`article_arxiv.tex` (`arXiv:2609.22066v1`).

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory Set Filter Topology
open scoped ContDiff Interval

namespace Papers.arxiv_2609_22066

/-! ### Phase-Space Packing and Generalized Canonical Poisson Bracket -/

/-- Pack canonical fields `φ` and conjugate momenta `π` into a `(N + N)`-component field. -/
def packPhase {N : ℕ} (φ π : ℝ → Fin N → ℝ) (x : ℝ) : Fin (N + N) → ℝ := Fin.append (φ x) (π x)

theorem packPhase_def {N : ℕ} (φ π : ℝ → Fin N → ℝ) (x : ℝ) :
    packPhase φ π x = Fin.append (φ x) (π x) := (rfl)

@[simp] theorem packPhase_castAdd {N : ℕ} (φ π : ℝ → Fin N → ℝ) (x : ℝ) (α : Fin N) :
    packPhase φ π x (Fin.castAdd N α) = φ x α := Fin.append_left (φ x) (π x) α
theorem packPhase_natAdd {N : ℕ} (φ π : ℝ → Fin N → ℝ) (x : ℝ) (α : Fin N) :
    packPhase φ π x (Fin.natAdd N α) = π x α := Fin.append_right (φ x) (π x) α
@[simp] theorem packPhase_addNat {N : ℕ} (φ π : ℝ → Fin N → ℝ) (x : ℝ) (α : Fin N) :
    packPhase φ π x (α.addNat N) = π x α := by
  rw [← Fin.natAdd_eq_addNat]; exact packPhase_natAdd φ π x α

@[simp] theorem spatialIterDeriv_packPhase_castAdd {N : ℕ} (k : ℕ) (φ π : ℝ → Fin N → ℝ)
    (α : Fin N) (x : ℝ) :
    spatialIterDeriv k (packPhase φ π) (Fin.castAdd N α) x = spatialIterDeriv k φ α x := by
  simp only [spatialIterDeriv_def]
  have hfun : (fun y : ℝ ↦ packPhase φ π y (Fin.castAdd N α)) = fun y : ℝ ↦ φ y α :=
    funext fun y ↦ packPhase_castAdd φ π y α
  rw [hfun]

theorem spatialIterDeriv_packPhase_natAdd {N : ℕ} (k : ℕ) (φ π : ℝ → Fin N → ℝ)
    (α : Fin N) (x : ℝ) :
    spatialIterDeriv k (packPhase φ π) (Fin.natAdd N α) x = spatialIterDeriv k π α x := by
  simp only [spatialIterDeriv_def]
  have hfun : (fun y : ℝ ↦ packPhase φ π y (Fin.natAdd N α)) = fun y : ℝ ↦ π y α :=
    funext fun y ↦ packPhase_natAdd φ π y α
  rw [hfun]

@[simp] theorem spatialIterDeriv_packPhase_addNat {N : ℕ} (k : ℕ) (φ π : ℝ → Fin N → ℝ)
    (α : Fin N) (x : ℝ) :
    spatialIterDeriv k (packPhase φ π) (α.addNat N) x = spatialIterDeriv k π α x := by
  rw [← Fin.natAdd_eq_addNat]; exact spatialIterDeriv_packPhase_natAdd k φ π α x

@[simp] theorem packPhase_zero {N : ℕ} (x : ℝ) : packPhase (0 : ℝ → Fin N → ℝ) 0 x = 0 := by
  ext i; refine Fin.addCases (fun α ↦ ?_) (fun α ↦ ?_) i
  · exact packPhase_castAdd 0 0 x α
  · exact packPhase_natAdd 0 0 x α

@[simp] theorem packPhase_add {N : ℕ} (φ₁ π₁ φ₂ π₂ : ℝ → Fin N → ℝ) (x : ℝ) :
    packPhase (φ₁ + φ₂) (π₁ + π₂) x = packPhase φ₁ π₁ x + packPhase φ₂ π₂ x := by
  ext i; refine Fin.addCases (fun α ↦ ?_) (fun α ↦ ?_) i
  · simp only [Pi.add_apply]; rw [packPhase_castAdd, packPhase_castAdd, packPhase_castAdd]; rfl
  · simp only [Pi.add_apply]; rw [packPhase_natAdd, packPhase_natAdd, packPhase_natAdd]; rfl

@[simp] theorem packPhase_smul {N : ℕ} (c : ℝ) (φ π : ℝ → Fin N → ℝ) (x : ℝ) :
    packPhase (c • φ) (c • π) x = c • packPhase φ π x := by
  ext i; refine Fin.addCases (fun α ↦ ?_) (fun α ↦ ?_) i
  · simp only [Pi.smul_apply, smul_eq_mul]; rw [packPhase_castAdd, packPhase_castAdd]; rfl
  · simp only [Pi.smul_apply, smul_eq_mul]; rw [packPhase_natAdd, packPhase_natAdd]; rfl

@[simp] theorem contDiff_packPhase {N : ℕ} {m : WithTop ℕ∞} {φ π : ℝ → Fin N → ℝ}
    (hφ : ContDiff ℝ m φ) (hπ : ContDiff ℝ m π) : ContDiff ℝ m (packPhase φ π) := by
  refine contDiff_pi' fun i ↦ Fin.addCases (fun α ↦ ?_) (fun α ↦ ?_) i
  · have hfun : (fun x : ℝ ↦ packPhase φ π x (Fin.castAdd N α)) = fun x : ℝ ↦ φ x α :=
      funext fun x ↦ packPhase_castAdd φ π x α
    rw [hfun]; exact (contDiff_pi.mp hφ) α
  · have hfun : (fun x : ℝ ↦ packPhase φ π x (Fin.natAdd N α)) = fun x : ℝ ↦ π x α :=
      funext fun x ↦ packPhase_natAdd φ π x α
    rw [hfun]; exact (contDiff_pi.mp hπ) α

/-- Non-autonomous generalized functional derivative with respect to `φ^α(x)`. -/
def genFuncDerivPhiNonAut {N n : ℕ}
    (F : ℝ → SpatialJet (N + N) n × SpatialJet (N + N) n → ℝ)
    (φ π : ℝ → Fin N → ℝ) (x : ℝ) (α : Fin N) : ℝ :=
  genFuncDerivNonAut F (packPhase φ π) x (Fin.castAdd N α)

/-- Non-autonomous generalized functional derivative with respect to `π_α(x)`. -/
def genFuncDerivPiNonAut {N n : ℕ}
    (F : ℝ → SpatialJet (N + N) n × SpatialJet (N + N) n → ℝ)
    (φ π : ℝ → Fin N → ℝ) (x : ℝ) (α : Fin N) : ℝ :=
  genFuncDerivNonAut F (packPhase φ π) x (Fin.natAdd N α)

/-- Autonomous generalized functional derivative with respect to `φ^α(x)`. -/
def genFuncDerivPhi {N n : ℕ}
    (F : SpatialJet (N + N) n × SpatialJet (N + N) n → ℝ)
    (φ π : ℝ → Fin N → ℝ) (x : ℝ) (α : Fin N) : ℝ :=
  genFuncDeriv F (packPhase φ π) x (Fin.castAdd N α)

/-- Autonomous generalized functional derivative with respect to `π_α(x)`. -/
def genFuncDerivPi {N n : ℕ}
    (F : SpatialJet (N + N) n × SpatialJet (N + N) n → ℝ)
    (φ π : ℝ → Fin N → ℝ) (x : ℝ) (α : Fin N) : ℝ :=
  genFuncDeriv F (packPhase φ π) x (Fin.natAdd N α)

theorem genFuncDerivPhiNonAut_def {N n : ℕ}
    (F : ℝ → SpatialJet (N + N) n × SpatialJet (N + N) n → ℝ)
    (φ π : ℝ → Fin N → ℝ) (x : ℝ) (α : Fin N) :
    genFuncDerivPhiNonAut F φ π x α =
      genFuncDerivNonAut F (packPhase φ π) x (Fin.castAdd N α) := (rfl)
theorem genFuncDerivPiNonAut_def {N n : ℕ}
    (F : ℝ → SpatialJet (N + N) n × SpatialJet (N + N) n → ℝ)
    (φ π : ℝ → Fin N → ℝ) (x : ℝ) (α : Fin N) :
    genFuncDerivPiNonAut F φ π x α =
      genFuncDerivNonAut F (packPhase φ π) x (Fin.natAdd N α) := (rfl)
theorem genFuncDerivPhi_def {N n : ℕ}
    (F : SpatialJet (N + N) n × SpatialJet (N + N) n → ℝ)
    (φ π : ℝ → Fin N → ℝ) (x : ℝ) (α : Fin N) :
    genFuncDerivPhi F φ π x α = genFuncDeriv F (packPhase φ π) x (Fin.castAdd N α) := (rfl)
theorem genFuncDerivPi_def {N n : ℕ}
    (F : SpatialJet (N + N) n × SpatialJet (N + N) n → ℝ)
    (φ π : ℝ → Fin N → ℝ) (x : ℝ) (α : Fin N) :
    genFuncDerivPi F φ π x α = genFuncDeriv F (packPhase φ π) x (Fin.natAdd N α) := (rfl)
theorem genFuncDerivPhi_eq_nonAut {N n : ℕ}
    (F : SpatialJet (N + N) n × SpatialJet (N + N) n → ℝ)
    (φ π : ℝ → Fin N → ℝ) (x : ℝ) (α : Fin N) :
    genFuncDerivPhi F φ π x α = genFuncDerivPhiNonAut (fun _ ↦ F) φ π x α := by
  simp only [genFuncDerivPhi_def, genFuncDerivPhiNonAut_def, genFuncDeriv_eq_nonAut]
theorem genFuncDerivPi_eq_nonAut {N n : ℕ}
    (F : SpatialJet (N + N) n × SpatialJet (N + N) n → ℝ)
    (φ π : ℝ → Fin N → ℝ) (x : ℝ) (α : Fin N) :
    genFuncDerivPi F φ π x α = genFuncDerivPiNonAut (fun _ ↦ F) φ π x α := by
  simp only [genFuncDerivPi_def, genFuncDerivPiNonAut_def, genFuncDeriv_eq_nonAut]

@[simp] theorem genFuncDerivPhiNonAut_zero {N n : ℕ} (φ π : ℝ → Fin N → ℝ) (x : ℝ) (α : Fin N) :
    genFuncDerivPhiNonAut (0 : ℝ → SpatialJet (N + N) n × SpatialJet (N + N) n → ℝ) φ π x α =
      0 := by simp [genFuncDerivPhiNonAut_def]
@[simp] theorem genFuncDerivPiNonAut_zero {N n : ℕ} (φ π : ℝ → Fin N → ℝ) (x : ℝ) (α : Fin N) :
    genFuncDerivPiNonAut (0 : ℝ → SpatialJet (N + N) n × SpatialJet (N + N) n → ℝ) φ π x α =
      0 := by simp [genFuncDerivPiNonAut_def]
@[simp] theorem genFuncDerivPhi_zero {N n : ℕ} (φ π : ℝ → Fin N → ℝ) (x : ℝ) (α : Fin N) :
    genFuncDerivPhi (0 : SpatialJet (N + N) n × SpatialJet (N + N) n → ℝ) φ π x α = 0 := by
  simp [genFuncDerivPhi_def]
@[simp] theorem genFuncDerivPi_zero {N n : ℕ} (φ π : ℝ → Fin N → ℝ) (x : ℝ) (α : Fin N) :
    genFuncDerivPi (0 : SpatialJet (N + N) n × SpatialJet (N + N) n → ℝ) φ π x α = 0 := by
  simp [genFuncDerivPi_def]

/-- Generalized canonical Poisson bracket assembled from functional derivative fields. -/
def poissonBracketOfDeriv {N : ℕ} (dFφ dFπ dGφ dGπ : ℝ → Fin N → ℝ) : ℝ :=
  ∑ α : Fin N, ∫ x : ℝ, (dFφ x α * dGπ x α - dFπ x α * dGφ x α)

/-- Non-autonomous generalized canonical Poisson bracket `{F, G}` of phase-space densities. -/
def genPoissonBracketNonAut {N n : ℕ}
    (F G : ℝ → SpatialJet (N + N) n × SpatialJet (N + N) n → ℝ)
    (φ π : ℝ → Fin N → ℝ) : ℝ :=
  poissonBracketOfDeriv
    (genFuncDerivPhiNonAut F φ π) (genFuncDerivPiNonAut F φ π)
    (genFuncDerivPhiNonAut G φ π) (genFuncDerivPiNonAut G φ π)

/-- Autonomous generalized canonical Poisson bracket `{F, G}`. -/
def genPoissonBracket {N n : ℕ}
    (F G : SpatialJet (N + N) n × SpatialJet (N + N) n → ℝ)
    (φ π : ℝ → Fin N → ℝ) : ℝ :=
  poissonBracketOfDeriv
    (genFuncDerivPhi F φ π) (genFuncDerivPi F φ π)
    (genFuncDerivPhi G φ π) (genFuncDerivPi G φ π)

theorem poissonBracketOfDeriv_def {N : ℕ} (dFφ dFπ dGφ dGπ : ℝ → Fin N → ℝ) :
    poissonBracketOfDeriv dFφ dFπ dGφ dGπ =
      ∑ α : Fin N, ∫ x : ℝ, (dFφ x α * dGπ x α - dFπ x α * dGφ x α) := (rfl)
theorem genPoissonBracketNonAut_def {N n : ℕ}
    (F G : ℝ → SpatialJet (N + N) n × SpatialJet (N + N) n → ℝ) (φ π : ℝ → Fin N → ℝ) :
    genPoissonBracketNonAut F G φ π =
      poissonBracketOfDeriv
        (genFuncDerivPhiNonAut F φ π) (genFuncDerivPiNonAut F φ π)
        (genFuncDerivPhiNonAut G φ π) (genFuncDerivPiNonAut G φ π) := (rfl)
theorem genPoissonBracket_def {N n : ℕ}
    (F G : SpatialJet (N + N) n × SpatialJet (N + N) n → ℝ) (φ π : ℝ → Fin N → ℝ) :
    genPoissonBracket F G φ π =
      poissonBracketOfDeriv
        (genFuncDerivPhi F φ π) (genFuncDerivPi F φ π)
        (genFuncDerivPhi G φ π) (genFuncDerivPi G φ π) := (rfl)
theorem genPoissonBracket_eq_nonAut {N n : ℕ}
    (F G : SpatialJet (N + N) n × SpatialJet (N + N) n → ℝ) (φ π : ℝ → Fin N → ℝ) :
    genPoissonBracket F G φ π = genPoissonBracketNonAut (fun _ ↦ F) (fun _ ↦ G) φ π := by
  have hPhi : ∀ H : SpatialJet (N + N) n × SpatialJet (N + N) n → ℝ,
      genFuncDerivPhi H φ π = genFuncDerivPhiNonAut (fun _ ↦ H) φ π := fun H ↦
    funext fun x ↦ funext fun α ↦ genFuncDerivPhi_eq_nonAut H φ π x α
  have hPi : ∀ H : SpatialJet (N + N) n × SpatialJet (N + N) n → ℝ,
      genFuncDerivPi H φ π = genFuncDerivPiNonAut (fun _ ↦ H) φ π := fun H ↦
    funext fun x ↦ funext fun α ↦ genFuncDerivPi_eq_nonAut H φ π x α
  rw [genPoissonBracket_def, genPoissonBracketNonAut_def, hPhi F, hPi F, hPhi G, hPi G]

@[simp] theorem poissonBracketOfDeriv_zero_left {N : ℕ} (dGφ dGπ : ℝ → Fin N → ℝ) :
    poissonBracketOfDeriv 0 0 dGφ dGπ = 0 := by simp [poissonBracketOfDeriv_def]
@[simp] theorem poissonBracketOfDeriv_zero_right {N : ℕ} (dFφ dFπ : ℝ → Fin N → ℝ) :
    poissonBracketOfDeriv dFφ dFπ 0 0 = 0 := by simp [poissonBracketOfDeriv_def]
@[simp] theorem poissonBracketOfDeriv_self {N : ℕ} (dFφ dFπ : ℝ → Fin N → ℝ) :
    poissonBracketOfDeriv dFφ dFπ dFφ dFπ = 0 := by simp [poissonBracketOfDeriv_def, mul_comm]
@[simp] theorem genPoissonBracketNonAut_self {N n : ℕ}
    (F : ℝ → SpatialJet (N + N) n × SpatialJet (N + N) n → ℝ) (φ π : ℝ → Fin N → ℝ) :
    genPoissonBracketNonAut F F φ π = 0 := poissonBracketOfDeriv_self _ _
@[simp] theorem genPoissonBracket_self {N n : ℕ}
    (F : SpatialJet (N + N) n × SpatialJet (N + N) n → ℝ) (φ π : ℝ → Fin N → ℝ) :
    genPoissonBracket F F φ π = 0 := poissonBracketOfDeriv_self _ _

theorem genPoissonBracketNonAut_antisymm {N n : ℕ}
    (F G : ℝ → SpatialJet (N + N) n × SpatialJet (N + N) n → ℝ) (φ π : ℝ → Fin N → ℝ) :
    genPoissonBracketNonAut F G φ π = -genPoissonBracketNonAut G F φ π := by
  simp only [genPoissonBracketNonAut_def, poissonBracketOfDeriv_def, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [← integral_neg]; exact integral_congr_ae (.of_forall fun x ↦ by ring)

theorem genPoissonBracket_antisymm {N n : ℕ}
    (F G : SpatialJet (N + N) n × SpatialJet (N + N) n → ℝ) (φ π : ℝ → Fin N → ℝ) :
    genPoissonBracket F G φ π = -genPoissonBracket G F φ π := by
  rw [genPoissonBracket_eq_nonAut, genPoissonBracketNonAut_antisymm, ← genPoissonBracket_eq_nonAut]

theorem genPoissonBracket_eq_integral_sum {N n : ℕ}
    (F G : SpatialJet (N + N) n × SpatialJet (N + N) n → ℝ) (φ π : ℝ → Fin N → ℝ)
    (hint : ∀ α : Fin N, Integrable (fun x : ℝ ↦
      genFuncDerivPhi F φ π x α * genFuncDerivPi G φ π x α -
        genFuncDerivPi F φ π x α * genFuncDerivPhi G φ π x α)) :
    genPoissonBracket F G φ π =
      ∫ x : ℝ, ∑ α : Fin N,
        (genFuncDerivPhi F φ π x α * genFuncDerivPi G φ π x α -
          genFuncDerivPi F φ π x α * genFuncDerivPhi G φ π x α) := by
  rw [genPoissonBracket_def, poissonBracketOfDeriv_def,
    ← integral_finsetSum Finset.univ (fun α _ ↦ hint α)]

/-! ### Smeared Canonical Brackets (lines 287–288) -/

/-- Smeared canonical field density `η(x) φ^α(x)`. -/
def smearPhiDensity {N n : ℕ} (α : Fin N) (η : ℝ → ℝ) (x : ℝ)
    (p : SpatialJet (N + N) n × SpatialJet (N + N) n) : ℝ :=
  η x * p.1 (Fin.castAdd N α) 0

/-- Smeared conjugate momentum density `ζ(x) π_α(x)`. -/
def smearPiDensity {N n : ℕ} (α : Fin N) (ζ : ℝ → ℝ) (x : ℝ)
    (p : SpatialJet (N + N) n × SpatialJet (N + N) n) : ℝ :=
  ζ x * p.1 (Fin.natAdd N α) 0

theorem smearPhiDensity_def {N n : ℕ} (α : Fin N) (η : ℝ → ℝ) (x : ℝ)
    (p : SpatialJet (N + N) n × SpatialJet (N + N) n) :
    smearPhiDensity α η x p = η x * p.1 (Fin.castAdd N α) 0 := (rfl)
theorem smearPiDensity_def {N n : ℕ} (α : Fin N) (ζ : ℝ → ℝ) (x : ℝ)
    (p : SpatialJet (N + N) n × SpatialJet (N + N) n) :
    smearPiDensity α ζ x p = ζ x * p.1 (Fin.natAdd N α) 0 := (rfl)

@[simp] theorem smearPhiDensity_zero_weight {N n : ℕ} (α : Fin N) (x : ℝ)
    (p : SpatialJet (N + N) n × SpatialJet (N + N) n) :
    smearPhiDensity α 0 x p = 0 := by simp [smearPhiDensity_def]
@[simp] theorem smearPiDensity_zero_weight {N n : ℕ} (α : Fin N) (x : ℝ)
    (p : SpatialJet (N + N) n × SpatialJet (N + N) n) :
    smearPiDensity α 0 x p = 0 := by simp [smearPiDensity_def]

/-- Order-zero simplification of `genFuncDerivNonAut` when higher-order partials vanish. -/
theorem genFuncDerivNonAut_orderZero {M n : ℕ}
    (F : ℝ → SpatialJet M n × SpatialJet M n → ℝ) (ψ : ℝ → Fin M → ℝ) (x : ℝ) (γ : Fin M)
    (hz : ∀ (y : ℝ) (k : Fin (n + 1)), k ≠ 0 →
      spatialPartialLoc (F y) (spatialJetPair M n ψ y) γ k = 0 ∧
      spatialPartialRefl (F y) (spatialJetPair M n ψ y) γ k = 0) :
    genFuncDerivNonAut F ψ x γ =
      spatialPartialLoc (F x) (spatialJetPair M n ψ x) γ 0 +
        spatialPartialRefl (F (-x)) (spatialJetPair M n ψ (-x)) γ 0 := by
  rw [genFuncDerivNonAut_def, genFuncDerivNonAutLocal_def, genFuncDerivNonAutReflected_def,
    Finset.sum_eq_single (0 : Fin (n + 1))
      (fun k _ hk ↦ by simp [funext fun y ↦ (hz y k hk).1])
      (fun h ↦ absurd (Finset.mem_univ _) h),
    Finset.sum_eq_single (0 : Fin (n + 1))
      (fun k _ hk ↦ by simp [funext fun y ↦ (hz y k hk).2])
      (fun h ↦ absurd (Finset.mem_univ _) h)]
  simp

/-- Continuous linear functional evaluating coordinate `(γ, 0)` of the first jet factor. -/
def evalJetCoordCLM (M n : ℕ) (γ : Fin M) :
    (SpatialJet M n × SpatialJet M n) →L[ℝ] ℝ where
  toFun p := p.1 γ 0
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := by fun_prop

@[simp] theorem evalJetCoordCLM_apply (M n : ℕ) (γ : Fin M)
    (p : SpatialJet M n × SpatialJet M n) : evalJetCoordCLM M n γ p = p.1 γ 0 := (rfl)

private lemma genFuncDerivNonAut_coord {M : ℕ} (n : ℕ) (γ₀ : Fin M) (w : ℝ → ℝ)
    (ψ : ℝ → Fin M → ℝ) (x : ℝ) (γ : Fin M) :
    genFuncDerivNonAut (n := n) (fun y p ↦ w y * p.1 γ₀ 0) ψ x γ =
      if γ = γ₀ then w x else 0 := by
  classical
  have hfd : ∀ (y : ℝ) (p v : SpatialJet M n × SpatialJet M n),
      fderiv ℝ (fun q : SpatialJet M n × SpatialJet M n ↦ w y * q.1 γ₀ 0) p v =
        w y * v.1 γ₀ 0 := fun y p v ↦ by
    have hd : HasFDerivAt (fun q : SpatialJet M n × SpatialJet M n ↦ w y * q.1 γ₀ 0)
        (w y • evalJetCoordCLM M n γ₀) p := (w y • evalJetCoordCLM M n γ₀).hasFDerivAt
    rw [hd.fderiv]; rfl
  rw [genFuncDerivNonAut_orderZero _ ψ x γ (fun y k hk ↦ ⟨?_, ?_⟩)]
  · simp_rw [spatialPartialLoc_def, spatialPartialRefl_def, hfd]
    by_cases h : γ = γ₀
    · subst h; simp
    · simp [h, Ne.symm h]
  · simp_rw [spatialPartialLoc_def, hfd]
    by_cases h : γ = γ₀
    · subst h; simp [hk.symm]
    · simp [Ne.symm h]
  · simp_rw [spatialPartialRefl_def, hfd]
    simp

@[simp] theorem genFuncDerivPhiNonAut_smearPhiDensity {N : ℕ} (n : ℕ) (α : Fin N) (η : ℝ → ℝ)
    (φ π : ℝ → Fin N → ℝ) (x : ℝ) (β : Fin N) :
    genFuncDerivPhiNonAut (n := n) (smearPhiDensity α η) φ π x β =
      if β = α then η x else 0 := by
  rw [genFuncDerivPhiNonAut_def]
  have heq : smearPhiDensity (N := N) (n := n) α η =
      fun y p ↦ η y * p.1 (Fin.castAdd N α) 0 := rfl
  rw [heq]
  simpa only [(Fin.castAdd_injective N N).eq_iff] using
    genFuncDerivNonAut_coord n (Fin.castAdd N α) η (packPhase φ π) x (Fin.castAdd N β)

@[simp] theorem genFuncDerivPiNonAut_smearPhiDensity {N : ℕ} (n : ℕ) (α : Fin N) (η : ℝ → ℝ)
    (φ π : ℝ → Fin N → ℝ) (x : ℝ) (β : Fin N) :
    genFuncDerivPiNonAut (n := n) (smearPhiDensity α η) φ π x β = 0 := by
  rw [genFuncDerivPiNonAut_def]
  have heq : smearPhiDensity (N := N) (n := n) α η =
      fun y p ↦ η y * p.1 (Fin.castAdd N α) 0 := rfl
  have hne : Fin.natAdd N β ≠ Fin.castAdd N α := Fin.ne_of_val_ne (by simp; omega)
  rw [heq]
  simpa only [hne, ↓reduceIte] using
    genFuncDerivNonAut_coord n (Fin.castAdd N α) η (packPhase φ π) x (Fin.natAdd N β)

@[simp] theorem genFuncDerivPhiNonAut_smearPiDensity {N : ℕ} (n : ℕ) (α : Fin N) (ζ : ℝ → ℝ)
    (φ π : ℝ → Fin N → ℝ) (x : ℝ) (β : Fin N) :
    genFuncDerivPhiNonAut (n := n) (smearPiDensity α ζ) φ π x β = 0 := by
  rw [genFuncDerivPhiNonAut_def]
  have heq : smearPiDensity (N := N) (n := n) α ζ =
      fun y p ↦ ζ y * p.1 (Fin.natAdd N α) 0 := rfl
  have hne : Fin.castAdd N β ≠ Fin.natAdd N α := Fin.ne_of_val_ne (by simp; omega)
  rw [heq]
  simpa only [hne, ↓reduceIte] using
    genFuncDerivNonAut_coord n (Fin.natAdd N α) ζ (packPhase φ π) x (Fin.castAdd N β)

@[simp] theorem genFuncDerivPiNonAut_smearPiDensity {N : ℕ} (n : ℕ) (α : Fin N) (ζ : ℝ → ℝ)
    (φ π : ℝ → Fin N → ℝ) (x : ℝ) (β : Fin N) :
    genFuncDerivPiNonAut (n := n) (smearPiDensity α ζ) φ π x β =
      if β = α then ζ x else 0 := by
  rw [genFuncDerivPiNonAut_def]
  have heq : smearPiDensity (N := N) (n := n) α ζ =
      fun y p ↦ ζ y * p.1 (Fin.natAdd N α) 0 := rfl
  rw [heq]
  simpa only [(Fin.natAdd_injective N N).eq_iff] using
    genFuncDerivNonAut_coord n (Fin.natAdd N α) ζ (packPhase φ π) x (Fin.natAdd N β)

/-- Smeared canonical Poisson bracket `{∫ η φ^α, ∫ ζ π_β} = δ_{αβ} ∫ η ζ` (lines 287–288). -/
@[simp] theorem genPoissonBracketNonAut_smearPhi_smearPi {N : ℕ} (n : ℕ) (α β : Fin N)
    (η ζ : ℝ → ℝ) (φ π : ℝ → Fin N → ℝ) :
    genPoissonBracketNonAut (n := n) (smearPhiDensity α η) (smearPiDensity β ζ) φ π =
      if α = β then ∫ x : ℝ, η x * ζ x else 0 := by
  classical
  simp only [genPoissonBracketNonAut_def, poissonBracketOfDeriv_def,
    genFuncDerivPhiNonAut_smearPhiDensity, genFuncDerivPiNonAut_smearPhiDensity,
    genFuncDerivPhiNonAut_smearPiDensity, genFuncDerivPiNonAut_smearPiDensity,
    zero_mul, sub_zero]
  by_cases hab : α = β
  · subst hab; rw [Fintype.sum_eq_single α (fun γ hγ ↦ by simp [hγ])]; simp
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hab]
    exact Finset.sum_eq_zero fun γ _ ↦ by
      by_cases hγα : γ = α
      · subst hγα; simp [hab]
      · simp [hγα]

/-- Smeared canonical Poisson bracket `{∫ η π_α, ∫ ζ φ^β} = -δ_{αβ} ∫ η ζ` (lines 287–288). -/
@[simp] theorem genPoissonBracketNonAut_smearPi_smearPhi {N : ℕ} (n : ℕ) (α β : Fin N)
    (η ζ : ℝ → ℝ) (φ π : ℝ → Fin N → ℝ) :
    genPoissonBracketNonAut (n := n) (smearPiDensity α η) (smearPhiDensity β ζ) φ π =
      if α = β then -(∫ x : ℝ, η x * ζ x) else 0 := by
  rw [genPoissonBracketNonAut_antisymm, genPoissonBracketNonAut_smearPhi_smearPi]
  by_cases hab : α = β
  · subst hab; simp [mul_comm]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hab,
      ite_eq_right_iff.mpr fun h ↦ absurd h.symm hab, neg_zero]

@[simp] theorem genPoissonBracketNonAut_smearPhi_smearPhi {N : ℕ} (n : ℕ) (α β : Fin N)
    (η ζ : ℝ → ℝ) (φ π : ℝ → Fin N → ℝ) :
    genPoissonBracketNonAut (n := n) (smearPhiDensity α η) (smearPhiDensity β ζ) φ π = 0 := by
  simp [genPoissonBracketNonAut_def, poissonBracketOfDeriv_def]

@[simp] theorem genPoissonBracketNonAut_smearPi_smearPi {N : ℕ} (n : ℕ) (α β : Fin N)
    (η ζ : ℝ → ℝ) (φ π : ℝ → Fin N → ℝ) :
    genPoissonBracketNonAut (n := n) (smearPiDensity α η) (smearPiDensity β ζ) φ π = 0 := by
  simp [genPoissonBracketNonAut_def, poissonBracketOfDeriv_def]

/-! ### Generalized Canonical Momenta, Velocity Hessian, and Legendre Transforms -/

/-- Generalized canonical velocity momentum `π_α(x, t) = ∂L/∂u^α_t(x, t) + [∂L/∂u^α_t(-x, t)]`. -/
def genVelocityMomentum {N n : ℕ} (L : FieldJet N n × FieldJet N n → ℝ)
    (u : ℝ → ℝ → Fin N → ℝ) (x t : ℝ) (α : Fin N) : ℝ :=
  partialVelLoc L (spaceTimeJetPair N n u x t) α +
    partialVelRefl L (spaceTimeJetPair N n u (-x) t) α

theorem genVelocityMomentum_def {N n : ℕ} (L : FieldJet N n × FieldJet N n → ℝ)
    (u : ℝ → ℝ → Fin N → ℝ) (x t : ℝ) (α : Fin N) :
    genVelocityMomentum L u x t α =
      partialVelLoc L (spaceTimeJetPair N n u x t) α +
        partialVelRefl L (spaceTimeJetPair N n u (-x) t) α := (rfl)

@[simp] theorem genVelocityMomentum_zero {N n : ℕ} (u : ℝ → ℝ → Fin N → ℝ) (x t : ℝ) (α : Fin N) :
    genVelocityMomentum (0 : FieldJet N n × FieldJet N n → ℝ) u x t α = 0 := by
  simp [genVelocityMomentum_def, partialVelLoc_def, partialVelRefl_def]

theorem genVelocityMomentum_eq_of_hasFDerivAt {N n : ℕ}
    {L : FieldJet N n × FieldJet N n → ℝ}
    {f₁ f₂ : FieldJet N n × FieldJet N n →L[ℝ] ℝ}
    {u : ℝ → ℝ → Fin N → ℝ} {x t : ℝ}
    (h₁ : HasFDerivAt L f₁ (spaceTimeJetPair N n u x t))
    (h₂ : HasFDerivAt L f₂ (spaceTimeJetPair N n u (-x) t)) (α : Fin N) :
    genVelocityMomentum L u x t α =
      f₁ ((Pi.single α 1, 0), 0) + f₂ (0, (Pi.single α 1, 0)) := by
  rw [genVelocityMomentum_def, partialVelLoc_eq_of_hasFDerivAt h₁ α,
    partialVelRefl_eq_of_hasFDerivAt h₂ α]

theorem genVelocityMomentum_of_local {N n : ℕ} {L : FieldJet N n × FieldJet N n → ℝ}
    (hloc : ∀ p₁ p₂ : FieldJet N n, L (p₁, p₂) = L (p₁, 0))
    {u : ℝ → ℝ → Fin N → ℝ} {x t : ℝ}
    (hL : DifferentiableAt ℝ L (spaceTimeJetPair N n u (-x) t)) (α : Fin N) :
    genVelocityMomentum L u x t α = partialVelLoc L (spaceTimeJetPair N n u x t) α := by
  have hvan : fderiv ℝ L (spaceTimeJetPair N n u (-x) t) (0, (Pi.single α 1, 0)) = 0 := by
    let p := spaceTimeJetPair N n u (-x) t
    have hg : HasFDerivAt (fun q : FieldJet N n ↦ (p.1, q))
        (ContinuousLinearMap.inr ℝ (FieldJet N n) (FieldJet N n)) p.2 :=
      (hasFDerivAt_const p.1 p.2).prodMk (hasFDerivAt_id p.2)
    have hcomp := hL.hasFDerivAt.comp p.2 hg
    have hconst : (L ∘ fun q : FieldJet N n ↦ (p.1, q)) = fun _ ↦ L (p.1, 0) :=
      funext fun q ↦ hloc p.1 q
    rw [hconst] at hcomp
    exact DFunLike.congr_fun (hcomp.unique (hasFDerivAt_const (L (p.1, 0)) p.2))
      (Pi.single α 1, 0)
  rw [genVelocityMomentum_def, partialVelRefl_def, hvan, add_zero]

/-- Local-local velocity Hessian block `∂²L / (∂v₁,ᵢ ∂v₁,ⱼ)` at `p`; see `genVelocityHessian`
for all four local, cross, and reflected blocks of the generalized velocity Hessian
(Eq. (25), line 244). -/
def velocityHessian {N n : ℕ} (L : FieldJet N n × FieldJet N n → ℝ)
    (p : FieldJet N n × FieldJet N n) (i j : Fin N) : ℝ :=
  fderiv ℝ (fun v : Fin N → ℝ ↦
    fderiv ℝ (fun w : Fin N → ℝ ↦ L ((w, p.1.2), p.2)) v (Pi.single i 1)) p.1.1 (Pi.single j 1)

theorem velocityHessian_def {N n : ℕ} (L : FieldJet N n × FieldJet N n → ℝ)
    (p : FieldJet N n × FieldJet N n) (i j : Fin N) :
    velocityHessian L p i j =
      fderiv ℝ (fun v : Fin N → ℝ ↦
        fderiv ℝ (fun w : Fin N → ℝ ↦ L ((w, p.1.2), p.2)) v (Pi.single i 1))
        p.1.1 (Pi.single j 1) := (rfl)

@[simp] theorem velocityHessian_zero {N n : ℕ} (p : FieldJet N n × FieldJet N n) (i j : Fin N) :
    velocityHessian (0 : FieldJet N n × FieldJet N n → ℝ) p i j = 0 := by
  simp [velocityHessian_def]

/-- Identical vanishing of the local velocity Hessian for Lagrangians affine in velocities. -/
theorem velocityHessian_eq_zero_of_affineVel {N n : ℕ}
    {L : FieldJet N n × FieldJet N n → ℝ}
    {A : SpatialJet N n → SpatialJet N n → ℝ}
    {B₁ B₂ : Fin N → SpatialJet N n → SpatialJet N n → ℝ}
    (hL : ∀ (v₁ v₂ : Fin N → ℝ) (s₁ s₂ : SpatialJet N n),
      L ((v₁, s₁), (v₂, s₂)) =
        A s₁ s₂ + (∑ α : Fin N, B₁ α s₁ s₂ * v₁ α) + (∑ α : Fin N, B₂ α s₁ s₂ * v₂ α))
    (p : FieldJet N n × FieldJet N n) (i j : Fin N) :
    velocityHessian L p i j = 0 := by
  rw [velocityHessian_def]
  let c₀ : ℝ := A p.1.2 p.2.2 + ∑ α : Fin N, B₂ α p.1.2 p.2.2 * p.2.1 α
  let lin : (Fin N → ℝ) →L[ℝ] ℝ :=
    ∑ α : Fin N, B₁ α p.1.2 p.2.2 •
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ ℝ) α
  have hslice : (fun w : Fin N → ℝ ↦ L ((w, p.1.2), p.2)) = fun w : Fin N → ℝ ↦ c₀ + lin w := by
    ext w; have hp2 : p.2 = (p.2.1, p.2.2) := Prod.mk.eta.symm
    rw [hp2, hL w p.2.1 p.1.2 p.2.2]
    simp only [c₀, lin, FunLike.coe_sum, Finset.sum_apply, smul_apply,
      ContinuousLinearMap.proj_apply, smul_eq_mul]; ring
  have hfd : ∀ v : Fin N → ℝ,
      fderiv ℝ (fun w : Fin N → ℝ ↦ L ((w, p.1.2), p.2)) v (Pi.single i 1) =
        lin (Pi.single i 1) := fun v ↦ by
    have hd : HasFDerivAt (fun w : Fin N → ℝ ↦ c₀ + lin w) (0 + lin) v :=
      (hasFDerivAt_const c₀ v).add lin.hasFDerivAt
    rw [hslice, hd.fderiv]; simp
  simp_rw [hfd]; simp

theorem velocityHessian_symm {N n : ℕ} {L : FieldJet N n × FieldJet N n → ℝ}
    (hL : ContDiff ℝ 2 L) (p : FieldJet N n × FieldJet N n) (i j : Fin N) :
    velocityHessian L p i j = velocityHessian L p j i := by
  have hslice : ContDiff ℝ 2 (fun w : Fin N → ℝ ↦ L ((w, p.1.2), p.2)) :=
    hL.comp ((contDiff_id.prodMk contDiff_const).prodMk contDiff_const)
  exact TauCeti.fderiv_fderiv_apply_comm hslice.contDiffAt (by simp)
    (Pi.single i 1) (Pi.single j 1)

/-- Full generalized velocity Hessian block `∂²L / (∂v_a^i ∂v_b^j)` on the full velocity pair
`(v₁, v₂) = (p.1.1, p.2.1)`, where `0` indexes the local velocity `v₁` and `1` indexes the
reflected velocity `v₂` (Eq. (25), line 244). -/
def genVelocityHessian {N n : ℕ} (L : FieldJet N n × FieldJet N n → ℝ)
    (p : FieldJet N n × FieldJet N n) (a b : Fin 2) (i j : Fin N) : ℝ :=
  fderiv ℝ (fun v : (Fin N → ℝ) × (Fin N → ℝ) ↦
    fderiv ℝ (fun w : (Fin N → ℝ) × (Fin N → ℝ) ↦ L ((w.1, p.1.2), (w.2, p.2.2))) v
      (if a = 0 then (Pi.single i 1, 0) else (0, Pi.single i 1)))
    (p.1.1, p.2.1)
    (if b = 0 then (Pi.single j 1, 0) else (0, Pi.single j 1))

theorem genVelocityHessian_def {N n : ℕ} (L : FieldJet N n × FieldJet N n → ℝ)
    (p : FieldJet N n × FieldJet N n) (a b : Fin 2) (i j : Fin N) :
    genVelocityHessian L p a b i j =
      fderiv ℝ (fun v : (Fin N → ℝ) × (Fin N → ℝ) ↦
        fderiv ℝ (fun w : (Fin N → ℝ) × (Fin N → ℝ) ↦ L ((w.1, p.1.2), (w.2, p.2.2))) v
          (if a = 0 then (Pi.single i 1, 0) else (0, Pi.single i 1)))
        (p.1.1, p.2.1)
        (if b = 0 then (Pi.single j 1, 0) else (0, Pi.single j 1)) := (rfl)

@[simp] theorem genVelocityHessian_zero {N n : ℕ} (p : FieldJet N n × FieldJet N n)
    (a b : Fin 2) (i j : Fin N) :
    genVelocityHessian (0 : FieldJet N n × FieldJet N n → ℝ) p a b i j = 0 := by
  simp [genVelocityHessian_def]

/-- For `C²` Lagrangians, the `(0, 0)` local-local block of `genVelocityHessian` coincides with
`velocityHessian`. -/
theorem genVelocityHessian_zero_zero_eq_velocityHessian {N n : ℕ}
    {L : FieldJet N n × FieldJet N n → ℝ} (hL : ContDiff ℝ 2 L)
    (p : FieldJet N n × FieldJet N n) (i j : Fin N) :
    genVelocityHessian L p 0 0 i j = velocityHessian L p i j := by
  let g : (Fin N → ℝ) × (Fin N → ℝ) → ℝ := fun w ↦ L ((w.1, p.1.2), (w.2, p.2.2))
  have hg : ContDiff ℝ 2 g :=
    hL.comp ((contDiff_fst.prodMk contDiff_const).prodMk (contDiff_snd.prodMk contDiff_const))
  have hslice_eq : (fun w : Fin N → ℝ ↦ L ((w, p.1.2), p.2)) = fun w : Fin N → ℝ ↦ g (w, p.2.1) :=
    funext fun w ↦ by simp [g]
  have hf1 : (fun v : Fin N → ℝ ↦
      fderiv ℝ (fun w : Fin N → ℝ ↦ L ((w, p.1.2), p.2)) v (Pi.single i 1)) =
      fun v : Fin N → ℝ ↦ fderiv ℝ g (v, p.2.1) (Pi.single i 1, 0) := by
    ext v; rw [hslice_eq]
    have hinl : HasFDerivAt (fun w : Fin N → ℝ ↦ (w, p.2.1))
        (ContinuousLinearMap.inl ℝ (Fin N → ℝ) (Fin N → ℝ)) v :=
      (hasFDerivAt_id v).prodMk (hasFDerivAt_const p.2.1 v)
    have hd : DifferentiableAt ℝ g (v, p.2.1) := (hg.differentiable (by decide)).differentiableAt
    rw [show (fun w : Fin N → ℝ ↦ g (w, p.2.1)) = g ∘ fun w ↦ (w, p.2.1) from rfl,
      (hd.hasFDerivAt.comp v hinl).fderiv]; rfl
  have houter : DifferentiableAt ℝ
      (fun u : (Fin N → ℝ) × (Fin N → ℝ) ↦ fderiv ℝ g u (Pi.single i 1, 0)) (p.1.1, p.2.1) :=
    ((hg.fderiv_right (m := 1) (by decide)).differentiable (by decide) _).clm_apply
      (differentiableAt_const _)
  have hinl0 : HasFDerivAt (fun v : Fin N → ℝ ↦ (v, p.2.1))
      (ContinuousLinearMap.inl ℝ (Fin N → ℝ) (Fin N → ℝ)) p.1.1 :=
    (hasFDerivAt_id p.1.1).prodMk (hasFDerivAt_const p.2.1 p.1.1)
  rw [velocityHessian_def, hf1, genVelocityHessian_def,
    show (fun v : Fin N → ℝ ↦ fderiv ℝ g (v, p.2.1) (Pi.single i 1, 0)) =
      (fun u ↦ fderiv ℝ g u (Pi.single i 1, 0)) ∘ fun v ↦ (v, p.2.1) from rfl,
    (houter.hasFDerivAt.comp p.1.1 hinl0).fderiv]
  simp [g]

/-- Identical vanishing of all four local/cross/reflected blocks of `genVelocityHessian` for
Lagrangians affine in the full velocity pair `(v₁, v₂)`. -/
theorem genVelocityHessian_eq_zero_of_affineVel {N n : ℕ}
    {L : FieldJet N n × FieldJet N n → ℝ}
    {A : SpatialJet N n → SpatialJet N n → ℝ}
    {B₁ B₂ : Fin N → SpatialJet N n → SpatialJet N n → ℝ}
    (hL : ∀ (v₁ v₂ : Fin N → ℝ) (s₁ s₂ : SpatialJet N n),
      L ((v₁, s₁), (v₂, s₂)) =
        A s₁ s₂ + (∑ α : Fin N, B₁ α s₁ s₂ * v₁ α) + (∑ α : Fin N, B₂ α s₁ s₂ * v₂ α))
    (p : FieldJet N n × FieldJet N n) (a b : Fin 2) (i j : Fin N) :
    genVelocityHessian L p a b i j = 0 := by
  rw [genVelocityHessian_def]
  let c₀ : ℝ := A p.1.2 p.2.2
  let lin : ((Fin N → ℝ) × (Fin N → ℝ)) →L[ℝ] ℝ :=
    (∑ α : Fin N, B₁ α p.1.2 p.2.2 •
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ ℝ) α).comp
        (ContinuousLinearMap.fst ℝ (Fin N → ℝ) (Fin N → ℝ))) +
    (∑ α : Fin N, B₂ α p.1.2 p.2.2 •
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ ℝ) α).comp
        (ContinuousLinearMap.snd ℝ (Fin N → ℝ) (Fin N → ℝ)))
  have hslice : (fun w : (Fin N → ℝ) × (Fin N → ℝ) ↦ L ((w.1, p.1.2), (w.2, p.2.2))) =
      fun w ↦ c₀ + lin w := by
    ext w; rw [hL w.1 w.2 p.1.2 p.2.2]
    simp only [c₀, lin, add_apply, FunLike.coe_sum, Finset.sum_apply,
      smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd', ContinuousLinearMap.proj_apply, smul_eq_mul]; ring
  have hfd : ∀ v : (Fin N → ℝ) × (Fin N → ℝ),
      fderiv ℝ (fun w : (Fin N → ℝ) × (Fin N → ℝ) ↦ L ((w.1, p.1.2), (w.2, p.2.2))) v
        (if a = 0 then (Pi.single i 1, 0) else (0, Pi.single i 1)) =
        lin (if a = 0 then (Pi.single i 1, 0) else (0, Pi.single i 1)) := fun v ↦ by
    have hd : HasFDerivAt (fun w : (Fin N → ℝ) × (Fin N → ℝ) ↦ c₀ + lin w) (0 + lin) v :=
      (hasFDerivAt_const c₀ v).add lin.hasFDerivAt
    rw [hslice, hd.fderiv]; simp
  simp_rw [hfd]; simp

/-- Symmetry `genVelocityHessian L p a b i j = genVelocityHessian L p b a j i` across all
local, cross, and reflected velocity blocks for `C²` Lagrangians. -/
theorem genVelocityHessian_symm {N n : ℕ} {L : FieldJet N n × FieldJet N n → ℝ}
    (hL : ContDiff ℝ 2 L) (p : FieldJet N n × FieldJet N n) (a b : Fin 2) (i j : Fin N) :
    genVelocityHessian L p a b i j = genVelocityHessian L p b a j i := by
  have hslice : ContDiff ℝ 2
      (fun w : (Fin N → ℝ) × (Fin N → ℝ) ↦ L ((w.1, p.1.2), (w.2, p.2.2))) :=
    hL.comp ((contDiff_fst.prodMk contDiff_const).prodMk (contDiff_snd.prodMk contDiff_const))
  exact TauCeti.fderiv_fderiv_apply_comm hslice.contDiffAt (by simp) _ _

/-- Same-point (`δ(x - y)`) generalized second velocity derivative kernel
`∂²L/∂v₁,ᵢ∂v₁,ⱼ(x) + ∂²L/∂v₂,ᵢ∂v₂,ⱼ(-x)` evaluated on a field `u` at `(x, t)`
(Eq. (25), line 244). -/
def genVelocityHessianDiag {N n : ℕ} (L : FieldJet N n × FieldJet N n → ℝ)
    (u : ℝ → ℝ → Fin N → ℝ) (x t : ℝ) (i j : Fin N) : ℝ :=
  genVelocityHessian L (spaceTimeJetPair N n u x t) 0 0 i j +
    genVelocityHessian L (spaceTimeJetPair N n u (-x) t) 1 1 i j

/-- Reflected-point (`δ(x + y)`) generalized second velocity derivative kernel
`∂²L/∂v₁,ᵢ∂v₂,ⱼ(x) + ∂²L/∂v₂,ᵢ∂v₁,ⱼ(-x)` evaluated on a field `u` at `(x, t)`
(Eq. (25), line 244). -/
def genVelocityHessianRefl {N n : ℕ} (L : FieldJet N n × FieldJet N n → ℝ)
    (u : ℝ → ℝ → Fin N → ℝ) (x t : ℝ) (i j : Fin N) : ℝ :=
  genVelocityHessian L (spaceTimeJetPair N n u x t) 0 1 i j +
    genVelocityHessian L (spaceTimeJetPair N n u (-x) t) 1 0 i j

theorem genVelocityHessianDiag_def {N n : ℕ} (L : FieldJet N n × FieldJet N n → ℝ)
    (u : ℝ → ℝ → Fin N → ℝ) (x t : ℝ) (i j : Fin N) :
    genVelocityHessianDiag L u x t i j =
      genVelocityHessian L (spaceTimeJetPair N n u x t) 0 0 i j +
        genVelocityHessian L (spaceTimeJetPair N n u (-x) t) 1 1 i j := (rfl)

theorem genVelocityHessianRefl_def {N n : ℕ} (L : FieldJet N n × FieldJet N n → ℝ)
    (u : ℝ → ℝ → Fin N → ℝ) (x t : ℝ) (i j : Fin N) :
    genVelocityHessianRefl L u x t i j =
      genVelocityHessian L (spaceTimeJetPair N n u x t) 0 1 i j +
        genVelocityHessian L (spaceTimeJetPair N n u (-x) t) 1 0 i j := (rfl)

theorem genVelocityHessianDiag_eq_zero_of_affineVel {N n : ℕ}
    {L : FieldJet N n × FieldJet N n → ℝ}
    {A : SpatialJet N n → SpatialJet N n → ℝ}
    {B₁ B₂ : Fin N → SpatialJet N n → SpatialJet N n → ℝ}
    (hL : ∀ (v₁ v₂ : Fin N → ℝ) (s₁ s₂ : SpatialJet N n),
      L ((v₁, s₁), (v₂, s₂)) =
        A s₁ s₂ + (∑ α : Fin N, B₁ α s₁ s₂ * v₁ α) + (∑ α : Fin N, B₂ α s₁ s₂ * v₂ α))
    (u : ℝ → ℝ → Fin N → ℝ) (x t : ℝ) (i j : Fin N) :
    genVelocityHessianDiag L u x t i j = 0 := by
  rw [genVelocityHessianDiag_def,
    genVelocityHessian_eq_zero_of_affineVel hL _ 0 0 i j,
    genVelocityHessian_eq_zero_of_affineVel hL _ 1 1 i j, add_zero]

theorem genVelocityHessianRefl_eq_zero_of_affineVel {N n : ℕ}
    {L : FieldJet N n × FieldJet N n → ℝ}
    {A : SpatialJet N n → SpatialJet N n → ℝ}
    {B₁ B₂ : Fin N → SpatialJet N n → SpatialJet N n → ℝ}
    (hL : ∀ (v₁ v₂ : Fin N → ℝ) (s₁ s₂ : SpatialJet N n),
      L ((v₁, s₁), (v₂, s₂)) =
        A s₁ s₂ + (∑ α : Fin N, B₁ α s₁ s₂ * v₁ α) + (∑ α : Fin N, B₂ α s₁ s₂ * v₂ α))
    (u : ℝ → ℝ → Fin N → ℝ) (x t : ℝ) (i j : Fin N) :
    genVelocityHessianRefl L u x t i j = 0 := by
  rw [genVelocityHessianRefl_def,
    genVelocityHessian_eq_zero_of_affineVel hL _ 0 1 i j,
    genVelocityHessian_eq_zero_of_affineVel hL _ 1 0 i j, add_zero]

/-- Standard Legendre Hamiltonian density `ℋ_L = ∑_α π_α φ^α_t - L` (line 270). -/
def legendreHamStd {N n : ℕ} (L : FieldJet N n × FieldJet N n → ℝ)
    (φ π φ_t : ℝ → Fin N → ℝ) (x : ℝ) : ℝ :=
  (∑ α : Fin N, π x α * φ_t x α) -
    L ((φ_t x, spatialJet N n φ x), (φ_t (-x), spatialJet N n φ (-x)))

/-- Spatially symmetric Legendre Hamiltonian density (line 274). -/
def legendreHamSym {N n : ℕ} (L : FieldJet N n × FieldJet N n → ℝ)
    (φ π φ_t : ℝ → Fin N → ℝ) (x : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (∑ α : Fin N, (π x α * φ_t x α + π (-x) α * φ_t (-x) α)) -
    L ((φ_t x, spatialJet N n φ x), (φ_t (-x), spatialJet N n φ (-x)))

theorem legendreHamStd_def {N n : ℕ} (L : FieldJet N n × FieldJet N n → ℝ)
    (φ π φ_t : ℝ → Fin N → ℝ) (x : ℝ) :
    legendreHamStd L φ π φ_t x =
      (∑ α : Fin N, π x α * φ_t x α) -
        L ((φ_t x, spatialJet N n φ x), (φ_t (-x), spatialJet N n φ (-x))) := (rfl)
theorem legendreHamSym_def {N n : ℕ} (L : FieldJet N n × FieldJet N n → ℝ)
    (φ π φ_t : ℝ → Fin N → ℝ) (x : ℝ) :
    legendreHamSym L φ π φ_t x =
      (1 / 2 : ℝ) * (∑ α : Fin N, (π x α * φ_t x α + π (-x) α * φ_t (-x) α)) -
        L ((φ_t x, spatialJet N n φ x), (φ_t (-x), spatialJet N n φ (-x))) := (rfl)

/-- Equivalence of spatial integrals of symmetric and standard Legendre Hamiltonians. -/
theorem integral_legendreHamSym_eq_std {N n : ℕ} (L : FieldJet N n × FieldJet N n → ℝ)
    (φ π φ_t : ℝ → Fin N → ℝ)
    (hπ : ∀ α : Fin N, Integrable (fun x : ℝ ↦ π x α * φ_t x α))
    (hL : Integrable (fun x : ℝ ↦
      L ((φ_t x, spatialJet N n φ x), (φ_t (-x), spatialJet N n φ (-x))))) :
    ∫ x : ℝ, legendreHamSym L φ π φ_t x = ∫ x : ℝ, legendreHamStd L φ π φ_t x := by
  have hπ_refl : ∀ α : Fin N, Integrable (fun x : ℝ ↦ π (-x) α * φ_t (-x) α) :=
    fun α ↦ (hπ α).comp_neg
  have hsum1 : Integrable (fun x : ℝ ↦
      (1 / 2 : ℝ) * ∑ α : Fin N, (π x α * φ_t x α + π (-x) α * φ_t (-x) α)) :=
    (integrable_finsetSum Finset.univ fun α _ ↦ (hπ α).add (hπ_refl α)).const_mul _
  have hsum2 : Integrable (fun x : ℝ ↦ ∑ α : Fin N, π x α * φ_t x α) :=
    integrable_finsetSum Finset.univ fun α _ ↦ hπ α
  have h_eq : ∀ α : Fin N, (∫ x : ℝ, (π x α * φ_t x α + π (-x) α * φ_t (-x) α)) =
      2 * ∫ x : ℝ, π x α * φ_t x α := fun α ↦ by
    rw [integral_add (hπ α) (hπ_refl α),
      integral_comp_neg_eq_self (fun x : ℝ ↦ π x α * φ_t x α), two_mul]
  have hπ_sum : ∀ α : Fin N,
      Integrable (fun x : ℝ ↦ π x α * φ_t x α + π (-x) α * φ_t (-x) α) :=
    fun α ↦ (hπ α).add (hπ_refl α)
  simp_rw [legendreHamSym_def, legendreHamStd_def]
  rw [integral_sub hsum1 hL, integral_sub hsum2 hL, integral_const_mul,
    integral_finsetSum Finset.univ (fun α _ ↦ hπ_sum α),
    integral_finsetSum Finset.univ (fun α _ ↦ hπ α)]
  simp_rw [h_eq]; rw [← Finset.mul_sum]; ring

end Papers.arxiv_2609_22066
