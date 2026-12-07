module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hong Liu, "Ramp, Plateau, and Wormholes
   without Averaging, and Hyper-non-perturbative Structures in Gravity", arXiv:2608.02743 (v2),
   https://arxiv.org/abs/2608.02743. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Star.Subalgebra
public import Mathlib.Analysis.InnerProductSpace.GramMatrix
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import TauCeti.Analysis.StarAlgebra.GNS.Basic
public import TauCeti.Analysis.StarAlgebra.GNS.Bounded

/-!
# Smooth Filter Projection and Multiverse GNS Hilbert Space

Macroscopic smooth/erratic decompositions, conditional smooth filters onto `*`-subalgebras,
positive scalar filters, multiverse GNS and completed Hilbert spaces, wormhole Gram positivity
tower, and non-vacuity realizations on `Matrix (Fin 2) (Fin 2) ℂ` and `Fin 3 → ℂ`.

## Main declarations

* `smoothPart`, `erraticPart`, `connectedSubalgebraFilter`, `IsSmoothFilter`: conditional filter.
* `map_star_of_star_mul_self_nonneg`: positivity `F (a* a) ≥ 0` implies `F (a*) = (F a)*`.
* `scalarSmooth`, `scalarErratic`, `connectedFilter`: scalar filter of `StarPositiveFunctional`.
* `multiverseVacuum`, `multiverseState`, `multiverseErratic`, `hilbertMultiverseVacuum`,
  `hilbertMultiverseState`, `hilbertMultiverseErratic`: multiverse GNS states and overlaps.
* `connectedWormholeGram`, `connectedWormholeGram_posSemidef`: Gram positivity tower.
* `weightedTrace`, `threeModeState`: intended-domain non-vacuity realizations.

## Source correspondence

`erratic_draft_revised.tex` (`arXiv:2608.02743v2`), Sec. 1.1 and Sec. 4.2.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_02743

open TauCeti
open scoped ComplexOrder InnerProductSpace

section LinearFilter
variable {A : Type*} [Ring A] [Module ℂ A]

/-- The smooth macroscopic component `F a` extracted by a `ℂ`-linear filter `F`. -/
def smoothPart (F : A →ₗ[ℂ] A) : A →ₗ[ℂ] A := F
/-- Definitional unfolding for `smoothPart`. -/
theorem smoothPart_def (F : A →ₗ[ℂ] A) : smoothPart F = F := by rfl
@[simp] theorem smoothPart_apply (F : A →ₗ[ℂ] A) (a : A) : smoothPart F a = F a := by rfl

/-- The erratic microscopic remainder `a - F a` relative to a `ℂ`-linear filter `F`. -/
def erraticPart (F : A →ₗ[ℂ] A) : A →ₗ[ℂ] A := LinearMap.id - F
/-- Definitional unfolding for `erraticPart`. -/
theorem erraticPart_def (F : A →ₗ[ℂ] A) : erraticPart F = LinearMap.id - F := by rfl
@[simp] theorem erraticPart_apply (F : A →ₗ[ℂ] A) (a : A) : erraticPart F a = a - F a := by rfl

/-- Connected two-point filter `F (a * b) - F a * F b` of an operator-valued filter `F`. -/
def connectedSubalgebraFilter (F : A →ₗ[ℂ] A) (a b : A) : A := F (a * b) - F a * F b
/-- Definitional unfolding for `connectedSubalgebraFilter`. -/
theorem connectedSubalgebraFilter_def (F : A →ₗ[ℂ] A) (a b : A) :
    connectedSubalgebraFilter F a b = F (a * b) - F a * F b := by rfl

/-- Macroscopic decomposition `a = smoothPart F a + erraticPart F a`. -/
theorem eq_smoothPart_add_erraticPart (F : A →ₗ[ℂ] A) (a : A) :
    a = smoothPart F a + erraticPart F a := by simp [add_sub_cancel]

/-- An idempotent filter annihilates its erratic part: `F (erraticPart F a) = 0`. -/
theorem map_erraticPart_eq_zero (F : A →ₗ[ℂ] A) (hIdem : ∀ x, F (F x) = F x) (a : A) :
    F (erraticPart F a) = 0 := by simp [hIdem a]

/-- An idempotent filter fixes its smooth part: `F (smoothPart F a) = smoothPart F a`. -/
theorem map_smoothPart_eq_self (F : A →ₗ[ℂ] A) (hIdem : ∀ x, F (F x) = F x) (a : A) :
    F (smoothPart F a) = smoothPart F a := by simpa using hIdem a

end LinearFilter

section SubalgebraFilter
variable {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A]

/-- Connected filter identity for an idempotent conditional filter onto a `*`-subalgebra `S`. -/
theorem connectedSubalgebraFilter_eq_map_erraticPart (S : StarSubalgebra ℂ A) (F : A →ₗ[ℂ] A)
    (hRange : ∀ a, F a ∈ S)
    (hMul : ∀ ⦃s⦄, s ∈ S → ∀ a, F (s * a) = s * F a ∧ F (a * s) = F a * s)
    (hIdem : ∀ a, F (F a) = F a) (a b : A) :
    connectedSubalgebraFilter F a b = F (erraticPart F a * erraticPart F b) := by
  rw [connectedSubalgebraFilter_def, erraticPart_apply, erraticPart_apply]
  have hL : ∀ x, F (F a * x) = F a * F x := fun x ↦ (hMul (hRange a) x).1
  have hR : ∀ x, F (x * F b) = F x * F b := fun x ↦ (hMul (hRange b) x).2
  have hSub : (a - F a) * (b - F b) = a * b - a * F b - F a * b + F a * F b := by noncomm_ring
  rw [hSub, map_add, map_sub, map_sub, hR a, hL b, hL (F b), hIdem b]; abel

/-- A `ℂ`-linear map `F : A →ₗ[ℂ] A` is a smooth conditional filter onto a `*`-subalgebra `S`
if it preserves `1`, maps into `S`, and is an `S`-bimodule map. -/
structure IsSmoothFilter (S : StarSubalgebra ℂ A) (F : A →ₗ[ℂ] A) : Prop where
  /-- The unit element is fixed (`F 1 = 1`). -/
  map_one : F 1 = 1
  /-- Values of `F` lie in `S`. -/
  mem_smooth : ∀ a, F a ∈ S
  /-- Left `S`-linearity on `S`. -/
  map_mul_left : ∀ ⦃s⦄, s ∈ S → ∀ a, F (s * a) = s * F a
  /-- Right `S`-linearity on `S`. -/
  map_mul_right : ∀ ⦃s⦄, s ∈ S → ∀ a, F (a * s) = F a * s

/-- Every element of `S` is fixed by a smooth filter onto `S`. -/
theorem IsSmoothFilter.map_mem_smooth {S : StarSubalgebra ℂ A} {F : A →ₗ[ℂ] A}
    (hF : IsSmoothFilter S F) {s : A} (hs : s ∈ S) : F s = s := by
  simpa [hF.map_one] using hF.map_mul_left hs 1

/-- A smooth conditional filter is idempotent: `F (F a) = F a`. -/
theorem IsSmoothFilter.idem {S : StarSubalgebra ℂ A} {F : A →ₗ[ℂ] A}
    (hF : IsSmoothFilter S F) (a : A) : F (F a) = F a := hF.map_mem_smooth (hF.mem_smooth a)

/-- A smooth conditional filter annihilates `erraticPart F a`. -/
theorem IsSmoothFilter.map_erraticPart_eq_zero {S : StarSubalgebra ℂ A} {F : A →ₗ[ℂ] A}
    (hF : IsSmoothFilter S F) (a : A) : F (erraticPart F a) = 0 :=
  Papers.arxiv_2608_02743.map_erraticPart_eq_zero F hF.idem a

/-- Connected filter identity for any smooth conditional filter onto `S`. -/
theorem IsSmoothFilter.connectedSubalgebraFilter_eq {S : StarSubalgebra ℂ A} {F : A →ₗ[ℂ] A}
    (hF : IsSmoothFilter S F) (a b : A) :
    connectedSubalgebraFilter F a b = F (erraticPart F a * erraticPart F b) :=
  connectedSubalgebraFilter_eq_map_erraticPart S F hF.mem_smooth
    (fun _ hs x ↦ ⟨hF.map_mul_left hs x, hF.map_mul_right hs x⟩) hF.idem a b

end SubalgebraFilter

section PositivityStar

/-- Any `ℂ`-linear map `F : A →ₗ[ℂ] B` into a star-ordered `ℂ`-algebra satisfying
`0 ≤ F (star a * a)` preserves `*`: `F (star a) = star (F a)`. -/
theorem map_star_of_star_mul_self_nonneg {A B : Type*}
    [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A]
    [Ring B] [PartialOrder B] [StarRing B] [StarOrderedRing B] [Module ℂ B] [StarModule ℂ B]
    (F : A →ₗ[ℂ] B) (hPos : ∀ a : A, 0 ≤ F (star a * a)) (a : A) :
    F (star a) = star (F a) := by
  have hsa : ∀ x : A, star (F (star x * x)) = F (star x * x) :=
    fun x ↦ (IsSelfAdjoint.of_nonneg (hPos x)).star_eq
  have h1 : star (F 1) = F 1 := by simpa using hsa 1
  have hA : star (F (star a)) + star (F a) = F (star a) + F a := by
    have h := hsa (1 + a)
    have hm : star (1 + a) * (1 + a) = 1 + star a + a + star a * a := by
      rw [star_add, star_one]; noncomm_ring
    rw [hm, map_add, map_add, map_add, star_add, star_add, star_add, h1, hsa a] at h
    have h' := add_right_cancel h; rw [add_assoc, add_assoc] at h'; exact add_left_cancel h'
  have hB : star (F (star a)) - star (F a) = -F (star a) + F a := by
    have h := hsa (1 + Complex.I • a)
    have hII : Complex.I * (-Complex.I) = 1 := by rw [mul_neg, Complex.I_mul_I, neg_neg]
    have hm : star (1 + Complex.I • a) * (1 + Complex.I • a) =
        1 + (-Complex.I) • star a + Complex.I • a + star a * a := by
      rw [star_add, star_one, star_smul, Complex.star_def, Complex.conj_I, add_mul, mul_add,
        mul_add, ← add_assoc, one_mul, one_mul, mul_one, mul_smul_comm, smul_mul_assoc,
        smul_smul, hII, one_smul]; abel
    rw [hm, map_add, map_add, map_add, map_smul, map_smul, star_add, star_add, star_add,
      h1, hsa a, star_smul, star_smul, star_neg, Complex.star_def, Complex.conj_I, neg_neg] at h
    have h' := add_right_cancel h; rw [add_assoc, add_assoc] at h'
    have hB0 := congrArg (fun z : B ↦ (-Complex.I) • z) (add_left_cancel h')
    have h1' : (-Complex.I) * Complex.I = 1 := by rw [neg_mul, Complex.I_mul_I, neg_neg]
    have h2' : (-Complex.I) * (-Complex.I) = -1 := by rw [neg_mul_neg, Complex.I_mul_I]
    simp only [smul_add, smul_smul, h1', h2', neg_one_smul, one_smul, ← sub_eq_add_neg] at hB0
    exact hB0
  have hdiff : (2 : ℂ) • star (F a) = (2 : ℂ) • F (star a) := by
    calc (2 : ℂ) • star (F a)
        = (star (F (star a)) + star (F a)) - (star (F (star a)) - star (F a)) := by
          rw [two_smul]; abel
      _ = (F (star a) + F a) - (-F (star a) + F a) := congrArg₂ (· - ·) hA hB
      _ = (2 : ℂ) • F (star a) := by rw [two_smul]; abel
  exact ((smul_right_inj (two_ne_zero : (2 : ℂ) ≠ 0)).mp hdiff).symm

end PositivityStar

section ScalarFilterCore
variable {A : Type*} [Ring A] [StarRing A] [Module ℂ A]

/-- Scalar smooth component `φ a • 1` induced by a positive functional `φ`. -/
def scalarSmooth (φ : StarPositiveFunctional A) : A →ₗ[ℂ] A :=
  LinearMap.smulRight φ.toLinearMap (1 : A)
/-- Definitional unfolding for `scalarSmooth`. -/
theorem scalarSmooth_def (φ : StarPositiveFunctional A) :
    scalarSmooth φ = LinearMap.smulRight φ.toLinearMap (1 : A) := by rfl
@[simp] theorem scalarSmooth_apply (φ : StarPositiveFunctional A) (a : A) :
    scalarSmooth φ a = φ a • (1 : A) := by rfl

/-- Scalar erratic remainder `a - φ a • 1` induced by a positive functional `φ`. -/
def scalarErratic (φ : StarPositiveFunctional A) : A →ₗ[ℂ] A := erraticPart (scalarSmooth φ)
/-- Definitional unfolding for `scalarErratic`. -/
theorem scalarErratic_def (φ : StarPositiveFunctional A) :
    scalarErratic φ = erraticPart (scalarSmooth φ) := by rfl
@[simp] theorem scalarErratic_apply (φ : StarPositiveFunctional A) (a : A) :
    scalarErratic φ a = a - φ a • (1 : A) := by rfl

/-- Connected two-point correlator `φ (a * b) - φ a * φ b` of a positive functional `φ`. -/
def connectedFilter (φ : StarPositiveFunctional A) (a b : A) : ℂ := φ (a * b) - φ a * φ b
/-- Definitional unfolding for `connectedFilter`. -/
theorem connectedFilter_def (φ : StarPositiveFunctional A) (a b : A) :
    connectedFilter φ a b = φ (a * b) - φ a * φ b := by rfl

/-- The `n × n` connected wormhole Gram matrix of `scalarErratic` observables. -/
def connectedWormholeGram (φ : StarPositiveFunctional A) {n : ℕ} (Z : Fin n → A) :
    Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j ↦ φ (star (scalarErratic φ (Z i)) * scalarErratic φ (Z j))
/-- Definitional unfolding for `connectedWormholeGram`. -/
theorem connectedWormholeGram_def (φ : StarPositiveFunctional A) {n : ℕ} (Z : Fin n → A) :
    connectedWormholeGram φ Z =
      Matrix.of fun i j ↦ φ (star (scalarErratic φ (Z i)) * scalarErratic φ (Z j)) := by rfl
@[simp] theorem connectedWormholeGram_apply (φ : StarPositiveFunctional A) {n : ℕ} (Z : Fin n → A)
    (i j : Fin n) :
    connectedWormholeGram φ Z i j = φ (star (scalarErratic φ (Z i)) * scalarErratic φ (Z j)) := by
  rfl

/-- Macroscopic decomposition `scalarSmooth φ a + scalarErratic φ a = a`. -/
theorem scalarSmooth_add_scalarErratic (φ : StarPositiveFunctional A) (a : A) :
    scalarSmooth φ a + scalarErratic φ a = a := by simp [add_sub_cancel]

/-- A normalized positive functional annihilates its scalar erratic part. -/
theorem apply_scalarErratic_eq_zero (φ : StarPositiveFunctional A) (h1 : φ 1 = 1) (a : A) :
    φ (scalarErratic φ a) = 0 := by
  simp only [scalarErratic_apply, map_sub, map_smul, smul_eq_mul, h1, mul_one, sub_self]

/-- The scalar smooth filter annihilates the scalar erratic part when `φ 1 = 1`. -/
theorem scalarSmooth_scalarErratic_eq_zero (φ : StarPositiveFunctional A) (h1 : φ 1 = 1) (a : A) :
    scalarSmooth φ (scalarErratic φ a) = 0 := by
  rw [scalarSmooth_apply, apply_scalarErratic_eq_zero φ h1 a, zero_smul]

/-- The scalar smooth filter is idempotent when `φ 1 = 1`. -/
theorem scalarSmooth_idem (φ : StarPositiveFunctional A) (h1 : φ 1 = 1) (a : A) :
    scalarSmooth φ (scalarSmooth φ a) = scalarSmooth φ a := by simp [h1]

end ScalarFilterCore

section ScalarFilterAlgebra
variable {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A]

/-- Connected filter identity: `connectedFilter` equals `φ` on the product of erratic parts. -/
theorem connectedFilter_eq_apply_erratic (φ : StarPositiveFunctional A) (h1 : φ 1 = 1) (a b : A) :
    connectedFilter φ a b = φ (scalarErratic φ a * scalarErratic φ b) := by
  rw [connectedFilter_def, scalarErratic_apply, scalarErratic_apply]
  have hmul : (a - φ a • (1 : A)) * (b - φ b • (1 : A)) =
      a * b - φ b • a - φ a • b + (φ a * φ b) • (1 : A) := by
    rw [sub_mul, mul_sub, mul_sub, mul_smul_comm, smul_mul_assoc, smul_mul_assoc, mul_smul_comm,
      mul_one, one_mul, smul_smul, mul_one]; abel
  rw [hmul, map_add, map_sub, map_sub, map_smul, map_smul, map_smul, h1]
  simp only [smul_eq_mul, mul_one]; ring

/-- Factorization with connected wormhole correction. -/
theorem apply_mul_eq_mul_add_erratic (φ : StarPositiveFunctional A) (h1 : φ 1 = 1) (a b : A) :
    φ (a * b) = φ a * φ b + φ (scalarErratic φ a * scalarErratic φ b) := by
  rw [← connectedFilter_eq_apply_erratic φ h1 a b, connectedFilter_def]; ring

end ScalarFilterAlgebra

section ScalarFilterStar
variable {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A]

/-- The scalar smooth filter commutes with `*`. -/
theorem scalarSmooth_star (φ : StarPositiveFunctional A) (a : A) :
    scalarSmooth φ (star a) = star (scalarSmooth φ a) := by simp [φ.map_star a]

/-- The scalar erratic part commutes with `*`. -/
theorem scalarErratic_star (φ : StarPositiveFunctional A) (a : A) :
    scalarErratic φ (star a) = star (scalarErratic φ a) := by simp [φ.map_star a]

/-- A normalized positive functional induces a smooth conditional filter onto `⊥`. -/
theorem isSmoothFilter_scalarSmooth (φ : StarPositiveFunctional A) (h1 : φ 1 = 1) :
    IsSmoothFilter (⊥ : StarSubalgebra ℂ A) (scalarSmooth φ) where
  map_one := by simp [h1]
  mem_smooth a := by
    rw [scalarSmooth_apply, ← Algebra.algebraMap_eq_smul_one]
    exact algebraMap_mem (⊥ : StarSubalgebra ℂ A) (φ a)
  map_mul_left s hs a := by
    change s ∈ (⊥ : Subalgebra ℂ A) at hs; rw [Algebra.mem_bot] at hs; rcases hs with ⟨c, rfl⟩
    simp only [scalarSmooth_apply, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
      map_smul, smul_smul]
  map_mul_right s hs a := by
    change s ∈ (⊥ : Subalgebra ℂ A) at hs; rw [Algebra.mem_bot] at hs; rcases hs with ⟨c, rfl⟩
    simp only [scalarSmooth_apply, Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one,
      map_smul, smul_smul, mul_comm c (φ a)]

end ScalarFilterStar

section MultiverseGNS
variable {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A]

/-- The multiverse vacuum vector `|Ω⟩` in `φ.GNS`. -/
noncomputable def multiverseVacuum (φ : StarPositiveFunctional A) : φ.GNS := φ.cyclicVector
/-- Definitional unfolding for `multiverseVacuum`. -/
theorem multiverseVacuum_def (φ : StarPositiveFunctional A) :
    multiverseVacuum φ = φ.cyclicVector := by rfl

/-- The multiverse state vector `|X⟩` associated with `a : A` in `φ.GNS`. -/
noncomputable def multiverseState (φ : StarPositiveFunctional A) : A →ₗ[ℂ] φ.GNS := φ.classMap
/-- Definitional unfolding for `multiverseState`. -/
theorem multiverseState_def (φ : StarPositiveFunctional A) : multiverseState φ = φ.classMap := by
  rfl
@[simp] theorem multiverseState_apply (φ : StarPositiveFunctional A) (a : A) :
    multiverseState φ a = φ.classMap a := by rfl

/-- The erratic multiverse state `|X̂⟩` associated with `scalarErratic φ a` in `φ.GNS`. -/
noncomputable def multiverseErratic (φ : StarPositiveFunctional A) : A →ₗ[ℂ] φ.GNS :=
  φ.classMap.comp (scalarErratic φ)
/-- Definitional unfolding for `multiverseErratic`. -/
theorem multiverseErratic_def (φ : StarPositiveFunctional A) :
    multiverseErratic φ = φ.classMap.comp (scalarErratic φ) := by rfl
@[simp] theorem multiverseErratic_apply (φ : StarPositiveFunctional A) (a : A) :
    multiverseErratic φ a = φ.classMap (scalarErratic φ a) := by rfl

/-- The vacuum vector is the state vector of `1 : A`. -/
theorem multiverseVacuum_eq_multiverseState_one (φ : StarPositiveFunctional A) :
    multiverseVacuum φ = multiverseState φ 1 := by
  rw [multiverseVacuum_def, φ.cyclicVector_def, multiverseState_apply]

/-- Self-overlap of the multiverse vacuum: `⟪|Ω⟩, |Ω⟩⟫ = φ 1`. -/
theorem inner_multiverseVacuum_self (φ : StarPositiveFunctional A) :
    ⟪multiverseVacuum φ, multiverseVacuum φ⟫_ℂ = φ 1 := φ.inner_cyclicVector_self

/-- Unit norm of the multiverse vacuum when `φ 1 = 1`. -/
theorem norm_multiverseVacuum (φ : StarPositiveFunctional A) (h1 : φ 1 = 1) :
    ‖multiverseVacuum φ‖ = 1 := φ.norm_cyclicVector h1

/-- Orthogonal state decomposition `|X⟩ = φ a • |Ω⟩ + |X̂⟩` in `φ.GNS`. -/
theorem multiverseState_eq_smul_vacuum_add_erratic (φ : StarPositiveFunctional A) (a : A) :
    multiverseState φ a = φ a • multiverseVacuum φ + multiverseErratic φ a := by
  rw [multiverseState_apply, multiverseVacuum_def, φ.cyclicVector_def, multiverseErratic_apply,
    scalarErratic_apply, map_sub, map_smul]; abel

/-- Every erratic multiverse state is orthogonal to the vacuum: `⟪|Ω⟩, |X̂⟩⟫ = 0`. -/
theorem inner_multiverseVacuum_erratic (φ : StarPositiveFunctional A) (h1 : φ 1 = 1) (a : A) :
    ⟪multiverseVacuum φ, multiverseErratic φ a⟫_ℂ = 0 := by
  rw [multiverseVacuum_def, multiverseErratic_apply, φ.inner_cyclicVector_classMap,
    apply_scalarErratic_eq_zero φ h1 a]

/-- Vacuum overlap `⟪|Ω⟩, |X⟩⟫ = φ a` in `φ.GNS`. -/
theorem inner_multiverseVacuum_state (φ : StarPositiveFunctional A) (a : A) :
    ⟪multiverseVacuum φ, multiverseState φ a⟫_ℂ = φ a := φ.inner_cyclicVector_classMap a

/-- Inner product of erratic multiverse states equals the connected wormhole overlap. -/
theorem inner_multiverseErratic_erratic (φ : StarPositiveFunctional A) (a b : A) :
    ⟪multiverseErratic φ a, multiverseErratic φ b⟫_ℂ =
      φ (star (scalarErratic φ a) * scalarErratic φ b) := φ.inner_classMap _ _

/-- Under `φ 1 = 1`, `⟪|X̂₁⟩, |X̂₂⟩⟫ = connectedFilter φ (star a) b`. -/
theorem inner_multiverseErratic_eq_connectedFilter (φ : StarPositiveFunctional A) (h1 : φ 1 = 1)
    (a b : A) :
    ⟪multiverseErratic φ a, multiverseErratic φ b⟫_ℂ = connectedFilter φ (star a) b := by
  rw [inner_multiverseErratic_erratic, ← scalarErratic_star,
    ← connectedFilter_eq_apply_erratic φ h1]

/-- Two-state overlap in `φ.GNS`. -/
theorem inner_multiverseState_state (φ : StarPositiveFunctional A) (h1 : φ 1 = 1) (a b : A) :
    ⟪multiverseState φ a, multiverseState φ b⟫_ℂ =
      star (φ a) * φ b + φ (star (scalarErratic φ a) * scalarErratic φ b) := by
  rw [multiverseState_apply, multiverseState_apply, φ.inner_classMap, ← scalarErratic_star,
    ← connectedFilter_eq_apply_erratic φ h1, connectedFilter_def, φ.map_star a]; ring

/-- Two-boundary vacuum overlap in `φ.GNS`. -/
theorem inner_multiverseVacuum_state_mul (φ : StarPositiveFunctional A) (h1 : φ 1 = 1) (a b : A) :
    ⟪multiverseVacuum φ, multiverseState φ (a * b)⟫_ℂ =
      φ a * φ b + φ (scalarErratic φ a * scalarErratic φ b) := by
  rw [inner_multiverseVacuum_state, apply_mul_eq_mul_add_erratic φ h1 a b]

/-- The multiverse vacuum vector `|Ω⟩` in `φ.HilbertGNS`. -/
noncomputable def hilbertMultiverseVacuum (φ : StarPositiveFunctional A) : φ.HilbertGNS :=
  φ.hilbertCyclicVector
/-- Definitional unfolding for `hilbertMultiverseVacuum`. -/
theorem hilbertMultiverseVacuum_def (φ : StarPositiveFunctional A) :
    hilbertMultiverseVacuum φ = φ.hilbertCyclicVector := by rfl

/-- The multiverse state vector `|X⟩` in `φ.HilbertGNS`. -/
noncomputable def hilbertMultiverseState (φ : StarPositiveFunctional A) : A →ₗ[ℂ] φ.HilbertGNS :=
  φ.hilbertClassMap
/-- Definitional unfolding for `hilbertMultiverseState`. -/
theorem hilbertMultiverseState_def (φ : StarPositiveFunctional A) :
    hilbertMultiverseState φ = φ.hilbertClassMap := by rfl
@[simp] theorem hilbertMultiverseState_apply (φ : StarPositiveFunctional A) (a : A) :
    hilbertMultiverseState φ a = φ.hilbertClassMap a := by rfl

/-- The erratic multiverse state `|X̂⟩` in `φ.HilbertGNS`. -/
noncomputable def hilbertMultiverseErratic (φ : StarPositiveFunctional A) :
    A →ₗ[ℂ] φ.HilbertGNS := φ.hilbertClassMap.comp (scalarErratic φ)
/-- Definitional unfolding for `hilbertMultiverseErratic`. -/
theorem hilbertMultiverseErratic_def (φ : StarPositiveFunctional A) :
    hilbertMultiverseErratic φ = φ.hilbertClassMap.comp (scalarErratic φ) := by rfl
@[simp] theorem hilbertMultiverseErratic_apply (φ : StarPositiveFunctional A) (a : A) :
    hilbertMultiverseErratic φ a = φ.hilbertClassMap (scalarErratic φ a) := by rfl

/-- Orthogonal decomposition `|X⟩ = φ a • |Ω⟩ + |X̂⟩` in `φ.HilbertGNS`. -/
theorem hilbertMultiverseState_eq_smul_vacuum_add_erratic (φ : StarPositiveFunctional A) (a : A) :
    hilbertMultiverseState φ a =
      φ a • hilbertMultiverseVacuum φ + hilbertMultiverseErratic φ a := by
  rw [hilbertMultiverseState_apply, hilbertMultiverseVacuum_def, φ.hilbertCyclicVector_def,
    hilbertMultiverseErratic_apply, scalarErratic_apply, map_sub, map_smul]; abel

/-- Orthogonality `⟪|Ω⟩, |X̂⟩⟫ = 0` in `φ.HilbertGNS`. -/
theorem inner_hilbertMultiverseVacuum_erratic (φ : StarPositiveFunctional A) (h1 : φ 1 = 1)
    (a : A) : ⟪hilbertMultiverseVacuum φ, hilbertMultiverseErratic φ a⟫_ℂ = 0 := by
  rw [hilbertMultiverseVacuum_def, hilbertMultiverseErratic_apply,
    φ.inner_hilbertCyclicVector_hilbertClassMap, apply_scalarErratic_eq_zero φ h1 a]

/-- Vacuum overlap `⟪|Ω⟩, |X⟩⟫ = φ a` in `φ.HilbertGNS`. -/
theorem inner_hilbertMultiverseVacuum_state (φ : StarPositiveFunctional A) (a : A) :
    ⟪hilbertMultiverseVacuum φ, hilbertMultiverseState φ a⟫_ℂ = φ a :=
  φ.inner_hilbertCyclicVector_hilbertClassMap a

/-- Two-state overlap in `φ.HilbertGNS`. -/
theorem inner_hilbertMultiverseState_state (φ : StarPositiveFunctional A) (h1 : φ 1 = 1) (a b : A) :
    ⟪hilbertMultiverseState φ a, hilbertMultiverseState φ b⟫_ℂ =
      star (φ a) * φ b + φ (star (scalarErratic φ a) * scalarErratic φ b) := by
  rw [hilbertMultiverseState_apply, hilbertMultiverseState_apply, φ.inner_hilbertClassMap,
    ← scalarErratic_star, ← connectedFilter_eq_apply_erratic φ h1, connectedFilter_def,
    φ.map_star a]; ring

/-- Two-boundary vacuum overlap in `φ.HilbertGNS`. -/
theorem inner_hilbertMultiverseVacuum_state_mul (φ : StarPositiveFunctional A) (h1 : φ 1 = 1)
    (a b : A) : ⟪hilbertMultiverseVacuum φ, hilbertMultiverseState φ (a * b)⟫_ℂ =
      φ a * φ b + φ (scalarErratic φ a * scalarErratic φ b) := by
  rw [inner_hilbertMultiverseVacuum_state, apply_mul_eq_mul_add_erratic φ h1 a b]

/-- `connectedWormholeGram φ Z` equals the Gram matrix of the erratic vectors in `φ.GNS`. -/
theorem connectedWormholeGram_eq_gram (φ : StarPositiveFunctional A) {n : ℕ} (Z : Fin n → A) :
    connectedWormholeGram φ Z = Matrix.gram ℂ (fun i ↦ multiverseErratic φ (Z i)) := by
  ext i j; rw [connectedWormholeGram_apply, Matrix.gram_apply, inner_multiverseErratic_erratic]

/-- Wormhole positivity tower: `connectedWormholeGram φ Z` is positive semidefinite. -/
theorem connectedWormholeGram_posSemidef (φ : StarPositiveFunctional A) {n : ℕ} (Z : Fin n → A) :
    (connectedWormholeGram φ Z).PosSemidef := by
  rw [connectedWormholeGram_eq_gram]; exact Matrix.posSemidef_gram ℂ _

/-- The connected wormhole Gram matrix is Hermitian for every `n : ℕ` and `Z : Fin n → A`. -/
theorem connectedWormholeGram_isHermitian (φ : StarPositiveFunctional A) {n : ℕ} (Z : Fin n → A) :
    (connectedWormholeGram φ Z).IsHermitian := (connectedWormholeGram_posSemidef φ Z).isHermitian

/-- Under `φ 1 = 1`, `connectedWormholeGram φ Z i j = connectedFilter φ (star (Z i)) (Z j)`. -/
theorem connectedWormholeGram_eq_connectedFilter (φ : StarPositiveFunctional A) (h1 : φ 1 = 1)
    {n : ℕ} (Z : Fin n → A) (i j : Fin n) :
    connectedWormholeGram φ Z i j = connectedFilter φ (star (Z i)) (Z j) := by
  rw [connectedWormholeGram_apply, ← scalarErratic_star, ← connectedFilter_eq_apply_erratic φ h1]

/-- Under `φ 1 = 1`, `(Matrix.of fun i j ↦ connectedFilter φ (star (Z i)) (Z j)).PosSemidef`. -/
theorem connectedFilter_matrix_posSemidef (φ : StarPositiveFunctional A) (h1 : φ 1 = 1)
    {n : ℕ} (Z : Fin n → A) :
    (Matrix.of fun i j ↦ connectedFilter φ (star (Z i)) (Z j)).PosSemidef := by
  have heq : (Matrix.of fun i j ↦ connectedFilter φ (star (Z i)) (Z j)) =
      connectedWormholeGram φ Z :=
    Matrix.ext fun i j ↦ (connectedWormholeGram_eq_connectedFilter φ h1 Z i j).symm
  rw [heq]; exact connectedWormholeGram_posSemidef φ Z

/-- Connected variance nonnegativity: `0 ≤ connectedFilter φ (star a) a` whenever `φ 1 = 1`. -/
theorem connectedFilter_star_self_nonneg (φ : StarPositiveFunctional A) (h1 : φ 1 = 1) (a : A) :
    0 ≤ connectedFilter φ (star a) a := by
  simpa using (connectedFilter_matrix_posSemidef φ h1 ![a]).diag_nonneg (i := 0)

/-- Quadratic form nonnegativity across the `n`-boundary wormhole Gram tower. -/
theorem connectedWormholeGram_quadratic_nonneg (φ : StarPositiveFunctional A) {n : ℕ}
    (Z : Fin n → A) (c : Fin n → ℂ) :
    0 ≤ ∑ i : Fin n, ∑ j : Fin n, star (c i) * connectedWormholeGram φ Z i j * c j := by
  have h := (connectedWormholeGram_posSemidef φ Z).dotProduct_mulVec_nonneg c
  simpa [dotProduct, Matrix.mulVec, Finset.mul_sum, mul_assoc] using h

end MultiverseGNS

section NonVacuity

private lemma erratic_ne_zero_of_connected {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A]
    [StarModule ℂ A] (φ : StarPositiveFunctional A) (h1 : φ 1 = 1) {a : A}
    (hs : star a = a) (hc : connectedFilter φ a a ≠ 0) : multiverseErratic φ a ≠ 0 := by
  intro h; have hin : ⟪multiverseErratic φ a, multiverseErratic φ a⟫_ℂ = 0 := by
    rw [h, inner_zero_left]
  rw [inner_multiverseErratic_eq_connectedFilter φ h1, hs] at hin; exact hc hin

/-- Density-matrix state `M ↦ (2 / 3) * M 0 0 + (1 / 3) * M 1 1` on `Matrix (Fin 2) (Fin 2) ℂ`. -/
noncomputable def weightedTrace : StarPositiveFunctional (Matrix (Fin 2) (Fin 2) ℂ) where
  toFun M := (2 / 3 : ℂ) * M 0 0 + (1 / 3 : ℂ) * M 1 1
  map_add' M N := by simp only [Matrix.add_apply]; ring
  map_smul' c M := by simp only [Matrix.smul_apply, smul_eq_mul, RingHom.id_apply]; ring
  square_nonneg M := by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.star_apply]
    exact add_nonneg
      (mul_nonneg (by rw [Complex.nonneg_iff]; constructor <;> norm_num)
        (add_nonneg (star_mul_self_nonneg _) (star_mul_self_nonneg _)))
      (mul_nonneg (by simp) (add_nonneg (star_mul_self_nonneg _) (star_mul_self_nonneg _)))

@[simp] theorem weightedTrace_apply (M : Matrix (Fin 2) (Fin 2) ℂ) :
    weightedTrace M = (2 / 3 : ℂ) * M 0 0 + (1 / 3 : ℂ) * M 1 1 := by rfl

/-- Normalization `weightedTrace 1 = 1`. -/
theorem weightedTrace_one : weightedTrace 1 = 1 := by
  simp only [weightedTrace_apply, Matrix.one_apply_eq]; norm_num

/-- `scalarSmooth weightedTrace` satisfies `IsSmoothFilter ⊥`. -/
theorem weightedTrace_isSmoothFilter :
    IsSmoothFilter (⊥ : StarSubalgebra ℂ (Matrix (Fin 2) (Fin 2) ℂ))
      (scalarSmooth weightedTrace) := isSmoothFilter_scalarSmooth weightedTrace weightedTrace_one

/-- Rank-one projection `e₀₀` in `Matrix (Fin 2) (Fin 2) ℂ`. -/
def matrixDiagProj : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 1 else 0
/-- Off-diagonal shift `e₀₁` in `Matrix (Fin 2) (Fin 2) ℂ`. -/
def matrixShift : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 1 else 0

/-- Non-commutativity witness in `Matrix (Fin 2) (Fin 2) ℂ`: `e₀₀ * e₀₁ ≠ e₀₁ * e₀₀`. -/
theorem matrixDiagProj_mul_matrixShift_ne :
    matrixDiagProj * matrixShift ≠ matrixShift * matrixDiagProj := by
  intro h; have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 0 1) h
  simp [matrixDiagProj, matrixShift, Matrix.mul_apply] at h01

/-- Non-vanishing erratic part for `matrixDiagProj` under `weightedTrace`. -/
theorem scalarErratic_weightedTrace_ne_zero : scalarErratic weightedTrace matrixDiagProj ≠ 0 := by
  intro h; have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 0 0) h
  simp [scalarErratic_apply, weightedTrace_apply, matrixDiagProj] at h00; norm_num at h00

/-- Nonzero connected wormhole correlator on `Matrix (Fin 2) (Fin 2) ℂ` (`= 2 / 9`). -/
theorem connectedFilter_weightedTrace_ne_zero :
    connectedFilter weightedTrace matrixDiagProj matrixDiagProj ≠ 0 := by
  have hval : connectedFilter weightedTrace matrixDiagProj matrixDiagProj = 2 / 9 := by
    simp only [connectedFilter_def, weightedTrace_apply, matrixDiagProj, Matrix.mul_apply,
      Fin.sum_univ_two, Matrix.of_apply]; norm_num
  rw [hval]; norm_num

/-- Non-vanishing erratic GNS state on `Matrix (Fin 2) (Fin 2) ℂ`. -/
theorem multiverseErratic_weightedTrace_ne_zero :
    multiverseErratic weightedTrace matrixDiagProj ≠ 0 :=
  erratic_ne_zero_of_connected weightedTrace weightedTrace_one
    (by ext i j; fin_cases i <;> fin_cases j <;> simp [matrixDiagProj])
    connectedFilter_weightedTrace_ne_zero

/-- Non-uniform state `f ↦ (1 / 2) * f 0 + (1 / 3) * f 1 + (1 / 6) * f 2` on `Fin 3 → ℂ`. -/
noncomputable def threeModeState : StarPositiveFunctional (Fin 3 → ℂ) where
  toFun f := (1 / 2 : ℂ) * f 0 + (1 / 3 : ℂ) * f 1 + (1 / 6 : ℂ) * f 2
  map_add' f g := by simp only [Pi.add_apply]; ring
  map_smul' c f := by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring
  square_nonneg f := by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, Pi.mul_apply, Pi.star_apply]
    exact add_nonneg (add_nonneg (mul_nonneg (by simp) (star_mul_self_nonneg _))
      (mul_nonneg (by simp) (star_mul_self_nonneg _)))
      (mul_nonneg (by simp) (star_mul_self_nonneg _))

@[simp] theorem threeModeState_apply (f : Fin 3 → ℂ) :
    threeModeState f = (1 / 2 : ℂ) * f 0 + (1 / 3 : ℂ) * f 1 + (1 / 6 : ℂ) * f 2 := by rfl

/-- Normalization `threeModeState 1 = 1`. -/
theorem threeModeState_one : threeModeState 1 = 1 := by
  simp only [threeModeState_apply, Pi.one_apply]; norm_num

/-- `scalarSmooth threeModeState` satisfies `IsSmoothFilter ⊥`. -/
theorem threeModeState_isSmoothFilter :
    IsSmoothFilter (⊥ : StarSubalgebra ℂ (Fin 3 → ℂ)) (scalarSmooth threeModeState) :=
  isSmoothFilter_scalarSmooth threeModeState threeModeState_one

/-- First test observable on `Fin 3 → ℂ`. -/
def threeModeObsA : Fin 3 → ℂ := ![1, -1, 0]
/-- Second test observable on `Fin 3 → ℂ`. -/
def threeModeObsB : Fin 3 → ℂ := ![1, 0, -2]

/-- Non-vanishing erratic part on `Fin 3 → ℂ`. -/
theorem scalarErratic_threeModeState_ne_zero : scalarErratic threeModeState threeModeObsA ≠ 0 := by
  intro h; have h0 := congrArg (fun f : Fin 3 → ℂ ↦ f 0) h
  simp [scalarErratic_apply, threeModeState_apply, threeModeObsA] at h0; norm_num at h0

/-- Nonzero diagonal connected correlator on `Fin 3 → ℂ` (`= 29 / 36`). -/
theorem connectedFilter_threeModeState_ne_zero :
    connectedFilter threeModeState threeModeObsA threeModeObsA ≠ 0 := by
  have hval : connectedFilter threeModeState threeModeObsA threeModeObsA = 29 / 36 := by
    simp only [connectedFilter_def, threeModeState_apply, threeModeObsA, Pi.mul_apply]; norm_num
  rw [hval]; norm_num

/-- Nonzero cross connected correlator on `Fin 3 → ℂ` (`= 17 / 36`). -/
theorem connectedFilter_threeModeState_cross_ne_zero :
    connectedFilter threeModeState threeModeObsA threeModeObsB ≠ 0 := by
  have hval : connectedFilter threeModeState threeModeObsA threeModeObsB = 17 / 36 := by
    simp only [connectedFilter_def, threeModeState_apply, threeModeObsA, threeModeObsB,
      Pi.mul_apply]; norm_num
  rw [hval]; norm_num

/-- Non-vanishing erratic state in `threeModeState.GNS` and `threeModeState.HilbertGNS`. -/
theorem multiverseErratic_threeModeState_ne_zero :
    multiverseErratic threeModeState threeModeObsA ≠ 0 ∧
      hilbertMultiverseErratic threeModeState threeModeObsA ≠ 0 := by
  have hstar : star threeModeObsA = threeModeObsA := by
    ext i; fin_cases i <;> simp [threeModeObsA]
  refine ⟨erratic_ne_zero_of_connected threeModeState threeModeState_one hstar
    connectedFilter_threeModeState_ne_zero, fun h ↦ ?_⟩
  have hin : ⟪hilbertMultiverseErratic threeModeState threeModeObsA,
      hilbertMultiverseErratic threeModeState threeModeObsA⟫_ℂ = 0 := by rw [h, inner_zero_left]
  rw [hilbertMultiverseErratic_apply, threeModeState.inner_hilbertClassMap, ← scalarErratic_star,
    ← connectedFilter_eq_apply_erratic threeModeState threeModeState_one, hstar] at hin
  exact connectedFilter_threeModeState_ne_zero hin

end NonVacuity

end Papers.arxiv_2608_02743
