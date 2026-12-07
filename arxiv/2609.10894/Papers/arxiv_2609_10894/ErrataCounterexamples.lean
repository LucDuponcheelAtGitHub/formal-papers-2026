module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikita Lvov, "A dynamic point of view on
   universality for random matrices over finite local rings", arXiv:2609.10894v1,
   https://arxiv.org/abs/2609.10894v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.TrivSqZeroExt.Basic
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_2609_10894.BorderSchurCompression
public import Papers.arxiv_2609_10894.SawinWoodFormula

import Mathlib.Probability.ProductMeasure
import Papers.arxiv_2609_10894.SawinWoodMeasure

/-!
# Counterexample Witnesses for Source Statement Discrepancies

Concrete counterexamples on genuine finite commutative local rings documenting the two statement
discrepancies recorded in `README.md#formalization-notes` for `arXiv:2609.10894v1`, proved under
standard Lean axioms.

## Main declarations

* Untransposed unitriangular orbits and failure of corner-cokernel invariance (`ZMod 2`):
  `untransposedUnitriangularAction`, `untransposedUnitriangularOrbitRel`,
  `UntransposedUnitriangularOrbit`, `untransposedUnitriangularOrbitMap`,
  `untransposedUnitriangularOrbitMap_zmod2LowerMat_eq`, `modClass_cornerMatrix_zmod2LowerMat_ne`,
  `exists_untransposedOrbit_eq_and_cornerMatrix_modClass_ne`.
* Bottom-left orbit invariant and non-vanishing TV distance (`ZMod 3`):
  `untransposedUnitriangularAction_last_zero`, `bottomLeftOfUntransposedOrbit`,
  `unifUntransposedBorderOrbitLaw`, `iidUntransposedBorderOrbitLaw`,
  `probTvDist_untransposedBorderOrbitLaw_ge`, `zmod3HalfLaw`,
  `notSupportedOnAddSubgroupCoset_zmod3HalfLaw`,
  `one_third_le_probTvDist_untransposedBorderOrbitLaw_zmod3`,
  `not_tendsto_probTvDist_untransposedBorderOrbitLaw_zmod3`.
* Dual-number coset counterexample (`DualF2 := TrivSqZeroExt (ZMod 2) (ZMod 2)`): `DualF2`,
  `dualF2CosetLaw`, `dualF2CosetLaw_ideal_coset_lt_one`, `dualF2CosetLaw_subring_coset_lt_one`,
  `dualF2CosetLaw_nonUnitalSubring_coset_lt_one`,
  `not_notSupportedOnAddSubgroupCoset_dualF2CosetLaw`,
  `not_notSupportedOnIdealOrUnitSubringCoset_dualF2CosetLaw`,
  `cohenLenstraLocalWeight_dualF2_residueField_pos`,
  `exists_sq_card_matrixCoker_of_entries_in_coset`,
  `not_nonempty_matrixCoker_linearEquiv_residueField_of_entries_in_coset`,
  `cokerCornerProcess_dualF2CosetLaw_apply_residueField_eq_zero`,
  `not_tendsto_cokerCornerProcess_dualF2CosetLaw_residueField`,
  `not_tendsto_probTvDist_cokerCornerProcess_dualF2CosetLaw`,
  `cesaro_ergodic_event_dualF2CosetLaw_eq_zero`,
  `not_ae_tendsto_cesaro_cokerCornerProcess_dualF2CosetLaw`.

## Source correspondence

In Nikita Lvov, *A dynamic point of view on universality for random matrices over finite local
rings* (`arXiv:2609.10894v1`, `ErgodicUniversalityFinal.tex`):
* Section 2 (Equations (2.1)–(2.2), lines 223–253):
  unitriangular orbit map $t : \mathrm{Mat} \to T \backslash \mathrm{Mat} / T$ and bordered TV
  bound.
* Section 1.1 (line 177) and Section 2.1: non-concentration condition on $\xi$, asymptotic
  cokernel universality, and almost-sure Cesàro ergodic universality.

## Formalization Notes

* Under the literal untransposed upper-unitriangular action $(L, U) \mapsto L M U$, top-left
  corner cokernels fail to be orbit-invariant over `ZMod 2`, and $M_{n, 0}$ is strictly invariant,
  keeping the TV distance in Equation (2.2) (lines 233–253) at least $1 / 3$ for all
  $u, n \in \mathbb{N}$ over `ZMod 3` with $\xi = \tfrac{1}{2}(\delta_0 + \delta_1)$.
* Over `DualF2 := TrivSqZeroExt (ZMod 2) (ZMod 2)`
  ($\cong \mathbb{F}_2[\varepsilon]/(\varepsilon^2)$), `dualF2CosetLaw` avoids all translates of
  proper ideals and proper (unital or non-unital) subrings, yet concentrates on
  $\{0, 1 + \varepsilon\}$, forcing every matrix cokernel cardinality to be a square and
  preventing asymptotic and Cesàro convergence to $\mu_u(\mathbb{F}_2) > 0$.
-/

public section

open MeasureTheory ProbabilityTheory Filter Finset
open scoped BigOperators ENNReal NNReal Matrix Topology

namespace Papers.arxiv_2609_10894

/-! ### 1. Untransposed two-sided upper-unitriangular action -/

section UntransposedOrbit

/-- Untransposed two-sided upper-unitriangular action `(L, U) ↦ L * M * U`. -/
@[expose]
def untransposedUnitriangularAction {R : Type*} [CommRing R] {a b : ℕ}
    (L : Matrix (Fin a) (Fin a) R) (U : Matrix (Fin b) (Fin b) R)
    (M : Matrix (Fin a) (Fin b) R) : Matrix (Fin a) (Fin b) R := L * M * U

/-- Definitional unfolding of `untransposedUnitriangularAction`. -/
theorem untransposedUnitriangularAction_def {R : Type*} [CommRing R] {a b : ℕ}
    (L : Matrix (Fin a) (Fin a) R) (U : Matrix (Fin b) (Fin b) R)
    (M : Matrix (Fin a) (Fin b) R) : untransposedUnitriangularAction L U M = L * M * U := by rfl

/-- Equivalence relation of `T \ Mat / T` orbits under untransposed multiplication `L * M * U`. -/
@[expose]
def untransposedUnitriangularOrbitRel (R : Type*) [CommRing R] (a b : ℕ)
    (M₁ M₂ : Matrix (Fin a) (Fin b) R) : Prop :=
  ∃ L U, L.IsUpperUnitriangular ∧ U.IsUpperUnitriangular ∧
    M₂ = untransposedUnitriangularAction L U M₁

/-- Characterization of `untransposedUnitriangularOrbitRel`. -/
@[simp, grind =] theorem untransposedUnitriangularOrbitRel_iff (R : Type*) [CommRing R] (a b : ℕ)
    (M₁ M₂ : Matrix (Fin a) (Fin b) R) :
    untransposedUnitriangularOrbitRel R a b M₁ M₂ ↔
      ∃ L U, L.IsUpperUnitriangular ∧ U.IsUpperUnitriangular ∧
        M₂ = untransposedUnitriangularAction L U M₁ := by rfl

/-- Setoid of untransposed `T \ Mat / T` orbits on `Matrix (Fin a) (Fin b) R`. -/
@[expose]
def untransposedUnitriangularOrbitSetoid (R : Type*) [CommRing R] (a b : ℕ) :
    Setoid (Matrix (Fin a) (Fin b) R) where
  r := untransposedUnitriangularOrbitRel R a b
  iseqv :=
    { refl := fun M ↦ ⟨1, 1, Matrix.isUpperUnitriangular_one, Matrix.isUpperUnitriangular_one, by
        simp [untransposedUnitriangularAction_def]⟩
      symm := by
        rintro M₁ M₂ ⟨L, U, hL, hU, rfl⟩; refine ⟨L⁻¹, U⁻¹, hL.inv, hU.inv, ?_⟩
        rw [untransposedUnitriangularAction_def, untransposedUnitriangularAction_def]
        calc M₁ = (L⁻¹ * L) * M₁ * (U * U⁻¹) := by
              rw [Matrix.nonsing_inv_mul L hL.isUnit_det, Matrix.mul_nonsing_inv U hU.isUnit_det]
              simp
          _ = L⁻¹ * (L * M₁ * U) * U⁻¹ := by simp only [Matrix.mul_assoc]
      trans := by
        rintro M₁ M₂ M₃ ⟨L₁, U₁, hL₁, hU₁, rfl⟩ ⟨L₂, U₂, hL₂, hU₂, rfl⟩
        exact ⟨L₂ * L₁, U₁ * U₂, hL₂.mul hL₁, hU₁.mul hU₂, by
          simp only [untransposedUnitriangularAction_def, Matrix.mul_assoc]⟩ }

/-- Quotient space of untransposed `T \ Mat_{a × b}(R) / T` orbits. -/
@[expose]
def UntransposedUnitriangularOrbit (R : Type*) [CommRing R] (a b : ℕ) : Type _ :=
  Quotient (untransposedUnitriangularOrbitSetoid R a b)

instance instInhabitedUntransposedUnitriangularOrbit (R : Type*) [CommRing R] (a b : ℕ) :
    Inhabited (UntransposedUnitriangularOrbit R a b) :=
  ⟨Quotient.mk (untransposedUnitriangularOrbitSetoid R a b) 0⟩
instance instFiniteUntransposedUnitriangularOrbit (R : Type*) [CommRing R] [Finite R] (a b : ℕ) :
    Finite (UntransposedUnitriangularOrbit R a b) :=
  Quotient.finite (untransposedUnitriangularOrbitSetoid R a b)
instance instMeasurableSpaceUntransposedUnitriangularOrbit (R : Type*) [CommRing R] (a b : ℕ) :
    MeasurableSpace (UntransposedUnitriangularOrbit R a b) := ⊤
instance instMeasurableSingletonClassUntransposedUnitriangularOrbit (R : Type*) [CommRing R]
    (a b : ℕ) : MeasurableSingletonClass (UntransposedUnitriangularOrbit R a b) where
  measurableSet_singleton _ := trivial

/-- Quotient map sending `M : Matrix (Fin a) (Fin b) R` to its untransposed `T \ Mat / T` orbit. -/
@[expose]
def untransposedUnitriangularOrbitMap {R : Type*} [CommRing R] {a b : ℕ}
    (M : Matrix (Fin a) (Fin b) R) : UntransposedUnitriangularOrbit R a b :=
  Quotient.mk (untransposedUnitriangularOrbitSetoid R a b) M

/-- Definitional unfolding of `untransposedUnitriangularOrbitMap`. -/
theorem untransposedUnitriangularOrbitMap_def {R : Type*} [CommRing R] {a b : ℕ}
    (M : Matrix (Fin a) (Fin b) R) : untransposedUnitriangularOrbitMap M =
      Quotient.mk (untransposedUnitriangularOrbitSetoid R a b) M := by rfl

/-- Two matrices have the same untransposed orbit iff `untransposedUnitriangularOrbitRel` holds. -/
theorem untransposedUnitriangularOrbitMap_eq_iff {R : Type*} [CommRing R] {a b : ℕ}
    {M₁ M₂ : Matrix (Fin a) (Fin b) R} :
    untransposedUnitriangularOrbitMap M₁ = untransposedUnitriangularOrbitMap M₂ ↔
      untransposedUnitriangularOrbitRel R a b M₁ M₂ :=
  Quotient.eq (r := untransposedUnitriangularOrbitSetoid R a b)

/-- Acting by upper-unitriangular `(L, U)` preserves `untransposedUnitriangularOrbitMap`. -/
@[simp] theorem untransposedUnitriangularOrbitMap_action {R : Type*} [CommRing R] {a b : ℕ}
    {L : Matrix (Fin a) (Fin a) R} {U : Matrix (Fin b) (Fin b) R}
    (hL : L.IsUpperUnitriangular) (hU : U.IsUpperUnitriangular) (M : Matrix (Fin a) (Fin b) R) :
    untransposedUnitriangularOrbitMap (untransposedUnitriangularAction L U M) =
      untransposedUnitriangularOrbitMap M :=
  (untransposedUnitriangularOrbitMap_eq_iff.mpr ⟨L, U, hL, hU, rfl⟩).symm

end UntransposedOrbit

/-! ### 2. Failure of corner-cokernel invariance over `ZMod 2` -/

section CornerInvarianceCounterexample

/-- Explicit `2 × 2` matrix over `ZMod 2` with `1` at `(1, 0)` and `0` elsewhere. -/
def zmod2LowerMat : Matrix (Fin 2) (Fin 2) (ZMod 2) :=
  Matrix.of fun i j ↦ if i = 1 ∧ j = 0 then 1 else 0

/-- Definitional unfolding of `zmod2LowerMat`. -/
theorem zmod2LowerMat_def :
    zmod2LowerMat = Matrix.of fun i j ↦ if i = 1 ∧ j = 0 then 1 else 0 := by rfl

/-- Entrywise evaluation of `zmod2LowerMat`. -/
@[simp, grind =] theorem zmod2LowerMat_apply (i j : Fin 2) :
    zmod2LowerMat i j = if i = 1 ∧ j = 0 then 1 else 0 := by rfl

/-- Explicit `2 × 2` upper-unitriangular matrix over `ZMod 2` with `1` on and above the diagonal. -/
def zmod2UpperElim : Matrix (Fin 2) (Fin 2) (ZMod 2) :=
  Matrix.of fun i j ↦ if i ≤ j then 1 else 0

/-- Definitional unfolding of `zmod2UpperElim`. -/
theorem zmod2UpperElim_def : zmod2UpperElim = Matrix.of fun i j ↦ if i ≤ j then 1 else 0 := by rfl

/-- Entrywise evaluation of `zmod2UpperElim`. -/
@[simp, grind =] theorem zmod2UpperElim_apply (i j : Fin 2) :
    zmod2UpperElim i j = if i ≤ j then 1 else 0 := by rfl

/-- `zmod2UpperElim` is upper unitriangular. -/
theorem isUpperUnitriangular_zmod2UpperElim : zmod2UpperElim.IsUpperUnitriangular := by
  rw [Matrix.isUpperUnitriangular_def]
  refine ⟨fun i j (hji : j < i) ↦ ?_, fun i ↦ by simp⟩
  rw [zmod2UpperElim_apply, ite_eq_right_iff]; exact fun hij ↦ absurd hij (not_le.mpr hji)

/-- Matrix `zmod2UpperElim * zmod2LowerMat * 1` in the same untransposed orbit. -/
def zmod2ShiftedMat : Matrix (Fin 2) (Fin 2) (ZMod 2) :=
  untransposedUnitriangularAction zmod2UpperElim 1 zmod2LowerMat

/-- Definitional unfolding of `zmod2ShiftedMat`. -/
theorem zmod2ShiftedMat_def :
    zmod2ShiftedMat = untransposedUnitriangularAction zmod2UpperElim 1 zmod2LowerMat := by rfl

/-- `zmod2LowerMat` and `zmod2ShiftedMat` lie in the same untransposed `T \ Mat / T` orbit. -/
theorem untransposedUnitriangularOrbitMap_zmod2LowerMat_eq :
    untransposedUnitriangularOrbitMap zmod2LowerMat =
      untransposedUnitriangularOrbitMap zmod2ShiftedMat := by
  rw [zmod2ShiftedMat_def,
    untransposedUnitriangularOrbitMap_action isUpperUnitriangular_zmod2UpperElim
      Matrix.isUpperUnitriangular_one]

private lemma cornerMatrix_zmod2LowerMat_eq_zero :
    cornerMatrix zmod2LowerMat 1 1 (by decide) (by decide) = 0 := by
  ext r c; rw [Subsingleton.elim r 0, Subsingleton.elim c 0]; simp [cornerMatrix_apply]

private lemma cornerMatrix_zmod2ShiftedMat_eq_one :
    cornerMatrix zmod2ShiftedMat 1 1 (by decide) (by decide) = 1 := by
  ext r c; rw [Subsingleton.elim r 0, Subsingleton.elim c 0]
  simp [cornerMatrix_apply, zmod2ShiftedMat_def, untransposedUnitriangularAction_def,
    Matrix.mul_apply]

private lemma natCard_matrixCoker_zero_fin_one :
    Nat.card (matrixCoker (0 : Matrix (Fin 1) (Fin 1) (ZMod 2))) = 2 := by
  have hbot : LinearMap.range (0 : Matrix (Fin 1) (Fin 1) (ZMod 2)).mulVecLin = ⊥ := by
    rw [Matrix.mulVecLin_zero, LinearMap.range_zero]
  let e : matrixCoker (0 : Matrix (Fin 1) (Fin 1) (ZMod 2)) ≃ₗ[ZMod 2] (Fin 1 → ZMod 2) :=
    Submodule.quotEquivOfEqBot _ hbot
  rw [Nat.card_congr e.toEquiv, Nat.card_fun, Nat.card_eq_fintype_card, ZMod.card,
    Nat.card_eq_fintype_card, Fintype.card_fin, pow_one]

private lemma natCard_matrixCoker_one_fin_one :
    Nat.card (matrixCoker (1 : Matrix (Fin 1) (Fin 1) (ZMod 2))) = 1 := by
  have htop : LinearMap.range (1 : Matrix (Fin 1) (Fin 1) (ZMod 2)).mulVecLin = ⊤ := by
    rw [Matrix.mulVecLin_one, LinearMap.range_id]
  have : Subsingleton (matrixCoker (1 : Matrix (Fin 1) (Fin 1) (ZMod 2))) :=
    Submodule.Quotient.subsingleton_iff.mpr htop
  exact Nat.card_unique

/-- The `1 × 1` top-left corners of `zmod2LowerMat` and `zmod2ShiftedMat` have distinct cokernel
isomorphism classes over `ZMod 2`. -/
theorem modClass_cornerMatrix_zmod2LowerMat_ne :
    modClass (ZMod 2) (matrixCoker (cornerMatrix zmod2LowerMat 1 1 (by decide) (by decide))) ≠
      modClass (ZMod 2) (matrixCoker (cornerMatrix zmod2ShiftedMat 1 1 (by decide) (by decide))) :=
  fun heq ↦ by
    obtain ⟨e⟩ := (modClass_eq_iff (ZMod 2)).mp heq
    have hcard := Nat.card_congr e.toEquiv
    rw [cornerMatrix_zmod2LowerMat_eq_zero, cornerMatrix_zmod2ShiftedMat_eq_one,
      natCard_matrixCoker_zero_fin_one, natCard_matrixCoker_one_fin_one] at hcard
    omega

/-- Over the finite commutative local ring `ZMod 2`, there exist `2 × 2` matrices `M₁` and `M₂`
in the same untransposed `T \ Mat / T` orbit whose `1 × 1` top-left corners have non-isomorphic
cokernels. -/
theorem exists_untransposedOrbit_eq_and_cornerMatrix_modClass_ne :
    ∃ M₁ M₂ : Matrix (Fin 2) (Fin 2) (ZMod 2),
      untransposedUnitriangularOrbitMap M₁ = untransposedUnitriangularOrbitMap M₂ ∧
        modClass (ZMod 2) (matrixCoker (cornerMatrix M₁ 1 1 (by decide) (by decide))) ≠
          modClass (ZMod 2) (matrixCoker (cornerMatrix M₂ 1 1 (by decide) (by decide))) :=
  ⟨zmod2LowerMat, zmod2ShiftedMat, untransposedUnitriangularOrbitMap_zmod2LowerMat_eq,
    modClass_cornerMatrix_zmod2LowerMat_ne⟩

end CornerInvarianceCounterexample

private lemma half_dirac_add_dirac_eq_one {α : Type*} [MeasurableSpace α] {a b : α} {s : Set α}
    (hs : MeasurableSet s) (ha : a ∈ s) (hb : b ∈ s) :
    ((2 : ℝ≥0∞)⁻¹ • (Measure.dirac a + Measure.dirac b)) s = 1 := by
  rw [smul_apply, add_apply, Measure.dirac_apply' _ hs, Measure.dirac_apply' _ hs,
    Set.indicator_of_mem ha, Set.indicator_of_mem hb, Pi.one_apply, Pi.one_apply, smul_eq_mul,
    show (1 : ℝ≥0∞) + 1 = 2 by norm_num]
  exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)

/-! ### 3. Bottom-left orbit invariant and non-decaying TV distance on `ZMod 3` -/

section BottomLeftTVCounterexample

/-- Under untransposed multiplication `L * M * U` by upper-unitriangular matrices `L` and `U`,
the bottom-left `(Fin.last n, 0)` entry of any `(n + 1) × (m + 1)` matrix is invariant. -/
theorem untransposedUnitriangularAction_last_zero {R : Type*} [CommRing R] {n m : ℕ}
    {L : Matrix (Fin (n + 1)) (Fin (n + 1)) R} {U : Matrix (Fin (m + 1)) (Fin (m + 1)) R}
    (hL : L.IsUpperUnitriangular) (hU : U.IsUpperUnitriangular)
    (M : Matrix (Fin (n + 1)) (Fin (m + 1)) R) :
    untransposedUnitriangularAction L U M (Fin.last n) 0 = M (Fin.last n) 0 := by
  obtain ⟨hL_tri, hL_diag⟩ := (Matrix.isUpperUnitriangular_def L).mp hL
  obtain ⟨hU_tri, hU_diag⟩ := (Matrix.isUpperUnitriangular_def U).mp hU
  have hLM : ∀ c : Fin (m + 1), (L * M) (Fin.last n) c = M (Fin.last n) c := fun c ↦ by
    rw [Matrix.mul_apply, Finset.sum_eq_single (Fin.last n)]
    · rw [hL_diag (Fin.last n), one_mul]
    · intro k _ hk
      have hzero : L (Fin.last n) k = 0 := hL_tri (Fin.lt_last_iff_ne_last.mpr hk)
      rw [hzero, zero_mul]
    · exact fun hmem ↦ absurd (Finset.mem_univ _) hmem
  rw [untransposedUnitriangularAction_def, Matrix.mul_apply, Finset.sum_eq_single 0]
  · rw [hLM 0, hU_diag 0, mul_one]
  · intro k _ hk
    have hzero : U k 0 = 0 := hU_tri (Fin.pos_iff_ne_zero.mpr hk)
    rw [hzero, mul_zero]
  · exact fun hmem ↦ absurd (Finset.mem_univ _) hmem

/-- Well-defined bottom-left entry functional `(Fin.last n, 0)` on the untransposed orbit space
`UntransposedUnitriangularOrbit R (n + 1) (m + 1)`. -/
def bottomLeftOfUntransposedOrbit {R : Type*} [CommRing R] {n m : ℕ}
    (o : UntransposedUnitriangularOrbit R (n + 1) (m + 1)) : R :=
  Quotient.liftOn o (fun M ↦ M (Fin.last n) 0) fun M₁ M₂ ⟨L, U, hL, hU, hM₂⟩ ↦ by
    rw [hM₂, untransposedUnitriangularAction_last_zero hL hU]

/-- Evaluating `bottomLeftOfUntransposedOrbit` on `untransposedUnitriangularOrbitMap M` returns
`M (Fin.last n) 0`. -/
@[simp, grind =]
theorem bottomLeftOfUntransposedOrbit_mk {R : Type*} [CommRing R] {n m : ℕ}
    (M : Matrix (Fin (n + 1)) (Fin (m + 1)) R) :
    bottomLeftOfUntransposedOrbit (untransposedUnitriangularOrbitMap M) = M (Fin.last n) 0 := by
  rfl

/-- Untransposed `T \ Mat / T` orbit law of an `(n + 1) × (n + u + 1)` matrix whose top-left
`n × (n + u)` corner is drawn from `infMatrixMeasure ξ` and whose border `(v, w, c)` is
independently uniform on `R`. -/
noncomputable def unifUntransposedBorderOrbitLaw {R : Type*} [CommRing R] [Fintype R]
    [MeasurableSpace R] (ξ : Measure R) (u n : ℕ) :
    Measure (UntransposedUnitriangularOrbit R (n + 1) (n + u + 1)) :=
  (((infMatrixMeasure ξ).map (infCornerMatrix n (n + u))).prod
      (uniformFinMeasure ((Fin n → R) × (Fin (n + u) → R) × R))).map
    fun p ↦ untransposedUnitriangularOrbitMap (borderMat p.1 p.2.1 p.2.2.1 p.2.2.2)

/-- Definitional unfolding of `unifUntransposedBorderOrbitLaw`. -/
theorem unifUntransposedBorderOrbitLaw_def {R : Type*} [CommRing R] [Fintype R]
    [MeasurableSpace R] (ξ : Measure R) (u n : ℕ) :
    unifUntransposedBorderOrbitLaw ξ u n =
      (((infMatrixMeasure ξ).map (infCornerMatrix n (n + u))).prod
          (uniformFinMeasure ((Fin n → R) × (Fin (n + u) → R) × R))).map
        fun p ↦ untransposedUnitriangularOrbitMap (borderMat p.1 p.2.1 p.2.2.1 p.2.2.2) := by rfl

/-- Untransposed `T \ Mat / T` orbit law of an `(n + 1) × (n + u + 1)` matrix with i.i.d. entries
distributed according to `ξ`. -/
noncomputable def iidUntransposedBorderOrbitLaw {R : Type*} [CommRing R] [MeasurableSpace R]
    (ξ : Measure R) (u n : ℕ) :
    Measure (UntransposedUnitriangularOrbit R (n + 1) (n + u + 1)) :=
  ((infMatrixMeasure ξ).map (infCornerMatrix (n + 1) (n + u + 1))).map
    untransposedUnitriangularOrbitMap

/-- Definitional unfolding of `iidUntransposedBorderOrbitLaw`. -/
theorem iidUntransposedBorderOrbitLaw_def {R : Type*} [CommRing R] [MeasurableSpace R]
    (ξ : Measure R) (u n : ℕ) :
    iidUntransposedBorderOrbitLaw ξ u n =
      ((infMatrixMeasure ξ).map (infCornerMatrix (n + 1) (n + u + 1))).map
        untransposedUnitriangularOrbitMap := by rfl

private lemma measurable_untransposedOrbitMap {R : Type*} [CommRing R] [Finite R]
    [MeasurableSpace R] [MeasurableSingletonClass R] (a b : ℕ) :
    Measurable (untransposedUnitriangularOrbitMap :
      Matrix (Fin a) (Fin b) R → UntransposedUnitriangularOrbit R a b) :=
  fun _ _ ↦ (Set.toFinite _).measurableSet

private lemma measurable_borderMat_prod {R : Type*} [MeasurableSpace R] (n m : ℕ) :
    Measurable fun p : Matrix (Fin n) (Fin m) R × (Fin n → R) × (Fin m → R) × R ↦
      borderMat p.1 p.2.1 p.2.2.1 p.2.2.2 := by
  change Measurable fun (p : Matrix (Fin n) (Fin m) R × (Fin n → R) × (Fin m → R) × R)
      (i : Fin (n + 1)) (j : Fin (m + 1)) ↦ borderMat p.1 p.2.1 p.2.2.1 p.2.2.2 i j
  rw [measurable_pi_iff]
  refine Fin.lastCases (measurable_pi_iff.mpr <| Fin.lastCases ?_ fun j ↦ ?_) fun i ↦
    measurable_pi_iff.mpr <| Fin.lastCases ?_ fun j ↦ ?_
  · simp only [borderMat_last_last]; exact measurable_snd.comp (measurable_snd.comp measurable_snd)
  · simp only [borderMat_last_castSucc]
    exact (measurable_pi_apply j).comp (measurable_fst.comp (measurable_snd.comp measurable_snd))
  · simp only [borderMat_castSucc_last]
    exact (measurable_pi_apply i).comp (measurable_fst.comp measurable_snd)
  · simp only [borderMat_castSucc_castSucc]
    exact (measurable_pi_apply j).comp ((measurable_pi_apply i).comp measurable_fst)

instance instIsProbabilityMeasureUnifUntransposedBorderOrbitLaw {R : Type*} [CommRing R]
    [Fintype R] [MeasurableSpace R] [MeasurableSingletonClass R] (ξ : Measure R)
    [IsProbabilityMeasure ξ] (u n : ℕ) :
    IsProbabilityMeasure (unifUntransposedBorderOrbitLaw ξ u n) := by
  rw [unifUntransposedBorderOrbitLaw_def]
  have : IsProbabilityMeasure ((infMatrixMeasure ξ).map (infCornerMatrix n (n + u))) :=
    (Measure.isProbabilityMeasure_map_iff
      (measurable_infCornerMatrix n (n + u)).aemeasurable).mpr inferInstance
  exact (Measure.isProbabilityMeasure_map_iff
    ((measurable_untransposedOrbitMap (n + 1) (n + u + 1)).comp
      (measurable_borderMat_prod n (n + u))).aemeasurable).mpr inferInstance

instance instIsProbabilityMeasureIidUntransposedBorderOrbitLaw {R : Type*} [CommRing R]
    [Finite R] [MeasurableSpace R] [MeasurableSingletonClass R] (ξ : Measure R)
    [IsProbabilityMeasure ξ] (u n : ℕ) :
    IsProbabilityMeasure (iidUntransposedBorderOrbitLaw ξ u n) := by
  rw [iidUntransposedBorderOrbitLaw_def]
  have : IsProbabilityMeasure
      ((infMatrixMeasure ξ).map (infCornerMatrix (n + 1) (n + u + 1))) :=
    (Measure.isProbabilityMeasure_map_iff
      (measurable_infCornerMatrix (n + 1) (n + u + 1)).aemeasurable).mpr inferInstance
  exact (Measure.isProbabilityMeasure_map_iff
    (measurable_untransposedOrbitMap (n + 1) (n + u + 1)).aemeasurable).mpr inferInstance

private lemma uniformFinMeasure_map_surjective_addMonoidHom {G H : Type*} [AddCommGroup G]
    [Fintype G] [MeasurableSpace G] [MeasurableSingletonClass G] [AddCommGroup H] [Fintype H]
    [MeasurableSpace H] [MeasurableSingletonClass H] (φ : G →+ H) (hφ : Function.Surjective φ) :
    (uniformFinMeasure G).map φ = uniformFinMeasure H := by
  have hmeas_φ : Measurable φ := measurable_of_finite φ
  let ν : Measure H := (uniformFinMeasure G).map φ
  have : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff hmeas_φ.aemeasurable).mpr inferInstance
  have hconst : ∀ h : H, ν {h} = ν {0} := fun h ↦ by
    obtain ⟨g, hg⟩ := hφ (-h)
    have hshift : ν.map (· + φ g) = ν := by
      dsimp only [ν]; rw [Measure.map_map (measurable_of_finite _) hmeas_φ,
        show ((· + φ g) ∘ φ) = (φ ∘ (· + g)) by ext x; simp [map_add],
        ← Measure.map_map hmeas_φ (measurable_of_finite _), uniformFinMeasure_map_add_const]
    have heval := congrArg (fun μ : Measure H ↦ μ {0}) hshift
    rw [Measure.map_apply (measurable_of_finite _) (measurableSet_singleton 0)] at heval
    have hpre : (· + φ g) ⁻¹' {(0 : H)} = {h} := by
      ext y; simp only [Set.mem_preimage, Set.mem_singleton_iff, hg]
      exact ⟨fun hy ↦ by have := congrArg (· + h) hy; abel_nf at this; simpa using this,
        fun hy ↦ by subst hy; abel⟩
    rwa [hpre] at heval
  refine Measure.ext_of_singleton fun h ↦ ?_
  have hsum : ∑ x : H, ν {x} = 1 := by
    rw [← measure_univ (μ := ν), ← show (⋃ x : H, ({x} : Set H)) = Set.univ by ext x; simp,
      measure_iUnion (fun _ _ hne ↦ Set.disjoint_singleton.mpr hne)
        (fun _ ↦ measurableSet_singleton _), tsum_fintype]
  simp_rw [hconst] at hsum; rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum
  have hcard_ne : (Fintype.card H : ℝ≥0∞) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have h0 : ν {0} = (Fintype.card H : ℝ≥0∞)⁻¹ := by
    rw [← mul_one (Fintype.card H : ℝ≥0∞)⁻¹, ← hsum, ← mul_assoc,
      ENNReal.inv_mul_cancel hcard_ne (ENNReal.natCast_ne_top _), one_mul]
  rw [hconst h, h0, uniformFinMeasure_singleton]

private lemma borderRowHom_properties {R : Type*} [CommRing R] (n m : ℕ) (k : Fin (m + 1)) :
    ∃ φ : ((Fin n → R) × (Fin m → R) × R) →+ R, Function.Surjective φ ∧
      ∀ (M : Matrix (Fin n) (Fin m) R) (b : (Fin n → R) × (Fin m → R) × R),
        borderMat M b.1 b.2.1 b.2.2 (Fin.last n) k = φ b := by
  refine Fin.lastCases ?_ (fun j ↦ ?_) k
  · exact ⟨{ toFun := fun b ↦ b.2.2, map_zero' := rfl, map_add' := fun _ _ ↦ rfl },
      fun r ↦ ⟨(0, 0, r), rfl⟩, fun M b ↦ by simp⟩
  · exact ⟨{ toFun := fun b ↦ b.2.1 j, map_zero' := rfl, map_add' := fun _ _ ↦ rfl },
      fun r ↦ ⟨(0, fun _ ↦ r, 0), rfl⟩, fun M b ↦ by simp⟩

private lemma map_bottomLeft_unifUntransposedBorderOrbitLaw {R : Type*} [CommRing R] [Fintype R]
    [MeasurableSpace R] [MeasurableSingletonClass R] (ξ : Measure R) [IsProbabilityMeasure ξ]
    (u n : ℕ) : (unifUntransposedBorderOrbitLaw ξ u n).map bottomLeftOfUntransposedOrbit =
      uniformFinMeasure R := by
  let B := (Fin n → R) × (Fin (n + u) → R) × R
  let μ₁ := (infMatrixMeasure ξ).map (infCornerMatrix n (n + u))
  have : IsProbabilityMeasure μ₁ :=
    (Measure.isProbabilityMeasure_map_iff
      (measurable_infCornerMatrix n (n + u)).aemeasurable).mpr inferInstance
  obtain ⟨φ, hφ_surj, hborder_eq⟩ := borderRowHom_properties (R := R) n (n + u) 0
  have hm_orbit : Measurable (fun p : Matrix (Fin n) (Fin (n + u)) R × B ↦
      untransposedUnitriangularOrbitMap (borderMat p.1 p.2.1 p.2.2.1 p.2.2.2)) :=
    (measurable_untransposedOrbitMap (n + 1) (n + u + 1)).comp (measurable_borderMat_prod n (n + u))
  have hm_bl : Measurable (bottomLeftOfUntransposedOrbit :
      UntransposedUnitriangularOrbit R (n + 1) (n + u + 1) → R) := measurable_of_finite _
  rw [unifUntransposedBorderOrbitLaw_def, Measure.map_map hm_bl hm_orbit,
    show (bottomLeftOfUntransposedOrbit ∘ fun p : Matrix (Fin n) (Fin (n + u)) R × B ↦
        untransposedUnitriangularOrbitMap (borderMat p.1 p.2.1 p.2.2.1 p.2.2.2)) =
      (φ ∘ Prod.snd) by ext p; simp [hborder_eq],
    ← Measure.map_map (measurable_of_finite φ) measurable_snd]
  change (μ₁.prod (uniformFinMeasure B)).snd.map φ = uniformFinMeasure R
  rw [Measure.snd_prod, uniformFinMeasure_map_surjective_addMonoidHom φ hφ_surj]

private lemma map_bottomLeft_iidUntransposedBorderOrbitLaw {R : Type*} [CommRing R] [Finite R]
    [MeasurableSpace R] [MeasurableSingletonClass R] (ξ : Measure R) [IsProbabilityMeasure ξ]
    (u n : ℕ) :
    (iidUntransposedBorderOrbitLaw ξ u n).map bottomLeftOfUntransposedOrbit = ξ := by
  have hm_orbit := measurable_untransposedOrbitMap (R := R) (n + 1) (n + u + 1)
  have hm_bl : Measurable (bottomLeftOfUntransposedOrbit :
      UntransposedUnitriangularOrbit R (n + 1) (n + u + 1) → R) := measurable_of_finite _
  rw [iidUntransposedBorderOrbitLaw_def, Measure.map_map hm_bl hm_orbit,
    Measure.map_map (hm_bl.comp hm_orbit) (measurable_infCornerMatrix (n + 1) (n + u + 1)),
    show ((bottomLeftOfUntransposedOrbit ∘ untransposedUnitriangularOrbitMap) ∘
        infCornerMatrix (n + 1) (n + u + 1) : InfMatrix R → R) = Function.eval (n, 0) by
      ext M; simp [Function.eval], infMatrixMeasure_def]
  exact Measure.infinitePi_map_eval (fun _ : ℕ × ℕ ↦ ξ) (n, 0)

/-- For every finite commutative ring `R`, probability measure `ξ` on `R`, and dimensions
`u, n : ℕ`, `probTvDist (uniformFinMeasure R) ξ` bounds from below the TV distance between
`unifUntransposedBorderOrbitLaw ξ u n` and `iidUntransposedBorderOrbitLaw ξ u n`. -/
theorem probTvDist_untransposedBorderOrbitLaw_ge {R : Type*} [CommRing R] [Fintype R]
    [MeasurableSpace R] [MeasurableSingletonClass R] (ξ : Measure R) [IsProbabilityMeasure ξ]
    (u n : ℕ) : probTvDist (uniformFinMeasure R) ξ ≤
      probTvDist (unifUntransposedBorderOrbitLaw ξ u n) (iidUntransposedBorderOrbitLaw ξ u n) := by
  have hm_bl : Measurable (bottomLeftOfUntransposedOrbit :
      UntransposedUnitriangularOrbit R (n + 1) (n + u + 1) → R) := measurable_of_finite _
  have h := probTvDist_map_le (unifUntransposedBorderOrbitLaw ξ u n)
    (iidUntransposedBorderOrbitLaw ξ u n) hm_bl
  rwa [map_bottomLeft_unifUntransposedBorderOrbitLaw,
    map_bottomLeft_iidUntransposedBorderOrbitLaw] at h

/-- Non-uniform probability measure `ξ = (1 / 2) • (δ_0 + δ_1)` on `ZMod 3`. -/
noncomputable def zmod3HalfLaw : Measure (ZMod 3) :=
  (2 : ℝ≥0∞)⁻¹ • (Measure.dirac (0 : ZMod 3) + Measure.dirac (1 : ZMod 3))

/-- Definitional unfolding of `zmod3HalfLaw`. -/
theorem zmod3HalfLaw_def :
    zmod3HalfLaw = (2 : ℝ≥0∞)⁻¹ • (Measure.dirac (0 : ZMod 3) + Measure.dirac (1 : ZMod 3)) := by
  rfl

private lemma zmod3_cases (x : ZMod 3) : x = 0 ∨ x = 1 ∨ x = 2 :=
  match x with
  | ⟨0, _⟩ => Or.inl rfl | ⟨1, _⟩ => Or.inr (Or.inl rfl) | ⟨2, _⟩ => Or.inr (Or.inr rfl)

instance instIsProbabilityMeasureZMod3HalfLaw : IsProbabilityMeasure zmod3HalfLaw where
  measure_univ := half_dirac_add_dirac_eq_one MeasurableSet.univ trivial trivial

/-- `zmod3HalfLaw` is not supported on any coset of a proper additive subgroup of `ZMod 3`. -/
theorem notSupportedOnAddSubgroupCoset_zmod3HalfLaw :
    NotSupportedOnAddSubgroupCoset zmod3HalfLaw := by
  intro H hH c
  have hH_bot : ∀ x ∈ H, x = (0 : ZMod 3) := fun x hx ↦ by
    by_contra hx0; apply hH
    have h1 : (1 : ZMod 3) ∈ H := by
      rcases zmod3_cases x with rfl | rfl | rfl
      · exact absurd rfl hx0
      · exact hx
      · have hneg := H.neg_mem hx; rwa [show -(2 : ZMod 3) = 1 by decide] at hneg
    rw [AddSubgroup.eq_top_iff']; intro y
    rcases zmod3_cases y with rfl | rfl | rfl
    · exact H.zero_mem
    · exact h1
    · rw [← show (1 : ZMod 3) + 1 = 2 by decide]; exact H.add_mem h1 h1
  have himg : (c + ·) '' (H : Set (ZMod 3)) ⊆ {c} := by rintro _ ⟨x, hx, rfl⟩; simp [hH_bot x hx]
  refine lt_of_le_of_lt (measure_mono himg) ?_
  rw [zmod3HalfLaw_def, smul_apply, add_apply, Measure.dirac_apply' _ (measurableSet_singleton c),
    Measure.dirac_apply' _ (measurableSet_singleton c), smul_eq_mul]
  rcases zmod3_cases c with rfl | rfl | rfl
  · rw [Set.indicator_of_mem rfl, Set.indicator_of_notMem (by decide)]; norm_num
  · rw [Set.indicator_of_notMem (by decide), Set.indicator_of_mem rfl]; norm_num
  · rw [Set.indicator_of_notMem (by decide), Set.indicator_of_notMem (by decide)]; norm_num

/-- `probTvDist (uniformFinMeasure (ZMod 3)) zmod3HalfLaw` is at least `1 / 3`. -/
theorem one_third_le_probTvDist_zmod3HalfLaw :
    (1 / 3 : ℝ) ≤ probTvDist (uniformFinMeasure (ZMod 3)) zmod3HalfLaw := by
  have hbound := abs_measureReal_sub_le_probTvDist (uniformFinMeasure (ZMod 3)) zmod3HalfLaw
    (measurableSet_singleton (2 : ZMod 3))
  have hunif : (uniformFinMeasure (ZMod 3)).real {(2 : ZMod 3)} = 1 / 3 := by
    rw [uniformFinMeasure_real_singleton, ZMod.card]; norm_num
  have hxi : zmod3HalfLaw.real {(2 : ZMod 3)} = 0 := by
    rw [measureReal_def, zmod3HalfLaw_def, smul_apply, add_apply,
      Measure.dirac_apply' _ (measurableSet_singleton _),
      Measure.dirac_apply' _ (measurableSet_singleton _),
      Set.indicator_of_notMem (by decide), Set.indicator_of_notMem (by decide)]
    simp
  rw [hunif, hxi] at hbound; linarith [show |(1 / 3 : ℝ) - 0| = 1 / 3 by norm_num]

/-- Over `ZMod 3`, for `zmod3HalfLaw` (satisfying `NotSupportedOnAddSubgroupCoset`), the TV
distance between the uniform-border and i.i.d.-border untransposed `T \ Mat / T` orbit laws is at
least `1 / 3` for all `u, n : ℕ`. -/
theorem one_third_le_probTvDist_untransposedBorderOrbitLaw_zmod3 (u n : ℕ) :
    (1 / 3 : ℝ) ≤ probTvDist (unifUntransposedBorderOrbitLaw zmod3HalfLaw u n)
        (iidUntransposedBorderOrbitLaw zmod3HalfLaw u n) :=
  one_third_le_probTvDist_zmod3HalfLaw.trans
    (probTvDist_untransposedBorderOrbitLaw_ge zmod3HalfLaw u n)

/-- Under the untransposed `T \ Mat / T` action, the TV distance between
`unifUntransposedBorderOrbitLaw zmod3HalfLaw u n` and
`iidUntransposedBorderOrbitLaw zmod3HalfLaw u n` does not converge to `0` as `n → ∞`. -/
theorem not_tendsto_probTvDist_untransposedBorderOrbitLaw_zmod3 (u : ℕ) :
    ¬ Tendsto (fun n ↦ probTvDist (unifUntransposedBorderOrbitLaw zmod3HalfLaw u n)
        (iidUntransposedBorderOrbitLaw zmod3HalfLaw u n)) atTop (𝓝 0) := fun htend ↦ by
  obtain ⟨n, hn⟩ := (htend.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 3))).exists
  exact not_lt_of_ge (one_third_le_probTvDist_untransposedBorderOrbitLaw_zmod3 u n) hn

end BottomLeftTVCounterexample

/-! ### 4. Dual-number coset counterexample on `DualF2 := TrivSqZeroExt (ZMod 2) (ZMod 2)` -/

section DualF2Counterexample

/-- Dual numbers `𝔽₂[ε]/(ε²)` over `ZMod 2`, a finite commutative local ring of cardinality `4`. -/
abbrev DualF2 : Type := TrivSqZeroExt (ZMod 2) (ZMod 2)

private lemma inl_fst_add_inr_snd_dualF2 (x : DualF2) :
    TrivSqZeroExt.inl x.fst + TrivSqZeroExt.inr x.snd = x := by ext <;> simp

/-- Canonical coordinate bijection `ZMod 2 × ZMod 2 ≃ DualF2`. -/
def dualF2ProdEquiv : ZMod 2 × ZMod 2 ≃ DualF2 where
  toFun p := TrivSqZeroExt.inl p.1 + TrivSqZeroExt.inr p.2
  invFun x := (x.fst, x.snd)
  left_inv p := by ext <;> simp
  right_inv := inl_fst_add_inr_snd_dualF2

/-- Scoped `Fintype` instance on `DualF2` of cardinality `4`. -/
scoped instance instFintypeDualF2 : Fintype DualF2 :=
  Fintype.ofEquiv (ZMod 2 × ZMod 2) dualF2ProdEquiv
/-- Scoped discrete measurable space on `DualF2`. -/
scoped instance instMeasurableSpaceDualF2 : MeasurableSpace DualF2 := ⊤
/-- Scoped measurable-singleton instance on `DualF2`. -/
scoped instance instMeasurableSingletonClassDualF2 : MeasurableSingletonClass DualF2 where
  measurableSet_singleton _ := trivial

private lemma zmod2_cases (a : ZMod 2) : a = 0 ∨ a = 1 :=
  match a with | ⟨0, _⟩ => Or.inl rfl | ⟨1, _⟩ => Or.inr rfl
private lemma isUnit_dualF2_iff (x : DualF2) : IsUnit x ↔ x.fst ≠ 0 := by
  rw [TrivSqZeroExt.isUnit_iff_isUnit_fst, isUnit_iff_ne_zero]

/-- Scoped `IsLocalRing` instance on `DualF2`: nonunits are precisely `{x | x.fst = 0}`. -/
scoped instance instIsLocalRingDualF2 : IsLocalRing DualF2 :=
  IsLocalRing.of_nonunits_add fun a b ha hb ↦ by
    rw [mem_nonunits_iff, isUnit_dualF2_iff, not_not] at ha hb ⊢; simp [ha, hb]
/-- Scoped `Finite` instance on the residue field of `DualF2`. -/
scoped instance instFiniteResidueFieldDualF2 : Finite (IsLocalRing.ResidueField DualF2) :=
  Finite.of_surjective (IsLocalRing.residue DualF2) IsLocalRing.residue_surjective

/-- `DualF2` has cardinality `4`. -/
theorem card_dualF2 : Fintype.card DualF2 = 4 := by
  rw [← Fintype.card_congr dualF2ProdEquiv, Fintype.card_prod, ZMod.card]
private lemma residue_dualF2_eq_zero_iff (x : DualF2) :
    IsLocalRing.residue DualF2 x = 0 ↔ x.fst = 0 := by
  rw [IsLocalRing.residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff,
    isUnit_dualF2_iff, not_not]

/-- The residue field of `DualF2` has cardinality `2`. -/
theorem natCard_residueField_dualF2 : Nat.card (IsLocalRing.ResidueField DualF2) = 2 := by
  let φ : ZMod 2 →+* IsLocalRing.ResidueField DualF2 :=
    (IsLocalRing.residue DualF2).comp (TrivSqZeroExt.inlHom (ZMod 2) (ZMod 2))
  have hbij : Function.Bijective φ := ⟨φ.injective, fun y ↦ by
    obtain ⟨x, rfl⟩ := IsLocalRing.residue_surjective y; refine ⟨x.fst, ?_⟩
    have hdiff : IsLocalRing.residue DualF2 (x - TrivSqZeroExt.inl x.fst) = 0 := by
      rw [residue_dualF2_eq_zero_iff]; simp
    change IsLocalRing.residue DualF2 (TrivSqZeroExt.inl x.fst) = IsLocalRing.residue DualF2 x
    exact (sub_eq_zero.mp (by rwa [← map_sub])).symm⟩
  rw [← Nat.card_congr (Equiv.ofBijective φ hbij), Nat.card_eq_fintype_card, ZMod.card]

/-- Probability measure `ξ = (1 / 2) • (δ_0 + δ_{1 + ε})` on `DualF2`, supported on `{0, 1 + ε}`. -/
noncomputable def dualF2CosetLaw : Measure DualF2 :=
  (2 : ℝ≥0∞)⁻¹ • (Measure.dirac 0 + Measure.dirac (1 + TrivSqZeroExt.inr 1))
/-- Definitional unfolding of `dualF2CosetLaw`. -/
theorem dualF2CosetLaw_def : dualF2CosetLaw =
    (2 : ℝ≥0∞)⁻¹ • (Measure.dirac 0 + Measure.dirac (1 + TrivSqZeroExt.inr 1)) := by rfl
instance instIsProbabilityMeasureDualF2CosetLaw : IsProbabilityMeasure dualF2CosetLaw where
  measure_univ := half_dirac_add_dirac_eq_one MeasurableSet.univ trivial trivial

private lemma add_self_dualF2 (x : DualF2) : x + x = 0 := by
  ext
  · change x.fst + x.fst = 0; rcases zmod2_cases x.fst with h | h <;> rw [h] <;> decide
  · change x.snd + x.snd = 0; rcases zmod2_cases x.snd with h | h <;> rw [h] <;> decide

private lemma one_add_inr_one_sq :
    ((1 + TrivSqZeroExt.inr 1 : DualF2) * (1 + TrivSqZeroExt.inr 1)) = 1 := by
  have heps_sq : (TrivSqZeroExt.inr (1 : ZMod 2) : DualF2) * TrivSqZeroExt.inr 1 = 0 := by
    ext <;> simp
  calc (1 + TrivSqZeroExt.inr 1 : DualF2) * (1 + TrivSqZeroExt.inr 1)
      = 1 + (TrivSqZeroExt.inr 1 + TrivSqZeroExt.inr 1) +
          TrivSqZeroExt.inr 1 * TrivSqZeroExt.inr 1 := by ring
    _ = 1 := by rw [add_self_dualF2, heps_sq, add_zero, add_zero]

private lemma dualF2_decomp (x : DualF2) :
    x = x.fst.val • (1 : DualF2) + x.snd.val • (TrivSqZeroExt.inr 1 : DualF2) := by
  conv_lhs => rw [← inl_fst_add_inr_snd_dualF2 x]
  congr 1
  · rcases zmod2_cases x.fst with h | h <;> [simp [h]; (rw [h, ZMod.val_one, one_smul]; rfl)]
  · rcases zmod2_cases x.snd with h | h <;> [simp [h]; rw [h, ZMod.val_one, one_smul]]

private lemma dualF2CosetLaw_lt_one_of_notMem {s : Set DualF2}
    (h : ¬ ((0 : DualF2) ∈ s ∧ (1 + TrivSqZeroExt.inr 1 : DualF2) ∈ s)) :
    dualF2CosetLaw s < 1 := by
  have hs : MeasurableSet s := trivial
  rw [dualF2CosetLaw_def, smul_apply, add_apply, Measure.dirac_apply' _ hs,
    Measure.dirac_apply' _ hs, smul_eq_mul]
  by_cases h0 : (0 : DualF2) ∈ s
  · rw [Set.indicator_of_mem h0, Set.indicator_of_notMem fun h1 ↦ h ⟨h0, h1⟩, Pi.one_apply]
    norm_num
  · by_cases h1 : (1 + TrivSqZeroExt.inr 1 : DualF2) ∈ s
    · rw [Set.indicator_of_notMem h0, Set.indicator_of_mem h1, Pi.one_apply]; norm_num
    · rw [Set.indicator_of_notMem h0, Set.indicator_of_notMem h1]; norm_num

private lemma unit_mem_addSubgroup_of_coset_not_lt_one {H : AddSubgroup DualF2} {c : DualF2}
    (hge : ¬ dualF2CosetLaw ((c + ·) '' (H : Set DualF2)) < 1) :
    (1 + TrivSqZeroExt.inr 1 : DualF2) ∈ H := by
  have hboth : (0 : DualF2) ∈ (c + ·) '' (H : Set DualF2) ∧
      (1 + TrivSqZeroExt.inr 1 : DualF2) ∈ (c + ·) '' (H : Set DualF2) := by
    by_contra hnot; exact hge (dualF2CosetLaw_lt_one_of_notMem hnot)
  rcases hboth with ⟨⟨h₀, hh₀, hc0⟩, ⟨h₁, hh₁, hc1⟩⟩; dsimp only at hc0 hc1
  have hdiff : h₁ - h₀ = 1 + TrivSqZeroExt.inr 1 := by
    rw [show h₁ - h₀ = (c + h₁) - (c + h₀) by abel, hc1, hc0, sub_zero]
  exact hdiff ▸ H.sub_mem hh₁ hh₀

/-- `dualF2CosetLaw` places mass `< 1` on every coset of every proper ideal of `DualF2`. -/
theorem dualF2CosetLaw_ideal_coset_lt_one (I : Ideal DualF2) (hI : I ≠ ⊤) (c : DualF2) :
    dualF2CosetLaw ((c + ·) '' (I : Set DualF2)) < 1 := by
  by_contra hge
  have hu := unit_mem_addSubgroup_of_coset_not_lt_one (H := I.toAddSubgroup) hge
  exact hI ((Ideal.eq_top_iff_one I).mpr (one_add_inr_one_sq ▸ I.mul_mem_left _ hu))

/-- `dualF2CosetLaw` places mass `< 1` on every coset of every proper non-unital subring. -/
theorem dualF2CosetLaw_nonUnitalSubring_coset_lt_one (S : NonUnitalSubring DualF2) (hS : S ≠ ⊤)
    (c : DualF2) : dualF2CosetLaw ((c + ·) '' (S : Set DualF2)) < 1 := by
  by_contra hge
  have hu := unit_mem_addSubgroup_of_coset_not_lt_one (H := S.toAddSubgroup) hge
  have h1 : (1 : DualF2) ∈ S := one_add_inr_one_sq ▸ S.mul_mem hu hu
  have heps : (TrivSqZeroExt.inr 1 : DualF2) ∈ S := by simpa using S.sub_mem hu h1
  apply hS; ext x; refine ⟨fun _ ↦ trivial, fun _ ↦ ?_⟩
  rw [dualF2_decomp x]; exact S.add_mem (nsmul_mem h1 _) (nsmul_mem heps _)

/-- `dualF2CosetLaw` places mass `< 1` on every coset of every proper unital subring. -/
theorem dualF2CosetLaw_subring_coset_lt_one (S : Subring DualF2) (hS : S ≠ ⊤) (c : DualF2) :
    dualF2CosetLaw ((c + ·) '' (S : Set DualF2)) < 1 := by
  have hS' : S.toNonUnitalSubring ≠ ⊤ := fun htop ↦ hS <| by
    ext x; exact ⟨fun _ ↦ trivial, fun _ ↦ by change x ∈ S.toNonUnitalSubring; rw [htop]; trivial⟩
  exact dualF2CosetLaw_nonUnitalSubring_coset_lt_one S.toNonUnitalSubring hS' c

/-- `dualF2CosetLaw` is supported on the proper additive subgroup `{0, 1 + ε}` of `DualF2`. -/
theorem not_notSupportedOnAddSubgroupCoset_dualF2CosetLaw :
    ¬ NotSupportedOnAddSubgroupCoset dualF2CosetLaw := by
  intro hnot; let u₀ : DualF2 := 1 + TrivSqZeroExt.inr 1
  let H : AddSubgroup DualF2 :=
    { carrier := {0, u₀}, zero_mem' := Or.inl rfl
      add_mem' := by
        rintro a b (rfl | rfl) (rfl | rfl)
        exacts [Or.inl (add_zero 0), Or.inr (zero_add u₀), Or.inr (add_zero u₀),
          Or.inl (add_self_dualF2 u₀)]
      neg_mem' := by
        rintro a (rfl | rfl)
        exacts [Or.inl neg_zero, Or.inr (eq_neg_of_add_eq_zero_left (add_self_dualF2 u₀) ▸ rfl)] }
  have hH_ne : H ≠ ⊤ := fun htop ↦ by
    rcases (htop ▸ trivial : (1 : DualF2) ∈ H) with h10 | h1u
    · simpa using congrArg TrivSqZeroExt.fst h10
    · simpa [u₀] using congrArg TrivSqZeroExt.snd h1u
  have hlt := hnot H hH_ne 0
  have himg : ((0 : DualF2) + ·) '' (H : Set DualF2) = {0, u₀} := by
    rw [show (H : Set DualF2) = {0, u₀} from rfl]; ext x; simp
  have hmeas1 : dualF2CosetLaw {0, u₀} = 1 :=
    half_dirac_add_dirac_eq_one trivial (Or.inl rfl) (Or.inr rfl)
  rw [himg, hmeas1] at hlt; exact lt_irrefl 1 hlt

/-- `dualF2CosetLaw` is supported on the `(1 + ε)`-multiple `(1 + ε) * ⊥` of the prime subring
`⊥ = {0, 1}` of `DualF2`, so it fails `NotSupportedOnIdealOrUnitSubringCoset`. This sharpens the
counterexample by showing why unit-multiples of proper subrings must be excluded alongside
translates of proper ideals and proper subrings. -/
theorem not_notSupportedOnIdealOrUnitSubringCoset_dualF2CosetLaw :
    ¬ NotSupportedOnIdealOrUnitSubringCoset dualF2CosetLaw := by
  intro hnot
  let u₀ : DualF2 := 1 + TrivSqZeroExt.inr 1
  have hu₀_unit : IsUnit u₀ := by rw [isUnit_dualF2_iff]; simp [u₀]
  obtain ⟨u, hu_eq⟩ := hu₀_unit
  have h2_zero : ((2 : ℤ) : DualF2) = 0 := by
    rw [show (2 : ℤ) = 1 + 1 from rfl, Int.cast_add, Int.cast_one]
    exact add_self_dualF2 1
  have hint_01 : ∀ z : ℤ, (z : DualF2) = 0 ∨ (z : DualF2) = 1 := fun z ↦ by
    have hdiv : (z : DualF2) = ((z % 2 : ℤ) : DualF2) := by
      have hdecomp : z = 2 * (z / 2) + z % 2 := by omega
      conv_lhs => rw [hdecomp]
      rw [Int.cast_add, Int.cast_mul, h2_zero, zero_mul, zero_add]
    rw [hdiv]
    rcases Int.emod_two_eq_zero_or_one z with h | h <;> simp [h]
  have hS : (⊥ : Subring DualF2) ≠ ⊤ := fun htop ↦ by
    have hmem : TrivSqZeroExt.inr (1 : ZMod 2) ∈ (⊥ : Subring DualF2) := htop ▸ trivial
    rw [Subring.mem_bot] at hmem
    rcases hmem with ⟨z, hz⟩
    rcases hint_01 z with h0 | h1
    · rw [h0] at hz; simpa using congrArg TrivSqZeroExt.snd hz
    · rw [h1] at hz; simpa using congrArg TrivSqZeroExt.fst hz
  have hlt := hnot.2 ⊥ hS u 0
  have himg : ((0 : DualF2) + ·) '' (((u : DualF2) * ·) '' ((⊥ : Subring DualF2) : Set DualF2)) =
      {0, u₀} := by
    ext x
    simp only [Set.mem_image, SetLike.mem_coe, Subring.mem_bot, Set.mem_insert_iff,
      Set.mem_singleton_iff, zero_add]
    constructor
    · rintro ⟨_, ⟨_, ⟨z, rfl⟩, rfl⟩, rfl⟩
      rcases hint_01 z with h0 | h1
      · exact Or.inl (by rw [h0, mul_zero])
      · exact Or.inr (by rw [h1, mul_one, hu_eq])
    · rintro (rfl | rfl)
      · exact ⟨0, ⟨0, ⟨0, rfl⟩, by simp⟩, rfl⟩
      · exact ⟨u₀, ⟨1, ⟨1, rfl⟩, by simp [hu_eq]⟩, rfl⟩
  have hmeas1 : dualF2CosetLaw {0, u₀} = 1 :=
    half_dirac_add_dirac_eq_one trivial (Or.inl rfl) (Or.inr rfl)
  rw [himg, hmeas1] at hlt; exact lt_irrefl 1 hlt

private noncomputable def cokerEpsEquivResidueField :
    matrixCoker (Matrix.of (fun _ _ : Fin 1 ↦ (TrivSqZeroExt.inr 1 : DualF2))) ≃ₗ[DualF2]
      IsLocalRing.ResidueField DualF2 := by
  let M₀ : Matrix (Fin 1) (Fin 1) DualF2 := Matrix.of fun _ _ ↦ (TrivSqZeroExt.inr 1 : DualF2)
  let φ : (Fin 1 → DualF2) →ₗ[DualF2] IsLocalRing.ResidueField DualF2 :=
    Algebra.linearMap DualF2 (IsLocalRing.ResidueField DualF2) ∘ₗ LinearMap.proj (0 : Fin 1)
  have hφ_surj : Function.Surjective φ := fun y ↦ by
    obtain ⟨x, rfl⟩ := IsLocalRing.residue_surjective y
    exact ⟨fun _ ↦ x, by simp [φ, IsLocalRing.ResidueField.algebraMap_eq]⟩
  have hker : LinearMap.range M₀.mulVecLin = LinearMap.ker φ := by
    ext w
    have hmem_ker : w ∈ LinearMap.ker φ ↔ (w 0).fst = 0 := by
      change Algebra.linearMap DualF2 (IsLocalRing.ResidueField DualF2) (w 0) = 0 ↔ _
      rw [Algebra.linearMap_apply, IsLocalRing.ResidueField.algebraMap_eq]
      exact residue_dualF2_eq_zero_iff (w 0)
    rw [hmem_ker, LinearMap.mem_range]
    refine ⟨?_, fun hw ↦ ⟨fun _ ↦ TrivSqZeroExt.inl (w 0).snd, ?_⟩⟩
    · rintro ⟨v, rfl⟩; change ((M₀ *ᵥ v) 0).fst = 0; simp [M₀, Matrix.mulVec, dotProduct]
    · funext r; rw [Subsingleton.elim r 0]; ext <;> simp [M₀, Matrix.mulVec, dotProduct, hw]
  exact (Submodule.quotEquivOfEq _ _ hker).trans (φ.quotKerEquivOfSurjective hφ_surj)

/-- For every `u : ℕ`, `cohenLenstraLocalWeight DualF2 u (IsLocalRing.ResidueField DualF2) > 0`. -/
theorem cohenLenstraLocalWeight_dualF2_residueField_pos (u : ℕ) :
    0 < cohenLenstraLocalWeight DualF2 u (IsLocalRing.ResidueField DualF2) := by
  rw [cohenLenstraLocalWeight_pos_iff]
  let M₀ : Matrix (Fin 1) (Fin (1 + 0)) DualF2 :=
    Matrix.of fun _ _ ↦ (TrivSqZeroExt.inr 1 : DualF2)
  have hd0 := cokerDimDiff_add_nonneg_of_matrixCoker (u := 0) M₀
  have hcongr : cokerDimDiff DualF2 (matrixCoker M₀) =
      cokerDimDiff DualF2 (IsLocalRing.ResidueField DualF2) :=
    cokerDimDiff_congr DualF2 cokerEpsEquivResidueField
  change 0 ≤ cokerDimDiff DualF2 (matrixCoker M₀) + ((0 : ℕ) : ℤ) at hd0
  omega

private lemma fst_sum_dualF2 {ι : Type*} (s : Finset ι) (f : ι → DualF2) :
    (∑ c ∈ s, f c).fst = ∑ c ∈ s, (f c).fst := by
  classical
  induction s using Finset.induction_on with | empty => simp | insert _ _ ha ih => simp [ha, ih]
private lemma snd_sum_dualF2 {ι : Type*} (s : Finset ι) (f : ι → DualF2) :
    (∑ c ∈ s, f c).snd = ∑ c ∈ s, (f c).snd := by
  classical
  induction s using Finset.induction_on with | empty => simp | insert _ _ ha ih => simp [ha, ih]

/-- Every matrix over `DualF2` with entries in `{0, 1 + ε}` has square cokernel cardinality. -/
theorem exists_sq_card_matrixCoker_of_entries_in_coset {i m : ℕ} (M : Matrix (Fin i) (Fin m) DualF2)
    (hM : ∀ (r : Fin i) (c : Fin m),
      M r c = 0 ∨ M r c = (1 + TrivSqZeroExt.inr 1 : DualF2)) :
    ∃ k : ℕ, Nat.card (matrixCoker M) = k * k := by
  let u₀ : DualF2 := 1 + TrivSqZeroExt.inr 1; let B : Matrix (Fin i) (Fin m) DualF2 := u₀ • M
  let B₀ : Matrix (Fin i) (Fin m) (ZMod 2) := B.map TrivSqZeroExt.fst
  have hB_snd : ∀ (r : Fin i) (c : Fin m), B r c = TrivSqZeroExt.inl (B₀ r c) := fun r c ↦ by
    rcases hM r c with h0 | hu
    · simp [B, B₀, h0]
    · simp [B, B₀, smul_eq_mul, show u₀ * M r c = 1 by rw [hu]; exact one_add_inr_one_sq]
  have hrange_eq : LinearMap.range M.mulVecLin = LinearMap.range B.mulVecLin := by
    ext w; simp only [LinearMap.mem_range]
    refine ⟨fun ⟨v, hv⟩ ↦ ⟨u₀ • v, ?_⟩, fun ⟨v, hv⟩ ↦ ⟨u₀ • v, ?_⟩⟩
    · rw [← hv]; change (u₀ • M) *ᵥ (u₀ • v) = M *ᵥ v
      rw [Matrix.mulVec_smul, Matrix.smul_mulVec, smul_smul, one_add_inr_one_sq, one_smul]
    · rw [← hv]; change M *ᵥ (u₀ • v) = (u₀ • M) *ᵥ v; rw [Matrix.mulVec_smul, Matrix.smul_mulVec]
  have hB_mulVec : ∀ v : Fin m → DualF2,
      (fun r ↦ ((B *ᵥ v) r).fst) = B₀ *ᵥ (fun c ↦ (v c).fst) ∧
        (fun r ↦ ((B *ᵥ v) r).snd) = B₀ *ᵥ (fun c ↦ (v c).snd) := fun v ↦ by
    have hentry : ∀ (r : Fin i) (c : Fin m), B r c * v c =
        TrivSqZeroExt.inl (B₀ r c * (v c).fst) + TrivSqZeroExt.inr (B₀ r c * (v c).snd) :=
      fun r c ↦ by
        rw [hB_snd r c]; conv_lhs => rw [← inl_fst_add_inr_snd_dualF2 (v c)]
        rw [mul_add, TrivSqZeroExt.inl_mul_inl]; congr 1; ext <;> simp
    refine ⟨?_, ?_⟩ <;> ext r
    · change (∑ c : Fin m, B r c * v c).fst = ∑ c : Fin m, B₀ r c * (v c).fst
      rw [fst_sum_dualF2]; exact Finset.sum_congr rfl fun c _ ↦ by simp [hentry]
    · change (∑ c : Fin m, B r c * v c).snd = ∑ c : Fin m, B₀ r c * (v c).snd
      rw [snd_sum_dualF2]; exact Finset.sum_congr rfl fun c _ ↦ by simp [hentry]
  let Q₀ := matrixCoker B₀; let K := LinearMap.range M.mulVecLin
  let K₀ := LinearMap.range B₀.mulVecLin
  have hmem_K : ∀ w : Fin i → DualF2,
      w ∈ K ↔ (fun r ↦ (w r).fst) ∈ K₀ ∧ (fun r ↦ (w r).snd) ∈ K₀ := fun w ↦ by
    change w ∈ LinearMap.range M.mulVecLin ↔ _; rw [hrange_eq]; simp only [LinearMap.mem_range, K₀]
    refine ⟨fun ⟨v, hv⟩ ↦ ?_, fun ⟨⟨v₁, hv₁⟩, ⟨v₂, hv₂⟩⟩ ↦ ?_⟩
    · subst hv; exact ⟨⟨_, (hB_mulVec v).1.symm⟩, ⟨_, (hB_mulVec v).2.symm⟩⟩
    · refine ⟨fun c ↦ TrivSqZeroExt.inl (v₁ c) + TrivSqZeroExt.inr (v₂ c), ?_⟩
      have hmv := hB_mulVec (fun c ↦ TrivSqZeroExt.inl (v₁ c) + TrivSqZeroExt.inr (v₂ c))
      simp only [TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr, add_zero,
        TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr, zero_add] at hmv
      ext r; · exact (congrFun hmv.1 r).trans (congrFun hv₁ r)
      · exact (congrFun hmv.2 r).trans (congrFun hv₂ r)
  let Φ : matrixCoker M → Q₀ × Q₀ := fun q ↦
    Quotient.liftOn' q (fun w : Fin i → DualF2 ↦
      (Submodule.Quotient.mk (p := K₀) (fun r ↦ (w r).fst),
       Submodule.Quotient.mk (p := K₀) (fun r ↦ (w r).snd))) fun w₁ w₂ hw ↦ by
      have hsub := (hmem_K (w₁ - w₂)).mp ((Submodule.Quotient.eq K).mp
        (Quotient.eq'.mpr hw : Submodule.Quotient.mk w₁ = Submodule.Quotient.mk w₂))
      exact Prod.ext ((Submodule.Quotient.eq K₀).mpr hsub.1) ((Submodule.Quotient.eq K₀).mpr hsub.2)
  let Ψ : Q₀ × Q₀ → matrixCoker M := fun p ↦
    Quotient.liftOn₂' p.1 p.2 (fun u₁ u₂ ↦ Submodule.Quotient.mk (p := K)
        (fun r ↦ TrivSqZeroExt.inl (u₁ r) + TrivSqZeroExt.inr (u₂ r)))
      fun u₁ u₂ u₁' u₂' h1 h2 ↦ by
        apply (Submodule.Quotient.eq K).mpr; rw [hmem_K]
        have hu1 : u₁ - u₁' ∈ K₀ := (Submodule.Quotient.eq K₀).mp
          (Quotient.eq'.mpr h1 : Submodule.Quotient.mk u₁ = Submodule.Quotient.mk u₁')
        have hu2 : u₂ - u₂' ∈ K₀ := (Submodule.Quotient.eq K₀).mp
          (Quotient.eq'.mpr h2 : Submodule.Quotient.mk u₂ = Submodule.Quotient.mk u₂')
        exact ⟨by convert hu1 using 1; ext r; simp [sub_eq_add_neg],
          by convert hu2 using 1; ext r; simp [sub_eq_add_neg]⟩
  let e : matrixCoker M ≃ Q₀ × Q₀ :=
    { toFun := Φ, invFun := Ψ
      left_inv := fun q ↦ Quotient.inductionOn' q fun w ↦ by
        change Submodule.Quotient.mk (p := K)
          (fun r ↦ TrivSqZeroExt.inl (w r).fst + TrivSqZeroExt.inr (w r).snd) =
            Submodule.Quotient.mk (p := K) w; congr 1; funext r; ext <;> simp
      right_inv := fun ⟨q₁, q₂⟩ ↦ Quotient.inductionOn₂' q₁ q₂ fun u₁ u₂ ↦ by
        change (Submodule.Quotient.mk (p := K₀)
            (fun r ↦ (TrivSqZeroExt.inl (u₁ r) + TrivSqZeroExt.inr (u₂ r) : DualF2).fst),
          Submodule.Quotient.mk (p := K₀)
            (fun r ↦ (TrivSqZeroExt.inl (u₁ r) + TrivSqZeroExt.inr (u₂ r) : DualF2).snd)) =
          (Submodule.Quotient.mk (p := K₀) u₁, Submodule.Quotient.mk (p := K₀) u₂)
        exact Prod.mk.injEq _ _ _ _ |>.mpr
          ⟨congrArg _ (funext fun _ ↦ by simp), congrArg _ (funext fun _ ↦ by simp)⟩ }
  exact ⟨Nat.card Q₀, by rw [Nat.card_congr e, Nat.card_prod]⟩

/-- No `{0, 1 + ε}`-valued matrix over `DualF2` has cokernel isomorphic to the residue field. -/
theorem not_nonempty_matrixCoker_linearEquiv_residueField_of_entries_in_coset {i m : ℕ}
    (M : Matrix (Fin i) (Fin m) DualF2)
    (hM : ∀ (r : Fin i) (c : Fin m),
      M r c = 0 ∨ M r c = (1 + TrivSqZeroExt.inr 1 : DualF2)) :
    ¬ Nonempty (matrixCoker M ≃ₗ[DualF2] IsLocalRing.ResidueField DualF2) := by
  rintro ⟨e⟩; obtain ⟨k, hk⟩ := exists_sq_card_matrixCoker_of_entries_in_coset M hM
  have hcard := Nat.card_congr e.toEquiv; rw [hk, natCard_residueField_dualF2] at hcard
  rcases le_or_gt k 1 with hk1 | hk2
  · have := Nat.mul_le_mul hk1 hk1; omega
  · have := Nat.mul_le_mul hk2 hk2; omega

/-- Almost every matrix under `infMatrixMeasure dualF2CosetLaw` has entries in `{0, 1 + ε}`. -/
theorem ae_entries_in_coset_infMatrixMeasure_dualF2CosetLaw :
    ∀ᵐ M ∂infMatrixMeasure dualF2CosetLaw,
      ∀ p : ℕ × ℕ, M p = 0 ∨ M p = (1 + TrivSqZeroExt.inr 1 : DualF2) := by
  rw [ae_iff, show {M : InfMatrix DualF2 |
      ¬ ∀ p : ℕ × ℕ, M p = 0 ∨ M p = (1 + TrivSqZeroExt.inr 1 : DualF2)} =
      ⋃ p : ℕ × ℕ, (Function.eval p) ⁻¹' ({0, (1 + TrivSqZeroExt.inr 1 : DualF2)} : Set DualF2)ᶜ
      by ext M; simp [Function.eval, not_or]]
  refine measure_iUnion_null fun p ↦ ?_
  have heval : (infMatrixMeasure dualF2CosetLaw).map (Function.eval p) = dualF2CosetLaw := by
    rw [infMatrixMeasure_def]; exact Measure.infinitePi_map_eval (fun _ : ℕ × ℕ ↦ dualF2CosetLaw) p
  have hmc : MeasurableSet (({0, (1 + TrivSqZeroExt.inr 1 : DualF2)} : Set DualF2)ᶜ) := trivial
  rw [← Measure.map_apply (measurable_pi_apply p) hmc, heval, dualF2CosetLaw_def, smul_apply,
    add_apply, Measure.dirac_apply' _ hmc, Measure.dirac_apply' _ hmc,
    Set.indicator_of_notMem (by simp), Set.indicator_of_notMem (by simp)]; simp

private lemma dualF2_nonCoset_null :
    infMatrixMeasure dualF2CosetLaw
      {M : InfMatrix DualF2 |
        ¬ ∀ p : ℕ × ℕ, M p = 0 ∨ M p = (1 + TrivSqZeroExt.inr 1 : DualF2)} = 0 :=
  ae_iff.mp ae_entries_in_coset_infMatrixMeasure_dualF2CosetLaw

/-- Under `infMatrixMeasure dualF2CosetLaw`, for every `u, i : ℕ`, the `i × (i + u)` corner
cokernel equals `modClass DualF2 (IsLocalRing.ResidueField DualF2)` with probability `0`. -/
theorem cokerCornerProcess_dualF2CosetLaw_apply_residueField_eq_zero (u i : ℕ) :
    ((infMatrixMeasure dualF2CosetLaw).map (fun M ↦ cokerCornerProcess DualF2 u M i))
      {modClass DualF2 (IsLocalRing.ResidueField DualF2)} = 0 := by
  rw [Measure.map_apply (measurable_cokerCornerProcess DualF2 u i) (measurableSet_singleton _)]
  refine measure_mono_null (fun M hM ↦ ?_) dualF2_nonCoset_null; intro hall
  have heq : modClass DualF2 (matrixCoker (infCornerMatrix i (i + u) M)) =
      modClass DualF2 (IsLocalRing.ResidueField DualF2) := hM
  exact not_nonempty_matrixCoker_linearEquiv_residueField_of_entries_in_coset
    (infCornerMatrix i (i + u) M) (fun r c ↦ hall (r.1, c.1)) ((modClass_eq_iff DualF2).mp heq)

/-- For every `u : ℕ`, under `infMatrixMeasure dualF2CosetLaw`, the probability that
`cokerCornerProcess DualF2 u M n` equals `modClass DualF2 (IsLocalRing.ResidueField DualF2)` does
not converge to `cohenLenstraLocalWeight DualF2 u (IsLocalRing.ResidueField DualF2)`. -/
theorem not_tendsto_cokerCornerProcess_dualF2CosetLaw_residueField (u : ℕ) :
    ¬ Tendsto (fun n ↦ ((infMatrixMeasure dualF2CosetLaw).map
        (fun M ↦ cokerCornerProcess DualF2 u M n)).real
          {modClass DualF2 (IsLocalRing.ResidueField DualF2)})
      atTop (𝓝 (cohenLenstraLocalWeight DualF2 u (IsLocalRing.ResidueField DualF2))) := by
  intro htend
  have hzero : ∀ n : ℕ, ((infMatrixMeasure dualF2CosetLaw).map
      (fun M ↦ cokerCornerProcess DualF2 u M n)).real
        {modClass DualF2 (IsLocalRing.ResidueField DualF2)} = 0 := fun n ↦ by
    rw [measureReal_def, cokerCornerProcess_dualF2CosetLaw_apply_residueField_eq_zero,
      ENNReal.toReal_zero]
  simp_rw [hzero] at htend
  exact (cohenLenstraLocalWeight_dualF2_residueField_pos u).ne'
    (tendsto_nhds_unique htend tendsto_const_nhds)

/-- Under `infMatrixMeasure dualF2CosetLaw`, the total-variation distance between the law of
`cokerCornerProcess DualF2 u M n` and `cohenLenstraLocalMeasure DualF2 u` does not converge to
`0` as `n → ∞`. -/
theorem not_tendsto_probTvDist_cokerCornerProcess_dualF2CosetLaw (u : ℕ) :
    ¬ Tendsto (fun n ↦ probTvDist
        ((infMatrixMeasure dualF2CosetLaw).map (fun M ↦ cokerCornerProcess DualF2 u M n))
        (cohenLenstraLocalMeasure DualF2 u)) atTop (𝓝 0) := by
  intro htend
  have : IsProbabilityMeasure (cohenLenstraLocalMeasure DualF2 u) :=
    isProbabilityMeasure_cohenLenstraLocalMeasure DualF2 u
  have hw_pos := cohenLenstraLocalWeight_dualF2_residueField_pos u
  obtain ⟨n, hn⟩ := (htend.eventually (Iio_mem_nhds hw_pos)).exists
  have : IsProbabilityMeasure
      ((infMatrixMeasure dualF2CosetLaw).map (fun M ↦ cokerCornerProcess DualF2 u M n)) :=
    (Measure.isProbabilityMeasure_map_iff
      (measurable_cokerCornerProcess DualF2 u n).aemeasurable).mpr inferInstance
  have hge := abs_measureReal_sub_le_probTvDist
    ((infMatrixMeasure dualF2CosetLaw).map (fun M ↦ cokerCornerProcess DualF2 u M n))
    (cohenLenstraLocalMeasure DualF2 u)
    (measurableSet_singleton (modClass DualF2 (IsLocalRing.ResidueField DualF2)))
  rw [measureReal_def, cokerCornerProcess_dualF2CosetLaw_apply_residueField_eq_zero,
    ENNReal.toReal_zero, cohenLenstraLocalMeasure_real_singleton,
    cohenLenstraLocalWeightClass_modClass, zero_sub, abs_neg, abs_of_pos hw_pos] at hge
  exact not_lt_of_ge hge hn

/-- For every `u : ℕ`, under `infMatrixMeasure dualF2CosetLaw`, the event where the `1`-indexed
Cesàro empirical averages of `{modClass DualF2 (IsLocalRing.ResidueField DualF2)}` converge to
`cohenLenstraLocalWeight DualF2 u (IsLocalRing.ResidueField DualF2)` has measure `0`. -/
theorem cesaro_ergodic_event_dualF2CosetLaw_eq_zero (u : ℕ) :
    infMatrixMeasure dualF2CosetLaw
      {M : InfMatrix DualF2 | Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ i ∈ Finset.Icc 1 N,
          ({modClass DualF2 (IsLocalRing.ResidueField DualF2)} :
              Set (FinModIsoClass DualF2)).indicator
            (1 : FinModIsoClass DualF2 → ℝ) (cokerCornerProcess DualF2 u M i)) atTop
        (𝓝 (cohenLenstraLocalWeight DualF2 u (IsLocalRing.ResidueField DualF2)))} = 0 := by
  refine measure_mono_null (fun M hM ↦ ?_) dualF2_nonCoset_null; intro hall
  have hne : ∀ i : ℕ,
      cokerCornerProcess DualF2 u M i ≠ modClass DualF2 (IsLocalRing.ResidueField DualF2) :=
    fun i heq ↦ not_nonempty_matrixCoker_linearEquiv_residueField_of_entries_in_coset
      (infCornerMatrix i (i + u) M) (fun r c ↦ hall (r.1, c.1)) ((modClass_eq_iff DualF2).mp heq)
  have hzero : ∀ N : ℕ, (N : ℝ)⁻¹ * (∑ i ∈ Finset.Icc 1 N,
      ({modClass DualF2 (IsLocalRing.ResidueField DualF2)} :
          Set (FinModIsoClass DualF2)).indicator
        (1 : FinModIsoClass DualF2 → ℝ) (cokerCornerProcess DualF2 u M i)) = 0 := fun N ↦ by
    simp [Set.indicator_of_notMem, hne]
  change Tendsto _ atTop _ at hM; simp_rw [hzero] at hM
  exact (cohenLenstraLocalWeight_dualF2_residueField_pos u).ne'
    (tendsto_nhds_unique hM tendsto_const_nhds)

private lemma not_ae_of_measure_eq_zero {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {P : α → Prop} (h0 : μ {x | P x} = 0) : ¬ ∀ᵐ x ∂μ, P x := fun hae ↦ by
  have hEc0 : μ {x | P x}ᶜ = 0 := ae_iff.mp hae
  have h1 : (1 : ℝ≥0∞) ≤ 0 := by
    calc (1 : ℝ≥0∞) = μ ({x | P x} ∪ {x | P x}ᶜ) := by rw [Set.union_compl_self, measure_univ]
      _ ≤ μ {x | P x} + μ {x | P x}ᶜ := measure_union_le _ _
      _ = 0 := by rw [h0, hEc0, add_zero]
  exact not_lt_of_ge h1 zero_lt_one

/-- For every `u : ℕ`, under `infMatrixMeasure dualF2CosetLaw`, the `1`-indexed Cesàro empirical
averages of `{modClass DualF2 (IsLocalRing.ResidueField DualF2)}` fail to converge almost surely to
`cohenLenstraLocalWeight DualF2 u (IsLocalRing.ResidueField DualF2)`. -/
theorem not_ae_tendsto_cesaro_cokerCornerProcess_dualF2CosetLaw (u : ℕ) :
    ¬ ∀ᵐ M ∂infMatrixMeasure dualF2CosetLaw,
      Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ i ∈ Finset.Icc 1 N,
          ({modClass DualF2 (IsLocalRing.ResidueField DualF2)} :
              Set (FinModIsoClass DualF2)).indicator
            (1 : FinModIsoClass DualF2 → ℝ) (cokerCornerProcess DualF2 u M i)) atTop
        (𝓝 (cohenLenstraLocalWeight DualF2 u (IsLocalRing.ResidueField DualF2))) :=
  not_ae_of_measure_eq_zero (cesaro_ergodic_event_dualF2CosetLaw_eq_zero u)

end DualF2Counterexample

end Papers.arxiv_2609_10894
