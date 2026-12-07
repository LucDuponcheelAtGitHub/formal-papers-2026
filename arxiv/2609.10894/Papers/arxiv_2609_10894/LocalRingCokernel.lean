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

public import Mathlib.Algebra.Group.AddChar
public import Mathlib.Algebra.Ring.Subring.Defs
public import Mathlib.Analysis.Complex.Norm
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Dirac.Basic
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.MeasureTheory.Measure.Sum
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
public import Mathlib.RingTheory.NonUnitalSubring.Defs
public import TauCeti.LinearAlgebra.Matrix.Triangular

import Mathlib.Analysis.Fourier.FiniteAbelian.Orthogonality
import Mathlib.Analysis.Normed.Ring.Finite
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.TensorProduct.Quotient
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.RingTheory.LocalRing.Module
import Mathlib.RingTheory.Nakayama
import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# Local-Ring Cokernels, Cohen–Lenstra Weights, Unitriangular Orbits, and Non-Concentration

Foundational finite-local-ring algebra, corner-cokernel invariance under the transposed
unitriangular action $T^{\mathsf{T}} \backslash \mathrm{Mat} / T$, local Cohen–Lenstra measures,
and additive-character contraction bounds from subgroup-coset non-concentration.

## Main declarations

* `Papers.arxiv_2609_10894.residueCard`, `Papers.arxiv_2609_10894.one_lt_residueCard`:
  residue field cardinality $q = |R / \mathfrak{m}| > 1$ of a finite commutative local ring.
* `Papers.arxiv_2609_10894.matrixCoker`, `Papers.arxiv_2609_10894.matrixCoker_mul_equiv`,
  `Papers.arxiv_2609_10894.cornerMatrix`: matrix cokernels $\mathrm{coker}(M)$, invariance under
  two-sided $\mathrm{GL}$ multiplication, and top-left $i \times j$ corner matrices.
* `Papers.arxiv_2609_10894.FinModIsoClass`, `Papers.arxiv_2609_10894.modClass`,
  `Papers.arxiv_2609_10894.modClass_eq_iff`, `Papers.arxiv_2609_10894.modClass_quotient_mk`:
  countable measurable space of isomorphism classes of finitely generated $R$-modules.
* `Papers.arxiv_2609_10894.minGenCount`, `Papers.arxiv_2609_10894.minRelCount`,
  `Papers.arxiv_2609_10894.cokerDimDiff`, `Papers.arxiv_2609_10894.cokerDimDiffClass`,
  `Papers.arxiv_2609_10894.cokerDimDiff_fin_fun`: minimal presentation invariant $d(A)$.
* `Papers.arxiv_2609_10894.cohenLenstraLocalWeight`,
  `Papers.arxiv_2609_10894.cohenLenstraLocalMeasure`: local Cohen–Lenstra weights and measure
  $\mu_u$ on `FinModIsoClass R`.
* `Papers.arxiv_2609_10894.unitriangularAction`, `Papers.arxiv_2609_10894.UnitriangularOrbit`,
  `Papers.arxiv_2609_10894.cornerMatrix_modClass_invariant_of_unitriangularOrbit`: orbit space
  for $(L, U) \cdot M = L^{\mathsf{T}} M U$ and corner-cokernel invariance across orbits.
* `Papers.arxiv_2609_10894.NotSupportedOnAddSubgroupCoset`,
  `Papers.arxiv_2609_10894.NotSupportedOnIdealOrUnitSubringCoset`,
  `Papers.arxiv_2609_10894.notSupportedOnAddSubgroupCoset_imp_idealOrUnitSubring`,
  `Papers.arxiv_2609_10894.notSupportedOnIdealOrUnitSubringCoset_imp_ideal`,
  `Papers.arxiv_2609_10894.notSupportedOnIdealOrUnitSubringCoset_imp_unit_subring`,
  `Papers.arxiv_2609_10894.notSupportedOnIdealOrUnitSubringCoset_imp_unit_nonUnitalSubring`,
  `Papers.arxiv_2609_10894.exists_character_bound_of_notSupportedOnAddSubgroupCoset`:
  non-concentration on proper additive subgroup cosets and the sharp ideal/unit-subring coset
  condition (`NotSupportedOnIdealOrUnitSubringCoset`), together with uniform spectral contraction
  of nontrivial additive characters.

## Source correspondence

In Nikita Lvov, *A dynamic point of view on universality for random matrices over finite local
rings* (`arXiv:2609.10894v1`, `ErgodicUniversalityFinal.tex`):

* Section 1 (lines 149–158): local Cohen–Lenstra weights $\mu_u(A)$ and presentation index
  $d(A)$, with $q$ the residue field cardinality and $d(R^k) = k$.
* Section 1.1 (line 177): non-concentration hypotheses on the entry distribution $\xi$.
* Section 2 (lines 223–253): unitriangular orbit quotient map $t$ and corner cokernels
  $\mathrm{coker}(M_{i,j})$.

## Formalization Notes

* We make explicit the paper's standing commutativity hypothesis `[CommRing R]` (matching the
  paper's reference to the residue field of $R$ and Sawin–Wood weights).
* For top-left corner cokernels to remain invariant under the unitriangular quotient $t$, the left
  factor $L \in T$ must act by $L^{\mathsf{T}}$ (so $L^{\mathsf{T}} M U$ rather than $L M U$).
* The naive condition excluding translates of proper ideals or proper unital/non-unital subrings
  fails over $\mathbb{F}_2[\varepsilon]/(\varepsilon^2)$ for the law $\tfrac{1}{2}(\delta_0 +
  \delta_{1+\varepsilon})$ supported on the unit-multiple $(1+\varepsilon)\cdot\mathbb{F}_2$
  (see `ErrataCounterexamples.lean`). We formalize the sharp non-concentration hypothesis
  `NotSupportedOnIdealOrUnitSubringCoset`, requiring $\xi$ to avoid every coset of a proper
  ideal and every coset of a unit-multiple $u S$ of a proper unital subring (which also implies
  non-concentration on cosets of unit-multiples of proper non-unital subrings over finite local
  rings). Over $\mathbb{F}_8$, this is strictly weaker than `NotSupportedOnAddSubgroupCoset`.
-/

public section

namespace Papers.arxiv_2609_10894

open scoped BigOperators Matrix TensorProduct

/-! ### 1. Residue field cardinality -/

section ResidueCard

/-- Cardinality `q = |R / 𝔪|` of the residue field of a finite commutative local ring `R`. -/
@[expose, nolint unusedArguments]
noncomputable def residueCard (R : Type*) [CommRing R] [IsLocalRing R] [Finite R] : ℕ :=
  Nat.card (IsLocalRing.ResidueField R)

/-- Definitional unfolding of `residueCard`. -/
theorem residueCard_def (R : Type*) [CommRing R] [IsLocalRing R] [Finite R] :
    residueCard R = Nat.card (IsLocalRing.ResidueField R) :=
  rfl

/-- The residue field of a finite local ring has cardinality strictly greater than `1`. -/
theorem one_lt_residueCard (R : Type*) [CommRing R] [IsLocalRing R] [Finite R] :
    1 < residueCard R := by
  have : Finite (IsLocalRing.ResidueField R) :=
    Finite.of_surjective (IsLocalRing.residue R) IsLocalRing.residue_surjective
  exact Finite.one_lt_card

/-- The residue field cardinality of a finite local ring is positive. -/
theorem residueCard_pos (R : Type*) [CommRing R] [IsLocalRing R] [Finite R] :
    0 < residueCard R :=
  Nat.zero_lt_of_lt (one_lt_residueCard R)

end ResidueCard

/-! ### 2. Matrix cokernels and top-left corners -/

section MatrixCoker

variable {R : Type*} [CommRing R]

/-- The cokernel `(Fin n → R) ⧸ LinearMap.range M.mulVecLin` of an `n × m` matrix `M` over `R`. -/
@[expose]
def matrixCoker {n m : ℕ} (M : Matrix (Fin n) (Fin m) R) : Type _ :=
  (Fin n → R) ⧸ LinearMap.range M.mulVecLin

instance instAddCommGroupMatrixCoker {n m : ℕ} (M : Matrix (Fin n) (Fin m) R) :
    AddCommGroup (matrixCoker M) :=
  inferInstanceAs <| AddCommGroup ((Fin n → R) ⧸ LinearMap.range M.mulVecLin)

instance instModuleMatrixCoker {n m : ℕ} (M : Matrix (Fin n) (Fin m) R) :
    Module R (matrixCoker M) :=
  inferInstanceAs <| Module R ((Fin n → R) ⧸ LinearMap.range M.mulVecLin)

instance instFiniteMatrixCoker [Finite R] {n m : ℕ} (M : Matrix (Fin n) (Fin m) R) :
    Finite (matrixCoker M) :=
  Finite.of_surjective _ (Submodule.mkQ_surjective (LinearMap.range M.mulVecLin))

/-- Canonical identification of `matrixCoker M` with the quotient of `Fin n → R` by the column
space of `M`. -/
def matrixCokerEquiv {n m : ℕ} (M : Matrix (Fin n) (Fin m) R) :
    matrixCoker M ≃ₗ[R] (Fin n → R) ⧸ LinearMap.range M.mulVecLin :=
  LinearEquiv.refl R _

/-- Two-sided multiplication by invertible matrices induces an `R`-linear equivalence on matrix
cokernels. -/
noncomputable def matrixCokerMulEquiv {n m : ℕ} (P : Matrix.GeneralLinearGroup (Fin n) R)
    (Q : Matrix.GeneralLinearGroup (Fin m) R) (M : Matrix (Fin n) (Fin m) R) :
    matrixCoker (P.val * M * Q.val) ≃ₗ[R] matrixCoker M := by
  let eP : (Fin n → R) ≃ₗ[R] (Fin n → R) :=
    { toLinearMap := P.val.mulVecLin
      invFun := fun v ↦ P.inv *ᵥ v
      left_inv := fun v ↦ by
        change P.inv *ᵥ (P.val *ᵥ v) = v
        rw [Matrix.mulVec_mulVec, P.inv_val, Matrix.one_mulVec]
      right_inv := fun v ↦ by
        change P.val *ᵥ (P.inv *ᵥ v) = v
        rw [Matrix.mulVec_mulVec, P.val_inv, Matrix.one_mulVec] }
  let eQ : (Fin m → R) ≃ₗ[R] (Fin m → R) :=
    { toLinearMap := Q.val.mulVecLin
      invFun := fun v ↦ Q.inv *ᵥ v
      left_inv := fun v ↦ by
        change Q.inv *ᵥ (Q.val *ᵥ v) = v
        rw [Matrix.mulVec_mulVec, Q.inv_val, Matrix.one_mulVec]
      right_inv := fun v ↦ by
        change Q.val *ᵥ (Q.inv *ᵥ v) = v
        rw [Matrix.mulVec_mulVec, Q.val_inv, Matrix.one_mulVec] }
  have hrange : LinearMap.range (P.val * M * Q.val).mulVecLin =
      (LinearMap.range M.mulVecLin).map eP.toLinearMap := by
    have hQ : LinearMap.range Q.val.mulVecLin = ⊤ :=
      LinearMap.range_eq_top.mpr eQ.surjective
    rw [Matrix.mulVecLin_mul, Matrix.mulVecLin_mul, LinearMap.range_comp]
    change Submodule.map (P.val.mulVecLin ∘ₗ M.mulVecLin) (LinearMap.range Q.val.mulVecLin) = _
    rw [hQ, Submodule.map_top, LinearMap.range_comp]
  have hmap : (LinearMap.range (P.val * M * Q.val).mulVecLin).map eP.symm.toLinearMap =
      LinearMap.range M.mulVecLin := by
    rw [hrange, ← Submodule.map_comp]
    have hcomp : eP.symm.toLinearMap.comp eP.toLinearMap = LinearMap.id :=
      LinearMap.ext fun v ↦ eP.left_inv v
    rw [hcomp, Submodule.map_id]
  exact (matrixCokerEquiv _).trans
    ((Submodule.Quotient.equiv _ _ eP.symm hmap).trans (matrixCokerEquiv _).symm)

/-- Cokernel invariance under left and right multiplication by general linear matrices. -/
theorem matrixCoker_mul_equiv {n m : ℕ} (P : Matrix.GeneralLinearGroup (Fin n) R)
    (Q : Matrix.GeneralLinearGroup (Fin m) R) (M : Matrix (Fin n) (Fin m) R) :
    Nonempty (matrixCoker (P.val * M * Q.val) ≃ₗ[R] matrixCoker M) :=
  ⟨matrixCokerMulEquiv P Q M⟩

end MatrixCoker

section CornerMatrix

/-- The top-left `i × j` corner submatrix of an `a × b` matrix `M`. -/
@[expose]
def cornerMatrix {R : Type*} {a b : ℕ} (M : Matrix (Fin a) (Fin b) R) (i j : ℕ) (hi : i ≤ a)
    (hj : j ≤ b) : Matrix (Fin i) (Fin j) R :=
  M.submatrix (Fin.castLE hi) (Fin.castLE hj)

/-- Entrywise evaluation of `cornerMatrix`. -/
@[simp, grind =]
theorem cornerMatrix_apply {R : Type*} {a b : ℕ} (M : Matrix (Fin a) (Fin b) R) {i j : ℕ}
    (hi : i ≤ a) (hj : j ≤ b) (r : Fin i) (c : Fin j) :
    cornerMatrix M i j hi hj r c = M (Fin.castLE hi r) (Fin.castLE hj c) :=
  rfl

end CornerMatrix

/-! ### 3. Isomorphism classes of finite `R`-modules -/

section FinModIsoClass

variable (R : Type*) [CommRing R]

/-- Equivalence relation on finite presentations `(n, K)` given by `R`-linear isomorphism of the
quotients `(Fin n → R) ⧸ K`. -/
@[expose]
def finModSetoid : Setoid (Σ n : ℕ, Submodule R (Fin n → R)) where
  r p q := Nonempty (((Fin p.1 → R) ⧸ p.2) ≃ₗ[R] ((Fin q.1 → R) ⧸ q.2))
  iseqv :=
    { refl := fun _ ↦ ⟨LinearEquiv.refl R _⟩
      symm := fun ⟨e⟩ ↦ ⟨e.symm⟩
      trans := fun ⟨e₁⟩ ⟨e₂⟩ ↦ ⟨e₁.trans e₂⟩ }

/-- Isomorphism classes of finitely generated `R`-modules, realized as a quotient of presentations
`(n, K)` with `K ≤ (Fin n → R)`. -/
@[expose]
def FinModIsoClass : Type _ :=
  Quotient (finModSetoid R)

instance instInhabitedFinModIsoClass : Inhabited (FinModIsoClass R) :=
  ⟨Quotient.mk (finModSetoid R) ⟨0, ⊥⟩⟩

instance instCountableFinModIsoClass [Finite R] : Countable (FinModIsoClass R) := by
  have : ∀ n : ℕ, Finite (Submodule R (Fin n → R)) := fun n ↦
    Finite.of_injective (SetLike.coe : Submodule R (Fin n → R) → Set (Fin n → R))
      SetLike.coe_injective
  have : Countable (Σ n : ℕ, Submodule R (Fin n → R)) := inferInstance
  exact Quotient.countable

instance instMeasurableSpaceFinModIsoClass : MeasurableSpace (FinModIsoClass R) := ⊤

instance instMeasurableSingletonClassFinModIsoClass :
    MeasurableSingletonClass (FinModIsoClass R) where
  measurableSet_singleton _ := trivial

private noncomputable def modClassSurj (A : Type*) [AddCommGroup A] [Module R A] [Finite A] :
    (Fin (Nat.card A) → R) →ₗ[R] A :=
  let e : A ≃ Fin (Nat.card A) := Finite.equivFinOfCardEq rfl
  Fintype.linearCombination R fun i ↦ e.symm i

private theorem modClassSurj_surjective (A : Type*) [AddCommGroup A] [Module R A] [Finite A] :
    Function.Surjective (modClassSurj R A) := by
  classical
  let e : A ≃ Fin (Nat.card A) := Finite.equivFinOfCardEq rfl
  intro a
  refine ⟨Pi.single (e a) 1, ?_⟩
  change Fintype.linearCombination R (fun i ↦ e.symm i) (Pi.single (e a) 1) = a
  rw [Fintype.linearCombination_apply, Finset.sum_eq_single (e a)]
  · simp [e]
  · intro j _ hja
    simp [hja]
  · intro hmem
    exact absurd (Finset.mem_univ _) hmem

private noncomputable def modClassQuotEquiv (A : Type*) [AddCommGroup A] [Module R A]
    [Finite A] : ((Fin (Nat.card A) → R) ⧸ LinearMap.ker (modClassSurj R A)) ≃ₗ[R] A :=
  (modClassSurj R A).quotKerEquivOfSurjective (modClassSurj_surjective R A)

/-- The isomorphism class `modClass R A : FinModIsoClass R` of a finite `R`-module `A`. -/
noncomputable def modClass (A : Type*) [AddCommGroup A] [Module R A] [Finite A] :
    FinModIsoClass R :=
  Quotient.mk (finModSetoid R) ⟨Nat.card A, LinearMap.ker (modClassSurj R A)⟩

/-- Two finite `R`-modules have the same `modClass` iff they are `R`-linearly isomorphic. -/
theorem modClass_eq_iff {A B : Type*} [AddCommGroup A] [Module R A] [Finite A]
    [AddCommGroup B] [Module R B] [Finite B] :
    modClass R A = modClass R B ↔ Nonempty (A ≃ₗ[R] B) := by
  change (Quotient.mk (finModSetoid R) ⟨Nat.card A, LinearMap.ker (modClassSurj R A)⟩ =
      Quotient.mk (finModSetoid R) ⟨Nat.card B, LinearMap.ker (modClassSurj R B)⟩) ↔
    Nonempty (A ≃ₗ[R] B)
  rw [Quotient.eq (r := finModSetoid R)]
  change Nonempty (((Fin (Nat.card A) → R) ⧸ LinearMap.ker (modClassSurj R A)) ≃ₗ[R]
      ((Fin (Nat.card B) → R) ⧸ LinearMap.ker (modClassSurj R B))) ↔
    Nonempty (A ≃ₗ[R] B)
  constructor
  · rintro ⟨e⟩
    exact ⟨(modClassQuotEquiv R A).symm.trans (e.trans (modClassQuotEquiv R B))⟩
  · rintro ⟨e⟩
    exact ⟨(modClassQuotEquiv R A).trans (e.trans (modClassQuotEquiv R B).symm)⟩

/-- Taking `modClass` of a quotient `(Fin n → R) ⧸ K` recovers its canonical class in
`FinModIsoClass R`. -/
theorem modClass_quotient_mk [Finite R] {n : ℕ} (K : Submodule R (Fin n → R)) :
    let _ : Finite ((Fin n → R) ⧸ K) := Finite.of_surjective _ (Submodule.mkQ_surjective K)
    modClass R ((Fin n → R) ⧸ K) = Quotient.mk (finModSetoid R) ⟨n, K⟩ := by
  have _ : Finite ((Fin n → R) ⧸ K) := Finite.of_surjective _ (Submodule.mkQ_surjective K)
  dsimp only
  change Quotient.mk (finModSetoid R) _ = Quotient.mk (finModSetoid R) ⟨n, K⟩
  rw [Quotient.eq (r := finModSetoid R)]
  exact ⟨modClassQuotEquiv R ((Fin n → R) ⧸ K)⟩

end FinModIsoClass

/-! ### 4. Minimal presentations and index `cokerDimDiff` -/

section MinPresentation

variable (R : Type*) [CommRing R] [IsLocalRing R]

/-- Minimal number of generators of an `R`-module `A` over a local ring `R`, defined as
`dim_{R/𝔪} (k ⊗[R] A)`. -/
@[expose]
noncomputable def minGenCount (A : Type*) [AddCommGroup A] [Module R A] : ℕ :=
  Module.finrank (IsLocalRing.ResidueField R) (IsLocalRing.ResidueField R ⊗[R] A)

/-- Definitional unfolding of `minGenCount`. -/
theorem minGenCount_def (A : Type*) [AddCommGroup A] [Module R A] :
    minGenCount R A =
      Module.finrank (IsLocalRing.ResidueField R) (IsLocalRing.ResidueField R ⊗[R] A) :=
  rfl

/-- `minGenCount` is invariant under `R`-linear isomorphisms. -/
theorem minGenCount_congr {A B : Type*} [AddCommGroup A] [Module R A] [AddCommGroup B]
    [Module R B] (e : A ≃ₗ[R] B) : minGenCount R A = minGenCount R B :=
  (e.baseChange R (IsLocalRing.ResidueField R) A B).finrank_eq

/-- A subsingleton module has `minGenCount` equal to zero. -/
@[simp]
theorem minGenCount_eq_zero_of_subsingleton (A : Type*) [AddCommGroup A] [Module R A]
    [Subsingleton A] : minGenCount R A = 0 := by
  rw [minGenCount_def]
  exact Module.finrank_zero_of_subsingleton

private noncomputable def finFunTensorEquiv (k : ℕ) :
    (IsLocalRing.ResidueField R ⊗[R] (Fin k → R))
      ≃ₗ[IsLocalRing.ResidueField R] (Fin k → IsLocalRing.ResidueField R) :=
  TensorProduct.piScalarRight R (IsLocalRing.ResidueField R) (IsLocalRing.ResidueField R) (Fin k)

/-- The minimal generator count of the free module `Fin k → R` is `k`. -/
@[simp]
theorem minGenCount_fin_fun (k : ℕ) : minGenCount R (Fin k → R) = k := by
  rw [minGenCount_def, (finFunTensorEquiv R k).finrank_eq, Module.finrank_fin_fun]

/-- **Nakayama's lemma generator theorem**: every finitely generated `R`-module `A` admits a
surjective `R`-linear map `(Fin (minGenCount R A) → R) →ₗ[R] A`. -/
theorem exists_surjective_fin_fun_of_finite (A : Type*) [AddCommGroup A] [Module R A]
    [Module.Finite R A] :
    ∃ f : (Fin (minGenCount R A) → R) →ₗ[R] A, Function.Surjective f := by
  classical
  let b : Module.Basis (Fin (minGenCount R A)) (IsLocalRing.ResidueField R)
      (IsLocalRing.ResidueField R ⊗[R] A) :=
    Module.finBasisOfFinrankEq (IsLocalRing.ResidueField R)
      (IsLocalRing.ResidueField R ⊗[R] A) rfl
  choose v hv using fun i ↦
    TensorProduct.mk_surjective R A (IsLocalRing.ResidueField R) IsLocalRing.residue_surjective
      (b i)
  refine ⟨Fintype.linearCombination R v, ?_⟩
  rw [← LinearMap.range_eq_top, Fintype.range_linearCombination]
  exact IsLocalRing.span_eq_top_of_tmul_eq_basis v b hv

/-- Minimal number of relations `minRelCount R A` of a finitely generated `R`-module `A`: the
minimal generator count of `LinearMap.ker f` for a minimal surjection
`f : (Fin (minGenCount R A) → R) →ₗ[R] A`. -/
noncomputable def minRelCount (A : Type*) [AddCommGroup A] [Module R A] [Module.Finite R A] : ℕ :=
  minGenCount R (LinearMap.ker (Classical.choose (exists_surjective_fin_fun_of_finite R A)))

private theorem exists_gl_comp_eq_of_surjective {A B : Type*} [AddCommGroup A] [Module R A]
    [Module.Finite R A] [AddCommGroup B] [Module R B] [Module.Finite R B] (e : A ≃ₗ[R] B)
    {f₁ : (Fin (minGenCount R A) → R) →ₗ[R] A} (hf₁ : Function.Surjective f₁)
    {f₂ : (Fin (minGenCount R B) → R) →ₗ[R] B} (hf₂ : Function.Surjective f₂) :
    ∃ g : (Fin (minGenCount R A) → R) ≃ₗ[R] (Fin (minGenCount R B) → R),
      f₂ ∘ₗ g.toLinearMap = e.toLinearMap ∘ₗ f₁ := by
  classical
  have hμ : minGenCount R A = minGenCount R B := minGenCount_congr R e
  let μ := minGenCount R B
  let eμ : Fin (minGenCount R A) ≃ Fin μ := finCongr hμ
  let eFin : (Fin (minGenCount R A) → R) ≃ₗ[R] (Fin μ → R) :=
    LinearEquiv.piCongrLeft' R (fun _ ↦ R) eμ
  let f₁' : (Fin μ → R) →ₗ[R] A := f₁ ∘ₗ eFin.symm.toLinearMap
  have hf₁' : Function.Surjective f₁' := hf₁.comp eFin.symm.surjective
  let q₁ : A →ₗ[R] (IsLocalRing.ResidueField R ⊗[R] A) :=
    TensorProduct.mk R (IsLocalRing.ResidueField R) A 1
  let q₂ : B →ₗ[R] (IsLocalRing.ResidueField R ⊗[R] B) :=
    TensorProduct.mk R (IsLocalRing.ResidueField R) B 1
  let eBar : (IsLocalRing.ResidueField R ⊗[R] A) ≃ₗ[IsLocalRing.ResidueField R]
      (IsLocalRing.ResidueField R ⊗[R] B) :=
    e.baseChange R (IsLocalRing.ResidueField R) A B
  have heBar (a : A) : eBar (q₁ a) = q₂ (e a) := rfl
  let std : Fin μ → (Fin μ → R) := fun i ↦ Pi.single i 1
  let v : Fin μ → A := fun i ↦ f₁' (std i)
  let w : Fin μ → B := fun i ↦ f₂ (std i)
  have hspan_v : Submodule.span (IsLocalRing.ResidueField R) (Set.range (q₁ ∘ v)) = ⊤ := by
    rw [← Submodule.restrictScalars_eq_top_iff R,
      Submodule.restrictScalars_span R _ (by exact IsLocalRing.residue_surjective),
      Set.range_comp, ← Submodule.map_span,
      IsLocalRing.map_tensorProduct_mk_eq_top]
    rw [eq_top_iff]
    intro a _
    obtain ⟨c, rfl⟩ := hf₁' a
    have hc_eq : c = ∑ i, c i • std i := by
      ext j
      simp [std, Pi.single_apply]
    rw [hc_eq, map_sum]
    refine Submodule.sum_mem _ fun i _ ↦ ?_
    rw [map_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have hspan_w : Submodule.span (IsLocalRing.ResidueField R) (Set.range (q₂ ∘ w)) = ⊤ := by
    rw [← Submodule.restrictScalars_eq_top_iff R,
      Submodule.restrictScalars_span R _ (by exact IsLocalRing.residue_surjective),
      Set.range_comp, ← Submodule.map_span,
      IsLocalRing.map_tensorProduct_mk_eq_top]
    rw [eq_top_iff]
    intro b _
    obtain ⟨c, rfl⟩ := hf₂ b
    have hc_eq : c = ∑ i, c i • std i := by
      ext j
      simp [std, Pi.single_apply]
    rw [hc_eq, map_sum]
    refine Submodule.sum_mem _ fun i _ ↦ ?_
    rw [map_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have hrankA : Module.finrank (IsLocalRing.ResidueField R)
      (IsLocalRing.ResidueField R ⊗[R] A) = μ := hμ
  have hrankB : Module.finrank (IsLocalRing.ResidueField R)
      (IsLocalRing.ResidueField R ⊗[R] B) = μ := rfl
  let bv : Module.Basis (Fin μ) (IsLocalRing.ResidueField R)
      (IsLocalRing.ResidueField R ⊗[R] A) :=
    basisOfTopLeSpanOfCardEqFinrank (q₁ ∘ v) hspan_v.ge (by simp [hrankA])
  let bw : Module.Basis (Fin μ) (IsLocalRing.ResidueField R)
      (IsLocalRing.ResidueField R ⊗[R] B) :=
    basisOfTopLeSpanOfCardEqFinrank (q₂ ∘ w) hspan_w.ge (by simp [hrankB])
  have hbv_eq (i : Fin μ) : bv i = q₁ (v i) :=
    congrFun (coe_basisOfTopLeSpanOfCardEqFinrank (q₁ ∘ v) hspan_v.ge (by simp [hrankA])) i
  have hbw_eq (i : Fin μ) : bw i = q₂ (w i) :=
    congrFun (coe_basisOfTopLeSpanOfCardEqFinrank (q₂ ∘ w) hspan_w.ge (by simp [hrankB])) i
  choose c hc using fun i ↦ hf₂ (e (v i))
  let G : Matrix (Fin μ) (Fin μ) R := Matrix.of fun j i ↦ c i j
  have hGcol (i : Fin μ) : G *ᵥ std i = c i := by
    ext j
    simp [G, std, Matrix.mulVec, dotProduct, Pi.single_apply]
  have hcomp : f₂ ∘ₗ G.mulVecLin = e.toLinearMap ∘ₗ f₁' := by
    apply (Pi.basisFun R (Fin μ)).ext
    intro i
    change f₂ (G *ᵥ (Pi.basisFun R (Fin μ) i)) = e (f₁' (Pi.basisFun R (Fin μ) i))
    have hstd : (Pi.basisFun R (Fin μ) i) = std i := by
      ext j
      simp [std, Pi.basisFun_apply]
    rw [hstd, hGcol i, hc i]
  let Gbar : Matrix (Fin μ) (Fin μ) (IsLocalRing.ResidueField R) :=
    G.map (IsLocalRing.residue R)
  have hGbar_col : Gbar.mulVecLin =
      bw.equivFun.toLinearMap ∘ₗ eBar.toLinearMap ∘ₗ bv.equivFun.symm.toLinearMap := by
    apply (Pi.basisFun (IsLocalRing.ResidueField R) (Fin μ)).ext
    intro i
    ext j
    have hq2 : q₂ (f₂ (G *ᵥ std i)) = q₂ (e (v i)) := congrArg q₂ (by rw [hGcol i, hc i])
    have hlhs : q₂ (f₂ (G *ᵥ std i)) =
        ∑ k, IsLocalRing.residue R (G k i) • bw k := by
      have hvec : G *ᵥ std i = ∑ k, G k i • std k := by
        ext m
        simp [G, std, Matrix.mulVec, dotProduct, Pi.single_apply]
      rw [hvec, map_sum, map_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [map_smul]
      change (1 : IsLocalRing.ResidueField R) ⊗ₜ[R] (G k i • w k) =
        IsLocalRing.residue R (G k i) • bw k
      rw [TensorProduct.tmul_smul, ← algebraMap_smul (IsLocalRing.ResidueField R),
        IsLocalRing.ResidueField.algebraMap_eq]
      change IsLocalRing.residue R (G k i) • q₂ (w k) = IsLocalRing.residue R (G k i) • bw k
      rw [hbw_eq k]
    have hrhs : q₂ (e (v i)) = eBar (bv i) := by rw [hbv_eq i, heBar (v i)]
    have heq : (∑ k, IsLocalRing.residue R (G k i) • bw k) = eBar (bv i) :=
      hlhs.symm.trans (hq2.trans hrhs)
    have hcoeff := congrArg (fun z ↦ bw.equivFun z j) heq
    simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Module.Basis.equivFun_self, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte] at hcoeff
    change (Gbar *ᵥ (Pi.basisFun (IsLocalRing.ResidueField R) (Fin μ) i)) j =
      bw.equivFun (eBar (bv.equivFun.symm (Pi.basisFun (IsLocalRing.ResidueField R) (Fin μ) i))) j
    have hbv_symm : bv.equivFun.symm (Pi.basisFun (IsLocalRing.ResidueField R) (Fin μ) i) =
        bv i := by
      apply bv.equivFun.injective
      rw [bv.equivFun.apply_symm_apply]
      ext k
      simp [Pi.basisFun_apply, Pi.single_apply, eq_comm]
    rw [hbv_symm, ← hcoeff]
    simp [Gbar, Matrix.mulVec, dotProduct, Pi.basisFun_apply, Pi.single_apply]
  have hGbar_bij : Function.Bijective Gbar.mulVecLin := by
    rw [hGbar_col]
    exact (bw.equivFun.bijective).comp ((eBar.bijective).comp bv.equivFun.symm.bijective)
  have hGbar_unit : IsUnit Gbar := Matrix.mulVec_injective_iff_isUnit.mp hGbar_bij.1
  have hGbar_det : IsUnit Gbar.det := (Matrix.isUnit_iff_isUnit_det Gbar).mp hGbar_unit
  have hG_det : IsUnit G.det := by
    apply isUnit_of_map_unit (IsLocalRing.residue R)
    simpa [Gbar, RingHom.map_det] using hGbar_det
  have hG_unit : IsUnit G := (Matrix.isUnit_iff_isUnit_det G).mpr hG_det
  let P : Matrix.GeneralLinearGroup (Fin μ) R := hG_unit.unit
  have hPG : P.val = G := IsUnit.unit_spec hG_unit
  let g0 : (Fin μ → R) ≃ₗ[R] (Fin μ → R) :=
    { toLinearMap := G.mulVecLin
      invFun := fun x ↦ P.inv *ᵥ x
      left_inv := fun x ↦ by
        change P.inv *ᵥ (G *ᵥ x) = x
        rw [← hPG, Matrix.mulVec_mulVec, P.inv_val, Matrix.one_mulVec]
      right_inv := fun x ↦ by
        change G *ᵥ (P.inv *ᵥ x) = x
        rw [← hPG, Matrix.mulVec_mulVec, P.val_inv, Matrix.one_mulVec] }
  refine ⟨eFin.trans g0, ?_⟩
  refine LinearMap.ext fun x ↦ ?_
  have hx := LinearMap.congr_fun hcomp (eFin x)
  change (f₂ ∘ₗ G.mulVecLin) (eFin x) = e (f₁ (eFin.symm (eFin x)))
  rw [eFin.symm_apply_apply]
  exact hx

/-- The minimal relation count equals `minGenCount R (LinearMap.ker f)` for *any* minimal
surjection `f : (Fin (minGenCount R A) → R) →ₗ[R] A`. -/
theorem minRelCount_eq_minGenCount_ker {A : Type*} [AddCommGroup A] [Module R A]
    [Module.Finite R A] {f : (Fin (minGenCount R A) → R) →ₗ[R] A}
    (hf : Function.Surjective f) :
    minRelCount R A = minGenCount R (LinearMap.ker f) := by
  let f₀ := Classical.choose (exists_surjective_fin_fun_of_finite R A)
  have hf₀ : Function.Surjective f₀ :=
    Classical.choose_spec (exists_surjective_fin_fun_of_finite R A)
  obtain ⟨g, hg⟩ := exists_gl_comp_eq_of_surjective R (LinearEquiv.refl R A) hf₀ hf
  have hker : ∀ x, x ∈ LinearMap.ker f₀ ↔ g x ∈ LinearMap.ker f := fun x ↦ by
    have hx := LinearMap.congr_fun hg x
    simp only [LinearMap.mem_ker, LinearMap.coe_comp, LinearEquiv.coe_coe,
      Function.comp_apply, LinearEquiv.refl_toLinearMap, LinearMap.id_apply] at hx ⊢
    rw [hx]
  let eKer : LinearMap.ker f₀ ≃ₗ[R] LinearMap.ker f :=
    { toFun := fun x ↦ ⟨g x.1, (hker x.1).mp x.2⟩
      invFun := fun y ↦ ⟨g.symm y.1, (hker (g.symm y.1)).mpr (by simp [y.2])⟩
      left_inv := fun x ↦ Subtype.ext (g.left_inv x.1)
      right_inv := fun y ↦ Subtype.ext (g.right_inv y.1)
      map_add' := fun x y ↦ Subtype.ext (g.map_add x.1 y.1)
      map_smul' := fun r x ↦ Subtype.ext (g.map_smul r x.1) }
  exact minGenCount_congr R eKer

/-- `minRelCount` is invariant under `R`-linear isomorphisms. -/
theorem minRelCount_congr {A B : Type*} [AddCommGroup A] [Module R A] [Module.Finite R A]
    [AddCommGroup B] [Module R B] [Module.Finite R B] (e : A ≃ₗ[R] B) :
    minRelCount R A = minRelCount R B := by
  let f₀ := Classical.choose (exists_surjective_fin_fun_of_finite R A)
  have hf₀ : Function.Surjective f₀ :=
    Classical.choose_spec (exists_surjective_fin_fun_of_finite R A)
  let f₁ := Classical.choose (exists_surjective_fin_fun_of_finite R B)
  have hf₁ : Function.Surjective f₁ :=
    Classical.choose_spec (exists_surjective_fin_fun_of_finite R B)
  obtain ⟨g, hg⟩ := exists_gl_comp_eq_of_surjective R e hf₀ hf₁
  have hker : ∀ x, x ∈ LinearMap.ker f₀ ↔ g x ∈ LinearMap.ker f₁ := fun x ↦ by
    have hx := LinearMap.congr_fun hg x
    simp only [LinearMap.mem_ker, LinearMap.coe_comp, LinearEquiv.coe_coe,
      Function.comp_apply] at hx ⊢
    rw [hx, map_eq_zero_iff e e.injective]
  let eKer : LinearMap.ker f₀ ≃ₗ[R] LinearMap.ker f₁ :=
    { toFun := fun x ↦ ⟨g x.1, (hker x.1).mp x.2⟩
      invFun := fun y ↦ ⟨g.symm y.1, (hker (g.symm y.1)).mpr (by simp [y.2])⟩
      left_inv := fun x ↦ Subtype.ext (g.left_inv x.1)
      right_inv := fun y ↦ Subtype.ext (g.right_inv y.1)
      map_add' := fun x y ↦ Subtype.ext (g.map_add x.1 y.1)
      map_smul' := fun r x ↦ Subtype.ext (g.map_smul r x.1) }
  exact minGenCount_congr R eKer

/-- The free module `Fin k → R` has `minRelCount` equal to zero. -/
@[simp]
theorem minRelCount_fin_fun (k : ℕ) : minRelCount R (Fin k → R) = 0 := by
  let e : (Fin (minGenCount R (Fin k → R)) → R) ≃ₗ[R] (Fin k → R) :=
    LinearEquiv.piCongrLeft' R (fun _ ↦ R) (finCongr (minGenCount_fin_fun R k))
  rw [minRelCount_eq_minGenCount_ker R e.surjective]
  have : Subsingleton (LinearMap.ker e.toLinearMap) := by
    refine ⟨fun ⟨x, hx⟩ ⟨y, hy⟩ ↦ Subtype.ext ?_⟩
    have hx0 : x = 0 := e.injective (by simpa using hx)
    have hy0 : y = 0 := e.injective (by simpa using hy)
    exact hx0.trans hy0.symm
  exact minGenCount_eq_zero_of_subsingleton R _

/-- Minimal presentation index `d(A) = minGenCount R A - minRelCount R A`. -/
@[expose]
noncomputable def cokerDimDiff (A : Type*) [AddCommGroup A] [Module R A] [Module.Finite R A] : ℤ :=
  (minGenCount R A : ℤ) - (minRelCount R A : ℤ)

/-- Definitional unfolding of `cokerDimDiff`. -/
theorem cokerDimDiff_def (A : Type*) [AddCommGroup A] [Module R A] [Module.Finite R A] :
    cokerDimDiff R A = (minGenCount R A : ℤ) - (minRelCount R A : ℤ) :=
  rfl

/-- `cokerDimDiff` is invariant under `R`-linear isomorphisms. -/
theorem cokerDimDiff_congr {A B : Type*} [AddCommGroup A] [Module R A] [Module.Finite R A]
    [AddCommGroup B] [Module R B] [Module.Finite R B] (e : A ≃ₗ[R] B) :
    cokerDimDiff R A = cokerDimDiff R B := by
  rw [cokerDimDiff_def, cokerDimDiff_def, minGenCount_congr R e, minRelCount_congr R e]

/-- On the free module `Fin k → R`, `cokerDimDiff R (Fin k → R) = k`. -/
@[simp]
theorem cokerDimDiff_fin_fun (k : ℕ) : cokerDimDiff R (Fin k → R) = k := by
  simp [cokerDimDiff_def]

/-- Descend `cokerDimDiff` to isomorphism classes `FinModIsoClass R`. -/
noncomputable def cokerDimDiffClass (c : FinModIsoClass R) : ℤ :=
  Quotient.liftOn c (fun p ↦ cokerDimDiff R ((Fin p.1 → R) ⧸ p.2))
    (fun _ _ ⟨e⟩ ↦ cokerDimDiff_congr R e)

/-- Evaluating `cokerDimDiffClass` on `modClass R A` recovers `cokerDimDiff R A`. -/
@[simp, grind =]
theorem cokerDimDiffClass_modClass (A : Type*) [AddCommGroup A] [Module R A] [Finite A] :
    cokerDimDiffClass R (modClass R A) = cokerDimDiff R A := by
  dsimp only [cokerDimDiffClass, modClass]
  rw [Quotient.liftOn_mk]
  exact cokerDimDiff_congr R (modClassQuotEquiv R A)

end MinPresentation

/-! ### 5. Local Cohen–Lenstra weights and measure -/

section CohenLenstraLocal

variable (R : Type*) [CommRing R] [IsLocalRing R] [Finite R]

/-- Local Cohen–Lenstra weight `μ_u(A)` for a finite `R`-module `A` and excess parameter `u : ℕ`. -/
@[expose]
noncomputable def cohenLenstraLocalWeight (u : ℕ) (A : Type*) [AddCommGroup A] [Module R A]
    [Finite A] : ℝ :=
  if 0 < cokerDimDiff R A + (u : ℤ) + 1 then
    ((Nat.card A : ℝ) ^ u * (Nat.card (A ≃ₗ[R] A) : ℝ))⁻¹ *
      ∏' i : ℕ, (1 - ((residueCard R : ℝ)⁻¹) ^ ((cokerDimDiff R A + (u : ℤ) + 1).toNat + i))
  else 0

/-- Definitional unfolding of `cohenLenstraLocalWeight`. -/
theorem cohenLenstraLocalWeight_def (u : ℕ) (A : Type*) [AddCommGroup A] [Module R A]
    [Finite A] :
    cohenLenstraLocalWeight R u A =
      if 0 < cokerDimDiff R A + (u : ℤ) + 1 then
        ((Nat.card A : ℝ) ^ u * (Nat.card (A ≃ₗ[R] A) : ℝ))⁻¹ *
          ∏' i : ℕ,
            (1 - ((residueCard R : ℝ)⁻¹) ^ ((cokerDimDiff R A + (u : ℤ) + 1).toNat + i))
      else 0 :=
  rfl

/-- `cohenLenstraLocalWeight` is invariant under `R`-linear isomorphisms. -/
theorem cohenLenstraLocalWeight_congr (u : ℕ) {A B : Type*} [AddCommGroup A] [Module R A]
    [Finite A] [AddCommGroup B] [Module R B] [Finite B] (e : A ≃ₗ[R] B) :
    cohenLenstraLocalWeight R u A = cohenLenstraLocalWeight R u B := by
  have heqv : (A ≃ₗ[R] A) ≃ (B ≃ₗ[R] B) :=
    { toFun := fun φ ↦ e.symm.trans (φ.trans e)
      invFun := fun ψ ↦ e.trans (ψ.trans e.symm)
      left_inv := fun φ ↦ by ext x; simp
      right_inv := fun ψ ↦ by ext y; simp }
  simp only [cohenLenstraLocalWeight_def, cokerDimDiff_congr R e, Nat.card_congr e.toEquiv,
    Nat.card_congr heqv]

/-- Every local Cohen–Lenstra weight is nonnegative. -/
theorem cohenLenstraLocalWeight_nonneg (u : ℕ) (A : Type*) [AddCommGroup A] [Module R A]
    [Finite A] : 0 ≤ cohenLenstraLocalWeight R u A := by
  rw [cohenLenstraLocalWeight_def]
  split_ifs with h
  · refine mul_nonneg (by positivity) (tprod_nonneg fun i ↦ ?_)
    have hq : (1 : ℝ) < (residueCard R : ℝ) := by exact_mod_cast one_lt_residueCard R
    have hinv_le : (residueCard R : ℝ)⁻¹ ≤ 1 := (inv_le_one₀ (by positivity)).mpr hq.le
    have hpow_le : ((residueCard R : ℝ)⁻¹) ^ ((cokerDimDiff R A + (u : ℤ) + 1).toNat + i) ≤ 1 :=
      pow_le_one₀ (by positivity) hinv_le
    linarith
  · exact le_rfl

/-- Local Cohen–Lenstra weight descended to `FinModIsoClass R`. -/
noncomputable def cohenLenstraLocalWeightClass (u : ℕ) (c : FinModIsoClass R) : ℝ :=
  Quotient.liftOn c (fun p ↦
    have : Finite ((Fin p.1 → R) ⧸ p.2) := Finite.of_surjective _ (Submodule.mkQ_surjective p.2)
    cohenLenstraLocalWeight R u ((Fin p.1 → R) ⧸ p.2))
    (fun p q ⟨e⟩ ↦ by
      have : Finite ((Fin p.1 → R) ⧸ p.2) :=
        Finite.of_surjective _ (Submodule.mkQ_surjective p.2)
      have : Finite ((Fin q.1 → R) ⧸ q.2) :=
        Finite.of_surjective _ (Submodule.mkQ_surjective q.2)
      exact cohenLenstraLocalWeight_congr R u e)

/-- Evaluating `cohenLenstraLocalWeightClass` on `modClass R A` recovers
`cohenLenstraLocalWeight R u A`. -/
@[simp, grind =]
theorem cohenLenstraLocalWeightClass_modClass (u : ℕ) (A : Type*) [AddCommGroup A] [Module R A]
    [Finite A] :
    cohenLenstraLocalWeightClass R u (modClass R A) = cohenLenstraLocalWeight R u A := by
  dsimp only [cohenLenstraLocalWeightClass, modClass]
  rw [Quotient.liftOn_mk]
  have : Finite ((Fin (Nat.card A) → R) ⧸ LinearMap.ker (modClassSurj R A)) :=
    Finite.of_equiv A (modClassQuotEquiv R A).toEquiv.symm
  exact cohenLenstraLocalWeight_congr R u (modClassQuotEquiv R A)

/-- Every `cohenLenstraLocalWeightClass` value is nonnegative. -/
theorem cohenLenstraLocalWeightClass_nonneg (u : ℕ) (c : FinModIsoClass R) :
    0 ≤ cohenLenstraLocalWeightClass R u c := by
  refine Quotient.inductionOn c fun p ↦ ?_
  have : Finite ((Fin p.1 → R) ⧸ p.2) := Finite.of_surjective _ (Submodule.mkQ_surjective p.2)
  exact cohenLenstraLocalWeight_nonneg R u ((Fin p.1 → R) ⧸ p.2)

/-- The local Cohen–Lenstra measure `μ_u` on `FinModIsoClass R`. -/
@[expose]
noncomputable def cohenLenstraLocalMeasure (u : ℕ) : MeasureTheory.Measure (FinModIsoClass R) :=
  MeasureTheory.Measure.sum fun c ↦
    ENNReal.ofReal (cohenLenstraLocalWeightClass R u c) • MeasureTheory.Measure.dirac c

/-- Mass assigned to a singleton `{c}` by `cohenLenstraLocalMeasure`. -/
@[simp]
theorem cohenLenstraLocalMeasure_apply_singleton (u : ℕ) (c : FinModIsoClass R) :
    cohenLenstraLocalMeasure R u {c} = ENNReal.ofReal (cohenLenstraLocalWeightClass R u c) := by
  rw [cohenLenstraLocalMeasure, MeasureTheory.Measure.sum_smul_dirac_singleton]

/-- Mass assigned to `{modClass R A}` by `cohenLenstraLocalMeasure`. -/
theorem cohenLenstraLocalMeasure_apply_modClass (u : ℕ) (A : Type*) [AddCommGroup A]
    [Module R A] [Finite A] :
    cohenLenstraLocalMeasure R u {modClass R A} = ENNReal.ofReal (cohenLenstraLocalWeight R u A) :=
  by rw [cohenLenstraLocalMeasure_apply_singleton, cohenLenstraLocalWeightClass_modClass]

end CohenLenstraLocal

/-! ### 6. Transposed unitriangular orbit action and corner-cokernel invariance -/

section UnitriangularOrbit

/-- Left-transposed, right-untransposed unitriangular action `(L, U) · M = Lᵀ * M * U`. -/
@[expose]
def unitriangularAction {R : Type*} [CommRing R] {a b : ℕ} (L : Matrix (Fin a) (Fin a) R)
    (U : Matrix (Fin b) (Fin b) R) (M : Matrix (Fin a) (Fin b) R) : Matrix (Fin a) (Fin b) R :=
  L.transpose * M * U

/-- Definitional unfolding of `unitriangularAction`. -/
theorem unitriangularAction_def {R : Type*} [CommRing R] {a b : ℕ} (L : Matrix (Fin a) (Fin a) R)
    (U : Matrix (Fin b) (Fin b) R) (M : Matrix (Fin a) (Fin b) R) :
    unitriangularAction L U M = L.transpose * M * U :=
  rfl

/-- Two `a × b` matrices lie in the same `Tᵀ \ Mat / T` orbit when `M₂ = Lᵀ * M₁ * U` for
upper-unitriangular matrices `L` and `U`. -/
@[expose]
def unitriangularOrbitRel (R : Type*) [CommRing R] (a b : ℕ) (M₁ M₂ : Matrix (Fin a) (Fin b) R) :
    Prop :=
  ∃ L U, L.IsUpperUnitriangular ∧ U.IsUpperUnitriangular ∧ M₂ = unitriangularAction L U M₁

/-- Setoid of `Tᵀ \ Mat / T` orbits on `Matrix (Fin a) (Fin b) R`. -/
@[expose]
def unitriangularOrbitSetoid (R : Type*) [CommRing R] (a b : ℕ) :
    Setoid (Matrix (Fin a) (Fin b) R) where
  r := unitriangularOrbitRel R a b
  iseqv :=
    { refl := fun M ↦ ⟨1, 1, Matrix.isUpperUnitriangular_one, Matrix.isUpperUnitriangular_one, by
        simp [unitriangularAction_def]⟩
      symm := by
        rintro M₁ M₂ ⟨L, U, hL, hU, rfl⟩
        refine ⟨L⁻¹, U⁻¹, hL.inv, hU.inv, ?_⟩
        have hLmul : L * L⁻¹ = 1 := Matrix.mul_nonsing_inv L hL.isUnit_det
        have hUmul : U * U⁻¹ = 1 := Matrix.mul_nonsing_inv U hU.isUnit_det
        have hLt : (L⁻¹).transpose * L.transpose = 1 := by
          rw [← Matrix.transpose_mul, hLmul, Matrix.transpose_one]
        rw [unitriangularAction_def, unitriangularAction_def]
        calc
          M₁ = (1 : Matrix (Fin a) (Fin a) R) * M₁ * (1 : Matrix (Fin b) (Fin b) R) := by simp
          _ = ((L⁻¹).transpose * L.transpose) * M₁ * (U * U⁻¹) := by rw [hLt, hUmul]
          _ = (L⁻¹).transpose * (L.transpose * M₁ * U) * U⁻¹ := by
            simp only [Matrix.mul_assoc]
      trans := by
        rintro M₁ M₂ M₃ ⟨L₁, U₁, hL₁, hU₁, rfl⟩ ⟨L₂, U₂, hL₂, hU₂, rfl⟩
        refine ⟨L₁ * L₂, U₁ * U₂, hL₁.mul hL₂, hU₁.mul hU₂, ?_⟩
        rw [unitriangularAction_def, unitriangularAction_def, unitriangularAction_def,
          Matrix.transpose_mul]
        simp only [Matrix.mul_assoc] }

/-- Orbit space `Tᵀ \ Mat_{a × b}(R) / T`. -/
@[expose]
def UnitriangularOrbit (R : Type*) [CommRing R] (a b : ℕ) : Type _ :=
  Quotient (unitriangularOrbitSetoid R a b)

instance instInhabitedUnitriangularOrbit (R : Type*) [CommRing R] (a b : ℕ) :
    Inhabited (UnitriangularOrbit R a b) :=
  ⟨Quotient.mk (unitriangularOrbitSetoid R a b) 0⟩

instance instFiniteUnitriangularOrbit (R : Type*) [CommRing R] [Finite R] (a b : ℕ) :
    Finite (UnitriangularOrbit R a b) :=
  Quotient.finite (unitriangularOrbitSetoid R a b)

instance instMeasurableSpaceUnitriangularOrbit (R : Type*) [CommRing R] (a b : ℕ) :
    MeasurableSpace (UnitriangularOrbit R a b) := ⊤

instance instMeasurableSingletonClassUnitriangularOrbit (R : Type*) [CommRing R] (a b : ℕ) :
    MeasurableSingletonClass (UnitriangularOrbit R a b) where
  measurableSet_singleton _ := trivial

/-- Quotient map sending a matrix `M : Matrix (Fin a) (Fin b) R` to its `Tᵀ \ Mat / T` orbit. -/
@[expose]
def unitriangularOrbitMap {R : Type*} [CommRing R] {a b : ℕ} (M : Matrix (Fin a) (Fin b) R) :
    UnitriangularOrbit R a b :=
  Quotient.mk (unitriangularOrbitSetoid R a b) M

/-- Equality of unitriangular orbits characterizes the `unitriangularOrbitRel` relation. -/
theorem unitriangularOrbitMap_eq_iff {R : Type*} [CommRing R] {a b : ℕ}
    {M₁ M₂ : Matrix (Fin a) (Fin b) R} :
    unitriangularOrbitMap M₁ = unitriangularOrbitMap M₂ ↔
      unitriangularOrbitRel R a b M₁ M₂ :=
  Quotient.eq (r := unitriangularOrbitSetoid R a b)

/-- Acting by `(L, U)` with upper-unitriangular `L, U` preserves the unitriangular orbit. -/
@[simp]
theorem unitriangularOrbitMap_action {R : Type*} [CommRing R] {a b : ℕ}
    {L : Matrix (Fin a) (Fin a) R} {U : Matrix (Fin b) (Fin b) R}
    (hL : L.IsUpperUnitriangular) (hU : U.IsUpperUnitriangular)
    (M : Matrix (Fin a) (Fin b) R) :
    unitriangularOrbitMap (unitriangularAction L U M) = unitriangularOrbitMap M :=
  (unitriangularOrbitMap_eq_iff.mpr ⟨L, U, hL, hU, rfl⟩).symm

private theorem mul_castLE_of_isUpperTriangular {R : Type*} [CommRing R] {a b i : ℕ} (hi : i ≤ a)
    {L : Matrix (Fin a) (Fin a) R} (hL : L.IsUpperTriangular) (M : Matrix (Fin a) (Fin b) R)
    (r : Fin i) (c : Fin b) :
    (L.transpose * M) (Fin.castLE hi r) c =
      ∑ r' : Fin i, L (Fin.castLE hi r') (Fin.castLE hi r) * M (Fin.castLE hi r') c := by
  rw [Matrix.mul_apply]
  have hvanish : ∀ k ∈ (Finset.univ : Finset (Fin a)),
      k ∉ Finset.univ.image (Fin.castLE hi) →
      L.transpose (Fin.castLE hi r) k * M k c = 0 := by
    intro k _ hk
    have hki : i ≤ k.1 := by
      by_contra hcon
      exact hk (Finset.mem_image.mpr ⟨⟨k.1, not_le.mp hcon⟩, Finset.mem_univ _, by ext; rfl⟩)
    have hlt : Fin.castLE hi r < k := Fin.lt_def.mpr (lt_of_lt_of_le r.2 hki)
    have hzero : L k (Fin.castLE hi r) = 0 := hL hlt
    change L k (Fin.castLE hi r) * M k c = 0
    rw [hzero, zero_mul]
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image (Fin.castLE hi))) hvanish,
    Finset.sum_image fun _ _ _ _ h ↦ Fin.castLE_injective hi h]
  rfl

private theorem mul_right_castLE_of_isUpperTriangular {R : Type*} [CommRing R] {a b j : ℕ}
    (hj : j ≤ b) (N : Matrix (Fin a) (Fin b) R) {U : Matrix (Fin b) (Fin b) R}
    (hU : U.IsUpperTriangular) (r : Fin a) (c : Fin j) :
    (N * U) r (Fin.castLE hj c) =
      ∑ c' : Fin j, N r (Fin.castLE hj c') * U (Fin.castLE hj c') (Fin.castLE hj c) := by
  rw [Matrix.mul_apply]
  have hvanish : ∀ k ∈ (Finset.univ : Finset (Fin b)),
      k ∉ Finset.univ.image (Fin.castLE hj) →
      N r k * U k (Fin.castLE hj c) = 0 := by
    intro k _ hk
    have hkj : j ≤ k.1 := by
      by_contra hcon
      exact hk (Finset.mem_image.mpr ⟨⟨k.1, not_le.mp hcon⟩, Finset.mem_univ _, by ext; rfl⟩)
    have hlt : Fin.castLE hj c < k := Fin.lt_def.mpr (lt_of_lt_of_le c.2 hkj)
    have hzero : U k (Fin.castLE hj c) = 0 := hU hlt
    change N r k * U k (Fin.castLE hj c) = 0
    rw [hzero, mul_zero]
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image (Fin.castLE hj))) hvanish,
    Finset.sum_image fun _ _ _ _ h ↦ Fin.castLE_injective hj h]

/-- Top-left corners intertwine with `unitriangularAction` via the corresponding leading principal
submatrices of `L` and `U`. -/
theorem cornerMatrix_unitriangularAction {R : Type*} [CommRing R] {a b i j : ℕ} (hi : i ≤ a)
    (hj : j ≤ b) {L : Matrix (Fin a) (Fin a) R} {U : Matrix (Fin b) (Fin b) R}
    (hL : L.IsUpperUnitriangular) (hU : U.IsUpperUnitriangular)
    (M : Matrix (Fin a) (Fin b) R) :
    cornerMatrix (unitriangularAction L U M) i j hi hj =
      (L.submatrix (Fin.castLE hi) (Fin.castLE hi)).transpose *
        cornerMatrix M i j hi hj *
        U.submatrix (Fin.castLE hj) (Fin.castLE hj) := by
  ext r c
  rw [cornerMatrix_apply, unitriangularAction_def,
    mul_right_castLE_of_isUpperTriangular hj (L.transpose * M) hU.isUpperTriangular]
  simp_rw [mul_castLE_of_isUpperTriangular hi hL.isUpperTriangular]
  rfl

/-- **Corner-cokernel invariance across unitriangular orbits**: if two matrices lie in the same
`Tᵀ \ Mat / T` orbit, every top-left `i × j` corner has the same cokernel isomorphism class. -/
theorem cornerMatrix_modClass_invariant_of_unitriangularOrbit {R : Type*} [CommRing R] [Finite R]
    {a b : ℕ} {M₁ M₂ : Matrix (Fin a) (Fin b) R}
    (h : unitriangularOrbitMap M₁ = unitriangularOrbitMap M₂) :
    ∀ (i : ℕ) (hi : i ≤ a) (j : ℕ) (hj : j ≤ b),
      modClass R (matrixCoker (cornerMatrix M₁ i j hi hj)) =
        modClass R (matrixCoker (cornerMatrix M₂ i j hi hj)) := by
  obtain ⟨L, U, hL, hU, rfl⟩ := unitriangularOrbitMap_eq_iff.mp h
  intro i hi j hj
  rw [cornerMatrix_unitriangularAction hi hj hL hU M₁]
  have hLi : (L.submatrix (Fin.castLE hi) (Fin.castLE hi)).IsUpperUnitriangular :=
    hL.submatrix fun _ _ hlt ↦ hlt
  have hUj : (U.submatrix (Fin.castLE hj) (Fin.castLE hj)).IsUpperUnitriangular :=
    hU.submatrix fun _ _ hlt ↦ hlt
  let P : Matrix.GeneralLinearGroup (Fin i) R :=
    Matrix.GeneralLinearGroup.mk'' (L.submatrix (Fin.castLE hi) (Fin.castLE hi)).transpose
      (by rw [Matrix.det_transpose]; exact hLi.isUnit_det)
  let Q : Matrix.GeneralLinearGroup (Fin j) R :=
    Matrix.GeneralLinearGroup.mk'' (U.submatrix (Fin.castLE hj) (Fin.castLE hj)) hUj.isUnit_det
  exact ((modClass_eq_iff R).mpr (matrixCoker_mul_equiv P Q (cornerMatrix M₁ i j hi hj))).symm

end UnitriangularOrbit

/-! ### 7. Non-concentration on additive subgroup cosets and character bounds -/

section NonConcentration

/-- A measure `ξ` on `R` is not supported on any coset of a proper additive subgroup of `R`. -/
@[expose]
def NotSupportedOnAddSubgroupCoset {R : Type*} [AddCommGroup R] [MeasurableSpace R]
    (ξ : MeasureTheory.Measure R) : Prop :=
  ∀ (H : AddSubgroup R), H ≠ ⊤ → ∀ c : R, ξ ((c + ·) '' (H : Set R)) < 1

/-- Definitional unfolding of `NotSupportedOnAddSubgroupCoset`. -/
theorem notSupportedOnAddSubgroupCoset_def {R : Type*} [AddCommGroup R] [MeasurableSpace R]
    (ξ : MeasureTheory.Measure R) :
    NotSupportedOnAddSubgroupCoset ξ ↔
      ∀ (H : AddSubgroup R), H ≠ ⊤ → ∀ c : R, ξ ((c + ·) '' (H : Set R)) < 1 :=
  Iff.rfl

/-- Non-concentration on proper additive subgroup cosets implies non-concentration on any proper
ideal coset. -/
theorem notSupportedOnAddSubgroupCoset_imp_ideal {R : Type*} [CommRing R] [MeasurableSpace R]
    {ξ : MeasureTheory.Measure R} (hξ : NotSupportedOnAddSubgroupCoset ξ)
    (I : Ideal R) (hI : I ≠ ⊤) (c : R) :
    ξ ((c + ·) '' (I : Set R)) < 1 := by
  have hH : I.toAddSubgroup ≠ ⊤ := fun htop ↦ hI <| by
    rw [Ideal.eq_top_iff_one]
    change (1 : R) ∈ I.toAddSubgroup
    rw [htop]
    trivial
  exact hξ I.toAddSubgroup hH c

/-- Non-concentration on proper additive subgroup cosets implies non-concentration on any proper
unital subring coset. -/
theorem notSupportedOnAddSubgroupCoset_imp_subring {R : Type*} [CommRing R] [MeasurableSpace R]
    {ξ : MeasureTheory.Measure R} (hξ : NotSupportedOnAddSubgroupCoset ξ)
    (S : Subring R) (hS : S ≠ ⊤) (c : R) :
    ξ ((c + ·) '' (S : Set R)) < 1 := by
  have hH : S.toAddSubgroup ≠ ⊤ := fun htop ↦ hS <| by
    ext x
    refine ⟨fun _ ↦ trivial, fun _ ↦ ?_⟩
    change x ∈ S.toAddSubgroup
    rw [htop]
    trivial
  exact hξ S.toAddSubgroup hH c

/-- Non-concentration on proper additive subgroup cosets implies non-concentration on any coset
of a unit-multiple of a proper unital subring. -/
theorem notSupportedOnAddSubgroupCoset_imp_unit_subring {R : Type*} [CommRing R]
    [MeasurableSpace R] {ξ : MeasureTheory.Measure R} (hξ : NotSupportedOnAddSubgroupCoset ξ)
    (S : Subring R) (hS : S ≠ ⊤) (u : Rˣ) (c : R) :
    ξ ((c + ·) '' (((u : R) * ·) '' (S : Set R))) < 1 := by
  let H : AddSubgroup R := S.toAddSubgroup.map (AddMonoidHom.mulLeft (u : R))
  have hH : H ≠ ⊤ := fun htop ↦ hS <| by
    ext x
    refine ⟨fun _ ↦ trivial, fun _ ↦ ?_⟩
    have hmem : (u : R) * x ∈ H := by
      rw [htop]
      trivial
    rcases hmem with ⟨y, hy, hyx⟩
    have hmul := congrArg ((↑u⁻¹ : R) * ·) hyx
    simp only [AddMonoidHom.coe_mulLeft, ← mul_assoc, Units.inv_mul, one_mul] at hmul
    exact hmul ▸ hy
  have himg : ((u : R) * ·) '' (S : Set R) = (H : Set R) := rfl
  rw [himg]
  exact hξ H hH c

/-- Non-concentration on proper additive subgroup cosets implies non-concentration on any proper
non-unital subring coset. -/
theorem notSupportedOnAddSubgroupCoset_imp_nonUnitalSubring {R : Type*} [CommRing R]
    [MeasurableSpace R] {ξ : MeasureTheory.Measure R} (hξ : NotSupportedOnAddSubgroupCoset ξ)
    (S : NonUnitalSubring R) (hS : S ≠ ⊤) (c : R) :
    ξ ((c + ·) '' (S : Set R)) < 1 := by
  have hH : S.toAddSubgroup ≠ ⊤ := fun htop ↦ hS <| by
    ext x
    refine ⟨fun _ ↦ trivial, fun _ ↦ ?_⟩
    change x ∈ S.toAddSubgroup
    rw [htop]
    trivial
  exact hξ S.toAddSubgroup hH c

/-- A measure `ξ` on `R` is not supported on any coset of a proper ideal or on any coset of a
unit-multiple of a proper unital subring of `R`. -/
@[expose]
def NotSupportedOnIdealOrUnitSubringCoset {R : Type*} [CommRing R] [MeasurableSpace R]
    (ξ : MeasureTheory.Measure R) : Prop :=
  (∀ (I : Ideal R), I ≠ ⊤ → ∀ c : R, ξ ((c + ·) '' (I : Set R)) < 1) ∧
  (∀ (S : Subring R), S ≠ ⊤ → ∀ (u : Rˣ) (c : R),
    ξ ((c + ·) '' (((u : R) * ·) '' (S : Set R))) < 1)

/-- Definitional unfolding of `NotSupportedOnIdealOrUnitSubringCoset`. -/
theorem notSupportedOnIdealOrUnitSubringCoset_def {R : Type*} [CommRing R] [MeasurableSpace R]
    (ξ : MeasureTheory.Measure R) :
    NotSupportedOnIdealOrUnitSubringCoset ξ ↔
      (∀ (I : Ideal R), I ≠ ⊤ → ∀ c : R, ξ ((c + ·) '' (I : Set R)) < 1) ∧
      (∀ (S : Subring R), S ≠ ⊤ → ∀ (u : Rˣ) (c : R),
        ξ ((c + ·) '' (((u : R) * ·) '' (S : Set R))) < 1) :=
  Iff.rfl

/-- Non-concentration on proper additive subgroup cosets implies
`NotSupportedOnIdealOrUnitSubringCoset`. -/
theorem notSupportedOnAddSubgroupCoset_imp_idealOrUnitSubring {R : Type*} [CommRing R]
    [MeasurableSpace R] {ξ : MeasureTheory.Measure R}
    (hξ : NotSupportedOnAddSubgroupCoset ξ) :
    NotSupportedOnIdealOrUnitSubringCoset ξ :=
  ⟨notSupportedOnAddSubgroupCoset_imp_ideal hξ,
    notSupportedOnAddSubgroupCoset_imp_unit_subring hξ⟩

/-- `NotSupportedOnIdealOrUnitSubringCoset` implies non-concentration on proper ideal cosets. -/
theorem notSupportedOnIdealOrUnitSubringCoset_imp_ideal {R : Type*} [CommRing R]
    [MeasurableSpace R] {ξ : MeasureTheory.Measure R}
    (hξ : NotSupportedOnIdealOrUnitSubringCoset ξ) (I : Ideal R) (hI : I ≠ ⊤) (c : R) :
    ξ ((c + ·) '' (I : Set R)) < 1 :=
  hξ.1 I hI c

/-- `NotSupportedOnIdealOrUnitSubringCoset` implies non-concentration on cosets of unit-multiples
of proper unital subrings. -/
theorem notSupportedOnIdealOrUnitSubringCoset_imp_unit_subring {R : Type*} [CommRing R]
    [MeasurableSpace R] {ξ : MeasureTheory.Measure R}
    (hξ : NotSupportedOnIdealOrUnitSubringCoset ξ) (S : Subring R) (hS : S ≠ ⊤) (u : Rˣ)
    (c : R) :
    ξ ((c + ·) '' (((u : R) * ·) '' (S : Set R))) < 1 :=
  hξ.2 S hS u c

/-- `NotSupportedOnIdealOrUnitSubringCoset` implies non-concentration on cosets of proper unital
subrings. -/
theorem notSupportedOnIdealOrUnitSubringCoset_imp_subring {R : Type*} [CommRing R]
    [MeasurableSpace R] {ξ : MeasureTheory.Measure R}
    (hξ : NotSupportedOnIdealOrUnitSubringCoset ξ) (S : Subring R) (hS : S ≠ ⊤) (c : R) :
    ξ ((c + ·) '' (S : Set R)) < 1 := by
  simpa using hξ.2 S hS 1 c

/-- Over a finite commutative local ring, `NotSupportedOnIdealOrUnitSubringCoset` also implies
non-concentration on cosets of unit-multiples of proper non-unital subrings. -/
theorem notSupportedOnIdealOrUnitSubringCoset_imp_unit_nonUnitalSubring {R : Type*} [CommRing R]
    [IsLocalRing R] [Finite R] [MeasurableSpace R] {ξ : MeasureTheory.Measure R}
    (hξ : NotSupportedOnIdealOrUnitSubringCoset ξ) (S : NonUnitalSubring R) (hS : S ≠ ⊤)
    (u : Rˣ) (c : R) :
    ξ ((c + ·) '' (((u : R) * ·) '' (S : Set R))) < 1 := by
  by_cases hunit : ∃ x ∈ S, IsUnit x
  · obtain ⟨x, hxS, hx_unit⟩ := hunit
    have hfin : ∃ a b : ℕ, a < b ∧ x ^ (a + 1) = x ^ (b + 1) := by
      have hnot_inj : ¬ Function.Injective (fun n : ℕ ↦ x ^ (n + 1)) :=
        not_injective_infinite_finite _
      rw [Function.Injective] at hnot_inj
      push Not at hnot_inj
      obtain ⟨a, b, heq, hab⟩ := hnot_inj
      rcases lt_or_gt_of_ne hab with h | h
      · exact ⟨a, b, h, heq⟩
      · exact ⟨b, a, h, heq.symm⟩
    obtain ⟨a, b, hab, heq⟩ := hfin
    have hpow : x ^ (b - a) = 1 := by
      have hmul : x ^ (a + 1) * x ^ (b - a) = x ^ (a + 1) * 1 := by
        rw [← pow_add, show a + 1 + (b - a) = b + 1 by omega, ← heq, mul_one]
      exact (hx_unit.pow (a + 1)).mul_left_cancel hmul
    have h1_mem : (1 : R) ∈ S := by
      have hk : 1 ≤ b - a := by omega
      have hpow_mem : ∀ k : ℕ, 1 ≤ k → x ^ k ∈ S := by
        intro k
        induction k with
        | zero => omega
        | succ k ih =>
          intro _
          rcases Nat.eq_zero_or_pos k with rfl | hk_pos
          · simpa using hxS
          · rw [pow_succ]
            exact S.mul_mem (ih hk_pos) hxS
      exact hpow ▸ hpow_mem (b - a) hk
    let S' : Subring R :=
      { carrier := S
        mul_mem' := S.mul_mem
        one_mem' := h1_mem
        add_mem' := S.add_mem
        zero_mem' := S.zero_mem
        neg_mem' := S.neg_mem }
    have hS' : S' ≠ ⊤ := fun htop ↦ hS <| by
      ext y
      refine ⟨fun _ ↦ trivial, fun _ ↦ ?_⟩
      change y ∈ S'
      rw [htop]
      trivial
    exact hξ.2 S' hS' u c
  · push Not at hunit
    have hsub : (c + ·) '' (((u : R) * ·) '' (S : Set R)) ⊆
        (c + ·) '' ((IsLocalRing.maximalIdeal R : Ideal R) : Set R) := by
      rintro _ ⟨_, ⟨x, hxS, rfl⟩, rfl⟩
      refine ⟨(u : R) * x, ?_, rfl⟩
      have hx_nonunit : x ∈ IsLocalRing.maximalIdeal R :=
        (IsLocalRing.mem_maximalIdeal x).mpr (hunit x hxS)
      exact (IsLocalRing.maximalIdeal R).mul_mem_left (u : R) hx_nonunit
    exact (MeasureTheory.measure_mono hsub).trans_lt
      (hξ.1 (IsLocalRing.maximalIdeal R) (IsLocalRing.maximalIdeal.isMaximal R).ne_top c)

/-- Over a finite commutative local ring, `NotSupportedOnIdealOrUnitSubringCoset` implies
non-concentration on cosets of proper non-unital subrings. -/
theorem notSupportedOnIdealOrUnitSubringCoset_imp_nonUnitalSubring {R : Type*} [CommRing R]
    [IsLocalRing R] [Finite R] [MeasurableSpace R] {ξ : MeasureTheory.Measure R}
    (hξ : NotSupportedOnIdealOrUnitSubringCoset ξ) (S : NonUnitalSubring R) (hS : S ≠ ⊤)
    (c : R) :
    ξ ((c + ·) '' (S : Set R)) < 1 := by
  simpa using notSupportedOnIdealOrUnitSubringCoset_imp_unit_nonUnitalSubring hξ S hS 1 c

private theorem norm_integral_addChar_lt_one {R : Type*} [AddCommGroup R] [Finite R]
    [MeasurableSpace R] [MeasurableSingletonClass R] {ξ : MeasureTheory.Measure R}
    [MeasureTheory.IsProbabilityMeasure ξ] (hξ : NotSupportedOnAddSubgroupCoset ξ)
    {χ : AddChar R ℂ} (hχ : χ ≠ 1) :
    ‖∫ x, χ x ∂ξ‖ < 1 := by
  have hint : MeasureTheory.Integrable χ ξ := MeasureTheory.Integrable.of_finite
  have hle : ‖∫ x, χ x ∂ξ‖ ≤ 1 := by
    calc
      ‖∫ x, χ x ∂ξ‖ ≤ ∫ x, ‖χ x‖ ∂ξ := MeasureTheory.norm_integral_le_integral_norm χ
      _ = ∫ _ : R, (1 : ℝ) ∂ξ := by simp
      _ = 1 := by simp
  by_contra hlt
  have hnorm : ‖∫ x, χ x ∂ξ‖ = 1 := le_antisymm hle (not_lt.mp hlt)
  set z : ℂ := ∫ x, χ x ∂ξ
  let zbar : ℂ := starRingEnd ℂ z
  let g : R → ℝ := fun x ↦ 1 - (zbar * χ x).re
  have hzbar_norm : ‖zbar‖ = 1 := by simp [zbar, hnorm]
  have hg_nonneg : ∀ x, 0 ≤ g x := fun x ↦ by
    have hre : (zbar * χ x).re ≤ ‖zbar * χ x‖ := Complex.re_le_norm _
    have hn : ‖zbar * χ x‖ = 1 := by rw [norm_mul, hzbar_norm, AddChar.norm_apply, one_mul]
    dsimp only [g]
    linarith
  have hg_int : MeasureTheory.Integrable g ξ :=
    (MeasureTheory.integrable_const (1 : ℝ)).sub (hint.const_mul zbar).re
  have hg_integral : ∫ x, g x ∂ξ = 0 := by
    have hre_int : ∫ x, (zbar * χ x).re ∂ξ = (zbar * z).re := by
      calc
        ∫ x, (zbar * χ x).re ∂ξ = RCLike.re (∫ x, zbar * χ x ∂ξ) :=
          integral_re (hint.const_mul zbar)
        _ = (zbar * z).re := by
          rw [MeasureTheory.integral_const_mul]
          rfl
    calc
      ∫ x, g x ∂ξ = ∫ _ : R, (1 : ℝ) ∂ξ - ∫ x, (zbar * χ x).re ∂ξ :=
        MeasureTheory.integral_sub (MeasureTheory.integrable_const _) (hint.const_mul zbar).re
      _ = 1 - (zbar * z).re := by
        rw [MeasureTheory.integral_const, MeasureTheory.probReal_univ, smul_eq_mul, one_mul,
          hre_int]
      _ = 0 := by
        have hmul : zbar * z = ((‖z‖ : ℂ) ^ 2) := RCLike.conj_mul z
        rw [hmul, hnorm]
        simp
  have hae : ∀ᵐ x ∂ξ, g x = 0 :=
    (MeasureTheory.integral_eq_zero_iff_of_nonneg hg_nonneg hg_int).mp hg_integral
  have hae_eq : ∀ᵐ x ∂ξ, χ x = z := by
    filter_upwards [hae] with x hx
    have hre1 : (zbar * χ x).re = 1 := by
      dsimp only [g] at hx
      linarith
    have hn1 : ‖zbar * χ x‖ = 1 := by rw [norm_mul, hzbar_norm, AddChar.norm_apply, one_mul]
    have him0 : (zbar * χ x).im = 0 :=
      Complex.abs_re_eq_norm.mp (by rw [hre1, abs_one, hn1])
    have hw1 : zbar * χ x = 1 := Complex.ext hre1 him0
    have hz_mul : z * zbar = 1 := by
      have hconj : z * zbar = ((‖z‖ : ℂ) ^ 2) := RCLike.mul_conj z
      rw [hconj, hnorm]
      simp
    calc
      χ x = (z * zbar) * χ x := by rw [hz_mul, one_mul]
      _ = z * (zbar * χ x) := mul_assoc _ _ _
      _ = z := by rw [hw1, mul_one]
  let S : Set R := {x | χ x = z}
  have hSc : ξ Sᶜ = 0 := MeasureTheory.ae_iff.mp hae_eq
  have hS1 : ξ S = 1 := by
    refine le_antisymm ?_ ?_
    · exact (MeasureTheory.measure_mono (Set.subset_univ S)).trans_eq
        MeasureTheory.measure_univ
    · calc
        1 = ξ Set.univ := MeasureTheory.measure_univ.symm
        _ = ξ (S ∪ Sᶜ) := by rw [Set.union_compl_self]
        _ ≤ ξ S + ξ Sᶜ := MeasureTheory.measure_union_le S Sᶜ
        _ = ξ S := by rw [hSc, add_zero]
  have hSne : S.Nonempty := by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty.mp hempty, MeasureTheory.measure_empty] at hS1
    exact zero_ne_one hS1
  obtain ⟨c, hc⟩ := hSne
  let H : AddSubgroup R :=
    { carrier := {x | χ x = 1}
      zero_mem' := χ.map_zero_eq_one
      add_mem' := fun hx hy ↦ by
        change χ (_ + _) = 1
        rw [χ.map_add_eq_mul, hx, hy, mul_one]
      neg_mem' := fun hx ↦ by
        change χ (-_) = 1
        rw [χ.map_neg_eq_inv, hx, inv_one] }
  have hH : H ≠ ⊤ := by
    obtain ⟨y, hy⟩ := AddChar.ne_one_iff.mp hχ
    intro htop
    have hyH : y ∈ H := htop ▸ trivial
    exact hy hyH
  have hSet : (c + ·) '' (H : Set R) = S := by
    ext x
    constructor
    · rintro ⟨h, hh, rfl⟩
      change χ (c + h) = z
      rw [χ.map_add_eq_mul, hc, show χ h = 1 from hh, mul_one]
    · intro hx
      refine ⟨x - c, ?_, add_sub_cancel c x⟩
      change χ (x - c) = 1
      rw [χ.map_sub_eq_div, hx, hc, div_self]
      intro hz0
      rw [hz0, norm_zero] at hnorm
      exact zero_ne_one hnorm
  have hcontr := hξ H hH c
  rw [hSet, hS1] at hcontr
  exact lt_irrefl _ hcontr

/-- **Uniform spectral contraction**: if a probability measure `ξ` on a finite additive abelian
group `R` is not supported on any proper additive subgroup coset, there exists `δ ∈ (0, 1)` such
that `‖∫ x, χ x ∂ξ‖ ≤ 1 - δ` for every nontrivial additive character `χ : AddChar R ℂ`. -/
theorem exists_character_bound_of_notSupportedOnAddSubgroupCoset {R : Type*} [AddCommGroup R]
    [Finite R] [MeasurableSpace R] [MeasurableSingletonClass R] {ξ : MeasureTheory.Measure R}
    [MeasureTheory.IsProbabilityMeasure ξ] (hξ : NotSupportedOnAddSubgroupCoset ξ) :
    ∃ δ ∈ Set.Ioo (0 : ℝ) 1, ∀ (χ : AddChar R ℂ), χ ≠ 1 → ‖∫ x, χ x ∂ξ‖ ≤ 1 - δ := by
  classical
  let S : Finset (AddChar R ℂ) := Finset.univ.filter (· ≠ 1)
  by_cases hS : S.Nonempty
  · let M : ℝ := S.sup' hS (fun χ ↦ ‖∫ x, χ x ∂ξ‖)
    have hM_nonneg : 0 ≤ M := by
      obtain ⟨χ₀, hχ₀⟩ := hS
      exact le_trans (norm_nonneg _) (Finset.le_sup' (fun χ ↦ ‖∫ x, χ x ∂ξ‖) hχ₀)
    have hM_lt : M < 1 := by
      rw [Finset.sup'_lt_iff]
      intro χ hχ
      exact norm_integral_addChar_lt_one hξ (Finset.mem_filter.mp hχ).2
    refine ⟨(1 - M) / 2, ⟨by linarith, by linarith⟩, fun χ hχ ↦ ?_⟩
    have hmem : χ ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ χ, hχ⟩
    have hleM : ‖∫ x, χ x ∂ξ‖ ≤ M := Finset.le_sup' (fun χ ↦ ‖∫ x, χ x ∂ξ‖) hmem
    linarith
  · refine ⟨1 / 2, ⟨by norm_num, by norm_num⟩, fun χ hχ ↦ ?_⟩
    exfalso
    exact hS ⟨χ, Finset.mem_filter.mpr ⟨Finset.mem_univ χ, hχ⟩⟩

/-- Uniform real-measure bound on proper additive subgroup cosets: if `ξ` is a probability measure
satisfying `NotSupportedOnAddSubgroupCoset ξ` on a finite group `R`, there exists `η ∈ (0, 1)`
such that `ξ.real ((c + ·) '' H) ≤ 1 - η` for all proper `H : AddSubgroup R` and all `c : R`. -/
theorem exists_coset_bound_of_notSupportedOnAddSubgroupCoset {R : Type*} [AddCommGroup R]
    [Finite R] [MeasurableSpace R] {ξ : MeasureTheory.Measure R}
    (hξ : NotSupportedOnAddSubgroupCoset ξ) :
    ∃ η ∈ Set.Ioo (0 : ℝ) 1,
      ∀ (H : AddSubgroup R), H ≠ ⊤ → ∀ c : R, ξ.real ((c + ·) '' (H : Set R)) ≤ 1 - η := by
  classical
  have : Finite (AddSubgroup R) :=
    Finite.of_injective (SetLike.coe : AddSubgroup R → Set R) SetLike.coe_injective
  let : Fintype (AddSubgroup R) := Fintype.ofFinite _
  let : Fintype R := Fintype.ofFinite _
  let T : Finset (AddSubgroup R × R) := Finset.univ.filter (fun p ↦ p.1 ≠ ⊤)
  by_cases hT : T.Nonempty
  · let M : ℝ := T.sup' hT (fun p ↦ ξ.real ((p.2 + ·) '' (p.1 : Set R)))
    have hM_nonneg : 0 ≤ M := by
      obtain ⟨p₀, hp₀⟩ := hT
      exact le_trans MeasureTheory.measureReal_nonneg
        (Finset.le_sup' (fun p : AddSubgroup R × R ↦ ξ.real ((p.2 + ·) '' (p.1 : Set R))) hp₀)
    have hM_lt : M < 1 := by
      rw [Finset.sup'_lt_iff]
      intro p hp
      have hlt : ξ ((p.2 + ·) '' (p.1 : Set R)) < 1 :=
        hξ p.1 (Finset.mem_filter.mp hp).2 p.2
      rw [MeasureTheory.measureReal_def]
      simpa using ENNReal.toReal_strict_mono ENNReal.one_ne_top hlt
    refine ⟨(1 - M) / 2, ⟨by linarith, by linarith⟩, fun H hH c ↦ ?_⟩
    have hmem : (H, c) ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hH⟩
    have hleM : ξ.real ((c + ·) '' (H : Set R)) ≤ M :=
      Finset.le_sup' (fun p : AddSubgroup R × R ↦ ξ.real ((p.2 + ·) '' (p.1 : Set R))) hmem
    linarith
  · refine ⟨1 / 2, ⟨by norm_num, by norm_num⟩, fun H hH _ ↦ ?_⟩
    exfalso
    exact hT ⟨(H, 0), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hH⟩⟩

end NonConcentration

end Papers.arxiv_2609_10894
