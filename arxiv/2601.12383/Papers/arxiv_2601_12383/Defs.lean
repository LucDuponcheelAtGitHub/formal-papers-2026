module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ahmad Mousavi, Morteza Kimiaei, Saman
   Babaie-Kafaki, Vyacheslav Kungurtsev, "An efficient penalty decomposition algorithm for
   minimization over sparse symmetric sets", arXiv:2601.12383v1, https://arxiv.org/abs/2601.12383v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.HybridSystem.BasicCondition
public import PaperLib.Optimization.SparseSphere.Basic
public import PaperLib.Optimization.TrustRegion.ProjectedGradient
public import PaperLib.Optimization.VariationalAnalysis.HilbertClarke
public import PaperLib.Optimization.VariationalAnalysis.NormalConeCalculus
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.Order.LocalExtr

/-!
# Definitions, Stationarity Concepts, Assumptions, and PD-QN Algorithm (arXiv:2601.12383v1)

Core definitions, symmetric constraint structures, variational optimality conditions, penalty
decomposition quadratic subproblem model, regularity assumptions, and the `PD-QN` algorithm trace
predicates for `arXiv:2601.12383v1`.

## Main declarations

- Sparsity and support: `supportSet`, `offSupportSet`, `cardinalitySet`, `supportSubspace`,
  `IsSuperSupport`, `coordEmbed`, `coordRestrict`, `restrictSet`, `restrictGrad` (reusing
  `EuclideanSpace.l0Norm` from `PaperLib.Optimization.SparseSphere.Basic`).
- Symmetries: `permuteVec`, `signFlipVec`, `absVec`, `IsSortingPerm`, `permSegment`,
  `IsType1Symmetric`, `IsNonnegSet`, `IsType2Symmetric`, `symTransform`.
- Stationarity concepts: `IsConvexStationary`, `IsBasicFeasible`, `IsLStationary`,
  `IsLuZhangStationary`, `IsCCAMStationary`, `IsCCMStationary`, `IsCCSStationary`,
  `HasConeContinuityProperty` (reusing `Dynamics.IsOuterSemicontinuousOn`).
- `PD-QN` algorithm and assumptions: `pdqnModel`, `gradXpdqnModel`, `AssumptionHessian`,
  `barTheta`, `barKappa`, `tildeTheta`, `AssumptionGradGrowth`, `AssumptionPenalty`,
  `IsPDQNInnerStep`, `IsPDQNInnerSeq`, `IsPDQNExecution`.

## Source correspondence

Formalizes Section 2 (`PDQN.tex` lines 413-784), Section 3 (`PDQN.tex` lines 793-1036), and
Section 4.1 (`PDQN.tex` lines 1109-1233) of `arXiv:2601.12383v1`. Statement discrepancies and
counterexamples are formalized in `CounterexamplesLocalAndUnbounded.lean` and
`CounterexamplesOuterConvergence.lean`.
-/

public section

open Filter Set
open scoped Topology InnerProductSpace

namespace Papers.arxiv_2601_12383

/-! ### Sparsity, Support Sets, and Coordinate Restrictions -/

section SparsitySupport

variable {n : ℕ}

/-- The active support `I₁(x) = {i | x i ≠ 0}` of `x`. -/
noncomputable def supportSet (x : EuclideanSpace ℝ (Fin n)) : Finset (Fin n) :=
  @Finset.filter (Fin n) (fun i ↦ x i ≠ 0) (fun _ ↦ Classical.propDecidable _) Finset.univ

/-- Definitional unfolding of `supportSet`. -/
theorem supportSet_def (x : EuclideanSpace ℝ (Fin n)) :
    supportSet x =
      @Finset.filter (Fin n) (fun i ↦ x i ≠ 0) (fun _ ↦ Classical.propDecidable _) Finset.univ := by
  rfl

/-- Membership characterization for `supportSet`. -/
@[simp, grind =]
theorem mem_supportSet_iff {x : EuclideanSpace ℝ (Fin n)} {i : Fin n} :
    i ∈ supportSet x ↔ x i ≠ 0 := by
  classical
  rw [supportSet_def]
  simp

/-- The cardinality of `supportSet x` equals `EuclideanSpace.l0Norm x`. -/
@[simp]
theorem card_supportSet_eq_l0Norm (x : EuclideanSpace ℝ (Fin n)) :
    (supportSet x).card = EuclideanSpace.l0Norm x := by
  classical
  rw [supportSet_def, EuclideanSpace.l0Norm_def]
  congr 1; ext i; simp

/-- The off-support `I₀(x) = {i | x i = 0}` of `x`. -/
noncomputable def offSupportSet (x : EuclideanSpace ℝ (Fin n)) : Finset (Fin n) :=
  @Finset.filter (Fin n) (fun i ↦ x i = 0) (fun _ ↦ Classical.propDecidable _) Finset.univ

/-- Definitional unfolding of `offSupportSet`. -/
theorem offSupportSet_def (x : EuclideanSpace ℝ (Fin n)) :
    offSupportSet x =
      @Finset.filter (Fin n) (fun i ↦ x i = 0) (fun _ ↦ Classical.propDecidable _) Finset.univ := by
  rfl

/-- Membership characterization for `offSupportSet`. -/
@[simp, grind =]
theorem mem_offSupportSet_iff {x : EuclideanSpace ℝ (Fin n)} {i : Fin n} :
    i ∈ offSupportSet x ↔ x i = 0 := by
  classical
  rw [offSupportSet_def]
  simp

/-- At zero, `supportSet` is empty. -/
@[simp]
theorem supportSet_zero : supportSet (0 : EuclideanSpace ℝ (Fin n)) = ∅ := by
  ext i; simp

/-- The cardinality-constrained sparsity set `C_s = {x ∈ ℝ^n | ‖x‖_0 ≤ s}`. -/
def cardinalitySet (n s : ℕ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | EuclideanSpace.l0Norm x ≤ s}

/-- Definitional unfolding of `cardinalitySet`. -/
theorem cardinalitySet_def (n s : ℕ) :
    cardinalitySet n s = {x : EuclideanSpace ℝ (Fin n) | EuclideanSpace.l0Norm x ≤ s} := by
  rfl

/-- Membership characterization for `cardinalitySet`. -/
@[simp, grind =]
theorem mem_cardinalitySet_iff {s : ℕ} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ cardinalitySet n s ↔ EuclideanSpace.l0Norm x ≤ s :=
  Iff.rfl

/-- Zero belongs to `cardinalitySet n s`. -/
theorem zero_mem_cardinalitySet (n s : ℕ) :
    (0 : EuclideanSpace ℝ (Fin n)) ∈ cardinalitySet n s := by
  simp [cardinalitySet_def]

/-- Linear subspace `S_L = {v ∈ ℝ^n | ∀ i ∉ L, v i = 0}` supported on `L`. -/
def supportSubspace (L : Finset (Fin n)) : Submodule ℝ (EuclideanSpace ℝ (Fin n)) where
  carrier := {v | ∀ i, i ∉ L → v i = 0}
  zero_mem' _ _ := rfl
  add_mem' ha hb i hi := by simp [ha i hi, hb i hi]
  smul_mem' c _ ha i hi := by simp [ha i hi]

/-- Definitional unfolding of `supportSubspace`. -/
theorem supportSubspace_def (L : Finset (Fin n)) :
    (supportSubspace L : Set (EuclideanSpace ℝ (Fin n))) = {v | ∀ i, i ∉ L → v i = 0} := by
  rfl

/-- Membership characterization for `supportSubspace`. -/
@[simp, grind =]
theorem mem_supportSubspace_iff {L : Finset (Fin n)} {v : EuclideanSpace ℝ (Fin n)} :
    v ∈ supportSubspace L ↔ ∀ i, i ∉ L → v i = 0 :=
  Iff.rfl

/-- Equivalence `supportSet v ⊆ L ↔ v ∈ supportSubspace L`. -/
theorem supportSet_subset_iff_mem_supportSubspace {L : Finset (Fin n)}
    {v : EuclideanSpace ℝ (Fin n)} :
    supportSet v ⊆ L ↔ v ∈ supportSubspace L := by
  refine ⟨fun h i hi ↦ ?_, fun h i hi ↦ ?_⟩
  · by_contra hne
    exact hi (h (mem_supportSet_iff.2 hne))
  · rw [mem_supportSet_iff] at hi
    by_contra hni
    exact hi (h i hni)

/-- A super support of `y` at level `s`: `I₁(y) ⊆ L` and `|L| = s`. -/
def IsSuperSupport (s : ℕ) (y : EuclideanSpace ℝ (Fin n)) (L : Finset (Fin n)) : Prop :=
  supportSet y ⊆ L ∧ L.card = s

/-- Definitional unfolding of `IsSuperSupport`. -/
theorem isSuperSupport_def (s : ℕ) (y : EuclideanSpace ℝ (Fin n)) (L : Finset (Fin n)) :
    IsSuperSupport s y L ↔ supportSet y ⊆ L ∧ L.card = s :=
  Iff.rfl

/-- Isometric coordinate embedding `U_L : ℝ^{|L|} → ℝ^n` padding off-support entries with `0`. -/
noncomputable def coordEmbed (L : Finset (Fin n)) :
    EuclideanSpace ℝ {i : Fin n // i ∈ L} →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) where
  toFun w := WithLp.toLp 2 (fun i : Fin n ↦ if h : i ∈ L then w ⟨i, h⟩ else 0)
  map_add' u v := by
    ext i
    by_cases h : i ∈ L <;> simp [h]
  map_smul' c u := by
    ext i
    by_cases h : i ∈ L <;> simp [h]
  norm_map' u := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    congr 1
    have hsplit :
        (∑ i : Fin n,
          ‖(WithLp.toLp 2 (fun i : Fin n ↦ if h : i ∈ L then u ⟨i, h⟩ else 0) :
            EuclideanSpace ℝ (Fin n)) i‖ ^ 2) =
          ∑ i ∈ Finset.univ.filter (· ∈ L), ‖if h : i ∈ L then u ⟨i, h⟩ else 0‖ ^ 2 +
            ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i ∉ L),
              ‖if h : i ∈ L then u ⟨i, h⟩ else 0‖ ^ 2 := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin n ↦ i ∈ L)]
    have hzero :
        ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i ∉ L),
            ‖if h : i ∈ L then u ⟨i, h⟩ else 0‖ ^ 2 = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by
        have hni : i ∉ L := (Finset.mem_filter.1 hi).2
        simp [hni]
    have hsub :
        ∑ i ∈ Finset.univ.filter (· ∈ L), ‖if h : i ∈ L then u ⟨i, h⟩ else 0‖ ^ 2 =
          ∑ j : {i : Fin n // i ∈ L}, ‖u j‖ ^ 2 := by
      have hflt : Finset.univ.filter (fun i : Fin n ↦ i ∈ L) = L := by ext i; simp
      rw [hflt, ← Finset.sum_coe_sort L]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp [j.2]
    exact hsplit.trans (by rw [hzero, add_zero, hsub])

/-- Coordinate evaluation of `coordEmbed L w`. -/
@[simp]
theorem coordEmbed_apply (L : Finset (Fin n)) (w : EuclideanSpace ℝ {i : Fin n // i ∈ L})
    (i : Fin n) :
    coordEmbed L w i = dite (i ∈ L) (fun h ↦ w ⟨i, h⟩) (fun _ ↦ 0) := by
  rfl

/-- Coordinate restriction `U_L^T : ℝ^n → ℝ^{|L|}`. -/
noncomputable def coordRestrict (L : Finset (Fin n)) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ {i : Fin n // i ∈ L} :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ WithLp.toLp 2 (fun j : {i : Fin n // i ∈ L} ↦ x j.1)
      map_add' := fun _ _ ↦ by ext _; rfl
      map_smul' := fun _ _ ↦ by ext _; rfl }

/-- Coordinate evaluation of `coordRestrict L x`. -/
@[simp]
theorem coordRestrict_apply (L : Finset (Fin n)) (x : EuclideanSpace ℝ (Fin n))
    (j : {i : Fin n // i ∈ L}) :
    coordRestrict L x j = x j.1 := by
  rfl

/-- Left-inverse identity `coordRestrict L (coordEmbed L w) = w`. -/
@[simp]
theorem coordRestrict_coordEmbed (L : Finset (Fin n))
    (w : EuclideanSpace ℝ {i : Fin n // i ∈ L}) :
    coordRestrict L (coordEmbed L w) = w := by
  ext j
  rw [coordRestrict_apply, coordEmbed_apply, dite_eq_left j.2]

/-- If `supportSet x ⊆ L`, then `coordEmbed L (coordRestrict L x) = x`. -/
theorem coordEmbed_coordRestrict_of_subset {L : Finset (Fin n)} {x : EuclideanSpace ℝ (Fin n)}
    (hx : supportSet x ⊆ L) :
    coordEmbed L (coordRestrict L x) = x := by
  ext i
  rw [coordEmbed_apply]
  split_ifs with h
  · exact coordRestrict_apply L x ⟨i, h⟩
  · exact ((supportSet_subset_iff_mem_supportSubspace.1 hx) i h).symm

/-- Adjoint identity `⟪coordRestrict L u, w⟫ = ⟪u, coordEmbed L w⟫`. -/
theorem inner_coordRestrict_eq_inner_coordEmbed (L : Finset (Fin n))
    (u : EuclideanSpace ℝ (Fin n)) (w : EuclideanSpace ℝ {i : Fin n // i ∈ L}) :
    ⟪coordRestrict L u, w⟫_ℝ = ⟪u, coordEmbed L w⟫_ℝ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  have hl :
      (∑ x : {i : Fin n // i ∈ L}, w x * coordRestrict L u x) =
        ∑ i ∈ L, (if h : i ∈ L then w ⟨i, h⟩ else 0) * u i := by
    rw [← Finset.sum_coe_sort L]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [coordRestrict_apply, j.2]
  have hr :
      (∑ i : Fin n, coordEmbed L w i * u i) =
        ∑ i ∈ L, (if h : i ∈ L then w ⟨i, h⟩ else 0) * u i := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin n ↦ i ∈ L)]
    have hzero :
        ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i ∉ L), coordEmbed L w i * u i = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by
        have hni : i ∉ L := (Finset.mem_filter.1 hi).2
        rw [coordEmbed_apply, dite_eq_right hni, zero_mul]
    rw [hzero, add_zero]
    have hflt : Finset.univ.filter (fun i : Fin n ↦ i ∈ L) = L := by ext i; simp
    rw [hflt]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [coordEmbed_apply, dite_eq_left hi]
  exact hl.trans hr.symm

/-- Restriction `C_L = {w ∈ ℝ^{|L|} | U_L w ∈ C}` of a set `C ⊆ ℝ^n` to `L`. -/
noncomputable def restrictSet (C : Set (EuclideanSpace ℝ (Fin n))) (L : Finset (Fin n)) :
    Set (EuclideanSpace ℝ {i : Fin n // i ∈ L}) :=
  {w | coordEmbed L w ∈ C}

/-- Definitional unfolding of `restrictSet`. -/
theorem restrictSet_def (C : Set (EuclideanSpace ℝ (Fin n))) (L : Finset (Fin n)) :
    restrictSet C L = {w | coordEmbed L w ∈ C} := by
  rfl

/-- Membership characterization for `restrictSet`. -/
@[simp, grind =]
theorem mem_restrictSet_iff {C : Set (EuclideanSpace ℝ (Fin n))} {L : Finset (Fin n)}
    {w : EuclideanSpace ℝ {i : Fin n // i ∈ L}} :
    w ∈ restrictSet C L ↔ coordEmbed L w ∈ C :=
  Iff.rfl

/-- Restricted gradient `g_L(x) = U_L^T g(x)`. -/
noncomputable def restrictGrad (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (L : Finset (Fin n)) (x : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ {i : Fin n // i ∈ L} :=
  coordRestrict L (g x)

/-- Definitional unfolding of `restrictGrad`. -/
theorem restrictGrad_def (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (L : Finset (Fin n)) (x : EuclideanSpace ℝ (Fin n)) :
    restrictGrad g L x = coordRestrict L (g x) := by
  rfl

/-- Coordinate evaluation of `restrictGrad`. -/
@[simp]
theorem restrictGrad_apply (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (L : Finset (Fin n)) (x : EuclideanSpace ℝ (Fin n)) (j : {i : Fin n // i ∈ L}) :
    restrictGrad g L x j = g x j.1 := by
  rfl

end SparsitySupport

/-! ### Permutations, Sorting, and Symmetric Sets -/

section SymmetricSets

variable {n : ℕ}

/-- Permuted vector `(x^π)_i = x_{π(i)}`. -/
@[expose] def permuteVec (π : Equiv.Perm (Fin n)) (x : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun i ↦ x (π i))

/-- Coordinate evaluation of `permuteVec`. -/
@[simp]
theorem permuteVec_apply (π : Equiv.Perm (Fin n)) (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    permuteVec π x i = x (π i) :=
  rfl

/-- Sign-flipped vector `(x ∘ σ)_i = x_i * σ_i`. -/
def signFlipVec (σ : Fin n → ℝ) (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun i ↦ x i * σ i)

/-- Coordinate evaluation of `signFlipVec`. -/
@[simp]
theorem signFlipVec_apply (σ : Fin n → ℝ) (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    signFlipVec σ x i = x i * σ i := by
  rfl

/-- Componentwise absolute value vector `|x|_i = |x_i|`. -/
def absVec (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun i ↦ |x i|)

/-- Coordinate evaluation of `absVec`. -/
@[simp]
theorem absVec_apply (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    absVec x i = |x i| := by
  rfl

/-- A sorting permutation `π ∈ \tilde{S}(x)` rearranges `x` in nonincreasing order. -/
def IsSortingPerm (x : EuclideanSpace ℝ (Fin n)) (π : Equiv.Perm (Fin n)) : Prop :=
  Antitone fun i : Fin n ↦ x (π i)

/-- Definitional unfolding of `IsSortingPerm`. -/
theorem isSortingPerm_def (x : EuclideanSpace ℝ (Fin n)) (π : Equiv.Perm (Fin n)) :
    IsSortingPerm x π ↔ Antitone fun i : Fin n ↦ x (π i) :=
  Iff.rfl

/-- The index block `S^π_{[j₁, j₂]}` with 1-based indices `1 ≤ j₁ ≤ j₂ ≤ n`. -/
noncomputable def permSegment (π : Equiv.Perm (Fin n)) (j1 j2 : ℕ) : Finset (Fin n) :=
  if 0 < j1 ∧ j1 ≤ j2 ∧ j2 ≤ n then
    Finset.image π (Finset.univ.filter fun k : Fin n ↦ j1 ≤ k.1 + 1 ∧ k.1 + 1 ≤ j2)
  else
    ∅

/-- Definitional unfolding of `permSegment`. -/
theorem permSegment_def (π : Equiv.Perm (Fin n)) (j1 j2 : ℕ) :
    permSegment π j1 j2 =
      if 0 < j1 ∧ j1 ≤ j2 ∧ j2 ≤ n then
        Finset.image π (Finset.univ.filter fun k : Fin n ↦ j1 ≤ k.1 + 1 ∧ k.1 + 1 ≤ j2)
      else
        ∅ := by
  rfl

/-- A set `C ⊆ ℝ^n` is type-1 symmetric: closed, convex, and permutation-invariant. -/
@[expose] def IsType1Symmetric (C : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  IsClosed C ∧ Convex ℝ C ∧
    ∀ (x : EuclideanSpace ℝ (Fin n)) (π : Equiv.Perm (Fin n)), x ∈ C → permuteVec π x ∈ C

/-- Definitional unfolding of `IsType1Symmetric`. -/
theorem isType1Symmetric_def (C : Set (EuclideanSpace ℝ (Fin n))) :
    IsType1Symmetric C ↔
      IsClosed C ∧ Convex ℝ C ∧
        ∀ (x : EuclideanSpace ℝ (Fin n)) (π : Equiv.Perm (Fin n)), x ∈ C → permuteVec π x ∈ C :=
  Iff.rfl

/-- Nonnegativity of all vectors in `C`. -/
def IsNonnegSet (C : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  ∀ x ∈ C, ∀ i : Fin n, 0 ≤ x i

/-- Definitional unfolding of `IsNonnegSet`. -/
theorem isNonnegSet_def (C : Set (EuclideanSpace ℝ (Fin n))) :
    IsNonnegSet C ↔ ∀ x ∈ C, ∀ i : Fin n, 0 ≤ x i :=
  Iff.rfl

/-- A set `C ⊆ ℝ^n` is type-2 symmetric: type-1 symmetric and invariant under sign flips. -/
@[expose] def IsType2Symmetric (C : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  IsType1Symmetric C ∧
    ∀ (x : EuclideanSpace ℝ (Fin n)) (σ : Fin n → ℝ),
      (∀ i, σ i = 1 ∨ σ i = -1) → x ∈ C → signFlipVec σ x ∈ C

/-- Definitional unfolding of `IsType2Symmetric`. -/
theorem isType2Symmetric_def (C : Set (EuclideanSpace ℝ (Fin n))) :
    IsType2Symmetric C ↔
      IsType1Symmetric C ∧
        ∀ (x : EuclideanSpace ℝ (Fin n)) (σ : Fin n → ℝ),
          (∀ i, σ i = 1 ∨ σ i = -1) → x ∈ C → signFlipVec σ x ∈ C :=
  Iff.rfl

/-- The symmetry map `p(x)`: equals `x` if `C` is nonnegative, and `|x|` otherwise. -/
noncomputable def symTransform (C : Set (EuclideanSpace ℝ (Fin n)))
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  @ite (EuclideanSpace ℝ (Fin n)) (IsNonnegSet C) (Classical.propDecidable _) x (absVec x)

/-- Definitional unfolding of `symTransform`. -/
theorem symTransform_def (C : Set (EuclideanSpace ℝ (Fin n))) (x : EuclideanSpace ℝ (Fin n)) :
    symTransform C x =
      @ite (EuclideanSpace ℝ (Fin n)) (IsNonnegSet C) (Classical.propDecidable _)
        x (absVec x) := by
  rfl

end SymmetricSets

/-! ### First-Order Optimality and Stationarity Conditions -/

section Stationarity

variable {n : ℕ}

/-- Smooth convex-constrained stationarity: `x ∈ C` and `⟨g(x), y - x⟩ ≥ 0` for all `y ∈ C`. -/
def IsConvexStationary (C : Set (EuclideanSpace ℝ (Fin n)))
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) : Prop :=
  x ∈ C ∧ ∀ y ∈ C, 0 ≤ ⟪g x, y - x⟫_ℝ

/-- Definitional unfolding of `IsConvexStationary`. -/
theorem isConvexStationary_def (C : Set (EuclideanSpace ℝ (Fin n)))
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) :
    IsConvexStationary C g x ↔ x ∈ C ∧ ∀ y ∈ C, 0 ≤ ⟪g x, y - x⟫_ℝ :=
  Iff.rfl

/-- Basic feasible (`BF`) point for `(CCOP)`: `x ∈ C ∩ C_s` and for every super support `L` of
`x` at level `s`, `⟨g_L(x), y_L - x_L⟩ ≥ 0` for all `y ∈ C` with `I₁(y) ⊆ L`. -/
def IsBasicFeasible (C : Set (EuclideanSpace ℝ (Fin n))) (s : ℕ)
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) : Prop :=
  x ∈ C ∩ cardinalitySet n s ∧
    ∀ L : Finset (Fin n), IsSuperSupport s x L →
      ∀ y ∈ C, supportSet y ⊆ L →
        0 ≤ ⟪restrictGrad g L x, coordRestrict L y - coordRestrict L x⟫_ℝ

/-- Definitional unfolding of `IsBasicFeasible`. -/
theorem isBasicFeasible_def (C : Set (EuclideanSpace ℝ (Fin n))) (s : ℕ)
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) :
    IsBasicFeasible C s g x ↔
      x ∈ C ∩ cardinalitySet n s ∧
        ∀ L : Finset (Fin n), IsSuperSupport s x L →
          ∀ y ∈ C, supportSet y ⊆ L →
            0 ≤ ⟪restrictGrad g L x, coordRestrict L y - coordRestrict L x⟫_ℝ :=
  Iff.rfl

/-- `L`-stationarity: `x ∈ C ∩ C_s` is a proximal fixed point in `P_{C_s ∩ C}(x - (1/L) g(x))`. -/
def IsLStationary (C : Set (EuclideanSpace ℝ (Fin n))) (s : ℕ)
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (Lstep : ℝ) (x : EuclideanSpace ℝ (Fin n)) : Prop :=
  x ∈ C ∩ cardinalitySet n s ∧ 0 < Lstep ∧
    ∀ y ∈ C ∩ cardinalitySet n s,
      ‖(x - (1 / Lstep) • g x) - x‖ ≤ ‖(x - (1 / Lstep) • g x) - y‖

/-- Definitional unfolding of `IsLStationary`. -/
theorem isLStationary_def (C : Set (EuclideanSpace ℝ (Fin n))) (s : ℕ)
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (Lstep : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    IsLStationary C s g Lstep x ↔
      x ∈ C ∩ cardinalitySet n s ∧ 0 < Lstep ∧
        ∀ y ∈ C ∩ cardinalitySet n s,
          ‖(x - (1 / Lstep) • g x) - x‖ ≤ ‖(x - (1 / Lstep) • g x) - y‖ :=
  Iff.rfl

/-- Lu-Zhang stationarity: there exists `L` of cardinality `s` with `g_L(x) = 0` and
`x_{L^c} = 0`. -/
def IsLuZhangStationary (s : ℕ)
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) : Prop :=
  ∃ L : Finset (Fin n), L.card = s ∧ (∀ i ∈ L, g x i = 0) ∧ (∀ i, i ∉ L → x i = 0)

/-- Definitional unfolding of `IsLuZhangStationary`. -/
theorem isLuZhangStationary_def (s : ℕ)
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) :
    IsLuZhangStationary s g x ↔
      ∃ L : Finset (Fin n), L.card = s ∧ (∀ i ∈ L, g x i = 0) ∧ (∀ i, i ∉ L → x i = 0) :=
  Iff.rfl

/-- `CC-AM` stationarity (`PDQN.tex` lines 660-665) via `innerFrechetNormalCone`:
`x ∈ C ∩ C_s` and there exist `x^k ∈ C` with `x^k → x`, `u^k ∈ N_C^F(x^k)`,
`γ^k ∈ N_{C_s}^F(x^k)` such that `g(x^k) + u^k + γ^k → 0`. -/
def IsCCAMStationary (C : Set (EuclideanSpace ℝ (Fin n))) (s : ℕ)
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) : Prop :=
  x ∈ C ∩ cardinalitySet n s ∧
    ∃ (xk uk gk : ℕ → EuclideanSpace ℝ (Fin n)),
      (∀ k, xk k ∈ C) ∧
      Tendsto xk atTop (𝓝 x) ∧
      (∀ k, uk k ∈ VariationalAnalysis.innerFrechetNormalCone C (xk k)) ∧
      (∀ k, gk k ∈ VariationalAnalysis.innerFrechetNormalCone (cardinalitySet n s) (xk k)) ∧
      Tendsto (fun k ↦ g (xk k) + uk k + gk k) atTop (𝓝 0)

/-- Definitional unfolding of `IsCCAMStationary`. -/
theorem isCCAMStationary_def (C : Set (EuclideanSpace ℝ (Fin n))) (s : ℕ)
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) :
    IsCCAMStationary C s g x ↔
      x ∈ C ∩ cardinalitySet n s ∧
        ∃ (xk uk gk : ℕ → EuclideanSpace ℝ (Fin n)),
          (∀ k, xk k ∈ C) ∧
          Tendsto xk atTop (𝓝 x) ∧
          (∀ k, uk k ∈ VariationalAnalysis.innerFrechetNormalCone C (xk k)) ∧
          (∀ k, gk k ∈ VariationalAnalysis.innerFrechetNormalCone (cardinalitySet n s) (xk k)) ∧
          Tendsto (fun k ↦ g (xk k) + uk k + gk k) atTop (𝓝 0) :=
  Iff.rfl

/-- `CC-M` (Mordukhovich) stationarity (`PDQN.tex` lines 670-678): `x ∈ C ∩ C_s` and
`0 ∈ g(x) + N_C(x) + N_{C_s}(x)` using `VariationalAnalysis.innerLimitingNormalCone`. -/
def IsCCMStationary (C : Set (EuclideanSpace ℝ (Fin n))) (s : ℕ)
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) : Prop :=
  x ∈ C ∩ cardinalitySet n s ∧
    ∃ u ∈ VariationalAnalysis.innerLimitingNormalCone C x,
      ∃ γ ∈ VariationalAnalysis.innerLimitingNormalCone (cardinalitySet n s) x,
        g x + u + γ = 0

/-- Definitional unfolding of `IsCCMStationary`. -/
theorem isCCMStationary_def (C : Set (EuclideanSpace ℝ (Fin n))) (s : ℕ)
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) :
    IsCCMStationary C s g x ↔
      x ∈ C ∩ cardinalitySet n s ∧
        ∃ u ∈ VariationalAnalysis.innerLimitingNormalCone C x,
          ∃ γ ∈ VariationalAnalysis.innerLimitingNormalCone (cardinalitySet n s) x,
            g x + u + γ = 0 :=
  Iff.rfl

/-- `CC-S` (strong) stationarity (`PDQN.tex` lines 730-738): `CC-M` stationarity together with
the explicit support activity condition `‖x‖_0 < s → γ = 0` and `∀ i ∈ I₁(x), γ_i = 0`. -/
def IsCCSStationary (C : Set (EuclideanSpace ℝ (Fin n))) (s : ℕ)
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) : Prop :=
  x ∈ C ∩ cardinalitySet n s ∧
    ∃ u ∈ VariationalAnalysis.innerLimitingNormalCone C x,
      ∃ γ ∈ VariationalAnalysis.innerLimitingNormalCone (cardinalitySet n s) x,
        g x + u + γ = 0 ∧ (EuclideanSpace.l0Norm x < s → γ = 0) ∧
          ∀ i ∈ supportSet x, γ i = 0

/-- Definitional unfolding of `IsCCSStationary`. -/
theorem isCCSStationary_def (C : Set (EuclideanSpace ℝ (Fin n))) (s : ℕ)
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) :
    IsCCSStationary C s g x ↔
      x ∈ C ∩ cardinalitySet n s ∧
        ∃ u ∈ VariationalAnalysis.innerLimitingNormalCone C x,
          ∃ γ ∈ VariationalAnalysis.innerLimitingNormalCone (cardinalitySet n s) x,
            g x + u + γ = 0 ∧ (EuclideanSpace.l0Norm x < s → γ = 0) ∧
              ∀ i ∈ supportSet x, γ i = 0 :=
  Iff.rfl

/-- Cone-continuity property (`CCP`, `PDQN.tex` lines 688-695): `x ↦ N_C^F(x)` is outer
semicontinuous on every support face `{x ∈ C | supportSet x = I}` of `C`. -/
def HasConeContinuityProperty (C : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  ∀ I : Finset (Fin n),
    Dynamics.IsOuterSemicontinuousOn (VariationalAnalysis.innerFrechetNormalCone C)
      {x ∈ C | supportSet x = I}

/-- Definitional unfolding of `HasConeContinuityProperty`. -/
theorem hasConeContinuityProperty_def (C : Set (EuclideanSpace ℝ (Fin n))) :
    HasConeContinuityProperty C ↔
      ∀ I : Finset (Fin n),
        Dynamics.IsOuterSemicontinuousOn (VariationalAnalysis.innerFrechetNormalCone C)
          {x ∈ C | supportSet x = I} :=
  Iff.rfl

end Stationarity

/-! ### Quadratic Penalty Model, Regularity Assumptions, and Algorithm PD-QN -/

section PDQNDefs

variable {n : ℕ}

/-- Penalty decomposition quadratic model `Φ_{(ρ, z)}(x, y)`. -/
noncomputable def pdqnModel (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (H : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (ρ : ℝ) (z x y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ⟪x - z, g z⟫_ℝ + (1 / 2 : ℝ) * ⟪x - z, H (x - z)⟫_ℝ + (1 / 2 : ℝ) * ρ * ‖x - y‖ ^ 2

/-- Definitional unfolding of `pdqnModel`. -/
theorem pdqnModel_def (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (H : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (ρ : ℝ) (z x y : EuclideanSpace ℝ (Fin n)) :
    pdqnModel g H ρ z x y =
      ⟪x - z, g z⟫_ℝ + (1 / 2 : ℝ) * ⟪x - z, H (x - z)⟫_ℝ + (1 / 2 : ℝ) * ρ * ‖x - y‖ ^ 2 := by
  rfl

/-- Partial gradient `∇_x Φ_{(ρ, z)}(x, y) = g(z) + H(x - z) + ρ (x - y)`. -/
def gradXpdqnModel (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (H : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (ρ : ℝ) (z x y : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  g z + H (x - z) + ρ • (x - y)

/-- Definitional unfolding of `gradXpdqnModel`. -/
theorem gradXpdqnModel_def (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (H : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (ρ : ℝ) (z x y : EuclideanSpace ℝ (Fin n)) :
    gradXpdqnModel g H ρ z x y = g z + H (x - z) + ρ • (x - y) := by
  rfl

/-- Partial gradient `∇_y Φ_{(ρ, z)}(x, y) = ρ (y - x)`. -/
def gradYpdqnModel (ρ : ℝ) (x y : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  ρ • (y - x)

/-- Definitional unfolding of `gradYpdqnModel`. -/
theorem gradYpdqnModel_def (ρ : ℝ) (x y : EuclideanSpace ℝ (Fin n)) :
    gradYpdqnModel ρ x y = ρ • (y - x) := by
  rfl

/-- Full `(x, y)`-gradient norm `‖(∇_x Φ, ∇_y Φ)‖` in `WithLp 2 (E × E)`. -/
noncomputable def gradNormpdqnModel (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (H : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (ρ : ℝ) (z x y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ‖WithLp.toLp 2 (gradXpdqnModel g H ρ z x y, gradYpdqnModel ρ x y)‖

/-- Definitional unfolding of `gradNormpdqnModel`. -/
theorem gradNormpdqnModel_def (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (H : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (ρ : ℝ) (z x y : EuclideanSpace ℝ (Fin n)) :
    gradNormpdqnModel g H ρ z x y =
      ‖WithLp.toLp 2 (gradXpdqnModel g H ρ z x y, gradYpdqnModel ρ x y)‖ := by
  rfl

/-- Assumption 1 (`assumption_hessian`, `PDQN.tex` lines 1114-1117): uniform positive
definiteness and spectral bounds `lamMin * I ⪯ H^{(j)} ⪯ lamMax * I`. -/
@[expose] def AssumptionHessian
    (H : ℕ → (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)))
    (lamMin lamMax : ℝ) : Prop :=
  0 < lamMin ∧ lamMin ≤ lamMax ∧
    ∀ j : ℕ, IsSelfAdjoint (H j) ∧
      ∀ v : EuclideanSpace ℝ (Fin n),
        lamMin * ‖v‖ ^ 2 ≤ ⟪v, H j v⟫_ℝ ∧ ⟪v, H j v⟫_ℝ ≤ lamMax * ‖v‖ ^ 2

/-- Definitional unfolding of `AssumptionHessian`. -/
theorem assumptionHessian_def
    (H : ℕ → (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)))
    (lamMin lamMax : ℝ) :
    AssumptionHessian H lamMin lamMax ↔
      0 < lamMin ∧ lamMin ≤ lamMax ∧
        ∀ j : ℕ, IsSelfAdjoint (H j) ∧
          ∀ v : EuclideanSpace ℝ (Fin n),
            lamMin * ‖v‖ ^ 2 ≤ ⟪v, H j v⟫_ℝ ∧ ⟪v, H j v⟫_ℝ ≤ lamMax * ‖v‖ ^ 2 :=
  Iff.rfl

/-- Spectral contraction ratio `\bar{θ} = (lamMax + γ) / (lamMin + ρmin)`. -/
noncomputable def barTheta (lamMin lamMax γ ρmin : ℝ) : ℝ :=
  (lamMax + γ) / (lamMin + ρmin)

/-- Definitional unfolding of `barTheta`. -/
theorem barTheta_def (lamMin lamMax γ ρmin : ℝ) :
    barTheta lamMin lamMax γ ρmin = (lamMax + γ) / (lamMin + ρmin) := by
  rfl

/-- Additive recurrence constant `\bar{κ}` from equation `(eq:bar-theta-kappa-general)`. -/
noncomputable def barKappa (lamMin γ ρmin ζ : ℝ) : ℝ :=
  max 1 (max ((ρmin + γ) / (lamMin + ρmin)) ((ρmin + γ / ζ) / (lamMin + ρmin)))

/-- Definitional unfolding of `barKappa`. -/
theorem barKappa_def (lamMin γ ρmin ζ : ℝ) :
    barKappa lamMin γ ρmin ζ =
      max 1 (max ((ρmin + γ) / (lamMin + ρmin)) ((ρmin + γ / ζ) / (lamMin + ρmin))) := by
  rfl

/-- Effective contraction factor `\tilde{θ} = \bar{θ} + \bar{κ} / c`. -/
noncomputable def tildeTheta (lamMin lamMax γ ρmin ζ c : ℝ) : ℝ :=
  barTheta lamMin lamMax γ ρmin + barKappa lamMin γ ρmin ζ / c

/-- Definitional unfolding of `tildeTheta`. -/
theorem tildeTheta_def (lamMin lamMax γ ρmin ζ c : ℝ) :
    tildeTheta lamMin lamMax γ ρmin ζ c =
      barTheta lamMin lamMax γ ρmin + barKappa lamMin γ ρmin ζ / c := by
  rfl

/-- Assumption 2 (`assGrad`, `PDQN.tex` lines 1123-1153): symmetric convex `C`, scaling `ζ`,
continuous gradient `g` with piecewise linear growth `‖g(x)‖ ≤ γ` / `γ ‖x‖`, and balance. -/
def AssumptionGradGrowth (C : Set (EuclideanSpace ℝ (Fin n)))
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (γ ζ c lamMin lamMax ρmin : ℝ) : Prop :=
  (IsType1Symmetric C ∧ (IsNonnegSet C ∨ IsType2Symmetric C)) ∧
    Continuous g ∧ 0 < γ ∧ 0 < c ∧
    ((BddAbove (norm '' C) ∧ (∀ x ∈ C, ‖x‖ ≤ ζ) ∧ (C.Nonempty → ∃ x ∈ C, ‖x‖ = ζ)) ∨
      (¬ BddAbove (norm '' C) ∧ 1 ≤ ζ)) ∧
    (∀ x : EuclideanSpace ℝ (Fin n), ‖x‖ ≤ c * ζ → ‖g x‖ ≤ γ) ∧
    (∀ x : EuclideanSpace ℝ (Fin n), c * ζ < ‖x‖ → ‖g x‖ ≤ γ * ‖x‖) ∧
    barKappa lamMin γ ρmin ζ < c * (1 - barTheta lamMin lamMax γ ρmin)

/-- Definitional unfolding of `AssumptionGradGrowth`. -/
theorem assumptionGradGrowth_def (C : Set (EuclideanSpace ℝ (Fin n)))
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (γ ζ c lamMin lamMax ρmin : ℝ) :
    AssumptionGradGrowth C g γ ζ c lamMin lamMax ρmin ↔
      (IsType1Symmetric C ∧ (IsNonnegSet C ∨ IsType2Symmetric C)) ∧
        Continuous g ∧ 0 < γ ∧ 0 < c ∧
        ((BddAbove (norm '' C) ∧ (∀ x ∈ C, ‖x‖ ≤ ζ) ∧ (C.Nonempty → ∃ x ∈ C, ‖x‖ = ζ)) ∨
          (¬ BddAbove (norm '' C) ∧ 1 ≤ ζ)) ∧
        (∀ x : EuclideanSpace ℝ (Fin n), ‖x‖ ≤ c * ζ → ‖g x‖ ≤ γ) ∧
        (∀ x : EuclideanSpace ℝ (Fin n), c * ζ < ‖x‖ → ‖g x‖ ≤ γ * ‖x‖) ∧
        barKappa lamMin γ ρmin ζ < c * (1 - barTheta lamMin lamMax γ ρmin) :=
  Iff.rfl

/-- Assumption 3 (`assumption_penalty`, `PDQN.tex` lines 1211-1233): bounded penalties
`0 < ρmin ≤ ρ^{(j)} ≤ ρmax`, strict contraction `\bar{θ} < 1`, and balance condition. -/
def AssumptionPenalty (ρ : ℕ → ℝ) (ρmin ρmax lamMin lamMax γ ζ c : ℝ) : Prop :=
  0 < ρmin ∧ ρmin ≤ ρmax ∧ (∀ j : ℕ, ρmin ≤ ρ j ∧ ρ j ≤ ρmax) ∧
    lamMax + γ - lamMin < ρmin ∧
    barTheta lamMin lamMax γ ρmin < 1 ∧
    barKappa lamMin γ ρmin ζ < c * (1 - barTheta lamMin lamMax γ ρmin) ∧
    tildeTheta lamMin lamMax γ ρmin ζ c < 1

/-- Definitional unfolding of `AssumptionPenalty`. -/
theorem assumptionPenalty_def (ρ : ℕ → ℝ) (ρmin ρmax lamMin lamMax γ ζ c : ℝ) :
    AssumptionPenalty ρ ρmin ρmax lamMin lamMax γ ζ c ↔
      0 < ρmin ∧ ρmin ≤ ρmax ∧ (∀ j : ℕ, ρmin ≤ ρ j ∧ ρ j ≤ ρmax) ∧
        lamMax + γ - lamMin < ρmin ∧
        barTheta lamMin lamMax γ ρmin < 1 ∧
        barKappa lamMin γ ρmin ζ < c * (1 - barTheta lamMin lamMax γ ρmin) ∧
        tildeTheta lamMin lamMax γ ρmin ζ c < 1 :=
  Iff.rfl

/-- One inner-loop iteration (lines 8-11 of Algorithm 1): exact `x`-subproblem minimization,
support selection `|L_next| = |I₁(y_prev) ∪ S^π_{[i, n]}| = s`, and restricted `y`-projection. -/
def IsPDQNInnerStep (C : Set (EuclideanSpace ℝ (Fin n))) (s : ℕ)
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (H : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (ρ : ℝ) (z yPrev xNext yNext : EuclideanSpace ℝ (Fin n)) (Lnext : Finset (Fin n)) : Prop :=
  (∀ x : EuclideanSpace ℝ (Fin n), pdqnModel g H ρ z xNext yPrev ≤ pdqnModel g H ρ z x yPrev) ∧
    (∃ π : Equiv.Perm (Fin n),
      IsSortingPerm (-symTransform C (-gradXpdqnModel g H ρ z xNext yPrev)) π ∧
      ∃ i : ℕ, 1 ≤ i ∧ i ≤ n + 1 ∧
        Lnext = supportSet yPrev ∪ permSegment π i n ∧ Lnext.card = s) ∧
    yNext ∈ C ∩ cardinalitySet n s ∧
    supportSet yNext ⊆ Lnext ∧
    (∀ y ∈ C ∩ cardinalitySet n s, supportSet y ⊆ Lnext →
      pdqnModel g H ρ z xNext yNext ≤ pdqnModel g H ρ z xNext y)

/-- Definitional unfolding of `IsPDQNInnerStep`. -/
theorem isPDQNInnerStep_def (C : Set (EuclideanSpace ℝ (Fin n))) (s : ℕ)
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (H : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (ρ : ℝ) (z yPrev xNext yNext : EuclideanSpace ℝ (Fin n)) (Lnext : Finset (Fin n)) :
    IsPDQNInnerStep C s g H ρ z yPrev xNext yNext Lnext ↔
      (∀ x : EuclideanSpace ℝ (Fin n), pdqnModel g H ρ z xNext yPrev ≤ pdqnModel g H ρ z x yPrev) ∧
        (∃ π : Equiv.Perm (Fin n),
          IsSortingPerm (-symTransform C (-gradXpdqnModel g H ρ z xNext yPrev)) π ∧
          ∃ i : ℕ, 1 ≤ i ∧ i ≤ n + 1 ∧
            Lnext = supportSet yPrev ∪ permSegment π i n ∧ Lnext.card = s) ∧
        yNext ∈ C ∩ cardinalitySet n s ∧
        supportSet yNext ⊆ Lnext ∧
        (∀ y ∈ C ∩ cardinalitySet n s, supportSet y ⊆ Lnext →
          pdqnModel g H ρ z xNext yNext ≤ pdqnModel g H ρ z xNext y) :=
  Iff.rfl

/-- Infinite `ℕ`-indexed inner BCD sequence generated by lines 8-11 of Algorithm 1. -/
def IsPDQNInnerSeq (C : Set (EuclideanSpace ℝ (Fin n))) (s : ℕ)
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (H : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (ρ : ℝ) (z y0 : EuclideanSpace ℝ (Fin n))
    (xInner yInner : ℕ → EuclideanSpace ℝ (Fin n)) (LInner : ℕ → Finset (Fin n)) : Prop :=
  y0 ∈ C ∩ cardinalitySet n s ∧ yInner 0 = y0 ∧
    ∀ ℓ : ℕ, 1 ≤ ℓ →
      IsPDQNInnerStep C s g H ρ z (yInner (ℓ - 1)) (xInner ℓ) (yInner ℓ) (LInner ℓ)

/-- Definitional unfolding of `IsPDQNInnerSeq`. -/
theorem isPDQNInnerSeq_def (C : Set (EuclideanSpace ℝ (Fin n))) (s : ℕ)
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (H : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (ρ : ℝ) (z y0 : EuclideanSpace ℝ (Fin n))
    (xInner yInner : ℕ → EuclideanSpace ℝ (Fin n)) (LInner : ℕ → Finset (Fin n)) :
    IsPDQNInnerSeq C s g H ρ z y0 xInner yInner LInner ↔
      y0 ∈ C ∩ cardinalitySet n s ∧ yInner 0 = y0 ∧
        ∀ ℓ : ℕ, 1 ≤ ℓ →
          IsPDQNInnerStep C s g H ρ z (yInner (ℓ - 1)) (xInner ℓ) (yInner ℓ) (LInner ℓ) :=
  Iff.rfl

/-- Full execution of Algorithm 1 (`PD-QN`, `PDQN.tex` lines 970-1021) for objective `f` with
gradient `g`. -/
def IsPDQNExecution (C : Set (EuclideanSpace ℝ (Fin n))) (s : ℕ)
    (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (r cHat ρmin ρmax τ : ℝ) (ε η : ℕ → ℝ)
    (H : ℕ → (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)))
    (ρ : ℕ → ℝ) (x0 y0 : EuclideanSpace ℝ (Fin n))
    (xSeq ySeq : ℕ → EuclideanSpace ℝ (Fin n))
    (xInner yInner : ℕ → ℕ → EuclideanSpace ℝ (Fin n))
    (LInner : ℕ → ℕ → Finset (Fin n)) (termStep : ℕ → ℕ)
    (y0Inner : ℕ → EuclideanSpace ℝ (Fin n)) (restartFlag : ℕ → Bool)
    (upsilon : ℕ → ℝ) : Prop :=
  (∀ x, HasGradientAt f (g x) x) ∧
  1 < r ∧ 0 < cHat ∧ 0 < ρmin ∧ ρmin < ρ 0 ∧ ρ 0 < ρmax ∧
  Antitone ε ∧ (∀ j, 0 < ε j) ∧ Tendsto ε atTop (𝓝 0) ∧
  Antitone η ∧ (∀ j, 0 < η j) ∧ Tendsto η atTop (𝓝 0) ∧
  0 < τ ∧ τ < 1 ∧
  y0 ∈ C ∩ cardinalitySet n s ∧
  xSeq 0 = x0 ∧ ySeq 0 = y0 ∧ y0Inner 0 = y0 ∧
  (∃ xm : EuclideanSpace ℝ (Fin n),
    IsMinOn (fun x ↦ pdqnModel g (H 0) (ρ 0) x0 x y0) Set.univ xm ∧
    max (f x0) (max (pdqnModel g (H 0) (ρ 0) x0 xm y0) cHat) ≤ upsilon 0 ∧ 0 < upsilon 0) ∧
  ∀ j : ℕ, 1 ≤ j →
    yInner (j - 1) 0 = y0Inner (j - 1) ∧
    1 ≤ termStep j ∧
    (∀ ℓ, 1 ≤ ℓ → ℓ ≤ termStep j →
      IsPDQNInnerStep C s g (H (j - 1)) (ρ (j - 1)) (xSeq (j - 1))
        (yInner (j - 1) (ℓ - 1)) (xInner (j - 1) ℓ) (yInner (j - 1) ℓ) (LInner (j - 1) ℓ)) ∧
    (∀ ℓ, 1 ≤ ℓ → ℓ < termStep j →
      ε (j - 1) <
        ‖gradXpdqnModel g (H (j - 1)) (ρ (j - 1)) (xSeq (j - 1))
          (xInner (j - 1) ℓ) (yInner (j - 1) ℓ)‖) ∧
    ‖gradXpdqnModel g (H (j - 1)) (ρ (j - 1)) (xSeq (j - 1))
      (xInner (j - 1) (termStep j)) (yInner (j - 1) (termStep j))‖ ≤ ε (j - 1) ∧
    ρ j = max ρmin (min (r * ρ (j - 1)) ρmax) ∧
    xSeq j = xInner (j - 1) (termStep j) ∧
    ySeq j = yInner (j - 1) (termStep j) ∧
    (∃ xminCheck : EuclideanSpace ℝ (Fin n),
      IsMinOn (fun x ↦ pdqnModel g (H j) (ρ j) (xSeq j) x (ySeq j)) Set.univ xminCheck ∧
      (restartFlag j = true ↔
        upsilon (j - 1) < pdqnModel g (H j) (ρ j) (xSeq j) xminCheck (ySeq j) ∨
        τ * ‖xSeq (j - 1) - ySeq (j - 1)‖ + η j < ‖xSeq j - ySeq j‖)) ∧
    y0Inner j = (if restartFlag j then y0 else ySeq j) ∧
    (∃ xminUpd : EuclideanSpace ℝ (Fin n),
      IsMinOn (fun x ↦ pdqnModel g (H j) (ρ j) (xSeq j) x (y0Inner j)) Set.univ xminUpd ∧
      upsilon j =
        max (upsilon (j - 1))
          (max (f (xSeq j)) (pdqnModel g (H j) (ρ j) (xSeq j) xminUpd (y0Inner j))))

/-- Definitional unfolding of `IsPDQNExecution`. -/
theorem isPDQNExecution_def (C : Set (EuclideanSpace ℝ (Fin n))) (s : ℕ)
    (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (r cHat ρmin ρmax τ : ℝ) (ε η : ℕ → ℝ)
    (H : ℕ → (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)))
    (ρ : ℕ → ℝ) (x0 y0 : EuclideanSpace ℝ (Fin n))
    (xSeq ySeq : ℕ → EuclideanSpace ℝ (Fin n))
    (xInner yInner : ℕ → ℕ → EuclideanSpace ℝ (Fin n))
    (LInner : ℕ → ℕ → Finset (Fin n)) (termStep : ℕ → ℕ)
    (y0Inner : ℕ → EuclideanSpace ℝ (Fin n)) (restartFlag : ℕ → Bool)
    (upsilon : ℕ → ℝ) :
    IsPDQNExecution C s f g r cHat ρmin ρmax τ ε η H ρ x0 y0 xSeq ySeq xInner yInner
        LInner termStep y0Inner restartFlag upsilon ↔
      (∀ x, HasGradientAt f (g x) x) ∧
      1 < r ∧ 0 < cHat ∧ 0 < ρmin ∧ ρmin < ρ 0 ∧ ρ 0 < ρmax ∧
      Antitone ε ∧ (∀ j, 0 < ε j) ∧ Tendsto ε atTop (𝓝 0) ∧
      Antitone η ∧ (∀ j, 0 < η j) ∧ Tendsto η atTop (𝓝 0) ∧
      0 < τ ∧ τ < 1 ∧
      y0 ∈ C ∩ cardinalitySet n s ∧
      xSeq 0 = x0 ∧ ySeq 0 = y0 ∧ y0Inner 0 = y0 ∧
      (∃ xm : EuclideanSpace ℝ (Fin n),
        IsMinOn (fun x ↦ pdqnModel g (H 0) (ρ 0) x0 x y0) Set.univ xm ∧
        max (f x0) (max (pdqnModel g (H 0) (ρ 0) x0 xm y0) cHat) ≤ upsilon 0 ∧ 0 < upsilon 0) ∧
      ∀ j : ℕ, 1 ≤ j →
        yInner (j - 1) 0 = y0Inner (j - 1) ∧
        1 ≤ termStep j ∧
        (∀ ℓ, 1 ≤ ℓ → ℓ ≤ termStep j →
          IsPDQNInnerStep C s g (H (j - 1)) (ρ (j - 1)) (xSeq (j - 1))
            (yInner (j - 1) (ℓ - 1)) (xInner (j - 1) ℓ) (yInner (j - 1) ℓ)
            (LInner (j - 1) ℓ)) ∧
        (∀ ℓ, 1 ≤ ℓ → ℓ < termStep j →
          ε (j - 1) <
            ‖gradXpdqnModel g (H (j - 1)) (ρ (j - 1)) (xSeq (j - 1))
              (xInner (j - 1) ℓ) (yInner (j - 1) ℓ)‖) ∧
        ‖gradXpdqnModel g (H (j - 1)) (ρ (j - 1)) (xSeq (j - 1))
          (xInner (j - 1) (termStep j)) (yInner (j - 1) (termStep j))‖ ≤ ε (j - 1) ∧
        ρ j = max ρmin (min (r * ρ (j - 1)) ρmax) ∧
        xSeq j = xInner (j - 1) (termStep j) ∧
        ySeq j = yInner (j - 1) (termStep j) ∧
        (∃ xminCheck : EuclideanSpace ℝ (Fin n),
          IsMinOn (fun x ↦ pdqnModel g (H j) (ρ j) (xSeq j) x (ySeq j)) Set.univ xminCheck ∧
          (restartFlag j = true ↔
            upsilon (j - 1) < pdqnModel g (H j) (ρ j) (xSeq j) xminCheck (ySeq j) ∨
            τ * ‖xSeq (j - 1) - ySeq (j - 1)‖ + η j < ‖xSeq j - ySeq j‖)) ∧
        y0Inner j = (if restartFlag j then y0 else ySeq j) ∧
        (∃ xminUpd : EuclideanSpace ℝ (Fin n),
          IsMinOn (fun x ↦ pdqnModel g (H j) (ρ j) (xSeq j) x (y0Inner j)) Set.univ xminUpd ∧
          upsilon j =
            max (upsilon (j - 1))
              (max (f (xSeq j)) (pdqnModel g (H j) (ρ j) (xSeq j) xminUpd (y0Inner j)))) :=
  Iff.rfl

end PDQNDefs

end Papers.arxiv_2601_12383
