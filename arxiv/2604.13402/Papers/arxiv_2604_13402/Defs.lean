module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zixuan Xu, "Affine Subspace Statistics in
   the Hypercube", arXiv:2604.13402 (v1), https://arxiv.org/abs/2604.13402v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.BooleanFunction.AlgebraicNormalForm
public import PaperLib.Combinatorics.CubicalComplex.Subcube.Dimension
public import PaperLib.LinearAlgebra.AffineSpace.SubspaceCardinality
public import PaperLib.LinearAlgebra.FiniteDimensional.AffineFlat
public import PaperLib.LinearAlgebra.FiniteDimensional.SubspaceCount
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Data.Finset.BooleanAlgebra

import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Affine Subspace and Subcube Statistics in the Hypercube: Definitions

This module defines the foundational ambient objects, enumerative formulas, and intersection
statistics for affine subspaces and axis-aligned subcubes in the $n$-dimensional binary
hypercube $\mathbb{F}_2^n$.

## Main declarations

- `F2Vec`, `grFinset`, `affFinset`: the binary vector space $\mathbb{F}_2^n$, the Grassmannian of
  $d$-dimensional linear subspaces, and the collection of $d$-dimensional affine flats (aliasing
  `AffineSubspace.flatFinset (ZMod 2) (F2Vec n)`), with cardinality formulas `card_grFinset`,
  `card_affFinset`, `card_affFinset_pos`, and `card_filter_mem_aff`.
- `subcubeFinset`, `subcubeToF2`, `subcubeDir`, `subcubeToAff`: embedding of axis-aligned
  $d$-subcubes `Subcube (Fin n)` into `affFinset n d` via `BooleanFunction.boolFunEquivZMod2`,
  with enumeration `card_subcubeFinset` and vertex count `card_subcubeToF2`.
- `flatStat`, `maxFlatStat`, `flatLimit`, `localFlatStat`: the affine subspace intersection
  statistics $\lambda^*(n, d, s, A)$, $\lambda^*(n, d, s)$, $\lambda^*(d, s)$, and local
  statistics $\lambda_F$, with bounds and complement symmetry.
- `subcubeStat`, `maxSubcubeStat`, `subcubeLimit`, `localSubcubeStat`: the axis-aligned subcube
  intersection statistics $\lambda(n, d, s, A)$, $\lambda(n, d, s)$, $\lambda(d, s)$, and local
  subcube statistics, with bounds and complement symmetry.

## Source correspondence

- Zixuan Xu, *Affine Subspace Statistics in the Hypercube*, `arXiv:2604.13402v1`:
  - Introduction: definitions of $\lambda(n, d, s, A)$, $\lambda(n, d, s)$, $\lambda(d, s)$,
    $\lambda^*(n, d, s, A)$, $\lambda^*(n, d, s)$, $\lambda^*(d, s)$, and complement symmetry.
  - Preliminaries: $\mathrm{Gr}(n, d)$, $\mathrm{Aff}(n, d)$, and their cardinalities
    $|\mathrm{Gr}(n, d)| = \binom{n}{d}_2$ and $|\mathrm{Aff}(n, d)| = 2^{n-d}\binom{n}{d}_2$.
  - Local statistics $\lambda_F$ on affine $m$-flats and local statistics on $m$-subcubes.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2604_13402

section AmbientSpaces

/-- The $n$-dimensional vector space $\mathbb{F}_2^n$ over $\mathrm{ZMod}\, 2$. -/
abbrev F2Vec (n : ℕ) : Type := Fin n → ZMod 2

/-- The $\mathrm{ZMod}\, 2$-dimension of `F2Vec n` is `n`. -/
lemma finrank_f2Vec (n : ℕ) : Module.finrank (ZMod 2) (F2Vec n) = n :=
  Module.finrank_fin_fun (ZMod 2)

/-- The cardinality of `F2Vec n` is `2 ^ n`. -/
lemma card_f2Vec (n : ℕ) : Fintype.card (F2Vec n) = 2 ^ n := by
  rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]

/-- The finite set of all $d$-dimensional linear subspaces of `F2Vec n`. -/
noncomputable def grFinset (n d : ℕ) : Finset (Submodule (ZMod 2) (F2Vec n)) := by
  classical exact Finset.univ.filter (fun U ↦ Module.finrank (ZMod 2) U = d)

/-- Membership characterization for `grFinset`. -/
@[simp, grind =]
lemma mem_grFinset {n d : ℕ} {U : Submodule (ZMod 2) (F2Vec n)} :
    U ∈ grFinset n d ↔ Module.finrank (ZMod 2) U = d := by
  classical
  rw [grFinset, Finset.mem_filter]
  simp

/-- Definitional expansion of `grFinset` as a set. -/
lemma grFinset_def (n d : ℕ) :
    (grFinset n d : Set (Submodule (ZMod 2) (F2Vec n))) =
      {U : Submodule (ZMod 2) (F2Vec n) | Module.finrank (ZMod 2) U = d} := by
  ext U
  simp

/-- The number of $d$-dimensional linear subspaces of `F2Vec n` is `qBinom 2 n d`. -/
theorem card_grFinset (n d : ℕ) : (grFinset n d).card = qBinom 2 n d := by
  classical
  rw [grFinset, Finset.filter_congr_decidable, Submodule.card_finrank_eq, ZMod.card,
    finrank_f2Vec]

/-- There are no $d$-dimensional linear subspaces of `F2Vec n` when `n < d`. -/
theorem grFinset_eq_empty_of_lt {n d : ℕ} (hdn : n < d) : grFinset n d = ∅ := by
  refine Finset.eq_empty_of_forall_notMem fun U hU ↦ ?_
  have hle : Module.finrank (ZMod 2) U ≤ n := (Submodule.finrank_le U).trans_eq (finrank_f2Vec n)
  rw [mem_grFinset] at hU
  omega

/-- When `d ≤ n`, `grFinset n d` has positive cardinality. -/
theorem card_grFinset_pos {n d : ℕ} (hdn : d ≤ n) : 0 < (grFinset n d).card := by
  rw [card_grFinset]
  exact Nat.qBinom_pos 2 hdn

/-- The finite set of all $d$-dimensional affine subspaces ($d$-flats) of `F2Vec n`,
instantiating `AffineSubspace.flatFinset (ZMod 2) (F2Vec n) d`. -/
noncomputable abbrev affFinset (n d : ℕ) : Finset (AffineSubspace (ZMod 2) (F2Vec n)) :=
  AffineSubspace.flatFinset (ZMod 2) (F2Vec n) d

/-- Membership characterization for `affFinset`. -/
lemma mem_affFinset {n d : ℕ} {Q : AffineSubspace (ZMod 2) (F2Vec n)} :
    Q ∈ affFinset n d ↔
      (Q : Set (F2Vec n)).Nonempty ∧ Module.finrank (ZMod 2) Q.direction = d := by
  rw [AffineSubspace.mem_flatFinset, AffineSubspace.isFlatOfDim_iff]

/-- Every $d$-flat `Q ∈ affFinset n d` has direction in `grFinset n d`. -/
theorem direction_mem_grFinset {n d : ℕ} {Q : AffineSubspace (ZMod 2) (F2Vec n)}
    (hQ : Q ∈ affFinset n d) : Q.direction ∈ grFinset n d :=
  mem_grFinset.mpr (mem_affFinset.mp hQ).2

/-- For each $d$-dimensional linear subspace `U ∈ grFinset n d`, there are `2 ^ (n - d)` affine
$d$-flats in `affFinset n d` with direction `U`. -/
theorem card_affFinset_fiber_direction {n d : ℕ} {U : Submodule (ZMod 2) (F2Vec n)}
    (hU : U ∈ grFinset n d) :
    ((affFinset n d).filter (fun Q ↦ Q.direction = U)).card = 2 ^ (n - d) := by
  classical
  have hfilt : (affFinset n d).filter (fun Q ↦ Q.direction = U) =
      Finset.univ.filter
        (fun Q : AffineSubspace (ZMod 2) (F2Vec n) ↦
          (Q : Set (F2Vec n)).Nonempty ∧ Q.direction = U) := by
    ext Q
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_affFinset]
    exact ⟨fun ⟨⟨hne, _⟩, hdir⟩ ↦ ⟨hne, hdir⟩,
      fun ⟨hne, hdir⟩ ↦ ⟨⟨hne, hdir ▸ mem_grFinset.mp hU⟩, hdir⟩⟩
  rw [hfilt, Finset.filter_congr_decidable,
    AffineSubspace.card_filter_nonempty_and_direction_eq U,
    ZMod.card, finrank_f2Vec, mem_grFinset.mp hU]

/-- The number of $d$-dimensional affine flats in `F2Vec n` is `2 ^ (n - d) * qBinom 2 n d`. -/
theorem card_affFinset (n d : ℕ) : (affFinset n d).card = 2 ^ (n - d) * qBinom 2 n d := by
  rw [AffineSubspace.card_flatFinset, ZMod.card, finrank_f2Vec]

/-- There are no $d$-flats in `F2Vec n` when `n < d`. -/
theorem affFinset_eq_empty_of_lt {n d : ℕ} (hdn : n < d) : affFinset n d = ∅ :=
  Finset.eq_empty_of_forall_notMem fun Q hQ ↦
    AffineSubspace.not_isFlatOfDim_of_finrank_lt (by rw [finrank_f2Vec]; exact hdn) Q
      (AffineSubspace.mem_flatFinset.mp hQ)

/-- When `d ≤ n`, `affFinset n d` has positive cardinality. -/
theorem card_affFinset_pos {n d : ℕ} (hdn : d ≤ n) : 0 < (affFinset n d).card := by
  rw [card_affFinset]
  exact Nat.mul_pos (pow_pos (by decide) _) (Nat.qBinom_pos 2 hdn)

/-- When `d ≤ n`, `affFinset n d` is nonempty. -/
theorem nonempty_affFinset {n d : ℕ} (hdn : d ≤ n) : (affFinset n d).Nonempty :=
  Finset.card_pos.mp (card_affFinset_pos hdn)

/-- Every $d$-flat `Q ∈ affFinset n d` has `Set.ncard` equal to `2 ^ d`. -/
theorem ncard_aff_mem {n d : ℕ} {Q : AffineSubspace (ZMod 2) (F2Vec n)}
    (hQ : Q ∈ affFinset n d) : (Q : Set (F2Vec n)).ncard = 2 ^ d := by
  have hcnt := AffineSubspace.flatPointCount_univ (AffineSubspace.mem_flatFinset.mp hQ)
  rw [AffineSubspace.flatPointCount_eq_ncard_inter, Finset.coe_univ, Set.univ_inter,
    ZMod.card] at hcnt
  exact hcnt

/-- Every $d$-flat `Q ∈ affFinset n d` contains `2 ^ d` points of `F2Vec n`. -/
theorem card_filter_mem_aff {n d : ℕ} {Q : AffineSubspace (ZMod 2) (F2Vec n)}
    (hQ : Q ∈ affFinset n d) [DecidablePred (· ∈ Q)] :
    (Finset.univ.filter (· ∈ Q)).card = 2 ^ d := by
  have hcnt := AffineSubspace.flatPointCount_univ (AffineSubspace.mem_flatFinset.mp hQ)
  rw [AffineSubspace.flatPointCount_def, ZMod.card] at hcnt
  exact hcnt

end AmbientSpaces

section Subcubes


/-- The finite set of all $d$-dimensional axis-aligned subcubes of the $n$-cube. -/
noncomputable def subcubeFinset (n d : ℕ) : Finset (Subcube (Fin n)) := by
  classical exact Finset.univ.filter (fun c ↦ c.dim = d)

/-- Membership characterization for `subcubeFinset`. -/
@[simp, grind =]
lemma mem_subcubeFinset {n d : ℕ} {c : Subcube (Fin n)} :
    c ∈ subcubeFinset n d ↔ c.dim = d := by
  classical
  rw [subcubeFinset, Finset.mem_filter]
  simp

/-- Definitional expansion of `subcubeFinset` as a set. -/
lemma subcubeFinset_def (n d : ℕ) :
    (subcubeFinset n d : Set (Subcube (Fin n))) = {c : Subcube (Fin n) | c.dim = d} := by
  ext c
  simp

/-- The number of $d$-dimensional subcubes of the $n$-cube is `n.choose d * 2 ^ (n - d)`. -/
theorem card_subcubeFinset (n d : ℕ) :
    (subcubeFinset n d).card = n.choose d * 2 ^ (n - d) := by
  classical
  rw [subcubeFinset, Finset.filter_congr_decidable, Subcube.card_filter_dim_eq, Fintype.card_fin]

/-- When `d ≤ n`, `subcubeFinset n d` has positive cardinality. -/
theorem card_subcubeFinset_pos {n d : ℕ} (hdn : d ≤ n) : 0 < (subcubeFinset n d).card := by
  rw [card_subcubeFinset]
  exact Nat.mul_pos (Nat.choose_pos hdn) (pow_pos (by decide) _)

/-- When `d ≤ n`, `subcubeFinset n d` is nonempty. -/
theorem nonempty_subcubeFinset {n d : ℕ} (hdn : d ≤ n) : (subcubeFinset n d).Nonempty :=
  Finset.card_pos.mp (card_subcubeFinset_pos hdn)

/-- Every subcube `c : Subcube (Fin n)` has dimension at most `n`. -/
theorem subcube_dim_le {n : ℕ} (c : Subcube (Fin n)) : c.dim ≤ n := by
  rw [← (Subcube.isFiniteDim_of_finite c).card_freeFinset]
  exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)

/-- There are no $d$-dimensional subcubes of the $n$-cube when `n < d`. -/
theorem subcubeFinset_eq_empty_of_lt {n d : ℕ} (hdn : n < d) : subcubeFinset n d = ∅ := by
  refine Finset.eq_empty_of_forall_notMem fun c hc ↦ ?_
  have hle := subcube_dim_le c
  rw [mem_subcubeFinset] at hc
  omega

/-- The set of points in `F2Vec n` belonging to an axis-aligned subcube `c`, as a `Finset`. -/
noncomputable def subcubeToF2 (n : ℕ) (c : Subcube (Fin n)) : Finset (F2Vec n) := by
  classical
  exact Finset.univ.filter
    (fun x ↦ (BooleanFunction.boolFunEquivZMod2 (Fin n)).symm x ∈ c.verts)

/-- Membership characterization for `subcubeToF2`. -/
@[simp, grind =]
lemma mem_subcubeToF2 {n : ℕ} {c : Subcube (Fin n)} {x : F2Vec n} :
    x ∈ subcubeToF2 n c ↔ (BooleanFunction.boolFunEquivZMod2 (Fin n)).symm x ∈ c.verts := by
  classical
  rw [subcubeToF2, Finset.mem_filter]
  simp

/-- Definitional expansion of `subcubeToF2` as a set. -/
lemma subcubeToF2_def (n : ℕ) (c : Subcube (Fin n)) :
    (subcubeToF2 n c : Set (F2Vec n)) =
      {x : F2Vec n | (BooleanFunction.boolFunEquivZMod2 (Fin n)).symm x ∈ c.verts} := by
  ext x
  simp

/-- Coordinatewise characterization of membership in `subcubeToF2 n c`. -/
theorem mem_subcubeToF2_iff_forall {n : ℕ} {c : Subcube (Fin n)} {x : F2Vec n} :
    x ∈ subcubeToF2 n c ↔
      ∀ i b, c i = some b → x i = BooleanFunction.boolEquivZMod2 b := by
  rw [mem_subcubeToF2, Subcube.mem_verts_iff]
  refine forall_congr' fun i ↦ forall_congr' fun b ↦ imp_congr_right fun _ ↦ ?_
  rw [BooleanFunction.boolFunEquivZMod2_symm_apply,
    BooleanFunction.boolEquivZMod2.symm_apply_eq]

/-- Coercing `subcubeToF2 n c` to a set equals the image of `c.verts` under
`BooleanFunction.boolFunEquivZMod2 (Fin n)`. -/
theorem coe_subcubeToF2 (n : ℕ) (c : Subcube (Fin n)) :
    (subcubeToF2 n c : Set (F2Vec n)) =
      BooleanFunction.boolFunEquivZMod2 (Fin n) '' c.verts := by
  ext x
  simp [Equiv.image_eq_preimage_symm]

/-- Sending a subcube to its point set in `F2Vec n` is injective. -/
theorem subcubeToF2_injective (n : ℕ) : Function.Injective (subcubeToF2 n) := by
  intro c₁ c₂ h
  apply Subcube.verts_injective
  have hset : (subcubeToF2 n c₁ : Set (F2Vec n)) = (subcubeToF2 n c₂ : Set (F2Vec n)) :=
    congrArg (fun s : Finset (F2Vec n) ↦ (s : Set (F2Vec n))) h
  rw [coe_subcubeToF2, coe_subcubeToF2] at hset
  exact (BooleanFunction.boolFunEquivZMod2 (Fin n)).injective.image_injective hset

/-- Face inclusion on subcubes coincides with subset inclusion of `subcubeToF2`. -/
theorem subcubeToF2_subset_iff_le {n : ℕ} {c₁ c₂ : Subcube (Fin n)} :
    subcubeToF2 n c₁ ⊆ subcubeToF2 n c₂ ↔ c₁ ≤ c₂ := by
  rw [Subcube.le_iff_verts_subset, ← Finset.coe_subset, coe_subcubeToF2, coe_subcubeToF2,
    Set.image_subset_image_iff (BooleanFunction.boolFunEquivZMod2 (Fin n)).injective]

/-- The direction submodule of an axis-aligned subcube `c : Subcube (Fin n)` in `F2Vec n`. -/
def subcubeDir (n : ℕ) (c : Subcube (Fin n)) : Submodule (ZMod 2) (F2Vec n) where
  carrier := {v : F2Vec n | ∀ i b, c i = some b → v i = 0}
  zero_mem' _ _ _ := rfl
  add_mem' {v₁ v₂} hv₁ hv₂ i b hci := by
    simp [hv₁ i b hci, hv₂ i b hci]
  smul_mem' a {v} hv i b hci := by
    simp [hv i b hci]

/-- Definitional expansion of `subcubeDir`. -/
lemma subcubeDir_def (n : ℕ) (c : Subcube (Fin n)) :
    (subcubeDir n c : Set (F2Vec n)) = {v : F2Vec n | ∀ i b, c i = some b → v i = 0} := rfl

/-- Membership characterization for `subcubeDir`. -/
@[simp, grind =]
lemma mem_subcubeDir_iff {n : ℕ} {c : Subcube (Fin n)} {v : F2Vec n} :
    v ∈ subcubeDir n c ↔ ∀ i b, c i = some b → v i = 0 := Iff.rfl

private noncomputable def subcubeDirEquivFree {n : ℕ} (c : Subcube (Fin n)) :
    subcubeDir n c ≃ₗ[ZMod 2] ((Subcube.isFiniteDim_of_finite c).freeFinset → ZMod 2) where
  toFun v j := v.1 j.1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun g :=
    ⟨fun i ↦ @dite _ (i ∈ (Subcube.isFiniteDim_of_finite c).freeFinset) (Classical.propDecidable _)
      (fun hi ↦ g ⟨i, hi⟩) (fun _ ↦ 0), fun i b hci ↦ by
      have hni : i ∉ (Subcube.isFiniteDim_of_finite c).freeFinset := by
        simp [Subcube.mem_freeFinset_iff, hci]
      exact dite_eq_right hni⟩
  left_inv v := Subtype.ext <| funext fun i ↦ by
    dsimp only
    split_ifs with hi
    · rfl
    · rw [Subcube.mem_freeFinset_iff] at hi
      cases hci : c i with
      | none => exact (hi hci).elim
      | some b => exact (v.2 i b hci).symm
  right_inv g := funext fun ⟨i, hi⟩ ↦ by
    dsimp only
    exact dite_eq_left hi

/-- The $\mathrm{ZMod}\, 2$-dimension of `subcubeDir n c` equals `c.dim`. -/
theorem finrank_subcubeDir {n : ℕ} (c : Subcube (Fin n)) :
    Module.finrank (ZMod 2) (subcubeDir n c) = c.dim := by
  rw [(subcubeDirEquivFree c).finrank_eq, Module.finrank_fintype_fun_eq_card, Fintype.card_coe,
    (Subcube.isFiniteDim_of_finite c).card_freeFinset]

/-- The canonical affine subspace in `F2Vec n` corresponding to an axis-aligned subcube `c`. -/
noncomputable def subcubeToAff (n : ℕ) (c : Subcube (Fin n)) :
    AffineSubspace (ZMod 2) (F2Vec n) :=
  AffineSubspace.mk' (BooleanFunction.boolFunEquivZMod2 (Fin n) c.lowerVertex) (subcubeDir n c)

/-- Definitional expansion of `subcubeToAff`. -/
lemma subcubeToAff_def (n : ℕ) (c : Subcube (Fin n)) :
    subcubeToAff n c =
      AffineSubspace.mk' (BooleanFunction.boolFunEquivZMod2 (Fin n) c.lowerVertex)
        (subcubeDir n c) := rfl

/-- Membership in `subcubeToAff n c` coincides with membership in `subcubeToF2 n c`. -/
@[simp, grind =]
theorem mem_subcubeToAff_iff {n : ℕ} {c : Subcube (Fin n)} {x : F2Vec n} :
    x ∈ subcubeToAff n c ↔ x ∈ subcubeToF2 n c := by
  rw [subcubeToAff_def, AffineSubspace.mem_mk', vsub_eq_sub, mem_subcubeDir_iff,
    mem_subcubeToF2_iff_forall]
  refine forall_congr' fun i ↦ forall_congr' fun b ↦ imp_congr_right fun hci ↦ ?_
  have hlow : c.lowerVertex i = b := c.lowerVertex_mem_verts i b hci
  rw [Pi.sub_apply, BooleanFunction.boolFunEquivZMod2_apply, hlow, sub_eq_zero]

/-- The underlying point set of `subcubeToAff n c` equals `(subcubeToF2 n c : Set (F2Vec n))`. -/
theorem coe_subcubeToAff (n : ℕ) (c : Subcube (Fin n)) :
    (subcubeToAff n c : Set (F2Vec n)) = (subcubeToF2 n c : Set (F2Vec n)) := by
  ext x
  exact mem_subcubeToAff_iff

/-- Every `subcubeToAff n c` is nonempty. -/
theorem subcubeToAff_nonempty (n : ℕ) (c : Subcube (Fin n)) :
    (subcubeToAff n c : Set (F2Vec n)).Nonempty :=
  AffineSubspace.mk'_nonempty _ _

/-- The direction of `subcubeToAff n c` is `subcubeDir n c`. -/
@[simp]
theorem direction_subcubeToAff (n : ℕ) (c : Subcube (Fin n)) :
    (subcubeToAff n c).direction = subcubeDir n c :=
  AffineSubspace.direction_mk' _ _

/-- The dimension of `subcubeToAff n c` equals `c.dim`. -/
theorem finrank_direction_subcubeToAff (n : ℕ) (c : Subcube (Fin n)) :
    Module.finrank (ZMod 2) (subcubeToAff n c).direction = c.dim := by
  rw [direction_subcubeToAff, finrank_subcubeDir]

/-- Every $d$-subcube `c ∈ subcubeFinset n d` defines an affine $d$-flat `subcubeToAff n c ∈
affFinset n d`. -/
theorem subcubeToAff_mem_affFinset {n d : ℕ} {c : Subcube (Fin n)} (hc : c ∈ subcubeFinset n d) :
    subcubeToAff n c ∈ affFinset n d :=
  mem_affFinset.mpr ⟨subcubeToAff_nonempty n c,
    (finrank_direction_subcubeToAff n c).trans (mem_subcubeFinset.mp hc)⟩

/-- `subcubeToAff n` is injective. -/
theorem subcubeToAff_injective (n : ℕ) : Function.Injective (subcubeToAff n) := by
  intro c₁ c₂ h
  apply subcubeToF2_injective n
  ext x
  have hx : x ∈ subcubeToAff n c₁ ↔ x ∈ subcubeToAff n c₂ := by rw [h]
  simpa only [mem_subcubeToAff_iff] using hx

/-- Face order on subcubes corresponds to subspace inclusion of `subcubeToAff`. -/
theorem subcubeToAff_le_iff {n : ℕ} {c₁ c₂ : Subcube (Fin n)} :
    subcubeToAff n c₁ ≤ subcubeToAff n c₂ ↔ c₁ ≤ c₂ := by
  rw [AffineSubspace.le_def, coe_subcubeToAff, coe_subcubeToAff, Finset.coe_subset,
    subcubeToF2_subset_iff_le]

/-- A subcube `c : Subcube (Fin n)` has `2 ^ c.dim` points in `F2Vec n`. -/
theorem card_subcubeToF2 {n : ℕ} (c : Subcube (Fin n)) : (subcubeToF2 n c).card = 2 ^ c.dim := by
  classical
  have heq : subcubeToF2 n c = Finset.univ.filter (· ∈ subcubeToAff n c) := by
    ext x
    simp
  rw [heq, Finset.filter_congr_decidable, ← Fintype.card_subtype, Fintype.card_eq_nat_card]
  have hnat :=
    AffineSubspace.card_eq_pow_finrank_direction (K := ZMod 2) (subcubeToAff_nonempty n c)
  simpa [ZMod.card, finrank_direction_subcubeToAff] using hnat

/-- Every $d$-subcube `c ∈ subcubeFinset n d` has `2 ^ d` points in `F2Vec n`. -/
theorem card_subcubeToF2_of_mem {n d : ℕ} {c : Subcube (Fin n)} (hc : c ∈ subcubeFinset n d) :
    (subcubeToF2 n c).card = 2 ^ d := by
  rw [card_subcubeToF2, mem_subcubeFinset.mp hc]

end Subcubes

section Statistics

/-- The fraction $\lambda^*(n, d, s, A)$ of affine $d$-flats in `F2Vec n` intersecting `A` in
exactly `s` points (returning `0` if `affFinset n d` is empty). -/
noncomputable def flatStat (n d s : ℕ) (A : Finset (F2Vec n)) : ℝ := by
  classical
  exact (((affFinset n d).filter (fun Q ↦ (A.filter (· ∈ Q)).card = s)).card : ℝ) /
    ((affFinset n d).card : ℝ)

/-- Definitional expansion of `flatStat`. -/
lemma flatStat_def (n d s : ℕ) (A : Finset (F2Vec n)) :
    flatStat n d s A = by
      classical
      exact (((affFinset n d).filter (fun Q ↦ (A.filter (· ∈ Q)).card = s)).card : ℝ) /
        ((affFinset n d).card : ℝ) :=
  rfl

/-- Ratio formula for `flatStat` with arbitrary `DecidablePred` instances. -/
theorem flatStat_eq_div (n d s : ℕ) (A : Finset (F2Vec n))
    [∀ Q : AffineSubspace (ZMod 2) (F2Vec n), DecidablePred (· ∈ Q)]
    [DecidablePred (fun Q : AffineSubspace (ZMod 2) (F2Vec n) ↦
      (A.filter (· ∈ Q)).card = s)] :
    flatStat n d s A =
      (((affFinset n d).filter (fun Q ↦ (A.filter (· ∈ Q)).card = s)).card : ℝ) /
        ((affFinset n d).card : ℝ) := by
  classical
  unfold flatStat
  convert rfl

/-- `flatStat` is nonnegative. -/
theorem flatStat_nonneg (n d s : ℕ) (A : Finset (F2Vec n)) : 0 ≤ flatStat n d s A := by
  classical
  rw [flatStat_eq_div]
  positivity

/-- `flatStat` is at most `1`. -/
theorem flatStat_le_one (n d s : ℕ) (A : Finset (F2Vec n)) : flatStat n d s A ≤ 1 := by
  classical
  rw [flatStat_eq_div]
  rcases eq_or_ne (affFinset n d).card 0 with h0 | hpos
  · simp [h0]
  · rw [div_le_one (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hpos))]
    exact Nat.cast_le.mpr (Finset.card_filter_le _ _)

/-- Complement symmetry for `flatStat`: when `s ≤ 2 ^ d`, replacing `A` by `Aᶜ` and `s` by
`2 ^ d - s` preserves `flatStat`. -/
theorem flatStat_compl {n d s : ℕ} (hs : s ≤ 2 ^ d) (A : Finset (F2Vec n)) :
    flatStat n d (2 ^ d - s) Aᶜ = flatStat n d s A := by
  classical
  rw [flatStat_eq_div, flatStat_eq_div]
  congr 2
  refine congrArg Finset.card (Finset.filter_congr fun Q hQ ↦ ?_)
  have hpart : A.filter (· ∈ Q) ∪ Aᶜ.filter (· ∈ Q) = Finset.univ.filter (· ∈ Q) := by
    ext x
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_compl, Finset.mem_univ, true_and]
    tauto
  have hdisj : Disjoint (A.filter (· ∈ Q)) (Aᶜ.filter (· ∈ Q)) := by
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    simp only [Finset.mem_filter, Finset.mem_compl] at hx₁ hx₂
    exact hx₂.1 hx₁.1
  have hsum :
      (A.filter (· ∈ Q)).card + (Aᶜ.filter (· ∈ Q)).card = 2 ^ d := by
    rw [← Finset.card_union_of_disjoint hdisj, hpart, card_filter_mem_aff hQ]
  omega

/-- The maximum affine $d$-flat intersection fraction $\lambda^*(n, d, s)$ over all subsets
`A : Finset (F2Vec n)`. -/
noncomputable def maxFlatStat (n d s : ℕ) : ℝ :=
  (Finset.univ : Finset (Finset (F2Vec n))).sup' Finset.univ_nonempty (flatStat n d s)

/-- Definitional expansion of `maxFlatStat`. -/
lemma maxFlatStat_def (n d s : ℕ) :
    maxFlatStat n d s =
      (Finset.univ : Finset (Finset (F2Vec n))).sup' Finset.univ_nonempty (flatStat n d s) :=
  rfl

/-- Every subset `A` satisfies `flatStat n d s A ≤ maxFlatStat n d s`. -/
theorem flatStat_le_maxFlatStat (n d s : ℕ) (A : Finset (F2Vec n)) :
    flatStat n d s A ≤ maxFlatStat n d s :=
  Finset.le_sup' (flatStat n d s) (Finset.mem_univ A)

/-- There exists an extremal subset `A : Finset (F2Vec n)` achieving `maxFlatStat n d s`. -/
theorem exists_eq_maxFlatStat (n d s : ℕ) :
    ∃ A : Finset (F2Vec n), flatStat n d s A = maxFlatStat n d s := by
  obtain ⟨A, -, hA⟩ :=
    Finset.exists_mem_eq_sup' (s := (Finset.univ : Finset (Finset (F2Vec n))))
      Finset.univ_nonempty (flatStat n d s)
  exact ⟨A, hA.symm⟩

/-- Characterization of upper bounds on `maxFlatStat n d s`. -/
theorem maxFlatStat_le_iff {n d s : ℕ} {r : ℝ} :
    maxFlatStat n d s ≤ r ↔ ∀ A : Finset (F2Vec n), flatStat n d s A ≤ r := by
  rw [maxFlatStat_def, Finset.sup'_le_iff]
  simp

/-- `maxFlatStat` is nonnegative. -/
theorem maxFlatStat_nonneg (n d s : ℕ) : 0 ≤ maxFlatStat n d s :=
  (flatStat_nonneg n d s ∅).trans (flatStat_le_maxFlatStat n d s ∅)

/-- `maxFlatStat` is at most `1`. -/
theorem maxFlatStat_le_one (n d s : ℕ) : maxFlatStat n d s ≤ 1 :=
  maxFlatStat_le_iff.mpr (flatStat_le_one n d s)

/-- Complement symmetry for `maxFlatStat`: when `s ≤ 2 ^ d`,
`maxFlatStat n d (2 ^ d - s) = maxFlatStat n d s`. -/
theorem maxFlatStat_compl {n d s : ℕ} (hs : s ≤ 2 ^ d) :
    maxFlatStat n d (2 ^ d - s) = maxFlatStat n d s := by
  refine le_antisymm ?_ ?_
  · refine maxFlatStat_le_iff.mpr fun A ↦ ?_
    rw [← compl_compl A, flatStat_compl hs]
    exact flatStat_le_maxFlatStat n d s Aᶜ
  · refine maxFlatStat_le_iff.mpr fun A ↦ ?_
    rw [← flatStat_compl hs A]
    exact flatStat_le_maxFlatStat n d (2 ^ d - s) Aᶜ

/-- The asymptotic affine $d$-flat intersection statistic $\lambda^*(d, s) =
\lim_{n \to \infty} \lambda^*(n, d, s)$, defined as the infimum over `n ≥ d`. -/
noncomputable def flatLimit (d s : ℕ) : ℝ :=
  ⨅ k : ℕ, maxFlatStat (d + k) d s

/-- Definitional expansion of `flatLimit`. -/
lemma flatLimit_def (d s : ℕ) : flatLimit d s = ⨅ k : ℕ, maxFlatStat (d + k) d s := rfl

/-- The local affine $d$-flat intersection statistic $\lambda_F$ of `A` inside an affine flat
`F`, equal to the fraction of $d$-flats `Q ≤ F` intersecting `A` in `s` points. -/
noncomputable def localFlatStat (n d s : ℕ) (F : AffineSubspace (ZMod 2) (F2Vec n))
    (A : Finset (F2Vec n)) : ℝ := by
  classical
  exact (((affFinset n d).filter (fun Q ↦ Q ≤ F ∧ (A.filter (· ∈ Q)).card = s)).card : ℝ) /
    (((affFinset n d).filter (fun Q ↦ Q ≤ F)).card : ℝ)

/-- Definitional expansion of `localFlatStat`. -/
lemma localFlatStat_def (n d s : ℕ) (F : AffineSubspace (ZMod 2) (F2Vec n))
    (A : Finset (F2Vec n)) :
    localFlatStat n d s F A = by
      classical
      exact (((affFinset n d).filter (fun Q ↦ Q ≤ F ∧ (A.filter (· ∈ Q)).card = s)).card : ℝ) /
        (((affFinset n d).filter (fun Q ↦ Q ≤ F)).card : ℝ) :=
  rfl

/-- Ratio formula for `localFlatStat` with arbitrary `DecidablePred` instances. -/
theorem localFlatStat_eq_div (n d s : ℕ) (F : AffineSubspace (ZMod 2) (F2Vec n))
    (A : Finset (F2Vec n))
    [∀ Q : AffineSubspace (ZMod 2) (F2Vec n), DecidablePred (· ∈ Q)]
    [DecidablePred (fun Q : AffineSubspace (ZMod 2) (F2Vec n) ↦ Q ≤ F)]
    [DecidablePred (fun Q : AffineSubspace (ZMod 2) (F2Vec n) ↦
      Q ≤ F ∧ (A.filter (· ∈ Q)).card = s)] :
    localFlatStat n d s F A =
      (((affFinset n d).filter (fun Q ↦ Q ≤ F ∧ (A.filter (· ∈ Q)).card = s)).card : ℝ) /
        (((affFinset n d).filter (fun Q ↦ Q ≤ F)).card : ℝ) := by
  classical
  unfold localFlatStat
  convert rfl

/-- `localFlatStat` is nonnegative. -/
theorem localFlatStat_nonneg (n d s : ℕ) (F : AffineSubspace (ZMod 2) (F2Vec n))
    (A : Finset (F2Vec n)) : 0 ≤ localFlatStat n d s F A := by
  classical
  rw [localFlatStat_eq_div]
  positivity

/-- `localFlatStat` is at most `1`. -/
theorem localFlatStat_le_one (n d s : ℕ) (F : AffineSubspace (ZMod 2) (F2Vec n))
    (A : Finset (F2Vec n)) : localFlatStat n d s F A ≤ 1 := by
  classical
  rw [localFlatStat_eq_div]
  rcases eq_or_ne ((affFinset n d).filter (fun Q ↦ Q ≤ F)).card 0 with h0 | hpos
  · simp [h0]
  · rw [div_le_one (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hpos))]
    refine Nat.cast_le.mpr (Finset.card_le_card ?_)
    intro Q hQ
    simp only [Finset.mem_filter] at hQ ⊢
    exact ⟨hQ.1, hQ.2.1⟩

/-- The fraction $\lambda(n, d, s, A)$ of axis-aligned $d$-subcubes in `subcubeFinset n d`
intersecting `A` in `s` points (returning `0` if `subcubeFinset n d` is empty). -/
noncomputable def subcubeStat (n d s : ℕ) (A : Finset (F2Vec n)) : ℝ := by
  classical
  exact (((subcubeFinset n d).filter (fun c ↦ (A ∩ subcubeToF2 n c).card = s)).card : ℝ) /
    ((subcubeFinset n d).card : ℝ)

/-- Definitional expansion of `subcubeStat`. -/
lemma subcubeStat_def (n d s : ℕ) (A : Finset (F2Vec n)) :
    subcubeStat n d s A = by
      classical
      exact (((subcubeFinset n d).filter (fun c ↦ (A ∩ subcubeToF2 n c).card = s)).card : ℝ) /
        ((subcubeFinset n d).card : ℝ) :=
  rfl

/-- Ratio formula for `subcubeStat` with an arbitrary `DecidablePred` instance. -/
theorem subcubeStat_eq_div (n d s : ℕ) (A : Finset (F2Vec n))
    [DecidablePred (fun c : Subcube (Fin n) ↦ (A ∩ subcubeToF2 n c).card = s)] :
    subcubeStat n d s A =
      (((subcubeFinset n d).filter (fun c ↦ (A ∩ subcubeToF2 n c).card = s)).card : ℝ) /
        ((subcubeFinset n d).card : ℝ) := by
  classical
  unfold subcubeStat
  convert rfl

/-- `subcubeStat` is nonnegative. -/
theorem subcubeStat_nonneg (n d s : ℕ) (A : Finset (F2Vec n)) : 0 ≤ subcubeStat n d s A := by
  classical
  rw [subcubeStat_eq_div]
  positivity

/-- `subcubeStat` is at most `1`. -/
theorem subcubeStat_le_one (n d s : ℕ) (A : Finset (F2Vec n)) : subcubeStat n d s A ≤ 1 := by
  classical
  rw [subcubeStat_eq_div]
  rcases eq_or_ne (subcubeFinset n d).card 0 with h0 | hpos
  · simp [h0]
  · rw [div_le_one (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hpos))]
    exact Nat.cast_le.mpr (Finset.card_filter_le _ _)

/-- Complement symmetry for `subcubeStat`: when `s ≤ 2 ^ d`, replacing `A` by `Aᶜ` and `s` by
`2 ^ d - s` preserves `subcubeStat`. -/
theorem subcubeStat_compl {n d s : ℕ} (hs : s ≤ 2 ^ d) (A : Finset (F2Vec n)) :
    subcubeStat n d (2 ^ d - s) Aᶜ = subcubeStat n d s A := by
  classical
  rw [subcubeStat_eq_div, subcubeStat_eq_div]
  congr 2
  refine congrArg Finset.card (Finset.filter_congr fun c hc ↦ ?_)
  have hpart : (A ∩ subcubeToF2 n c) ∪ (Aᶜ ∩ subcubeToF2 n c) = subcubeToF2 n c := by
    ext x
    simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_compl]
    tauto
  have hdisj : Disjoint (A ∩ subcubeToF2 n c) (Aᶜ ∩ subcubeToF2 n c) := by
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    simp only [Finset.mem_inter, Finset.mem_compl] at hx₁ hx₂
    exact hx₂.1 hx₁.1
  have hsum :
      (A ∩ subcubeToF2 n c).card + (Aᶜ ∩ subcubeToF2 n c).card = 2 ^ d := by
    rw [← Finset.card_union_of_disjoint hdisj, hpart, card_subcubeToF2_of_mem hc]
  omega

/-- The maximum axis-aligned $d$-subcube intersection fraction $\lambda(n, d, s)$ over all
subsets `A : Finset (F2Vec n)`. -/
noncomputable def maxSubcubeStat (n d s : ℕ) : ℝ :=
  (Finset.univ : Finset (Finset (F2Vec n))).sup' Finset.univ_nonempty (subcubeStat n d s)

/-- Definitional expansion of `maxSubcubeStat`. -/
lemma maxSubcubeStat_def (n d s : ℕ) :
    maxSubcubeStat n d s =
      (Finset.univ : Finset (Finset (F2Vec n))).sup' Finset.univ_nonempty (subcubeStat n d s) :=
  rfl

/-- Every subset `A` satisfies `subcubeStat n d s A ≤ maxSubcubeStat n d s`. -/
theorem subcubeStat_le_maxSubcubeStat (n d s : ℕ) (A : Finset (F2Vec n)) :
    subcubeStat n d s A ≤ maxSubcubeStat n d s :=
  Finset.le_sup' (subcubeStat n d s) (Finset.mem_univ A)

/-- There exists an extremal subset `A : Finset (F2Vec n)` achieving `maxSubcubeStat n d s`. -/
theorem exists_eq_maxSubcubeStat (n d s : ℕ) :
    ∃ A : Finset (F2Vec n), subcubeStat n d s A = maxSubcubeStat n d s := by
  obtain ⟨A, -, hA⟩ :=
    Finset.exists_mem_eq_sup' (s := (Finset.univ : Finset (Finset (F2Vec n))))
      Finset.univ_nonempty (subcubeStat n d s)
  exact ⟨A, hA.symm⟩

/-- Characterization of upper bounds on `maxSubcubeStat n d s`. -/
theorem maxSubcubeStat_le_iff {n d s : ℕ} {r : ℝ} :
    maxSubcubeStat n d s ≤ r ↔ ∀ A : Finset (F2Vec n), subcubeStat n d s A ≤ r := by
  rw [maxSubcubeStat_def, Finset.sup'_le_iff]
  simp

/-- `maxSubcubeStat` is nonnegative. -/
theorem maxSubcubeStat_nonneg (n d s : ℕ) : 0 ≤ maxSubcubeStat n d s :=
  (subcubeStat_nonneg n d s ∅).trans (subcubeStat_le_maxSubcubeStat n d s ∅)

/-- `maxSubcubeStat` is at most `1`. -/
theorem maxSubcubeStat_le_one (n d s : ℕ) : maxSubcubeStat n d s ≤ 1 :=
  maxSubcubeStat_le_iff.mpr (subcubeStat_le_one n d s)

/-- Complement symmetry for `maxSubcubeStat`: when `s ≤ 2 ^ d`,
`maxSubcubeStat n d (2 ^ d - s) = maxSubcubeStat n d s`. -/
theorem maxSubcubeStat_compl {n d s : ℕ} (hs : s ≤ 2 ^ d) :
    maxSubcubeStat n d (2 ^ d - s) = maxSubcubeStat n d s := by
  refine le_antisymm ?_ ?_
  · refine maxSubcubeStat_le_iff.mpr fun A ↦ ?_
    rw [← compl_compl A, subcubeStat_compl hs]
    exact subcubeStat_le_maxSubcubeStat n d s Aᶜ
  · refine maxSubcubeStat_le_iff.mpr fun A ↦ ?_
    rw [← subcubeStat_compl hs A]
    exact subcubeStat_le_maxSubcubeStat n d (2 ^ d - s) Aᶜ

/-- The asymptotic axis-aligned $d$-subcube intersection statistic $\lambda(d, s) =
\lim_{n \to \infty} \lambda(n, d, s)$, defined as the infimum over `n ≥ d`. -/
noncomputable def subcubeLimit (d s : ℕ) : ℝ :=
  ⨅ k : ℕ, maxSubcubeStat (d + k) d s

/-- Definitional expansion of `subcubeLimit`. -/
lemma subcubeLimit_def (d s : ℕ) :
    subcubeLimit d s = ⨅ k : ℕ, maxSubcubeStat (d + k) d s := rfl

/-- The local subcube intersection statistic of `A` inside an axis-aligned subcube `c`, equal to
the fraction of $d$-subfaces of `c` intersecting `A` in `s` points. -/
noncomputable def localSubcubeStat (n d s : ℕ) (c : Subcube (Fin n))
    (A : Finset (F2Vec n)) : ℝ := by
  classical
  exact (((subcubeFinset n d).filter (fun e ↦ e ≤ c ∧ (A ∩ subcubeToF2 n e).card = s)).card : ℝ) /
    (((subcubeFinset n d).filter (fun e ↦ e ≤ c)).card : ℝ)

/-- Definitional expansion of `localSubcubeStat`. -/
lemma localSubcubeStat_def (n d s : ℕ) (c : Subcube (Fin n)) (A : Finset (F2Vec n)) :
    localSubcubeStat n d s c A = by
      classical
      exact (((subcubeFinset n d).filter
        (fun e ↦ e ≤ c ∧ (A ∩ subcubeToF2 n e).card = s)).card : ℝ) /
        (((subcubeFinset n d).filter (fun e ↦ e ≤ c)).card : ℝ) :=
  rfl

/-- Ratio formula for `localSubcubeStat` with arbitrary `DecidablePred` instances. -/
theorem localSubcubeStat_eq_div (n d s : ℕ) (c : Subcube (Fin n)) (A : Finset (F2Vec n))
    [DecidablePred (fun e : Subcube (Fin n) ↦ e ≤ c)]
    [DecidablePred (fun e : Subcube (Fin n) ↦ e ≤ c ∧ (A ∩ subcubeToF2 n e).card = s)] :
    localSubcubeStat n d s c A =
      (((subcubeFinset n d).filter
        (fun e ↦ e ≤ c ∧ (A ∩ subcubeToF2 n e).card = s)).card : ℝ) /
        (((subcubeFinset n d).filter (fun e ↦ e ≤ c)).card : ℝ) := by
  classical
  unfold localSubcubeStat
  convert rfl

end Statistics

end Papers.arxiv_2604_13402
