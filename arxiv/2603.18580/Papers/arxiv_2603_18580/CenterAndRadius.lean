module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Akhilesh Badra, Hemant Kumar Singh,
   "Furtherness in finite topological spaces", arXiv:2603.18580,
   https://arxiv.org/abs/2603.18580. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_18580.Furtherness
import Papers.arxiv_2603_18580.PreorderAndProduct
public import Mathlib.Data.ENat.Basic
public import Mathlib.Data.ENat.Lattice

/-!
# Center, Radius, Quasi-Center, and Quasi-Radius in Finite Topological Spaces

This module formalizes Section 4 of Akhilesh Badra and Hemant Kumar Singh,
*"Furtherness in finite topological spaces"*, `arXiv:2603.18580`.

Using the $\mathbb{N}_\infty$-valued furtherness from a point or set to a set
(`furthernessPointSet`, `furthernessSetSet`), empty-set distances evaluate to $\infty = \top$.
On a finite topological space $X$, the center `center A` consists of the points of $A$ at maximal
furtherness from the boundary $\mathrm{frontier}\,A$, and `radius A` is that maximal furtherness.
Analogous definitions using the complement $A^c$ define `quasiCenter A` and `quasiRadius A`.

## Main declarations

- `Papers.arxiv_2603_18580.furthernessPointSet`, `Papers.arxiv_2603_18580.furthernessSetSet`:
  $\mathbb{N}_\infty$-valued furtherness from points and subsets to subsets, including invariance
  under closure (`furthernessPointSet_closure`), invariance under equal minimal open
  neighborhoods (`furtherness_eq_of_nhdsKer_eq`), and non-separability at zero furtherness
  (`not_exists_disjoint_isOpen_of_furthernessSetSet_eq_zero`).
- `Papers.arxiv_2603_18580.center`, `Papers.arxiv_2603_18580.radius`: center and radius of a
  subset, nonemptiness for nonempty subsets (`center_nonempty`), characterization of clopen sets
  (`radius_eq_top_iff_isClopen`), interior/boundary criteria
  (`center_eq_self_and_radius_eq_zero_of_interior_eq_empty`,
  `center_subset_interior_and_radius_pos`, `interior_eq_empty_iff_radius_eq_zero`,
  `radius_pos_of_isOpen`), monotonicity under `interior` and `closure` (`radius_le_radius_interior`,
  `radius_le_radius_closure`), and monotonicity on open subspaces
  (`radius_le_radius_subtype_of_isOpen`).
- `Papers.arxiv_2603_18580.IsSeparatedSets`, `Papers.arxiv_2603_18580.centerShadow`,
  `Papers.arxiv_2603_18580.shadowFin`, `Papers.arxiv_2603_18580.maxIndex`: center and radius of
  binary and finite unions of separated nonclopen subsets (`radius_union_le_max`,
  `center_union_eq_of_radius_lt`, `radius_union_eq_of_radius_lt`,
  `center_union_eq_of_radius_eq`, `radius_union_eq_of_radius_eq`,
  `centerShadow_eq_empty_of_radius_le`, `radius_union_eq_of_radius_eq'`,
  `center_union_eq_union_of_radius_eq`, `radius_union_lt_of_radius_lt`,
  `radius_union_lt_of_radius_eq`, `radius_iUnion_le_iSup`, `center_iUnion_eq_of_nonempty`,
  `radius_iUnion_eq_iSup_of_nonempty`).
- `Papers.arxiv_2603_18580.quasiCenter`, `Papers.arxiv_2603_18580.quasiRadius`,
  `Papers.arxiv_2603_18580.largest_forwardBall_subset_iff`: quasi-center, quasi-radius, and the
  characterization of largest forward open balls contained in a nonempty proper subset.

## Source correspondence

- `Paper_2.2.tex` (`arXiv:2603.18580`, Section 4, lines 742–1088):
  - Set furtherness & empty sets (lines 746–771): `furthernessPointSet`, `furthernessSetSet`,
    `furthernessPointSet_empty`, `furthernessSetSet_empty_left`, `furthernessSetSet_empty_right`,
    `furthernessSetSet_eq_zero_of_inter_nonempty`, `furthernessPointSet_antitone`,
    `furthernessSetSet_antitone`.
  - Closure invariance (lines 773–778): `furthernessPointSet_closure`.
  - Remark on equal minimal open sets (lines 790–793): `furtherness_eq_of_nhdsKer_eq`.
  - Non-separability by disjoint open sets (lines 796–803):
    `not_exists_disjoint_isOpen_of_furthernessSetSet_eq_zero`.
  - Set furtherness examples (lines 759–762): `Example2.furthernessPointSet_zero_pair`,
    `Example2.furthernessSetSet_pair_zero`.
  - Center, radius, and examples (lines 816–846, 897–900): `center`, `radius`, `center_nonempty`,
    `radius_eq_furthernessPointSet`, `radius_eq_sSup_of_nonempty`, `center_eq_self_of_isClopen`,
    `radius_eq_top_iff_isClopen`, `Example1.center_pair`, `Example1.radius_pair`,
    `Example2.center_pair`, `Example2.radius_pair`, `Example2.not_continuous_furtherness`,
    `Example2.not_isClosed_center_pair`.
  - Interior criteria (lines 874–893): `center_eq_self_and_radius_eq_zero_of_interior_eq_empty`,
    `center_subset_interior_and_radius_pos`, `interior_eq_empty_iff_radius_eq_zero`,
    `radius_pos_of_isOpen`.
  - Interior/closure/open-subspace monotonicity (lines 906–917): `radius_le_radius_interior`,
    `radius_le_radius_closure`, `radius_le_radius_subtype_of_isOpen`.
  - Theorem 4.12 (lines 970–976): `IsSeparatedSets`, `centerShadow`,
    `frontier_union_of_isSeparatedSets`, `radius_union_le_max`, `center_union_eq_of_radius_lt`,
    `radius_union_eq_of_radius_lt`, `center_union_eq_of_radius_eq`,
    `radius_union_eq_of_radius_eq`, `centerShadow_eq_empty_of_radius_le`,
    `radius_union_eq_of_radius_eq'`, `center_union_eq_union_of_radius_eq`.
  - Theorem 4.13 (lines 996–1003): `radius_union_lt_of_radius_lt`,
    `radius_union_lt_of_radius_eq` (vacuous on finite spaces by
    `centerShadow_eq_empty_of_radius_le`).
  - Theorem 4.14 (lines 1029–1038): `shadowFin`, `maxIndex`, `radius_iUnion_le_iSup`,
    `center_iUnion_eq_of_nonempty`, `radius_iUnion_eq_iSup_of_nonempty`.
  - Quasi-center, quasi-radius, and largest forward balls (Theorem 4.18, lines 1049–1086):
    `quasiCenter`, `quasiRadius`, `largest_forwardBall_subset_iff`.

## Formalization Notes

- Line 917 (`arXiv:2603.18580`): the stated subspace inequality
  $\mathrm{rad}_X(A) \le \mathrm{rad}_Y(A)$ for $A \subseteq Y \subseteq X$ requires $Y$ to be
  open in $X$ (formalized here as `radius_le_radius_subtype_of_isOpen`).
- Lines 974 and 1000 (`arXiv:2603.18580`, Theorem 4.12(ii) and Theorem 4.13(ii)): on every finite
  topological space, `centerShadow_eq_empty_of_radius_le` shows that `radius A ≤ radius B` forces
  `centerShadow A B = ∅` for separated `A, B`. Thus Theorem 4.12(ii) holds unconditionally
  without its nonemptiness hypothesis (`radius_union_eq_of_radius_eq'`,
  `center_union_eq_union_of_radius_eq`), while the equal-radius strict-decrease hypotheses of
  Theorem 4.13(ii) (`radius_union_lt_of_radius_eq`) are mutually inconsistent in finite spaces
  (`not_exists_thm226_ii_witness` in `Papers.arxiv_2603_18580.Errata`).
- Lines 1084–1086 (`arXiv:2603.18580`, Theorem 4.18): in the paper, forward open balls
  $B^+(x, n)$ are indexed by positive integers ($0 < n$). In `largest_forwardBall_subset_iff`,
  the converse direction includes the positivity guard `0 < quasiRadius A` because when
  `quasiRadius A = 0` (which occurs whenever `interior A = ∅`), the degenerate radius-`0` ball
  `{y : X | (furthernessNat x y : ℕ∞) < 0} = ∅` is vacuously contained in `A` for every
  `x : X` (including `x ∉ A`), as witnessed by `largest_forwardBall_zero_counterexample` in
  `Papers.arxiv_2603_18580.Errata`.
-/

public section

open Set Filter Topology

namespace Papers.arxiv_2603_18580

/-! ### Furtherness from Points and Subsets to Subsets -/

section SetFurtherness

variable {X : Type*} [TopologicalSpace X]

/-- The $\mathbb{N}_\infty$-valued furtherness $\Psi(a, B) = \inf_{b \in B} \Psi(a, b)$ of a
point `a` from a subset `B`, evaluating to `⊤` when `B = ∅`. -/
@[expose] noncomputable def furthernessPointSet (a : X) (B : Set X) : ℕ∞ :=
  ⨅ b ∈ B, (furthernessNat a b : ℕ∞)

/-- Definitional unfolding of `furthernessPointSet`. -/
lemma furthernessPointSet_def (a : X) (B : Set X) :
    furthernessPointSet a B = ⨅ b ∈ B, (furthernessNat a b : ℕ∞) := rfl

/-- The $\mathbb{N}_\infty$-valued furtherness $\Psi(A, B) = \inf_{a \in A} \Psi(a, B)$ of a
subset `A` from a subset `B`, evaluating to `⊤` when `A = ∅` or `B = ∅`. -/
@[expose] noncomputable def furthernessSetSet (A B : Set X) : ℕ∞ :=
  ⨅ a ∈ A, furthernessPointSet a B

/-- Definitional unfolding of `furthernessSetSet`. -/
lemma furthernessSetSet_def (A B : Set X) :
    furthernessSetSet A B = ⨅ a ∈ A, furthernessPointSet a B := rfl

/-- Furtherness from any point to the empty set is `⊤`. -/
@[simp]
theorem furthernessPointSet_empty (a : X) : furthernessPointSet a ∅ = ⊤ := by
  simp [furthernessPointSet_def]

/-- Furtherness from the empty set to any subset is `⊤`. -/
@[simp]
theorem furthernessSetSet_empty_left (B : Set X) : furthernessSetSet ∅ B = ⊤ := by
  simp [furthernessSetSet_def]

/-- Furtherness from any subset to the empty set is `⊤`. -/
@[simp]
theorem furthernessSetSet_empty_right (A : Set X) : furthernessSetSet A ∅ = ⊤ := by
  simp [furthernessSetSet_def, furthernessPointSet_empty]

/-- Furtherness from a point `a` to a singleton `{b}` is `(furthernessNat a b : ℕ∞)`. -/
@[simp]
theorem furthernessPointSet_singleton (a b : X) :
    furthernessPointSet a {b} = (furthernessNat a b : ℕ∞) := by
  simp [furthernessPointSet_def]

/-- Furtherness from a singleton `{a}` to a subset `B` equals `furthernessPointSet a B`. -/
@[simp]
theorem furthernessSetSet_singleton_left (a : X) (B : Set X) :
    furthernessSetSet {a} B = furthernessPointSet a B := by
  simp [furthernessSetSet_def]

/-- Furtherness from `A` to `{b}` is the infimum of `(furthernessNat a b : ℕ∞)` over `a ∈ A`. -/
theorem furthernessSetSet_singleton_right (A : Set X) (b : X) :
    furthernessSetSet A {b} = ⨅ a ∈ A, (furthernessNat a b : ℕ∞) := by
  simp [furthernessSetSet_def]

/-- Upper bound `furthernessPointSet a B ≤ (furthernessNat a b : ℕ∞)` for `b ∈ B`. -/
theorem furthernessPointSet_le_of_mem {a b : X} {B : Set X} (hb : b ∈ B) :
    furthernessPointSet a B ≤ (furthernessNat a b : ℕ∞) :=
  biInf_le (fun x ↦ (furthernessNat a x : ℕ∞)) hb

/-- Lower bound characterization for `furthernessPointSet a B`. -/
theorem le_furthernessPointSet_iff {a : X} {B : Set X} {r : ℕ∞} :
    r ≤ furthernessPointSet a B ↔ ∀ b ∈ B, r ≤ (furthernessNat a b : ℕ∞) := by
  simp [furthernessPointSet_def]

/-- Upper bound `furthernessSetSet A B ≤ furthernessPointSet a B` for `a ∈ A`. -/
theorem furthernessSetSet_le_of_mem {a : X} {A B : Set X} (ha : a ∈ A) :
    furthernessSetSet A B ≤ furthernessPointSet a B :=
  biInf_le (fun x ↦ furthernessPointSet x B) ha

/-- Lower bound characterization for `furthernessSetSet A B`. -/
theorem le_furthernessSetSet_iff {A B : Set X} {r : ℕ∞} :
    r ≤ furthernessSetSet A B ↔ ∀ a ∈ A, r ≤ furthernessPointSet a B := by
  simp [furthernessSetSet_def]

/-- `furthernessPointSet a B = ⊤` if and only if `B = ∅`. -/
@[simp]
theorem furthernessPointSet_eq_top_iff (a : X) (B : Set X) :
    furthernessPointSet a B = ⊤ ↔ B = ∅ := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ furthernessPointSet_empty a⟩
  by_contra hne
  obtain ⟨b, hb⟩ := Set.nonempty_iff_ne_empty.mpr hne
  have hle := furthernessPointSet_le_of_mem (a := a) hb
  rw [h, top_le_iff] at hle
  exact (ENat.natCast_lt_top (furthernessNat a b)).ne hle

/-- `furthernessSetSet A B = ⊤` if and only if `A = ∅ ∨ B = ∅`. -/
@[simp]
theorem furthernessSetSet_eq_top_iff (A B : Set X) :
    furthernessSetSet A B = ⊤ ↔ A = ∅ ∨ B = ∅ := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · by_contra hne
    push Not at hne
    obtain ⟨a, ha⟩ := hne.1
    obtain ⟨b, hb⟩ := hne.2
    have hle := (furthernessSetSet_le_of_mem (B := B) ha).trans (furthernessPointSet_le_of_mem hb)
    rw [h, top_le_iff] at hle
    exact (ENat.natCast_lt_top (furthernessNat a b)).ne hle
  · rintro (rfl | rfl)
    · exact furthernessSetSet_empty_left B
    · exact furthernessSetSet_empty_right A

/-- For any nonempty subset `B`, `furthernessPointSet a B` is attained at some `b ∈ B`. -/
theorem exists_eq_furthernessPointSet_of_nonempty (a : X) {B : Set X} (hB : B.Nonempty) :
    ∃ b ∈ B, furthernessPointSet a B = (furthernessNat a b : ℕ∞) := by
  have : Nonempty B := hB.to_subtype
  obtain ⟨⟨b, hb⟩, hEq⟩ := ENat.exists_eq_iInf (fun x : B ↦ (furthernessNat a x.1 : ℕ∞))
  refine ⟨b, hb, ?_⟩
  rw [furthernessPointSet_def, iInf_subtype']
  exact hEq.symm

/-- Strict upper bound characterization `furthernessPointSet a B < r`. -/
theorem furthernessPointSet_lt_iff {a : X} {B : Set X} {r : ℕ∞} :
    furthernessPointSet a B < r ↔ ∃ b ∈ B, (furthernessNat a b : ℕ∞) < r := by
  refine ⟨fun h ↦ ?_, fun ⟨b, hb, hbr⟩ ↦ (furthernessPointSet_le_of_mem hb).trans_lt hbr⟩
  by_cases hB : B = ∅
  · subst hB; simp at h
  · obtain ⟨b, hb, hEq⟩ :=
      exists_eq_furthernessPointSet_of_nonempty a (nonempty_iff_ne_empty.mpr hB)
    exact ⟨b, hb, hEq ▸ h⟩

/-- Monotonicity (antitonicity) of `furthernessPointSet` in the target set:
`B₁ ⊆ B₂ → furthernessPointSet a B₂ ≤ furthernessPointSet a B₁`. -/
theorem furthernessPointSet_antitone (a : X) {B₁ B₂ : Set X} (h : B₁ ⊆ B₂) :
    furthernessPointSet a B₂ ≤ furthernessPointSet a B₁ :=
  le_furthernessPointSet_iff.mpr fun _ hb ↦ furthernessPointSet_le_of_mem (h hb)

/-- Monotonicity (antitonicity) of `furthernessSetSet` in both set arguments:
`A₁ ⊆ A₂ → B₁ ⊆ B₂ → furthernessSetSet A₂ B₂ ≤ furthernessSetSet A₁ B₁`. -/
theorem furthernessSetSet_antitone {A₁ A₂ B₁ B₂ : Set X} (hA : A₁ ⊆ A₂) (hB : B₁ ⊆ B₂) :
    furthernessSetSet A₂ B₂ ≤ furthernessSetSet A₁ B₁ :=
  le_furthernessSetSet_iff.mpr fun a ha ↦
    (furthernessSetSet_le_of_mem (hA ha)).trans (furthernessPointSet_antitone a hB)

/-- Furtherness from a point to a binary union equals the minimum of the two furthernesses. -/
theorem furthernessPointSet_union (a : X) (B₁ B₂ : Set X) :
    furthernessPointSet a (B₁ ∪ B₂) =
      min (furthernessPointSet a B₁) (furthernessPointSet a B₂) := by
  simp only [furthernessPointSet_def, iInf_union]

/-- Furtherness from a point to an indexed union equals the infimum of the furthernesses. -/
theorem furthernessPointSet_iUnion {ι : Sort*} (a : X) (B : ι → Set X) :
    furthernessPointSet a (⋃ i, B i) = ⨅ i, furthernessPointSet a (B i) := by
  simp only [furthernessPointSet_def, iInf_iUnion]

/-- If `a ∈ B` in a finite space, then `furthernessPointSet a B = 0`. -/
theorem furthernessPointSet_eq_zero_of_mem [Finite X] {a : X} {B : Set X} (ha : a ∈ B) :
    furthernessPointSet a B = 0 :=
  le_antisymm
    ((furthernessPointSet_le_of_mem ha).trans_eq (by rw [furthernessNat_self, Nat.cast_zero]))
    zero_le

/-- If `A` and `B` meet in a finite space, then `furthernessSetSet A B = 0`. -/
theorem furthernessSetSet_eq_zero_of_inter_nonempty [Finite X] {A B : Set X}
    (hAB : (A ∩ B).Nonempty) : furthernessSetSet A B = 0 := by
  obtain ⟨c, hcA, hcB⟩ := hAB
  exact le_antisymm
    ((furthernessSetSet_le_of_mem hcA).trans_eq (furthernessPointSet_eq_zero_of_mem hcB))
    zero_le

/-- Characterization of `0 < furthernessPointSet a B` as disjointness of `nhdsKer {a}` and `B`. -/
theorem furthernessPointSet_pos_iff [Finite X] {a : X} {B : Set X} :
    0 < furthernessPointSet a B ↔ Disjoint (nhdsKer {a}) B := by
  rw [Set.disjoint_left]
  refine ⟨fun h b hker hb ↦ ?_, fun h ↦ ?_⟩
  · have h0 : furthernessNat a b = 0 :=
      mem_nhdsKer_singleton_iff_furthernessNat_eq_zero.mp hker
    have hle := furthernessPointSet_le_of_mem (a := a) hb
    rw [h0, Nat.cast_zero] at hle
    exact (hle.trans_lt' h).false
  · by_cases hB : B.Nonempty
    · obtain ⟨b, hb, hEq⟩ := exists_eq_furthernessPointSet_of_nonempty a hB
      rw [hEq, Nat.cast_pos]
      exact Nat.pos_of_ne_zero fun h0 ↦
        h (mem_nhdsKer_singleton_iff_furthernessNat_eq_zero.mpr h0) hb
    · rw [not_nonempty_iff_eq_empty.mp hB, furthernessPointSet_empty]
      exact ENat.natCast_lt_top 0

/-- In a finite space, `furthernessSetSet A B = 0` iff some `a ∈ A` and `b ∈ B` satisfy
`furthernessNat a b = 0`. -/
theorem furthernessSetSet_eq_zero_iff {A B : Set X} :
    furthernessSetSet A B = 0 ↔ ∃ a ∈ A, ∃ b ∈ B, furthernessNat a b = 0 := by
  simp only [furthernessSetSet_def, furthernessPointSet_def, ENat.iInf_eq_zero,
    Nat.cast_eq_zero]
  exact ⟨fun ⟨a, ha, b, hb, h⟩ ↦ ⟨a, ha, b, hb, h⟩, fun ⟨a, ha, b, hb, h⟩ ↦ ⟨a, ha, b, hb, h⟩⟩

/-- In a finite space, `furthernessPointSet a (closure A) = furthernessPointSet a A`. -/
theorem furthernessPointSet_closure [Finite X] (a : X) (A : Set X) :
    furthernessPointSet a (closure A) = furthernessPointSet a A := by
  refine le_antisymm (furthernessPointSet_antitone a subset_closure) ?_
  by_cases hA : A.Nonempty
  · obtain ⟨b', hb'_cl, hEq⟩ :=
      exists_eq_furthernessPointSet_of_nonempty a (closure_nonempty_iff.mpr hA)
    rw [hEq]
    obtain ⟨a', ha'_ker, ha'_A⟩ :=
      mem_closure_iff.mp hb'_cl (nhdsKer {b'}) isOpen_nhdsKer (subset_nhdsKer (mem_singleton b'))
    have h0 : furthernessNat b' a' = 0 :=
      mem_nhdsKer_singleton_iff_furthernessNat_eq_zero.mp ha'_ker
    have htri : furthernessNat a a' ≤ furthernessNat a b' := by
      simpa [h0] using furthernessNat_triangle a a' b'
    exact (furthernessPointSet_le_of_mem ha'_A).trans (Nat.cast_le.mpr htri)
  · rw [not_nonempty_iff_eq_empty.mp hA, closure_empty]

/-- Points with identical minimal open neighborhoods have identical point and set furthernesses. -/
theorem furtherness_eq_of_nhdsKer_eq [Finite X] {x y : X} (h : nhdsKer {x} = nhdsKer {y})
    (z : X) (A : Set X) :
    furthernessNat x z = furthernessNat y z ∧
    furthernessNat z x = furthernessNat z y ∧
    furthernessPointSet x A = furthernessPointSet y A ∧
    furthernessSetSet A {x} = furthernessSetSet A {y} := by
  have hxy : furthernessNat x y = 0 :=
    mem_nhdsKer_singleton_iff_furthernessNat_eq_zero.mp (h ▸ subset_nhdsKer (mem_singleton y))
  have hyx : furthernessNat y x = 0 :=
    mem_nhdsKer_singleton_iff_furthernessNat_eq_zero.mp
      (h.symm ▸ subset_nhdsKer (mem_singleton x))
  have hL : ∀ w : X, furthernessNat x w = furthernessNat y w := fun w ↦
    le_antisymm
      (by simpa [hxy] using furthernessNat_triangle x w y)
      (by simpa [hyx] using furthernessNat_triangle y w x)
  have hR : ∀ w : X, furthernessNat w x = furthernessNat w y := fun w ↦
    le_antisymm
      (by simpa [hyx] using furthernessNat_triangle w x y)
      (by simpa [hxy] using furthernessNat_triangle w y x)
  refine ⟨hL z, hR z, ?_, ?_⟩
  · simp only [furthernessPointSet_def, hL]
  · simp only [furthernessSetSet_singleton_right, hR]

/-- If `furthernessSetSet A B = 0` in a finite space, then `A` and `B` cannot be separated by
disjoint open sets. -/
theorem not_exists_disjoint_isOpen_of_furthernessSetSet_eq_zero [Finite X] {A B : Set X}
    (h : furthernessSetSet A B = 0) :
    ¬ ∃ U V, IsOpen U ∧ IsOpen V ∧ Disjoint U V ∧ A ⊆ U ∧ B ⊆ V := by
  rintro ⟨U, V, hU, _, hUV, hAU, hBV⟩
  obtain ⟨a, haA, b, hbB, hab⟩ := furthernessSetSet_eq_zero_iff.mp h
  have hbU : b ∈ U :=
    nhdsKer_minimal (singleton_subset_iff.mpr (hAU haA)) hU
      (mem_nhdsKer_singleton_iff_furthernessNat_eq_zero.mpr hab)
  exact hUV.notMem_of_mem_left hbU (hBV hbB)

end SetFurtherness

/-! ### Center, Radius, and Interior/Boundary Criteria -/

section CenterAndRadius

variable {X : Type*} [TopologicalSpace X]

/-- The center of a subset `A` in `X`: all points of `A` at maximal furtherness from
`frontier A`. -/
@[expose] noncomputable def center (A : Set X) : Set X :=
  {a ∈ A | ∀ b ∈ A, furthernessPointSet b (frontier A) ≤ furthernessPointSet a (frontier A)}

/-- Definitional unfolding of `center`. -/
lemma center_def (A : Set X) :
    center A =
      {a ∈ A | ∀ b ∈ A, furthernessPointSet b (frontier A) ≤ furthernessPointSet a (frontier A)} :=
  rfl

/-- Membership characterization of `center A`. -/
lemma mem_center_iff {A : Set X} {a : X} :
    a ∈ center A ↔
      a ∈ A ∧ ∀ b ∈ A, furthernessPointSet b (frontier A) ≤ furthernessPointSet a (frontier A) :=
  Iff.rfl

/-- Every point of `center A` belongs to `A`. -/
lemma center_subset (A : Set X) : center A ⊆ A := fun _ ha ↦ ha.1

/-- The radius of a subset `A` in `X`: the furtherness of `center A` from `frontier A`. -/
@[expose] noncomputable def radius (A : Set X) : ℕ∞ :=
  furthernessSetSet (center A) (frontier A)

/-- Definitional unfolding of `radius`. -/
lemma radius_def (A : Set X) : radius A = furthernessSetSet (center A) (frontier A) := rfl

/-- In a finite space, the center of any nonempty subset is nonempty. -/
theorem center_nonempty [Finite X] {A : Set X} (hA : A.Nonempty) : (center A).Nonempty := by
  classical
  have hAfin : A.Finite := Set.toFinite A
  have hsne : hAfin.toFinset.Nonempty := hAfin.toFinset_nonempty.mpr hA
  obtain ⟨a, ha, hmax⟩ := hAfin.toFinset.exists_max_image
    (fun x ↦ furthernessPointSet x (frontier A)) hsne
  refine ⟨a, hAfin.mem_toFinset.mp ha, fun b hb ↦ hmax b (hAfin.mem_toFinset.mpr hb)⟩

/-- Every point `a ∈ center A` attains `radius A = furthernessPointSet a (frontier A)`. -/
theorem radius_eq_furthernessPointSet {A : Set X} {a : X} (ha : a ∈ center A) :
    radius A = furthernessPointSet a (frontier A) := by
  refine le_antisymm ?_ ?_
  · exact furthernessSetSet_le_of_mem ha
  · exact le_furthernessSetSet_iff.mpr fun b hb ↦ hb.2 a ha.1

/-- For any nonempty subset `A` of a finite space, `radius A` equals the supremum of
`furthernessPointSet a (frontier A)` over `a ∈ A`. -/
theorem radius_eq_sSup_of_nonempty [Finite X] {A : Set X} (hA : A.Nonempty) :
    radius A = sSup ((fun a ↦ furthernessPointSet a (frontier A)) '' A) := by
  obtain ⟨a, ha⟩ := center_nonempty hA
  rw [radius_eq_furthernessPointSet ha]
  refine le_antisymm (le_sSup ⟨a, ha.1, rfl⟩) (sSup_le ?_)
  rintro _ ⟨b, hb, rfl⟩
  exact ha.2 b hb

/-- Every point `a ∈ A` satisfies `furthernessPointSet a (frontier A) ≤ radius A` in a finite
space. -/
theorem furthernessPointSet_frontier_le_radius [Finite X] {A : Set X} {a : X} (ha : a ∈ A) :
    furthernessPointSet a (frontier A) ≤ radius A := by
  obtain ⟨c, hc⟩ := center_nonempty ⟨a, ha⟩
  rw [radius_eq_furthernessPointSet hc]
  exact hc.2 a ha

/-- In a finite space, `a ∈ center A` iff `a ∈ A` and `furthernessPointSet a (frontier A)`
equals `radius A`. -/
theorem mem_center_iff_eq_radius [Finite X] {A : Set X} {a : X} :
    a ∈ center A ↔ a ∈ A ∧ furthernessPointSet a (frontier A) = radius A :=
  ⟨fun ha ↦ ⟨ha.1, (radius_eq_furthernessPointSet ha).symm⟩,
    fun ⟨haA, ha_eq⟩ ↦ ⟨haA, fun _ hb ↦ ha_eq ▸ furthernessPointSet_frontier_le_radius hb⟩⟩

/-- In a finite space, any `a ∈ A \ center A` has `furthernessPointSet a (frontier A) < radius A`.
-/
theorem furthernessPointSet_frontier_lt_radius [Finite X] {A : Set X} {a : X} (haA : a ∈ A)
    (ha_not : a ∉ center A) : furthernessPointSet a (frontier A) < radius A :=
  lt_of_le_of_ne (furthernessPointSet_frontier_le_radius haA)
    fun hEq ↦ ha_not (mem_center_iff_eq_radius.mpr ⟨haA, hEq⟩)

/-- For a clopen subset `A`, `center A = A`. -/
theorem center_eq_self_of_isClopen {A : Set X} (hA : IsClopen A) : center A = A := by
  ext a
  simp only [mem_center_iff, hA.frontier_eq, furthernessPointSet_empty, le_refl, implies_true,
    and_true]

/-- In a finite space, `radius A = ⊤` if and only if `A` is clopen. -/
theorem radius_eq_top_iff_isClopen [Finite X] {A : Set X} : radius A = ⊤ ↔ IsClopen A := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · by_cases hA : A.Nonempty
    · obtain ⟨a, ha⟩ := center_nonempty hA
      rw [radius_eq_furthernessPointSet ha, furthernessPointSet_eq_top_iff,
        ← isClopen_iff_frontier_eq_empty] at h
      exact h
    · rw [not_nonempty_iff_eq_empty.mp hA]
      exact isClopen_empty
  · rw [radius_def, h.frontier_eq, furthernessSetSet_empty_right]

/-- In a finite space, a nonclopen subset has finite radius `radius A < ⊤`. -/
theorem radius_lt_top_of_not_isClopen [Finite X] {A : Set X} (hA : ¬ IsClopen A) :
    radius A < ⊤ :=
  lt_top_iff_ne_top.mpr (radius_eq_top_iff_isClopen.not.mpr hA)

/-- Any nonclopen subset is nonempty. -/
lemma nonempty_of_not_isClopen {A : Set X} (hA : ¬ IsClopen A) : A.Nonempty := by
  by_contra h
  exact hA (not_nonempty_iff_eq_empty.mp h ▸ isClopen_empty)

/-- In a finite space, if `A` is nonempty and `interior A = ∅`, then `center A = A` and
`radius A = 0`. -/
theorem center_eq_self_and_radius_eq_zero_of_interior_eq_empty [Finite X] {A : Set X}
    (hAne : A.Nonempty) (hInt : interior A = ∅) : center A = A ∧ radius A = 0 := by
  have hsub : A ⊆ frontier A := by
    rw [frontier, hInt, sdiff_empty]
    exact subset_closure
  have hzero : ∀ a ∈ A, furthernessPointSet a (frontier A) = 0 :=
    fun a ha ↦ furthernessPointSet_eq_zero_of_mem (hsub ha)
  have hcent : center A = A := by
    ext a
    simp only [mem_center_iff, and_iff_left_iff_imp]
    intro ha b hb
    rw [hzero b hb, hzero a ha]
  obtain ⟨a, ha⟩ := hAne
  have hrad : radius A = 0 := by
    rw [radius_eq_furthernessPointSet (hcent ▸ ha), hzero a ha]
  exact ⟨hcent, hrad⟩

/-- In a finite space, if `interior A` is nonempty, then `center A ⊆ interior A` and
`0 < radius A`. -/
theorem center_subset_interior_and_radius_pos [Finite X] {A : Set X}
    (hInt : (interior A).Nonempty) : center A ⊆ interior A ∧ 0 < radius A := by
  obtain ⟨x, hx⟩ := hInt
  have hdisj : Disjoint (nhdsKer {x}) (frontier A) := by
    rw [Set.disjoint_left]
    intro y hy_ker hy_fr
    exact hy_fr.2 (nhdsKer_minimal (singleton_subset_iff.mpr hx) isOpen_interior hy_ker)
  have hpos_x : 0 < furthernessPointSet x (frontier A) :=
    furthernessPointSet_pos_iff.mpr hdisj
  have hpos_rad : 0 < radius A :=
    hpos_x.trans_le (furthernessPointSet_frontier_le_radius (interior_subset hx))
  refine ⟨fun a ha ↦ ?_, hpos_rad⟩
  by_contra ha_not
  have ha_fr : a ∈ frontier A := ⟨subset_closure ha.1, ha_not⟩
  have h0 : furthernessPointSet a (frontier A) = 0 := furthernessPointSet_eq_zero_of_mem ha_fr
  have hr0 : radius A = 0 := (radius_eq_furthernessPointSet ha).trans h0
  exact (hr0 ▸ hpos_rad).false

/-- For a nonempty subset `A` of a finite space, `interior A = ∅ ↔ radius A = 0`. -/
theorem interior_eq_empty_iff_radius_eq_zero [Finite X] {A : Set X} (hAne : A.Nonempty) :
    interior A = ∅ ↔ radius A = 0 := by
  refine ⟨fun hInt ↦ (center_eq_self_and_radius_eq_zero_of_interior_eq_empty hAne hInt).2,
    fun h0 ↦ ?_⟩
  by_contra hne
  have hpos := (center_subset_interior_and_radius_pos (nonempty_iff_ne_empty.mpr hne)).2
  exact (h0 ▸ hpos).false

/-- Every open subset of a finite space has strictly positive radius. -/
theorem radius_pos_of_isOpen [Finite X] {A : Set X} (hA : IsOpen A) : 0 < radius A := by
  by_cases hAne : A.Nonempty
  · rw [← hA.interior_eq] at hAne
    exact (center_subset_interior_and_radius_pos hAne).2
  · rw [not_nonempty_iff_eq_empty.mp hAne, radius_def, frontier_empty,
      furthernessSetSet_empty_right]
    exact ENat.natCast_lt_top 0

/-- In a finite space, `radius A ≤ radius (interior A)`. -/
theorem radius_le_radius_interior [Finite X] (A : Set X) : radius A ≤ radius (interior A) := by
  by_cases hInt : (interior A).Nonempty
  · obtain ⟨hsub, _⟩ := center_subset_interior_and_radius_pos hInt
    obtain ⟨a, ha⟩ := center_nonempty (hInt.mono interior_subset)
    rw [radius_eq_furthernessPointSet ha]
    exact (furthernessPointSet_antitone a frontier_interior_subset).trans
      (furthernessPointSet_frontier_le_radius (hsub ha))
  · have hInt_eq : interior A = ∅ := not_nonempty_iff_eq_empty.mp hInt
    have htop : radius (∅ : Set X) = ⊤ := by
      simp [radius_def, frontier_empty, furthernessSetSet_empty_right]
    rw [hInt_eq, htop]
    exact le_top

/-- In a finite space, `radius A ≤ radius (closure A)`. -/
theorem radius_le_radius_closure [Finite X] (A : Set X) : radius A ≤ radius (closure A) := by
  by_cases hAne : A.Nonempty
  · obtain ⟨a, ha⟩ := center_nonempty hAne
    rw [radius_eq_furthernessPointSet ha]
    exact (furthernessPointSet_antitone a frontier_closure_subset).trans
      (furthernessPointSet_frontier_le_radius (subset_closure ha.1))
  · have hA_eq : A = ∅ := not_nonempty_iff_eq_empty.mp hAne
    rw [hA_eq, closure_empty]

section OpenSubtype

private structure PartialOpenSeq (x : X) (k : ℕ) where
  sets : Fin (k + 1) → Set X
  isOpen : ∀ j, IsOpen (sets j)
  zero_eq : sets 0 = nhdsKer {x}
  ssubset : ∀ j : Fin k, sets j.castSucc ⊂ sets j.succ
  isCover : ∀ j : Fin k, ∀ V : Set X, IsOpen V → sets j.castSucc ⊆ V →
    V ⊆ sets j.succ → V = sets j.castSucc ∨ V = sets j.succ

private def PartialOpenSeq.snoc {x : X} {k : ℕ}
    (p : PartialOpenSeq x k) {V : Set X} (hV : IsOpen V)
    (hss : p.sets ⟨k, Nat.lt_succ_self k⟩ ⊂ V)
    (hcov : ∀ W : Set X, IsOpen W → p.sets ⟨k, Nat.lt_succ_self k⟩ ⊆ W →
      W ⊆ V → W = p.sets ⟨k, Nat.lt_succ_self k⟩ ∨ W = V) :
    PartialOpenSeq x (k + 1) where
  sets j := if h : j.val ≤ k then p.sets ⟨j.val, Nat.lt_succ_of_le h⟩ else V
  isOpen j := by
    split_ifs with h
    · exact p.isOpen _
    · exact hV
  zero_eq := by
    split_ifs with h
    · exact p.zero_eq
    · exfalso; exact h (Nat.zero_le k)
  ssubset j := by
    split_ifs with h1 h2
    · exact p.ssubset ⟨j.val, by change j.val + 1 ≤ k at h2; omega⟩
    · have hj_eq : j.val = k := by
        change j.val ≤ k at h1; change ¬ (j.val + 1 ≤ k) at h2; omega
      have hfin : (⟨j.castSucc.val, Nat.lt_succ_of_le h1⟩ : Fin (k + 1)) =
          ⟨k, Nat.lt_succ_self k⟩ := Fin.ext hj_eq
      rw [hfin]
      exact hss
    · exfalso; change ¬ (j.val ≤ k) at h1; omega
    · exfalso; change ¬ (j.val ≤ k) at h1; omega
  isCover j W hW ha hb := by
    split_ifs at ha hb ⊢ with h1 h2
    · exact p.isCover ⟨j.val, by change j.val + 1 ≤ k at h2; omega⟩ W hW ha hb
    · have hj_eq : j.val = k := by
        change j.val ≤ k at h1; change ¬ (j.val + 1 ≤ k) at h2; omega
      have hfin : (⟨j.castSucc.val, Nat.lt_succ_of_le h1⟩ : Fin (k + 1)) =
          ⟨k, Nat.lt_succ_self k⟩ := Fin.ext hj_eq
      rw [hfin] at ha ⊢
      exact hcov W hW ha hb
    · exfalso; change ¬ (j.val ≤ k) at h1; omega
    · exfalso; change ¬ (j.val ≤ k) at h1; omega

private lemma exists_nestedOpenSeq_extending [Finite X] {x : X} :
    ∀ (m : ℕ) (k : ℕ) (p : PartialOpenSeq x k),
      (Set.univ \ p.sets ⟨k, Nat.lt_succ_self k⟩).ncard = m →
      ∃ (seq : NestedOpenSeq X x) (hk : k < seq.len + 1),
        ∀ j : Fin (k + 1), seq.sets ⟨j.val, Nat.lt_of_lt_of_le j.isLt hk⟩ = p.sets j := by
  classical
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro k p hm
    by_cases htop : p.sets ⟨k, Nat.lt_succ_self k⟩ = Set.univ
    · refine ⟨{
        len := k
        sets := p.sets
        isOpen := p.isOpen
        zero_eq := p.zero_eq
        last_eq := htop
        ssubset := p.ssubset
        isCover := p.isCover }, Nat.lt_succ_self k, fun j ↦ rfl⟩
    · have hss_univ : p.sets ⟨k, Nat.lt_succ_self k⟩ ⊂ Set.univ :=
        ssubset_iff_subset_ne.mpr ⟨subset_univ _, htop⟩
      let 𝒮 : Set (Set X) := {V : Set X | IsOpen V ∧ p.sets ⟨k, Nat.lt_succ_self k⟩ ⊂ V}
      have hS_fin : 𝒮.Finite := Set.toFinite 𝒮
      let F : Finset (Set X) := hS_fin.toFinset
      have hUF : Set.univ ∈ F := hS_fin.mem_toFinset.mpr ⟨isOpen_univ, hss_univ⟩
      obtain ⟨V, hVF, hVmin⟩ := F.exists_min_image Set.ncard ⟨Set.univ, hUF⟩
      obtain ⟨hV_open, hpV⟩ := hS_fin.mem_toFinset.mp hVF
      have hcov : ∀ W : Set X, IsOpen W → p.sets ⟨k, Nat.lt_succ_self k⟩ ⊆ W →
          W ⊆ V → W = p.sets ⟨k, Nat.lt_succ_self k⟩ ∨ W = V := by
        intro W hW hpW hWV
        by_contra hne
        push Not at hne
        have hWF : W ∈ F := hS_fin.mem_toFinset.mpr
          ⟨hW, ssubset_iff_subset_ne.mpr ⟨hpW, Ne.symm hne.1⟩⟩
        have hle : V.ncard ≤ W.ncard := hVmin W hWF
        have hlt : W.ncard < V.ncard :=
          Set.ncard_lt_ncard (ssubset_iff_subset_ne.mpr ⟨hWV, hne.2⟩) (Set.toFinite V)
        omega
      let p' := p.snoc hV_open hpV hcov
      have hp'_last : p'.sets ⟨k + 1, Nat.lt_succ_self (k + 1)⟩ = V := by
        change (if h : k + 1 ≤ k then p.sets _ else V) = V
        split_ifs with h
        · omega
        · rfl
      obtain ⟨a, haV, ha_not⟩ := Set.exists_of_ssubset hpV
      have hss_sdiff : Set.univ \ V ⊂ Set.univ \ p.sets ⟨k, Nat.lt_succ_self k⟩ := by
        refine ssubset_iff_subset_ne.mpr ⟨sdiff_subset_sdiff_right hpV.subset, fun hEq ↦ ?_⟩
        have ha_mem : a ∈ Set.univ \ V := hEq.symm ▸ ⟨trivial, ha_not⟩
        exact ha_mem.2 haV
      have hm_lt : (Set.univ \ p'.sets ⟨k + 1, Nat.lt_succ_self (k + 1)⟩).ncard < m := by
        rw [hp'_last, ← hm]
        exact Set.ncard_lt_ncard hss_sdiff (Set.toFinite _)
      obtain ⟨seq, hk1, hseq⟩ := ih _ hm_lt (k + 1) p' rfl
      have hk : k < seq.len + 1 := Nat.lt_of_succ_lt hk1
      refine ⟨seq, hk, fun j ↦ ?_⟩
      have hcast := hseq j.castSucc
      change seq.sets ⟨j.val, Nat.lt_of_lt_of_le j.isLt hk⟩ =
        (if h : j.castSucc.val ≤ k then p.sets ⟨j.castSucc.val, Nat.lt_succ_of_le h⟩ else V)
        at hcast
      split_ifs at hcast with hle
      · exact hcast
      · exfalso; exact hle (Nat.lt_succ_iff.mp j.isLt)

private lemma furthernessNat_le_subtype_of_isOpen [Finite X] {Y : Set X} (hY : IsOpen Y)
    (a b : Y) : furthernessNat a.1 b.1 ≤ furthernessNat a b := by
  set k := furthernessNat a b
  obtain ⟨seq, hk, hb⟩ :=
    exists_nestedOpenSeq_mem_of_furthernessNat_eq (rfl : furthernessNat a b = k)
  have hzero : Subtype.val '' (nhdsKer ({a} : Set Y)) = nhdsKer {a.1} := by
    refine Subset.antisymm ?_ ?_
    · rw [image_subset_iff]
      exact nhdsKer_minimal (singleton_subset_iff.mpr (subset_nhdsKer (mem_singleton a.1)))
        (isOpen_nhdsKer.preimage continuous_subtype_val)
    · exact nhdsKer_minimal (singleton_subset_iff.mpr ⟨a, subset_nhdsKer (mem_singleton a), rfl⟩)
        (hY.isOpenEmbedding_subtypeVal.isOpenMap _ isOpen_nhdsKer)
  let p : PartialOpenSeq a.1 k :=
    { sets j := Subtype.val '' seq.sets ⟨j.val, Nat.lt_of_lt_of_le j.isLt hk⟩
      isOpen j := hY.isOpenEmbedding_subtypeVal.isOpenMap _ (seq.isOpen _)
      zero_eq := by
        change Subtype.val '' seq.sets 0 = nhdsKer {a.1}
        rw [seq.zero_eq, hzero]
      ssubset j := by
        have hss := seq.ssubset ⟨j.val, by omega⟩
        exact Subtype.val_injective.image_strictMono hss
      isCover j V hV h1 h2 := by
        have hVY : V ⊆ range (Subtype.val : Y → X) :=
          h2.trans (image_subset_range _ _)
        have hpre_eq : Subtype.val '' (Subtype.val ⁻¹' V) = V :=
          image_preimage_eq_iff.mpr hVY
        have hsub1 : seq.sets ⟨j.val, by omega⟩ ⊆ Subtype.val ⁻¹' V :=
          (image_subset_image_iff Subtype.val_injective).mp (by rw [hpre_eq]; exact h1)
        have hsub2 : Subtype.val ⁻¹' V ⊆ seq.sets ⟨j.val + 1, by omega⟩ :=
          (image_subset_image_iff Subtype.val_injective).mp (by rw [hpre_eq]; exact h2)
        rcases seq.isCover ⟨j.val, by omega⟩ _ (hV.preimage continuous_subtype_val)
            hsub1 hsub2 with hEq | hEq
        · left; rw [← hpre_eq, hEq]; rfl
        · right; rw [← hpre_eq, hEq]; rfl }
  obtain ⟨seqX, hkX, hseqX⟩ := exists_nestedOpenSeq_extending _ k p rfl
  have hbX : b.1 ∈ seqX.sets ⟨k, hkX⟩ := by
    rw [hseqX ⟨k, Nat.lt_succ_self k⟩]
    exact ⟨b, hb, rfl⟩
  exact furthernessNat_le_of_mem seqX hbX

end OpenSubtype

/-- Monotonicity of radius under passing to an open subspace: if `Y` is open in a finite space
`X` and `A ⊆ Y`, then `radius A ≤ radius ((Subtype.val : Y → X) ⁻¹' A)`. -/
theorem radius_le_radius_subtype_of_isOpen [Finite X] {Y : Set X} (hY : IsOpen Y)
    {A : Set X} (hAY : A ⊆ Y) : radius A ≤ radius ((Subtype.val : Y → X) ⁻¹' A) := by
  let A' : Set Y := (Subtype.val : Y → X) ⁻¹' A
  by_cases hAne : A.Nonempty
  · obtain ⟨a, ha⟩ := center_nonempty hAne
    let a' : Y := ⟨a, hAY ha.1⟩
    have ha' : a' ∈ A' := ha.1
    rw [radius_eq_furthernessPointSet ha]
    refine (le_furthernessPointSet_iff.mpr fun b' hb' ↦ ?_).trans
      (furthernessPointSet_frontier_le_radius ha')
    have hb'_fr : b'.1 ∈ frontier A := by
      refine ⟨?_, fun hb'_int ↦ hb'.2 ?_⟩
      · have hcl := image_closure_subset_closure_image (s := A') continuous_subtype_val
          ⟨b', hb'.1, rfl⟩
        exact closure_mono (image_preimage_subset Subtype.val A) hcl
      · exact interior_maximal (preimage_mono interior_subset)
          (isOpen_interior.preimage continuous_subtype_val) hb'_int
    exact (furthernessPointSet_le_of_mem hb'_fr).trans
      (Nat.cast_le.mpr (furthernessNat_le_subtype_of_isOpen hY a' b'))
  · have hA_eq : A = ∅ := not_nonempty_iff_eq_empty.mp hAne
    simp only [hA_eq, preimage_empty, radius_def, frontier_empty, furthernessSetSet_empty_right,
      le_rfl]

end CenterAndRadius

/-! ### Examples and Non-Closedness of the Center -/

section Examples

namespace Example1

open scoped Example1

private lemma interior_pair : interior ({1, 2} : Set (Fin 3)) = ∅ := by
  refine eq_empty_iff_forall_notMem.mpr fun x hx ↦ ?_
  rcases isOpen_iff.mp (isOpen_interior (s := ({1, 2} : Set (Fin 3)))) with h | h | h
  · rw [h] at hx; exact hx
  · have hsub := h ▸ interior_subset (s := ({1, 2} : Set (Fin 3)))
    have h0 : (0 : Fin 3) ∈ ({1, 2} : Set (Fin 3)) := hsub trivial
    simp at h0
  · have hsub := h ▸ interior_subset (s := ({1, 2} : Set (Fin 3)))
    have h0 : (0 : Fin 3) ∈ ({1, 2} : Set (Fin 3)) := hsub (by simp)
    simp at h0

/-- In the three-point space `example1Topology`, the center of `{1, 2}` is `{1, 2}`. -/
theorem center_pair : center ({1, 2} : Set (Fin 3)) = {1, 2} :=
  (center_eq_self_and_radius_eq_zero_of_interior_eq_empty ⟨1, by simp⟩ interior_pair).1

/-- In the three-point space `example1Topology`, the radius of `{1, 2}` is `0`. -/
theorem radius_pair : radius ({1, 2} : Set (Fin 3)) = 0 :=
  (center_eq_self_and_radius_eq_zero_of_interior_eq_empty ⟨1, by simp⟩ interior_pair).2

end Example1

namespace Example2

open scoped Example2

private lemma frontier_pair : frontier ({0, 2} : Set (Fin 4)) = {1, 2} := by
  have hInt : interior ({0, 2} : Set (Fin 4)) = {0} := by
    refine Subset.antisymm (fun x hx ↦ ?_) ?_
    · have hOpen := isOpen_interior (s := ({0, 2} : Set (Fin 4)))
      have hsub : interior ({0, 2} : Set (Fin 4)) ⊆ {0, 2} := interior_subset
      have hx_mem : x ∈ ({0, 2} : Set (Fin 4)) := hsub hx
      rcases hx_mem with rfl | rfl
      · rfl
      · exfalso
        have h1 : (1 : Fin 4) ∈ interior ({0, 2} : Set (Fin 4)) := (hOpen.2 hx).2.1
        have h1_mem : (1 : Fin 4) ∈ ({0, 2} : Set (Fin 4)) := hsub h1
        simp at h1_mem
    · exact interior_maximal (singleton_subset_iff.mpr (by simp))
        (isOpen_iff.mpr (Or.inr (Or.inr (Or.inl rfl))))
  have hCl : closure ({0, 2} : Set (Fin 4)) = {0, 1, 2} := by
    have hclosed : IsClosed ({0, 1, 2} : Set (Fin 4)) := by
      rw [← isOpen_compl_iff]
      have hcompl : ({0, 1, 2} : Set (Fin 4))ᶜ = {3} := by
        ext x
        have hx : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := by omega
        rcases hx with rfl | rfl | rfl | rfl <;> simp
      rw [hcompl]
      exact isOpen_iff.mpr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
    refine Subset.antisymm (closure_minimal (by intro x hx; rcases hx with rfl | rfl <;> simp)
        hclosed) ?_
    intro x hx
    rcases hx with rfl | rfl | rfl
    · exact subset_closure (by simp)
    · rw [mem_closure_iff]
      intro U hU h1U
      exact ⟨0, hU.1 h1U, by simp⟩
    · exact subset_closure (by simp)
  rw [frontier, hCl, hInt]
  ext x
  have hx : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := by omega
  rcases hx with rfl | rfl | rfl | rfl <;> simp

private lemma furthernessPointSet_zero_frontier :
    furthernessPointSet (0 : Fin 4) (frontier ({0, 2} : Set (Fin 4))) = 1 := by
  rw [frontier_pair]
  have h12 : ({1, 2} : Set (Fin 4)) = {1} ∪ {2} := rfl
  rw [h12, furthernessPointSet_union, furthernessPointSet_singleton,
    furthernessPointSet_singleton, furthernessNat_zero_one, furthernessNat_zero_two]
  decide

private lemma furthernessPointSet_two_frontier :
    furthernessPointSet (2 : Fin 4) (frontier ({0, 2} : Set (Fin 4))) = 0 := by
  rw [frontier_pair]
  exact furthernessPointSet_eq_zero_of_mem (by simp)

/-- In the four-point space `example2Topology`, the center of `{0, 2}` is `{0}`. -/
theorem center_pair : center ({0, 2} : Set (Fin 4)) = {0} := by
  ext x
  simp only [mem_center_iff, mem_insert_iff, mem_singleton_iff]
  constructor
  · rintro ⟨rfl | rfl, hmax⟩
    · rfl
    · have hle := hmax 0 (by simp)
      rw [furthernessPointSet_zero_frontier, furthernessPointSet_two_frontier] at hle
      exact absurd hle (by decide)
  · rintro rfl
    refine ⟨Or.inl rfl, ?_⟩
    rintro b (rfl | rfl)
    · exact le_rfl
    · rw [furthernessPointSet_zero_frontier, furthernessPointSet_two_frontier]
      exact zero_le

/-- In the four-point space `example2Topology`, the radius of `{0, 2}` is `1`. -/
theorem radius_pair : radius ({0, 2} : Set (Fin 4)) = 1 := by
  have h0 : (0 : Fin 4) ∈ center ({0, 2} : Set (Fin 4)) := by rw [center_pair]; rfl
  rw [radius_eq_furthernessPointSet h0, furthernessPointSet_zero_frontier]

/-- In `example2Topology`, `center {0, 2} = {0}` is not closed in the subspace `{0, 2}`. -/
theorem not_isClosed_center_pair :
    ¬ IsClosed
      ((Subtype.val : ({0, 2} : Set (Fin 4)) → Fin 4) ⁻¹' center ({0, 2} : Set (Fin 4))) := by
  rw [center_pair, ← isOpen_compl_iff, isOpen_induced_iff]
  rintro ⟨U, hU, hEq⟩
  have h2_mem : (⟨2, by simp⟩ : ({0, 2} : Set (Fin 4))) ∈
      ((Subtype.val : ({0, 2} : Set (Fin 4)) → Fin 4) ⁻¹' ({0} : Set (Fin 4)))ᶜ := by
    simp
  have h0_not : (⟨0, by simp⟩ : ({0, 2} : Set (Fin 4))) ∉
      ((Subtype.val : ({0, 2} : Set (Fin 4)) → Fin 4) ⁻¹' ({0} : Set (Fin 4)))ᶜ := by
    simp
  rw [← hEq] at h2_mem h0_not
  exact h0_not (hU.2 h2_mem).1

/-- In `example2Topology`, `furthernessPointSet 0 {1, 2} = 1`. -/
theorem furthernessPointSet_zero_pair :
    furthernessPointSet (0 : Fin 4) ({1, 2} : Set (Fin 4)) = 1 := by
  have h12 : ({1, 2} : Set (Fin 4)) = {1} ∪ {2} := rfl
  rw [h12, furthernessPointSet_union, furthernessPointSet_singleton,
    furthernessPointSet_singleton, furthernessNat_zero_one, furthernessNat_zero_two]
  decide

/-- In `example2Topology`, `furthernessSetSet {1, 2} {0} = 0` even though `{1, 2}` and `{0}` are
disjoint. -/
theorem furthernessSetSet_pair_zero :
    furthernessSetSet ({1, 2} : Set (Fin 4)) ({0} : Set (Fin 4)) = 0 := by
  refine le_antisymm ((furthernessSetSet_le_of_mem (a := (1 : Fin 4)) (by simp)).trans_eq ?_)
    zero_le
  rw [furthernessPointSet_singleton, furthernessNat_one_zero, Nat.cast_zero]

/-- In `example2Topology`, the furtherness map `Fin 4 × Fin 4 → ℝ` is not continuous. -/
theorem not_continuous_furtherness :
    ¬ Continuous (fun p : Fin 4 × Fin 4 ↦ furtherness p.1 p.2) := by
  intro hcont
  have h1 : Continuous (fun x : Fin 4 ↦ furtherness x 1) :=
    hcont.comp (continuous_id.prodMk continuous_const)
  have hopen : IsOpen ((fun x : Fin 4 ↦ furtherness x 1) ⁻¹' Iio (1 / 2 : ℝ)) :=
    isOpen_Iio.preimage h1
  have hmem1 : (1 : Fin 4) ∈ (fun x : Fin 4 ↦ furtherness x 1) ⁻¹' Iio (1 / 2 : ℝ) := by
    simp [furtherness_self]
  have hmem0 : (0 : Fin 4) ∈ (fun x : Fin 4 ↦ furtherness x 1) ⁻¹' Iio (1 / 2 : ℝ) := by
    rcases isOpen_iff.mp hopen with hEq | hEq | hEq | hEq | hEq | hEq | hEq <;>
      rw [hEq] at hmem1 ⊢ <;> simp at hmem1 ⊢
  change furtherness (0 : Fin 4) 1 < (1 / 2 : ℝ) at hmem0
  rw [furtherness_def, furthernessNat_zero_one, Nat.cast_one] at hmem0
  norm_num at hmem0

end Example2

end Examples

/-! ### Center and Radius of Unions of Separated Subsets -/

section UnionCenterAndRadius

variable {X : Type*} [TopologicalSpace X]

/-- Two subsets `A` and `B` of `X` are separated if `closure A` is disjoint from `B` and
`A` is disjoint from `closure B`. -/
@[expose] def IsSeparatedSets (A B : Set X) : Prop :=
  Disjoint (closure A) B ∧ Disjoint A (closure B)

/-- Definitional unfolding of `IsSeparatedSets`. -/
lemma isSeparatedSets_def (A B : Set X) :
    IsSeparatedSets A B = (Disjoint (closure A) B ∧ Disjoint A (closure B)) := rfl

/-- Characterization of `IsSeparatedSets`. -/
@[simp, grind =]
lemma isSeparatedSets_iff {A B : Set X} :
    IsSeparatedSets A B ↔ Disjoint (closure A) B ∧ Disjoint A (closure B) := Iff.rfl

/-- Symmetry of `IsSeparatedSets`. -/
theorem IsSeparatedSets.symm {A B : Set X} (h : IsSeparatedSets A B) : IsSeparatedSets B A :=
  ⟨h.2.symm, h.1.symm⟩

/-- The shadow subset `centerShadow A B` of `center A` (denoted $\tilde{A}$): points of `center A`
whose furtherness to `frontier B` is strictly less than `radius A`. -/
@[expose] noncomputable def centerShadow (A B : Set X) : Set X :=
  {a ∈ center A | furthernessPointSet a (frontier B) < radius A}

/-- Definitional unfolding of `centerShadow`. -/
lemma centerShadow_def (A B : Set X) :
    centerShadow A B = {a ∈ center A | furthernessPointSet a (frontier B) < radius A} := rfl

/-- Membership characterization of `centerShadow`. -/
lemma mem_centerShadow_iff {A B : Set X} {a : X} :
    a ∈ centerShadow A B ↔ a ∈ center A ∧ furthernessPointSet a (frontier B) < radius A :=
  Iff.rfl

/-- Every element of `centerShadow A B` lies in `center A`. -/
lemma centerShadow_subset (A B : Set X) : centerShadow A B ⊆ center A := fun _ ha ↦ ha.1

/-- For separated subsets `A` and `B`, `frontier (A ∪ B) = frontier A ∪ frontier B`. -/
theorem frontier_union_of_isSeparatedSets {A B : Set X} (hsep : IsSeparatedSets A B) :
    frontier (A ∪ B) = frontier A ∪ frontier B := by
  refine Subset.antisymm ?_ ?_
  · refine (frontier_union_subset A B).trans ?_
    exact union_subset
      (inter_subset_left.trans subset_union_left)
      (inter_subset_right.trans subset_union_right)
  · have hside : ∀ S T : Set X, IsSeparatedSets S T → frontier S ⊆ frontier (S ∪ T) := by
      intro S T hST x hx
      refine ⟨closure_mono subset_union_left hx.1, fun hx_int ↦ hx.2 ?_⟩
      have hx_ST : x ∈ S ∪ T := interior_subset hx_int
      have hx_not_T : x ∉ T := hST.1.notMem_of_mem_left hx.1
      have hx_S : x ∈ S := hx_ST.resolve_right hx_not_T
      have hx_not_clT : x ∉ closure T := hST.2.notMem_of_mem_left hx_S
      refine interior_maximal (fun y hy ↦ ?_) (isOpen_interior.inter isClosed_closure.isOpen_compl)
        ⟨hx_int, hx_not_clT⟩
      exact (interior_subset hy.1).resolve_right fun hyT ↦ hy.2 (subset_closure hyT)
    exact union_subset (hside A B hsep)
      ((hside B A hsep.symm).trans (by rw [union_comm]))

private lemma furthernessPointSet_union_frontier_eq_of_mem_diff {A B : Set X}
    (hsep : IsSeparatedSets A B) {a : X} (ha : a ∈ center A \ centerShadow A B) :
    furthernessPointSet a (frontier (A ∪ B)) = radius A := by
  have hge : radius A ≤ furthernessPointSet a (frontier B) := by
    by_contra hlt'
    push Not at hlt'
    exact ha.2 ⟨ha.1, hlt'⟩
  rw [frontier_union_of_isSeparatedSets hsep, furthernessPointSet_union,
    ← radius_eq_furthernessPointSet ha.1]
  exact min_eq_left hge

private lemma furthernessPointSet_union_frontier_lt_of_not [Finite X] {A B : Set X}
    (hsep : IsSeparatedSets A B) (hleBA : radius B ≤ radius A) {x : X} (hx : x ∈ A ∪ B)
    (hxA_not : x ∉ center A \ centerShadow A B)
    (hxB_not : radius B = radius A → x ∉ center B \ centerShadow B A) :
    furthernessPointSet x (frontier (A ∪ B)) < radius A := by
  rw [frontier_union_of_isSeparatedSets hsep, furthernessPointSet_union]
  rcases hx with hxA | hxB
  · by_cases hx_cent : x ∈ center A
    · have hx_sh : x ∈ centerShadow A B := by
        by_contra hx_nsh
        exact hxA_not ⟨hx_cent, hx_nsh⟩
      exact min_lt_of_right_lt hx_sh.2
    · exact min_lt_of_left_lt (furthernessPointSet_frontier_lt_radius hxA hx_cent)
  · rcases lt_or_eq_of_le hleBA with hlt | heq
    · exact min_lt_of_right_lt ((furthernessPointSet_frontier_le_radius hxB).trans_lt hlt)
    · by_cases hx_cent : x ∈ center B
      · have hx_sh : x ∈ centerShadow B A := by
          by_contra hx_nsh
          exact hxB_not heq ⟨hx_cent, hx_nsh⟩
        exact min_lt_of_left_lt (heq ▸ hx_sh.2)
      · exact min_lt_of_right_lt (heq ▸ furthernessPointSet_frontier_lt_radius hxB hx_cent)

/-- Radius of the union of two separated nonclopen subsets is bounded above by the maximum of
their radii. -/
theorem radius_union_le_max [Finite X] {A B : Set X} (hA : ¬ IsClopen A) (hB : ¬ IsClopen B)
    (hsep : IsSeparatedSets A B) : radius (A ∪ B) ≤ max (radius A) (radius B) := by
  have hAne : A.Nonempty := nonempty_of_not_isClopen hA
  have hBne : B.Nonempty := nonempty_of_not_isClopen hB
  have hABne : (A ∪ B).Nonempty := hAne.mono subset_union_left
  rw [radius_eq_sSup_of_nonempty hABne, frontier_union_of_isSeparatedSets hsep]
  refine sSup_le ?_
  rintro _ ⟨x, hxA | hxB, rfl⟩
  · dsimp only
    rw [furthernessPointSet_union]
    exact min_le_of_left_le
      ((furthernessPointSet_frontier_le_radius hxA).trans (le_max_left _ _))
  · obtain ⟨c, hc⟩ := center_nonempty hBne
    have hleB : furthernessPointSet x (frontier B) ≤ radius B := by
      rw [radius_eq_furthernessPointSet hc]
      exact hc.2 x hxB
    dsimp only
    rw [furthernessPointSet_union]
    exact min_le_of_right_le (hleB.trans (le_max_right _ _))

/-- First case of the union theorem: if `radius B < radius A` and
`center A \ centerShadow A B` is nonempty, then `radius (A ∪ B) = radius A`. -/
theorem radius_union_eq_of_radius_lt [Finite X] {A B : Set X}
    (hA : ¬ IsClopen A) (hB : ¬ IsClopen B) (hsep : IsSeparatedSets A B)
    (hlt : radius B < radius A) (hne : (center A \ centerShadow A B).Nonempty) :
    radius (A ∪ B) = radius A := by
  obtain ⟨a, ha⟩ := hne
  refine le_antisymm ((radius_union_le_max hA hB hsep).trans (max_le le_rfl hlt.le)) ?_
  rw [← furthernessPointSet_union_frontier_eq_of_mem_diff hsep ha]
  exact furthernessPointSet_frontier_le_radius (Or.inl ha.1.1)

/-- First case of the union theorem: if `radius B < radius A` and
`center A \ centerShadow A B` is nonempty, then `center (A ∪ B) = center A \ centerShadow A B`. -/
theorem center_union_eq_of_radius_lt [Finite X] {A B : Set X}
    (hA : ¬ IsClopen A) (hB : ¬ IsClopen B) (hsep : IsSeparatedSets A B)
    (hlt : radius B < radius A) (hne : (center A \ centerShadow A B).Nonempty) :
    center (A ∪ B) = center A \ centerShadow A B := by
  have hrad := radius_union_eq_of_radius_lt hA hB hsep hlt hne
  ext x
  rw [mem_center_iff_eq_radius, hrad]
  refine ⟨fun ⟨hx, hEq⟩ ↦ ?_, fun hx ↦ ⟨Or.inl hx.1.1,
    furthernessPointSet_union_frontier_eq_of_mem_diff hsep hx⟩⟩
  by_contra hx_not
  have hlt_x := furthernessPointSet_union_frontier_lt_of_not hsep hlt.le hx hx_not
    (fun heq ↦ absurd heq hlt.ne)
  exact (hlt_x.ne hEq).elim

/-- Second case of the union theorem: if `radius A = radius B` and
`(center A \ centerShadow A B) ∪ (center B \ centerShadow B A)` is nonempty, then
`radius (A ∪ B) = radius A`. -/
theorem radius_union_eq_of_radius_eq [Finite X] {A B : Set X}
    (hA : ¬ IsClopen A) (hB : ¬ IsClopen B) (hsep : IsSeparatedSets A B)
    (heq : radius A = radius B)
    (hne : ((center A \ centerShadow A B) ∪ (center B \ centerShadow B A)).Nonempty) :
    radius (A ∪ B) = radius A := by
  refine le_antisymm ((radius_union_le_max hA hB hsep).trans (by rw [heq, max_self])) ?_
  obtain ⟨a, ha | ha⟩ := hne
  · rw [← furthernessPointSet_union_frontier_eq_of_mem_diff hsep ha]
    exact furthernessPointSet_frontier_le_radius (Or.inl ha.1.1)
  · rw [heq, ← furthernessPointSet_union_frontier_eq_of_mem_diff hsep.symm ha, union_comm]
    exact furthernessPointSet_frontier_le_radius (Or.inr ha.1.1)

/-- Second case of the union theorem: if `radius A = radius B` and
`(center A \ centerShadow A B) ∪ (center B \ centerShadow B A)` is nonempty, then it equals
`center (A ∪ B)`. -/
theorem center_union_eq_of_radius_eq [Finite X] {A B : Set X}
    (hA : ¬ IsClopen A) (hB : ¬ IsClopen B) (hsep : IsSeparatedSets A B)
    (heq : radius A = radius B)
    (hne : ((center A \ centerShadow A B) ∪ (center B \ centerShadow B A)).Nonempty) :
    center (A ∪ B) = (center A \ centerShadow A B) ∪ (center B \ centerShadow B A) := by
  have hrad := radius_union_eq_of_radius_eq hA hB hsep heq hne
  ext x
  rw [mem_center_iff_eq_radius, hrad]
  constructor
  · rintro ⟨hx, hEq⟩
    by_contra hx_not
    have hxA_not : x ∉ center A \ centerShadow A B := fun h ↦ hx_not (Or.inl h)
    have hxB_not : radius B = radius A → x ∉ center B \ centerShadow B A :=
      fun _ h ↦ hx_not (Or.inr h)
    have hlt_x := furthernessPointSet_union_frontier_lt_of_not hsep heq.symm.le hx hxA_not hxB_not
    exact hlt_x.ne hEq
  · rintro (hx | hx)
    · exact ⟨Or.inl hx.1.1, furthernessPointSet_union_frontier_eq_of_mem_diff hsep hx⟩
    · refine ⟨Or.inr hx.1.1, ?_⟩
      rw [union_comm, furthernessPointSet_union_frontier_eq_of_mem_diff hsep.symm hx, heq]

private lemma radius_le_furthernessNat_of_mem_frontier [Finite X] {A B : Set X}
    (hB : ¬ IsClopen B) (hsep : IsSeparatedSets A B) (hle : radius A ≤ radius B)
    {a y : X} (ha : a ∈ center A) (ha_int : a ∈ interior A) (hy : y ∈ frontier B) :
    radius A ≤ (furthernessNat a y : ℕ∞) := by
  by_cases hdisj : Disjoint (nhdsKer {y}) (nhdsKer {a})
  · have hdisjQ : Disjoint (nhdsKer {SeparationQuotient.mk y})
        (nhdsKer {SeparationQuotient.mk a}) := by
      rw [Set.disjoint_left]
      intro q hqy hqa
      obtain ⟨z, rfl⟩ := SeparationQuotient.surjective_mk q
      rw [mem_nhdsKer_singleton, SeparationQuotient.isInducing_mk.specializes_iff,
        ← mem_nhdsKer_singleton] at hqy hqa
      exact hdisj.notMem_of_mem_left hqy hqa
    obtain ⟨b, hb⟩ := center_nonempty (nonempty_of_not_isClopen hB)
    have hba : furthernessNat b y ≤ furthernessNat a y := by
      rw [furthernessNat_eq_ncard_sdiff_separationQuotient,
        furthernessNat_eq_ncard_sdiff_separationQuotient, hdisjQ.sdiff_eq_left]
      have : Finite (SeparationQuotient X) :=
        Finite.of_surjective _ SeparationQuotient.surjective_mk
      exact Set.ncard_le_ncard Set.sdiff_subset (Set.toFinite _)
    refine hle.trans ?_
    rw [radius_eq_furthernessPointSet hb]
    exact (furthernessPointSet_le_of_mem hy).trans (Nat.cast_le.mpr hba)
  · obtain ⟨z, hzy, hza⟩ := Set.not_disjoint_iff.mp hdisj
    have hz_int : z ∈ interior A :=
      nhdsKer_minimal (singleton_subset_iff.mpr ha_int) isOpen_interior hza
    have hzA : z ∈ A := interior_subset hz_int
    have hy_clA : y ∈ closure A := by
      rw [mem_closure_iff]
      intro U hUo hyU
      exact ⟨z, nhdsKer_minimal (singleton_subset_iff.mpr hyU) hUo hzy, hzA⟩
    have hy_notA : y ∉ A := hsep.2.notMem_of_mem_right hy.1
    have hy_frA : y ∈ frontier A := ⟨hy_clA, fun hy_int ↦ hy_notA (interior_subset hy_int)⟩
    rw [radius_eq_furthernessPointSet ha]
    exact furthernessPointSet_le_of_mem hy_frA

/-- In a finite topological space, if `A` and `B` are separated with `radius A ≤ radius B`, then
the shadow `centerShadow A B` is empty. -/
theorem centerShadow_eq_empty_of_radius_le [Finite X] {A B : Set X}
    (hsep : IsSeparatedSets A B) (hle : radius A ≤ radius B) :
    centerShadow A B = ∅ := by
  refine eq_empty_iff_forall_notMem.mpr fun a ⟨ha_cent, ha_lt⟩ ↦ ?_
  have hfrB_ne : frontier B ≠ ∅ := by
    intro hfr
    rw [hfr, furthernessPointSet_empty] at ha_lt
    exact not_lt_of_ge le_top ha_lt
  have hB : ¬ IsClopen B := isClopen_iff_frontier_eq_empty.not.mpr hfrB_ne
  have hradA_ne_top : radius A ≠ ⊤ := (hle.trans_lt (radius_lt_top_of_not_isClopen hB)).ne
  have hA : ¬ IsClopen A := radius_eq_top_iff_isClopen.not.mp hradA_ne_top
  have hAne : A.Nonempty := nonempty_of_not_isClopen hA
  have hradA_pos : 0 < radius A := zero_le.trans_lt ha_lt
  have hIntA : (interior A).Nonempty :=
    nonempty_iff_ne_empty.mpr ((interior_eq_empty_iff_radius_eq_zero hAne).not.mpr hradA_pos.ne')
  have ha_int : a ∈ interior A := (center_subset_interior_and_radius_pos hIntA).1 ha_cent
  have hle_pt : radius A ≤ furthernessPointSet a (frontier B) :=
    le_furthernessPointSet_iff.mpr fun y hy ↦
      radius_le_furthernessNat_of_mem_frontier hB hsep hle ha_cent ha_int hy
  exact ha_lt.not_ge hle_pt

/-- Unconditional equal-radius union formula for radii: in a finite topological space, if `A` and
`B` are separated nonclopen subsets with `radius A = radius B`, then `radius (A ∪ B) = radius A`
(without requiring a separate nonemptiness hypothesis on the unshadowed centers). -/
theorem radius_union_eq_of_radius_eq' [Finite X] {A B : Set X}
    (hA : ¬ IsClopen A) (hB : ¬ IsClopen B) (hsep : IsSeparatedSets A B)
    (heq : radius A = radius B) : radius (A ∪ B) = radius A := by
  have hshA : centerShadow A B = ∅ := centerShadow_eq_empty_of_radius_le hsep heq.le
  have hshB : centerShadow B A = ∅ := centerShadow_eq_empty_of_radius_le hsep.symm heq.symm.le
  have hne : ((center A \ centerShadow A B) ∪ (center B \ centerShadow B A)).Nonempty := by
    rw [hshA, hshB, sdiff_empty, sdiff_empty]
    exact (center_nonempty (nonempty_of_not_isClopen hA)).mono subset_union_left
  exact radius_union_eq_of_radius_eq hA hB hsep heq hne

/-- Unconditional equal-radius union formula for centers: in a finite topological space, if `A`
and `B` are separated nonclopen subsets with `radius A = radius B`, then
`center (A ∪ B) = center A ∪ center B` (since both shadows vanish by
`centerShadow_eq_empty_of_radius_le`). -/
theorem center_union_eq_union_of_radius_eq [Finite X] {A B : Set X}
    (hA : ¬ IsClopen A) (hB : ¬ IsClopen B) (hsep : IsSeparatedSets A B)
    (heq : radius A = radius B) : center (A ∪ B) = center A ∪ center B := by
  have hshA : centerShadow A B = ∅ := centerShadow_eq_empty_of_radius_le hsep heq.le
  have hshB : centerShadow B A = ∅ := centerShadow_eq_empty_of_radius_le hsep.symm heq.symm.le
  have hne : ((center A \ centerShadow A B) ∪ (center B \ centerShadow B A)).Nonempty := by
    rw [hshA, hshB, sdiff_empty, sdiff_empty]
    exact (center_nonempty (nonempty_of_not_isClopen hA)).mono subset_union_left
  simpa [hshA, hshB] using center_union_eq_of_radius_eq hA hB hsep heq hne

/-- Strict decrease of union radius when `radius B < radius A` (which implies `¬ IsClopen B`) and
`center A \ centerShadow A B = ∅`. -/
theorem radius_union_lt_of_radius_lt [Finite X] {A B : Set X}
    (hA : ¬ IsClopen A) (hsep : IsSeparatedSets A B)
    (hlt : radius B < radius A) (he : center A \ centerShadow A B = ∅) :
    radius (A ∪ B) < radius A := by
  have hAne : A.Nonempty := nonempty_of_not_isClopen hA
  obtain ⟨x, hx⟩ := center_nonempty (hAne.mono subset_union_left : (A ∪ B).Nonempty)
  rw [radius_eq_furthernessPointSet hx]
  refine furthernessPointSet_union_frontier_lt_of_not hsep hlt.le hx.1 ?_
    (fun heq ↦ absurd heq hlt.ne)
  intro hmem
  rw [he] at hmem
  exact hmem

/-- Strict decrease of union radius when `¬ IsClopen A`, `radius A = radius B` (which implies
`¬ IsClopen B`), and `(center A \ centerShadow A B) ∪ (center B \ centerShadow B A) = ∅`.
Note: in every finite topological space `X`, these hypotheses are mutually inconsistent because
`centerShadow_eq_empty_of_radius_le` forces `centerShadow A B = ∅` while `center A` is nonempty
(see `not_exists_thm226_ii_witness` in `Errata`), so this implication holds vacuously. -/
theorem radius_union_lt_of_radius_eq [Finite X] {A B : Set X}
    (hA : ¬ IsClopen A) (hsep : IsSeparatedSets A B)
    (heq : radius A = radius B)
    (he : (center A \ centerShadow A B) ∪ (center B \ centerShadow B A) = ∅) :
    radius (A ∪ B) < radius A := by
  have hAne : A.Nonempty := nonempty_of_not_isClopen hA
  obtain ⟨x, hx⟩ := center_nonempty (hAne.mono subset_union_left : (A ∪ B).Nonempty)
  rw [radius_eq_furthernessPointSet hx]
  refine furthernessPointSet_union_frontier_lt_of_not hsep heq.symm.le hx.1 ?_ ?_
  · intro hmem
    have hmem' : x ∈ (center A \ centerShadow A B) ∪ (center B \ centerShadow B A) := Or.inl hmem
    rw [he] at hmem'
    exact hmem'
  · intro _ hmem
    have hmem' : x ∈ (center A \ centerShadow A B) ∪ (center B \ centerShadow B A) := Or.inr hmem
    rw [he] at hmem'
    exact hmem'

/-- The shadow subset $\tilde{A}_j$ of `center (A j)` for a finite family `A : Fin n → Set X`:
points of `center (A j)` whose furtherness to some other `frontier (A i)` is strictly below
`radius (A j)`. -/
@[expose] noncomputable def shadowFin {n : ℕ} (A : Fin n → Set X) (j : Fin n) : Set X :=
  {a ∈ center (A j) | ∃ i : Fin n, i ≠ j ∧ furthernessPointSet a (frontier (A i)) < radius (A j)}

/-- Definitional unfolding of `shadowFin`. -/
lemma shadowFin_def {n : ℕ} (A : Fin n → Set X) (j : Fin n) :
    shadowFin A j =
      {a ∈ center (A j) |
        ∃ i : Fin n, i ≠ j ∧ furthernessPointSet a (frontier (A i)) < radius (A j)} :=
  rfl

/-- Membership characterization of `shadowFin`. -/
lemma mem_shadowFin_iff {n : ℕ} {A : Fin n → Set X} {j : Fin n} {a : X} :
    a ∈ shadowFin A j ↔
      a ∈ center (A j) ∧
        ∃ i : Fin n, i ≠ j ∧ furthernessPointSet a (frontier (A i)) < radius (A j) :=
  Iff.rfl

/-- The index set `maxIndex A` (modeling $M$): indices `j` maximizing `radius (A j)` for which
`center (A j) \ shadowFin A j` is nonempty. -/
@[expose] noncomputable def maxIndex {n : ℕ} (A : Fin n → Set X) : Set (Fin n) :=
  {j : Fin n | radius (A j) = (⨆ i : Fin n, radius (A i)) ∧
    (center (A j) \ shadowFin A j).Nonempty}

/-- Definitional unfolding of `maxIndex`. -/
lemma maxIndex_def {n : ℕ} (A : Fin n → Set X) :
    maxIndex A =
      {j : Fin n | radius (A j) = (⨆ i : Fin n, radius (A i)) ∧
        (center (A j) \ shadowFin A j).Nonempty} :=
  rfl

/-- Membership characterization of `maxIndex`. -/
lemma mem_maxIndex_iff {n : ℕ} {A : Fin n → Set X} {j : Fin n} :
    j ∈ maxIndex A ↔
      radius (A j) = (⨆ i : Fin n, radius (A i)) ∧
        (center (A j) \ shadowFin A j).Nonempty :=
  Iff.rfl

/-- For a finite family of pairwise separated subsets, the frontier of the union equals the union
of the frontiers. -/
theorem frontier_iUnion_of_pairwise_isSeparatedSets {n : ℕ} {A : Fin n → Set X}
    (hsep : Pairwise fun i j ↦ IsSeparatedSets (A i) (A j)) :
    frontier (⋃ i, A i) = ⋃ i, frontier (A i) := by
  classical
  have hfinset : ∀ (s : Finset (Fin n)),
      frontier (⋃ i ∈ s, A i) = ⋃ i ∈ s, frontier (A i) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.set_biUnion_insert, Finset.set_biUnion_insert, ← ih]
      refine frontier_union_of_isSeparatedSets ⟨?_, ?_⟩
      · rw [Set.disjoint_iUnion₂_right]
        intro j hj
        exact (hsep (fun hEq ↦ by subst hEq; exact ha hj)).1
      · rw [s.closure_biUnion A]
        rw [Set.disjoint_iUnion₂_right]
        intro j hj
        exact (hsep (fun hEq ↦ by subst hEq; exact ha hj)).2
  simpa using hfinset Finset.univ

private lemma furthernessPointSet_iUnion_frontier_eq_of_mem {n : ℕ} {A : Fin n → Set X}
    (hsep : Pairwise fun i j ↦ IsSeparatedSets (A i) (A j))
    {a : X} (ha : a ∈ ⋃ j ∈ maxIndex A, center (A j) \ shadowFin A j) :
    furthernessPointSet a (frontier (⋃ i, A i)) = ⨆ i, radius (A i) := by
  obtain ⟨j, hj, ha_cent, ha_not⟩ := mem_iUnion₂.mp ha
  rw [frontier_iUnion_of_pairwise_isSeparatedSets hsep, furthernessPointSet_iUnion]
  refine le_antisymm ?_ (le_iInf fun i ↦ ?_)
  · exact (iInf_le _ j).trans_eq ((radius_eq_furthernessPointSet ha_cent).symm.trans hj.1)
  · by_cases hij : i = j
    · subst hij
      rw [← radius_eq_furthernessPointSet ha_cent, hj.1]
    · have hle : radius (A j) ≤ furthernessPointSet a (frontier (A i)) := by
        by_contra hlt
        push Not at hlt
        exact ha_not ⟨ha_cent, i, hij, hlt⟩
      rw [← hj.1]
      exact hle

/-- Radius of a finite union of pairwise separated nonclopen subsets is bounded above by the
supremum of their radii. -/
theorem radius_iUnion_le_iSup [Finite X] {n : ℕ} (hn : 0 < n) {A : Fin n → Set X}
    (hnc : ∀ i, ¬ IsClopen (A i)) (hsep : Pairwise fun i j ↦ IsSeparatedSets (A i) (A j)) :
    radius (⋃ i, A i) ≤ ⨆ i, radius (A i) := by
  let i₀ : Fin n := ⟨0, hn⟩
  have hne : (⋃ i, A i).Nonempty :=
    (nonempty_of_not_isClopen (hnc i₀)).mono (subset_iUnion A i₀)
  rw [radius_eq_sSup_of_nonempty hne, frontier_iUnion_of_pairwise_isSeparatedSets hsep]
  refine sSup_le ?_
  rintro _ ⟨a, ha, rfl⟩
  obtain ⟨k, hak⟩ := mem_iUnion.mp ha
  dsimp only
  rw [furthernessPointSet_iUnion]
  exact (iInf_le _ k).trans
    ((furthernessPointSet_frontier_le_radius hak).trans (le_iSup (fun i ↦ radius (A i)) k))

/-- If `⋃ j ∈ maxIndex A, center (A j) \ shadowFin A j` is nonempty, then
`radius (⋃ i, A i) = ⨆ i, radius (A i)`. -/
theorem radius_iUnion_eq_iSup_of_nonempty [Finite X] {n : ℕ} (hn : 0 < n) {A : Fin n → Set X}
    (hnc : ∀ i, ¬ IsClopen (A i)) (hsep : Pairwise fun i j ↦ IsSeparatedSets (A i) (A j))
    (hne : (⋃ j ∈ maxIndex A, center (A j) \ shadowFin A j).Nonempty) :
    radius (⋃ i, A i) = ⨆ i, radius (A i) := by
  refine le_antisymm (radius_iUnion_le_iSup hn hnc hsep) ?_
  obtain ⟨a, ha⟩ := hne
  obtain ⟨j, _, ha_j, _⟩ := mem_iUnion₂.mp ha
  rw [← furthernessPointSet_iUnion_frontier_eq_of_mem hsep ha]
  exact furthernessPointSet_frontier_le_radius (mem_iUnion.mpr ⟨j, ha_j.1⟩)

/-- If `⋃ j ∈ maxIndex A, center (A j) \ shadowFin A j` is nonempty, then it equals
`center (⋃ i, A i)`. -/
theorem center_iUnion_eq_of_nonempty [Finite X] {n : ℕ} (hn : 0 < n) {A : Fin n → Set X}
    (hnc : ∀ i, ¬ IsClopen (A i)) (hsep : Pairwise fun i j ↦ IsSeparatedSets (A i) (A j))
    (hne : (⋃ j ∈ maxIndex A, center (A j) \ shadowFin A j).Nonempty) :
    center (⋃ i, A i) = ⋃ j ∈ maxIndex A, center (A j) \ shadowFin A j := by
  have hrad := radius_iUnion_eq_iSup_of_nonempty hn hnc hsep hne
  ext x
  rw [mem_center_iff_eq_radius, hrad]
  constructor
  · rintro ⟨hx, hEq⟩
    by_contra hx_not
    obtain ⟨j, hxj⟩ := mem_iUnion.mp hx
    have hlt_x : furthernessPointSet x (frontier (⋃ i, A i)) < ⨆ i, radius (A i) := by
      rw [frontier_iUnion_of_pairwise_isSeparatedSets hsep, furthernessPointSet_iUnion]
      rcases lt_or_eq_of_le (le_iSup (fun i ↦ radius (A i)) j) with hlt | heq
      · exact (iInf_le _ j).trans_lt ((furthernessPointSet_frontier_le_radius hxj).trans_lt hlt)
      · by_cases hx_cent : x ∈ center (A j)
        · have hx_sh : x ∈ shadowFin A j := by
            by_contra hx_nsh
            exact hx_not (mem_iUnion₂.mpr ⟨j, ⟨heq, ⟨x, hx_cent, hx_nsh⟩⟩, hx_cent, hx_nsh⟩)
          obtain ⟨i, _, hlt_i⟩ := hx_sh.2
          exact (iInf_le _ i).trans_lt (hlt_i.trans_eq heq)
        · exact (iInf_le _ j).trans_lt
            ((furthernessPointSet_frontier_lt_radius hxj hx_cent).trans_eq heq)
    exact hlt_x.ne hEq
  · intro hx
    obtain ⟨j, _, hx_j, _⟩ := mem_iUnion₂.mp hx
    exact ⟨mem_iUnion.mpr ⟨j, hx_j.1⟩, furthernessPointSet_iUnion_frontier_eq_of_mem hsep hx⟩

end UnionCenterAndRadius

/-! ### Quasi-Center and Quasi-Radius -/

section QuasiCenterAndQuasiRadius

variable {X : Type*} [TopologicalSpace X]

/-- The quasi-center of a subset `A` in `X`: all points of `A` at maximal furtherness from
the complement `Aᶜ`. -/
@[expose] noncomputable def quasiCenter (A : Set X) : Set X :=
  {a ∈ A | ∀ b ∈ A, furthernessPointSet b Aᶜ ≤ furthernessPointSet a Aᶜ}

/-- Definitional unfolding of `quasiCenter`. -/
lemma quasiCenter_def (A : Set X) :
    quasiCenter A = {a ∈ A | ∀ b ∈ A, furthernessPointSet b Aᶜ ≤ furthernessPointSet a Aᶜ} :=
  rfl

/-- Membership characterization of `quasiCenter A`. -/
lemma mem_quasiCenter_iff {A : Set X} {a : X} :
    a ∈ quasiCenter A ↔
      a ∈ A ∧ ∀ b ∈ A, furthernessPointSet b Aᶜ ≤ furthernessPointSet a Aᶜ :=
  Iff.rfl

/-- Every point of `quasiCenter A` belongs to `A`. -/
lemma quasiCenter_subset (A : Set X) : quasiCenter A ⊆ A := fun _ ha ↦ ha.1

/-- The quasi-radius of a subset `A` in `X`: the furtherness of `quasiCenter A` from `Aᶜ`. -/
@[expose] noncomputable def quasiRadius (A : Set X) : ℕ∞ :=
  furthernessSetSet (quasiCenter A) Aᶜ

/-- Definitional unfolding of `quasiRadius`. -/
lemma quasiRadius_def (A : Set X) : quasiRadius A = furthernessSetSet (quasiCenter A) Aᶜ := rfl

/-- In a finite space, the quasi-center of any nonempty subset is nonempty. -/
theorem quasiCenter_nonempty [Finite X] {A : Set X} (hA : A.Nonempty) :
    (quasiCenter A).Nonempty := by
  classical
  have hAfin : A.Finite := Set.toFinite A
  have hsne : hAfin.toFinset.Nonempty := hAfin.toFinset_nonempty.mpr hA
  obtain ⟨a, ha, hmax⟩ := hAfin.toFinset.exists_max_image
    (fun x ↦ furthernessPointSet x Aᶜ) hsne
  refine ⟨a, hAfin.mem_toFinset.mp ha, fun b hb ↦ hmax b (hAfin.mem_toFinset.mpr hb)⟩

/-- Every point `a ∈ quasiCenter A` attains `quasiRadius A = furthernessPointSet a Aᶜ`. -/
theorem quasiRadius_eq_furthernessPointSet {A : Set X} {a : X} (ha : a ∈ quasiCenter A) :
    quasiRadius A = furthernessPointSet a Aᶜ := by
  refine le_antisymm ?_ ?_
  · exact furthernessSetSet_le_of_mem ha
  · exact le_furthernessSetSet_iff.mpr fun b hb ↦ hb.2 a ha.1

/-- For any nonempty subset `A` of a finite space, `quasiRadius A` equals the supremum of
`furthernessPointSet a Aᶜ` over `a ∈ A`. -/
theorem quasiRadius_eq_sSup_of_nonempty [Finite X] {A : Set X} (hA : A.Nonempty) :
    quasiRadius A = sSup ((fun a ↦ furthernessPointSet a Aᶜ) '' A) := by
  obtain ⟨a, ha⟩ := quasiCenter_nonempty hA
  rw [quasiRadius_eq_furthernessPointSet ha]
  refine le_antisymm (le_sSup ⟨a, ha.1, rfl⟩) (sSup_le ?_)
  rintro _ ⟨b, hb, rfl⟩
  exact ha.2 b hb

/-- Every point `a ∈ A` satisfies `furthernessPointSet a Aᶜ ≤ quasiRadius A` in a finite space. -/
theorem furthernessPointSet_compl_le_quasiRadius [Finite X] {A : Set X} {a : X} (ha : a ∈ A) :
    furthernessPointSet a Aᶜ ≤ quasiRadius A := by
  obtain ⟨c, hc⟩ := quasiCenter_nonempty ⟨a, ha⟩
  rw [quasiRadius_eq_furthernessPointSet hc]
  exact hc.2 a ha

/-- For a nonempty proper subset `A` of a finite space, `quasiRadius A ≠ ⊤`. -/
theorem quasiRadius_ne_top [Finite X] {A : Set X} (hAne : A.Nonempty) (hAc : Aᶜ.Nonempty) :
    quasiRadius A ≠ ⊤ := by
  obtain ⟨a, ha⟩ := quasiCenter_nonempty hAne
  rw [quasiRadius_eq_furthernessPointSet ha, ne_eq, furthernessPointSet_eq_top_iff]
  exact hAc.ne_empty

/-- Characterization of the largest forward open balls contained in a nonempty proper subset `A`
of a finite space `X`: the quasi-radius is finite, every nonempty forward ball inside `A` has
radius at most `quasiRadius A`, every forward ball centered in `quasiCenter A` of radius
`quasiRadius A` lies inside `A`, and when `0 < quasiRadius A` the latter inclusion characterizes
`quasiCenter A`. -/
theorem largest_forwardBall_subset_iff [Finite X] {A : Set X}
    (hAne : A.Nonempty) (hAc : Aᶜ.Nonempty) :
    quasiRadius A ≠ ⊤ ∧
    (∀ (x : X) (n : ℕ), 0 < n → {y : X | furthernessNat x y < n} ⊆ A →
      (n : ℕ∞) ≤ quasiRadius A) ∧
    (∀ x ∈ quasiCenter A, {y : X | (furthernessNat x y : ℕ∞) < quasiRadius A} ⊆ A) ∧
    (0 < quasiRadius A →
      ∀ x : X, {y : X | (furthernessNat x y : ℕ∞) < quasiRadius A} ⊆ A ↔ x ∈ quasiCenter A) := by
  have hne_top : quasiRadius A ≠ ⊤ := quasiRadius_ne_top hAne hAc
  have hsub_of_mem : ∀ x ∈ quasiCenter A,
      {y : X | (furthernessNat x y : ℕ∞) < quasiRadius A} ⊆ A := by
    intro x hx y hy
    rw [quasiRadius_eq_furthernessPointSet hx] at hy
    by_contra hy_not
    exact (hy.trans_le (furthernessPointSet_le_of_mem hy_not)).false
  refine ⟨hne_top, ?_, hsub_of_mem, fun hpos x ↦ ⟨fun hsub ↦ ?_, fun hx ↦ hsub_of_mem x hx⟩⟩
  · intro x n hn hsub
    have hxA : x ∈ A := hsub (by simpa [furthernessNat_self] using hn)
    refine (le_furthernessPointSet_iff.mpr fun b hb ↦ ?_).trans
      (furthernessPointSet_compl_le_quasiRadius hxA)
    rw [Nat.cast_le]
    by_contra hlt
    push Not at hlt
    exact hb (hsub hlt)
  · have hxA : x ∈ A := hsub (by simpa [furthernessNat_self] using hpos)
    refine ⟨hxA, fun b hb ↦ ?_⟩
    refine (furthernessPointSet_compl_le_quasiRadius hb).trans (le_furthernessPointSet_iff.mpr ?_)
    intro c hc
    by_contra hlt
    push Not at hlt
    exact hc (hsub hlt)

end QuasiCenterAndQuasiRadius

end Papers.arxiv_2603_18580
