module
/- Source paper attribution (adapted work):
Hongyu Jia and Zhankui Xiao, "Commuting maps of inflated algebras",
arXiv:2605.12849 (v1, 2026-05-13), https://arxiv.org/abs/2605.12849.
Copyright © 2026 Hongyu Jia and Zhankui Xiao.
Licensed under Creative Commons Attribution 4.0 International (CC BY 4.0):
https://creativecommons.org/licenses/by/4.0/ (legalcode:
https://creativecommons.org/licenses/by/4.0/legalcode), without warranties (CC BY 4.0 Section 5).
Modifications: AI-generated Lean 4 formalization adapted from the source preprint.
No endorsement by the authors or licensor is implied. See README.md. -/

public import PaperLib.Algebra.Algebra.InflatedAlgebra.Basic
public import PaperLib.Algebra.Algebra.InflatedAlgebra.CommutingMap

/-!
# Canonical Inflated Algebras, Matrix Units, and Center Characterization

This module formalizes the canonical matrix realizations, index decompositions, matrix-unit
multiplication and commutator identities, center characterizations, and linear-map structure
constants for inflated algebras and rectangular Brown--Munn sandwich matrix algebras following
Jia and Xiao (arXiv:2605.12849v1).

Given dimension parameters `n, r : ℕ`, the canonical rank-`r` inflated matrix algebra
`Papers.arxiv_2605_12849.CanonicalInflatedAlgebra R n r` ($\mathfrak{M}_n(r)$) is the sandwich
matrix algebra on
$M_n(R)$ associated with `Matrix.partialOne R n n r`. More generally,
`Papers.arxiv_2605_12849.CanonicalMunnAlgebra R m n r` realizes the rectangular sandwich algebra
on $M_{m \times n}$
with sandwich matrix `Matrix.partialOne R n m r`. Partitioning `Fin n` into the active index set
`Papers.arxiv_2605_12849.activeIndices n r` ($\mathcal{J} = \{1, \dots, r\}$) and the inactive
index set
`Papers.arxiv_2605_12849.inactiveIndices n r` ($\hat{\mathcal{J}} = \{r + 1, \dots, n\}$) yields
explicit product
and Lie-bracket formulas for the standard matrix units $e_{ij}$, a complete description of the
algebra center in both full-rank ($\hat{\mathcal{J}} = \emptyset$) and rank-deficient
($\hat{\mathcal{J}} \neq \emptyset$) regimes (as well as the rectangular regime), and the
structure-constant expansion $\theta(e_{ij}) = \sum_{x, y} C_{xy}^{ij} e_{xy}$ for linear maps.

## Main declarations

All declarations below reside in namespace `Papers.arxiv_2605_12849`:

- `CanonicalInflatedAlgebra`, `CanonicalMunnAlgebra`: canonical square and rectangular rank-`r`
  sandwich matrix algebras.
- `activeIndices`, `inactiveIndices`: active ($\mathcal{J}$) and inactive ($\hat{\mathcal{J}}$)
  index subsets of `Fin n` and their cardinality/partition properties.
- `InflatedMatrixAlgebra.equivMulOfIsUnit`, `InflatedMatrixAlgebra.nonempty_equivMulOfIsUnit`,
  `InflatedMatrixAlgebra.equivCanonical`, `BilinForm.inflatedAlgebraEquivMatrix`,
  `BilinForm.inflatedAlgebraEquivCanonical`: invertible sandwich equivalences, coordinate
  realization of $\mathfrak{M}(V, \gamma)$, and reduction to $\mathfrak{M}_n(r)$.
- `canonicalUnit`, `canonicalBasis`, `canonicalInflatedAlgebra_mul_zero`,
  `canonicalInflatedAlgebraEquivMatrixOfInactiveEmpty`, `canonicalInflatedAlgebraSelfEquivMatrix`,
  `canonicalUnit_mul`, `mul_canonicalUnit`, `canonicalUnit_mul_canonicalUnit`,
  `canonicalUnit_mul_canonicalUnit_eq_ite`, `canonicalUnit_lie_canonicalUnit`,
  `canonicalUnit_diag_lie`: matrix units $e_{ij}$, standard basis, degenerate and full-rank
  specializations, and multiplication/commutator formulas.
- `center_canonicalInflatedAlgebra_of_inactiveIndices_eq_empty`,
  `mem_center_canonicalInflatedAlgebra_iff_of_inactiveIndices_eq_empty`,
  `mem_center_canonicalInflatedAlgebra_iff_of_inactiveIndices_nonempty`,
  `center_canonicalInflatedAlgebra_of_inactiveIndices_nonempty`,
  `mem_center_canonicalMunnAlgebra_iff_of_lt`: characterization of $Z(\mathfrak{M}_n(r))$
  and the center of rectangular canonical Munn algebras.
- `isCommutingMap_canonicalInflatedAlgebra_iff`, `structConst`,
  `apply_canonicalUnit_eq_sum_structConst`: matrix-unit criterion for commuting maps and
  structure constants $C_{xy}^{ij}$ of linear endomorphisms on $\mathfrak{M}_n(r)$.

## Source correspondence

- Source file: `Commuting_maps_1.tex` (arXiv:2605.12849v1);
  declarations listed relative to `Papers.arxiv_2605_12849`.
- Section 2 coordinate realization & rank normal form (Lemma 2.1):
  `CanonicalInflatedAlgebra`, `CanonicalMunnAlgebra`,
  `InflatedMatrixAlgebra.equivMulOfIsUnit`, `InflatedMatrixAlgebra.nonempty_equivMulOfIsUnit`,
  `InflatedMatrixAlgebra.equivCanonical`, `BilinForm.inflatedAlgebraEquivMatrix`,
  `BilinForm.inflatedAlgebraEquivCanonical`.
- Section 2 index sets & matrix-unit identities:
  `activeIndices`, `inactiveIndices`, `canonicalUnit`, `canonicalBasis`,
  `canonicalInflatedAlgebra_mul_zero`, `canonicalInflatedAlgebraEquivMatrixOfInactiveEmpty`,
  `canonicalInflatedAlgebraSelfEquivMatrix`, `canonicalUnit_mul`, `mul_canonicalUnit`,
  `canonicalUnit_mul_canonicalUnit`, `canonicalUnit_mul_canonicalUnit_eq_ite`,
  `canonicalInflatedAlgebra_lie_eq`, `canonicalUnit_lie_canonicalUnit`, `canonicalUnit_diag_lie`.
- Section 2 center characterization (Lemma 2.2 and concluding rectangular remark):
  `mem_center_canonicalInflatedAlgebra_iff_of_inactiveIndices_eq_empty`,
  `center_canonicalInflatedAlgebra_of_inactiveIndices_eq_empty`,
  `canonicalUnit_mem_center_of_mem_inactiveIndices`,
  `mem_center_canonicalInflatedAlgebra_iff_of_inactiveIndices_nonempty`,
  `mem_center_canonicalInflatedAlgebra_iff_support_subset_inactiveIndices`,
  `center_canonicalInflatedAlgebra_of_inactiveIndices_nonempty`, `canonicalMunnUnit`,
  `single_mem_center_canonicalMunnAlgebra`, `canonicalMunnUnit_mem_center`,
  `mem_center_canonicalMunnAlgebra_iff_of_lt`, `center_canonicalMunnAlgebra_of_lt`.
- Section 3 basis criterion & structure constants (Lemma 3.1):
  `isCommutingMap_canonicalInflatedAlgebra_iff`, `structConst`,
  `toMatrix_apply_canonicalUnit_eq_structConst`, `apply_canonicalUnit_eq_sum_structConst`.
-/

@[expose] public section

namespace Papers.arxiv_2605_12849

open PaperLib
open scoped Matrix

/-! ### Canonical square and rectangular inflated matrix algebras -/

/-- Canonical rank-`r` square inflated matrix algebra $\mathfrak{M}_n(r)$ over `R`, defined as
`Matrix.InflatedMatrixAlgebra (Matrix.partialOne R n n r)`. -/
abbrev CanonicalInflatedAlgebra (R : Type*) [Zero R] [One R] (n r : ℕ) : Type _ :=
  Matrix.InflatedMatrixAlgebra (Matrix.partialOne R n n r)

/-- Canonical rank-`r` rectangular Brown--Munn sandwich matrix algebra over `R`, carried by
`m × n` matrices with `n × m` sandwich matrix `Matrix.partialOne R n m r`. -/
abbrev CanonicalMunnAlgebra (R : Type*) [Zero R] [One R] (m n r : ℕ) : Type _ :=
  Matrix.MunnAlgebra (Matrix.partialOne R n m r)

/-! ### Active and inactive index sets $\mathcal{J}$ and $\hat{\mathcal{J}}$ -/

section Indices

/-- The active index subset $\mathcal{J} = \{i \in \mathrm{Fin}\, n \mid i < r\}$ of `Fin n`. -/
def activeIndices (n r : ℕ) : Finset (Fin n) := Finset.univ.filter (fun i : Fin n ↦ i.1 < r)
/-- The inactive index subset $\hat{\mathcal{J}} = \{i \in \mathrm{Fin}\, n \mid r \le i\}$ of
`Fin n`. -/
def inactiveIndices (n r : ℕ) : Finset (Fin n) := Finset.univ.filter (fun i : Fin n ↦ r ≤ i.1)

/-- Definitional unfolding of `activeIndices`. -/
theorem activeIndices_def (n r : ℕ) :
    activeIndices n r = Finset.univ.filter (fun i : Fin n ↦ i.1 < r) := rfl
/-- Definitional unfolding of `inactiveIndices`. -/
theorem inactiveIndices_def (n r : ℕ) :
    inactiveIndices n r = Finset.univ.filter (fun i : Fin n ↦ r ≤ i.1) := rfl

@[simp, grind =] theorem mem_activeIndices {n r : ℕ} {i : Fin n} :
    i ∈ activeIndices n r ↔ i.1 < r := by simp [activeIndices]
@[simp, grind =] theorem mem_inactiveIndices {n r : ℕ} {i : Fin n} :
    i ∈ inactiveIndices n r ↔ r ≤ i.1 := by simp [inactiveIndices]

/-- An index in `Fin n` is outside `activeIndices n r` iff it lies in `inactiveIndices n r`. -/
theorem not_mem_activeIndices_iff {n r : ℕ} {i : Fin n} :
    i ∉ activeIndices n r ↔ i ∈ inactiveIndices n r := by simp
/-- An index in `Fin n` is outside `inactiveIndices n r` iff it lies in `activeIndices n r`. -/
theorem not_mem_inactiveIndices_iff {n r : ℕ} {i : Fin n} :
    i ∉ inactiveIndices n r ↔ i ∈ activeIndices n r := by simp

/-- The active and inactive index sets of `Fin n` are disjoint. -/
theorem disjoint_activeIndices_inactiveIndices (n r : ℕ) :
    Disjoint (activeIndices n r) (inactiveIndices n r) := by
  rw [Finset.disjoint_left]; intro i hi hni
  rw [mem_activeIndices] at hi; rw [mem_inactiveIndices] at hni; omega

/-- `Fin n` is the union of `activeIndices n r` and `inactiveIndices n r`. -/
theorem activeIndices_union_inactiveIndices (n r : ℕ) :
    activeIndices n r ∪ inactiveIndices n r = Finset.univ := by
  ext i
  simp only [Finset.mem_union, mem_activeIndices, mem_inactiveIndices, Finset.mem_univ, iff_true]
  omega

/-- Removing `activeIndices n r` from `Finset.univ` yields `inactiveIndices n r`. -/
theorem univ_sdiff_activeIndices (n r : ℕ) :
    Finset.univ \ activeIndices n r = inactiveIndices n r := by ext i; simp
/-- Removing `inactiveIndices n r` from `Finset.univ` yields `activeIndices n r`. -/
theorem univ_sdiff_inactiveIndices (n r : ℕ) :
    Finset.univ \ inactiveIndices n r = activeIndices n r := by ext i; simp

@[simp, grind =] theorem activeIndices_zero (n : ℕ) : activeIndices n 0 = ∅ := by ext i; simp
@[simp, grind =] theorem inactiveIndices_zero (n : ℕ) : inactiveIndices n 0 = Finset.univ := by
  ext i; simp

/-- `inactiveIndices n r` is empty if and only if `n ≤ r`. -/
theorem inactiveIndices_eq_empty_iff {n r : ℕ} : inactiveIndices n r = ∅ ↔ n ≤ r := by
  rw [Finset.eq_empty_iff_forall_notMem]; simp only [mem_inactiveIndices, not_le]
  exact ⟨fun h ↦ by by_contra hlt; exact (lt_irrefl r) (h ⟨r, by omega⟩),
    fun h i ↦ i.2.trans_le h⟩

/-- `inactiveIndices n r` is nonempty if and only if `r < n`. -/
theorem inactiveIndices_nonempty_iff {n r : ℕ} : (inactiveIndices n r).Nonempty ↔ r < n := by
  rw [Finset.nonempty_iff_ne_empty, ne_eq, inactiveIndices_eq_empty_iff, not_le]

/-- `activeIndices n r` equals `Finset.univ` if and only if `n ≤ r`. -/
theorem activeIndices_eq_univ_iff {n r : ℕ} : activeIndices n r = Finset.univ ↔ n ≤ r := by
  rw [Finset.eq_univ_iff_forall]; simp only [mem_activeIndices]
  exact ⟨fun h ↦ by by_contra hlt; exact (lt_irrefl r) (h ⟨r, by omega⟩),
    fun h i ↦ i.2.trans_le h⟩

/-- `activeIndices n r` is empty if and only if `r = 0 ∨ n = 0`. -/
theorem activeIndices_eq_empty_iff {n r : ℕ} : activeIndices n r = ∅ ↔ r = 0 ∨ n = 0 := by
  rw [Finset.eq_empty_iff_forall_notMem]; simp only [mem_activeIndices, not_lt]
  refine ⟨fun h ↦ ?_, fun h i ↦ ?_⟩
  · by_contra hne; push Not at hne
    have h0 : r ≤ 0 := h ⟨0, by omega⟩
    omega
  · rcases h with rfl | rfl
    · exact Nat.zero_le _
    · exact Fin.elim0 i

/-- `activeIndices n r` is nonempty if and only if `0 < r ∧ 0 < n`. -/
theorem activeIndices_nonempty_iff {n r : ℕ} : (activeIndices n r).Nonempty ↔ 0 < r ∧ 0 < n := by
  rw [Finset.nonempty_iff_ne_empty, ne_eq, activeIndices_eq_empty_iff]; omega

/-- When `r ≤ n`, `activeIndices n r` has cardinality `r`. -/
theorem card_activeIndices {n r : ℕ} (hr : r ≤ n) : (activeIndices n r).card = r := by
  have heq :
      activeIndices n r = Finset.map ⟨Fin.castLE hr, Fin.castLE_injective hr⟩ Finset.univ := by
    ext i
    simp only [mem_activeIndices, Finset.mem_map, Finset.mem_univ, true_and,
      Function.Embedding.coeFn_mk]
    exact ⟨fun hi ↦ ⟨⟨i.1, hi⟩, rfl⟩, fun ⟨x, hx⟩ ↦ hx ▸ x.2⟩
  rw [heq, Finset.card_map, Finset.card_fin]

/-- When `r ≤ n`, `inactiveIndices n r` has cardinality `n - r`. -/
theorem card_inactiveIndices {n r : ℕ} (hr : r ≤ n) : (inactiveIndices n r).card = n - r := by
  have hcard := congrArg Finset.card (activeIndices_union_inactiveIndices n r)
  rw [Finset.card_union_of_disjoint (disjoint_activeIndices_inactiveIndices n r),
    card_activeIndices hr, Finset.card_univ, Fintype.card_fin] at hcard
  omega

end Indices

/-! ### Invertible sandwich equivalences and coordinate normal forms -/

namespace InflatedMatrixAlgebra
section FieldEquiv
variable {K : Type*} [Field K] {n : ℕ}

/-- Invertible transformation of square inflated matrix algebras over a field `K`: if `A` and `B`
are invertible `n × n` matrices, `X ↦ ⟨B⁻¹ * X.toMatrix * A⁻¹⟩` is a non-unital `K`-algebra
isomorphism `(M_n(K), P) ≃ₙₐ[K] (M_n(K), A * P * B)`. -/
noncomputable def equivMulOfIsUnit (P : Matrix (Fin n) (Fin n) K)
    {A B : Matrix (Fin n) (Fin n) K} (hA : IsUnit A) (hB : IsUnit B) :
    Matrix.InflatedMatrixAlgebra P ≃ₙₐ[K] Matrix.InflatedMatrixAlgebra (A * P * B) :=
  Matrix.MunnAlgebra.mulEquivOfIsUnit P hA hB
/-- Definitional unfolding of `InflatedMatrixAlgebra.equivMulOfIsUnit`. -/
theorem equivMulOfIsUnit_def (P : Matrix (Fin n) (Fin n) K)
    {A B : Matrix (Fin n) (Fin n) K} (hA : IsUnit A) (hB : IsUnit B) :
    equivMulOfIsUnit P hA hB = Matrix.MunnAlgebra.mulEquivOfIsUnit P hA hB := rfl
@[simp, grind =] theorem toMatrix_equivMulOfIsUnit_apply (P : Matrix (Fin n) (Fin n) K)
    {A B : Matrix (Fin n) (Fin n) K} (hA : IsUnit A) (hB : IsUnit B)
    (X : Matrix.InflatedMatrixAlgebra P) :
    (equivMulOfIsUnit P hA hB X).toMatrix = B⁻¹ * X.toMatrix * A⁻¹ := by
  simp [equivMulOfIsUnit]
@[simp, grind =] theorem toMatrix_equivMulOfIsUnit_symm_apply (P : Matrix (Fin n) (Fin n) K)
    {A B : Matrix (Fin n) (Fin n) K} (hA : IsUnit A) (hB : IsUnit B)
    (Y : Matrix.InflatedMatrixAlgebra (A * P * B)) :
    ((equivMulOfIsUnit P hA hB).symm Y).toMatrix = B * Y.toMatrix * A := by
  simp [equivMulOfIsUnit]

/-- Existential form of the invertible sandwich isomorphism between `(M_n(K), P)` and
`(M_n(K), A * P * B)` for invertible `n × n` matrices `A` and `B`. -/
theorem nonempty_equivMulOfIsUnit (P : Matrix (Fin n) (Fin n) K)
    {A B : Matrix (Fin n) (Fin n) K} (hA : IsUnit A) (hB : IsUnit B) :
    Nonempty (Matrix.InflatedMatrixAlgebra P ≃ₙₐ[K] Matrix.InflatedMatrixAlgebra (A * P * B)) :=
  ⟨equivMulOfIsUnit P hA hB⟩

/-- Over a field `K`, every `n × n` inflated matrix algebra `(M_n(K), P)` is isomorphic as a
non-unital `K`-algebra to `CanonicalInflatedAlgebra K n P.rank`. -/
noncomputable def equivCanonical (P : Matrix (Fin n) (Fin n) K) :
    Matrix.InflatedMatrixAlgebra P ≃ₙₐ[K] CanonicalInflatedAlgebra K n P.rank :=
  Matrix.MunnAlgebra.equivPartialOneRank P
/-- Definitional unfolding of `InflatedMatrixAlgebra.equivCanonical`. -/
theorem equivCanonical_def (P : Matrix (Fin n) (Fin n) K) :
    equivCanonical P = Matrix.MunnAlgebra.equivPartialOneRank P := rfl

end FieldEquiv
end InflatedMatrixAlgebra

namespace MunnAlgebra
/-- Over a field `K`, every rectangular sandwich matrix algebra `Matrix.MunnAlgebra P` for
`P : Matrix (Fin n) (Fin m) K` is isomorphic as a non-unital `K`-algebra to
`CanonicalMunnAlgebra K m n P.rank`. -/
noncomputable def equivCanonical {K : Type*} [Field K] {m n : ℕ}
    (P : Matrix (Fin n) (Fin m) K) :
    Matrix.MunnAlgebra P ≃ₙₐ[K] CanonicalMunnAlgebra K m n P.rank :=
  Matrix.MunnAlgebra.equivPartialOneRank P
/-- Definitional unfolding of `MunnAlgebra.equivCanonical`. -/
theorem equivCanonical_def {K : Type*} [Field K] {m n : ℕ}
    (P : Matrix (Fin n) (Fin m) K) :
    equivCanonical P = Matrix.MunnAlgebra.equivPartialOneRank P := rfl
end MunnAlgebra

namespace BilinForm
section Realization
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] {n : ℕ}

/-- Coordinate `K`-algebra isomorphism identifying `γ.InflatedAlgebra` along a basis
`b : Module.Basis (Fin n) K V` with
`Matrix.InflatedMatrixAlgebra (LinearMap.BilinForm.toMatrix b γ)`. -/
noncomputable def inflatedAlgebraEquivMatrix (γ : LinearMap.BilinForm K V)
    (b : Module.Basis (Fin n) K V) :
    γ.InflatedAlgebra ≃ₙₐ[K] Matrix.InflatedMatrixAlgebra (LinearMap.BilinForm.toMatrix b γ) :=
  LinearMap.BilinForm.inflatedAlgebraEquivMunn γ b
/-- Definitional unfolding of `BilinForm.inflatedAlgebraEquivMatrix`. -/
theorem inflatedAlgebraEquivMatrix_def (γ : LinearMap.BilinForm K V)
    (b : Module.Basis (Fin n) K V) :
    inflatedAlgebraEquivMatrix γ b = LinearMap.BilinForm.inflatedAlgebraEquivMunn γ b := rfl
@[simp, grind =] theorem inflatedAlgebraEquivMatrix_tmul_basis (γ : LinearMap.BilinForm K V)
    (b : Module.Basis (Fin n) K V) (i j : Fin n) :
    inflatedAlgebraEquivMatrix γ b (LinearMap.BilinForm.InflatedAlgebra.tmul γ (b i) (b j)) =
      Matrix.MunnAlgebra.single (LinearMap.BilinForm.toMatrix b γ) i j 1 :=
  LinearMap.BilinForm.inflatedAlgebraEquivMunn_tmul_basis γ b i j
@[simp, grind =] theorem inflatedAlgebraEquivMatrix_symm_single (γ : LinearMap.BilinForm K V)
    (b : Module.Basis (Fin n) K V) (i j : Fin n) (a : K) :
    (inflatedAlgebraEquivMatrix γ b).symm
        (Matrix.MunnAlgebra.single (LinearMap.BilinForm.toMatrix b γ) i j a) =
      a • LinearMap.BilinForm.InflatedAlgebra.tmul γ (b i) (b j) :=
  LinearMap.BilinForm.inflatedAlgebraEquivMunn_symm_single γ b i j a

/-- Canonical normal-form `K`-algebra isomorphism identifying `γ.InflatedAlgebra` along a basis
`b : Module.Basis (Fin n) K V` with `CanonicalInflatedAlgebra K n r`, where
`r = (LinearMap.BilinForm.toMatrix b γ).rank`. -/
noncomputable def inflatedAlgebraEquivCanonical (γ : LinearMap.BilinForm K V)
    (b : Module.Basis (Fin n) K V) :
    γ.InflatedAlgebra ≃ₙₐ[K]
      CanonicalInflatedAlgebra K n (LinearMap.BilinForm.toMatrix b γ).rank :=
  LinearMap.BilinForm.inflatedAlgebraEquivPartialOne γ b
/-- Definitional unfolding of `BilinForm.inflatedAlgebraEquivCanonical`. -/
theorem inflatedAlgebraEquivCanonical_def (γ : LinearMap.BilinForm K V)
    (b : Module.Basis (Fin n) K V) :
    inflatedAlgebraEquivCanonical γ b =
      LinearMap.BilinForm.inflatedAlgebraEquivPartialOne γ b := rfl

end Realization
end BilinForm

/-! ### Matrix units $e_{ij}$ and multiplication / commutator laws in $\mathfrak{M}_n(r)$ -/
section PrivateMatrixHelpers
variable {R : Type*} [CommRing R]

private lemma single_one_mul_apply {α β γ : Type*} [Fintype β] [DecidableEq α] [DecidableEq β]
    (a : α) (b : β) (M : Matrix β γ R) (x : α) (y : γ) :
    (Matrix.single a b (1 : R) * M) x y = if x = a then M b y else 0 := by
  rw [Matrix.mul_apply]
  by_cases hxa : x = a
  · subst hxa; simp only [↓reduceIte]; rw [Finset.sum_eq_single b]
    · simp
    · intro z _ hzb; rw [Matrix.single_apply]; simp [Ne.symm hzb]
    · intro hb; exact absurd (Finset.mem_univ b) hb
  · simp only [hxa, ↓reduceIte]
    exact Finset.sum_eq_zero fun z _ ↦ by rw [Matrix.single_apply]; simp [Ne.symm hxa]

private lemma mul_single_one_apply {α β γ : Type*} [Fintype β] [DecidableEq β] [DecidableEq γ]
    (M : Matrix α β R) (a : β) (b : γ) (x : α) (y : γ) :
    (M * Matrix.single a b (1 : R)) x y = if y = b then M x a else 0 := by
  rw [Matrix.mul_apply]
  by_cases hyb : y = b
  · subst hyb; simp only [↓reduceIte]; rw [Finset.sum_eq_single a]
    · simp
    · intro z _ hza; rw [Matrix.single_apply]; simp [Ne.symm hza]
    · intro ha; exact absurd (Finset.mem_univ a) ha
  · simp only [hyb, ↓reduceIte]
    exact Finset.sum_eq_zero fun z _ ↦ by rw [Matrix.single_apply]; simp [Ne.symm hyb]

private lemma single_mul_partialOne_rect {m n r : ℕ} (i : Fin m) (j : Fin n) :
    Matrix.single i j (1 : R) * Matrix.partialOne R n m r =
      if h : j.1 < m ∧ j.1 < r then Matrix.single i ⟨j.1, h.1⟩ 1 else 0 := by
  ext u v; rw [single_one_mul_apply, Matrix.partialOne_apply]
  by_cases h : j.1 < m ∧ j.1 < r
  · simp only [h, and_self, ↓reduceDIte, Matrix.single_apply]
    by_cases hui : u = i
    · subst hui
      by_cases hjv : j.1 = v.1
      · simp [hjv]
      · have hv : (⟨j.1, h.1⟩ : Fin m) ≠ v := fun he ↦ hjv (congrArg Fin.val he)
        simp [hjv, hv]
    · simp [hui, Ne.symm hui]
  · simp only [h, ↓reduceDIte, Matrix.zero_apply]
    by_cases hui : u = i
    · subst hui
      have hnot : ¬ (j.1 = v.1 ∧ j.1 < r) := fun ⟨hjv, hjr⟩ ↦ h ⟨hjv ▸ v.2, hjr⟩
      simp [hnot]
    · simp [hui]

private lemma partialOne_mul_single_rect {m n r : ℕ} (i : Fin m) (j : Fin n) :
    Matrix.partialOne R n m r * Matrix.single i j (1 : R) =
      if h : i.1 < n ∧ i.1 < r then Matrix.single ⟨i.1, h.1⟩ j 1 else 0 := by
  ext u v; rw [mul_single_one_apply, Matrix.partialOne_apply]
  by_cases h : i.1 < n ∧ i.1 < r
  · simp only [h, and_self, ↓reduceDIte, Matrix.single_apply]
    by_cases hvj : v = j
    · subst hvj
      by_cases hui : u.1 = i.1
      · have hu : (⟨i.1, h.1⟩ : Fin n) = u := Fin.ext hui.symm
        simp [hui, h.2, hu]
      · have hu : (⟨i.1, h.1⟩ : Fin n) ≠ u := fun he ↦ hui (congrArg Fin.val he).symm
        simp [hui, hu]
    · simp [hvj, Ne.symm hvj]
  · simp only [h, ↓reduceDIte, Matrix.zero_apply]
    by_cases hvj : v = j
    · subst hvj
      have hnot : ¬ (u.1 = i.1 ∧ u.1 < r) := fun ⟨hui, hur⟩ ↦ h ⟨hui ▸ u.2, hui ▸ hur⟩
      simp [hnot]
    · simp [hvj]

private lemma single_mul_partialOne_sq {n r : ℕ} (i j : Fin n) :
    Matrix.single i j (1 : R) * Matrix.partialOne R n n r =
      if j ∈ activeIndices n r then Matrix.single i j 1 else 0 := by
  rw [single_mul_partialOne_rect]
  by_cases hj : j.1 < r
  · have hjm : j.1 < n ∧ j.1 < r := ⟨j.2, hj⟩
    have hj_mem : j ∈ activeIndices n r := mem_activeIndices.mpr hj
    simp [hjm, hj_mem]
  · have hj_not : j ∉ activeIndices n r := by simpa using hj
    simp [hj, hj_not]

private lemma partialOne_mul_single_sq {n r : ℕ} (i j : Fin n) :
    Matrix.partialOne R n n r * Matrix.single i j (1 : R) =
      if i ∈ activeIndices n r then Matrix.single i j 1 else 0 := by
  rw [partialOne_mul_single_rect]
  by_cases hi : i.1 < r
  · have hin : i.1 < n ∧ i.1 < r := ⟨i.2, hi⟩
    have hi_mem : i ∈ activeIndices n r := mem_activeIndices.mpr hi
    simp [hin, hi_mem]
  · have hi_not : i ∉ activeIndices n r := by simpa using hi
    simp [hi, hi_not]

end PrivateMatrixHelpers

section CanonicalUnitsDef
variable {R : Type*} [Zero R] [One R]

variable (R) in
/-- Standard `(i, j)` matrix unit $e_{ij}$ in `CanonicalInflatedAlgebra R n r`. -/
def canonicalUnit (n r : ℕ) (i j : Fin n) : CanonicalInflatedAlgebra R n r :=
  Matrix.MunnAlgebra.single (Matrix.partialOne R n n r) i j 1
variable (R) in
/-- Definitional unfolding of `canonicalUnit`. -/
theorem canonicalUnit_def (n r : ℕ) (i j : Fin n) :
    canonicalUnit R n r i j = Matrix.MunnAlgebra.single (Matrix.partialOne R n n r) i j 1 := rfl
@[simp, grind =] theorem toMatrix_canonicalUnit {n r : ℕ} (i j : Fin n) :
    (canonicalUnit R n r i j).toMatrix = Matrix.single i j 1 := rfl
/-- Entrywise formula for `(canonicalUnit R n r i j).toMatrix x y`. -/
theorem toMatrix_canonicalUnit_apply {n r : ℕ} (i j x y : Fin n) :
    (canonicalUnit R n r i j).toMatrix x y = if i = x ∧ j = y then 1 else 0 := by
  rw [toMatrix_canonicalUnit, Matrix.single_apply]

variable (R) in
/-- Standard `(i, j)` matrix unit in the rectangular `CanonicalMunnAlgebra R m n r`. -/
def canonicalMunnUnit (m n r : ℕ) (i : Fin m) (j : Fin n) : CanonicalMunnAlgebra R m n r :=
  Matrix.MunnAlgebra.single (Matrix.partialOne R n m r) i j 1
variable (R) in
/-- Definitional unfolding of `canonicalMunnUnit`. -/
theorem canonicalMunnUnit_def (m n r : ℕ) (i : Fin m) (j : Fin n) :
    canonicalMunnUnit R m n r i j =
      Matrix.MunnAlgebra.single (Matrix.partialOne R n m r) i j 1 := rfl
@[simp, grind =] theorem toMatrix_canonicalMunnUnit {m n r : ℕ} (i : Fin m) (j : Fin n) :
    (canonicalMunnUnit R m n r i j).toMatrix = Matrix.single i j 1 := rfl

end CanonicalUnitsDef

section CanonicalAlgebraLaws
variable {R : Type*} [CommRing R]

variable (R) in
/-- Standard `(Fin n × Fin n)`-indexed `R`-basis $(e_{ij})_{(i, j)}$ of
`CanonicalInflatedAlgebra R n r`. -/
noncomputable def canonicalBasis (n r : ℕ) :
    Module.Basis (Fin n × Fin n) R (CanonicalInflatedAlgebra R n r) :=
  Matrix.MunnAlgebra.stdBasis (Matrix.partialOne R n n r)
variable (R) in
/-- Definitional unfolding of `canonicalBasis`. -/
theorem canonicalBasis_def (n r : ℕ) :
    canonicalBasis R n r = Matrix.MunnAlgebra.stdBasis (Matrix.partialOne R n n r) := rfl
@[simp, grind =] theorem canonicalBasis_apply {n r : ℕ} (ij : Fin n × Fin n) :
    canonicalBasis R n r ij = canonicalUnit R n r ij.1 ij.2 := by
  rw [canonicalBasis_def, Matrix.MunnAlgebra.stdBasis_apply, canonicalUnit_def]
@[simp, grind =] theorem canonicalBasis_repr_apply {n r : ℕ}
    (A : CanonicalInflatedAlgebra R n r) (ij : Fin n × Fin n) :
    (canonicalBasis R n r).repr A ij = A.toMatrix ij.1 ij.2 := by
  rw [canonicalBasis_def, Matrix.MunnAlgebra.stdBasis_repr_apply]

variable (R) in
/-- Standard `(Fin m × Fin n)`-indexed `R`-basis of `CanonicalMunnAlgebra R m n r`. -/
noncomputable def canonicalMunnBasis (m n r : ℕ) :
    Module.Basis (Fin m × Fin n) R (CanonicalMunnAlgebra R m n r) :=
  Matrix.MunnAlgebra.stdBasis (Matrix.partialOne R n m r)
variable (R) in
/-- Definitional unfolding of `canonicalMunnBasis`. -/
theorem canonicalMunnBasis_def (m n r : ℕ) :
    canonicalMunnBasis R m n r = Matrix.MunnAlgebra.stdBasis (Matrix.partialOne R n m r) := rfl
@[simp, grind =] theorem canonicalMunnBasis_apply {m n r : ℕ} (ij : Fin m × Fin n) :
    canonicalMunnBasis R m n r ij = canonicalMunnUnit R m n r ij.1 ij.2 := by
  rw [canonicalMunnBasis_def, Matrix.MunnAlgebra.stdBasis_apply, canonicalMunnUnit_def]

/-- Expansion of any element `A : CanonicalInflatedAlgebra R n r` in the matrix-unit basis. -/
theorem eq_sum_canonicalUnit {n r : ℕ} (A : CanonicalInflatedAlgebra R n r) :
    A = ∑ x : Fin n, ∑ y : Fin n, A.toMatrix x y • canonicalUnit R n r x y :=
  Matrix.MunnAlgebra.eq_sum_stdBasis A

/-- Expansion of any element `A : CanonicalMunnAlgebra R m n r` in rectangular matrix units. -/
theorem eq_sum_canonicalMunnUnit {m n r : ℕ} (A : CanonicalMunnAlgebra R m n r) :
    A = ∑ x : Fin m, ∑ y : Fin n, A.toMatrix x y • canonicalMunnUnit R m n r x y :=
  Matrix.MunnAlgebra.eq_sum_stdBasis A

/-- Entry extraction from a linear combination of matrix units `canonicalUnit R n r x y`. -/
theorem toMatrix_sum_canonicalUnit_apply {n r : ℕ} (f : Fin n → Fin n → R) (i j : Fin n) :
    (∑ x : Fin n, ∑ y : Fin n, f x y • canonicalUnit R n r x y).toMatrix i j = f i j := by
  simp only [Matrix.MunnAlgebra.toMatrix_sum, Matrix.MunnAlgebra.toMatrix_smul,
    toMatrix_canonicalUnit,
    Matrix.sum_apply, Matrix.smul_apply, Matrix.single_apply, smul_eq_mul, mul_ite, mul_one,
    mul_zero]
  rw [Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single j]
    · simp
    · intro y _ hyj; simp [hyj]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  · intro x _ hxi; exact Finset.sum_eq_zero fun y _ ↦ by simp [hxi]
  · intro hi; exact absurd (Finset.mem_univ i) hi

/-- Two linear combinations of matrix units `canonicalUnit R n r x y` are equal iff all their
coefficients agree. -/
theorem sum_canonicalUnit_eq_iff {n r : ℕ} {f g : Fin n → Fin n → R} :
    (∑ x : Fin n, ∑ y : Fin n, f x y • canonicalUnit R n r x y) =
      (∑ x : Fin n, ∑ y : Fin n, g x y • canonicalUnit R n r x y) ↔
      ∀ x y : Fin n, f x y = g x y := by
  refine ⟨fun h x y ↦ ?_, fun h ↦ Finset.sum_congr rfl fun x _ ↦
    Finset.sum_congr rfl fun y _ ↦ by rw [h x y]⟩
  have hxy := congrFun (congrFun (congrArg Matrix.MunnAlgebra.toMatrix h) x) y
  rwa [toMatrix_sum_canonicalUnit_apply (r := r) f x y,
    toMatrix_sum_canonicalUnit_apply (r := r) g x y] at hxy

/-- When `r = 0`, multiplication in `CanonicalInflatedAlgebra R n 0` is identically zero. -/
theorem canonicalInflatedAlgebra_mul_zero {n : ℕ} (A B : CanonicalInflatedAlgebra R n 0) :
    A * B = 0 := by apply Matrix.MunnAlgebra.ext; simp

/-- When `inactiveIndices n r = ∅`, `CanonicalInflatedAlgebra R n r` is isomorphic as a non-unital
`R`-algebra to the full matrix algebra `Matrix (Fin n) (Fin n) R` via `X ↦ X.toMatrix`. -/
def canonicalInflatedAlgebraEquivMatrixOfInactiveEmpty {n r : ℕ}
    (h : inactiveIndices n r = ∅) :
    CanonicalInflatedAlgebra R n r ≃ₙₐ[R] Matrix (Fin n) (Fin n) R :=
  (Matrix.MunnAlgebra.congr
    (Matrix.partialOne_eq_one_of_le R (inactiveIndices_eq_empty_iff.mp h))).trans
    Matrix.MunnAlgebra.oneNonUnitalAlgEquiv
/-- Definitional unfolding of `canonicalInflatedAlgebraEquivMatrixOfInactiveEmpty`. -/
theorem canonicalInflatedAlgebraEquivMatrixOfInactiveEmpty_def {n r : ℕ}
    (h : inactiveIndices n r = ∅) :
    canonicalInflatedAlgebraEquivMatrixOfInactiveEmpty (R := R) h =
      (Matrix.MunnAlgebra.congr
    (Matrix.partialOne_eq_one_of_le R (inactiveIndices_eq_empty_iff.mp h))).trans
        Matrix.MunnAlgebra.oneNonUnitalAlgEquiv := rfl
@[simp, grind =] theorem canonicalInflatedAlgebraEquivMatrixOfInactiveEmpty_apply {n r : ℕ}
    (h : inactiveIndices n r = ∅) (X : CanonicalInflatedAlgebra R n r) :
    canonicalInflatedAlgebraEquivMatrixOfInactiveEmpty h X = X.toMatrix := rfl
@[simp, grind =] theorem canonicalInflatedAlgebraEquivMatrixOfInactiveEmpty_symm_apply {n r : ℕ}
    (h : inactiveIndices n r = ∅) (M : Matrix (Fin n) (Fin n) R) :
    (canonicalInflatedAlgebraEquivMatrixOfInactiveEmpty h).symm M = ⟨M⟩ := rfl

variable (R) in
/-- At full rank `r = n`, `CanonicalInflatedAlgebra R n n` is isomorphic as a non-unital
`R`-algebra to `Matrix (Fin n) (Fin n) R` via `X ↦ X.toMatrix`. -/
def canonicalInflatedAlgebraSelfEquivMatrix (n : ℕ) :
    CanonicalInflatedAlgebra R n n ≃ₙₐ[R] Matrix (Fin n) (Fin n) R :=
  canonicalInflatedAlgebraEquivMatrixOfInactiveEmpty (inactiveIndices_eq_empty_iff.mpr le_rfl)
variable (R) in
/-- Definitional unfolding of `canonicalInflatedAlgebraSelfEquivMatrix`. -/
theorem canonicalInflatedAlgebraSelfEquivMatrix_def (n : ℕ) :
    canonicalInflatedAlgebraSelfEquivMatrix R n =
      canonicalInflatedAlgebraEquivMatrixOfInactiveEmpty
        (inactiveIndices_eq_empty_iff.mpr le_rfl) := rfl
/-- Forward evaluation of `canonicalInflatedAlgebraSelfEquivMatrix`. -/
theorem canonicalInflatedAlgebraSelfEquivMatrix_apply {n : ℕ}
    (X : CanonicalInflatedAlgebra R n n) :
    canonicalInflatedAlgebraSelfEquivMatrix R n X = X.toMatrix := rfl
/-- Inverse evaluation of `canonicalInflatedAlgebraSelfEquivMatrix`. -/
theorem canonicalInflatedAlgebraSelfEquivMatrix_symm_apply {n : ℕ}
    (M : Matrix (Fin n) (Fin n) R) :
    (canonicalInflatedAlgebraSelfEquivMatrix R n).symm M = ⟨M⟩ := rfl

/-- Left multiplication of `A : CanonicalInflatedAlgebra R n r` by the matrix unit $e_{ij}$:
equals `⟨Matrix.single i j 1 * A.toMatrix⟩` if `j ∈ activeIndices n r` and `0` otherwise. -/
theorem canonicalUnit_mul {n r : ℕ} (A : CanonicalInflatedAlgebra R n r) (i j : Fin n) :
    canonicalUnit R n r i j * A =
      if j ∈ activeIndices n r then ⟨Matrix.single i j 1 * A.toMatrix⟩ else 0 := by
  apply Matrix.MunnAlgebra.ext
  rw [Matrix.MunnAlgebra.toMatrix_mul, toMatrix_canonicalUnit, single_mul_partialOne_sq]
  split_ifs <;> simp

/-- Left multiplication by `canonicalUnit R n r i j` when `j ∈ activeIndices n r`. -/
theorem canonicalUnit_mul_of_mem_activeIndices {n r : ℕ} (A : CanonicalInflatedAlgebra R n r)
    {i j : Fin n} (hj : j ∈ activeIndices n r) :
    canonicalUnit R n r i j * A = ⟨Matrix.single i j 1 * A.toMatrix⟩ := by
  rw [canonicalUnit_mul]; simp [mem_activeIndices.mp hj]

/-- Left multiplication by `canonicalUnit R n r i j` vanishes when `j ∈ inactiveIndices n r`. -/
theorem canonicalUnit_mul_of_mem_inactiveIndices {n r : ℕ} (A : CanonicalInflatedAlgebra R n r)
    {i j : Fin n} (hj : j ∈ inactiveIndices n r) :
    canonicalUnit R n r i j * A = 0 := by
  have hj' : ¬ j.1 < r := not_lt.mpr (mem_inactiveIndices.mp hj)
  rw [canonicalUnit_mul]; simp [hj']

/-- Right multiplication of `A : CanonicalInflatedAlgebra R n r` by the matrix unit $e_{ij}$:
equals `⟨A.toMatrix * Matrix.single i j 1⟩` if `i ∈ activeIndices n r` and `0` otherwise. -/
theorem mul_canonicalUnit {n r : ℕ} (A : CanonicalInflatedAlgebra R n r) (i j : Fin n) :
    A * canonicalUnit R n r i j =
      if i ∈ activeIndices n r then ⟨A.toMatrix * Matrix.single i j 1⟩ else 0 := by
  apply Matrix.MunnAlgebra.ext
  rw [Matrix.MunnAlgebra.toMatrix_mul, toMatrix_canonicalUnit, Matrix.mul_assoc,
    partialOne_mul_single_sq]
  split_ifs <;> simp

/-- Right multiplication by `canonicalUnit R n r i j` when `i ∈ activeIndices n r`. -/
theorem mul_canonicalUnit_of_mem_activeIndices {n r : ℕ} (A : CanonicalInflatedAlgebra R n r)
    {i j : Fin n} (hi : i ∈ activeIndices n r) :
    A * canonicalUnit R n r i j = ⟨A.toMatrix * Matrix.single i j 1⟩ := by
  rw [mul_canonicalUnit]; simp [mem_activeIndices.mp hi]

/-- Right multiplication by `canonicalUnit R n r i j` vanishes when `i ∈ inactiveIndices n r`. -/
theorem mul_canonicalUnit_of_mem_inactiveIndices {n r : ℕ} (A : CanonicalInflatedAlgebra R n r)
    {i j : Fin n} (hi : i ∈ inactiveIndices n r) :
    A * canonicalUnit R n r i j = 0 := by
  have hi' : ¬ i.1 < r := not_lt.mpr (mem_inactiveIndices.mp hi)
  rw [mul_canonicalUnit]; simp [hi']

/-- Simplified product formula for two matrix units in `CanonicalInflatedAlgebra R n r`:
$e_{ij} \cdot e_{kl} = e_{il}$ if $j = k \in \mathcal{J}$ and $0$ otherwise. -/
@[simp, grind =] theorem canonicalUnit_mul_canonicalUnit_eq_ite {n r : ℕ} (i j k l : Fin n) :
    canonicalUnit R n r i j * canonicalUnit R n r k l =
      if j = k ∧ j ∈ activeIndices n r then canonicalUnit R n r i l else 0 := by
  rw [canonicalUnit_def, canonicalUnit_def, Matrix.MunnAlgebra.single_mul_single,
    Matrix.partialOne_apply]
  split_ifs with h1 h2 h3
  · simp [canonicalUnit_def]
  · exfalso; exact h2 ⟨Fin.ext h1.1, mem_activeIndices.mpr h1.2⟩
  · exfalso; exact h1 ⟨congrArg Fin.val h3.1, mem_activeIndices.mp h3.2⟩
  · simp

/-- Nested product formula for two matrix units in `CanonicalInflatedAlgebra R n r`:
$e_{ij} \cdot e_{kl} = \delta_{jk} e_{il}$ when $j, k \in \mathcal{J}$, and $0$ otherwise. -/
theorem canonicalUnit_mul_canonicalUnit {n r : ℕ} (i j k l : Fin n) :
    canonicalUnit R n r i j * canonicalUnit R n r k l =
      if j ∈ activeIndices n r ∧ k ∈ activeIndices n r then
        (if j = k then canonicalUnit R n r i l else 0)
      else 0 := by
  rw [canonicalUnit_mul_canonicalUnit_eq_ite]
  by_cases hjk : j = k
  · subst hjk; by_cases hj : j ∈ activeIndices n r <;> simp [hj]
  · simp [hjk]

/-- Product of two rectangular matrix units in `CanonicalMunnAlgebra R m n r`. -/
@[simp, grind =] theorem canonicalMunnUnit_mul_canonicalMunnUnit_eq_ite {m n r : ℕ}
    (i : Fin m) (j : Fin n) (k : Fin m) (l : Fin n) :
    canonicalMunnUnit R m n r i j * canonicalMunnUnit R m n r k l =
      if j.1 = k.1 ∧ j ∈ activeIndices n r then canonicalMunnUnit R m n r i l else 0 := by
  rw [canonicalMunnUnit_def, canonicalMunnUnit_def, Matrix.MunnAlgebra.single_mul_single,
    Matrix.partialOne_apply]
  split_ifs with h1 h2 h3
  · simp [canonicalMunnUnit_def]
  · exfalso; exact h2 ⟨h1.1, mem_activeIndices.mpr h1.2⟩
  · exfalso; exact h1 ⟨h3.1, mem_activeIndices.mp h3.2⟩
  · simp

/-- Commutator Lie bracket in `CanonicalInflatedAlgebra R n r` is `A * B - B * A`. -/
theorem canonicalInflatedAlgebra_lie_eq {n r : ℕ} (A B : CanonicalInflatedAlgebra R n r) :
    ⁅A, B⁆ = A * B - B * A := Ring.lie_def A B

/-- Commutator Lie bracket of two matrix units $e_{ij}$ and $e_{kl}$ in
`CanonicalInflatedAlgebra R n r`. -/
theorem canonicalUnit_lie_canonicalUnit {n r : ℕ} (i j k l : Fin n) :
    ⁅canonicalUnit R n r i j, canonicalUnit R n r k l⁆ =
      (if j = k ∧ j ∈ activeIndices n r then canonicalUnit R n r i l else 0) -
        (if l = i ∧ l ∈ activeIndices n r then canonicalUnit R n r k j else 0) := by
  rw [Ring.lie_def, canonicalUnit_mul_canonicalUnit_eq_ite, canonicalUnit_mul_canonicalUnit_eq_ite]

/-- Underlying matrix of `⁅A, canonicalUnit R n r x x⁆` for an active diagonal unit
`x ∈ activeIndices n r`: equals `A.toMatrix * Matrix.single x x 1 - Matrix.single x x 1 *
A.toMatrix`. -/
theorem canonicalUnit_diag_lie {n r : ℕ} (A : CanonicalInflatedAlgebra R n r) {x : Fin n}
    (hx : x ∈ activeIndices n r) :
    ⁅A, canonicalUnit R n r x x⁆.toMatrix =
      A.toMatrix * Matrix.single x x 1 - Matrix.single x x 1 * A.toMatrix := by
  rw [Ring.lie_def, mul_canonicalUnit_of_mem_activeIndices A hx,
    canonicalUnit_mul_of_mem_activeIndices A hx, Matrix.MunnAlgebra.toMatrix_sub]

/-- Entrywise formula for `⁅A, canonicalUnit R n r x x⁆.toMatrix u v` when
`x ∈ activeIndices n r`. -/
theorem canonicalUnit_diag_lie_apply {n r : ℕ} (A : CanonicalInflatedAlgebra R n r) {x : Fin n}
    (hx : x ∈ activeIndices n r) (u v : Fin n) :
    ⁅A, canonicalUnit R n r x x⁆.toMatrix u v =
      (if v = x then A.toMatrix u x else 0) - (if u = x then A.toMatrix x v else 0) := by
  rw [canonicalUnit_diag_lie A hx, Matrix.sub_apply, mul_single_one_apply, single_one_mul_apply]

end CanonicalAlgebraLaws

/-! ### Center characterization of $\mathfrak{M}_n(r)$ and rectangular canonical Munn algebras -/

section Center
variable {R : Type*} [CommRing R]

/-- Any rectangular matrix unit `Matrix.MunnAlgebra.single (Matrix.partialOne R n m r) i j 1`
with inactive row
`i ∈ inactiveIndices m r` and inactive column `j ∈ inactiveIndices n r` lies in the center of
`CanonicalMunnAlgebra R m n r`. -/
theorem single_mem_center_canonicalMunnAlgebra {m n r : ℕ} {i : Fin m} {j : Fin n}
    (hi : i ∈ inactiveIndices m r) (hj : j ∈ inactiveIndices n r) :
    Matrix.MunnAlgebra.single (Matrix.partialOne R n m r) i j 1 ∈
      NonUnitalSubalgebra.center R (CanonicalMunnAlgebra R m n r) := by
  rw [mem_inactiveIndices] at hi hj; rw [NonUnitalSubalgebra.mem_center_iff]; intro B
  apply Matrix.MunnAlgebra.ext
  have hL : Matrix.single i j (1 : R) * Matrix.partialOne R n m r = 0 := by
    have hn : ¬ (j.1 < m ∧ j.1 < r) := by omega
    rw [single_mul_partialOne_rect]; simp [hn]
  have hR : Matrix.partialOne R n m r * Matrix.single i j (1 : R) = 0 := by
    have hn : ¬ (i.1 < n ∧ i.1 < r) := by omega
    rw [partialOne_mul_single_rect]; simp [hn]
  rw [Matrix.MunnAlgebra.toMatrix_mul, Matrix.MunnAlgebra.toMatrix_mul,
    Matrix.MunnAlgebra.toMatrix_single,
    Matrix.mul_assoc B.toMatrix, hR, hL, Matrix.mul_zero, Matrix.zero_mul]

/-- Any `canonicalMunnUnit R m n r i j` with `i ∈ inactiveIndices m r` and
`j ∈ inactiveIndices n r` lies in the center of `CanonicalMunnAlgebra R m n r`. -/
theorem canonicalMunnUnit_mem_center {m n r : ℕ} {i : Fin m} {j : Fin n}
    (hi : i ∈ inactiveIndices m r) (hj : j ∈ inactiveIndices n r) :
    canonicalMunnUnit R m n r i j ∈
      NonUnitalSubalgebra.center R (CanonicalMunnAlgebra R m n r) :=
  single_mem_center_canonicalMunnAlgebra hi hj

/-- Rectangular center criterion: when `r < m ∨ r < n`, an element `A` of
`CanonicalMunnAlgebra R m n r` lies in the center if and only if `A.toMatrix i j = 0` whenever
`i ∈ activeIndices m r` or `j ∈ activeIndices n r`. -/
theorem mem_center_canonicalMunnAlgebra_iff_of_lt {m n r : ℕ} (h : r < m ∨ r < n)
    {A : CanonicalMunnAlgebra R m n r} :
    A ∈ NonUnitalSubalgebra.center R (CanonicalMunnAlgebra R m n r) ↔
      ∀ (i : Fin m) (j : Fin n),
        (i ∈ activeIndices m r ∨ j ∈ activeIndices n r) → A.toMatrix i j = 0 := by
  constructor
  · intro hA i j hij
    rw [NonUnitalSubalgebra.mem_center_iff] at hA
    rw [mem_activeIndices, mem_activeIndices] at hij
    have hcomm : ∀ (u : Fin m) (v : Fin n) (x : Fin m) (y : Fin n),
        ((Matrix.MunnAlgebra.single (Matrix.partialOne R n m r) u v 1 * A).toMatrix) x y =
          ((A * Matrix.MunnAlgebra.single (Matrix.partialOne R n m r) u v 1).toMatrix) x y :=
      fun u v x y ↦ congrFun (congrFun (congrArg Matrix.MunnAlgebra.toMatrix
        (hA (Matrix.MunnAlgebra.single (Matrix.partialOne R n m r) u v 1))) x) y
    by_cases hjm : j.1 < m ∧ j.1 < r
    · by_cases hij_val : i.1 = j.1
      · rcases (show min r (min m n) < m ∨ min r (min m n) < n by omega) with hkm | hkn
        · let u₀ : Fin m := ⟨min r (min m n), hkm⟩
          have hu₀_neg : ¬ (u₀.1 < n ∧ u₀.1 < r) := by simp [u₀]; omega
          have hstep := hcomm u₀ j u₀ j
          rw [Matrix.MunnAlgebra.toMatrix_mul, Matrix.MunnAlgebra.toMatrix_mul,
    Matrix.MunnAlgebra.toMatrix_single,
            Matrix.mul_assoc A.toMatrix, single_mul_partialOne_rect,
            partialOne_mul_single_rect] at hstep
          simp only [hjm, and_self, ↓reduceDIte, single_one_mul_apply, ↓reduceIte, hu₀_neg,
            Matrix.mul_zero, Matrix.zero_apply] at hstep
          have hi_eq : (⟨j.1, hjm.1⟩ : Fin m) = i := Fin.ext hij_val.symm
          rwa [hi_eq] at hstep
        · let v₀ : Fin n := ⟨min r (min m n), hkn⟩
          have hv₀_neg : ¬ (v₀.1 < m ∧ v₀.1 < r) := by simp [v₀]; omega
          have hin : i.1 < n ∧ i.1 < r := ⟨hij_val ▸ j.2, hij_val ▸ hjm.2⟩
          have hstep := hcomm i v₀ i v₀
          rw [Matrix.MunnAlgebra.toMatrix_mul, Matrix.MunnAlgebra.toMatrix_mul,
    Matrix.MunnAlgebra.toMatrix_single,
            Matrix.mul_assoc A.toMatrix, single_mul_partialOne_rect,
            partialOne_mul_single_rect] at hstep
          simp only [hv₀_neg, ↓reduceDIte, Matrix.zero_mul, Matrix.zero_apply, hin, and_self,
            mul_single_one_apply, ↓reduceIte] at hstep
          have hj_eq : (⟨i.1, hin.1⟩ : Fin n) = j := Fin.ext hij_val
          rw [hj_eq] at hstep; exact hstep.symm
      · let u : Fin m := ⟨j.1, hjm.1⟩
        have hiu : i ≠ u := fun heq ↦ hij_val (congrArg Fin.val heq)
        have hun : u.1 < n ∧ u.1 < r := ⟨j.2, hjm.2⟩
        have hstep := hcomm u j i j
        rw [Matrix.MunnAlgebra.toMatrix_mul, Matrix.MunnAlgebra.toMatrix_mul,
    Matrix.MunnAlgebra.toMatrix_single,
          Matrix.mul_assoc A.toMatrix, single_mul_partialOne_rect,
          partialOne_mul_single_rect] at hstep
        simp only [hjm, and_self, ↓reduceDIte, single_one_mul_apply, hiu, ↓reduceIte, hun,
          mul_single_one_apply] at hstep
        exact hstep.symm
    · have hin : i.1 < n ∧ i.1 < r := by omega
      have hij_val : i.1 ≠ j.1 := by omega
      let v : Fin n := ⟨i.1, hin.1⟩
      have hjv : j ≠ v := fun heq ↦ hij_val (congrArg Fin.val heq).symm
      have hvm : v.1 < m ∧ v.1 < r := ⟨i.2, hin.2⟩
      have hstep := hcomm i v i j
      rw [Matrix.MunnAlgebra.toMatrix_mul, Matrix.MunnAlgebra.toMatrix_mul,
    Matrix.MunnAlgebra.toMatrix_single,
        Matrix.mul_assoc A.toMatrix, single_mul_partialOne_rect,
        partialOne_mul_single_rect] at hstep
      simp only [hvm, and_self, ↓reduceDIte, single_one_mul_apply, ↓reduceIte, hin,
        mul_single_one_apply, hjv] at hstep
      exact hstep
  · intro hzero
    rw [eq_sum_canonicalMunnUnit A]
    refine sum_mem fun i _ ↦ sum_mem fun j _ ↦ ?_
    by_cases hij : i ∈ activeIndices m r ∨ j ∈ activeIndices n r
    · rw [hzero i j hij, zero_smul]; exact zero_mem _
    · rw [not_or, not_mem_activeIndices_iff, not_mem_activeIndices_iff] at hij
      exact SMulMemClass.smul_mem _ (canonicalMunnUnit_mem_center hij.1 hij.2)

/-- Span characterization of the center of `CanonicalMunnAlgebra R m n r` when `r < m ∨ r < n`. -/
theorem center_canonicalMunnAlgebra_of_lt {m n r : ℕ} (h : r < m ∨ r < n) :
    (NonUnitalSubalgebra.center R (CanonicalMunnAlgebra R m n r)).toSubmodule =
      Submodule.span R
        {X | ∃ i ∈ inactiveIndices m r, ∃ j ∈ inactiveIndices n r,
          X = canonicalMunnUnit R m n r i j} := by
  apply le_antisymm
  · intro A hA
    change A ∈ NonUnitalSubalgebra.center R (CanonicalMunnAlgebra R m n r) at hA
    have hzero := (mem_center_canonicalMunnAlgebra_iff_of_lt h).mp hA
    rw [eq_sum_canonicalMunnUnit A]
    refine Submodule.sum_mem _ fun i _ ↦ Submodule.sum_mem _ fun j _ ↦ ?_
    by_cases hij : i ∈ activeIndices m r ∨ j ∈ activeIndices n r
    · rw [hzero i j hij, zero_smul]; exact Submodule.zero_mem _
    · rw [not_or, not_mem_activeIndices_iff, not_mem_activeIndices_iff] at hij
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, hij.1, j, hij.2, rfl⟩)
  · rw [Submodule.span_le]; rintro X ⟨i, hi, j, hj, rfl⟩
    exact canonicalMunnUnit_mem_center hi hj

/-- When `inactiveIndices n r = ∅`, an element `X : CanonicalInflatedAlgebra R n r` lies in the
center if and only if `X = ⟨Matrix.scalar (Fin n) c⟩` for some scalar `c : R`. -/
theorem mem_center_canonicalInflatedAlgebra_iff_of_inactiveIndices_eq_empty {n r : ℕ}
    (h : inactiveIndices n r = ∅) {X : CanonicalInflatedAlgebra R n r} :
    X ∈ NonUnitalSubalgebra.center R (CanonicalInflatedAlgebra R n r) ↔
      ∃ c : R, X = ⟨Matrix.scalar (Fin n) c⟩ := by
  have hP : Matrix.partialOne R n n r = 1 :=
    Matrix.partialOne_eq_one_of_le R (inactiveIndices_eq_empty_iff.mp h)
  have hcenter : X ∈ NonUnitalSubalgebra.center R (CanonicalInflatedAlgebra R n r) ↔
      X.toMatrix ∈ NonUnitalSubalgebra.center R (Matrix (Fin n) (Fin n) R) := by
    rw [NonUnitalSubalgebra.mem_center_iff, NonUnitalSubalgebra.mem_center_iff]
    refine ⟨fun hX M ↦ ?_, fun hM Y ↦ Matrix.MunnAlgebra.ext ?_⟩
    · simpa [hP] using congrArg Matrix.MunnAlgebra.toMatrix (hX ⟨M⟩)
    · simpa [hP] using hM Y.toMatrix
  rw [hcenter, Matrix.mem_center_nonUnitalSubalgebra_iff, Set.mem_range]
  exact ⟨fun ⟨c, hc⟩ ↦ ⟨c, Matrix.MunnAlgebra.ext hc.symm⟩,
    fun ⟨c, hc⟩ ↦ ⟨c, (congrArg Matrix.MunnAlgebra.toMatrix hc).symm⟩⟩

/-- When `inactiveIndices n r = ∅`, the center of `CanonicalInflatedAlgebra R n r` consists
precisely of scalar multiples of the `n × n` identity matrix. -/
theorem center_canonicalInflatedAlgebra_of_inactiveIndices_eq_empty {n r : ℕ}
    (h : inactiveIndices n r = ∅) :
    (NonUnitalSubalgebra.center R (CanonicalInflatedAlgebra R n r) :
      Set (CanonicalInflatedAlgebra R n r)) =
      {X | ∃ c : R, X = ⟨Matrix.scalar (Fin n) c⟩} := by
  ext X; exact mem_center_canonicalInflatedAlgebra_iff_of_inactiveIndices_eq_empty h

/-- When `inactiveIndices n r = ∅`, summing the diagonal matrix units over `activeIndices n r`
produces `⟨Matrix.scalar (Fin n) 1⟩`. -/
theorem sum_activeIndices_canonicalUnit_diag_of_inactiveIndices_eq_empty {n r : ℕ}
    (h : inactiveIndices n r = ∅) :
    (∑ x ∈ activeIndices n r, canonicalUnit R n r x x) = ⟨Matrix.scalar (Fin n) 1⟩ := by
  have huniv : activeIndices n r = Finset.univ := activeIndices_eq_univ_iff.mpr
    (inactiveIndices_eq_empty_iff.mp h)
  apply Matrix.MunnAlgebra.ext; ext i j
  rw [huniv, Matrix.MunnAlgebra.toMatrix_sum, Matrix.sum_apply]
  simp only [toMatrix_canonicalUnit, Matrix.single_apply, Matrix.scalar_apply,
    Matrix.diagonal_apply]
  by_cases hij : i = j
  · subst hij; rw [Finset.sum_eq_single i]
    · simp
    · intro x _ hxi; simp [hxi]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  · simp only [hij, ↓reduceIte]
    exact Finset.sum_eq_zero fun x _ ↦ by
      by_cases hxi : x = i
      · subst hxi; simp [hij]
      · simp [hxi]

/-- When `inactiveIndices n r = ∅`, any scalar multiple of
`∑ x ∈ activeIndices n r, canonicalUnit R n r x x` lies in the center of
`CanonicalInflatedAlgebra R n r`. -/
theorem smul_sum_activeIndices_canonicalUnit_diag_mem_center {n r : ℕ}
    (h : inactiveIndices n r = ∅) (c : R) :
    c • (∑ x ∈ activeIndices n r, canonicalUnit R n r x x) ∈
      NonUnitalSubalgebra.center R (CanonicalInflatedAlgebra R n r) := by
  rw [sum_activeIndices_canonicalUnit_diag_of_inactiveIndices_eq_empty h,
    mem_center_canonicalInflatedAlgebra_iff_of_inactiveIndices_eq_empty h]
  refine ⟨c, Matrix.MunnAlgebra.ext ?_⟩; ext i j
  simp [Matrix.scalar_apply, Matrix.diagonal_apply, Matrix.one_apply]

/-- Any matrix unit `canonicalUnit R n r i j` with inactive indices `i, j ∈ inactiveIndices n r`
lies in the center of `CanonicalInflatedAlgebra R n r`. -/
theorem canonicalUnit_mem_center_of_mem_inactiveIndices {n r : ℕ} {i j : Fin n}
    (hi : i ∈ inactiveIndices n r) (hj : j ∈ inactiveIndices n r) :
    canonicalUnit R n r i j ∈ NonUnitalSubalgebra.center R (CanonicalInflatedAlgebra R n r) :=
  single_mem_center_canonicalMunnAlgebra hi hj

/-- Entrywise criterion for the center of `CanonicalInflatedAlgebra R n r` when
`(inactiveIndices n r).Nonempty`: `A` is central iff `A.toMatrix i j = 0` whenever `i` or `j` lies
in `activeIndices n r`. -/
theorem mem_center_canonicalInflatedAlgebra_iff_of_inactiveIndices_nonempty {n r : ℕ}
    (h : (inactiveIndices n r).Nonempty) {A : CanonicalInflatedAlgebra R n r} :
    A ∈ NonUnitalSubalgebra.center R (CanonicalInflatedAlgebra R n r) ↔
      ∀ i j : Fin n, (i ∈ activeIndices n r ∨ j ∈ activeIndices n r) → A.toMatrix i j = 0 :=
  mem_center_canonicalMunnAlgebra_iff_of_lt (Or.inl (inactiveIndices_nonempty_iff.mp h))

/-- Support-containment criterion for the center of `CanonicalInflatedAlgebra R n r` when
`(inactiveIndices n r).Nonempty`: `A` is central iff every nonzero entry `A.toMatrix i j ≠ 0` has
both `i ∈ inactiveIndices n r` and `j ∈ inactiveIndices n r`. -/
theorem mem_center_canonicalInflatedAlgebra_iff_support_subset_inactiveIndices {n r : ℕ}
    (h : (inactiveIndices n r).Nonempty) {A : CanonicalInflatedAlgebra R n r} :
    A ∈ NonUnitalSubalgebra.center R (CanonicalInflatedAlgebra R n r) ↔
      ∀ i j : Fin n, A.toMatrix i j ≠ 0 → i ∈ inactiveIndices n r ∧ j ∈ inactiveIndices n r := by
  rw [mem_center_canonicalInflatedAlgebra_iff_of_inactiveIndices_nonempty h]
  refine ⟨fun hA i j hne ↦ ?_, fun hA i j hij ↦ ?_⟩
  · rw [← not_mem_activeIndices_iff, ← not_mem_activeIndices_iff, ← not_or]
    exact fun hor ↦ hne (hA i j hor)
  · by_contra hne; rcases hA i j hne with ⟨hi, hj⟩
    rw [← not_mem_activeIndices_iff] at hi hj; exact hij.elim hi hj

/-- When `(inactiveIndices n r).Nonempty`, the center of `CanonicalInflatedAlgebra R n r` as an
`R`-submodule is the `R`-linear span of $\{e_{ij} \mid i, j \in \hat{\mathcal{J}}\}$. -/
theorem center_canonicalInflatedAlgebra_of_inactiveIndices_nonempty {n r : ℕ}
    (h : (inactiveIndices n r).Nonempty) :
    (NonUnitalSubalgebra.center R (CanonicalInflatedAlgebra R n r)).toSubmodule =
      Submodule.span R
        {X | ∃ i ∈ inactiveIndices n r, ∃ j ∈ inactiveIndices n r,
          X = canonicalUnit R n r i j} :=
  center_canonicalMunnAlgebra_of_lt (Or.inl (inactiveIndices_nonempty_iff.mp h))

end Center

/-! ### Commuting-map basis criterion and structure constants $C_{xy}^{ij}$ -/

section StructureConstants

/-- When `2` is a unit in `R`, an `R`-linear endomorphism `θ` on `CanonicalInflatedAlgebra R n r`
is a commuting map if and only if `⁅θ e_{ij}, e_{kl}⁆ = ⁅e_{ij}, θ e_{kl}⁆` for all `i, j, k, l`.
-/
theorem isCommutingMap_canonicalInflatedAlgebra_iff_of_isUnit_two {R : Type*} [CommRing R]
    {n r : ℕ} (h2 : IsUnit (2 : R))
    {θ : CanonicalInflatedAlgebra R n r →ₗ[R] CanonicalInflatedAlgebra R n r} :
    θ.IsCommutingMap ↔
      ∀ i j k l : Fin n,
        ⁅θ (canonicalUnit R n r i j), canonicalUnit R n r k l⁆ =
          ⁅canonicalUnit R n r i j, θ (canonicalUnit R n r k l)⁆ := by
  rw [LinearMap.isCommutingMap_iff_forall_mem_lie_eq h2 (canonicalBasis R n r).span_eq]
  refine ⟨fun h i j k l ↦ h _ ⟨(i, j), canonicalBasis_apply (i, j)⟩
    _ ⟨(k, l), canonicalBasis_apply (k, l)⟩, ?_⟩
  rintro h _ ⟨⟨i, j⟩, rfl⟩ _ ⟨⟨k, l⟩, rfl⟩; simpa using h i j k l

/-- Over a field `K` of characteristic not `2`, a `K`-linear map `θ` on
`CanonicalInflatedAlgebra K n r` is commuting if and only if
`⁅θ e_{ij}, e_{kl}⁆ = ⁅e_{ij}, θ e_{kl}⁆` for all matrix units $e_{ij}, e_{kl}$. -/
theorem isCommutingMap_canonicalInflatedAlgebra_iff {K : Type*} [Field K] [NeZero (2 : K)]
    {n r : ℕ} {θ : CanonicalInflatedAlgebra K n r →ₗ[K] CanonicalInflatedAlgebra K n r} :
    θ.IsCommutingMap ↔
      ∀ i j k l : Fin n,
        ⁅θ (canonicalUnit K n r i j), canonicalUnit K n r k l⁆ =
          ⁅canonicalUnit K n r i j, θ (canonicalUnit K n r k l)⁆ :=
  isCommutingMap_canonicalInflatedAlgebra_iff_of_isUnit_two
    (isUnit_iff_ne_zero.mpr (NeZero.ne (2 : K)))

section CommRingStructConst
variable {R : Type*} [CommRing R] {n r : ℕ}

/-- Structure constant $C_{xy}^{ij} \in R$ of an `R`-linear endomorphism `θ` on
`CanonicalInflatedAlgebra R n r`, defined as `(θ (canonicalUnit R n r i j)).toMatrix x y`. -/
def structConst (θ : CanonicalInflatedAlgebra R n r →ₗ[R] CanonicalInflatedAlgebra R n r)
    (i j x y : Fin n) : R :=
  (θ (canonicalUnit R n r i j)).toMatrix x y
/-- Definitional unfolding of `structConst`. -/
theorem structConst_def (θ : CanonicalInflatedAlgebra R n r →ₗ[R] CanonicalInflatedAlgebra R n r)
    (i j x y : Fin n) :
    structConst θ i j x y = (θ (canonicalUnit R n r i j)).toMatrix x y := rfl
/-- Entry `(x, y)` of `θ (canonicalUnit R n r i j)` equals `structConst θ i j x y`. -/
@[simp, grind =] theorem toMatrix_apply_canonicalUnit_eq_structConst
    (θ : CanonicalInflatedAlgebra R n r →ₗ[R] CanonicalInflatedAlgebra R n r)
    (i j x y : Fin n) :
    (θ (canonicalUnit R n r i j)).toMatrix x y = structConst θ i j x y := rfl

/-- Expansion of `θ (canonicalUnit R n r i j)` in the matrix-unit basis using `structConst`:
$\theta(e_{ij}) = \sum_{x, y} C_{xy}^{ij} e_{xy}$. -/
theorem apply_canonicalUnit_eq_sum_structConst
    (θ : CanonicalInflatedAlgebra R n r →ₗ[R] CanonicalInflatedAlgebra R n r) (i j : Fin n) :
    θ (canonicalUnit R n r i j) =
      ∑ x : Fin n, ∑ y : Fin n, structConst θ i j x y • canonicalUnit R n r x y :=
  eq_sum_canonicalUnit (θ (canonicalUnit R n r i j))

@[simp, grind =] theorem structConst_zero (i j x y : Fin n) :
    structConst (0 : CanonicalInflatedAlgebra R n r →ₗ[R] CanonicalInflatedAlgebra R n r)
      i j x y = 0 := rfl
@[simp, grind =] theorem structConst_add
    (θ₁ θ₂ : CanonicalInflatedAlgebra R n r →ₗ[R] CanonicalInflatedAlgebra R n r)
    (i j x y : Fin n) :
    structConst (θ₁ + θ₂) i j x y = structConst θ₁ i j x y + structConst θ₂ i j x y := rfl
@[simp, grind =] theorem structConst_sub
    (θ₁ θ₂ : CanonicalInflatedAlgebra R n r →ₗ[R] CanonicalInflatedAlgebra R n r)
    (i j x y : Fin n) :
    structConst (θ₁ - θ₂) i j x y = structConst θ₁ i j x y - structConst θ₂ i j x y := rfl
@[simp, grind =] theorem structConst_neg
    (θ : CanonicalInflatedAlgebra R n r →ₗ[R] CanonicalInflatedAlgebra R n r)
    (i j x y : Fin n) :
    structConst (-θ) i j x y = -structConst θ i j x y := rfl
@[simp, grind =] theorem structConst_smul (c : R)
    (θ : CanonicalInflatedAlgebra R n r →ₗ[R] CanonicalInflatedAlgebra R n r)
    (i j x y : Fin n) :
    structConst (c • θ) i j x y = c * structConst θ i j x y := rfl

/-- Structure constants of the identity map equal Kronecker deltas. -/
theorem structConst_id (i j x y : Fin n) :
    structConst (LinearMap.id : CanonicalInflatedAlgebra R n r →ₗ[R] CanonicalInflatedAlgebra R n r)
      i j x y = if i = x ∧ j = y then 1 else 0 := by
  rw [structConst_def, LinearMap.id_apply, toMatrix_canonicalUnit_apply]

/-- Entrywise evaluation of `⁅θ (canonicalUnit R n r i j), canonicalUnit R n r x x⁆.toMatrix u v`
for `x ∈ activeIndices n r` directly in terms of `structConst θ i j`. -/
theorem toMatrix_lie_canonicalUnit_diag_apply
    (θ : CanonicalInflatedAlgebra R n r →ₗ[R] CanonicalInflatedAlgebra R n r)
    (i j : Fin n) {x : Fin n} (hx : x ∈ activeIndices n r) (u v : Fin n) :
    ⁅θ (canonicalUnit R n r i j), canonicalUnit R n r x x⁆.toMatrix u v =
      (if v = x then structConst θ i j u x else 0) -
        (if u = x then structConst θ i j x v else 0) := by
  rw [canonicalUnit_diag_lie _ hx]
  simp [Matrix.sub_apply, mul_single_one_apply, single_one_mul_apply]

end CommRingStructConst
end StructureConstants
end Papers.arxiv_2605_12849
