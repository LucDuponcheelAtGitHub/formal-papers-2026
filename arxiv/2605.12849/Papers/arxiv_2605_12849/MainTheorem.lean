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

public import Papers.arxiv_2605_12849.StructureConstants

/-!
# Main Theorem: Standard and Proper Commuting Maps of Inflated Algebras

This module proves the main classification results for commuting linear maps on square inflated
algebras following Section 3 of Jia and Xiao (arXiv:2605.12849v1).

Over any commutative ring `R` and for arbitrary dimension parameters `n, r : ℕ`, we analyze a
commuting `R`-linear endomorphism `θ` on the canonical rank-`r` inflated matrix algebra
`Papers.arxiv_2605_12849.CanonicalInflatedAlgebra R n r` ($\mathfrak{M}_n(r)$) via the partition
of `Fin n` into
`Papers.arxiv_2605_12849.activeIndices n r` ($\mathcal{J}$) and
`Papers.arxiv_2605_12849.inactiveIndices n r` ($\hat{\mathcal{J}}$):
1. **Full-rank regime ($\hat{\mathcal{J}} = \emptyset$)**: subtracting $c \cdot \mathrm{id}$ for an
   off-diagonal self-coefficient $c = C_{i_0 j_0}^{i_0 j_0}$ sends every matrix unit $e_{ij}$ into
   $R \cdot \sum_{x \in \mathcal{J}} e_{xx} \subseteq Z(\mathfrak{M}_n(r))$, proving that every
   commuting map on $\mathfrak{M}_n(r)$ is proper.
2. **Rank-deficient regime ($\hat{\mathcal{J}} \neq \emptyset$)**: combining the uniform scalar
   expansion outside $\hat{\mathcal{J}} \times \hat{\mathcal{J}}$ with support containment in
   $\hat{\mathcal{J}} \times \hat{\mathcal{J}}$ on the central inactive block yields a scalar
   $c \in R$ and a central-valued linear map $\mu$ with $\theta(X) = c \cdot X + \mu(X)$, proving
   that every commuting map on $\mathfrak{M}_n(r)$ is standard.

Transporting along the rank normal-form isomorphisms over a field `K` yields the scalar-plus-central
decomposition and standardness of every commuting `K`-linear map on square matrix realizations
`Matrix.InflatedMatrixAlgebra P` ($(M_n(K), P)$) and on finite-dimensional König--Xi inflated
algebras `LinearMap.BilinForm.InflatedAlgebra` ($\mathfrak{M}(V, \gamma)$), together with properness
of every commuting `K`-linear map on the forced unitization `Unitization K γ.InflatedAlgebra`. As a
corollary of the full-rank case, every commuting `R`-linear map on the full matrix algebra $M_n(R)$
is proper.

We also establish the exact criterion characterizing when every commuting map on
`Papers.arxiv_2605_12849.CanonicalInflatedAlgebra R n r` is proper over a nontrivial commutative
ring `R`, together
with a concrete rank-`2` witness on $\mathrm{Fin}\, 3 \to \mathbb{Q}$.

## Main declarations

All declarations below reside in namespace `Papers.arxiv_2605_12849`:

- `CanonicalInflatedAlgebra.isProperCommutingMap_of_inactiveIndices_eq_empty`,
  `CanonicalInflatedAlgebra.exists_smul_add_central_of_inactiveIndices_nonempty`,
  `CanonicalInflatedAlgebra.exists_smul_add_central_of_isCommutingMap`,
  `CanonicalInflatedAlgebra.isStandardCommutingMap_of_isCommutingMap`,
  `CanonicalInflatedAlgebra.isStandardCommutingMap_iff_isCommutingMap`: properness when
  $\hat{\mathcal{J}} = \emptyset$, scalar-plus-central decomposition when
  $\hat{\mathcal{J}} \neq \emptyset$, and universal standardness of commuting maps on
  $\mathfrak{M}_n(r)$.
- `InflatedMatrixAlgebra.exists_smul_add_central_of_isCommutingMap`,
  `InflatedMatrixAlgebra.isStandardCommutingMap_of_isCommutingMap`,
  `InflatedMatrixAlgebra.isStandardCommutingMap_iff_isCommutingMap`: scalar-plus-central
  decomposition and standardness on square matrix realizations $(M_n(K), P)$ over a field.
- `BilinForm.InflatedAlgebra.exists_smul_add_central_of_isCommutingMap`,
  `BilinForm.InflatedAlgebra.isStandardCommutingMap_of_isCommutingMap`,
  `BilinForm.InflatedAlgebra.isStandardCommutingMap_iff_isCommutingMap`,
  `BilinForm.InflatedAlgebra.unitization_isProperCommutingMap_of_isCommutingMap`:
  scalar-plus-central decomposition and standardness on finite-dimensional inflated algebras
  $\mathfrak{M}(V, \gamma)$, and properness on `Unitization K γ.InflatedAlgebra`.
- `CanonicalInflatedAlgebra.isImproperCommutingMap_id_of_pos_of_inactiveIndices_nonempty`,
  `CanonicalInflatedAlgebra.nonempty_nonUnitalAlgEquiv_matrix_iff`,
  `CanonicalInflatedAlgebra.forall_isProperCommutingMap_iff_of_pos`,
  `CanonicalInflatedAlgebra.forall_isProperCommutingMap_iff_equiv_matrix_of_pos`,
  `CanonicalInflatedAlgebra.forall_isProperCommutingMap_iff`,
  `CanonicalInflatedAlgebra.rankZero_two_rat_proper_and_inactiveIndices_nonempty`: improperness of
  the identity map for $0 < r$ and $\hat{\mathcal{J}} \neq \emptyset$, equivalence with $M_n(R)$
  iff $\hat{\mathcal{J}} = \emptyset$, positive-rank and unconditional properness
  characterizations, and the rank-zero witness on $\mathfrak{M}_2(0)$ over $\mathbb{Q}$.
- `isProperCommutingMap_of_isCommutingMap_fin`, `isProperCommutingMap_of_isCommutingMap`: every
  commuting `R`-linear map on $M_n(R)$ is proper.
- `BilinForm.intendedRankTwoBilinForm`, `BilinForm.intendedRankTwoBilinForm_commuting_witness`:
  concrete rank-`2` bilinear form on $\mathrm{Fin}\, 3 \to \mathbb{Q}$ whose inflated algebra has
  all commuting maps standard while its identity map is improper.

## Source correspondence

- Source file: `Commuting_maps_1.tex` (arXiv:2605.12849v1);
  declarations listed relative to `Papers.arxiv_2605_12849`.
- Abstract ($\theta(x) = c x + \mu(x)$) and Section 1 unitization remark:
  `CanonicalInflatedAlgebra.exists_smul_add_central_of_isCommutingMap`,
  `InflatedMatrixAlgebra.exists_smul_add_central_of_isCommutingMap`,
  `BilinForm.InflatedAlgebra.exists_smul_add_central_of_isCommutingMap`,
  `BilinForm.InflatedAlgebra.unitization_isProperCommutingMap_of_isCommutingMap`.
- Section 3 main theorem:
  `CanonicalInflatedAlgebra.isProperCommutingMap_of_inactiveIndices_eq_empty`,
  `CanonicalInflatedAlgebra.exists_smul_add_central_of_inactiveIndices_nonempty`,
  `CanonicalInflatedAlgebra.isStandardCommutingMap_of_isCommutingMap`,
  `CanonicalInflatedAlgebra.isStandardCommutingMap_iff_isCommutingMap`,
  `InflatedMatrixAlgebra.isStandardCommutingMap_of_isCommutingMap`,
  `BilinForm.InflatedAlgebra.isStandardCommutingMap_of_isCommutingMap`,
  `CanonicalInflatedAlgebra.isImproperCommutingMap_id_of_pos_of_inactiveIndices_nonempty`,
  `CanonicalInflatedAlgebra.nonempty_nonUnitalAlgEquiv_matrix_iff`,
  `CanonicalInflatedAlgebra.forall_isProperCommutingMap_iff_of_pos`,
  `CanonicalInflatedAlgebra.forall_isProperCommutingMap_iff_equiv_matrix_of_pos`,
  `CanonicalInflatedAlgebra.forall_isProperCommutingMap_iff`,
  `CanonicalInflatedAlgebra.rankZero_two_rat_proper_and_inactiveIndices_nonempty`.
- Section 3 full-matrix corollary (unlabeled `\begin{corollary}` following `\label{l29}`):
  `isProperCommutingMap_of_isCommutingMap_fin`, `isProperCommutingMap_of_isCommutingMap`.

## Formalization Notes

- Statement note on the boundary case $r = 0$ in the second sentence of `\label{l29}` (see
  `README.md#formalization-notes`): when $r = 0$ and $n \ge 1$, $\hat{\mathcal{J}} = \mathbf{n}
  \neq \emptyset$ and $\mathfrak{M}_n(0)$ is not isomorphic to $M_n(K)$, yet multiplication on
  $\mathfrak{M}_n(0)$ is identically zero (`canonicalInflatedAlgebra_mul_zero`), so
  $Z(\mathfrak{M}_n(0)) = \mathfrak{M}_n(0)$ and every linear map is proper (with $z = 0$ and
  $\mu = \theta$). Thus the equivalence with $\hat{\mathcal{J}} = \emptyset$ holds for $0 < r$
  (`CanonicalInflatedAlgebra.forall_isProperCommutingMap_iff_of_pos`), whereas for general
  $r \in \mathbb{N}$ properness of all commuting maps is equivalent to $r = 0 \lor
  \hat{\mathcal{J}} = \emptyset$ (`CanonicalInflatedAlgebra.forall_isProperCommutingMap_iff`), as
  witnessed at $n = 2, r = 0$ over $\mathbb{Q}$ by
  `CanonicalInflatedAlgebra.rankZero_two_rat_proper_and_inactiveIndices_nonempty`.
-/

@[expose] public section

namespace Papers.arxiv_2605_12849

open PaperLib
open scoped Matrix

/-! ### Internal transport and basis-extension helpers -/

section PrivateTransportHelpers

private lemma mem_center_symm_of_mem_center {R A B : Type*} [CommRing R]
    [NonUnitalRing A] [Module R A] [IsScalarTower R A A] [SMulCommClass R A A]
    [NonUnitalRing B] [Module R B] [IsScalarTower R B B] [SMulCommClass R B B]
    (e : A ≃ₙₐ[R] B) {b : B} (hb : b ∈ NonUnitalSubalgebra.center R B) :
    e.symm b ∈ NonUnitalSubalgebra.center R A := by
  rw [NonUnitalSubalgebra.mem_center_iff] at hb ⊢
  intro a
  calc
    a * e.symm b = e.symm (e a) * e.symm b := by simp
    _ = e.symm (e a * b) := (map_mul e.symm _ _).symm
    _ = e.symm (b * e a) := by rw [hb (e a)]
    _ = e.symm b * a := by simp [map_mul]

private lemma exists_smul_add_central_of_conjLinearMap_aux {R A B : Type*} [CommRing R]
    [NonUnitalRing A] [Module R A] [IsScalarTower R A A] [SMulCommClass R A A]
    [NonUnitalRing B] [Module R B] [IsScalarTower R B B] [SMulCommClass R B B]
    (e : A ≃ₙₐ[R] B) {θ : A →ₗ[R] A}
    (h : ∃ c : R, ∃ μ : B →ₗ[R] B,
      (∀ y, μ y ∈ NonUnitalSubalgebra.center R B) ∧
        ∀ y, e.conjLinearMap θ y = c • y + μ y) :
    ∃ c : R, ∃ μ : A →ₗ[R] A,
      (∀ x, μ x ∈ NonUnitalSubalgebra.center R A) ∧ ∀ x, θ x = c • x + μ x := by
  rcases h with ⟨c, μ, hμ, hEq⟩
  refine ⟨c, e.symm.conjLinearMap μ, fun x ↦ ?_, fun x ↦ ?_⟩
  · simpa using mem_center_symm_of_mem_center e (hμ (e x))
  · have hx := congrArg e.symm (hEq (e x))
    simpa [map_add, map_smul] using hx

end PrivateTransportHelpers

/-! ### Commuting-map classification on `CanonicalInflatedAlgebra` -/

namespace CanonicalInflatedAlgebra

section CommRingClassification

variable {R : Type*} [CommRing R] {n r : ℕ}

private lemma forall_mem_center_of_canonicalUnit
    (μ : CanonicalInflatedAlgebra R n r →ₗ[R] CanonicalInflatedAlgebra R n r)
    (hunit : ∀ i j : Fin n,
      μ (canonicalUnit R n r i j) ∈
        NonUnitalSubalgebra.center R (CanonicalInflatedAlgebra R n r))
    (X : CanonicalInflatedAlgebra R n r) :
    μ X ∈ NonUnitalSubalgebra.center R (CanonicalInflatedAlgebra R n r) := by
  rw [eq_sum_canonicalUnit X, map_sum]
  refine sum_mem fun i _ ↦ ?_
  rw [map_sum]
  refine sum_mem fun j _ ↦ ?_
  rw [map_smul]
  exact SMulMemClass.smul_mem _ (hunit i j)

private lemma scalar_mul_eq_smul_of_inactiveIndices_eq_empty
    (h : inactiveIndices n r = ∅) (c : R) (X : CanonicalInflatedAlgebra R n r) :
    (⟨Matrix.scalar (Fin n) c⟩ : CanonicalInflatedAlgebra R n r) * X = c • X := by
  let M : Matrix (Fin n) (Fin n) R := X.toMatrix
  apply Matrix.MunnAlgebra.ext
  change Matrix.scalar (Fin n) c * Matrix.partialOne R n n r * M = c • M
  rw [Matrix.partialOne_eq_one_of_le R (inactiveIndices_eq_empty_iff.mp h), Matrix.mul_one]
  ext u v
  simp [Matrix.scalar_apply]

/-- Full-rank case ($\hat{\mathcal{J}} = \emptyset$) on `CanonicalInflatedAlgebra R n r`: over any
commutative ring `R`, when `inactiveIndices n r = ∅`, every commuting `R`-linear map `θ` on
`CanonicalInflatedAlgebra R n r` is a proper commuting map. -/
theorem isProperCommutingMap_of_inactiveIndices_eq_empty
    (h : inactiveIndices n r = ∅)
    {θ : CanonicalInflatedAlgebra R n r →ₗ[R] CanonicalInflatedAlgebra R n r}
    (hθ : θ.IsCommutingMap) :
    θ.IsProperCommutingMap := by
  by_cases hn : n ≤ 1
  · refine LinearMap.isProperCommutingMap_of_forall_mem_center fun X ↦ ?_
    rw [mem_center_canonicalInflatedAlgebra_iff_of_inactiveIndices_eq_empty h]
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hn with rfl | rfl
    · exact ⟨0, Matrix.MunnAlgebra.ext (Matrix.ext fun i ↦ Fin.elim0 i)⟩
    · refine ⟨(θ X).toMatrix 0 0, Matrix.MunnAlgebra.ext (Matrix.ext fun u v ↦ ?_)⟩
      fin_cases u
      fin_cases v
      simp [Matrix.scalar_apply]
  · have huniv : activeIndices n r = Finset.univ :=
      activeIndices_eq_univ_iff.mpr (inactiveIndices_eq_empty_iff.mp h)
    have hact : ∀ x : Fin n, x ∈ activeIndices n r := fun x ↦ huniv ▸ Finset.mem_univ x
    let i₀ : Fin n := ⟨0, by omega⟩
    let j₀ : Fin n := ⟨1, by omega⟩
    have hij₀ : i₀ ≠ j₀ := Fin.ne_of_val_ne (by simp [i₀, j₀])
    let c : R := structConst θ i₀ j₀ i₀ j₀
    let eSum : CanonicalInflatedAlgebra R n r :=
      ∑ x ∈ activeIndices n r, canonicalUnit R n r x x
    let z : CanonicalInflatedAlgebra R n r := c • eSum
    let μ : CanonicalInflatedAlgebra R n r →ₗ[R] CanonicalInflatedAlgebra R n r :=
      θ - c • LinearMap.id
    have hz : z ∈ NonUnitalSubalgebra.center R (CanonicalInflatedAlgebra R n r) :=
      smul_sum_activeIndices_canonicalUnit_diag_mem_center h c
    have hz_mul : ∀ X : CanonicalInflatedAlgebra R n r, z * X = c • X := by
      intro X
      have hz_eq : z = ⟨Matrix.scalar (Fin n) c⟩ := by
        change c • (∑ x ∈ activeIndices n r, canonicalUnit R n r x x) = _
        rw [sum_activeIndices_canonicalUnit_diag_of_inactiveIndices_eq_empty h]
        apply Matrix.MunnAlgebra.ext
        ext u v
        simp [Matrix.scalar_apply, Matrix.diagonal_apply, Matrix.one_apply]
      rw [hz_eq, scalar_mul_eq_smul_of_inactiveIndices_eq_empty h c X]
    refine (LinearMap.isProperCommutingMap_def θ).mpr
      ⟨z, hz, μ, forall_mem_center_of_canonicalUnit μ ?_, fun X ↦ ?_⟩
    · intro i j
      by_cases hij : i = j
      · subst hij
        let k : Fin n := if i = i₀ then j₀ else i₀
        have hik : i ≠ k := by
          by_cases hi : i = i₀
          · subst hi; simpa [k] using hij₀
          · simp only [k, hi, ↓reduceIte]; exact hi
        rcases commutingMap_apply_canonicalUnit_diag_of_inactiveIndices_eq_empty h hθ i with
          ⟨d, hd, hdiag⟩
        have hdk : d = structConst θ i i k k :=
          hd k (Finset.mem_erase.mpr ⟨hik.symm, hact k⟩)
        have hsub : structConst θ i i i i - d = c := by
          rw [hdk, ← structConst_self_eq_sub_left hθ (hact i) (hact k) hik]
          exact structConst_self_eq_of_mem_activeIndices hθ
            (hact i) (hact k) (hact i₀) (hact j₀) hik hij₀
        have hμ_ii : μ (canonicalUnit R n r i i) = d • eSum := by
          simp only [μ, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply]
          rw [hdiag, hsub]
          exact add_sub_cancel_right (d • eSum) (c • canonicalUnit R n r i i)
        rw [hμ_ii]
        exact smul_sum_activeIndices_canonicalUnit_diag_mem_center h d
      · rcases commutingMap_apply_canonicalUnit_offDiag_of_inactiveIndices_eq_empty h hθ hij with
          ⟨d, _, hoff⟩
        have hc_ij : structConst θ i j i j = c :=
          structConst_self_eq_of_mem_activeIndices hθ
            (hact i) (hact j) (hact i₀) (hact j₀) hij hij₀
        have hμ_ij : μ (canonicalUnit R n r i j) = d • eSum := by
          simp only [μ, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply]
          rw [hoff, hc_ij]
          exact add_sub_cancel_right (d • eSum) (c • canonicalUnit R n r i j)
        rw [hμ_ij]
        exact smul_sum_activeIndices_canonicalUnit_diag_mem_center h d
    · rw [hz_mul X]
      simp [μ]

/-- Rank-deficient case ($\hat{\mathcal{J}} \neq \emptyset$) on `CanonicalInflatedAlgebra R n r`:
over any commutative ring `R`, when `(inactiveIndices n r).Nonempty`, every commuting `R`-linear
map `θ` on `CanonicalInflatedAlgebra R n r` decomposes as `θ X = c • X + μ X` for some scalar
`c : R` and some central-valued `R`-linear map `μ`. -/
theorem exists_smul_add_central_of_inactiveIndices_nonempty
    (h : (inactiveIndices n r).Nonempty)
    {θ : CanonicalInflatedAlgebra R n r →ₗ[R] CanonicalInflatedAlgebra R n r}
    (hθ : θ.IsCommutingMap) :
    ∃ c : R, ∃ μ : CanonicalInflatedAlgebra R n r →ₗ[R] CanonicalInflatedAlgebra R n r,
      (∀ X, μ X ∈ NonUnitalSubalgebra.center R (CanonicalInflatedAlgebra R n r)) ∧
        ∀ X, θ X = c • X + μ X := by
  rcases exists_scalar_commutingMap_apply_canonicalUnit_of_inactiveIndices_nonempty h hθ with
    ⟨c, hc⟩
  let μ : CanonicalInflatedAlgebra R n r →ₗ[R] CanonicalInflatedAlgebra R n r :=
    θ - c • LinearMap.id
  refine ⟨c, μ, forall_mem_center_of_canonicalUnit μ ?_, fun X ↦ by simp [μ]⟩
  intro i j
  have hsum_mem :
      (∑ x ∈ inactiveIndices n r, ∑ y ∈ inactiveIndices n r,
        structConst θ i j x y • canonicalUnit R n r x y) ∈
        NonUnitalSubalgebra.center R (CanonicalInflatedAlgebra R n r) :=
    sum_mem fun _ hx ↦ sum_mem fun _ hy ↦
      SMulMemClass.smul_mem _ (canonicalUnit_mem_center_of_mem_inactiveIndices hx hy)
  by_cases hij : i ∈ inactiveIndices n r ∧ j ∈ inactiveIndices n r
  · have hμ_inact :
        μ (canonicalUnit R n r i j) =
          (∑ x ∈ inactiveIndices n r, ∑ y ∈ inactiveIndices n r,
            structConst θ i j x y • canonicalUnit R n r x y) -
            c • canonicalUnit R n r i j := by
      simp only [μ, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply]
      rw [commutingMap_apply_canonicalUnit_of_mem_inactiveIndices h hθ hij.1 hij.2]
    rw [hμ_inact]
    exact sub_mem hsum_mem
      (SMulMemClass.smul_mem c (canonicalUnit_mem_center_of_mem_inactiveIndices hij.1 hij.2))
  · have hsdiff :
        (i, j) ∈ (Finset.univ ×ˢ Finset.univ) \ (inactiveIndices n r ×ˢ inactiveIndices n r) :=
      Finset.mem_sdiff.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ i, Finset.mem_univ j⟩,
        fun hp ↦ hij (Finset.mem_product.mp hp)⟩
    have hμ_out :
        μ (canonicalUnit R n r i j) =
          ∑ x ∈ inactiveIndices n r, ∑ y ∈ inactiveIndices n r,
            structConst θ i j x y • canonicalUnit R n r x y := by
      simp only [μ, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply]
      rw [hc i j hsdiff, add_sub_cancel_left]
    rw [hμ_out]
    exact hsum_mem

/-- Over any commutative ring `R`, every commuting `R`-linear map `θ` on
`CanonicalInflatedAlgebra R n r` decomposes as `θ X = c • X + μ X` for a scalar `c : R` and a
central-valued `R`-linear map `μ`. -/
theorem exists_smul_add_central_of_isCommutingMap
    {θ : CanonicalInflatedAlgebra R n r →ₗ[R] CanonicalInflatedAlgebra R n r}
    (hθ : θ.IsCommutingMap) :
    ∃ c : R, ∃ μ : CanonicalInflatedAlgebra R n r →ₗ[R] CanonicalInflatedAlgebra R n r,
      (∀ X, μ X ∈ NonUnitalSubalgebra.center R (CanonicalInflatedAlgebra R n r)) ∧
        ∀ X, θ X = c • X + μ X := by
  rcases Finset.eq_empty_or_nonempty (inactiveIndices n r) with hemp | hne
  · rcases (LinearMap.isProperCommutingMap_def θ).mp
      (isProperCommutingMap_of_inactiveIndices_eq_empty hemp hθ) with ⟨z, hz, μ, hμ, hEq⟩
    rcases (mem_center_canonicalInflatedAlgebra_iff_of_inactiveIndices_eq_empty hemp).mp hz with
      ⟨c, rfl⟩
    refine ⟨c, μ, hμ, fun X ↦ ?_⟩
    rw [hEq X, scalar_mul_eq_smul_of_inactiveIndices_eq_empty hemp c X]
  · exact exists_smul_add_central_of_inactiveIndices_nonempty hne hθ

/-- Over any commutative ring `R`, every commuting `R`-linear map on
`CanonicalInflatedAlgebra R n r` is a standard commuting map. -/
theorem isStandardCommutingMap_of_isCommutingMap
    {θ : CanonicalInflatedAlgebra R n r →ₗ[R] CanonicalInflatedAlgebra R n r}
    (hθ : θ.IsCommutingMap) :
    θ.IsStandardCommutingMap := by
  rcases exists_smul_add_central_of_isCommutingMap hθ with ⟨c, μ, hμ, hEq⟩
  exact LinearMap.IsStandardCommutingMap.of_smul_add_central c μ hμ hEq

/-- An `R`-linear map on `CanonicalInflatedAlgebra R n r` is a standard commuting map if and only if
it is a commuting map. -/
theorem isStandardCommutingMap_iff_isCommutingMap
    {θ : CanonicalInflatedAlgebra R n r →ₗ[R] CanonicalInflatedAlgebra R n r} :
    θ.IsStandardCommutingMap ↔ θ.IsCommutingMap :=
  ⟨LinearMap.IsStandardCommutingMap.isCommutingMap, isStandardCommutingMap_of_isCommutingMap⟩

end CommRingClassification

/-! ### Properness characterization, full-matrix equivalence, and rank-zero witness -/

section PropernessCharacterization

variable {R : Type*} [CommRing R] [Nontrivial R] {n r : ℕ}

/-- Over a nontrivial commutative ring `R`, when `0 < r` and `(inactiveIndices n r).Nonempty`, the
identity map on `CanonicalInflatedAlgebra R n r` is an improper commuting map. -/
theorem isImproperCommutingMap_id_of_pos_of_inactiveIndices_nonempty
    (hr : 0 < r) (h : (inactiveIndices n r).Nonempty) :
    (LinearMap.id : CanonicalInflatedAlgebra R n r →ₗ[R]
      CanonicalInflatedAlgebra R n r).IsImproperCommutingMap := by
  rw [LinearMap.isImproperCommutingMap_iff]
  refine ⟨LinearMap.isCommutingMap_id, ?_⟩
  rw [LinearMap.isProperCommutingMap_def]
  rintro ⟨z, hz, μ, hμ, hid⟩
  have hrn : r < n := inactiveIndices_nonempty_iff.mp h
  let i₀ : Fin n := ⟨0, hr.trans hrn⟩
  have hi₀ : i₀ ∈ activeIndices n r := mem_activeIndices.mpr hr
  let X : CanonicalInflatedAlgebra R n r := canonicalUnit R n r i₀ i₀
  have hz_row : ∀ l : Fin n, z.toMatrix i₀ l = 0 := fun l ↦
    (mem_center_canonicalInflatedAlgebra_iff_of_inactiveIndices_nonempty h).mp hz i₀ l (Or.inl hi₀)
  have hμX : (μ X).toMatrix i₀ i₀ = 0 :=
    (mem_center_canonicalInflatedAlgebra_iff_of_inactiveIndices_nonempty h).mp (hμ X) i₀ i₀
      (Or.inl hi₀)
  have hzX : (z * X).toMatrix i₀ i₀ = 0 := by
    rw [Matrix.MunnAlgebra.toMatrix_mul, Matrix.mul_assoc, Matrix.mul_apply]
    exact Finset.sum_eq_zero fun l _ ↦ by rw [hz_row l, zero_mul]
  have h10 := congrFun (congrFun (congrArg Matrix.MunnAlgebra.toMatrix (hid X)) i₀) i₀
  rw [LinearMap.id_apply, Matrix.MunnAlgebra.toMatrix_add, Matrix.add_apply, hzX, hμX, add_zero,
    toMatrix_canonicalUnit_apply] at h10
  simp only [and_self, ↓reduceIte] at h10
  exact one_ne_zero h10

/-- Over a nontrivial commutative ring `R`, `CanonicalInflatedAlgebra R n r` is isomorphic as a
non-unital `R`-algebra to `Matrix (Fin n) (Fin n) R` if and only if `inactiveIndices n r = ∅`. -/
theorem nonempty_nonUnitalAlgEquiv_matrix_iff :
    Nonempty (CanonicalInflatedAlgebra R n r ≃ₙₐ[R] Matrix (Fin n) (Fin n) R) ↔
      inactiveIndices n r = ∅ := by
  refine ⟨fun ⟨e⟩ ↦ ?_, fun h ↦ ⟨canonicalInflatedAlgebraEquivMatrixOfInactiveEmpty h⟩⟩
  by_contra hne
  rcases Finset.nonempty_iff_ne_empty.mpr hne with ⟨j, hj⟩
  let u : CanonicalInflatedAlgebra R n r := e.symm 1
  let X : CanonicalInflatedAlgebra R n r := canonicalUnit R n r j j
  have hXu : X * u = X := EquivLike.injective e <| by
    rw [map_mul, show e u = 1 from e.apply_symm_apply 1, Matrix.mul_one]
  rw [canonicalUnit_mul_of_mem_inactiveIndices u hj] at hXu
  have h01 := congrFun (congrFun (congrArg Matrix.MunnAlgebra.toMatrix hXu) j) j
  rw [Matrix.MunnAlgebra.toMatrix_zero, Matrix.zero_apply, toMatrix_canonicalUnit_apply] at h01
  simp only [and_self, ↓reduceIte] at h01
  exact zero_ne_one h01

/-- Over a nontrivial commutative ring `R` and for positive rank parameter `0 < r`, every commuting
`R`-linear map on `CanonicalInflatedAlgebra R n r` is proper if and only if
`inactiveIndices n r = ∅`. -/
theorem forall_isProperCommutingMap_iff_of_pos (hr : 0 < r) :
    (∀ θ : CanonicalInflatedAlgebra R n r →ₗ[R] CanonicalInflatedAlgebra R n r,
      θ.IsCommutingMap → θ.IsProperCommutingMap) ↔
      inactiveIndices n r = ∅ := by
  refine ⟨fun hall ↦ ?_, fun h _ hθ ↦ isProperCommutingMap_of_inactiveIndices_eq_empty h hθ⟩
  by_contra hne
  have himp := isImproperCommutingMap_id_of_pos_of_inactiveIndices_nonempty (R := R) hr
    (Finset.nonempty_iff_ne_empty.mpr hne)
  exact (LinearMap.isImproperCommutingMap_iff.mp himp).2
    (hall LinearMap.id LinearMap.isCommutingMap_id)

/-- Over a nontrivial commutative ring `R` and for positive rank parameter `0 < r`, every commuting
`R`-linear map on `CanonicalInflatedAlgebra R n r` is proper if and only if
`CanonicalInflatedAlgebra R n r` is isomorphic as a non-unital `R`-algebra to
`Matrix (Fin n) (Fin n) R`. -/
theorem forall_isProperCommutingMap_iff_equiv_matrix_of_pos (hr : 0 < r) :
    (∀ θ : CanonicalInflatedAlgebra R n r →ₗ[R] CanonicalInflatedAlgebra R n r,
      θ.IsCommutingMap → θ.IsProperCommutingMap) ↔
      Nonempty (CanonicalInflatedAlgebra R n r ≃ₙₐ[R] Matrix (Fin n) (Fin n) R) :=
  (forall_isProperCommutingMap_iff_of_pos hr).trans nonempty_nonUnitalAlgEquiv_matrix_iff.symm

/-- Over a nontrivial commutative ring `R`, every commuting `R`-linear map on
`CanonicalInflatedAlgebra R n r` is proper if and only if `r = 0` or `inactiveIndices n r = ∅`. -/
theorem forall_isProperCommutingMap_iff :
    (∀ θ : CanonicalInflatedAlgebra R n r →ₗ[R] CanonicalInflatedAlgebra R n r,
      θ.IsCommutingMap → θ.IsProperCommutingMap) ↔
      r = 0 ∨ inactiveIndices n r = ∅ := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · simp only [true_or, iff_true]
    intro θ _
    refine LinearMap.isProperCommutingMap_of_forall_mem_center fun X ↦ ?_
    rw [NonUnitalSubalgebra.mem_center_iff]
    intro Y
    rw [canonicalInflatedAlgebra_mul_zero, canonicalInflatedAlgebra_mul_zero]
  · simp only [hr.ne', false_or]
    exact forall_isProperCommutingMap_iff_of_pos hr

end PropernessCharacterization

/-- Concrete rank-zero boundary witness on `CanonicalInflatedAlgebra ℚ 2 0`: the inactive index set
`inactiveIndices 2 0` is nonempty and `CanonicalInflatedAlgebra ℚ 2 0` is not isomorphic as a
non-unital `ℚ`-algebra to `Matrix (Fin 2) (Fin 2) ℚ`, yet every commuting `ℚ`-linear map on
`CanonicalInflatedAlgebra ℚ 2 0` is proper. -/
theorem rankZero_two_rat_proper_and_inactiveIndices_nonempty :
    (inactiveIndices 2 0).Nonempty ∧
      ¬ Nonempty (CanonicalInflatedAlgebra ℚ 2 0 ≃ₙₐ[ℚ] Matrix (Fin 2) (Fin 2) ℚ) ∧
      ∀ θ : CanonicalInflatedAlgebra ℚ 2 0 →ₗ[ℚ] CanonicalInflatedAlgebra ℚ 2 0,
        θ.IsCommutingMap → θ.IsProperCommutingMap := by
  refine ⟨inactiveIndices_nonempty_iff.mpr (by omega), ?_,
    forall_isProperCommutingMap_iff.mpr (Or.inl rfl)⟩
  rw [nonempty_nonUnitalAlgEquiv_matrix_iff, inactiveIndices_eq_empty_iff]
  omega

end CanonicalInflatedAlgebra

/-! ### Transport to square matrix realizations `(M_n(K), P)` over fields -/

namespace InflatedMatrixAlgebra

section FieldRealization

variable {K : Type*} [Field K] {n : ℕ} {P : Matrix (Fin n) (Fin n) K}

/-- Over a field `K`, every commuting `K`-linear map `θ` on the square inflated matrix algebra
`Matrix.InflatedMatrixAlgebra P` decomposes as `θ X = c • X + μ X` for some scalar `c : K` and some
central-valued `K`-linear map `μ`. -/
theorem exists_smul_add_central_of_isCommutingMap
    {θ : Matrix.InflatedMatrixAlgebra P →ₗ[K] Matrix.InflatedMatrixAlgebra P}
    (hθ : θ.IsCommutingMap) :
    ∃ c : K, ∃ μ : Matrix.InflatedMatrixAlgebra P →ₗ[K] Matrix.InflatedMatrixAlgebra P,
      (∀ X, μ X ∈ NonUnitalSubalgebra.center K (Matrix.InflatedMatrixAlgebra P)) ∧
        ∀ X, θ X = c • X + μ X :=
  exists_smul_add_central_of_conjLinearMap_aux (equivCanonical P)
    (CanonicalInflatedAlgebra.exists_smul_add_central_of_isCommutingMap
      (((equivCanonical P).isCommutingMap_conjLinearMap_iff).mpr hθ))

/-- Over a field `K`, every commuting `K`-linear map on `Matrix.InflatedMatrixAlgebra P` is a
standard
commuting map. -/
theorem isStandardCommutingMap_of_isCommutingMap
    {θ : Matrix.InflatedMatrixAlgebra P →ₗ[K] Matrix.InflatedMatrixAlgebra P}
    (hθ : θ.IsCommutingMap) :
    θ.IsStandardCommutingMap := by
  rcases exists_smul_add_central_of_isCommutingMap hθ with ⟨c, μ, hμ, hEq⟩
  exact LinearMap.IsStandardCommutingMap.of_smul_add_central c μ hμ hEq

/-- Equivalence between `LinearMap.IsStandardCommutingMap` and `LinearMap.IsCommutingMap` on
`Matrix.InflatedMatrixAlgebra P` over a field `K`. -/
theorem isStandardCommutingMap_iff_isCommutingMap
    {θ : Matrix.InflatedMatrixAlgebra P →ₗ[K] Matrix.InflatedMatrixAlgebra P} :
    θ.IsStandardCommutingMap ↔ θ.IsCommutingMap :=
  ⟨LinearMap.IsStandardCommutingMap.isCommutingMap, isStandardCommutingMap_of_isCommutingMap⟩

end FieldRealization

end InflatedMatrixAlgebra

/-! ### Transport to König--Xi inflated algebras $\mathfrak{M}(V, \gamma)$ and unitizations -/

namespace BilinForm.InflatedAlgebra

section FiniteDimensional

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  {γ : LinearMap.BilinForm K V}

/-- Over a field `K`, every commuting `K`-linear map `θ` on the König--Xi inflated algebra
`γ.InflatedAlgebra` of a bilinear form `γ` on a finite-dimensional `K`-vector space `V` decomposes
as `θ x = c • x + μ x` for some scalar `c : K` and some central-valued `K`-linear map `μ`. -/
theorem exists_smul_add_central_of_isCommutingMap
    {θ : γ.InflatedAlgebra →ₗ[K] γ.InflatedAlgebra}
    (hθ : θ.IsCommutingMap) :
    ∃ c : K, ∃ μ : γ.InflatedAlgebra →ₗ[K] γ.InflatedAlgebra,
      (∀ x, μ x ∈ NonUnitalSubalgebra.center K γ.InflatedAlgebra) ∧
        ∀ x, θ x = c • x + μ x := by
  let b := Module.finBasis K V
  let e := BilinForm.inflatedAlgebraEquivCanonical γ b
  exact exists_smul_add_central_of_conjLinearMap_aux e
    (CanonicalInflatedAlgebra.exists_smul_add_central_of_isCommutingMap
      ((e.isCommutingMap_conjLinearMap_iff).mpr hθ))

/-- Over a field `K`, every commuting `K`-linear map on the inflated algebra `γ.InflatedAlgebra` of
a bilinear form `γ` on a finite-dimensional `K`-vector space `V` is a standard commuting map. -/
theorem isStandardCommutingMap_of_isCommutingMap
    {θ : γ.InflatedAlgebra →ₗ[K] γ.InflatedAlgebra}
    (hθ : θ.IsCommutingMap) :
    θ.IsStandardCommutingMap := by
  rcases exists_smul_add_central_of_isCommutingMap hθ with ⟨c, μ, hμ, hEq⟩
  exact LinearMap.IsStandardCommutingMap.of_smul_add_central c μ hμ hEq

/-- Equivalence between `LinearMap.IsStandardCommutingMap` and `LinearMap.IsCommutingMap` on
`γ.InflatedAlgebra` for a bilinear form `γ` on a finite-dimensional `K`-vector space `V`. -/
theorem isStandardCommutingMap_iff_isCommutingMap
    {θ : γ.InflatedAlgebra →ₗ[K] γ.InflatedAlgebra} :
    θ.IsStandardCommutingMap ↔ θ.IsCommutingMap :=
  ⟨LinearMap.IsStandardCommutingMap.isCommutingMap, isStandardCommutingMap_of_isCommutingMap⟩

/-- Over a field `K`, for any bilinear form `γ` on a finite-dimensional `K`-vector space `V`, every
commuting `K`-linear map on the forced unitization `Unitization K γ.InflatedAlgebra` is a proper
commuting map. -/
theorem unitization_isProperCommutingMap_of_isCommutingMap
    {Φ : Unitization K γ.InflatedAlgebra →ₗ[K] Unitization K γ.InflatedAlgebra}
    (hΦ : Φ.IsCommutingMap) :
    Φ.IsProperCommutingMap :=
  (Unitization.forall_isStandardCommutingMap_iff_unitization_isProper (R := K)
    (A := γ.InflatedAlgebra)).mp
    (fun _ ↦ isStandardCommutingMap_of_isCommutingMap) Φ hΦ

end FiniteDimensional

end BilinForm.InflatedAlgebra

/-! ### Properness of commuting maps on $M_n(R)$ -/

-- Full matrix algebras $M_n(R)$

/-- Over any commutative ring `R`, every commuting `R`-linear map on `Matrix (Fin n) (Fin n) R` is a
proper commuting map. -/
theorem isProperCommutingMap_of_isCommutingMap_fin {R : Type*} [CommRing R] {n : ℕ}
    {θ : Matrix (Fin n) (Fin n) R →ₗ[R] Matrix (Fin n) (Fin n) R}
    (hθ : θ.IsCommutingMap) :
    θ.IsProperCommutingMap := by
  let e := (canonicalInflatedAlgebraSelfEquivMatrix R n).symm
  rw [← e.isProperCommutingMap_conjLinearMap_iff]
  exact CanonicalInflatedAlgebra.isProperCommutingMap_of_inactiveIndices_eq_empty
    (inactiveIndices_eq_empty_iff.mpr le_rfl) ((e.isCommutingMap_conjLinearMap_iff).mpr hθ)

/-- Over any commutative ring `R` and finite index type `ι`, every commuting `R`-linear map on
`Matrix ι ι R` is a proper commuting map. -/
theorem isProperCommutingMap_of_isCommutingMap {ι R : Type*} [CommRing R] [Fintype ι]
    {θ : Matrix ι ι R →ₗ[R] Matrix ι ι R}
    (hθ : θ.IsCommutingMap) :
    θ.IsProperCommutingMap := by
  classical
  let eAlg := Matrix.reindexAlgEquiv R R (Fintype.equivFin ι)
  let e : Matrix ι ι R ≃ₙₐ[R] Matrix (Fin (Fintype.card ι)) (Fin (Fintype.card ι)) R :=
    { eAlg.toRingEquiv with map_smul' := map_smul eAlg }
  rw [← e.isProperCommutingMap_conjLinearMap_iff]
  exact isProperCommutingMap_of_isCommutingMap_fin
    ((e.isCommutingMap_conjLinearMap_iff).mpr hθ)

/-! ### Concrete rank-`2` bilinear-form witness on $\mathrm{Fin}\, 3 \to \mathbb{Q}$ -/

namespace BilinForm

/-- Concrete rank-`2` bilinear form on `Fin 3 → ℚ` represented in the standard basis by
`Matrix.partialOne ℚ 3 3 2`. -/
def intendedRankTwoBilinForm : LinearMap.BilinForm ℚ (Fin 3 → ℚ) :=
  Matrix.toBilin' (Matrix.partialOne ℚ 3 3 2)

/-- Definitional unfolding of `BilinForm.intendedRankTwoBilinForm`. -/
theorem intendedRankTwoBilinForm_def :
    intendedRankTwoBilinForm = Matrix.toBilin' (Matrix.partialOne ℚ 3 3 2) := rfl

/-- Joint non-vacuity witness on `intendedRankTwoBilinForm` ($n = 3$, $r = 2$ over $\mathbb{Q}$):
its Gram matrix in the standard basis has rank `2`, every commuting `ℚ`-linear map on its inflated
algebra is standard, and the identity map on its inflated algebra is an improper commuting map. -/
theorem intendedRankTwoBilinForm_commuting_witness :
    (LinearMap.BilinForm.toMatrix (Pi.basisFun ℚ (Fin 3)) intendedRankTwoBilinForm).rank = 2 ∧
      (∀ θ : intendedRankTwoBilinForm.InflatedAlgebra →ₗ[ℚ]
        intendedRankTwoBilinForm.InflatedAlgebra,
        θ.IsCommutingMap → θ.IsStandardCommutingMap) ∧
      (LinearMap.id :
        intendedRankTwoBilinForm.InflatedAlgebra →ₗ[ℚ]
          intendedRankTwoBilinForm.InflatedAlgebra).IsImproperCommutingMap := by
  have hmat :
      LinearMap.BilinForm.toMatrix (Pi.basisFun ℚ (Fin 3)) intendedRankTwoBilinForm =
        Matrix.partialOne ℚ 3 3 2 := by
    rw [intendedRankTwoBilinForm_def, ← Matrix.toBilin_basisFun,
      LinearMap.BilinForm.toMatrix_toBilin]
  have hrank :
      (LinearMap.BilinForm.toMatrix (Pi.basisFun ℚ (Fin 3)) intendedRankTwoBilinForm).rank = 2 := by
    rw [hmat, Matrix.rank_partialOne]
    decide
  refine ⟨hrank, fun _ ↦ InflatedAlgebra.isStandardCommutingMap_of_isCommutingMap, ?_⟩
  let b := Pi.basisFun ℚ (Fin 3)
  let e := inflatedAlgebraEquivCanonical intendedRankTwoBilinForm b
  have hid : e.conjLinearMap LinearMap.id = LinearMap.id := by
    ext y
    simp
  rw [← e.isImproperCommutingMap_conjLinearMap_iff, hid]
  have hr_pos : 0 < (LinearMap.BilinForm.toMatrix b intendedRankTwoBilinForm).rank := by
    change 0 < (LinearMap.BilinForm.toMatrix (Pi.basisFun ℚ (Fin 3)) intendedRankTwoBilinForm).rank
    omega
  have hinact :
      (inactiveIndices 3
        (LinearMap.BilinForm.toMatrix b intendedRankTwoBilinForm).rank).Nonempty := by
    rw [inactiveIndices_nonempty_iff]
    change (LinearMap.BilinForm.toMatrix (Pi.basisFun ℚ (Fin 3)) intendedRankTwoBilinForm).rank < 3
    omega
  exact CanonicalInflatedAlgebra.isImproperCommutingMap_id_of_pos_of_inactiveIndices_nonempty
    hr_pos hinact

end BilinForm

end Papers.arxiv_2605_12849
