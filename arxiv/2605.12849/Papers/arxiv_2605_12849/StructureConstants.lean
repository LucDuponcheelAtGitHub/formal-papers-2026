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

public import Papers.arxiv_2605_12849.Defs

/-!
# Structure Constants of Commuting Maps on Canonical Inflated Algebras

This module determines the structure constants $C_{xy}^{ij}$ of commuting linear maps $\theta$ on
the canonical rank-`r` square inflated matrix algebra
`Papers.arxiv_2605_12849.CanonicalInflatedAlgebra R n r`
($\mathfrak{M}_n(r)$) following Section 3 (Lemmas 3.2--3.8) of Jia and Xiao (arXiv:2605.12849v1).

Because polarization `LinearMap.IsCommutingMap.lie_eq` ($\lbrack \theta(x), y \rbrack =
\lbrack x, \theta(y) \rbrack$) and self-commutation `LinearMap.IsCommutingMap.lie_self`
($\lbrack \theta(x), x \rbrack = 0$) hold without characteristic hypotheses for every commuting
linear endomorphism, all structure-constant identities in Section 3 hold over an arbitrary
commutative ring `R` and arbitrary dimension parameters `n, r : ℕ`.

Given the partition of `Fin n` into `Papers.arxiv_2605_12849.activeIndices n r` ($\mathcal{J}$)
and
`Papers.arxiv_2605_12849.inactiveIndices n r` ($\hat{\mathcal{J}}$), we establish:
1. **Support of $\theta(e_{ii})$ and $\theta(e_{ij})$** (Lemma 3.2): off-diagonal active entries of
   $\theta(e_{ii})$ vanish, off-diagonal active entries of $\theta(e_{ij})$ ($i \neq j$) vanish
   away from $(i, j)$, and the diagonal-to-off-diagonal coefficient relations
   $C_{ij}^{ij} = C_{ii}^{ii} - C_{jj}^{ii} = C_{jj}^{jj} - C_{ii}^{jj}$ ($i \neq j \in
   \mathcal{J}$), $C_{ij}^{ij} = C_{ii}^{ii}$ ($i \in \mathcal{J}, j \in \hat{\mathcal{J}}$), and
   $C_{ij}^{ij} = C_{jj}^{jj}$ ($i \in \hat{\mathcal{J}}, j \in \mathcal{J}$) hold.
2. **Uniformity and vanishing of active diagonal coefficients** (Lemmas 3.3 and 3.5, Corollaries
   3.4 and 3.6): $C_{kk}^{ii}$ is constant over $k \in \mathcal{J} \setminus \{i\}$ and vanishes
   when $\hat{\mathcal{J}} \neq \emptyset$; for $i \neq j$, $C_{kk}^{ij}$ is constant over
   $k \in \mathcal{J}$ and vanishes when $\hat{\mathcal{J}} \neq \emptyset$.
3. **Constancy of $C_{ij}^{ij}$ and uniform scalar-plus-central expansion** (Lemmas 3.7 and 3.8):
   $C_{ij}^{ij} = C_{kl}^{kl}$ for distinct pairs in $\mathcal{J}$, and when
   $\hat{\mathcal{J}} \neq \emptyset$, a single scalar $c \in R$ governs $\theta(e_{ij}) = c e_{ij}
   + \sum_{x, y \in \hat{\mathcal{J}}} C_{xy}^{ij} e_{xy}$ across all $(i, j) \notin
   \hat{\mathcal{J}} \times \hat{\mathcal{J}}$.

## Main declarations

All declarations below reside in namespace `Papers.arxiv_2605_12849`:

- `commutingMap_apply_canonicalUnit_diag`, `commutingMap_apply_canonicalUnit_offDiag`,
  `structConst_diag_eq_zero_of_ne`, `structConst_eq_zero_of_ne_of_pair_ne`,
  `structConst_self_eq_sub_left`, `structConst_self_eq_sub_right`,
  `structConst_self_eq_diag_left`, `structConst_self_eq_diag_right`: support formulas
  and self-coefficient relations for $\theta(e_{ii})$ and $\theta(e_{ij})$.
- `structConst_diag_eq_of_mem_activeIndices_erase`,
  `structConst_diag_eq_zero_of_inactiveIndices_nonempty`,
  `commutingMap_apply_canonicalUnit_diag_of_inactiveIndices_eq_empty`,
  `commutingMap_apply_canonicalUnit_diag_of_inactiveIndices_nonempty`: uniformity/vanishing
  of $C_{kk}^{ii}$ for $k \in \mathcal{J} \setminus \{i\}$ and resulting expansions of
  $\theta(e_{ii})$.
- `structConst_offDiag_eq_of_mem_activeIndices`,
  `structConst_offDiag_eq_zero_of_inactiveIndices_nonempty`,
  `commutingMap_apply_canonicalUnit_offDiag_of_inactiveIndices_eq_empty`,
  `commutingMap_apply_canonicalUnit_offDiag_of_inactiveIndices_nonempty`,
  `commutingMap_apply_canonicalUnit_of_inactiveIndices_nonempty`,
  `commutingMap_apply_canonicalUnit_of_mem_inactiveIndices`: uniformity/vanishing of
  $C_{kk}^{ij}$ ($i \neq j$, $k \in \mathcal{J}$) and resulting expansions of $\theta(e_{ij})$.
- `structConst_self_eq_of_mem_activeIndices`, `structConst_self_eq_of_inactiveIndices_nonempty`,
  `exists_scalar_commutingMap_apply_canonicalUnit_of_inactiveIndices_nonempty`: constancy of
  $C_{ij}^{ij}$ and uniform scalar-plus-inactive expansion when $\hat{\mathcal{J}} \neq \emptyset$.

## Source correspondence

- Source file: `Commuting_maps_1.tex` (arXiv:2605.12849v1);
  declarations listed relative to `Papers.arxiv_2605_12849`.
- Lemma 3.2:
  `commutingMap_apply_canonicalUnit_diag`, `commutingMap_apply_canonicalUnit_offDiag`,
  `structConst_diag_eq_zero_of_ne`, `structConst_eq_zero_of_ne_of_pair_ne`,
  `structConst_self_eq_sub_left`, `structConst_self_eq_sub_right`,
  `structConst_self_eq_diag_left`, `structConst_self_eq_diag_right`.
- Lemma 3.3: `structConst_diag_eq_of_mem_activeIndices_erase`,
  `structConst_diag_eq_zero_of_inactiveIndices_nonempty`.
- Corollary 3.4:
  `commutingMap_apply_canonicalUnit_diag_of_inactiveIndices_eq_empty`,
  `commutingMap_apply_canonicalUnit_diag_of_inactiveIndices_nonempty`.
- Lemma 3.5: `structConst_offDiag_eq_of_mem_activeIndices`,
  `structConst_offDiag_eq_zero_of_inactiveIndices_nonempty`.
- Corollary 3.6:
  `commutingMap_apply_canonicalUnit_offDiag_of_inactiveIndices_eq_empty`,
  `commutingMap_apply_canonicalUnit_offDiag_of_inactiveIndices_nonempty`,
  `commutingMap_apply_canonicalUnit_of_inactiveIndices_nonempty`,
  `commutingMap_apply_canonicalUnit_of_mem_inactiveIndices`.
- Lemma 3.7: `structConst_self_eq_of_mem_activeIndices`,
  `structConst_self_eq_of_inactiveIndices_nonempty`.
- Lemma 3.8:
  `exists_scalar_commutingMap_apply_canonicalUnit_of_inactiveIndices_nonempty`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2605_12849

open PaperLib
open scoped Matrix

section PrivateHelpers

variable {R : Type*} [CommRing R] {n r : ℕ}

private lemma ne_of_mem_active_of_mem_inactive {i j : Fin n}
    (hi : i ∈ activeIndices n r) (hj : j ∈ inactiveIndices n r) : i ≠ j :=
  fun h ↦ Finset.disjoint_left.mp (disjoint_activeIndices_inactiveIndices n r) hi (h ▸ hj)

private lemma mem_active_or_mem_inactive (i : Fin n) :
    i ∈ activeIndices n r ∨ i ∈ inactiveIndices n r := by
  by_cases hi : i ∈ activeIndices n r
  · exact Or.inl hi
  · exact Or.inr (not_mem_activeIndices_iff.mp hi)

private lemma toMatrix_sum_activeIndices_diag_apply (f : Fin n → R) (u v : Fin n) :
    (∑ x ∈ activeIndices n r, f x • canonicalUnit R n r x x).toMatrix u v =
      if u = v ∧ u ∈ activeIndices n r then f u else 0 := by
  rw [Matrix.MunnAlgebra.toMatrix_sum, Matrix.sum_apply]
  simp only [Matrix.MunnAlgebra.toMatrix_smul, Matrix.smul_apply, toMatrix_canonicalUnit_apply,
    smul_eq_mul, mul_ite, mul_one, mul_zero]
  by_cases h : u = v ∧ u ∈ activeIndices n r
  · rcases h with ⟨rfl, hu⟩
    simp only [and_self, hu, ↓reduceIte]
    rw [Finset.sum_eq_single u]
    · simp
    · intro x _ hxu; simp [hxu]
    · intro hu'; exact absurd hu hu'
  · simp only [h, ↓reduceIte]
    refine Finset.sum_eq_zero fun x hx ↦ ?_
    by_cases hxu : x = u
    · subst hxu
      have hxv : x ≠ v := fun hxv ↦ h ⟨hxv, hx⟩
      simp [hxv]
    · simp [hxu]

private lemma toMatrix_sum_finset_pair_apply (s : Finset (Fin n × Fin n))
    (g : Fin n → Fin n → R) (u v : Fin n) :
    (∑ xy ∈ s, g xy.1 xy.2 • canonicalUnit R n r xy.1 xy.2).toMatrix u v =
      if (u, v) ∈ s then g u v else 0 := by
  rw [Matrix.MunnAlgebra.toMatrix_sum, Matrix.sum_apply]
  simp only [Matrix.MunnAlgebra.toMatrix_smul, Matrix.smul_apply, toMatrix_canonicalUnit_apply,
    smul_eq_mul, mul_ite, mul_one, mul_zero]
  by_cases huv : (u, v) ∈ s
  · simp only [huv, ↓reduceIte]
    rw [Finset.sum_eq_single (u, v)]
    · simp
    · rintro ⟨x, y⟩ _ hne
      have hnot : ¬ (x = u ∧ y = v) := fun ⟨rfl, rfl⟩ ↦ hne rfl
      simp [hnot]
    · intro hnot; exact absurd huv hnot
  · simp only [huv, ↓reduceIte]
    refine Finset.sum_eq_zero fun ⟨x, y⟩ hxy ↦ ?_
    have hnot : ¬ (x = u ∧ y = v) := fun ⟨rfl, rfl⟩ ↦ huv hxy
    simp [hnot]

private lemma toMatrix_sum_inactiveIndices_apply (g : Fin n → Fin n → R) (u v : Fin n) :
    (∑ x ∈ inactiveIndices n r, ∑ y ∈ inactiveIndices n r,
      g x y • canonicalUnit R n r x y).toMatrix u v =
      if u ∈ inactiveIndices n r ∧ v ∈ inactiveIndices n r then g u v else 0 := by
  rw [← Finset.sum_product',
    toMatrix_sum_finset_pair_apply (inactiveIndices n r ×ˢ inactiveIndices n r) g u v]
  simp [Finset.mem_product]

private lemma lie_swap (A B : CanonicalInflatedAlgebra R n r) : ⁅A, B⁆ = -⁅B, A⁆ := by
  rw [canonicalInflatedAlgebra_lie_eq, canonicalInflatedAlgebra_lie_eq, neg_sub]

private lemma lie_add_left (A₁ A₂ B : CanonicalInflatedAlgebra R n r) :
    ⁅A₁ + A₂, B⁆ = ⁅A₁, B⁆ + ⁅A₂, B⁆ := by
  simp only [canonicalInflatedAlgebra_lie_eq, add_mul, mul_add]
  abel

private lemma lie_add_right (A B₁ B₂ : CanonicalInflatedAlgebra R n r) :
    ⁅A, B₁ + B₂⁆ = ⁅A, B₁⁆ + ⁅A, B₂⁆ := by
  simp only [canonicalInflatedAlgebra_lie_eq, mul_add, add_mul]
  abel

private lemma lie_smul_left (c : R) (A B : CanonicalInflatedAlgebra R n r) :
    ⁅c • A, B⁆ = c • ⁅A, B⁆ := by
  simp only [canonicalInflatedAlgebra_lie_eq, smul_mul_assoc, mul_smul_comm, smul_sub]

private lemma lie_smul_right (c : R) (A B : CanonicalInflatedAlgebra R n r) :
    ⁅A, c • B⁆ = c • ⁅A, B⁆ := by
  simp only [canonicalInflatedAlgebra_lie_eq, mul_smul_comm, smul_mul_assoc, smul_sub]

private lemma lie_sum_left {ι : Type*} (s : Finset ι)
    (f : ι → CanonicalInflatedAlgebra R n r) (B : CanonicalInflatedAlgebra R n r) :
    ⁅∑ x ∈ s, f x, B⁆ = ∑ x ∈ s, ⁅f x, B⁆ := by
  induction s using Finset.cons_induction with
  | empty => simp [canonicalInflatedAlgebra_lie_eq]
  | cons a s ha ih => rw [Finset.sum_cons, lie_add_left, ih, Finset.sum_cons]

private lemma lie_eq_zero_of_mem_center_left {Z : CanonicalInflatedAlgebra R n r}
    (hZ : Z ∈ NonUnitalSubalgebra.center R (CanonicalInflatedAlgebra R n r))
    (A : CanonicalInflatedAlgebra R n r) : ⁅Z, A⁆ = 0 := by
  rw [canonicalInflatedAlgebra_lie_eq, (NonUnitalSubalgebra.mem_center_iff.mp hZ A).symm, sub_self]

private lemma lie_eq_zero_of_mem_center_right {Z : CanonicalInflatedAlgebra R n r}
    (hZ : Z ∈ NonUnitalSubalgebra.center R (CanonicalInflatedAlgebra R n r))
    (A : CanonicalInflatedAlgebra R n r) : ⁅A, Z⁆ = 0 := by
  rw [canonicalInflatedAlgebra_lie_eq, NonUnitalSubalgebra.mem_center_iff.mp hZ A, sub_self]

private lemma sum_inactiveIndices_mem_center (g : Fin n → Fin n → R) :
    (∑ x ∈ inactiveIndices n r, ∑ y ∈ inactiveIndices n r,
      g x y • canonicalUnit R n r x y) ∈
      NonUnitalSubalgebra.center R (CanonicalInflatedAlgebra R n r) :=
  sum_mem fun _ hx ↦ sum_mem fun _ hy ↦
    SMulMemClass.smul_mem _ (canonicalUnit_mem_center_of_mem_inactiveIndices hx hy)

private lemma sum_inactiveProduct_erase_mem_center (g : Fin n → Fin n → R) (p : Fin n × Fin n) :
    (∑ xy ∈ (inactiveIndices n r ×ˢ inactiveIndices n r).erase p,
      g xy.1 xy.2 • canonicalUnit R n r xy.1 xy.2) ∈
      NonUnitalSubalgebra.center R (CanonicalInflatedAlgebra R n r) := by
  refine sum_mem fun xy hxy ↦ ?_
  rcases Finset.mem_product.mp (Finset.mem_of_mem_erase hxy) with ⟨hx, hy⟩
  exact SMulMemClass.smul_mem _ (canonicalUnit_mem_center_of_mem_inactiveIndices hx hy)

private lemma sum_activeIndices_diag_lie_canonicalUnit (f : Fin n → R) (k l : Fin n) :
    ⁅∑ x ∈ activeIndices n r, f x • canonicalUnit R n r x x, canonicalUnit R n r k l⁆ =
      ((if k ∈ activeIndices n r then f k else 0) -
        (if l ∈ activeIndices n r then f l else 0)) • canonicalUnit R n r k l := by
  rw [lie_sum_left]
  have hterm : ∀ x ∈ activeIndices n r,
      ⁅f x • canonicalUnit R n r x x, canonicalUnit R n r k l⁆ =
        (if x = k then f k • canonicalUnit R n r k l else 0) -
          (if x = l then f l • canonicalUnit R n r k l else 0) := by
    intro x hx
    rw [lie_smul_left, canonicalUnit_lie_canonicalUnit, smul_sub]
    congr 1
    · by_cases hxk : x = k
      · subst hxk; simp [hx]
      · simp [hxk]
    · by_cases hxl : x = l
      · subst hxl; simp [hx]
      · simp [hxl, Ne.symm hxl]
  rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq',
    sub_smul]
  split_ifs <;> simp

private lemma canonicalUnit_lie_sum_activeIndices_diag (f : Fin n → R) (i j : Fin n) :
    ⁅canonicalUnit R n r i j, ∑ x ∈ activeIndices n r, f x • canonicalUnit R n r x x⁆ =
      ((if j ∈ activeIndices n r then f j else 0) -
        (if i ∈ activeIndices n r then f i else 0)) • canonicalUnit R n r i j := by
  rw [lie_swap, sum_activeIndices_diag_lie_canonicalUnit, ← neg_smul, neg_sub]

private lemma toMatrix_canonicalUnit_lie_apply_right {i j k l : Fin n} (hij : i ≠ j) :
    (⁅canonicalUnit R n r i j, canonicalUnit R n r k l⁆).toMatrix k l = 0 := by
  rw [canonicalUnit_lie_canonicalUnit, Matrix.MunnAlgebra.toMatrix_sub, Matrix.sub_apply]
  have h1 : (if j = k ∧ j ∈ activeIndices n r then canonicalUnit R n r i l else 0).toMatrix k l =
      0 := by
    split_ifs with hjk
    · have hik : i ≠ k := fun h ↦ hij (h.trans hjk.1.symm)
      rw [toMatrix_canonicalUnit_apply]; simp [hik]
    · rfl
  have h2 : (if l = i ∧ l ∈ activeIndices n r then canonicalUnit R n r k j else 0).toMatrix k l =
      0 := by
    split_ifs with hli
    · have hjl : j ≠ l := fun h ↦ hij (hli.1.symm.trans h.symm)
      rw [toMatrix_canonicalUnit_apply]; simp [hjl]
    · rfl
  rw [h1, h2, sub_self]

end PrivateHelpers

/-! ### Support of $\theta(e_{ii})$, $\theta(e_{ij})$, and self-coefficient relations -/

section SupportAndSelfCoefficients

variable {R : Type*} [CommRing R] {n r : ℕ}
  {θ : CanonicalInflatedAlgebra R n r →ₗ[R] CanonicalInflatedAlgebra R n r}

private lemma structConst_eq_zero_of_lie_diag_eq_zero (i j : Fin n) {x y : Fin n}
    (hx : x ∈ activeIndices n r) (hyx : y ≠ x)
    (hlie : ⁅θ (canonicalUnit R n r i j), canonicalUnit R n r x x⁆ = 0) :
    structConst θ i j x y = 0 ∧ structConst θ i j y x = 0 := by
  have h1 := congrFun (congrFun (congrArg Matrix.MunnAlgebra.toMatrix hlie) x) y
  have h2 := congrFun (congrFun (congrArg Matrix.MunnAlgebra.toMatrix hlie) y) x
  rw [toMatrix_lie_canonicalUnit_diag_apply θ i j hx x y, Matrix.MunnAlgebra.toMatrix_zero,
    Matrix.zero_apply] at h1
  rw [toMatrix_lie_canonicalUnit_diag_apply θ i j hx y x, Matrix.MunnAlgebra.toMatrix_zero,
    Matrix.zero_apply] at h2
  simp only [hyx, ↓reduceIte, zero_sub, neg_eq_zero, sub_zero] at h1 h2
  exact ⟨h1, h2⟩

private lemma structConst_diag_eq_zero_of_self_active (hθ : θ.IsCommutingMap)
    {i y : Fin n} (hi : i ∈ activeIndices n r) (hyi : y ≠ i) :
    structConst θ i i i y = 0 ∧ structConst θ i i y i = 0 :=
  structConst_eq_zero_of_lie_diag_eq_zero i i hi hyi (hθ.lie_self (canonicalUnit R n r i i))

private lemma structConst_diag_eq_zero_of_active (hθ : θ.IsCommutingMap)
    (i : Fin n) {x y : Fin n} (hx : x ∈ activeIndices n r) (hyx : y ≠ x) :
    structConst θ i i x y = 0 ∧ structConst θ i i y x = 0 := by
  by_cases hxi : x = i
  · subst hxi
    exact structConst_diag_eq_zero_of_self_active hθ hx hyx
  · by_cases hi : i ∈ activeIndices n r
    · by_cases hyi : y = i
      · subst hyi
        have h := structConst_diag_eq_zero_of_self_active hθ hi hxi
        exact ⟨h.2, h.1⟩
      · have hlie := hθ.lie_eq (canonicalUnit R n r i i) (canonicalUnit R n r x x)
        rw [lie_swap (canonicalUnit R n r i i)] at hlie
        have h1 := congrFun (congrFun (congrArg Matrix.MunnAlgebra.toMatrix hlie) x) y
        have h2 := congrFun (congrFun (congrArg Matrix.MunnAlgebra.toMatrix hlie) y) x
        rw [toMatrix_lie_canonicalUnit_diag_apply θ i i hx x y, Matrix.MunnAlgebra.toMatrix_neg,
          Matrix.neg_apply, toMatrix_lie_canonicalUnit_diag_apply θ x x hi x y] at h1
        rw [toMatrix_lie_canonicalUnit_diag_apply θ i i hx y x, Matrix.MunnAlgebra.toMatrix_neg,
          Matrix.neg_apply, toMatrix_lie_canonicalUnit_diag_apply θ x x hi y x] at h2
        simp only [hyx, hxi, hyi, ↓reduceIte, zero_sub, sub_self, neg_zero, neg_eq_zero,
          sub_zero] at h1 h2
        exact ⟨h1, h2⟩
    · have hi' : i ∈ inactiveIndices n r := not_mem_activeIndices_iff.mp hi
      have hlie := hθ.lie_eq (canonicalUnit R n r i i) (canonicalUnit R n r x x)
      rw [lie_eq_zero_of_mem_center_left
        (canonicalUnit_mem_center_of_mem_inactiveIndices hi' hi')] at hlie
      exact structConst_eq_zero_of_lie_diag_eq_zero i i hx hyx hlie

/-- Off-diagonal structure constants $C_{xy}^{ii}$ ($x \neq y$) of a commuting map `θ` vanish
whenever `x` or `y` lies in `activeIndices n r`. -/
theorem structConst_diag_eq_zero_of_ne (hθ : θ.IsCommutingMap) (i : Fin n) {x y : Fin n}
    (hxy : x ≠ y) (hact : x ∈ activeIndices n r ∨ y ∈ activeIndices n r) :
    structConst θ i i x y = 0 := by
  rcases hact with hx | hy
  · exact (structConst_diag_eq_zero_of_active hθ i hx hxy.symm).1
  · exact (structConst_diag_eq_zero_of_active hθ i hy hxy).2

/-- Support expansion of `θ (canonicalUnit R n r i i)` for a commuting map `θ`:
$\theta(e_{ii}) = \sum_{x \in \mathcal{J}} C_{xx}^{ii} e_{xx} +
\sum_{x, y \in \hat{\mathcal{J}}} C_{xy}^{ii} e_{xy}$. -/
theorem commutingMap_apply_canonicalUnit_diag (hθ : θ.IsCommutingMap) (i : Fin n) :
    θ (canonicalUnit R n r i i) =
      ∑ x ∈ activeIndices n r, structConst θ i i x x • canonicalUnit R n r x x +
        ∑ x ∈ inactiveIndices n r, ∑ y ∈ inactiveIndices n r,
          structConst θ i i x y • canonicalUnit R n r x y := by
  apply Matrix.MunnAlgebra.ext; ext u v
  rw [toMatrix_apply_canonicalUnit_eq_structConst, Matrix.MunnAlgebra.toMatrix_add,
    Matrix.add_apply,
    toMatrix_sum_activeIndices_diag_apply, toMatrix_sum_inactiveIndices_apply]
  rcases mem_active_or_mem_inactive u with hu | hu
  · have hu_not : u ∉ inactiveIndices n r := not_mem_inactiveIndices_iff.mpr hu
    by_cases huv : u = v
    · subst huv; simp [hu, hu_not]
    · simp [huv, hu_not, structConst_diag_eq_zero_of_ne hθ i huv (Or.inl hu)]
  · have hu_not : u ∉ activeIndices n r := not_mem_activeIndices_iff.mpr hu
    rcases mem_active_or_mem_inactive v with hv | hv
    · have hv_not : v ∉ inactiveIndices n r := not_mem_inactiveIndices_iff.mpr hv
      have huv : u ≠ v := (ne_of_mem_active_of_mem_inactive hv hu).symm
      simp [hu_not, hv_not, structConst_diag_eq_zero_of_ne hθ i huv (Or.inr hv)]
    · simp [hu, hv, hu_not]

private lemma canonicalUnit_lie_commutingMap_diag (hθ : θ.IsCommutingMap) (i j x : Fin n) :
    ⁅canonicalUnit R n r i j, θ (canonicalUnit R n r x x)⁆ =
      ((if j ∈ activeIndices n r then structConst θ x x j j else 0) -
        (if i ∈ activeIndices n r then structConst θ x x i i else 0)) •
        canonicalUnit R n r i j := by
  rw [commutingMap_apply_canonicalUnit_diag hθ x, lie_add_right,
    lie_eq_zero_of_mem_center_right (sum_inactiveIndices_mem_center _) _, add_zero,
    canonicalUnit_lie_sum_activeIndices_diag (fun y ↦ structConst θ x x y y) i j]

private lemma structConst_lie_diag_entry (hθ : θ.IsCommutingMap) (i j : Fin n) {x : Fin n}
    (hx : x ∈ activeIndices n r) (u v : Fin n) :
    (if v = x then structConst θ i j u x else 0) -
      (if u = x then structConst θ i j x v else 0) =
      ((if j ∈ activeIndices n r then structConst θ x x j j else 0) -
        (if i ∈ activeIndices n r then structConst θ x x i i else 0)) *
        (if i = u ∧ j = v then 1 else 0) := by
  have hlie := hθ.lie_eq (canonicalUnit R n r i j) (canonicalUnit R n r x x)
  rw [canonicalUnit_lie_commutingMap_diag hθ i j x] at hlie
  have hentry := congrFun (congrFun (congrArg Matrix.MunnAlgebra.toMatrix hlie) u) v
  rwa [toMatrix_lie_canonicalUnit_diag_apply θ i j hx u v, Matrix.MunnAlgebra.toMatrix_smul,
    Matrix.smul_apply, toMatrix_canonicalUnit_apply, smul_eq_mul] at hentry

/-- Off-diagonal structure constants $C_{xy}^{ij}$ ($x \neq y$, $(x, y) \neq (i, j)$) of a
commuting map `θ` vanish whenever `x` or `y` lies in `activeIndices n r`. -/
theorem structConst_eq_zero_of_ne_of_pair_ne (hθ : θ.IsCommutingMap) (i j : Fin n) {x y : Fin n}
    (hxy : x ≠ y) (hne : (x, y) ≠ (i, j))
    (hact : x ∈ activeIndices n r ∨ y ∈ activeIndices n r) :
    structConst θ i j x y = 0 := by
  have hnot : ¬ (i = x ∧ j = y) := fun ⟨h1, h2⟩ ↦ hne (Prod.ext h1.symm h2.symm)
  rcases hact with hx | hy
  · have h := structConst_lie_diag_entry hθ i j hx x y
    simpa [hxy.symm, hnot] using h
  · have h := structConst_lie_diag_entry hθ i j hy x y
    simpa [hxy, hnot] using h

/-- Support expansion of `θ (canonicalUnit R n r i j)` for $i \neq j$ and a commuting map `θ`:
$\theta(e_{ij}) = \sum_{x \in \mathcal{J}} C_{xx}^{ij} e_{xx} +
C_{ij}^{ij} e_{ij} + \sum_{(x, y) \in \hat{\mathcal{J}} \times \hat{\mathcal{J}} \setminus
\{(i, j)\}} C_{xy}^{ij} e_{xy}$. -/
theorem commutingMap_apply_canonicalUnit_offDiag (hθ : θ.IsCommutingMap) {i j : Fin n}
    (hij : i ≠ j) :
    θ (canonicalUnit R n r i j) =
      ∑ x ∈ activeIndices n r, structConst θ i j x x • canonicalUnit R n r x x +
        structConst θ i j i j • canonicalUnit R n r i j +
        ∑ xy ∈ (inactiveIndices n r ×ˢ inactiveIndices n r).erase (i, j),
          structConst θ i j xy.1 xy.2 • canonicalUnit R n r xy.1 xy.2 := by
  apply Matrix.MunnAlgebra.ext; ext u v
  rw [toMatrix_apply_canonicalUnit_eq_structConst, Matrix.MunnAlgebra.toMatrix_add,
    Matrix.MunnAlgebra.toMatrix_add, Matrix.add_apply, Matrix.add_apply,
    toMatrix_sum_activeIndices_diag_apply, Matrix.MunnAlgebra.toMatrix_smul, Matrix.smul_apply,
    toMatrix_canonicalUnit_apply, smul_eq_mul, toMatrix_sum_finset_pair_apply]
  by_cases hp : (u, v) = (i, j)
  · cases hp
    have hij_erase : (i, j) ∉ (inactiveIndices n r ×ˢ inactiveIndices n r).erase (i, j) :=
      Finset.notMem_erase _ _
    simp [hij, hij_erase]
  · have hnot_ij : ¬ (i = u ∧ j = v) := fun ⟨h1, h2⟩ ↦ hp (Prod.ext h1.symm h2.symm)
    rcases mem_active_or_mem_inactive u with hu | hu
    · have hu_erase : (u, v) ∉ (inactiveIndices n r ×ˢ inactiveIndices n r).erase (i, j) := by
        intro hm
        exact not_mem_inactiveIndices_iff.mpr hu
          (Finset.mem_product.mp (Finset.mem_of_mem_erase hm)).1
      by_cases huv : u = v
      · subst huv; simp [hu, hnot_ij, hu_erase]
      · simp [huv, hnot_ij, hu_erase,
          structConst_eq_zero_of_ne_of_pair_ne hθ i j huv hp (Or.inl hu)]
    · have hu_not : u ∉ activeIndices n r := not_mem_activeIndices_iff.mpr hu
      rcases mem_active_or_mem_inactive v with hv | hv
      · have hv_erase : (u, v) ∉ (inactiveIndices n r ×ˢ inactiveIndices n r).erase (i, j) := by
          intro hm
          exact not_mem_inactiveIndices_iff.mpr hv
            (Finset.mem_product.mp (Finset.mem_of_mem_erase hm)).2
        have huv : u ≠ v := (ne_of_mem_active_of_mem_inactive hv hu).symm
        simp [hu_not, hnot_ij, hv_erase,
          structConst_eq_zero_of_ne_of_pair_ne hθ i j huv hp (Or.inr hv)]
      · have hmem : (u, v) ∈ (inactiveIndices n r ×ˢ inactiveIndices n r).erase (i, j) :=
          Finset.mem_erase.mpr ⟨hp, Finset.mem_product.mpr ⟨hu, hv⟩⟩
        simp [hu_not, hnot_ij, hmem]

/-- Left active self-coefficient relation: for distinct active indices
`i, j ∈ activeIndices n r`, $C_{ij}^{ij} = C_{ii}^{ii} - C_{jj}^{ii}$. -/
theorem structConst_self_eq_sub_left (hθ : θ.IsCommutingMap) {i j : Fin n}
    (hi : i ∈ activeIndices n r) (hj : j ∈ activeIndices n r) (hij : i ≠ j) :
    structConst θ i j i j = structConst θ i i i i - structConst θ i i j j := by
  have h := structConst_lie_diag_entry hθ i j hi i j
  simp only [hij.symm, ↓reduceIte, zero_sub, hj, hi, and_self, mul_one] at h
  have hneg := congrArg Neg.neg h
  rwa [neg_neg, neg_sub] at hneg

/-- Right active self-coefficient relation: for distinct active indices
`i, j ∈ activeIndices n r`, $C_{ij}^{ij} = C_{jj}^{jj} - C_{ii}^{jj}$. -/
theorem structConst_self_eq_sub_right (hθ : θ.IsCommutingMap) {i j : Fin n}
    (hi : i ∈ activeIndices n r) (hj : j ∈ activeIndices n r) (hij : i ≠ j) :
    structConst θ i j i j = structConst θ j j j j - structConst θ j j i i := by
  have h := structConst_lie_diag_entry hθ i j hj i j
  simpa [hij, hj, hi] using h

/-- Active-row, inactive-column self-coefficient relation: when `i ∈ activeIndices n r` and
`j ∈ inactiveIndices n r`, $C_{ij}^{ij} = C_{ii}^{ii}$. -/
theorem structConst_self_eq_diag_left (hθ : θ.IsCommutingMap) {i j : Fin n}
    (hi : i ∈ activeIndices n r) (hj : j ∈ inactiveIndices n r) :
    structConst θ i j i j = structConst θ i i i i := by
  have hij : i ≠ j := ne_of_mem_active_of_mem_inactive hi hj
  have hj_not : j ∉ activeIndices n r := not_mem_activeIndices_iff.mpr hj
  have h := structConst_lie_diag_entry hθ i j hi i j
  simp only [hij.symm, ↓reduceIte, zero_sub, hj_not, hi, and_self, mul_one] at h
  exact neg_inj.mp h

/-- Inactive-row, active-column self-coefficient relation: when `i ∈ inactiveIndices n r` and
`j ∈ activeIndices n r`, $C_{ij}^{ij} = C_{jj}^{jj}$. -/
theorem structConst_self_eq_diag_right (hθ : θ.IsCommutingMap) {i j : Fin n}
    (hi : i ∈ inactiveIndices n r) (hj : j ∈ activeIndices n r) :
    structConst θ i j i j = structConst θ j j j j := by
  have hij : i ≠ j := ne_of_mem_active_of_mem_inactive hj hi |>.symm
  have hi_not : i ∉ activeIndices n r := not_mem_activeIndices_iff.mpr hi
  have h := structConst_lie_diag_entry hθ i j hj i j
  simpa [hij, hj, hi_not] using h

end SupportAndSelfCoefficients

/-! ### Active diagonal coefficients of $\theta(e_{ii})$ -/

section DiagonalActiveCoefficients

variable {R : Type*} [CommRing R] {n r : ℕ}
  {θ : CanonicalInflatedAlgebra R n r →ₗ[R] CanonicalInflatedAlgebra R n r}

private lemma structConst_diag_sub_eq_of_offDiag (hθ : θ.IsCommutingMap) (i : Fin n)
    {k l : Fin n} (hkl : k ≠ l) :
    (if k ∈ activeIndices n r then structConst θ i i k k else 0) -
      (if l ∈ activeIndices n r then structConst θ i i l l else 0) =
      structConst θ k l k l *
        ((if i = k ∧ i ∈ activeIndices n r then (1 : R) else 0) -
          (if l = i ∧ l ∈ activeIndices n r then (1 : R) else 0)) := by
  have hlie := hθ.lie_eq (canonicalUnit R n r i i) (canonicalUnit R n r k l)
  rw [commutingMap_apply_canonicalUnit_diag hθ i,
    commutingMap_apply_canonicalUnit_offDiag hθ hkl,
    lie_add_left, lie_eq_zero_of_mem_center_left (sum_inactiveIndices_mem_center _) _, add_zero,
    lie_add_right,
    lie_eq_zero_of_mem_center_right (sum_inactiveProduct_erase_mem_center _ _) _, add_zero,
    lie_add_right,
    sum_activeIndices_diag_lie_canonicalUnit (fun x ↦ structConst θ i i x x) k l,
    canonicalUnit_lie_sum_activeIndices_diag (fun x ↦ structConst θ k l x x) i i,
    sub_self, zero_smul, zero_add, lie_smul_right] at hlie
  have hentry := congrFun (congrFun (congrArg Matrix.MunnAlgebra.toMatrix hlie) k) l
  rw [Matrix.MunnAlgebra.toMatrix_smul, Matrix.smul_apply, toMatrix_canonicalUnit_apply,
    smul_eq_mul,
    Matrix.MunnAlgebra.toMatrix_smul, Matrix.smul_apply, smul_eq_mul,
    canonicalUnit_lie_canonicalUnit,
    Matrix.MunnAlgebra.toMatrix_sub, Matrix.sub_apply] at hentry
  simp only [and_self, ↓reduceIte, mul_one] at hentry
  rw [hentry]
  congr 1; congr 1
  · split_ifs with hik
    · rw [ hik.1, toMatrix_canonicalUnit_apply]; simp
    · rfl
  · split_ifs with hli
    · rw [← hli.1, toMatrix_canonicalUnit_apply]; simp
    · rfl

/-- Uniformity of active diagonal structure constants of $\theta(e_{ii})$ away from $i$:
$C_{kk}^{ii} = C_{ll}^{ii}$ for all $k, l \in \mathcal{J} \setminus \{i\}$. -/
theorem structConst_diag_eq_of_mem_activeIndices_erase (hθ : θ.IsCommutingMap) (i : Fin n)
    {k l : Fin n} (hk : k ∈ (activeIndices n r).erase i)
    (hl : l ∈ (activeIndices n r).erase i) :
    structConst θ i i k k = structConst θ i i l l := by
  by_cases hkl : k = l
  · subst hkl; rfl
  · rcases Finset.mem_erase.mp hk with ⟨hki, hk_act⟩
    rcases Finset.mem_erase.mp hl with ⟨hli, hl_act⟩
    have h := structConst_diag_sub_eq_of_offDiag hθ i hkl
    simp only [hk_act, hl_act, Ne.symm hki, hli, false_and, ↓reduceIte, sub_self, mul_zero] at h
    exact sub_eq_zero.mp h

/-- Vanishing of active diagonal structure constants of $\theta(e_{ii})$ away from $i$ when
`(inactiveIndices n r).Nonempty`: $C_{kk}^{ii} = 0$ for all
$k \in \mathcal{J} \setminus \{i\}$. -/
theorem structConst_diag_eq_zero_of_inactiveIndices_nonempty
    (h : (inactiveIndices n r).Nonempty) (hθ : θ.IsCommutingMap) (i : Fin n) {k : Fin n}
    (hk : k ∈ (activeIndices n r).erase i) :
    structConst θ i i k k = 0 := by
  rcases h with ⟨m, hm⟩
  rcases Finset.mem_erase.mp hk with ⟨hki, hk_act⟩
  have hkm : k ≠ m := ne_of_mem_active_of_mem_inactive hk_act hm
  have hm_not : m ∉ activeIndices n r := not_mem_activeIndices_iff.mpr hm
  have hrel := structConst_diag_sub_eq_of_offDiag hθ i hkm
  by_cases hmi : m = i
  · subst hmi
    simpa [hk_act, hm_not] using hrel
  · simpa [hk_act, hm_not, Ne.symm hki, hmi] using hrel

/-- Expansion of `θ (canonicalUnit R n r i i)` when `inactiveIndices n r = ∅`: there exists
$c \in R$ equal to $C_{kk}^{ii}$ for all $k \in \mathcal{J} \setminus \{i\}$ such that
$\theta(e_{ii}) = c \sum_{x \in \mathcal{J}} e_{xx} + (C_{ii}^{ii} - c) e_{ii}$. -/
theorem commutingMap_apply_canonicalUnit_diag_of_inactiveIndices_eq_empty
    (h : inactiveIndices n r = ∅) (hθ : θ.IsCommutingMap) (i : Fin n) :
    ∃ c : R, (∀ k ∈ (activeIndices n r).erase i, c = structConst θ i i k k) ∧
      θ (canonicalUnit R n r i i) =
        c • (∑ x ∈ activeIndices n r, canonicalUnit R n r x x) +
          (structConst θ i i i i - c) • canonicalUnit R n r i i := by
  have hc_exists : ∃ c : R, ∀ k ∈ (activeIndices n r).erase i, c = structConst θ i i k k := by
    rcases Finset.eq_empty_or_nonempty ((activeIndices n r).erase i) with hemp | ⟨k₀, hk₀⟩
    · exact ⟨0, fun k hk ↦ absurd (hemp ▸ hk) (Finset.notMem_empty k)⟩
    · exact ⟨structConst θ i i k₀ k₀,
        fun k hk ↦ structConst_diag_eq_of_mem_activeIndices_erase hθ i hk₀ hk⟩
  rcases hc_exists with ⟨c, hc⟩
  refine ⟨c, hc, ?_⟩
  have hi : i ∈ activeIndices n r := by
    rw [activeIndices_eq_univ_iff.mpr (inactiveIndices_eq_empty_iff.mp h)]
    exact Finset.mem_univ i
  rw [commutingMap_apply_canonicalUnit_diag hθ i, h, Finset.sum_empty, add_zero,
    ← Finset.add_sum_erase _ _ hi]
  have hsum : (∑ x ∈ (activeIndices n r).erase i,
      structConst θ i i x x • canonicalUnit R n r x x) =
      ∑ x ∈ (activeIndices n r).erase i, c • canonicalUnit R n r x x :=
    Finset.sum_congr rfl fun x hx ↦ by rw [← hc x hx]
  rw [hsum, ← Finset.smul_sum, ← Finset.add_sum_erase _ _ hi, smul_add]
  have hsplit : structConst θ i i i i • canonicalUnit R n r i i =
      c • canonicalUnit R n r i i + (structConst θ i i i i - c) • canonicalUnit R n r i i := by
    rw [← add_smul, add_sub_cancel]
  rw [hsplit]
  abel

/-- Expansion of `θ (canonicalUnit R n r i i)` when `(inactiveIndices n r).Nonempty`:
$\theta(e_{ii}) = C_{ii}^{ii} e_{ii} +
\sum_{(x, y) \in \hat{\mathcal{J}} \times \hat{\mathcal{J}} \setminus \{(i, i)\}}
C_{xy}^{ii} e_{xy}$. -/
theorem commutingMap_apply_canonicalUnit_diag_of_inactiveIndices_nonempty
    (h : (inactiveIndices n r).Nonempty) (hθ : θ.IsCommutingMap) (i : Fin n) :
    θ (canonicalUnit R n r i i) =
      structConst θ i i i i • canonicalUnit R n r i i +
        ∑ xy ∈ (inactiveIndices n r ×ˢ inactiveIndices n r).erase (i, i),
          structConst θ i i xy.1 xy.2 • canonicalUnit R n r xy.1 xy.2 := by
  rw [commutingMap_apply_canonicalUnit_diag hθ i, ← Finset.sum_product']
  rcases mem_active_or_mem_inactive i with hi | hi
  · rw [← Finset.add_sum_erase _ _ hi]
    have hzero : (∑ x ∈ (activeIndices n r).erase i,
        structConst θ i i x x • canonicalUnit R n r x x) = 0 :=
      Finset.sum_eq_zero fun x hx ↦ by
        rw [structConst_diag_eq_zero_of_inactiveIndices_nonempty h hθ i hx, zero_smul]
    have hnot : (i, i) ∉ inactiveIndices n r ×ˢ inactiveIndices n r := fun hm ↦
      not_mem_inactiveIndices_iff.mpr hi (Finset.mem_product.mp hm).1
    rw [hzero, add_zero, Finset.erase_eq_of_notMem hnot]
  · have hzero : (∑ x ∈ activeIndices n r,
        structConst θ i i x x • canonicalUnit R n r x x) = 0 :=
      Finset.sum_eq_zero fun x hx ↦ by
        have hxi : x ≠ i := ne_of_mem_active_of_mem_inactive hx hi
        rw [structConst_diag_eq_zero_of_inactiveIndices_nonempty h hθ i
          (Finset.mem_erase.mpr ⟨hxi, hx⟩), zero_smul]
    have hmem : (i, i) ∈ inactiveIndices n r ×ˢ inactiveIndices n r :=
      Finset.mem_product.mpr ⟨hi, hi⟩
    have herase := Finset.add_sum_erase (inactiveIndices n r ×ˢ inactiveIndices n r)
      (fun xy : Fin n × Fin n ↦ structConst θ i i xy.1 xy.2 • canonicalUnit R n r xy.1 xy.2) hmem
    rw [hzero, zero_add, ← herase]

end DiagonalActiveCoefficients

/-! ### Active diagonal coefficients of $\theta(e_{ij})$ -/

section OffDiagonalActiveCoefficients

variable {R : Type*} [CommRing R] {n r : ℕ}
  {θ : CanonicalInflatedAlgebra R n r →ₗ[R] CanonicalInflatedAlgebra R n r}

private lemma structConst_offDiag_sub_eq_zero (hθ : θ.IsCommutingMap) {i j k l : Fin n}
    (hij : i ≠ j) (hkl : k ≠ l) (hne : (i, j) ≠ (k, l)) :
    (if k ∈ activeIndices n r then structConst θ i j k k else 0) -
      (if l ∈ activeIndices n r then structConst θ i j l l else 0) = 0 := by
  have hlie := hθ.lie_eq (canonicalUnit R n r i j) (canonicalUnit R n r k l)
  rw [commutingMap_apply_canonicalUnit_offDiag hθ hij,
    commutingMap_apply_canonicalUnit_offDiag hθ hkl,
    lie_add_left,
    lie_eq_zero_of_mem_center_left (sum_inactiveProduct_erase_mem_center _ _) _, add_zero,
    lie_add_right,
    lie_eq_zero_of_mem_center_right (sum_inactiveProduct_erase_mem_center _ _) _, add_zero,
    lie_add_left, lie_add_right,
    sum_activeIndices_diag_lie_canonicalUnit (fun x ↦ structConst θ i j x x) k l,
    canonicalUnit_lie_sum_activeIndices_diag (fun x ↦ structConst θ k l x x) i j,
    lie_smul_left, lie_smul_right] at hlie
  have hentry := congrFun (congrFun (congrArg Matrix.MunnAlgebra.toMatrix hlie) k) l
  have hnot_ij : ¬ (i = k ∧ j = l) := fun ⟨h1, h2⟩ ↦ hne (Prod.ext h1 h2)
  rw [Matrix.MunnAlgebra.toMatrix_add, Matrix.MunnAlgebra.toMatrix_smul,
    Matrix.MunnAlgebra.toMatrix_smul,
    Matrix.MunnAlgebra.toMatrix_add, Matrix.MunnAlgebra.toMatrix_smul,
    Matrix.MunnAlgebra.toMatrix_smul,
    Matrix.add_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply, Matrix.smul_apply,
    Matrix.smul_apply, toMatrix_canonicalUnit_lie_apply_right hij, toMatrix_canonicalUnit_apply,
    toMatrix_canonicalUnit_apply] at hentry
  simpa [hnot_ij] using hentry

/-- Uniformity of active diagonal structure constants of $\theta(e_{ij})$ ($i \neq j$):
$C_{kk}^{ij} = C_{ll}^{ij}$ for all $k, l \in \mathcal{J}$. -/
theorem structConst_offDiag_eq_of_mem_activeIndices (hθ : θ.IsCommutingMap) {i j : Fin n}
    (hij : i ≠ j) {k l : Fin n} (hk : k ∈ activeIndices n r) (hl : l ∈ activeIndices n r) :
    structConst θ i j k k = structConst θ i j l l := by
  by_cases hkl : k = l
  · subst hkl; rfl
  · by_cases hne : (i, j) = (k, l)
    · have hne' : (i, j) ≠ (l, k) := by
        intro h2
        exact hkl (Prod.mk.inj (hne.symm.trans h2)).1
      have h := structConst_offDiag_sub_eq_zero hθ hij (Ne.symm hkl) hne'
      simp only [hl, hk, ↓reduceIte] at h
      exact (sub_eq_zero.mp h).symm
    · have h := structConst_offDiag_sub_eq_zero hθ hij hkl hne
      simp only [hk, hl, ↓reduceIte] at h
      exact sub_eq_zero.mp h

/-- Vanishing of active diagonal structure constants of $\theta(e_{ij})$ ($i \neq j$) when
`(inactiveIndices n r).Nonempty`: $C_{kk}^{ij} = 0$ for all $k \in \mathcal{J}$. -/
theorem structConst_offDiag_eq_zero_of_inactiveIndices_nonempty
    (h : (inactiveIndices n r).Nonempty) (hθ : θ.IsCommutingMap) {i j : Fin n} (hij : i ≠ j)
    {k : Fin n} (hk : k ∈ activeIndices n r) :
    structConst θ i j k k = 0 := by
  rcases h with ⟨m, hm⟩
  have hkm : k ≠ m := ne_of_mem_active_of_mem_inactive hk hm
  have hm_not : m ∉ activeIndices n r := not_mem_activeIndices_iff.mpr hm
  by_cases hne : (i, j) = (k, m)
  · have hne' : (i, j) ≠ (m, k) := by
      intro h2
      exact hkm (Prod.mk.inj (hne.symm.trans h2)).1
    have hrel := structConst_offDiag_sub_eq_zero hθ hij (Ne.symm hkm) hne'
    simpa [hm_not, hk] using hrel
  · have hrel := structConst_offDiag_sub_eq_zero hθ hij hkm hne
    simpa [hk, hm_not] using hrel

/-- Expansion of `θ (canonicalUnit R n r i j)` ($i \neq j$) when `inactiveIndices n r = ∅`: there
exists $c \in R$ equal to $C_{kk}^{ij}$ for all $k \in \mathcal{J}$ such that
$\theta(e_{ij}) = c \sum_{x \in \mathcal{J}} e_{xx} + C_{ij}^{ij} e_{ij}$. -/
theorem commutingMap_apply_canonicalUnit_offDiag_of_inactiveIndices_eq_empty
    (h : inactiveIndices n r = ∅) (hθ : θ.IsCommutingMap) {i j : Fin n} (hij : i ≠ j) :
    ∃ c : R, (∀ k ∈ activeIndices n r, c = structConst θ i j k k) ∧
      θ (canonicalUnit R n r i j) =
        c • (∑ x ∈ activeIndices n r, canonicalUnit R n r x x) +
          structConst θ i j i j • canonicalUnit R n r i j := by
  have hi : i ∈ activeIndices n r := by
    rw [activeIndices_eq_univ_iff.mpr (inactiveIndices_eq_empty_iff.mp h)]
    exact Finset.mem_univ i
  refine ⟨structConst θ i j i i,
    fun k hk ↦ structConst_offDiag_eq_of_mem_activeIndices hθ hij hi hk, ?_⟩
  rw [commutingMap_apply_canonicalUnit_offDiag hθ hij, h, Finset.empty_product, Finset.erase_empty,
    Finset.sum_empty, add_zero]
  have hsum : (∑ x ∈ activeIndices n r, structConst θ i j x x • canonicalUnit R n r x x) =
      ∑ x ∈ activeIndices n r, structConst θ i j i i • canonicalUnit R n r x x :=
    Finset.sum_congr rfl fun x hx ↦ by
      rw [structConst_offDiag_eq_of_mem_activeIndices hθ hij hx hi]
  rw [hsum, ← Finset.smul_sum]

/-- Expansion of `θ (canonicalUnit R n r i j)` ($i \neq j$) when
`(inactiveIndices n r).Nonempty`: $\theta(e_{ij}) = C_{ij}^{ij} e_{ij} +
\sum_{(x, y) \in \hat{\mathcal{J}} \times \hat{\mathcal{J}} \setminus \{(i, j)\}}
C_{xy}^{ij} e_{xy}$. -/
theorem commutingMap_apply_canonicalUnit_offDiag_of_inactiveIndices_nonempty
    (h : (inactiveIndices n r).Nonempty) (hθ : θ.IsCommutingMap) {i j : Fin n} (hij : i ≠ j) :
    θ (canonicalUnit R n r i j) =
      structConst θ i j i j • canonicalUnit R n r i j +
        ∑ xy ∈ (inactiveIndices n r ×ˢ inactiveIndices n r).erase (i, j),
          structConst θ i j xy.1 xy.2 • canonicalUnit R n r xy.1 xy.2 := by
  rw [commutingMap_apply_canonicalUnit_offDiag hθ hij]
  have hzero : (∑ x ∈ activeIndices n r, structConst θ i j x x • canonicalUnit R n r x x) = 0 :=
    Finset.sum_eq_zero fun x hx ↦ by
      rw [structConst_offDiag_eq_zero_of_inactiveIndices_nonempty h hθ hij hx, zero_smul]
  rw [hzero, zero_add]

/-- Unified expansion of `θ (canonicalUnit R n r i j)` for arbitrary $i, j \in \mathrm{Fin}\, n$
when `(inactiveIndices n r).Nonempty`: $\theta(e_{ij}) = C_{ij}^{ij} e_{ij} +
\sum_{(x, y) \in \hat{\mathcal{J}} \times \hat{\mathcal{J}} \setminus \{(i, j)\}}
C_{xy}^{ij} e_{xy}$. -/
theorem commutingMap_apply_canonicalUnit_of_inactiveIndices_nonempty
    (h : (inactiveIndices n r).Nonempty) (hθ : θ.IsCommutingMap) (i j : Fin n) :
    θ (canonicalUnit R n r i j) =
      structConst θ i j i j • canonicalUnit R n r i j +
        ∑ xy ∈ (inactiveIndices n r ×ˢ inactiveIndices n r).erase (i, j),
          structConst θ i j xy.1 xy.2 • canonicalUnit R n r xy.1 xy.2 := by
  by_cases hij : i = j
  · subst hij
    exact commutingMap_apply_canonicalUnit_diag_of_inactiveIndices_nonempty h hθ i
  · exact commutingMap_apply_canonicalUnit_offDiag_of_inactiveIndices_nonempty h hθ hij

/-- Expansion of `θ (canonicalUnit R n r i j)` for inactive indices
`i, j ∈ inactiveIndices n r`: $\theta(e_{ij}) = \sum_{x, y \in \hat{\mathcal{J}}} C_{xy}^{ij}
e_{xy}$ lies entirely in the inactive central block. -/
theorem commutingMap_apply_canonicalUnit_of_mem_inactiveIndices
    (h : (inactiveIndices n r).Nonempty) (hθ : θ.IsCommutingMap) {i j : Fin n}
    (hi : i ∈ inactiveIndices n r) (hj : j ∈ inactiveIndices n r) :
    θ (canonicalUnit R n r i j) =
      ∑ x ∈ inactiveIndices n r, ∑ y ∈ inactiveIndices n r,
        structConst θ i j x y • canonicalUnit R n r x y := by
  have hmem : (i, j) ∈ inactiveIndices n r ×ˢ inactiveIndices n r :=
    Finset.mem_product.mpr ⟨hi, hj⟩
  have herase := Finset.add_sum_erase (inactiveIndices n r ×ˢ inactiveIndices n r)
    (fun xy : Fin n × Fin n ↦ structConst θ i j xy.1 xy.2 • canonicalUnit R n r xy.1 xy.2) hmem
  rw [commutingMap_apply_canonicalUnit_of_inactiveIndices_nonempty h hθ i j, herase,
    Finset.sum_product]

end OffDiagonalActiveCoefficients

/-! ### Constancy of $C_{ij}^{ij}$ and uniform scalar-plus-inactive formula -/

section UniformSelfCoefficient

variable {R : Type*} [CommRing R] {n r : ℕ}
  {θ : CanonicalInflatedAlgebra R n r →ₗ[R] CanonicalInflatedAlgebra R n r}

private lemma structConst_self_eq_chain (hθ : θ.IsCommutingMap) {i j l : Fin n}
    (hi : i ∈ activeIndices n r) (hj : j ∈ activeIndices n r) (hl : l ∈ activeIndices n r)
    (hij : i ≠ j) (hjl : j ≠ l) :
    structConst θ i j i j = structConst θ j l j l := by
  rw [structConst_self_eq_sub_right hθ hi hj hij, structConst_self_eq_sub_left hθ hj hl hjl,
    structConst_diag_eq_of_mem_activeIndices_erase hθ j (Finset.mem_erase.mpr ⟨hij, hi⟩)
      (Finset.mem_erase.mpr ⟨hjl.symm, hl⟩)]

/-- Constancy of $C_{ij}^{ij}$ over off-diagonal active pairs: if
`i, j, k, l ∈ activeIndices n r` with `i ≠ j` and `k ≠ l`, then $C_{ij}^{ij} = C_{kl}^{kl}$. -/
theorem structConst_self_eq_of_mem_activeIndices (hθ : θ.IsCommutingMap) {i j k l : Fin n}
    (hi : i ∈ activeIndices n r) (hj : j ∈ activeIndices n r)
    (hk : k ∈ activeIndices n r) (hl : l ∈ activeIndices n r)
    (hij : i ≠ j) (hkl : k ≠ l) :
    structConst θ i j i j = structConst θ k l k l := by
  by_cases hjk : j = k
  · subst hjk
    exact structConst_self_eq_chain hθ hi hj hl hij hkl
  · exact (structConst_self_eq_chain hθ hi hj hk hij hjk).trans
      (structConst_self_eq_chain hθ hj hk hl hjk hkl)

private lemma structConst_diag_self_eq_of_inactiveIndices_nonempty
    (h : (inactiveIndices n r).Nonempty) (hθ : θ.IsCommutingMap) {a b : Fin n}
    (ha : a ∈ activeIndices n r) (hb : b ∈ activeIndices n r) :
    structConst θ a a a a = structConst θ b b b b := by
  by_cases hab : a = b
  · subst hab; rfl
  · have h1 : structConst θ a b a b = structConst θ a a a a := by
      rw [structConst_self_eq_sub_left hθ ha hb hab,
        structConst_diag_eq_zero_of_inactiveIndices_nonempty h hθ a
          (Finset.mem_erase.mpr ⟨Ne.symm hab, hb⟩), sub_zero]
    have h2 : structConst θ a b a b = structConst θ b b b b := by
      rw [structConst_self_eq_sub_right hθ ha hb hab,
        structConst_diag_eq_zero_of_inactiveIndices_nonempty h hθ b
          (Finset.mem_erase.mpr ⟨hab, ha⟩), sub_zero]
    exact h1.symm.trans h2

private lemma exists_active_structConst_self_eq
    (h : (inactiveIndices n r).Nonempty) (hθ : θ.IsCommutingMap) {i j : Fin n}
    (hij : (i, j) ∈ (Finset.univ ×ˢ Finset.univ) \ (inactiveIndices n r ×ˢ inactiveIndices n r)) :
    ∃ a ∈ activeIndices n r, structConst θ i j i j = structConst θ a a a a := by
  have hnot : ¬ (i ∈ inactiveIndices n r ∧ j ∈ inactiveIndices n r) := by
    simpa [Finset.mem_sdiff, Finset.mem_product] using hij
  rcases mem_active_or_mem_inactive i with hi | hi
  · refine ⟨i, hi, ?_⟩
    rcases mem_active_or_mem_inactive j with hj | hj
    · by_cases heq : i = j
      · subst heq; rfl
      · rw [structConst_self_eq_sub_left hθ hi hj heq,
          structConst_diag_eq_zero_of_inactiveIndices_nonempty h hθ i
            (Finset.mem_erase.mpr ⟨Ne.symm heq, hj⟩), sub_zero]
    · exact structConst_self_eq_diag_left hθ hi hj
  · have hj : j ∈ activeIndices n r := by
      rcases mem_active_or_mem_inactive j with hj | hj
      · exact hj
      · exact absurd ⟨hi, hj⟩ hnot
    exact ⟨j, hj, structConst_self_eq_diag_right hθ hi hj⟩

/-- Constancy of $C_{ij}^{ij}$ outside $\hat{\mathcal{J}} \times \hat{\mathcal{J}}$ when
`(inactiveIndices n r).Nonempty`: $C_{ij}^{ij} = C_{kl}^{kl}$ for all
$(i, j), (k, l) \in (\mathrm{Fin}\, n \times \mathrm{Fin}\, n) \setminus (\hat{\mathcal{J}} \times
\hat{\mathcal{J}})$. -/
theorem structConst_self_eq_of_inactiveIndices_nonempty
    (h : (inactiveIndices n r).Nonempty) (hθ : θ.IsCommutingMap) {i j k l : Fin n}
    (hij : (i, j) ∈ (Finset.univ ×ˢ Finset.univ) \ (inactiveIndices n r ×ˢ inactiveIndices n r))
    (hkl : (k, l) ∈ (Finset.univ ×ˢ Finset.univ) \ (inactiveIndices n r ×ˢ inactiveIndices n r)) :
    structConst θ i j i j = structConst θ k l k l := by
  rcases exists_active_structConst_self_eq h hθ hij with ⟨a, ha, hia⟩
  rcases exists_active_structConst_self_eq h hθ hkl with ⟨b, hb, hkb⟩
  exact hia.trans ((structConst_diag_self_eq_of_inactiveIndices_nonempty h hθ ha hb).trans hkb.symm)

/-- Uniform scalar-plus-inactive formula when `(inactiveIndices n r).Nonempty`: there exists
$c \in R$ such that $\theta(e_{ij}) = c e_{ij} + \sum_{x, y \in \hat{\mathcal{J}}}
C_{xy}^{ij} e_{xy}$ for all $(i, j) \in (\mathrm{Fin}\, n \times \mathrm{Fin}\, n) \setminus
(\hat{\mathcal{J}} \times \hat{\mathcal{J}})$. -/
theorem exists_scalar_commutingMap_apply_canonicalUnit_of_inactiveIndices_nonempty
    (h : (inactiveIndices n r).Nonempty) (hθ : θ.IsCommutingMap) :
    ∃ c : R, ∀ i j : Fin n,
      (i, j) ∈ (Finset.univ ×ˢ Finset.univ) \ (inactiveIndices n r ×ˢ inactiveIndices n r) →
        θ (canonicalUnit R n r i j) =
          c • canonicalUnit R n r i j +
            ∑ x ∈ inactiveIndices n r, ∑ y ∈ inactiveIndices n r,
              structConst θ i j x y • canonicalUnit R n r x y := by
  let s := (Finset.univ ×ˢ Finset.univ) \ (inactiveIndices n r ×ˢ inactiveIndices n r)
  rcases Finset.eq_empty_or_nonempty s with hemp | ⟨⟨i₀, j₀⟩, hi₀j₀⟩
  · refine ⟨0, fun i j hij ↦ ?_⟩
    exact absurd (hemp ▸ hij) (Finset.notMem_empty (i, j))
  · refine ⟨structConst θ i₀ j₀ i₀ j₀, fun i j hij ↦ ?_⟩
    have hc : structConst θ i j i j = structConst θ i₀ j₀ i₀ j₀ :=
      structConst_self_eq_of_inactiveIndices_nonempty h hθ hij hi₀j₀
    have hnot : (i, j) ∉ inactiveIndices n r ×ˢ inactiveIndices n r := (Finset.mem_sdiff.mp hij).2
    rw [commutingMap_apply_canonicalUnit_of_inactiveIndices_nonempty h hθ i j, hc,
      Finset.erase_eq_of_notMem hnot, Finset.sum_product]

end UniformSelfCoefficient

end Papers.arxiv_2605_12849
