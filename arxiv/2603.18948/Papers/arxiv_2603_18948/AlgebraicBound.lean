module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gennian Ge, Jialuo Wang, Zixiang Xu,
   "Improvement on the Erdős-Kleitman conjecture via the KKL theorem", arXiv:2603.18948v1,
   https://arxiv.org/abs/2603.18948v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_18948.PolynomialSpace

import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dimension.Free

/-!
# Algebraic-Combinatorial Lower Bound via the Threshold $g(n,s)$ (Theorem 1.3)

Formalization of the refined algebraic-combinatorial argument from Section 4 of Ge, Wang, and Xu
(`arXiv:2603.18948v1`), including Corollary 4.1, Lemma 4.6, Proposition 4.7, Claims 4.8–4.9, and
Theorem 1.3.

## Main declarations

- `Papers.arxiv_2603_18948.IsMatchingSaturated.isUpperSet_compls_sdiff_univ`,
  `Papers.arxiv_2603_18948.IsMatchingSaturated.isUpperSet_compls_compl`,
  `IsMatchingSaturated.isUpperSet_iterDisjointOcc`: Corollary 4.1, upward closure of
  $\mathcal{G} = \overline{\mathcal{F}^c} =
  \mathcal{F}^{\Box (s - 1)}$.
- `Papers.arxiv_2603_18948.supersetDecompPoly`: canonical extended-decomposition polynomials
  $p_{G,k,S}$ associated with supersets $G \in \mathcal{G}_0$ extending a base decomposition
  $G_0 = B_0 \sqcup \dots \sqcup B_{s-2}$.
- `Papers.arxiv_2603_18948.decomposedPoly_mul_eq_zero_of_subset`,
  `Papers.arxiv_2603_18948.cubeInnerProd_decomposedPoly_eq_zero_of_subset`,
  `Papers.arxiv_2603_18948.supersetDecompPoly_mul_eq_zero_of_ne`,
  `cubeInnerProd_supersetDecompPoly_eq_zero_of_ne`: Claim 4.8 for arbitrary superset
  decompositions $B_j \subseteq C_j, C'_j$ and for
  `supersetDecompPoly`, in pointwise and inner-product forms.
- `Papers.arxiv_2603_18948.decomposedPoly_mul_initSegFin_eq_zero_of_subset`,
  `Papers.arxiv_2603_18948.cubeInnerProd_decomposedPoly_initSegFin_eq_zero_of_subset`,
  `Papers.arxiv_2603_18948.supersetDecompPoly_mul_decomposedPoly_eq_zero`,
  `cubeInnerProd_supersetDecompPoly_decomposedPoly_eq_zero`: Claim 4.9 for arbitrary superset
  decompositions $B_j \subseteq C_j$ and for
  `supersetDecompPoly`, in pointwise and inner-product forms.
- `linearIndependent_supersetDecompPoly`: Proposition 4.7, linear independence of the combined
  polynomial system
  $\{p_{G, k, S} : G \in \mathcal{G}_0, |S| = k\} \sqcup \{q_{H, k} : H \in \mathcal{G} \setminus
  \mathcal{G}_0\}$ for any chosen superset decompositions $G = \bigsqcup_j C^G_j$ with
  $B_j \subseteq C^G_j$.
- `Papers.arxiv_2603_18948.finrank_span_familyPolyLevel_ge`,
  `Papers.arxiv_2603_18948.finrank_span_familyPolyLevel_ge_threshold`: Lemma 4.6.
- `Papers.arxiv_2603_18948.card_ge_algebraic_threshold`,
  `Papers.arxiv_2603_18948.exists_algebraic_threshold_witness`: Theorem 1.3
  and a concrete non-vacuity witness.

## Source correspondence

- `Improved_bound_on_s-saturated_families.tex`
  (`arXiv:2603.18948v1`):
  - Corollary 4.1 (`Improved_bound_on_s-saturated_families.tex:622-624`):
    `Papers.arxiv_2603_18948.IsMatchingSaturated.isUpperSet_compls_sdiff_univ`,
    `Papers.arxiv_2603_18948.IsMatchingSaturated.isUpperSet_compls_compl`,
    `Papers.arxiv_2603_18948.IsMatchingSaturated.isUpperSet_iterDisjointOcc`.
  - Claim 4.8 (`Improved_bound_on_s-saturated_families.tex:796-798`):
    `Papers.arxiv_2603_18948.decomposedPoly_mul_eq_zero_of_subset`,
    `Papers.arxiv_2603_18948.cubeInnerProd_decomposedPoly_eq_zero_of_subset`,
    `Papers.arxiv_2603_18948.supersetDecompPoly_mul_eq_zero_of_ne`,
    `Papers.arxiv_2603_18948.cubeInnerProd_supersetDecompPoly_eq_zero_of_ne`.
  - Claim 4.9 (`Improved_bound_on_s-saturated_families.tex:809-812`):
    `Papers.arxiv_2603_18948.decomposedPoly_mul_initSegFin_eq_zero_of_subset`,
    `Papers.arxiv_2603_18948.cubeInnerProd_decomposedPoly_initSegFin_eq_zero_of_subset`,
    `Papers.arxiv_2603_18948.supersetDecompPoly_mul_decomposedPoly_eq_zero`,
    `Papers.arxiv_2603_18948.cubeInnerProd_supersetDecompPoly_decomposedPoly_eq_zero`.
  - Proposition 4.7 (`Improved_bound_on_s-saturated_families.tex:791-793`):
    `Papers.arxiv_2603_18948.linearIndependent_supersetDecompPoly`.
  - Lemma 4.6 (`Improved_bound_on_s-saturated_families.tex:766-768`):
    `Papers.arxiv_2603_18948.finrank_span_familyPolyLevel_ge`,
    `Papers.arxiv_2603_18948.finrank_span_familyPolyLevel_ge_threshold`.
  - Theorem 1.3 (`Improved_bound_on_s-saturated_families.tex:169-172`):
    `Papers.arxiv_2603_18948.card_ge_algebraic_threshold`.
-/

public section

namespace Papers.arxiv_2603_18948

open scoped FinsetFamily

section CorollaryUpperSet

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- **Corollary 4.1**: if $\mathcal{F} \subseteq 2^V$ is $s$-saturated
($s \ge 2$), then $\mathcal{G} := \overline{\mathcal{F}^c}$ is increasing (upward-closed). -/
theorem IsMatchingSaturated.isUpperSet_compls_sdiff_univ {s : ℕ}
    {ℱ : Finset (Finset α)} (hℱ : IsMatchingSaturated s ℱ) (hs : 2 ≤ s) :
    IsUpperSet ((Finset.univ \ ℱ)ᶜˢ : Set (Finset α)) :=
  Papers.arxiv_2603_18948.isUpperSet_compls_sdiff_univ (hℱ.isUpperSet hs)

/-- **Corollary 4.1 (Complement Form)**: if $\mathcal{F} \subseteq 2^V$ is
$s$-saturated ($s \ge 2$), then $\mathcal{F}^{c\,\mathbf{c}}$ is increasing (upward-closed). -/
theorem IsMatchingSaturated.isUpperSet_compls_compl {s : ℕ}
    {ℱ : Finset (Finset α)} (hℱ : IsMatchingSaturated s ℱ) (hs : 2 ≤ s) :
    IsUpperSet (ℱᶜᶜˢ : Set (Finset α)) :=
  Finset.compl_eq_univ_sdiff ℱ ▸ hℱ.isUpperSet_compls_sdiff_univ hs

/-- **Corollary 4.1 (Iterated Disjoint-Occurrence Form)**: for any
$s$-saturated family $\mathcal{F} \subseteq 2^V$ ($s \ge 2$), $\mathcal{F}^{\Box (s - 1)}$ is
increasing (upward-closed). -/
theorem IsMatchingSaturated.isUpperSet_iterDisjointOcc {s : ℕ}
    {ℱ : Finset (Finset α)} (hℱ : IsMatchingSaturated s ℱ) (hs : 2 ≤ s) :
    IsUpperSet (iterDisjointOcc ℱ (s - 1) : Set (Finset α)) :=
  Papers.arxiv_2603_18948.isUpperSet_iterDisjointOcc (hℱ.isUpperSet hs) (s - 1)

end CorollaryUpperSet

section RefinedAlgebraic

variable {α : Type*} [DecidableEq α]

/-- Canonical $k$-element initial segment $\{j \in \mathrm{Fin}(m) : j < k\}$. -/
@[nolint defsWithUnderscore]
def initSegFin (m k : ℕ) : Finset (Fin m) :=
  Finset.univ.filter fun j : Fin m ↦ j.val < k

theorem initSegFin_def (m k : ℕ) :
    initSegFin m k = Finset.univ.filter fun j : Fin m ↦ j.val < k := by rfl

@[simp]
theorem mem_initSegFin {m k : ℕ} {j : Fin m} :
    j ∈ initSegFin m k ↔ j.val < k := by
  simp [initSegFin]

private lemma card_initSegFin {m k : ℕ} (hkm : k ≤ m) :
    (initSegFin m k).card = k := by
  have himg : initSegFin m k = (Finset.range k).attach.image
      (fun i ↦ (⟨i.1, Nat.lt_of_lt_of_le (Finset.mem_range.mp i.2) hkm⟩ : Fin m)) := by
    ext j
    simp only [initSegFin, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
      Finset.mem_attach]
    constructor
    · intro hj
      exact ⟨⟨j.val, Finset.mem_range.mpr hj⟩, Fin.ext rfl⟩
    · rintro ⟨⟨v, hv⟩, _, rfl⟩
      exact Finset.mem_range.mp hv
  rw [himg, Finset.card_image_of_injective, Finset.card_attach, Finset.card_range]
  intro a b hEq
  exact Subtype.ext (Fin.mk.inj hEq)

/-- Extended decomposition $C^G$ of a superset $G \supseteq G_0 = \bigsqcup_j B_j$, placing
$G \setminus G_0$ into the first block so $B_j \subseteq C_j^G$ for all $j$. -/
@[nolint defsWithUnderscore]
def extendDecomp {s : ℕ} (hs1 : 1 ≤ s - 1) (B : Fin (s - 1) → Finset α)
    (G₀ G : Finset α) (j : Fin (s - 1)) : Finset α :=
  if j = ⟨0, hs1⟩ then B j ∪ (G \ G₀) else B j

theorem extendDecomp_def {s : ℕ} (hs1 : 1 ≤ s - 1) (B : Fin (s - 1) → Finset α)
    (G₀ G : Finset α) :
    extendDecomp hs1 B G₀ G =
      fun j : Fin (s - 1) ↦ if j = ⟨0, hs1⟩ then B j ∪ (G \ G₀) else B j := by rfl

@[simp]
theorem extendDecomp_apply {s : ℕ} (hs1 : 1 ≤ s - 1) (B : Fin (s - 1) → Finset α)
    (G₀ G : Finset α) (j : Fin (s - 1)) :
    extendDecomp hs1 B G₀ G j =
      if j = ⟨0, hs1⟩ then B j ∪ (G \ G₀) else B j := by rfl

private lemma subset_extendDecomp {s : ℕ} (hs1 : 1 ≤ s - 1) (B : Fin (s - 1) → Finset α)
    (G₀ G : Finset α) (j : Fin (s - 1)) :
    B j ⊆ extendDecomp hs1 B G₀ G j := by
  dsimp [extendDecomp]
  split_ifs
  · exact Finset.subset_union_left
  · exact Finset.Subset.rfl

private lemma extendDecomp_mem_family {s : ℕ} {ℱ : Finset (Finset α)}
    (hℱ : IsMatchingSaturated s ℱ) (hs : 2 ≤ s) (hs1 : 1 ≤ s - 1)
    {B : Fin (s - 1) → Finset α} (hB : ∀ j, B j ∈ ℱ) (G₀ G : Finset α)
    (j : Fin (s - 1)) :
    extendDecomp hs1 B G₀ G j ∈ ℱ := by
  dsimp [extendDecomp]
  split_ifs
  · exact hℱ.isUpperSet hs Finset.subset_union_left (hB j)
  · exact hB j

private lemma extendDecomp_pairwise_disjoint {s : ℕ} (hs1 : 1 ≤ s - 1)
    {B : Fin (s - 1) → Finset α} (hBdisj : Pairwise (Function.onFun Disjoint B))
    {G₀ : Finset α} (hBG₀ : Finset.univ.biUnion B = G₀) (G : Finset α) :
    Pairwise (Function.onFun Disjoint (extendDecomp hs1 B G₀ G)) := by
  intro i j hij
  change Disjoint (extendDecomp hs1 B G₀ G i) (extendDecomp hs1 B G₀ G j)
  have hdisj_rem : ∀ k : Fin (s - 1), Disjoint (G \ G₀) (B k) := fun k ↦
    Finset.disjoint_left.mpr fun x hx hxk ↦
      (Finset.mem_sdiff.mp hx).2 (hBG₀ ▸ Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ k, hxk⟩)
  dsimp [extendDecomp]
  split_ifs with hi hj hj
  · exact (hij (hi.trans hj.symm)).elim
  · exact Finset.disjoint_union_left.mpr ⟨hBdisj hij, hdisj_rem j⟩
  · exact Finset.disjoint_union_right.mpr ⟨hBdisj hij, (hdisj_rem i).symm⟩
  · exact hBdisj hij

private lemma extendDecomp_biUnion {s : ℕ} (hs1 : 1 ≤ s - 1)
    (B : Fin (s - 1) → Finset α) {G₀ G : Finset α}
    (hBG₀ : Finset.univ.biUnion B = G₀) (hG₀G : G₀ ⊆ G) :
    Finset.univ.biUnion (extendDecomp hs1 B G₀ G) = G := by
  ext x
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, extendDecomp]
  constructor
  · rintro ⟨j, hj⟩
    split_ifs at hj
    · rcases Finset.mem_union.mp hj with hjB | hjR
      · exact hG₀G (hBG₀ ▸ Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, hjB⟩)
      · exact (Finset.mem_sdiff.mp hjR).1
    · exact hG₀G (hBG₀ ▸ Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, hj⟩)
  · intro hxG
    by_cases hxG₀ : x ∈ G₀
    · rw [← hBG₀, Finset.mem_biUnion] at hxG₀
      obtain ⟨j, _, hjB⟩ := hxG₀
      refine ⟨j, ?_⟩
      split_ifs
      · exact Finset.mem_union_left _ hjB
      · exact hjB
    · refine ⟨⟨0, hs1⟩, ?_⟩
      simp only [↓reduceIte]
      exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hxG, hxG₀⟩)

/-- Polynomial $p_{G, k, S}$ associated with $G \in \mathcal{G}_0$ and
$S \subseteq \mathrm{Fin}(s - 1)$ of size $k$ using the canonical extended decomposition. -/
@[nolint defsWithUnderscore]
def supersetDecompPoly {s : ℕ} (hs1 : 1 ≤ s - 1)
    (B : Fin (s - 1) → Finset α) (G₀ G : Finset α)
    (S : Finset (Fin (s - 1))) : (α → Bool) → ℝ :=
  decomposedPoly (extendDecomp hs1 B G₀ G) S

theorem supersetDecompPoly_def {s : ℕ} (hs1 : 1 ≤ s - 1)
    (B : Fin (s - 1) → Finset α) (G₀ G : Finset α)
    (S : Finset (Fin (s - 1))) :
    supersetDecompPoly hs1 B G₀ G S =
      decomposedPoly (extendDecomp hs1 B G₀ G) S := by rfl

@[simp]
theorem supersetDecompPoly_apply {s : ℕ} (hs1 : 1 ≤ s - 1)
    (B : Fin (s - 1) → Finset α) (G₀ G : Finset α)
    (S : Finset (Fin (s - 1))) (x : α → Bool) :
    supersetDecompPoly hs1 B G₀ G S x =
      decomposedPoly (extendDecomp hs1 B G₀ G) S x := by rfl

/-- **Claim 4.8**: for any superset decompositions $C, C'$ satisfying
$B_j \subseteq C_j$ and $B_j \subseteq C'_j$ for all $j$ (where $B_j \in \mathcal{F}$) and any
distinct $S, S'$ of size $k$, $\mathrm{decomposedPoly}\ C\ S \cdot \mathrm{decomposedPoly}\ C'\ S'
= 0$ pointwise. -/
theorem decomposedPoly_mul_eq_zero_of_subset {s k : ℕ} {ℱ : Finset (Finset α)}
    (hℱ : IsMatchingSaturated s ℱ)
    {B C C' : Fin (s - 1) → Finset α} (hB : ∀ j, B j ∈ ℱ)
    (hBC : ∀ j, B j ⊆ C j) (hBC' : ∀ j, B j ⊆ C' j)
    {S S' : Finset (Fin (s - 1))}
    (hScard : S.card = k) (hS'card : S'.card = k) (hSS' : S ≠ S') (x : α → Bool) :
    decomposedPoly C S x * decomposedPoly C' S' x = 0 := by
  have hex_h : ∃ h ∈ S, h ∉ S' := by
    by_contra hall
    push Not at hall
    exact hSS' (Finset.eq_of_subset_of_card_le hall (by omega))
  obtain ⟨h, hhS, hhS'⟩ := hex_h
  have hBne : (B h).Nonempty := Finset.nonempty_iff_ne_empty.mpr (hℱ.ne_empty_of_mem (hB h))
  obtain ⟨t, htB⟩ := hBne
  have ht1 : t ∈ S.biUnion C :=
    Finset.mem_biUnion.mpr ⟨h, hhS, hBC h htB⟩
  have ht2 : t ∈ (Finset.univ \ S').biUnion C' :=
    Finset.mem_biUnion.mpr ⟨h, Finset.mem_sdiff.mpr ⟨Finset.mem_univ h, hhS'⟩, hBC' h htB⟩
  simp only [decomposedPoly_apply]
  rw [← Finset.mul_prod_erase _ _ ht1, ← Finset.mul_prod_erase _ _ ht2]
  have hzero := boolCoord_mul_one_sub t x
  calc ((boolCoord t x * ∏ j ∈ (S.biUnion C).erase t, boolCoord j x) *
        ∏ j ∈ (Finset.univ \ S).biUnion C, (1 - boolCoord j x)) *
       ((∏ j ∈ S'.biUnion C', boolCoord j x) *
        ((1 - boolCoord t x) *
          ∏ j ∈ ((Finset.univ \ S').biUnion C').erase t, (1 - boolCoord j x)))
      = (boolCoord t x * (1 - boolCoord t x)) *
        ((∏ j ∈ (S.biUnion C).erase t, boolCoord j x) *
          (∏ j ∈ (Finset.univ \ S).biUnion C, (1 - boolCoord j x)) *
          (∏ j ∈ S'.biUnion C', boolCoord j x) *
          ∏ j ∈ ((Finset.univ \ S').biUnion C').erase t, (1 - boolCoord j x)) := by ring
    _ = 0 := by rw [hzero, zero_mul]

/-- **Claim 4.8 (Inner-Product Form)**: for any superset decompositions
$C, C'$ satisfying $B_j \subseteq C_j$ and $B_j \subseteq C'_j$ ($B_j \in \mathcal{F}$) and
distinct $S, S'$ of size $k$, $\mathrm{decomposedPoly}\ C\ S$ and
$\mathrm{decomposedPoly}\ C'\ S'$ are orthogonal under
$\langle f, g \rangle = \sum_{\bm{x}} f(\bm{x}) g(\bm{x})$. -/
theorem cubeInnerProd_decomposedPoly_eq_zero_of_subset [Fintype α] {s k : ℕ}
    {ℱ : Finset (Finset α)} (hℱ : IsMatchingSaturated s ℱ)
    {B C C' : Fin (s - 1) → Finset α} (hB : ∀ j, B j ∈ ℱ)
    (hBC : ∀ j, B j ⊆ C j) (hBC' : ∀ j, B j ⊆ C' j)
    {S S' : Finset (Fin (s - 1))}
    (hScard : S.card = k) (hS'card : S'.card = k) (hSS' : S ≠ S') :
    cubeInnerProd (decomposedPoly C S) (decomposedPoly C' S') = 0 := by
  rw [cubeInnerProd_def]
  exact Finset.sum_eq_zero fun x _ ↦
    decomposedPoly_mul_eq_zero_of_subset hℱ hB hBC hBC' hScard hS'card hSS' x

/-- **Claim 4.8 (Canonical Extension Form)**: for distinct $S, S'$ of
size $k$ and $G, G' \in \mathcal{G}_0$, $p_{G, k, S} \cdot p_{G', k, S'} = 0$ pointwise. -/
theorem supersetDecompPoly_mul_eq_zero_of_ne {s k : ℕ} {ℱ : Finset (Finset α)}
    (hℱ : IsMatchingSaturated s ℱ) (hs1 : 1 ≤ s - 1)
    {B : Fin (s - 1) → Finset α} (hB : ∀ j, B j ∈ ℱ)
    {G₀ G G' : Finset α} {S S' : Finset (Fin (s - 1))}
    (hScard : S.card = k) (hS'card : S'.card = k) (hSS' : S ≠ S') (x : α → Bool) :
    supersetDecompPoly hs1 B G₀ G S x * supersetDecompPoly hs1 B G₀ G' S' x = 0 :=
  decomposedPoly_mul_eq_zero_of_subset hℱ hB
    (subset_extendDecomp hs1 B G₀ G) (subset_extendDecomp hs1 B G₀ G') hScard hS'card hSS' x

/-- **Claim 4.8 (Canonical Extension Inner-Product Form)**: for distinct
$S, S'$ of size $k$ and $G, G' \in \mathcal{G}_0$, $p_{G, k, S}$ and $p_{G', k, S'}$ are
orthogonal under $\langle f, g \rangle = \sum_{\bm{x}} f(\bm{x}) g(\bm{x})$. -/
theorem cubeInnerProd_supersetDecompPoly_eq_zero_of_ne [Fintype α] {s k : ℕ}
    {ℱ : Finset (Finset α)} (hℱ : IsMatchingSaturated s ℱ) (hs1 : 1 ≤ s - 1)
    {B : Fin (s - 1) → Finset α} (hB : ∀ j, B j ∈ ℱ)
    {G₀ G G' : Finset α} {S S' : Finset (Fin (s - 1))}
    (hScard : S.card = k) (hS'card : S'.card = k) (hSS' : S ≠ S') :
    cubeInnerProd (supersetDecompPoly hs1 B G₀ G S)
      (supersetDecompPoly hs1 B G₀ G' S') = 0 :=
  cubeInnerProd_decomposedPoly_eq_zero_of_subset hℱ hB
    (subset_extendDecomp hs1 B G₀ G) (subset_extendDecomp hs1 B G₀ G') hScard hS'card hSS'

/-- Relabeling lemma (Equation (12), `Improved_bound_on_s-saturated_families.tex:783`): given
pairwise disjoint $B_0, \dots, B_{s-2} \in \mathcal{F}$ and $D_0, \dots, D_{s-2} \in
\mathcal{F}$, for any $k \le s - 1$ there exists a permutation $\sigma$ of $\mathrm{Fin}(s - 1)$
such that $\bigcup_{j < k} D_{\sigma(j)}$ meets every $B_h$ ($h < k$). -/
private lemma exists_perm_hitting_initSeg {s : ℕ} {ℱ : Finset (Finset α)}
    (hℱ : IsMatchingSaturated s ℱ)
    {B D : Fin (s - 1) → Finset α} (hB : ∀ j, B j ∈ ℱ) (hD : ∀ j, D j ∈ ℱ)
    (hDdisj : Pairwise (Function.onFun Disjoint D))
    {k : ℕ} (hk : k ≤ s - 1) :
    ∃ σ : Equiv.Perm (Fin (s - 1)),
      ∀ h : Fin (s - 1), h.val < k →
        ((initSegFin (s - 1) k).biUnion (D ∘ σ) ∩ B h).Nonempty := by
  have hhit : ∀ t : Fin (s - 1), ∃ r : Fin (s - 1), (D r ∩ B t).Nonempty := by
    intro t
    by_contra hall
    push Not at hall
    have hall_disj : ∀ r : Fin (s - 1), Disjoint (D r) (B t) := fun r ↦
      Finset.disjoint_iff_inter_eq_empty.mpr (hall r)
    have hDinj : Function.Injective D := by
      intro i j hij
      by_contra hne
      have hd : Disjoint (D i) (D j) := hDdisj hne
      rw [hij, Finset.disjoint_self_iff_empty] at hd
      exact hℱ.ne_empty_of_mem (hD j) hd
    have hnotmem : B t ∉ Finset.univ.image D := by
      rw [Finset.mem_image]
      rintro ⟨r, _, hr⟩
      have hd := hall_disj r
      rw [hr, Finset.disjoint_self_iff_empty] at hd
      exact hℱ.ne_empty_of_mem (hB t) hd
    let M : Finset (Finset α) := insert (B t) (Finset.univ.image D)
    have hM : Finset.IsSetMatching M ℱ := by
      rw [Finset.isSetMatching_iff]
      refine ⟨?_, ?_⟩
      · intro X hX
        rcases Finset.mem_insert.mp hX with rfl | hXimg
        · exact hB t
        · obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hXimg; exact hD r
      · intro X hX Y hY hXY
        rcases Finset.mem_insert.mp hX with rfl | hXimg
        · obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp ((Finset.mem_insert.mp hY).resolve_left
            (Ne.symm hXY))
          exact (hall_disj r).symm
        · obtain ⟨r₁, _, rfl⟩ := Finset.mem_image.mp hXimg
          rcases Finset.mem_insert.mp hY with rfl | hYimg
          · exact hall_disj r₁
          · obtain ⟨r₂, _, rfl⟩ := Finset.mem_image.mp hYimg
            exact hDdisj (fun h ↦ hXY (congrArg D h))
    have hMcard : M.card = s := by
      rw [Finset.card_insert_of_notMem hnotmem, Finset.card_image_of_injective _ hDinj,
        Finset.card_univ, Fintype.card_fin]
      have hs1 : 1 ≤ s - 1 := Fin.pos t
      omega
    have := Finset.le_setMatchingNum_of_isSetMatching hM
    have := hℱ.setMatchingNum_lt
    omega
  induction k with
  | zero =>
    exact ⟨Equiv.refl _, fun h hh ↦ absurd hh (Nat.not_lt_zero _)⟩
  | succ k ih =>
    obtain ⟨σ, hσ⟩ := ih (Nat.le_of_succ_le hk)
    let hk_fin : Fin (s - 1) := ⟨k, hk⟩
    obtain ⟨r, hr⟩ := hhit hk_fin
    let m : Fin (s - 1) := σ.symm r
    by_cases hm : m.val < k + 1
    · refine ⟨σ, fun h hh ↦ ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hh with hlt | heq
      · obtain ⟨x, hx⟩ := hσ h hlt
        obtain ⟨hxU, hxB⟩ := Finset.mem_inter.mp hx
        obtain ⟨j, hj, hxD⟩ := Finset.mem_biUnion.mp hxU
        have hj' : j ∈ initSegFin (s - 1) (k + 1) := by
          simp only [initSegFin, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
          omega
        exact ⟨x, Finset.mem_inter.mpr ⟨Finset.mem_biUnion.mpr ⟨j, hj', hxD⟩, hxB⟩⟩
      · have hheq : h = hk_fin := Fin.ext heq
        rw [hheq]
        obtain ⟨x, hx⟩ := hr
        obtain ⟨hxD, hxB⟩ := Finset.mem_inter.mp hx
        have hm_mem : m ∈ initSegFin (s - 1) (k + 1) := by
          simp only [initSegFin, Finset.mem_filter, Finset.mem_univ, true_and]
          exact hm
        have hσm : (D ∘ σ) m = D r := by simp [m]
        exact ⟨x, Finset.mem_inter.mpr ⟨Finset.mem_biUnion.mpr ⟨m, hm_mem, hσm ▸ hxD⟩, hxB⟩⟩
    · let σ' : Equiv.Perm (Fin (s - 1)) := σ * Equiv.swap hk_fin m
      refine ⟨σ', fun h hh ↦ ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hh with hlt | heq
      · obtain ⟨x, hx⟩ := hσ h hlt
        obtain ⟨hxU, hxB⟩ := Finset.mem_inter.mp hx
        obtain ⟨j, hj, hxD⟩ := Finset.mem_biUnion.mp hxU
        have hjlt : j.val < k := by
          simpa [initSegFin] using hj
        have hj_ne1 : j ≠ hk_fin := fun hEq ↦ by
          have := congrArg Fin.val hEq
          dsimp [hk_fin] at this
          omega
        have hj_ne2 : j ≠ m := fun hEq ↦ by
          have := congrArg Fin.val hEq
          omega
        have hσ'j : (D ∘ σ') j = (D ∘ σ) j := by
          simp [σ', Equiv.swap_apply_of_ne_of_ne hj_ne1 hj_ne2]
        have hj' : j ∈ initSegFin (s - 1) (k + 1) := by
          simp only [initSegFin, Finset.mem_filter, Finset.mem_univ, true_and]
          omega
        exact ⟨x, Finset.mem_inter.mpr ⟨Finset.mem_biUnion.mpr ⟨j, hj', hσ'j ▸ hxD⟩, hxB⟩⟩
      · have hheq : h = hk_fin := Fin.ext heq
        rw [hheq]
        obtain ⟨x, hx⟩ := hr
        obtain ⟨hxD, hxB⟩ := Finset.mem_inter.mp hx
        have hσ'k : (D ∘ σ') hk_fin = D r := by
          simp [σ', m]
        have hk_mem : hk_fin ∈ initSegFin (s - 1) (k + 1) := by
          simp [initSegFin, hk_fin]
        exact ⟨x, Finset.mem_inter.mpr ⟨Finset.mem_biUnion.mpr ⟨hk_fin, hk_mem, hσ'k ▸ hxD⟩, hxB⟩⟩

/-- **Claim 4.9**: if $B_j \subseteq C_j$ for all $j$ and $D$ is a tuple
whose first $k$ parts meet every $B_u$ ($u < k$), then for any $S$ of size $k \le s - 1$ with
$S \ne \{0, \dots, k - 1\}$,
$\mathrm{decomposedPoly}\ C\ S \cdot \mathrm{decomposedPoly}\ D\ \{0, \dots, k-1\} = 0$
pointwise. -/
theorem decomposedPoly_mul_initSegFin_eq_zero_of_subset {s k : ℕ}
    {B C D : Fin (s - 1) → Finset α} (hBC : ∀ j, B j ⊆ C j)
    (hhit : ∀ u : Fin (s - 1), u.val < k →
      ((initSegFin (s - 1) k).biUnion D ∩ B u).Nonempty)
    {S : Finset (Fin (s - 1))} (hScard : S.card = k) (hk : k ≤ s - 1)
    (hSne : S ≠ initSegFin (s - 1) k) (x : α → Bool) :
    decomposedPoly C S x * decomposedPoly D (initSegFin (s - 1) k) x = 0 := by
  have hex_u : ∃ u ∈ initSegFin (s - 1) k, u ∉ S := by
    by_contra hall
    push Not at hall
    have hcard0 : (initSegFin (s - 1) k).card = k := card_initSegFin hk
    exact hSne (Finset.eq_of_subset_of_card_le hall (by omega)).symm
  obtain ⟨u, hu0, huS⟩ := hex_u
  have hult : u.val < k := by simpa [initSegFin] using hu0
  obtain ⟨t, ht⟩ := hhit u hult
  obtain ⟨htD, htB⟩ := Finset.mem_inter.mp ht
  have ht1 : t ∈ (Finset.univ \ S).biUnion C :=
    Finset.mem_biUnion.mpr ⟨u, Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, huS⟩, hBC u htB⟩
  simp only [decomposedPoly_apply]
  rw [← Finset.mul_prod_erase _ _ ht1, ← Finset.mul_prod_erase _ _ htD]
  have hzero := boolCoord_mul_one_sub t x
  calc ((∏ j ∈ S.biUnion C, boolCoord j x) *
        ((1 - boolCoord t x) *
          ∏ j ∈ ((Finset.univ \ S).biUnion C).erase t, (1 - boolCoord j x))) *
       ((boolCoord t x * ∏ j ∈ ((initSegFin (s - 1) k).biUnion D).erase t, boolCoord j x) *
        ∏ j ∈ (Finset.univ \ initSegFin (s - 1) k).biUnion D, (1 - boolCoord j x))
      = (boolCoord t x * (1 - boolCoord t x)) *
        ((∏ j ∈ S.biUnion C, boolCoord j x) *
          (∏ j ∈ ((Finset.univ \ S).biUnion C).erase t, (1 - boolCoord j x)) *
          (∏ j ∈ ((initSegFin (s - 1) k).biUnion D).erase t, boolCoord j x) *
          ∏ j ∈ (Finset.univ \ initSegFin (s - 1) k).biUnion D, (1 - boolCoord j x)) := by ring
    _ = 0 := by rw [hzero, zero_mul]

/-- **Claim 4.9 (Inner-Product Form)**: under $B_j \subseteq C_j$ and the
hitting condition of Claim 4.9, $\mathrm{decomposedPoly}\ C\ S$ and
$\mathrm{decomposedPoly}\ D\ \{0, \dots, k - 1\}$ are orthogonal under
$\langle f, g \rangle = \sum_{\bm{x}} f(\bm{x}) g(\bm{x})$ whenever
$S \ne \{0, \dots, k - 1\}$. -/
theorem cubeInnerProd_decomposedPoly_initSegFin_eq_zero_of_subset [Fintype α] {s k : ℕ}
    {B C D : Fin (s - 1) → Finset α} (hBC : ∀ j, B j ⊆ C j)
    (hhit : ∀ u : Fin (s - 1), u.val < k →
      ((initSegFin (s - 1) k).biUnion D ∩ B u).Nonempty)
    {S : Finset (Fin (s - 1))} (hScard : S.card = k) (hk : k ≤ s - 1)
    (hSne : S ≠ initSegFin (s - 1) k) :
    cubeInnerProd (decomposedPoly C S) (decomposedPoly D (initSegFin (s - 1) k)) = 0 := by
  rw [cubeInnerProd_def]
  exact Finset.sum_eq_zero fun x _ ↦
    decomposedPoly_mul_initSegFin_eq_zero_of_subset hBC hhit hScard hk hSne x

/-- **Claim 4.9 (Canonical Extension Form)**: if $D^H$ is a decomposition of
$H$ whose first $k$ parts meet every $B_u$ ($u < k$), then for any $G \in \mathcal{G}_0$ and any $S$
of size $k$ with $S \ne \{0, \dots, k - 1\}$,
$p_{G, k, S} \cdot \mathrm{decomposedPoly}\ D^H\ \{0, \dots, k-1\} = 0$ pointwise. -/
theorem supersetDecompPoly_mul_decomposedPoly_eq_zero {s k : ℕ} (hs1 : 1 ≤ s - 1)
    (B : Fin (s - 1) → Finset α) (G₀ G : Finset α)
    {D : Fin (s - 1) → Finset α}
    (hhit : ∀ u : Fin (s - 1), u.val < k →
      ((initSegFin (s - 1) k).biUnion D ∩ B u).Nonempty)
    {S : Finset (Fin (s - 1))} (hScard : S.card = k) (hk : k ≤ s - 1)
    (hSne : S ≠ initSegFin (s - 1) k) (x : α → Bool) :
    supersetDecompPoly hs1 B G₀ G S x * decomposedPoly D (initSegFin (s - 1) k) x = 0 :=
  decomposedPoly_mul_initSegFin_eq_zero_of_subset
    (subset_extendDecomp hs1 B G₀ G) hhit hScard hk hSne x

/-- **Claim 4.9 (Canonical Extension Inner-Product Form)**: under the
hitting condition of Claim 4.9, $p_{G, k, S}$ and
$q_{H, k} = \mathrm{decomposedPoly}\ D^H\ \{0, \dots, k - 1\}$ are orthogonal under
$\langle f, g \rangle = \sum_{\bm{x}} f(\bm{x}) g(\bm{x})$ whenever
$S \ne \{0, \dots, k - 1\}$. -/
theorem cubeInnerProd_supersetDecompPoly_decomposedPoly_eq_zero [Fintype α] {s k : ℕ}
    (hs1 : 1 ≤ s - 1) (B : Fin (s - 1) → Finset α) (G₀ G : Finset α)
    {D : Fin (s - 1) → Finset α}
    (hhit : ∀ u : Fin (s - 1), u.val < k →
      ((initSegFin (s - 1) k).biUnion D ∩ B u).Nonempty)
    {S : Finset (Fin (s - 1))} (hScard : S.card = k) (hk : k ≤ s - 1)
    (hSne : S ≠ initSegFin (s - 1) k) :
    cubeInnerProd (supersetDecompPoly hs1 B G₀ G S)
      (decomposedPoly D (initSegFin (s - 1) k)) = 0 :=
  cubeInnerProd_decomposedPoly_initSegFin_eq_zero_of_subset
    (subset_extendDecomp hs1 B G₀ G) hhit hScard hk hSne

private lemma two_pow_binomialThreshold_le_card_superset [Fintype α] {s : ℕ}
    {ℱ : Finset (Finset α)} (hℱ : IsMatchingSaturated s ℱ) (hs : 2 ≤ s)
    {G₀ : Finset α} (hG₀ : G₀ ∈ iterDisjointOcc ℱ (s - 1))
    (hG₀_card : G₀.card ≤ Fintype.card α - binomialThreshold (Fintype.card α) s) :
    2 ^ binomialThreshold (Fintype.card α) s ≤
      ((iterDisjointOcc ℱ (s - 1)).filter fun G ↦ G₀ ⊆ G).card := by
  let 𝒢 := iterDisjointOcc ℱ (s - 1)
  let 𝒢₀ := 𝒢.filter fun G ↦ G₀ ⊆ G
  have h𝒢_inc : IsUpperSet (𝒢 : Set (Finset α)) := hℱ.isUpperSet_iterDisjointOcc hs
  have hsup_sub : G₀ᶜ.powerset.image (fun A ↦ G₀ ∪ A) ⊆ 𝒢₀ := by
    intro G hG
    obtain ⟨A, _, rfl⟩ := Finset.mem_image.mp hG
    exact Finset.mem_filter.mpr
      ⟨h𝒢_inc Finset.subset_union_left hG₀, Finset.subset_union_left⟩
  have hinj_sup : Set.InjOn (fun A ↦ G₀ ∪ A) G₀ᶜ.powerset := by
    intro A₁ hA₁ A₂ hA₂ hEq
    ext x
    constructor
    · intro hx
      have hx1 : x ∈ G₀ ∪ A₂ := by
        change x ∈ (fun A ↦ G₀ ∪ A) A₂
        rw [← hEq]
        exact Finset.mem_union_right _ hx
      rcases Finset.mem_union.mp hx1 with hxG₀ | hxA₂
      · exact absurd hxG₀ (Finset.mem_compl.mp (Finset.mem_powerset.mp hA₁ hx))
      · exact hxA₂
    · intro hx
      have hx1 : x ∈ G₀ ∪ A₁ := by
        change x ∈ (fun A ↦ G₀ ∪ A) A₁
        rw [hEq]
        exact Finset.mem_union_right _ hx
      rcases Finset.mem_union.mp hx1 with hxG₀ | hxA₁
      · exact absurd hxG₀ (Finset.mem_compl.mp (Finset.mem_powerset.mp hA₂ hx))
      · exact hxA₁
  have hcard_img : (G₀ᶜ.powerset.image (fun A ↦ G₀ ∪ A)).card = 2 ^ G₀ᶜ.card := by
    rw [Finset.card_image_of_injOn hinj_sup, Finset.card_powerset]
  have hcomp_card : G₀ᶜ.card = Fintype.card α - G₀.card := by
    have := Finset.card_add_card_compl G₀
    omega
  have ht₀_le : binomialThreshold (Fintype.card α) s ≤ Fintype.card α :=
    binomialThreshold_le_self (Fintype.card α) s
  have hpow_le : 2 ^ binomialThreshold (Fintype.card α) s ≤ 2 ^ G₀ᶜ.card :=
    Nat.pow_le_pow_right (by norm_num) (by omega)
  exact hpow_le.trans (hcard_img ▸ Finset.card_le_card hsup_sub)

/-- **Proposition 4.7**: for any $k \le s - 1$, base
decomposition $G_0 = B_0 \sqcup \dots \sqcup B_{s-2}$ with $B_j \in \mathcal{F}$, arbitrary
superset decompositions $G = C^G_0 \sqcup \dots \sqcup C^G_{s-2}$ ($G \in \mathcal{G}_0$) with
$C^G_j \in \mathcal{F}$ and $B_j \subseteq C^G_j$, and chosen decompositions
$H = D^H_0 \sqcup \dots \sqcup D^H_{s-2}$ ($H \in \mathcal{G} \setminus \mathcal{G}_0$) whose
first $k$ parts meet every $B_u$ ($u < k$), the polynomial family
$\{p_{G, k, S} : G \in \mathcal{G}_0, |S| = k\} \sqcup \{q_{H, k} : H \in \mathcal{G} \setminus
\mathcal{G}_0\}$ is linearly independent over $\mathbb{R}$. -/
theorem linearIndependent_supersetDecompPoly [Fintype α] {s k : ℕ} {ℱ : Finset (Finset α)}
    (hℱ : IsMatchingSaturated s ℱ) (hk : k ≤ s - 1)
    {G₀ : Finset α} {B : Fin (s - 1) → Finset α}
    (hB : ∀ j, B j ∈ ℱ)
    (C : {G // G ∈ (iterDisjointOcc ℱ (s - 1)).filter fun G ↦ G₀ ⊆ G} →
      Fin (s - 1) → Finset α)
    (hC : ∀ G, (∀ j, C G j ∈ ℱ) ∧ Pairwise (Function.onFun Disjoint (C G)) ∧
      Finset.univ.biUnion (C G) = G.1 ∧ ∀ j, B j ⊆ C G j)
    (D : {H // H ∈ iterDisjointOcc ℱ (s - 1) \
        ((iterDisjointOcc ℱ (s - 1)).filter fun G ↦ G₀ ⊆ G)} → Fin (s - 1) → Finset α)
    (hD : ∀ H, (∀ j, D H j ∈ ℱ) ∧ Pairwise (Function.onFun Disjoint (D H)) ∧
      Finset.univ.biUnion (D H) = H.1 ∧
      ∀ u : Fin (s - 1), u.val < k →
        ((initSegFin (s - 1) k).biUnion (D H) ∩ B u).Nonempty) :
    let 𝒢 := iterDisjointOcc ℱ (s - 1)
    let 𝒢₀ := 𝒢.filter fun G ↦ G₀ ⊆ G
    let 𝒢₁ := 𝒢 \ 𝒢₀
    let 𝒮 : Finset (Finset (Fin (s - 1))) := Finset.univ.powersetCard k
    LinearIndependent ℝ
      (Sum.elim
        (fun p : 𝒢₀ × 𝒮 ↦ decomposedPoly (C p.1) p.2.1)
        (fun H : 𝒢₁ ↦ decomposedPoly (D H) (initSegFin (s - 1) k))) := by
  intro 𝒢 𝒢₀ 𝒢₁ 𝒮
  let S₀ : Finset (Fin (s - 1)) := initSegFin (s - 1) k
  have hS₀_card : S₀.card = k := card_initSegFin hk
  have hS₀_mem : S₀ ∈ 𝒮 := Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hS₀_card⟩
  let pPoly : 𝒢₀ → 𝒮 → (α → Bool) → ℝ := fun G S ↦ decomposedPoly (C G) S.1
  let qPoly : 𝒢₁ → (α → Bool) → ℝ := fun H ↦ decomposedPoly (D H) S₀
  let idx := (𝒢₀ × 𝒮) ⊕ 𝒢₁
  let vecs : idx → (α → Bool) → ℝ := Sum.elim (fun p ↦ pPoly p.1 p.2) qPoly
  have h𝒢₀_sub : 𝒢₀ ⊆ 𝒢 := Finset.filter_subset _ _
  change LinearIndependent ℝ vecs
  rw [Fintype.linearIndependent_iff]
  intro c hsum
  let αc : 𝒢₀ → 𝒮 → ℝ := fun G S ↦ c (Sum.inl (G, S))
  let βc : 𝒢₁ → ℝ := fun H ↦ c (Sum.inr H)
  let S₀' : 𝒮 := ⟨S₀, hS₀_mem⟩
  let f₀ : (α → Bool) → ℝ :=
    (∑ G : 𝒢₀, αc G S₀' • pPoly G S₀') + ∑ H : 𝒢₁, βc H • qPoly H
  let fS : 𝒮 → (α → Bool) → ℝ := fun S ↦ ∑ G : 𝒢₀, αc G S • pPoly G S
  have hsplit_sum : f₀ + ∑ S ∈ Finset.univ.erase S₀', fS S = 0 := by
    calc f₀ + ∑ S ∈ Finset.univ.erase S₀', fS S
        = ((∑ G : 𝒢₀, αc G S₀' • pPoly G S₀') + ∑ S ∈ Finset.univ.erase S₀', fS S) +
            ∑ H : 𝒢₁, βc H • qPoly H := by dsimp [f₀]; rw [add_right_comm]
      _ = (∑ S : 𝒮, ∑ G : 𝒢₀, αc G S • pPoly G S) + ∑ H : 𝒢₁, βc H • qPoly H := by
            rw [add_comm (∑ G : 𝒢₀, αc G S₀' • pPoly G S₀'),
              Finset.sum_erase_add _ _ (Finset.mem_univ S₀')]
      _ = (∑ p : 𝒢₀ × 𝒮, αc p.1 p.2 • pPoly p.1 p.2) + ∑ H : 𝒢₁, βc H • qPoly H := by
            rw [Fintype.sum_prod_type, Finset.sum_comm]
      _ = ∑ i : idx, c i • vecs i := by
            rw [Fintype.sum_sum_type]
            rfl
      _ = 0 := hsum
  have hf₀_orth_fS : ∀ S : 𝒮, S ≠ S₀' → ∀ x : α → Bool, f₀ x * fS S x = 0 := by
    intro S hSS₀ x
    have hSne : S.1 ≠ S₀ := fun h ↦ hSS₀ (Subtype.ext h)
    have hScard : S.1.card = k := (Finset.mem_powersetCard.mp S.2).2
    have hp_orth : ∀ G : 𝒢₀, pPoly G S₀' x * fS S x = 0 := by
      intro G
      dsimp [fS]
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_eq_zero fun G' _ ↦ ?_
      have h0 := decomposedPoly_mul_eq_zero_of_subset hℱ hB
        (hC G).2.2.2 (hC G').2.2.2 hS₀_card hScard (Ne.symm hSne) x
      calc pPoly G S₀' x * (αc G' S * pPoly G' S x)
          = αc G' S * (pPoly G S₀' x * pPoly G' S x) := by ring
        _ = 0 := by rw [h0, mul_zero]
    have hq_orth : ∀ H : 𝒢₁, qPoly H x * fS S x = 0 := by
      intro H
      dsimp [fS]
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_eq_zero fun G' _ ↦ ?_
      have h0 := decomposedPoly_mul_initSegFin_eq_zero_of_subset
        (hC G').2.2.2 (hD H).2.2.2 hScard hk hSne x
      calc qPoly H x * (αc G' S * pPoly G' S x)
          = αc G' S * (pPoly G' S x * qPoly H x) := by ring
        _ = 0 := by rw [h0, mul_zero]
    dsimp [f₀]
    rw [Finset.sum_apply, Finset.sum_apply, add_mul,
      Finset.sum_mul, Finset.sum_mul,
      Finset.sum_eq_zero fun G _ ↦ by
        rw [Pi.smul_apply, smul_eq_mul, mul_assoc, hp_orth G, mul_zero],
      Finset.sum_eq_zero fun H _ ↦ by
        rw [Pi.smul_apply, smul_eq_mul, mul_assoc, hq_orth H, mul_zero],
      add_zero]
  have hf₀_zero : f₀ = 0 := by
    ext x
    have hx := congrFun hsplit_sum x
    simp only [Pi.add_apply, Finset.sum_apply, Pi.zero_apply] at hx
    have hmul : f₀ x * (f₀ x + ∑ S ∈ Finset.univ.erase S₀', fS S x) = 0 := by
      rw [hx, mul_zero]
    have horth_sum : f₀ x * ∑ S ∈ Finset.univ.erase S₀', fS S x = 0 := by
      rw [Finset.mul_sum]
      refine Finset.sum_eq_zero fun S hS ↦ ?_
      exact hf₀_orth_fS S (Finset.ne_of_mem_erase hS) x
    rw [mul_add, horth_sum, add_zero] at hmul
    exact mul_self_eq_zero.mp hmul
  have hrem_zero : ∑ S ∈ Finset.univ.erase S₀', fS S = 0 := by
    rw [hf₀_zero, zero_add] at hsplit_sum
    exact hsplit_sum
  have hfS_zero : ∀ S : 𝒮, S ≠ S₀' → fS S = 0 := by
    intro S₁ hS₁
    ext x
    have hx := congrFun hrem_zero x
    simp only [Finset.sum_apply, Pi.zero_apply] at hx
    have hmul : fS S₁ x * (∑ S ∈ Finset.univ.erase S₀', fS S x) = 0 := by
      rw [hx, mul_zero]
    have hcross : ∀ S ∈ Finset.univ.erase S₀',
        fS S₁ x * fS S x = if S = S₁ then (fS S₁ x) ^ 2 else 0 := by
      intro S _
      split_ifs with hEq
      · subst S; ring
      · have hp_cross : ∀ G : 𝒢₀, pPoly G S₁ x * fS S x = 0 := by
          intro G
          dsimp [fS]
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
          refine Finset.sum_eq_zero fun G' _ ↦ ?_
          have h0 := decomposedPoly_mul_eq_zero_of_subset hℱ hB
            (hC G).2.2.2 (hC G').2.2.2
            (Finset.mem_powersetCard.mp S₁.2).2 (Finset.mem_powersetCard.mp S.2).2
            (fun h ↦ hEq (Subtype.ext h.symm)) x
          calc pPoly G S₁ x * (αc G' S * pPoly G' S x)
              = αc G' S * (pPoly G S₁ x * pPoly G' S x) := by ring
            _ = 0 := by rw [h0, mul_zero]
        have hfold : fS S₁ x * fS S x =
            ∑ G : 𝒢₀, αc G S₁ * (pPoly G S₁ x * fS S x) := by
          conv_lhs => rw [show fS S₁ = ∑ G : 𝒢₀, αc G S₁ • pPoly G S₁ from rfl]
          rw [Finset.sum_apply, Finset.sum_mul]
          refine Finset.sum_congr rfl fun G _ ↦ ?_
          rw [Pi.smul_apply, smul_eq_mul, mul_assoc]
        rw [hfold]
        exact Finset.sum_eq_zero fun G _ ↦ by rw [hp_cross G, mul_zero]
    rw [Finset.mul_sum, Finset.sum_congr rfl hcross, Finset.sum_ite_eq',
      ite_eq_left (Finset.mem_erase.mpr ⟨hS₁, Finset.mem_univ S₁⟩)] at hmul
    exact sq_eq_zero_iff.mp hmul
  have hunion_𝒢 : 𝒢₀ ∪ 𝒢₁ = 𝒢 := Finset.union_sdiff_of_subset h𝒢₀_sub
  have hdisj_𝒢 : Disjoint 𝒢₀ 𝒢₁ := Finset.disjoint_sdiff
  have hf₀_ind : (∀ G : 𝒢₀, αc G S₀' = 0) ∧ (∀ H : 𝒢₁, βc H = 0) := by
    let X : Finset α → Finset α := fun G ↦
      if h : G ∈ 𝒢₀ then S₀.biUnion (C ⟨G, h⟩)
      else if h' : G ∈ 𝒢₁ then S₀.biUnion (D ⟨G, h'⟩) else ∅
    let Y : Finset α → Finset α := fun G ↦
      if h : G ∈ 𝒢₀ then (Finset.univ \ S₀).biUnion (C ⟨G, h⟩)
      else if h' : G ∈ 𝒢₁ then (Finset.univ \ S₀).biUnion (D ⟨G, h'⟩) else ∅
    have hli_f₀ := linearIndependent_mixedProd_of_disjoint (𝒢 := 𝒢) (X := X) (Y := Y)
      (fun G hG ↦ by
        dsimp [X, Y]
        split_ifs with hG₀' hG₁'
        · exact (decomposedPoly_partition (C ⟨G, hG₀'⟩) S₀ (hC ⟨G, hG₀'⟩).2.1).1
        · exact (decomposedPoly_partition (D ⟨G, hG₁'⟩) S₀ (hD ⟨G, hG₁'⟩).2.1).1
        · exact absurd (Finset.mem_sdiff.mpr ⟨hG, hG₀'⟩) hG₁')
      (fun G hG ↦ by
        dsimp [X, Y]
        split_ifs with hG₀' hG₁'
        · have hp := (decomposedPoly_partition (C ⟨G, hG₀'⟩) S₀ (hC ⟨G, hG₀'⟩).2.1).2
          exact hp.trans (hC ⟨G, hG₀'⟩).2.2.1
        · have hp := (decomposedPoly_partition (D ⟨G, hG₁'⟩) S₀ (hD ⟨G, hG₁'⟩).2.1).2
          exact hp.trans (hD ⟨G, hG₁'⟩).2.2.1
        · exact absurd (Finset.mem_sdiff.mpr ⟨hG, hG₀'⟩) hG₁')
    let c₀_fun : Finset α → ℝ := fun G ↦
      if h : G ∈ 𝒢₀ then αc ⟨G, h⟩ S₀'
      else if h' : G ∈ 𝒢₁ then βc ⟨G, h'⟩ else 0
    let c₀ : 𝒢 → ℝ := fun G ↦ c₀_fun G.1
    have hc₀_sum : ∑ G : 𝒢, c₀ G • mixedProd (X G.1) (Y G.1) = 0 := by
      have hcoe : ∑ G : 𝒢, c₀ G • mixedProd (X G.1) (Y G.1) =
          ∑ G ∈ 𝒢, c₀_fun G • mixedProd (X G) (Y G) :=
        Finset.sum_attach 𝒢 (fun G ↦ c₀_fun G • mixedProd (X G) (Y G))
      rw [hcoe, ← hunion_𝒢, Finset.sum_union hdisj_𝒢]
      have hsum0 : ∑ G ∈ 𝒢₀, c₀_fun G • mixedProd (X G) (Y G) =
          ∑ G : 𝒢₀, αc G S₀' • pPoly G S₀' := by
        rw [← Finset.sum_attach 𝒢₀ (fun G ↦ c₀_fun G • mixedProd (X G) (Y G))]
        refine Finset.sum_congr rfl fun G _ ↦ ?_
        simp only [c₀_fun, X, Y, pPoly, dite_eq_left G.2]
        rfl
      have hsum1 : ∑ H ∈ 𝒢₁, c₀_fun H • mixedProd (X H) (Y H) =
          ∑ H : 𝒢₁, βc H • qPoly H := by
        rw [← Finset.sum_attach 𝒢₁ (fun H ↦ c₀_fun H • mixedProd (X H) (Y H))]
        refine Finset.sum_congr rfl fun H _ ↦ ?_
        have hnot0 : H.1 ∉ 𝒢₀ := (Finset.mem_sdiff.mp H.2).2
        simp only [c₀_fun, X, Y, qPoly, dite_eq_right hnot0, dite_eq_left H.2]
        rfl
      rw [hsum0, hsum1]
      exact hf₀_zero
    have hc₀_zero := Fintype.linearIndependent_iff.mp hli_f₀ c₀ hc₀_sum
    refine ⟨fun G ↦ ?_, fun H ↦ ?_⟩
    · have h0 := hc₀_zero ⟨G.1, h𝒢₀_sub G.2⟩
      simp only [c₀, c₀_fun, dite_eq_left G.2] at h0
      exact h0
    · have h0 := hc₀_zero ⟨H.1, (Finset.mem_sdiff.mp H.2).1⟩
      have hnot0 : H.1 ∉ 𝒢₀ := (Finset.mem_sdiff.mp H.2).2
      simp only [c₀, c₀_fun, dite_eq_right hnot0, dite_eq_left H.2] at h0
      exact h0
  have hfS_ind : ∀ (S : 𝒮) (G : 𝒢₀), αc G S = 0 := by
    intro S G
    by_cases hSS₀ : S = S₀'
    · subst hSS₀; exact hf₀_ind.1 G
    · let XS : Finset α → Finset α := fun H ↦
        if h : H ∈ 𝒢₀ then S.1.biUnion (C ⟨H, h⟩) else ∅
      let YS : Finset α → Finset α := fun H ↦
        if h : H ∈ 𝒢₀ then (Finset.univ \ S.1).biUnion (C ⟨H, h⟩) else ∅
      have hli_S := linearIndependent_mixedProd_of_disjoint (𝒢 := 𝒢₀) (X := XS) (Y := YS)
        (fun H hH ↦ by
          simp only [XS, YS, dite_eq_left hH]
          exact (decomposedPoly_partition (C ⟨H, hH⟩) S.1 (hC ⟨H, hH⟩).2.1).1)
        (fun H hH ↦ by
          simp only [XS, YS, dite_eq_left hH]
          exact ((decomposedPoly_partition (C ⟨H, hH⟩) S.1 (hC ⟨H, hH⟩).2.1).2).trans
            (hC ⟨H, hH⟩).2.2.1)
      have hfs_eq : ∑ H : 𝒢₀, αc H S • mixedProd (XS H.1) (YS H.1) = 0 := by
        have hterm : ∀ H : 𝒢₀, mixedProd (XS H.1) (YS H.1) = pPoly H S := by
          intro H
          simp only [XS, YS, pPoly, dite_eq_left H.2]
          rfl
        simp_rw [hterm]
        exact hfS_zero S hSS₀
      exact Fintype.linearIndependent_iff.mp hli_S (fun H ↦ αc H S) hfs_eq G
  rintro (⟨G, S⟩ | H)
  · exact hfS_ind S G
  · exact hf₀_ind.2 H

/-- **Lemma 4.6**: for any $k \in \{0, 1, \dots, s - 1\}$ and
$G_0 \in \mathcal{G}$, letting $\mathcal{G}_0 := \{G \in \mathcal{G} : G_0 \subseteq G\}$,
$$\dim(\mathrm{span}(\mathcal{W}_k)) \ge
  |\mathcal{G}| + \left(\binom{s - 1}{k} - 1\right) \cdot |\mathcal{G}_0|.$$ -/
theorem finrank_span_familyPolyLevel_ge [Fintype α] {s k : ℕ} {ℱ : Finset (Finset α)}
    (hℱ : IsMatchingSaturated s ℱ) (hs : 2 ≤ s) (hk : k ≤ s - 1)
    {G₀ : Finset α} (hG₀ : G₀ ∈ iterDisjointOcc ℱ (s - 1)) :
    let 𝒢 := iterDisjointOcc ℱ (s - 1)
    let 𝒢₀ := 𝒢.filter fun G ↦ G₀ ⊆ G
    𝒢.card + ((s - 1).choose k - 1) * 𝒢₀.card ≤
      Module.finrank ℝ (Submodule.span ℝ (familyPolyLevel ℱ s k)) := by
  intro 𝒢 𝒢₀
  have hs1 : 1 ≤ s - 1 := by omega
  obtain ⟨B, hB, hBdisj, hBG₀⟩ := (mem_iterDisjointOcc_iff hs1).mp hG₀
  let S₀ : Finset (Fin (s - 1)) := initSegFin (s - 1) k
  have hS₀_card : S₀.card = k := card_initSegFin hk
  let 𝒮 : Finset (Finset (Fin (s - 1))) := Finset.univ.powersetCard k
  let 𝒢₁ : Finset (Finset α) := 𝒢 \ 𝒢₀
  have hex_D : ∀ H : 𝒢₁, ∃ D : Fin (s - 1) → Finset α,
      (∀ j, D j ∈ ℱ) ∧ Pairwise (Function.onFun Disjoint D) ∧
        Finset.univ.biUnion D = H.1 ∧
        ∀ u : Fin (s - 1), u.val < k → (S₀.biUnion D ∩ B u).Nonempty := by
    intro H
    have hH𝒢 : H.1 ∈ 𝒢 := (Finset.mem_sdiff.mp H.2).1
    obtain ⟨D₀, hD₀, hD₀disj, hD₀H⟩ := (mem_iterDisjointOcc_iff hs1).mp hH𝒢
    obtain ⟨σ, hσ⟩ := exists_perm_hitting_initSeg hℱ hB hD₀ hD₀disj hk
    refine ⟨D₀ ∘ σ, fun j ↦ hD₀ (σ j), ?_, ?_, hσ⟩
    · intro i j hij
      exact hD₀disj (σ.injective.ne hij)
    · ext x
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Function.comp_apply]
      rw [← hD₀H, Finset.mem_biUnion]
      exact ⟨fun ⟨j, hx⟩ ↦ ⟨σ j, Finset.mem_univ _, hx⟩,
        fun ⟨r, _, hx⟩ ↦ ⟨σ.symm r, by simpa using hx⟩⟩
  let D : 𝒢₁ → Fin (s - 1) → Finset α := fun H ↦ Classical.choose (hex_D H)
  have hD_spec : ∀ H : 𝒢₁, (∀ j, D H j ∈ ℱ) ∧ Pairwise (Function.onFun Disjoint (D H)) ∧
      Finset.univ.biUnion (D H) = H.1 ∧
      ∀ u : Fin (s - 1), u.val < k → (S₀.biUnion (D H) ∩ B u).Nonempty :=
    fun H ↦ Classical.choose_spec (hex_D H)
  let C : 𝒢₀ → Fin (s - 1) → Finset α := fun G ↦ extendDecomp hs1 B G₀ G.1
  have hC_spec : ∀ G : 𝒢₀, (∀ j, C G j ∈ ℱ) ∧ Pairwise (Function.onFun Disjoint (C G)) ∧
      Finset.univ.biUnion (C G) = G.1 ∧ ∀ j, B j ⊆ C G j := fun G ↦
    ⟨extendDecomp_mem_family hℱ hs hs1 hB G₀ G.1,
      extendDecomp_pairwise_disjoint hs1 hBdisj hBG₀ G.1,
      extendDecomp_biUnion hs1 B hBG₀ (Finset.mem_filter.mp G.2).2,
      subset_extendDecomp hs1 B G₀ G.1⟩
  let pPoly : 𝒢₀ → 𝒮 → (α → Bool) → ℝ := fun G S ↦ decomposedPoly (C G) S.1
  let qPoly : 𝒢₁ → (α → Bool) → ℝ := fun H ↦ decomposedPoly (D H) S₀
  let idx := (𝒢₀ × 𝒮) ⊕ 𝒢₁
  let vecs : idx → (α → Bool) → ℝ := Sum.elim (fun p ↦ pPoly p.1 p.2) qPoly
  have h𝒢₀_sub : 𝒢₀ ⊆ 𝒢 := Finset.filter_subset _ _
  have hli : LinearIndependent ℝ vecs :=
    linearIndependent_supersetDecompPoly hℱ hk hB C hC_spec D hD_spec
  have hmem_level : ∀ i : idx, vecs i ∈ familyPolyLevel ℱ s k := by
    rintro (⟨G, S⟩ | H)
    · exact ⟨C G, S.1, (hC_spec G).1, (hC_spec G).2.1,
        (Finset.mem_powersetCard.mp S.2).2, rfl⟩
    · exact ⟨D H, S₀, (hD_spec H).1, (hD_spec H).2.1, hS₀_card, rfl⟩
  have hspan_le : Submodule.span ℝ (Set.range vecs) ≤ Submodule.span ℝ (familyPolyLevel ℱ s k) := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact Submodule.subset_span (hmem_level i)
  let vecsSub : idx → Submodule.span ℝ (Set.range vecs) :=
    fun i ↦ ⟨vecs i, Submodule.subset_span ⟨i, rfl⟩⟩
  have hli_sub : LinearIndependent ℝ vecsSub :=
    hli.of_comp (Submodule.span ℝ (Set.range vecs)).subtype
  have hfin_le : Fintype.card idx ≤
      Module.finrank ℝ (Submodule.span ℝ (familyPolyLevel ℱ s k)) :=
    hli_sub.fintype_card_le_finrank.trans (Submodule.finrank_mono hspan_le)
  have h𝒢₀_le : 𝒢₀.card ≤ 𝒢.card := Finset.card_le_card h𝒢₀_sub
  have hchoose_pos : 1 ≤ (s - 1).choose k := Nat.choose_pos hk
  have hsdiff : 𝒢₁.card = 𝒢.card - 𝒢₀.card := Finset.card_sdiff_of_subset h𝒢₀_sub
  have hcard_idx : Fintype.card idx = 𝒢.card + ((s - 1).choose k - 1) * 𝒢₀.card := by
    simp only [idx, 𝒮, Fintype.card_sum, Fintype.card_prod, Fintype.card_coe,
      Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    have hmul : ((s - 1).choose k - 1) * 𝒢₀.card + 𝒢₀.card =
        𝒢₀.card * (s - 1).choose k := by
      rw [Nat.sub_mul, one_mul, Nat.sub_add_cancel (Nat.le_mul_of_pos_left _ hchoose_pos),
        mul_comm]
    omega
  omega

/-- **Lemma 4.6 (Threshold Form)**: if $G_0 \in \mathcal{G} =
\mathcal{F}^{\Box (s - 1)}$ satisfies $|G_0| \le n - g(n, s)$, then for every
$k \in \{0, 1, \dots, s - 1\}$,
$$\dim(\mathrm{span}(\mathcal{W}_k)) \ge
  |\mathcal{G}| + \left(\binom{s - 1}{k} - 1\right) \cdot 2^{g(n, s)}.$$ -/
theorem finrank_span_familyPolyLevel_ge_threshold [Fintype α] {s k : ℕ}
    {ℱ : Finset (Finset α)} (hℱ : IsMatchingSaturated s ℱ) (hs : 2 ≤ s)
    (hk : k ≤ s - 1) {G₀ : Finset α} (hG₀ : G₀ ∈ iterDisjointOcc ℱ (s - 1))
    (hG₀_card : G₀.card ≤ Fintype.card α - binomialThreshold (Fintype.card α) s) :
    (iterDisjointOcc ℱ (s - 1)).card +
        ((s - 1).choose k - 1) * 2 ^ binomialThreshold (Fintype.card α) s ≤
      Module.finrank ℝ (Submodule.span ℝ (familyPolyLevel ℱ s k)) := by
  have hpow := two_pow_binomialThreshold_le_card_superset hℱ hs hG₀ hG₀_card
  have hmono : ((s - 1).choose k - 1) * 2 ^ binomialThreshold (Fintype.card α) s ≤
      ((s - 1).choose k - 1) * ((iterDisjointOcc ℱ (s - 1)).filter fun G ↦ G₀ ⊆ G).card :=
    Nat.mul_le_mul_left _ hpow
  exact (Nat.add_le_add_left hmono _).trans (finrank_span_familyPolyLevel_ge hℱ hs hk hG₀)

/-- **Theorem 1.3**: for every $s$-saturated set family
$\mathcal{F} \subseteq 2^V$ ($|V| = n \ge 1$, $2 \le s \le n + 1$),
$$|\mathcal{F}| \ge
  \left(1 - \frac{1}{s}\right) \cdot 2^n +
  \left(\frac{2^{s-1}}{s} - 1\right) \cdot 2^{g(n,s)}.$$ -/
theorem card_ge_algebraic_threshold [Fintype α] {s : ℕ} {ℱ : Finset (Finset α)}
    (hℱ : IsMatchingSaturated s ℱ) (hs : 2 ≤ s) (hsn : s ≤ Fintype.card α + 1) :
    (1 - 1 / (s : ℝ)) * (2 : ℝ) ^ Fintype.card α +
      ((2 : ℝ) ^ (s - 1) / (s : ℝ) - 1) *
        (2 : ℝ) ^ binomialThreshold (Fintype.card α) s ≤ (ℱ.card : ℝ) := by
  let n : ℕ := Fintype.card α
  let t₀ : ℕ := binomialThreshold n s
  let 𝒢 : Finset (Finset α) := iterDisjointOcc ℱ (s - 1)
  have ht₀_le : t₀ ≤ n := binomialThreshold_le_self n s
  have hsle : s ≤ 2 ^ (s - 1) := le_two_pow_pred_of_two_le hs
  have h𝒢_main : s * 𝒢.card + (2 ^ (s - 1) - s) * 2 ^ t₀ ≤ 2 ^ n := by
    by_cases hlarge : ∀ G ∈ 𝒢, n - t₀ < G.card
    · let smallSets : Finset (Finset α) :=
        Finset.univ.filter fun A : Finset α ↦ A.card ≤ t₀
      have hcompl_sub : 𝒢ᶜˢ ⊆ smallSets := by
        intro A hA
        rw [Finset.mem_compls] at hA
        have hgt := hlarge Aᶜ hA
        have hsumc : Aᶜ.card + A.card = n := by
          simp [n]
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ A, by omega⟩
      have hsmall_eq : smallSets =
          (Finset.range (t₀ + 1)).biUnion fun i ↦ Finset.univ.powersetCard i := by
        ext A
        simp only [smallSets, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
          Finset.mem_range, Finset.mem_powersetCard]
        exact ⟨fun h ↦ ⟨A.card, Nat.lt_succ_of_le h, Finset.subset_univ A, rfl⟩,
          fun ⟨i, hi, _, hcard⟩ ↦ hcard ▸ Nat.lt_succ_iff.mp hi⟩
      have hsmall_card : smallSets.card = ∑ i ∈ Finset.range (t₀ + 1), n.choose i := by
        rw [hsmall_eq, Finset.card_biUnion]
        · refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.card_powersetCard, Finset.card_univ]
        · intro i _ j _ hij
          exact Finset.disjoint_left.mpr fun A hAi hAj ↦
            hij ((Finset.mem_powersetCard.mp hAi).2.symm.trans
              (Finset.mem_powersetCard.mp hAj).2)
      have h𝒢_le_sum : 𝒢.card ≤ ∑ i ∈ Finset.range (t₀ + 1), n.choose i := by
        rw [← Finset.card_compls 𝒢, ← hsmall_card]
        exact Finset.card_le_card hcompl_sub
      have hspec := binomialThreshold_spec (n := n) (s := s) hs hsn
      dsimp [t₀] at h𝒢_le_sum ⊢
      nlinarith
    · push Not at hlarge
      obtain ⟨G₀, hG₀, hG₀_card⟩ := hlarge
      let 𝒢₀ : Finset (Finset α) := 𝒢.filter fun G ↦ G₀ ⊆ G
      have h𝒢₀_ge : 2 ^ t₀ ≤ 𝒢₀.card :=
        two_pow_binomialThreshold_le_card_superset hℱ hs hG₀ hG₀_card
      have hsum_fin := sum_finrank_span_familyPolyLevel_le (s := s) hℱ
      have hterm_le : ∀ k ∈ Finset.range s,
          𝒢.card + ((s - 1).choose k - 1) * 𝒢₀.card ≤
            Module.finrank ℝ (Submodule.span ℝ (familyPolyLevel ℱ s k)) := by
        intro k hk
        exact finrank_span_familyPolyLevel_ge hℱ hs
          (Nat.le_pred_of_lt (Finset.mem_range.mp hk)) hG₀
      have hsum_le : ∑ k ∈ Finset.range s, (𝒢.card + ((s - 1).choose k - 1) * 𝒢₀.card) ≤
          2 ^ n :=
        (Finset.sum_le_sum hterm_le).trans hsum_fin
      have hs_eq : s = (s - 1) + 1 := by omega
      have hsum_choose : ∑ k ∈ Finset.range s, (s - 1).choose k = 2 ^ (s - 1) := by
        rw [hs_eq]
        exact Nat.sum_range_choose (s - 1)
      have hsum_id : ∑ k ∈ Finset.range s, (𝒢.card + ((s - 1).choose k - 1) * 𝒢₀.card) +
          s * 𝒢₀.card = s * 𝒢.card + 2 ^ (s - 1) * 𝒢₀.card := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul,
          ← Finset.sum_mul]
        have hadd_one : ∑ k ∈ Finset.range s, ((s - 1).choose k - 1) + s =
            ∑ k ∈ Finset.range s, (s - 1).choose k := by
          have h1 : ∀ k ∈ Finset.range s, ((s - 1).choose k - 1) + 1 = (s - 1).choose k := by
            intro k hk
            exact Nat.sub_add_cancel (Nat.choose_pos (Nat.le_pred_of_lt (Finset.mem_range.mp hk)))
          calc ∑ k ∈ Finset.range s, ((s - 1).choose k - 1) + s
              = ∑ k ∈ Finset.range s, (((s - 1).choose k - 1) + 1) := by
                rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul,
                  mul_one]
            _ = ∑ k ∈ Finset.range s, (s - 1).choose k := Finset.sum_congr rfl h1
        calc s * 𝒢.card + (∑ k ∈ Finset.range s, ((s - 1).choose k - 1)) * 𝒢₀.card + s * 𝒢₀.card
            = s * 𝒢.card + (∑ k ∈ Finset.range s, ((s - 1).choose k - 1) + s) * 𝒢₀.card := by
              ring
          _ = s * 𝒢.card + 2 ^ (s - 1) * 𝒢₀.card := by rw [hadd_one, hsum_choose]
      have hmul_s : 2 ^ (s - 1) * 𝒢₀.card = (2 ^ (s - 1) - s) * 𝒢₀.card + s * 𝒢₀.card := by
        rw [← Nat.add_mul, Nat.sub_add_cancel hsle]
      have hmono : (2 ^ (s - 1) - s) * 2 ^ t₀ ≤ (2 ^ (s - 1) - s) * 𝒢₀.card :=
        Nat.mul_le_mul_left _ h𝒢₀_ge
      omega
  have hF_add_𝒢 : ℱ.card + 𝒢.card = 2 ^ n := by
    dsimp [𝒢, n]
    rw [← hℱ.compls_compl_eq hs hsn, Finset.card_compls, Finset.compl_eq_univ_sdiff,
      Finset.card_sdiff_of_subset (Finset.subset_univ ℱ), Finset.card_univ, Fintype.card_finset,
      add_comm, Nat.sub_add_cancel (by simpa using ℱ.card_le_univ)]
  have hreal : (s : ℝ) * (𝒢.card : ℝ) +
      ((2 : ℝ) ^ (s - 1) - (s : ℝ)) * (2 : ℝ) ^ t₀ ≤ (2 : ℝ) ^ n := by
    have hnat : ((s * 𝒢.card + (2 ^ (s - 1) - s) * 2 ^ t₀ : ℕ) : ℝ) ≤ ((2 ^ n : ℕ) : ℝ) := by
      exact_mod_cast h𝒢_main
    push_cast [Nat.cast_sub hsle] at hnat
    exact hnat
  have hF_real : (ℱ.card : ℝ) + (𝒢.card : ℝ) = (2 : ℝ) ^ n := by exact_mod_cast hF_add_𝒢
  have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (by omega : 0 < s)
  have h𝒢_div : (𝒢.card : ℝ) ≤
      ((2 : ℝ) ^ n - ((2 : ℝ) ^ (s - 1) - (s : ℝ)) * (2 : ℝ) ^ t₀) / (s : ℝ) := by
    rw [le_div_iff₀ hs_pos]
    linarith [mul_comm (s : ℝ) (𝒢.card : ℝ)]
  have hgoal : (1 - 1 / (s : ℝ)) * (2 : ℝ) ^ n +
      ((2 : ℝ) ^ (s - 1) / (s : ℝ) - 1) * (2 : ℝ) ^ t₀ =
      (2 : ℝ) ^ n - ((2 : ℝ) ^ n - ((2 : ℝ) ^ (s - 1) - (s : ℝ)) * (2 : ℝ) ^ t₀) / (s : ℝ) := by
    field_simp [hs_pos.ne']
    ring
  change (1 - 1 / (s : ℝ)) * (2 : ℝ) ^ n +
    ((2 : ℝ) ^ (s - 1) / (s : ℝ) - 1) * (2 : ℝ) ^ t₀ ≤ (ℱ.card : ℝ)
  rw [hgoal]
  linarith

/-- Non-vacuity witness for `card_ge_algebraic_threshold`: on `Fin 3` with $s = 2$, there
exists a $2$-saturated family $\mathcal{F}$ satisfying $2 \le s \le |\mathrm{Fin}\ 3| + 1$
with $0 < g(3, 2)$. -/
theorem exists_algebraic_threshold_witness :
    ∃ ℱ : Finset (Finset (Fin 3)),
      IsMatchingSaturated 2 ℱ ∧ 2 ≤ 2 ∧ 2 ≤ Fintype.card (Fin 3) + 1 ∧
        0 < binomialThreshold (Fintype.card (Fin 3)) 2 := by
  obtain ⟨ℱ, hℱ, _⟩ := exists_isMatchingSaturated_fin_three
  refine ⟨ℱ, hℱ, le_rfl, by simp, ?_⟩
  have h1 : 1 ≤ binomialThreshold 3 2 :=
    Finset.le_sup (f := id) (by decide : 1 ∈ (Finset.range 4).filter fun t ↦
      2 * (∑ i ∈ Finset.range (t + 1), (3 : ℕ).choose i) + (2 ^ (2 - 1) - 2) * 2 ^ t ≤ 2 ^ 3)
  rw [Fintype.card_fin]
  exact Nat.succ_le_iff.mp h1

end RefinedAlgebraic

end Papers.arxiv_2603_18948
