module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nguyen Thu Hang, Nguyen Thi Thanh Tam,
   Thanh Vu, "Ordered alternating paths and the depth of symbolic powers of cover ideals of
   graphs", arXiv:2607.04231v1, https://arxiv.org/abs/2607.04231v1. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.RingTheory.GradedResolution.PolynomialBetti
public import PaperLib.RingTheory.StanleyReisner.EdgeIdeal
public import Papers.arxiv_2607_04231.TeraiDuality

import Mathlib.LinearAlgebra.Dual.Lemmas
import TauCeti.LinearAlgebra.ExteriorAlgebra.Contraction

/-!
# Boolean-Cube Complement Duality for Vertex Cover and Edge Ideals

This module establishes the Boolean-cube complement duality between invalid Koszul subsets of
`H.coverIdeal k` on a vertex cover `W` and valid Koszul subsets of `H₀.edgeIdeal k` on the
interior vertex cover `W₀ = interiorVertexCover H W`, together with the orientation-sign identity
and the homology equivalence `nontrivial_coverIdeal_indicator_homology_iff`, proved in Lean with
standard Lean axioms.

## Main declarations

- **Interior vertex cover & complement bijection**: `interiorVertexCover`,
  `interiorVertexCover_subset`, `isVertexCover_sdiff_iff`, `invalidCoverEquivValidEdge`.
- **Orientation sign duality & homology comparison**: `orientSign`,
  `orientSign_koszulSign_compl`, `finrank_invalidKoszulStrand_homology_eq`,
  `one_le_and_le_succ_of_nontrivial_coverIdeal_indicator_homology`,
  `nontrivial_coverIdeal_indicator_homology_iff`.

## Source correspondence

Supports Section 2.1 and Section 2.4 of
`Depth_Powers_Cover_Tree.tex` (`arXiv:2607.04231v1`).

## Formalization Notes

None.
-/

public section

open scoped BigOperators DirectSum

namespace Papers.arxiv_2607_04231

open CategoryTheory CategoryTheory.Abelian TauCeti

/-! ### 1. Interior vertex cover and complement bijection -/

section InteriorVertexCover

universe u

variable {V : Type u}

/-- The interior of a vertex cover `W` in `H`: vertices `v ∈ W` all of whose `H`-neighbors also
lie in `W`. Deleting a subset `s ⊆ W` preserves the vertex-cover property if and only if `s` is an
independent set contained in `interiorVertexCover H W`. -/
@[expose] noncomputable def interiorVertexCover (H : SimpleGraph V) (W : Finset V) : Finset V := by
  classical
  exact W.filter fun v ↦ ∀ u, u ∉ W → ¬ H.Adj v u

lemma interiorVertexCover_subset (H : SimpleGraph V) (W : Finset V) :
    interiorVertexCover H W ⊆ W := by
  classical
  exact Finset.filter_subset _ _

@[simp]
lemma mem_interiorVertexCover_iff (H : SimpleGraph V) (W : Finset V) (v : V) :
    v ∈ interiorVertexCover H W ↔ v ∈ W ∧ ∀ u, u ∉ W → ¬ H.Adj v u := by
  classical
  simp [interiorVertexCover]

@[simp]
theorem interiorVertexCover_univ [Fintype V] (H : SimpleGraph V) :
    interiorVertexCover H Finset.univ = Finset.univ := by
  ext v
  simp [mem_interiorVertexCover_iff]

/-- For a vertex cover `W` of `H` and `s ⊆ W`, `W \ s` is a vertex cover of `H` if and only if
`s ⊆ interiorVertexCover H W` and `s` is an independent set of the induced subgraph on
`interiorVertexCover H W`. -/
theorem isVertexCover_sdiff_iff [DecidableEq V] {H : SimpleGraph V} {W : Finset V}
    (hW : H.IsVertexCover (W : Set V)) {s : Finset V} (hs : s ⊆ W) :
    H.IsVertexCover ((W \ s : Finset V) : Set V) ↔
      s ⊆ interiorVertexCover H W ∧
        (H.comap (Subtype.val : {x : V // x ∈ interiorVertexCover H W} → V)).IsIndepSet
          ((s.subtype (· ∈ interiorVertexCover H W) :
            Finset {x : V // x ∈ interiorVertexCover H W}) :
              Set {x : V // x ∈ interiorVertexCover H W}) := by
  classical
  constructor
  · intro hcov
    have hs₀ : s ⊆ interiorVertexCover H W := by
      intro v hv
      rw [mem_interiorVertexCover_iff]
      refine ⟨hs hv, fun u hu hadj ↦ ?_⟩
      rcases hcov hadj with hv' | hu'
      · exact (Finset.mem_sdiff.mp (Finset.mem_coe.mp hv')).2 hv
      · exact hu (Finset.mem_sdiff.mp (Finset.mem_coe.mp hu')).1
    refine ⟨hs₀, ?_⟩
    intro ⟨x, hx⟩ hx_mem ⟨y, hy⟩ hy_mem _ hadj
    have hxs : x ∈ s := Finset.mem_subtype.mp (Finset.mem_coe.mp hx_mem)
    have hys : y ∈ s := Finset.mem_subtype.mp (Finset.mem_coe.mp hy_mem)
    rcases hcov hadj with hx' | hy'
    · exact (Finset.mem_sdiff.mp (Finset.mem_coe.mp hx')).2 hxs
    · exact (Finset.mem_sdiff.mp (Finset.mem_coe.mp hy')).2 hys
  · rintro ⟨hs₀, hind⟩ x y hadj
    rcases hW hadj with hxW | hyW
    · by_cases hxs : x ∈ s
      · have hx₀ := (mem_interiorVertexCover_iff H W x).mp (hs₀ hxs)
        have hyW' : y ∈ W := by
          by_contra hy_not
          exact hx₀.2 y hy_not hadj
        by_cases hys : y ∈ s
        · exfalso
          have hx_sub : (⟨x, hs₀ hxs⟩ : {z : V // z ∈ interiorVertexCover H W}) ∈
              (s.subtype (· ∈ interiorVertexCover H W) :
                Finset {z : V // z ∈ interiorVertexCover H W}) :=
            Finset.mem_subtype.mpr hxs
          have hy_sub : (⟨y, hs₀ hys⟩ : {z : V // z ∈ interiorVertexCover H W}) ∈
              (s.subtype (· ∈ interiorVertexCover H W) :
                Finset {z : V // z ∈ interiorVertexCover H W}) :=
            Finset.mem_subtype.mpr hys
          have hne : (⟨x, hs₀ hxs⟩ : {z : V // z ∈ interiorVertexCover H W}) ≠ ⟨y, hs₀ hys⟩ :=
            fun h ↦ H.ne_of_adj hadj (congrArg Subtype.val h)
          exact hind hx_sub hy_sub hne hadj
        · exact Or.inr (Finset.mem_coe.mpr (Finset.mem_sdiff.mpr ⟨hyW', hys⟩))
      · exact Or.inl (Finset.mem_coe.mpr (Finset.mem_sdiff.mpr ⟨Finset.mem_coe.mp hxW, hxs⟩))
    · by_cases hys : y ∈ s
      · have hy₀ := (mem_interiorVertexCover_iff H W y).mp (hs₀ hys)
        have hxW' : x ∈ W := by
          by_contra hx_not
          exact hy₀.2 x hx_not hadj.symm
        by_cases hxs : x ∈ s
        · exfalso
          have hx_sub : (⟨x, hs₀ hxs⟩ : {z : V // z ∈ interiorVertexCover H W}) ∈
              (s.subtype (· ∈ interiorVertexCover H W) :
                Finset {z : V // z ∈ interiorVertexCover H W}) :=
            Finset.mem_subtype.mpr hxs
          have hy_sub : (⟨y, hs₀ hys⟩ : {z : V // z ∈ interiorVertexCover H W}) ∈
              (s.subtype (· ∈ interiorVertexCover H W) :
                Finset {z : V // z ∈ interiorVertexCover H W}) :=
            Finset.mem_subtype.mpr hys
          have hne : (⟨x, hs₀ hxs⟩ : {z : V // z ∈ interiorVertexCover H W}) ≠ ⟨y, hs₀ hys⟩ :=
            fun h ↦ H.ne_of_adj hadj (congrArg Subtype.val h)
          exact hind hx_sub hy_sub hne hadj
        · exact Or.inl (Finset.mem_coe.mpr (Finset.mem_sdiff.mpr ⟨hxW', hxs⟩))
      · exact Or.inr (Finset.mem_coe.mpr (Finset.mem_sdiff.mpr ⟨Finset.mem_coe.mp hyW, hys⟩))

/-- Complement bijection identifying `InvalidKoszulSubset (indicatorFinsupp W) (H.coverIdeal k) p`
with `ValidKoszulSubset (indicatorFinsupp univ) (H₀.edgeIdeal k) (W₀.card - p)`, where
`W₀ = interiorVertexCover H W` and `H₀ = H.comap Subtype.val`. -/
@[expose] noncomputable def invalidCoverEquivValidEdge {k : Type u} [Field k] [DecidableEq V]
    {H : SimpleGraph V} {W : Finset V} (hW : H.IsVertexCover (W : Set V))
    {p : ℕ} (hp : p ≤ (interiorVertexCover H W).card) :
    InvalidKoszulSubset (indicatorFinsupp W) (H.coverIdeal k) p ≃
      ValidKoszulSubset
        (indicatorFinsupp (Finset.univ : Finset {x : V // x ∈ interiorVertexCover H W}))
        ((H.comap (Subtype.val : {x : V // x ∈ interiorVertexCover H W} → V)).edgeIdeal k)
        ((interiorVertexCover H W).card - p) where
  toFun s :=
    have hsW : s.1.val ⊆ W :=
      Finset.coe_subset.mp (by simpa [support_indicatorFinsupp] using s.2.1)
    have hcov_sdiff : H.IsVertexCover ((W \ s.1.val : Finset V) : Set V) := by
      have hm := s.2.2
      rw [indicatorFinsupp_tsub_eq hsW, mem_monomialUpperSet_coverIdeal_iff,
        support_indicatorFinsupp] at hm
      exact hm
    have hpair := (isVertexCover_sdiff_iff hW hsW).mp hcov_sdiff
    let s₀ : Finset {x : V // x ∈ interiorVertexCover H W} :=
      s.1.val.subtype (· ∈ interiorVertexCover H W)
    have hs₀_card : s₀.card = p := by
      classical
      rw [Finset.card_subtype,
        Finset.filter_true_of_mem (fun x hx ↦ hpair.1 hx), s.1.2]
    let r₀ : Finset {x : V // x ∈ interiorVertexCover H W} := Finset.univ \ s₀
    have hr₀_card : r₀.card = (interiorVertexCover H W).card - p := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_coe, hs₀_card]
    ⟨Set.powersetCard.ofCard hr₀_card,
      by simp [support_indicatorFinsupp],
      by
        classical
        simp only [Set.powersetCard.ofCard]
        rw [indicatorFinsupp_tsub_eq (Finset.subset_univ _), mem_monomialUpperSet_edgeIdeal_iff,
          support_indicatorFinsupp, not_not]
        have hsdiff_eq : Finset.univ \ r₀ = s₀ := by
          ext x; simp [r₀]
        rw [hsdiff_eq]
        exact hpair.2⟩
  invFun r :=
    let s₀ : Finset {x : V // x ∈ interiorVertexCover H W} := Finset.univ \ r.1.val
    have hr_card : r.1.val.card = (interiorVertexCover H W).card - p := r.1.2
    have hs₀_card : s₀.card = p := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_coe, hr_card]
      omega
    let s : Finset V := s₀.map ⟨Subtype.val, Subtype.val_injective⟩
    have hs_card : s.card = p := by rw [Finset.card_map, hs₀_card]
    have hs₀_sub : s ⊆ interiorVertexCover H W := by
      intro x hx
      rcases Finset.mem_map.mp hx with ⟨⟨y, hy⟩, _, rfl⟩
      exact hy
    have hsW : s ⊆ W := hs₀_sub.trans (interiorVertexCover_subset H W)
    have hind : (H.comap (Subtype.val : {x : V // x ∈ interiorVertexCover H W} → V)).IsIndepSet
        ((s.subtype (· ∈ interiorVertexCover H W) :
          Finset {x : V // x ∈ interiorVertexCover H W}) :
            Set {x : V // x ∈ interiorVertexCover H W}) := by
      have hm := r.2.2
      rw [indicatorFinsupp_tsub_eq (Finset.subset_univ _), mem_monomialUpperSet_edgeIdeal_iff,
        support_indicatorFinsupp, not_not] at hm
      have hsub_eq : s.subtype (· ∈ interiorVertexCover H W) = s₀ := by
        ext ⟨x, hx⟩
        simp only [s, Finset.mem_subtype, Finset.mem_map, Function.Embedding.coeFn_mk]
        exact ⟨fun ⟨y, hy, h⟩ ↦ h ▸ hy, fun h ↦ ⟨⟨x, hx⟩, h, rfl⟩⟩
      rwa [hsub_eq]
    have hcov_sdiff : H.IsVertexCover ((W \ s : Finset V) : Set V) :=
      (isVertexCover_sdiff_iff hW hsW).mpr ⟨hs₀_sub, hind⟩
    ⟨Set.powersetCard.ofCard hs_card,
      by simp [support_indicatorFinsupp, Finset.coe_subset.mpr hsW],
      by
        simp only [Set.powersetCard.ofCard]
        rw [indicatorFinsupp_tsub_eq hsW, mem_monomialUpperSet_coverIdeal_iff,
          support_indicatorFinsupp]
        exact hcov_sdiff⟩
  left_inv s := by
    apply Subtype.ext; apply Subtype.ext
    ext x
    simp only [Set.powersetCard.ofCard, Finset.mem_map, Function.Embedding.coeFn_mk,
      Finset.mem_sdiff, Finset.mem_univ, Finset.mem_subtype, true_and, not_not]
    constructor
    · rintro ⟨⟨y, hy⟩, hys, rfl⟩; exact hys
    · intro hxs
      have hsW : s.1.val ⊆ W :=
        Finset.coe_subset.mp (by simpa [support_indicatorFinsupp] using s.2.1)
      have hcov_sdiff : H.IsVertexCover ((W \ s.1.val : Finset V) : Set V) := by
        have hm := s.2.2
        rw [indicatorFinsupp_tsub_eq hsW, mem_monomialUpperSet_coverIdeal_iff,
          support_indicatorFinsupp] at hm
        exact hm
      have hs₀ := ((isVertexCover_sdiff_iff hW hsW).mp hcov_sdiff).1
      exact ⟨⟨x, hs₀ hxs⟩, hxs, rfl⟩
  right_inv r := by
    apply Subtype.ext; apply Subtype.ext
    ext x
    simp only [Set.powersetCard.ofCard, Finset.mem_sdiff, Finset.mem_univ, true_and,
      Finset.mem_subtype, Finset.mem_map, Function.Embedding.coeFn_mk]
    constructor
    · intro h
      by_contra hxr
      exact h ⟨x, hxr, rfl⟩
    · intro h
      rintro ⟨y, hyr, hyx⟩
      exact hyr (Subtype.ext hyx ▸ h)

end InteriorVertexCover

/-! ### 2. Orientation sign duality and Koszul homology dimension identity -/

section OrientationSignDuality

universe u

/-- Orientation sign `(-1)^{∑_{x ∈ s} #{y < x}}` on a finite subset `s` of a finite linearly
ordered type `V₀`. -/
@[expose] noncomputable def orientSign {V₀ k : Type*} [Field k] [Fintype V₀] [LinearOrder V₀]
    (s : Finset V₀) : k :=
  (-1 : k) ^ (∑ x ∈ s, (Finset.univ.filter (fun y : V₀ ↦ y < x)).card)

lemma orientSign_sq {V₀ k : Type*} [Field k] [Fintype V₀] [LinearOrder V₀] (s : Finset V₀) :
    orientSign (k := k) s * orientSign (k := k) s = 1 := by
  simp only [orientSign, ← pow_add, ← two_mul, pow_mul]
  norm_num

lemma orientSign_insert {V₀ k : Type*} [Field k] [Fintype V₀] [LinearOrder V₀]
    {v : V₀} {s : Finset V₀} (hv : v ∉ s) :
    orientSign (k := k) (insert v s) =
      (-1 : k) ^ (Finset.univ.filter (fun y : V₀ ↦ y < v)).card * orientSign (k := k) s := by
  simp only [orientSign, Finset.sum_insert hv, pow_add]

lemma basisEraseSign_mul_compl_eq {V₀ k : Type*} [Field k] [Fintype V₀] [LinearOrder V₀]
    {s : Finset V₀} {v : V₀} (_hv : v ∈ s) :
    ((ExteriorAlgebra.basisEraseSign v s : ℤ) : k) *
        ((ExteriorAlgebra.basisEraseSign v (Finset.univ \ s.erase v) : ℤ) : k) =
      (-1 : k) ^ (Finset.univ.filter (fun y : V₀ ↦ y < v)).card := by
  rw [ExteriorAlgebra.basisEraseSign_eq_neg_one_pow_card_filter_lt,
    ExteriorAlgebra.basisEraseSign_eq_neg_one_pow_card_filter_lt]
  have hpart : (s.filter (fun j ↦ j < v)).card +
      ((Finset.univ \ s.erase v).filter (fun j ↦ j < v)).card =
      (Finset.univ.filter (fun y : V₀ ↦ y < v)).card := by
    have hdisj : Disjoint (s.filter (fun j ↦ j < v))
        ((Finset.univ \ s.erase v).filter (fun j ↦ j < v)) := by
      rw [Finset.disjoint_left]
      intro j hj1 hj2
      have hjs : j ∈ s := (Finset.mem_filter.mp hj1).1
      have hjv : j < v := (Finset.mem_filter.mp hj1).2
      have hnot : j ∉ s.erase v := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hj2).1).2
      exact hnot (Finset.mem_erase.mpr ⟨ne_of_lt hjv, hjs⟩)
    have hunion : s.filter (fun j ↦ j < v) ∪
        (Finset.univ \ s.erase v).filter (fun j ↦ j < v) =
        Finset.univ.filter (fun y : V₀ ↦ y < v) := by
      ext j
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_sdiff, Finset.mem_erase]
      by_cases hjs : j ∈ s
      · simp [hjs]
      · simp [hjs]
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  rw [← hpart, pow_add]
  push_cast
  rfl

/-- Complement sign identity relating `koszulSign` on `(s, t)` to `koszulSign` on
`(Finset.univ \ t, Finset.univ \ s)`. -/
theorem orientSign_koszulSign_compl {V₀ k : Type u} [Field k] [Fintype V₀] [LinearOrder V₀]
    (p : ℕ) (s : Set.powersetCard V₀ (p + 1)) (t : Set.powersetCard V₀ p)
    (s' : Set.powersetCard V₀ (Fintype.card V₀ - (p + 1)))
    (t' : Set.powersetCard V₀ (Fintype.card V₀ - p))
    (hs' : s'.val = Finset.univ \ s.val) (ht' : t'.val = Finset.univ \ t.val)
    (hcard : Fintype.card V₀ - p = (Fintype.card V₀ - (p + 1)) + 1) :
    orientSign (k := k) t'.val * koszulSign (V := V₀) (k := k) p s t =
      koszulSign (V := V₀) (k := k) (Fintype.card V₀ - (p + 1))
          (Set.powersetCard.ofCard ((Set.powersetCard.card_eq t').trans hcard)) s' *
        orientSign (k := k) s'.val := by
  by_cases hst : ∃ v ∈ s.val, t.val = s.val.erase v
  · obtain ⟨v, hv, hteq⟩ := hst
    have hvt' : v ∈ t'.val := by
      rw [ht', Finset.mem_sdiff, hteq, Finset.mem_erase]
      exact ⟨Finset.mem_univ v, fun h ↦ h.1 rfl⟩
    have hs'_erase : s'.val = t'.val.erase v := by
      rw [hs', ht', hteq]
      ext x
      simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_erase]
      by_cases hxv : x = v
      · subst hxv; simp [hv]
      · simp [hxv]
    have ht'_ins : t'.val = insert v s'.val := by
      rw [hs'_erase, Finset.insert_erase hvt']
    have hv_not_s' : v ∉ s'.val := by
      rw [hs'_erase]; exact Finset.notMem_erase v _
    have h1 := koszulSign_of_eq_erase (V := V₀) (k := k) p hv hteq
    have h2 := koszulSign_of_eq_erase (V := V₀) (k := k) (Fintype.card V₀ - (p + 1))
      (s := Set.powersetCard.ofCard ((Set.powersetCard.card_eq t').trans hcard))
      (t := s') hvt' hs'_erase
    have hor : orientSign (k := k) t'.val =
        (-1 : k) ^ (Finset.univ.filter (fun y : V₀ ↦ y < v)).card * orientSign (k := k) s'.val := by
      rw [ht'_ins, orientSign_insert (k := k) hv_not_s']
    rw [h1, h2, hor]
    have hcompl := basisEraseSign_mul_compl_eq (k := k) hv
    rw [← hteq, ← ht'] at hcompl
    have hsq : ((ExteriorAlgebra.basisEraseSign v s.val : ℤ) : k) *
        ((ExteriorAlgebra.basisEraseSign v s.val : ℤ) : k) = 1 := by
      rcases Int.units_eq_one_or (ExteriorAlgebra.basisEraseSign v s.val) with h | h <;>
        rw [h] <;> simp
    rw [← hcompl]
    calc
      (((ExteriorAlgebra.basisEraseSign v s.val : ℤ) : k) *
          ((ExteriorAlgebra.basisEraseSign v t'.val : ℤ) : k) * orientSign (k := k) s'.val) *
          ((ExteriorAlgebra.basisEraseSign v s.val : ℤ) : k) =
        ((ExteriorAlgebra.basisEraseSign v t'.val : ℤ) : k) * orientSign (k := k) s'.val *
          (((ExteriorAlgebra.basisEraseSign v s.val : ℤ) : k) *
            ((ExteriorAlgebra.basisEraseSign v s.val : ℤ) : k)) := by
          ring
      _ = ((ExteriorAlgebra.basisEraseSign v t'.val : ℤ) : k) * orientSign (k := k) s'.val := by
          rw [hsq, mul_one]
  · have hzero₁ : koszulSign (V := V₀) (k := k) p s t = 0 := by
      rw [koszulSign_def]
      exact Finset.sum_eq_zero fun v hv ↦ ite_eq_right fun hteq ↦ hst ⟨v, hv, hteq⟩
    have hzero₂ : koszulSign (V := V₀) (k := k) (Fintype.card V₀ - (p + 1))
        (Set.powersetCard.ofCard ((Set.powersetCard.card_eq t').trans hcard)) s' = 0 := by
      rw [koszulSign_def]
      refine Finset.sum_eq_zero fun v hv ↦ ite_eq_right fun hs'_eq ↦ hst ⟨v, ?_, ?_⟩
      · by_contra hv_not
        have hv_s' : v ∈ s'.val := by
          rw [hs']; exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hv_not⟩
        rw [hs'_eq] at hv_s'
        exact Finset.notMem_erase v _ hv_s'
      · ext x
        have hx_iff : x ∈ s'.val ↔ x ∈ t'.val.erase v := hs'_eq ▸ Iff.rfl
        simp only [hs', ht', Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_erase]
          at hx_iff ⊢
        by_cases hxv : x = v
        · subst hxv
          have hv_not_t : x ∉ t.val := by
            have := ht' ▸ hv
            exact (Finset.mem_sdiff.mp this).2
          exact ⟨fun h ↦ absurd h hv_not_t, fun h ↦ absurd rfl h.1⟩
        · tauto
    rw [hzero₁, hzero₂, mul_zero, zero_mul]

private noncomputable def piDualEquiv {ι k : Type*} [Field k] [Fintype ι] :
    (ι → k) ≃ₗ[k] Module.Dual k (ι → k) where
  toFun f :=
    { toFun := fun g ↦ ∑ i : ι, f i * g i
      map_add' := fun g₁ g₂ ↦ by simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun r g ↦ by simp [mul_left_comm, Finset.mul_sum] }
  invFun φ i := by
    classical
    exact φ (Pi.single i 1)
  left_inv f := by
    classical
    funext i
    simp [Pi.single_apply]
  right_inv φ := by
    classical
    apply LinearMap.ext; intro g
    have hg : g = ∑ i : ι, g i • Pi.single i (1 : k) := by
      funext j
      rw [Finset.sum_apply]
      simp [Pi.single_apply]
    conv_rhs => rw [hg, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [mul_comm]
  map_add' f₁ f₂ := by
    apply LinearMap.ext; intro g; simp [add_mul, Finset.sum_add_distrib]
  map_smul' r f := by
    apply LinearMap.ext; intro g; simp [mul_assoc, Finset.mul_sum]

/-- For any vertex cover `W` of `H` and `m ≤ (interiorVertexCover H W).card`, the homology of
`invalidKoszulStrand (indicatorFinsupp W) (H.coverIdeal k)` in degree `m` has the same
`k`-dimension as the homology of
`multidegKoszulStrand (indicatorFinsupp univ) (H₀.edgeIdeal k)` in degree `W₀.card - m`. -/
theorem finrank_invalidKoszulStrand_homology_eq {V k : Type u} [Field k] [Fintype V] [LinearOrder V]
    {H : SimpleGraph V} {W : Finset V} (hW : H.IsVertexCover (W : Set V))
    {m : ℕ} (hm : m ≤ (interiorVertexCover H W).card) :
    Module.finrank k ((invalidKoszulStrand (indicatorFinsupp W) (H.coverIdeal k)).homology m) =
      Module.finrank k ((multidegKoszulStrand
        (indicatorFinsupp (Finset.univ : Finset {x : V // x ∈ interiorVertexCover H W}))
        ((H.comap (Subtype.val : {x : V // x ∈ interiorVertexCover H W} → V)).edgeIdeal k)).homology
        ((interiorVertexCover H W).card - m)) := by
  classical
  let b := indicatorFinsupp W
  let W₀ := interiorVertexCover H W
  let V₀ := {x : V // x ∈ W₀}
  let H₀ := H.comap (Subtype.val : V₀ → V)
  let b₀ := indicatorFinsupp (Finset.univ : Finset V₀)
  have hcard₀ : Fintype.card V₀ = W₀.card := Fintype.card_coe W₀
  have hX_finrank : ∀ p (hp : p ≤ W₀.card),
      Module.finrank k ((invalidKoszulStrand b (H.coverIdeal k)).X p) =
        Module.finrank k ((multidegKoszulStrand b₀ (H₀.edgeIdeal k)).X (W₀.card - p)) := by
    intro p hp
    rw [invalidKoszulStrand_X, multidegKoszulStrand_X]
    exact (LinearEquiv.piCongrLeft' k (fun _ ↦ k) (invalidCoverEquivValidEdge hW hp)).finrank_eq
  have hrange_eq : ∀ p (hp : p + 1 ≤ W₀.card),
      Module.finrank k
          (LinearMap.range ((invalidKoszulStrand b (H.coverIdeal k)).d (p + 1) p).hom) =
        Module.finrank k (LinearMap.range ((multidegKoszulStrand b₀ (H₀.edgeIdeal k)).d
          ((W₀.card - (p + 1)) + 1) (W₀.card - (p + 1))).hom) := by
    intro p hp
    rw [invalidKoszulStrand_d, multidegKoszulStrand_d]
    change Module.finrank k (LinearMap.range (invalidKoszulD b (H.coverIdeal k) p)) =
      Module.finrank k (LinearMap.range (multidegKoszulD b₀ (H₀.edgeIdeal k) (W₀.card - (p + 1))))
    have hsub_eq : W₀.card - p = (W₀.card - (p + 1)) + 1 := by omega
    let e₁ := invalidCoverEquivValidEdge (k := k) hW hp
    let e₀ := invalidCoverEquivValidEdge (k := k) hW (Nat.le_of_succ_le hp)
    let Φ₁ : (InvalidKoszulSubset b (H.coverIdeal k) (p + 1) → k) ≃ₗ[k]
        (ValidKoszulSubset b₀ (H₀.edgeIdeal k) (W₀.card - (p + 1)) → k) :=
      { toFun := fun f r ↦ orientSign (k := k) r.1.val * f (e₁.symm r)
        invFun := fun g s ↦ orientSign (k := k) (e₁ s).1.val * g (e₁ s)
        left_inv := fun f ↦ funext fun s ↦ by
          simp only [Equiv.symm_apply_apply, ← mul_assoc, orientSign_sq, one_mul]
        right_inv := fun g ↦ funext fun r ↦ by
          simp only [Equiv.apply_symm_apply, ← mul_assoc, orientSign_sq, one_mul]
        map_add' := fun f₁ f₂ ↦ funext fun r ↦ by simp [mul_add]
        map_smul' := fun c f ↦ funext fun r ↦ by simp; ring }
    let Φ₀ : (InvalidKoszulSubset b (H.coverIdeal k) p → k) ≃ₗ[k]
        (ValidKoszulSubset b₀ (H₀.edgeIdeal k) (W₀.card - p) → k) :=
      { toFun := fun f r ↦ orientSign (k := k) r.1.val * f (e₀.symm r)
        invFun := fun g s ↦ orientSign (k := k) (e₀ s).1.val * g (e₀ s)
        left_inv := fun f ↦ funext fun s ↦ by
          simp only [Equiv.symm_apply_apply, ← mul_assoc, orientSign_sq, one_mul]
        right_inv := fun g ↦ funext fun r ↦ by
          simp only [Equiv.apply_symm_apply, ← mul_assoc, orientSign_sq, one_mul]
        map_add' := fun f₁ f₂ ↦ funext fun r ↦ by simp [mul_add]
        map_smul' := fun c f ↦ funext fun r ↦ by simp; ring }
    let castIdx : ValidKoszulSubset b₀ (H₀.edgeIdeal k) ((W₀.card - (p + 1)) + 1) →
        ValidKoszulSubset b₀ (H₀.edgeIdeal k) (W₀.card - p) :=
      fun r ↦ ⟨Set.powersetCard.ofCard
        ((Set.powersetCard.card_eq r.1).trans hsub_eq.symm),
        by simpa only [Set.powersetCard.ofCard] using r.2⟩
    let castEquiv : (ValidKoszulSubset b₀ (H₀.edgeIdeal k) (W₀.card - p) → k) ≃ₗ[k]
        (ValidKoszulSubset b₀ (H₀.edgeIdeal k) ((W₀.card - (p + 1)) + 1) → k) :=
      { toFun := fun f r ↦ f (castIdx r)
        invFun := fun g r ↦ g ⟨Set.powersetCard.ofCard
          ((Set.powersetCard.card_eq r.1).trans hsub_eq),
          by simpa only [Set.powersetCard.ofCard] using r.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    let Ψ₀ : (InvalidKoszulSubset b (H.coverIdeal k) p → k) ≃ₗ[k]
        Module.Dual k (ValidKoszulSubset b₀ (H₀.edgeIdeal k) ((W₀.card - (p + 1)) + 1) → k) :=
      (Φ₀.trans castEquiv).trans piDualEquiv
    let Ψ₁ : (InvalidKoszulSubset b (H.coverIdeal k) (p + 1) → k) ≃ₗ[k]
        Module.Dual k (ValidKoszulSubset b₀ (H₀.edgeIdeal k) (W₀.card - (p + 1)) → k) :=
      Φ₁.trans piDualEquiv
    have hcomm : Ψ₀.toLinearMap.comp (invalidKoszulD b (H.coverIdeal k) p) =
        (LinearMap.dualMap
          (multidegKoszulD b₀ (H₀.edgeIdeal k) (W₀.card - (p + 1)))).comp Ψ₁.toLinearMap := by
      apply LinearMap.ext; intro c
      apply LinearMap.ext; intro g
      have hcast_apply : ∀ (f : ValidKoszulSubset b₀ (H₀.edgeIdeal k) (W₀.card - p) → k)
          (r : ValidKoszulSubset b₀ (H₀.edgeIdeal k) ((W₀.card - (p + 1)) + 1)),
          castEquiv f r = f (castIdx r) := fun _ _ ↦ rfl
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, Ψ₀, Ψ₁, Φ₀, Φ₁, piDualEquiv,
        LinearEquiv.trans_apply, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
        LinearMap.dualMap_apply, invalidKoszulD_apply, multidegKoszulD_apply, hcast_apply]
      simp_rw [Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      have heq_idx : ∑ x : ValidKoszulSubset b₀ (H₀.edgeIdeal k) ((W₀.card - (p + 1)) + 1),
          ∑ y : InvalidKoszulSubset b (H.coverIdeal k) (p + 1),
            orientSign (k := k) (castIdx x).1.val *
              (koszulSign (k := k) p y.1 (e₀.symm (castIdx x)).1 * c y) * g x =
          ∑ y : InvalidKoszulSubset b (H.coverIdeal k) (p + 1),
            ∑ x : ValidKoszulSubset b₀ (H₀.edgeIdeal k) ((W₀.card - (p + 1)) + 1),
              (orientSign (k := k) (e₁ y).1.val * c y) *
                (koszulSign (k := k) (W₀.card - (p + 1)) x.1 (e₁ y).1 * g x) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun x _ ↦ ?_
        let t_inv : InvalidKoszulSubset b (H.coverIdeal k) p := e₀.symm (castIdx x)
        let s₀_sub : Finset {x : V // x ∈ W₀} := y.1.val.subtype (· ∈ W₀)
        have hyW : y.1.val ⊆ W :=
          Finset.coe_subset.mp (y.2.1.trans (by rw [support_indicatorFinsupp]))
        have hy_pair := (isVertexCover_sdiff_iff hW hyW).mp (by
            have hm := y.2.2
            rw [indicatorFinsupp_tsub_eq hyW,
              mem_monomialUpperSet_coverIdeal_iff, support_indicatorFinsupp] at hm
            exact hm)
        have hs₀_card : s₀_sub.card = p + 1 := by
          rw [Finset.card_subtype,
            Finset.filter_true_of_mem (fun w hw ↦ hy_pair.1 hw), Set.powersetCard.card_eq y.1]
        let s₀_pc : Set.powersetCard {x : V // x ∈ W₀} (p + 1) := Set.powersetCard.ofCard hs₀_card
        let t₀_sub : Finset {x : V // x ∈ W₀} := t_inv.1.val.subtype (· ∈ W₀)
        have htW : t_inv.1.val ⊆ W :=
          Finset.coe_subset.mp (t_inv.2.1.trans (by rw [support_indicatorFinsupp]))
        have ht_pair := (isVertexCover_sdiff_iff hW htW).mp (by
            have hm := t_inv.2.2
            rw [indicatorFinsupp_tsub_eq htW,
              mem_monomialUpperSet_coverIdeal_iff, support_indicatorFinsupp] at hm
            exact hm)
        have ht₀_card : t₀_sub.card = p := by
          rw [Finset.card_subtype,
            Finset.filter_true_of_mem (fun w hw ↦ ht_pair.1 hw), Set.powersetCard.card_eq t_inv.1]
        let t₀_pc : Set.powersetCard {x : V // x ∈ W₀} p := Set.powersetCard.ofCard ht₀_card
        have hsign_eq : koszulSign (k := k) p y.1 t_inv.1 = koszulSign (k := k) p s₀_pc t₀_pc := by
          rw [koszulSign_def, koszulSign_def]
          refine (Finset.sum_bij (fun (v : {x : V // x ∈ W₀}) (_ : v ∈ s₀_pc.val) ↦ (v.1 : V))
            (fun v hv ↦ Finset.mem_subtype.mp hv)
            (fun _ _ _ _ h ↦ Subtype.ext h)
            (fun w hw ↦ ⟨⟨w, hy_pair.1 hw⟩, Finset.mem_subtype.mpr hw, rfl⟩)
            fun v hv ↦ ?_).symm
          have hset_iff : t_inv.1.val = y.1.val.erase v.1 ↔ t₀_pc.val = s₀_pc.val.erase v := by
            change t_inv.1.val = y.1.val.erase v.1 ↔ t₀_sub = s₀_sub.erase v
            constructor
            · intro heq
              ext ⟨z, hz⟩
              simp only [t₀_sub, s₀_sub, Finset.mem_subtype, Finset.mem_erase]
              rw [heq, Finset.mem_erase]
              simp [Subtype.ext_iff]
            · intro heq
              ext z
              constructor
              · intro hzt
                have hz₀ := ht_pair.1 hzt
                have hmem : (⟨z, hz₀⟩ : {x : V // x ∈ W₀}) ∈ s₀_sub.erase v :=
                  heq ▸ Finset.mem_subtype.mpr hzt
                rw [Finset.mem_erase, Finset.mem_subtype] at hmem
                exact Finset.mem_erase.mpr ⟨fun h ↦ hmem.1 (Subtype.ext h), hmem.2⟩
              · intro hzy
                rcases Finset.mem_erase.mp hzy with ⟨hzv, hzy'⟩
                have hz₀ := hy_pair.1 hzy'
                have hmem : (⟨z, hz₀⟩ : {x : V // x ∈ W₀}) ∈ t₀_sub := by
                  rw [heq, Finset.mem_erase]
                  exact ⟨fun h ↦ hzv (congrArg Subtype.val h), Finset.mem_subtype.mpr hzy'⟩
                exact Finset.mem_subtype.mp hmem
          by_cases hteq : t_inv.1.val = y.1.val.erase v.1
          · split_ifs with h1
            · have herase_eq : (Finset.univ.filter (fun j : V ↦ j < v.1) ∩ y.1.val).card =
                  (Finset.univ.filter (fun j : {x : V // x ∈ W₀} ↦ j < v) ∩ s₀_sub).card := by
                refine Finset.card_bij
                  (fun (j : V) (hj : j ∈ Finset.univ.filter (fun j ↦ j < v.1) ∩ y.1.val) ↦
                    (⟨j, hy_pair.1 (Finset.mem_inter.mp hj).2⟩ : {x : V // x ∈ W₀})) ?_ ?_ ?_
                · intro j hj
                  rcases Finset.mem_inter.mp hj with ⟨hj1, hj2⟩
                  exact Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr
                    ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj1).2⟩, Finset.mem_subtype.mpr hj2⟩
                · intro _ _ _ _ h; exact congrArg Subtype.val h
                · intro ⟨j, hj₀⟩ hj
                  rcases Finset.mem_inter.mp hj with ⟨hj1, hj2⟩
                  exact ⟨j, Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr
                    ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj1).2⟩,
                    Finset.mem_subtype.mp hj2⟩, rfl⟩
              have hf1 : y.1.val.filter (fun j ↦ j < v.1) =
                  Finset.univ.filter (fun j : V ↦ j < v.1) ∩ y.1.val := by
                ext j; simp [and_comm]
              have hf2 : s₀_pc.val.filter (fun j : {x : V // x ∈ W₀} ↦ j < v) =
                  Finset.univ.filter (fun j : {x : V // x ∈ W₀} ↦ j < v) ∩ s₀_sub := by
                change s₀_sub.filter (fun j : {x : V // x ∈ W₀} ↦ j < v) = _
                ext j; simp [and_comm]
              rw [ExteriorAlgebra.basisEraseSign_eq_neg_one_pow_card_filter_lt,
                ExteriorAlgebra.basisEraseSign_eq_neg_one_pow_card_filter_lt,
                hf1, hf2, herase_eq]
            · exact absurd (hset_iff.mp hteq) (fun h ↦ h1 (by convert h))
          · split_ifs with h1
            · exact absurd (hset_iff.mpr (by convert h1)) hteq
            · rfl
        have hs₁_card : (Finset.univ \ s₀_pc.val).card =
            Fintype.card {x : V // x ∈ W₀} - (p + 1) := by
          rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_coe,
            Set.powersetCard.card_eq s₀_pc]
        let s₁_pc : Set.powersetCard {x : V // x ∈ W₀} (Fintype.card {x : V // x ∈ W₀} - (p + 1)) :=
          Set.powersetCard.ofCard hs₁_card
        have hs'_val : s₁_pc.val = @SDiff.sdiff (Finset {x : V // x ∈ W₀}) _
            Finset.univ s₀_pc.val := by
          ext z
          simp [s₁_pc, Set.powersetCard.ofCard]
        have ht'_val : (castIdx x).1.val = @SDiff.sdiff (Finset {x : V // x ∈ W₀}) _
            Finset.univ t₀_pc.val := by
          ext z
          have hmem : z ∈ (castIdx x).1.val ↔ z ∈ (e₀ t_inv).1.val := by
            rw [e₀.apply_symm_apply]
          rw [hmem]
          change z ∈ Finset.univ \ (t_inv.1.val.subtype (· ∈ interiorVertexCover H W)) ↔
            z ∈ Finset.univ \ t₀_pc.val
          simp [t₀_pc, t₀_sub, W₀, Set.powersetCard.ofCard]
        let t₁_pc : Set.powersetCard {x : V // x ∈ W₀} (Fintype.card {x : V // x ∈ W₀} - p) :=
          Set.powersetCard.ofCard
            ((Set.powersetCard.card_eq (castIdx x).1).trans (by rw [hcard₀]))
        have ht₁_val : t₁_pc.val = (castIdx x).1.val := by
          ext z; simp [t₁_pc, Set.powersetCard.ofCard]
        have hs₁_val : s₁_pc.val = (e₁ y).1.val := by
          ext z
          change z ∈ s₁_pc.val ↔ z ∈ Finset.univ \ (y.1.val.subtype (· ∈ interiorVertexCover H W))
          simp [s₁_pc, s₀_pc, s₀_sub, W₀, Set.powersetCard.ofCard]
        have hcomp_sign := orientSign_koszulSign_compl (V₀ := {x : V // x ∈ W₀}) (k := k)
          p s₀_pc t₀_pc s₁_pc t₁_pc
          (by convert hs'_val) (by convert ht₁_val.trans ht'_val) (by rw [hcard₀]; exact hsub_eq)
        have hkoszul_r : koszulSign (V := V₀) (k := k) (Fintype.card V₀ - (p + 1))
            (Set.powersetCard.ofCard ((Set.powersetCard.card_eq t₁_pc).trans
              (by rw [hcard₀]; exact hsub_eq))) s₁_pc =
            koszulSign (V := V₀) (k := k) (W₀.card - (p + 1)) x.1 (e₁ y).1 := by
          rw [koszulSign_def, koszulSign_def]
          simp only [Set.powersetCard.ofCard]
          have htop_val : t₁_pc.val = x.1.val := by
            ext z; simp [ht₁_val, castIdx, Set.powersetCard.ofCard]
          simp only [htop_val, hs₁_val]
          refine Finset.sum_congr rfl fun v _ ↦ ?_
          split_ifs <;> rfl
        have hor1 : orientSign (k := k) (castIdx x).1.val = orientSign (k := k) t₁_pc.val :=
          congrArg _ ht₁_val.symm
        have hor2 : orientSign (k := k) s₁_pc.val = orientSign (k := k) (e₁ y).1.val :=
          congrArg _ hs₁_val
        calc
          orientSign (k := k) (castIdx x).1.val *
              (koszulSign (k := k) p y.1 (e₀.symm (castIdx x)).1 * c y) * g x =
            (orientSign (k := k) t₁_pc.val * koszulSign (k := k) p s₀_pc t₀_pc) *
              (c y * g x) := by
              rw [hor1, hsign_eq]; ring
          _ = (koszulSign (V := V₀) (k := k) (Fintype.card V₀ - (p + 1))
                (Set.powersetCard.ofCard ((Set.powersetCard.card_eq t₁_pc).trans
                  (by rw [hcard₀]; exact hsub_eq))) s₁_pc *
                orientSign (k := k) s₁_pc.val) * (c y * g x) := by
              rw [hcomp_sign]
          _ = (orientSign (k := k) (e₁ y).1.val * c y) *
                (koszulSign (k := k) (W₀.card - (p + 1)) x.1 (e₁ y).1 * g x) := by
              rw [hkoszul_r, hor2]; ring
      have heq_idx2 :
          (∑ x : ValidKoszulSubset b₀ (H₀.edgeIdeal k) ((W₀.card - (p + 1)) + 1),
            ∑ y : InvalidKoszulSubset b (H.coverIdeal k) (p + 1),
              (orientSign (k := k) (e₁ y).1.val * c y) *
                (koszulSign (k := k) (W₀.card - (p + 1)) x.1 (e₁ y).1 * g x)) =
          ∑ x : ValidKoszulSubset b₀ (H₀.edgeIdeal k) ((W₀.card - (p + 1)) + 1),
            ∑ r : ValidKoszulSubset b₀ (H₀.edgeIdeal k) (W₀.card - (p + 1)),
              (orientSign (k := k) r.1.val * c (e₁.symm r)) *
                (koszulSign (k := k) (W₀.card - (p + 1)) x.1 r.1 * g x) := by
        generalize e₁ = e₁'
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        have hterm_eq : ∀ y : InvalidKoszulSubset b (H.coverIdeal k) (p + 1),
            (orientSign (k := k) (e₁' y).1.val * c y) *
              (koszulSign (k := k) (W₀.card - (p + 1)) x.1 (e₁' y).1 * g x) =
            (orientSign (k := k) (e₁' y).1.val * c (e₁'.symm (e₁' y))) *
              (koszulSign (k := k) (W₀.card - (p + 1)) x.1 (e₁' y).1 * g x) := fun y ↦ by
          rw [Equiv.symm_apply_apply]
        simp_rw [hterm_eq]
        exact e₁'.sum_comp (fun r : ValidKoszulSubset b₀ (H₀.edgeIdeal k) (W₀.card - (p + 1)) ↦
          (orientSign (k := k) r.1.val * c (e₁'.symm r)) *
            (koszulSign (k := k) (W₀.card - (p + 1)) x.1 r.1 * g x))
      exact Finset.sum_comm.trans
        (heq_idx.trans (Finset.sum_comm.trans (heq_idx2.trans Finset.sum_comm)))
    have hr1 : LinearMap.range (Ψ₀.toLinearMap.comp (invalidKoszulD b (H.coverIdeal k) p)) =
        (LinearMap.range (invalidKoszulD b (H.coverIdeal k) p)).map Ψ₀.toLinearMap :=
      LinearMap.range_comp _ _
    have hr2 : LinearMap.range
        ((LinearMap.dualMap
          (multidegKoszulD b₀ (H₀.edgeIdeal k) (W₀.card - (p + 1)))).comp Ψ₁.toLinearMap) =
        LinearMap.range
          (LinearMap.dualMap
            (multidegKoszulD b₀ (H₀.edgeIdeal k) (W₀.card - (p + 1)))) := by
      ext y
      simp only [LinearMap.mem_range, LinearMap.comp_apply, LinearEquiv.coe_coe]
      exact ⟨fun ⟨z, hz⟩ ↦ ⟨Ψ₁ z, hz⟩, fun ⟨w, hw⟩ ↦ ⟨Ψ₁.symm w, by simp [hw]⟩⟩
    have hfin1 : Module.finrank k
        ((LinearMap.range (invalidKoszulD b (H.coverIdeal k) p)).map Ψ₀.toLinearMap) =
        Module.finrank k (LinearMap.range (invalidKoszulD b (H.coverIdeal k) p)) :=
      LinearEquiv.finrank_map_eq Ψ₀ _
    rw [← hfin1, ← hr1, hcomm, hr2, LinearMap.finrank_range_dualMap_eq_finrank_range]
  have : ∀ p, Module.Finite k ((invalidKoszulStrand b (H.coverIdeal k)).X p) := fun p ↦ by
    rw [invalidKoszulStrand_X]; infer_instance
  have : ∀ p, Module.Finite k ((multidegKoszulStrand b₀ (H₀.edgeIdeal k)).X p) := fun p ↦ by
    rw [multidegKoszulStrand_X]; infer_instance
  have hm_le : m ≤ W₀.card := hm
  refine finrank_chainHomology_eq_dual
    (invalidKoszulStrand b (H.coverIdeal k)) (multidegKoszulStrand b₀ (H₀.edgeIdeal k))
    m (W₀.card - m) (hX_finrank m hm) ?_ ?_
  · cases m with
    | zero =>
        rw [chainOutRank_zero, Nat.sub_zero]
        have hemp : IsEmpty (ValidKoszulSubset b₀ (H₀.edgeIdeal k) (W₀.card + 1)) :=
          ⟨fun r ↦ by
            have hle := Finset.card_le_univ r.1.val
            have hcard : r.1.val.card = W₀.card + 1 := Set.powersetCard.card_eq r.1
            omega⟩
        have hsub_r : Subsingleton (LinearMap.range
            ((multidegKoszulStrand b₀ (H₀.edgeIdeal k)).d (W₀.card + 1) W₀.card).hom) := by
          rw [multidegKoszulStrand_d]
          refine ⟨fun ⟨_, x, rfl⟩ ⟨_, y, rfl⟩ ↦ Subtype.ext ?_⟩
          have hx0 : x = 0 := funext fun a ↦ isEmptyElim a
          have hy0 : y = 0 := funext fun a ↦ isEmptyElim a
          subst hx0 hy0; rfl
        exact (Submodule.finrank_eq_zero.mpr Submodule.eq_bot_of_subsingleton).symm
    | succ p =>
        rw [chainOutRank_succ]
        exact hrange_eq p hm
  · by_cases hlt : m < W₀.card
    · have hsub_eq : W₀.card - m = (W₀.card - (m + 1)) + 1 := by omega
      rw [hsub_eq, chainOutRank_succ]
      exact hrange_eq m (Nat.succ_le_of_lt hlt)
    · have hm_eq : m = W₀.card := by omega
      subst hm_eq
      rw [Nat.sub_self, chainOutRank_zero]
      have hemp : IsEmpty (InvalidKoszulSubset b (H.coverIdeal k) (W₀.card + 1)) :=
        ⟨fun s ↦ by
          have hsW : s.1.val ⊆ W :=
            Finset.coe_subset.mp (s.2.1.trans (by rw [support_indicatorFinsupp]))
          have hcov_sdiff : H.IsVertexCover ((W \ s.1.val : Finset V) : Set V) := by
            have hm := s.2.2
            rw [indicatorFinsupp_tsub_eq hsW, mem_monomialUpperSet_coverIdeal_iff,
              support_indicatorFinsupp] at hm
            exact hm
          have hs₀ := ((isVertexCover_sdiff_iff hW hsW).mp hcov_sdiff).1
          have hle : s.1.val.card ≤ W₀.card := Finset.card_le_card hs₀
          have hcard : s.1.val.card = W₀.card + 1 := Set.powersetCard.card_eq s.1
          omega⟩
      have hsub_r : Subsingleton (LinearMap.range
          ((invalidKoszulStrand b (H.coverIdeal k)).d (W₀.card + 1) W₀.card).hom) := by
        rw [invalidKoszulStrand_d]
        refine ⟨fun ⟨_, x, rfl⟩ ⟨_, y, rfl⟩ ↦ Subtype.ext ?_⟩
        have hx0 : x = 0 := funext fun a ↦ isEmptyElim a
        have hy0 : y = 0 := funext fun a ↦ isEmptyElim a
        subst hx0 hy0; rfl
      exact Submodule.finrank_eq_zero.mpr Submodule.eq_bot_of_subsingleton

/-- For a nonempty vertex cover `W` of `H`, if `(multidegKoszulStrand (indicatorFinsupp W)
(H.coverIdeal k)).homology q` is nontrivial, then `1 ≤ q ≤ (interiorVertexCover H W).card + 1`. -/
theorem one_le_and_le_succ_of_nontrivial_coverIdeal_indicator_homology
    {V k : Type u} [Field k] [Fintype V] [LinearOrder V]
    {H : SimpleGraph V} {W : Finset V} (hW_ne : W.Nonempty) (hW : H.IsVertexCover (W : Set V))
    {q : ℕ}
    (hnt : Nontrivial ((multidegKoszulStrand (indicatorFinsupp W) (H.coverIdeal k)).homology q)) :
    1 ≤ q ∧ q ≤ (interiorVertexCover H W).card + 1 := by
  classical
  let b := indicatorFinsupp W
  cases q with
  | zero =>
      exfalso
      have hemp : IsEmpty (ValidKoszulSubset b (H.coverIdeal k) 0) :=
        ⟨fun s ↦ by
          have hs0 : s.1.val = ∅ := Finset.card_eq_zero.mp (Set.powersetCard.card_eq s.1)
          apply s.2.2
          rw [hs0, indicatorFinsupp_empty, tsub_zero, mem_monomialUpperSet_coverIdeal_iff,
            support_indicatorFinsupp]
          exact hW⟩
      have : Subsingleton ((multidegKoszulStrand b (H.coverIdeal k)).X 0) := by
        rw [multidegKoszulStrand_X]
        infer_instance
      have : Subsingleton ((multidegKoszulStrand b (H.coverIdeal k)).homology 0) :=
        (chainHomologyZeroEquiv (multidegKoszulStrand b (H.coverIdeal k))).subsingleton
      exact @false_of_nontrivial_of_subsingleton _ ‹Nontrivial _› ‹Subsingleton _›
  | succ m =>
      refine ⟨Nat.succ_pos m, ?_⟩
      by_contra hgt
      have hgt' : (interiorVertexCover H W).card < m := by omega
      have hemp : IsEmpty (InvalidKoszulSubset b (H.coverIdeal k) m) :=
        ⟨fun s ↦ by
          have hsW : s.1.val ⊆ W :=
            Finset.coe_subset.mp (s.2.1.trans (by rw [support_indicatorFinsupp]))
          have hcov_sdiff : H.IsVertexCover ((W \ s.1.val : Finset V) : Set V) := by
            have hm := s.2.2
            rw [indicatorFinsupp_tsub_eq hsW, mem_monomialUpperSet_coverIdeal_iff,
              support_indicatorFinsupp] at hm
            exact hm
          have hs₀ := ((isVertexCover_sdiff_iff hW hsW).mp hcov_sdiff).1
          have hle := Finset.card_le_card hs₀
          have hcard : s.1.val.card = m := Set.powersetCard.card_eq s.1
          omega⟩
      have : Subsingleton ((invalidKoszulStrand b (H.coverIdeal k)).X m) := by
        rw [invalidKoszulStrand_X]
        infer_instance
      have : Subsingleton ((invalidKoszulStrand b (H.coverIdeal k)).homology m) := by
        cases m with
        | zero =>
            exact (chainHomologyZeroEquiv (invalidKoszulStrand b (H.coverIdeal k))).subsingleton
        | succ p =>
            exact (chainHomologySuccEquiv (invalidKoszulStrand b (H.coverIdeal k)) p).subsingleton
      have : Subsingleton ((multidegKoszulStrand b (H.coverIdeal k)).homology (m + 1)) :=
        (validHomologySuccEquivInvalidHomology hW_ne (H.coverIdeal k) m).subsingleton
      exact @false_of_nontrivial_of_subsingleton _ ‹Nontrivial _› ‹Subsingleton _›

/-- **Boolean-cube complement duality**: for a nonempty vertex cover `W` of `H` and
`1 ≤ q ≤ (interiorVertexCover H W).card + 1`, the multidegree-`W` Koszul homology of
`S / H.coverIdeal k` in degree `q` is nontrivial if and only if the multidegree-`W₀` Koszul
homology of `S₀ / H₀.edgeIdeal k` in degree `W₀.card + 1 - q` is nontrivial. -/
theorem nontrivial_coverIdeal_indicator_homology_iff
    {V k : Type u} [Field k] [Fintype V] [LinearOrder V]
    {H : SimpleGraph V} {W : Finset V} (hW_ne : W.Nonempty) (hW : H.IsVertexCover (W : Set V))
    {q : ℕ} (hq1 : 1 ≤ q) (hq2 : q ≤ (interiorVertexCover H W).card + 1) :
    Nontrivial ((multidegKoszulStrand (indicatorFinsupp W) (H.coverIdeal k)).homology q) ↔
      Nontrivial ((multidegKoszulStrand
        (indicatorFinsupp (Finset.univ : Finset {x : V // x ∈ interiorVertexCover H W}))
        ((H.comap (Subtype.val : {x : V // x ∈ interiorVertexCover H W} → V)).edgeIdeal k)).homology
        ((interiorVertexCover H W).card + 1 - q)) := by
  classical
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : q ≠ 0)
  have hm : m ≤ (interiorVertexCover H W).card := by omega
  have hsub_eq : (interiorVertexCover H W).card + 1 - (m + 1) =
      (interiorVertexCover H W).card - m := by omega
  rw [hsub_eq]
  have hfin_eq : Module.finrank k
      ((multidegKoszulStrand (indicatorFinsupp W) (H.coverIdeal k)).homology (m + 1)) =
      Module.finrank k ((multidegKoszulStrand
        (indicatorFinsupp (Finset.univ : Finset {x : V // x ∈ interiorVertexCover H W}))
        ((H.comap (Subtype.val : {x : V // x ∈ interiorVertexCover H W} → V)).edgeIdeal k)).homology
        ((interiorVertexCover H W).card - m)) :=
    ((validHomologySuccEquivInvalidHomology hW_ne (H.coverIdeal k) m).finrank_eq).trans
      (finrank_invalidKoszulStrand_homology_eq hW hm)
  have : ∀ p, Module.Finite k
      ((invalidKoszulStrand (indicatorFinsupp W) (H.coverIdeal k)).X p) := fun p ↦ by
    rw [invalidKoszulStrand_X]; infer_instance
  have : Module.Finite k
      ((multidegKoszulStrand (indicatorFinsupp W) (H.coverIdeal k)).homology (m + 1)) := by
    cases m with
    | zero =>
        have h0 := (validHomologySuccEquivInvalidHomology hW_ne (H.coverIdeal k) 0).trans
          (chainHomologyZeroEquiv (invalidKoszulStrand (indicatorFinsupp W) (H.coverIdeal k)))
        exact Module.Finite.equiv h0.symm
    | succ p =>
        have hp := (validHomologySuccEquivInvalidHomology hW_ne (H.coverIdeal k) (p + 1)).trans
          (chainHomologySuccEquiv (invalidKoszulStrand (indicatorFinsupp W) (H.coverIdeal k)) p)
        exact Module.Finite.equiv hp.symm
  let C_edg := multidegKoszulStrand
    (indicatorFinsupp (Finset.univ : Finset {x : V // x ∈ interiorVertexCover H W}))
    ((H.comap (Subtype.val : {x : V // x ∈ interiorVertexCover H W} → V)).edgeIdeal k)
  have : ∀ p, Module.Finite k (C_edg.X p) := fun p ↦ by
    rw [multidegKoszulStrand_X]; infer_instance
  have : Module.Finite k (C_edg.homology ((interiorVertexCover H W).card - m)) := by
    cases hdeg : (interiorVertexCover H W).card - m with
    | zero => exact Module.Finite.equiv (chainHomologyZeroEquiv C_edg).symm
    | succ p => exact Module.Finite.equiv (chainHomologySuccEquiv C_edg p).symm
  change Nontrivial _ ↔ Nontrivial (C_edg.homology ((interiorVertexCover H W).card - m))
  rw [← Module.finrank_pos_iff_of_free (R := k), ← Module.finrank_pos_iff_of_free (R := k), hfin_eq]

end OrientationSignDuality


end Papers.arxiv_2607_04231

end
