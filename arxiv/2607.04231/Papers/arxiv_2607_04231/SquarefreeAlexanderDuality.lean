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
public import Papers.arxiv_2607_04231.ForestRegularity
public import Papers.arxiv_2607_04231.MultidegreeKoszul

import PaperLib.RingTheory.GradedResolution.HomogeneousDepth
import PaperLib.RingTheory.GradedResolution.MonomialDepth
import PaperLib.RingTheory.MvPolynomial.MonomialIdeal

/-!
# Cone-Point Exactness and Squarefree Koszul Strand Vanishing

This module establishes cone-point vanishing for multigraded Koszul strands of monomial ideals
and deduces Koszul homology vanishing at non-squarefree multidegrees and non-vertex-cover
indicator multidegrees for graph cover and edge ideals, proved in Lean with standard Lean axioms.

## Main declarations

- **Cone-point exactness**: `multidegKoszulStrand_homology_subsingleton_of_cone`,
  `multidegKoszulStrand_bot_homology_subsingleton`.
- **Squarefree vanishing and cover ideal properties**:
  `isSquarefreeMonomialIdeal_coverIdeal`, `isMonomialIdeal_coverIdeal`,
  `isHomogeneous_coverIdeal`,
  `multidegKoszulStrand_coverIdeal_homology_subsingleton_of_not_squarefree`,
  `multidegKoszulStrand_edgeIdeal_homology_subsingleton_of_not_squarefree`,
  `multidegKoszulStrand_coverIdeal_indicator_homology_subsingleton_of_not_isVertexCover`.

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

/-! ### 1. Koszul sign identities and cone-point exactness -/

section ConeExactness

universe u

variable {V k : Type u} [Field k] [Fintype V] [LinearOrder V]

omit [Fintype V] in
lemma koszulSign_of_eq_erase (q : ℕ) {s : Set.powersetCard V (q + 1)}
    {t : Set.powersetCard V q} {v : V} (hv : v ∈ s.val) (hteq : t.val = s.val.erase v) :
    koszulSign (k := k) q s t = ((ExteriorAlgebra.basisEraseSign v s.val : ℤ) : k) := by
  rw [koszulSign_def]
  rw [Finset.sum_eq_single v]
  · exact ite_eq_left hteq
  · intro w hw hwv
    refine ite_eq_right fun hteq' ↦ hwv ?_
    have hnot : w ∉ s.val.erase w := Finset.notMem_erase w s.val
    rw [← hteq', hteq] at hnot
    by_contra hne
    exact hnot (Finset.mem_erase.mpr ⟨hne, hw⟩)
  · intro hnot; exact absurd hv hnot

omit [Fintype V] in
lemma koszulSign_sq_eq_one (q : ℕ) {s : Set.powersetCard V (q + 1)}
    {t : Set.powersetCard V q} {v : V} (hv : v ∈ s.val) (hteq : t.val = s.val.erase v) :
    koszulSign (k := k) q s t * koszulSign (k := k) q s t = 1 := by
  rw [koszulSign_of_eq_erase q hv hteq]
  have hu := Int.units_eq_one_or (ExteriorAlgebra.basisEraseSign v s.val)
  rcases hu with h | h <;> rw [h] <;> simp

omit [Fintype V] in
lemma koszulSign_diamond [Finite V] (m : ℕ) {v₀ v : V} (hv₀v : v₀ ≠ v)
    {u : Set.powersetCard V m} (hv₀u : v₀ ∉ u.val) (hvu : v ∉ u.val)
    {s : Set.powersetCard V (m + 2)} (hs : s.val = insert v₀ (insert v u.val))
    {r₁ r₂ : Set.powersetCard V (m + 1)}
    (hr₁ : r₁.val = insert v₀ u.val) (hr₂ : r₂.val = insert v u.val) :
    koszulSign (k := k) m r₁ u * koszulSign (k := k) (m + 1) s r₁ +
      koszulSign (k := k) m r₂ u * koszulSign (k := k) (m + 1) s r₂ = 0 := by
  have : Fintype V := Fintype.ofFinite V
  have hcomp := koszulSign_comp_eq_zero (k := k) m s u
  rw [← hcomp]
  have hr₁₂ : r₁ ≠ r₂ := fun h ↦ by
    have heq := congrArg Subtype.val h
    rw [hr₁, hr₂] at heq
    have hv₀_mem : v₀ ∈ insert v u.val := heq ▸ Finset.mem_insert_self v₀ u.val
    rcases Finset.mem_insert.mp hv₀_mem with h1 | h2
    · exact hv₀v h1
    · exact hv₀u h2
  refine (Finset.sum_eq_add
    (f := fun r : Set.powersetCard V (m + 1) ↦
      koszulSign (k := k) m r u * koszulSign (k := k) (m + 1) s r)
    r₁ r₂ hr₁₂ (fun r _ ⟨hne₁, hne₂⟩ ↦ ?_)
    (fun h ↦ absurd (Finset.mem_univ r₁) h)
    (fun h ↦ absurd (Finset.mem_univ r₂) h)).symm
  by_cases h1 : ∃ w₁ ∈ r.val, u.val = r.val.erase w₁
  · obtain ⟨w₁, hw₁, hu_eq⟩ := h1
    by_cases h2 : ∃ w₂ ∈ s.val, r.val = s.val.erase w₂
    · obtain ⟨w₂, _, hr_eq⟩ := h2
      exfalso
      have hw₁_s : w₁ ∈ s.val := by rw [hr_eq] at hw₁; exact Finset.mem_of_mem_erase hw₁
      have hw₁_nu : w₁ ∉ u.val := by rw [hu_eq]; exact Finset.notMem_erase w₁ r.val
      rw [hs] at hw₁_s
      have hr_ins : r.val = insert w₁ u.val := by rw [hu_eq, Finset.insert_erase hw₁]
      rcases Finset.mem_insert.mp hw₁_s with rfl | hw₁_s'
      · exact hne₁ (Subtype.ext (hr_ins.trans hr₁.symm))
      · rcases Finset.mem_insert.mp hw₁_s' with rfl | hw₁_u
        · exact hne₂ (Subtype.ext (hr_ins.trans hr₂.symm))
        · exact hw₁_nu hw₁_u
    · have hzero : koszulSign (k := k) (m + 1) s r = 0 := by
        rw [koszulSign_def]
        exact Finset.sum_eq_zero fun w₂ hw₂ ↦ ite_eq_right fun heq ↦ h2 ⟨w₂, hw₂, heq⟩
      rw [hzero, mul_zero]
  · have hzero : koszulSign (k := k) m r u = 0 := by
      rw [koszulSign_def]
      exact Finset.sum_eq_zero fun w₁ hw₁ ↦ ite_eq_right fun heq ↦ h1 ⟨w₁, hw₁, heq⟩
    rw [hzero, zero_mul]

/-- **Cone-point exactness**: if `v₀ ∈ b.support` satisfies
`b - 1_s ∈ monomialUpperSet I ↔ b - 1_{insert v₀ s} ∈ monomialUpperSet I` for every
`s ⊆ b.support`, then `(multidegKoszulStrand b I).homology q` vanishes for all `q : ℕ`. -/
theorem multidegKoszulStrand_homology_subsingleton_of_cone
    (b : V →₀ ℕ) (I : Ideal (MvPolynomial V k)) {v₀ : V} (hv₀ : v₀ ∈ b.support)
    (hcone : ∀ (s : Finset V), (s : Set V) ⊆ (b.support : Set V) →
      (b - indicatorFinsupp s ∈ MvPolynomial.monomialUpperSet I ↔
        b - indicatorFinsupp (insert v₀ s) ∈ MvPolynomial.monomialUpperSet I)) (q : ℕ) :
    Subsingleton ((multidegKoszulStrand b I).homology q) := by
  classical
  cases q with
  | zero =>
      have hsub_q : Subsingleton ((multidegKoszulStrand b I).X 0 ⧸
          LinearMap.range ((multidegKoszulStrand b I).d 1 0).hom) := by
        rw [Submodule.Quotient.subsingleton_iff, eq_top_iff]
        intro c _
        by_cases hb0 : b ∈ MvPolynomial.monomialUpperSet I
        · have hemp : IsEmpty (ValidKoszulSubset b I 0) := ⟨fun t ↦ by
            have ht0 : t.1.val = ∅ := Finset.card_eq_zero.mp t.1.2
            have hsub0 := t.2.2
            rw [ht0, indicatorFinsupp_empty, tsub_zero] at hsub0
            exact hsub0 hb0⟩
          refine ⟨0, ?_⟩
          rw [map_zero]
          funext t
          exact IsEmpty.elim hemp t
        · have h0_valid : ((∅ : Finset V) : Set V) ⊆ (b.support : Set V) ∧
              b - indicatorFinsupp (∅ : Finset V) ∉ MvPolynomial.monomialUpperSet I := by
            simpa using hb0
          let t₀ : ValidKoszulSubset b I 0 := ⟨⟨∅, Finset.card_empty⟩, h0_valid⟩
          have hs₀_valid : (({v₀} : Finset V) : Set V) ⊆ (b.support : Set V) ∧
              b - indicatorFinsupp ({v₀} : Finset V) ∉ MvPolynomial.monomialUpperSet I := by
            refine ⟨by simpa using hv₀, fun hmem ↦ hb0 ?_⟩
            have hc := (hcone ∅ (by simp)).mpr (by simpa using hmem)
            simpa using hc
          let s₀ : ValidKoszulSubset b I 1 := ⟨⟨{v₀}, Finset.card_singleton v₀⟩, hs₀_valid⟩
          refine ⟨fun s ↦ if s = s₀ then c t₀ else 0, ?_⟩
          funext t
          have ht_eq : t = t₀ := Subtype.ext (Subtype.ext (Finset.card_eq_zero.mp t.1.2))
          subst ht_eq
          change (multidegKoszulD b I 0 (fun s ↦ if s = s₀ then c t₀ else 0)) t₀ = c t₀
          rw [multidegKoszulD_apply]
          rw [Finset.sum_eq_single s₀]
          · rw [ite_eq_left rfl, koszulSign_of_eq_erase 0 (Finset.mem_singleton_self v₀)
              (Finset.erase_singleton v₀).symm]
            have hfilter : {j ∈ ({v₀} : Finset V) | j < v₀} = ∅ :=
              Finset.filter_eq_empty_iff.mpr fun j hj ↦ by simp [Finset.mem_singleton.mp hj]
            simp [s₀, hfilter]
          · intro s _ hs_ne; simp [hs_ne]
          · intro hnot; exact absurd (Finset.mem_univ s₀) hnot
      exact @Equiv.subsingleton _ _
        (chainHomologyZeroEquiv (multidegKoszulStrand b I)).toEquiv hsub_q
  | succ m =>
      have hsub_q : Subsingleton
          (LinearMap.ker ((multidegKoszulStrand b I).d (m + 1) m).hom ⧸
            (LinearMap.range ((multidegKoszulStrand b I).d (m + 2) (m + 1)).hom).comap
              (LinearMap.ker ((multidegKoszulStrand b I).d (m + 1) m).hom).subtype) := by
        rw [Submodule.Quotient.subsingleton_iff, eq_top_iff]
        rintro ⟨c, hc⟩ _
        rw [Submodule.mem_comap, Submodule.coe_subtype]
        have hc0 : multidegKoszulD b I m c = 0 := by
          rw [multidegKoszulStrand_d] at hc
          exact LinearMap.mem_ker.mp hc
        let mkErase (s : ValidKoszulSubset b I (m + 2)) (hv : v₀ ∈ s.1.val) :
            ValidKoszulSubset b I (m + 1) := by
          have hcard : (s.1.val.erase v₀).card = m + 1 := by
            rw [Finset.card_erase_of_mem hv, s.1.2]; omega
          have hsub : ((s.1.val.erase v₀ : Finset V) : Set V) ⊆ (b.support : Set V) :=
            (Finset.coe_subset.mpr (Finset.erase_subset v₀ _)).trans s.2.1
          refine ⟨⟨s.1.val.erase v₀, hcard⟩, ⟨hsub, fun hmem ↦ s.2.2 ?_⟩⟩
          have hins := (hcone _ hsub).mp hmem
          rwa [Finset.insert_erase hv] at hins
        let h : ValidKoszulSubset b I (m + 2) → k := fun s ↦
          if hv : v₀ ∈ s.1.val then
            koszulSign (k := k) (m + 1) s.1 (mkErase s hv).1 * c (mkErase s hv)
          else 0
        refine ⟨h, ?_⟩
        simp only [multidegKoszulStrand_d]
        change multidegKoszulD b I (m + 1) h = c
        funext t
        rw [multidegKoszulD_apply]
        by_cases hvt : v₀ ∈ t.1.val
        · have hu_card : (t.1.val.erase v₀).card = m := by
            rw [Finset.card_erase_of_mem hvt, t.1.2]; omega
          have hu_sub : ((t.1.val.erase v₀ : Finset V) : Set V) ⊆ (b.support : Set V) :=
            (Finset.coe_subset.mpr (Finset.erase_subset v₀ _)).trans t.2.1
          let u : ValidKoszulSubset b I m :=
            ⟨⟨t.1.val.erase v₀, hu_card⟩,
              ⟨hu_sub, fun hmem ↦ t.2.2 (by
                have hins := (hcone _ hu_sub).mp hmem
                rwa [Finset.insert_erase hvt] at hins)⟩⟩
          let P_no : ValidKoszulSubset b I (m + 1) → Prop := fun r ↦ v₀ ∉ r.1.val
          let liftR (r : {r : ValidKoszulSubset b I (m + 1) // P_no r}) :
              ValidKoszulSubset b I (m + 2) := by
            have hcard : (insert v₀ r.1.1.val).card = m + 2 := by
              rw [Finset.card_insert_of_notMem r.2, r.1.1.2]
            have hsub : ((insert v₀ r.1.1.val : Finset V) : Set V) ⊆ (b.support : Set V) := by
              rw [Finset.coe_insert]
              exact Set.insert_subset (Finset.mem_coe.mpr hv₀) r.1.2.1
            refine ⟨⟨insert v₀ r.1.1.val, hcard⟩, ⟨hsub, fun hmem ↦ ?_⟩⟩
            exact r.1.2.2 ((hcone _ r.1.2.1).mpr hmem)
          have hsum_s : (∑ s : ValidKoszulSubset b I (m + 2),
              koszulSign (k := k) (m + 1) s.1 t.1 * h s) =
            ∑ r : {r : ValidKoszulSubset b I (m + 1) // P_no r},
              koszulSign (k := k) (m + 1) (liftR r).1 t.1 *
                (koszulSign (k := k) (m + 1) (liftR r).1 r.1.1 * c r.1) := by
            have hfilt_s : (∑ s : ValidKoszulSubset b I (m + 2),
                koszulSign (k := k) (m + 1) s.1 t.1 * h s) =
              ∑ s ∈ Finset.univ.filter (fun s : ValidKoszulSubset b I (m + 2) ↦
                v₀ ∈ s.1.val), koszulSign (k := k) (m + 1) s.1 t.1 * h s := by
              rw [Finset.sum_filter]
              refine Finset.sum_congr rfl fun s _ ↦ ?_
              split_ifs with hvs
              · rfl
              · dsimp only [h]; rw [dite_eq_right hvs, mul_zero]
            rw [hfilt_s]
            refine (Finset.sum_bij
              (fun r _ ↦ liftR r)
              (fun r _ ↦ Finset.mem_filter.mpr
                ⟨Finset.mem_univ _, Finset.mem_insert_self v₀ _⟩)
              (fun a₁ _ a₂ _ heq ↦ by
                have hval : insert v₀ a₁.1.1.val = insert v₀ a₂.1.1.val :=
                  congrArg (fun x ↦ x.1.val) heq
                have her := congrArg (fun S : Finset V ↦ S.erase v₀) hval
                simp only [Finset.erase_insert a₁.2, Finset.erase_insert a₂.2] at her
                exact Subtype.ext (Subtype.ext (Subtype.ext her)))
              (fun s hs ↦ ?_)
              (fun r _ ↦ ?_)).symm
            · have hvs : v₀ ∈ s.1.val := (Finset.mem_filter.mp hs).2
              refine ⟨⟨mkErase s hvs, Finset.notMem_erase v₀ _⟩, Finset.mem_univ _, ?_⟩
              exact Subtype.ext (Subtype.ext (Finset.insert_erase hvs))
            · have hv₀_in : v₀ ∈ (liftR r).1.val := Finset.mem_insert_self v₀ _
              have her_eq : mkErase (liftR r) hv₀_in = r.1 :=
                Subtype.ext (Subtype.ext (Finset.erase_insert r.2))
              dsimp only [h]
              rw [dite_eq_left hv₀_in, her_eq]
          rw [hsum_s]
          have hsq₁ : koszulSign (k := k) m t.1 u.1 * koszulSign (k := k) m t.1 u.1 = 1 :=
            koszulSign_sq_eq_one (k := k) m (s := t.1) (t := u.1) hvt rfl
          have hterm_r : ∀ r : {r : ValidKoszulSubset b I (m + 1) // P_no r},
              koszulSign (k := k) (m + 1) (liftR r).1 t.1 *
                (koszulSign (k := k) (m + 1) (liftR r).1 r.1.1 * c r.1) =
              -(koszulSign (k := k) m t.1 u.1 * (koszulSign (k := k) m r.1.1 u.1 * c r.1)) := by
            intro r
            by_cases hru : ∃ v ∈ r.1.1.val, u.1.val = r.1.1.val.erase v
            · obtain ⟨v, hvr, hu_eq⟩ := hru
              have hv₀v : v₀ ≠ v := fun heq ↦ r.2 (heq ▸ hvr)
              have hvu : v ∉ u.1.val := by rw [hu_eq]; exact Finset.notMem_erase v _
              have hv₀u : v₀ ∉ u.1.val := Finset.notMem_erase v₀ _
              have hr_ins : r.1.1.val = insert v u.1.val := by rw [hu_eq, Finset.insert_erase hvr]
              have ht_ins : t.1.val = insert v₀ u.1.val := (Finset.insert_erase hvt).symm
              have hs_ins : (liftR r).1.val = insert v₀ (insert v u.1.val) := by
                change insert v₀ r.1.1.val = _; rw [hr_ins]
              have hdiam := koszulSign_diamond (k := k) m hv₀v hv₀u hvu hs_ins ht_ins hr_ins
              have hsq₂ := koszulSign_sq_eq_one (k := k) (m + 1) (s := (liftR r).1) (t := r.1.1)
                (Finset.mem_insert_self v₀ r.1.1.val) (Finset.erase_insert r.2).symm
              have hmul := congrArg (fun x ↦
                koszulSign (k := k) m t.1 u.1 * koszulSign (k := k) (m + 1) (liftR r).1 r.1.1 * x)
                hdiam
              simp only [mul_zero] at hmul
              have h1 : koszulSign (k := k) m t.1 u.1 *
                  koszulSign (k := k) (m + 1) (liftR r).1 r.1.1 *
                  (koszulSign (k := k) m t.1 u.1 * koszulSign (k := k) (m + 1) (liftR r).1 t.1) =
                koszulSign (k := k) (m + 1) (liftR r).1 t.1 *
                  koszulSign (k := k) (m + 1) (liftR r).1 r.1.1 := by
                calc
                  _ = (koszulSign (k := k) m t.1 u.1 * koszulSign (k := k) m t.1 u.1) *
                        (koszulSign (k := k) (m + 1) (liftR r).1 t.1 *
                          koszulSign (k := k) (m + 1) (liftR r).1 r.1.1) := by ring
                  _ = _ := by rw [hsq₁, one_mul]
              have h2 : koszulSign (k := k) m t.1 u.1 *
                  koszulSign (k := k) (m + 1) (liftR r).1 r.1.1 *
                  (koszulSign (k := k) m r.1.1 u.1 *
                    koszulSign (k := k) (m + 1) (liftR r).1 r.1.1) =
                koszulSign (k := k) m t.1 u.1 * koszulSign (k := k) m r.1.1 u.1 := by
                calc
                  _ = (koszulSign (k := k) (m + 1) (liftR r).1 r.1.1 *
                        koszulSign (k := k) (m + 1) (liftR r).1 r.1.1) *
                        (koszulSign (k := k) m t.1 u.1 * koszulSign (k := k) m r.1.1 u.1) := by ring
                  _ = _ := by rw [hsq₂, one_mul]
              rw [mul_add, h1, h2] at hmul
              have hsign_rel : koszulSign (k := k) (m + 1) (liftR r).1 t.1 *
                  koszulSign (k := k) (m + 1) (liftR r).1 r.1.1 =
                -(koszulSign (k := k) m t.1 u.1 * koszulSign (k := k) m r.1.1 u.1) :=
                eq_neg_of_add_eq_zero_left hmul
              calc
                _ = (koszulSign (k := k) (m + 1) (liftR r).1 t.1 *
                      koszulSign (k := k) (m + 1) (liftR r).1 r.1.1) * c r.1 := by ring
                _ = _ := by rw [hsign_rel]; ring
            · have hzero : koszulSign (k := k) m r.1.1 u.1 = 0 := by
                rw [koszulSign_def]
                exact Finset.sum_eq_zero fun v hv ↦ ite_eq_right fun heq ↦ hru ⟨v, hv, heq⟩
              have hzero' : koszulSign (k := k) (m + 1) (liftR r).1 t.1 = 0 := by
                rw [koszulSign_def]
                refine Finset.sum_eq_zero fun v hv ↦ ite_eq_right fun heq ↦ hru ?_
                have hvv₀ : v ≠ v₀ := fun h_eq ↦ by
                  have ht_er : t.1.val = r.1.1.val := by
                    rw [heq]; change (insert v₀ r.1.1.val).erase v = r.1.1.val
                    rw [h_eq]; exact Finset.erase_insert r.2
                  exact r.2 (ht_er ▸ hvt)
                have hvr : v ∈ r.1.1.val :=
                  (Finset.mem_insert.mp hv).resolve_left hvv₀
                refine ⟨v, hvr, ?_⟩
                change t.1.val.erase v₀ = r.1.1.val.erase v
                rw [heq]
                change ((insert v₀ r.1.1.val).erase v).erase v₀ = r.1.1.val.erase v
                rw [Finset.erase_insert_of_ne hvv₀.symm,
                  Finset.erase_insert (fun h ↦ r.2 (Finset.mem_of_mem_erase h))]
              rw [hzero, hzero']; ring
          simp_rw [hterm_r]
          rw [Finset.sum_neg_distrib, ← Finset.mul_sum]
          have hu0 : (∑ r : ValidKoszulSubset b I (m + 1),
              koszulSign (k := k) m r.1 u.1 * c r) = 0 :=
            congrFun hc0 u
          have hpos_sum : (∑ r : ValidKoszulSubset b I (m + 1),
              if v₀ ∈ r.1.val then koszulSign (k := k) m r.1 u.1 * c r else 0) =
              koszulSign (k := k) m t.1 u.1 * c t := by
            rw [Finset.sum_eq_single t]
            · exact ite_eq_left hvt
            · intro r _ hrt
              split_ifs with hvr
              · have hzero : koszulSign (k := k) m r.1 u.1 = 0 := by
                  rw [koszulSign_def]
                  refine Finset.sum_eq_zero fun v hv ↦ ite_eq_right fun heq ↦ hrt ?_
                  have hvv₀ : v = v₀ := by
                    by_contra hne
                    have hmem_u : v₀ ∈ u.1.val := by
                      rw [heq]; exact Finset.mem_erase.mpr ⟨Ne.symm hne, hvr⟩
                    exact Finset.notMem_erase v₀ t.1.val hmem_u
                  subst hvv₀
                  have hval_eq : r.1.val = t.1.val := by
                    calc
                      r.1.val = insert v (r.1.val.erase v) := (Finset.insert_erase hv).symm
                      _ = insert v (t.1.val.erase v) := by rw [← heq]
                      _ = t.1.val := Finset.insert_erase hvt
                  exact Subtype.ext (Subtype.ext hval_eq)
                rw [hzero, zero_mul]
              · rfl
            · intro hnot; exact absurd (Finset.mem_univ t) hnot
          have hsplit := Fintype.sum_subtype_add_sum_subtype (p := P_no)
            (fun r : ValidKoszulSubset b I (m + 1) ↦ koszulSign (k := k) m r.1 u.1 * c r)
          have hcomp_sum : (∑ r : {r : ValidKoszulSubset b I (m + 1) // ¬P_no r},
              koszulSign (k := k) m r.1.1 u.1 * c r.1) =
              koszulSign (k := k) m t.1 u.1 * c t := by
            have hsub_f := Finset.sum_filter (s := Finset.univ)
              (p := fun r : ValidKoszulSubset b I (m + 1) ↦ v₀ ∈ r.1.val)
              (f := fun r : ValidKoszulSubset b I (m + 1) ↦ koszulSign (k := k) m r.1 u.1 * c r)
            rw [hpos_sum] at hsub_f
            rw [← hsub_f]
            refine Finset.sum_bij (fun r _ ↦ r.1)
              (fun r _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, not_not.mp r.2⟩)
              (fun _ _ _ _ h ↦ Subtype.ext h)
              (fun r hr ↦ ⟨⟨r, not_not_intro (Finset.mem_filter.mp hr).2⟩,
                Finset.mem_univ _, rfl⟩)
              (fun _ _ ↦ rfl)
          rw [hcomp_sum] at hsplit
          have hno_sum : (∑ r : {r : ValidKoszulSubset b I (m + 1) // P_no r},
              koszulSign (k := k) m r.1.1 u.1 * c r.1) =
              -(koszulSign (k := k) m t.1 u.1 * c t) := by
            have h1 := congrArg (· - koszulSign (k := k) m t.1 u.1 * c t) (hsplit.trans hu0)
            simpa using h1
          rw [hno_sum]
          calc
            -(koszulSign (k := k) m t.1 u.1 * -(koszulSign (k := k) m t.1 u.1 * c t)) =
              (koszulSign (k := k) m t.1 u.1 * koszulSign (k := k) m t.1 u.1) * c t := by ring
            _ = c t := by rw [hsq₁, one_mul]
        · have hs₀_card : (insert v₀ t.1.val).card = m + 2 := by
            rw [Finset.card_insert_of_notMem hvt, t.1.2]
          have hs₀_sub : ((insert v₀ t.1.val : Finset V) : Set V) ⊆ (b.support : Set V) := by
            rw [Finset.coe_insert]; exact Set.insert_subset (Finset.mem_coe.mpr hv₀) t.2.1
          let s₀ : ValidKoszulSubset b I (m + 2) :=
            ⟨⟨insert v₀ t.1.val, hs₀_card⟩,
              ⟨hs₀_sub, fun hmem ↦ t.2.2 ((hcone _ t.2.1).mpr hmem)⟩⟩
          rw [Finset.sum_eq_single s₀]
          · have hv₀_in : v₀ ∈ s₀.1.val := Finset.mem_insert_self v₀ _
            have her_eq : mkErase s₀ hv₀_in = t :=
              Subtype.ext (Subtype.ext (Finset.erase_insert hvt))
            dsimp only [h]
            rw [dite_eq_left hv₀_in, her_eq, ← mul_assoc,
              koszulSign_sq_eq_one (k := k) (m + 1) hv₀_in (Finset.erase_insert hvt).symm, one_mul]
          · intro s _ hs_ne
            by_cases hvs : v₀ ∈ s.1.val
            · have hzero : koszulSign (k := k) (m + 1) s.1 t.1 = 0 := by
                rw [koszulSign_def]
                refine Finset.sum_eq_zero fun v hv ↦ ite_eq_right fun heq ↦ hs_ne ?_
                have hvv₀ : v = v₀ := by
                  by_contra hne
                  exact hvt (heq ▸ Finset.mem_erase.mpr ⟨Ne.symm hne, hvs⟩)
                subst hvv₀
                exact Subtype.ext (Subtype.ext ((Finset.insert_erase hvs).symm.trans
                  (congrArg (insert v) heq.symm)))
              rw [hzero, zero_mul]
            · dsimp only [h]; rw [dite_eq_right hvs, mul_zero]
          · intro hnot; exact absurd (Finset.mem_univ s₀) hnot
      exact @Equiv.subsingleton _ _
        (chainHomologySuccEquiv (multidegKoszulStrand b I) m).toEquiv hsub_q

/-- A nonempty Boolean cube (`I = ⊥`, `b = indicatorFinsupp W` with `W.Nonempty`) has vanishing
multigraded Koszul homology in every degree `q : ℕ`. -/
theorem multidegKoszulStrand_bot_homology_subsingleton {W : Finset V} (hW : W.Nonempty) (q : ℕ) :
    Subsingleton
      ((multidegKoszulStrand (indicatorFinsupp W) (⊥ : Ideal (MvPolynomial V k))).homology q) := by
  obtain ⟨v₀, hv₀⟩ := hW
  refine multidegKoszulStrand_homology_subsingleton_of_cone (indicatorFinsupp W) ⊥
    (v₀ := v₀) (by simp [hv₀]) (fun s _ ↦ ?_) q
  simp [MvPolynomial.monomialUpperSet_bot]

end ConeExactness

/-! ### 2. Squarefree ideal vanishing for non-squarefree or non-cover multidegrees -/

section SquarefreeVanishing

universe u

attribute [local instance] TauCeti.mvPolynomialGradedAlgebra

/-- For every simple graph `G` and commutative semiring `k`, `G.coverIdeal k` is a squarefree
monomial ideal. -/
theorem isSquarefreeMonomialIdeal_coverIdeal {V : Type*} (k : Type*) [CommSemiring k]
    (G : SimpleGraph V) :
    MvPolynomial.IsSquarefreeMonomialIdeal (G.coverIdeal k) := by
  rw [G.coverIdeal_def k]
  exact MvPolynomial.isSquarefreeMonomialIdeal_stanleyReisnerIdeal k G.indepLowerSet.alexanderDual

/-- For every simple graph `G` and commutative semiring `k`, `G.coverIdeal k` is a monomial
ideal. -/
theorem isMonomialIdeal_coverIdeal {V : Type*} (k : Type*) [CommSemiring k] (G : SimpleGraph V) :
    MvPolynomial.IsMonomialIdeal (G.coverIdeal k) := by
  rw [G.coverIdeal_def k]
  exact MvPolynomial.isMonomialIdeal_stanleyReisnerIdeal k G.indepLowerSet.alexanderDual

/-- For every simple graph `G` and commutative ring `k`, `G.coverIdeal k` is homogeneous for
`TauCeti.mvPolynomialGrade V k`. -/
theorem isHomogeneous_coverIdeal {V : Type*} (k : Type*) [CommRing k] (G : SimpleGraph V) :
    (G.coverIdeal k).IsHomogeneous (TauCeti.mvPolynomialGrade V k) :=
  TauCeti.isHomogeneous_ideal_of_isMonomialIdeal V k (isMonomialIdeal_coverIdeal k G)

private lemma support_monomial_one_sq {V R : Type*} [CommSemiring R] [Nontrivial R] (α : V →₀ ℕ) :
    (MvPolynomial.monomial α (1 : R)).support = {α} := by
  classical
  rw [MvPolynomial.support_monomial, ite_eq_right one_ne_zero]

theorem mem_monomialUpperSet_coverIdeal_iff {V k : Type*} [Field k] (H : SimpleGraph V)
    (m : V →₀ ℕ) :
    m ∈ MvPolynomial.monomialUpperSet (H.coverIdeal k) ↔ H.IsVertexCover (m.support : Set V) := by
  rw [MvPolynomial.mem_monomialUpperSet_iff, SimpleGraph.mem_coverIdeal_iff,
    support_monomial_one_sq]
  simp

theorem mem_monomialUpperSet_edgeIdeal_iff {V k : Type*} [Field k] (H : SimpleGraph V)
    (m : V →₀ ℕ) :
    m ∈ MvPolynomial.monomialUpperSet (H.edgeIdeal k) ↔ ¬ H.IsIndepSet (m.support : Set V) := by
  rw [MvPolynomial.mem_monomialUpperSet_iff, SimpleGraph.mem_edgeIdeal_iff,
    support_monomial_one_sq]
  simp

lemma indicatorFinsupp_tsub_eq {V : Type*} [DecidableEq V] {W s : Finset V} (hs : s ⊆ W) :
    indicatorFinsupp W - indicatorFinsupp s = indicatorFinsupp (W \ s) := by
  ext v
  simp only [Finsupp.tsub_apply, indicatorFinsupp_apply, Finset.mem_sdiff]
  by_cases hvW : v ∈ W <;> by_cases hvs : v ∈ s
  · simp [hvW, hvs]
  · simp [hvW, hvs]
  · exact absurd (hs hvs) hvW
  · simp [hvW, hvs]

variable {V k : Type u} [Field k] [Fintype V] [LinearOrder V]

/-- If a multidegree `b` has `2 ≤ b v₀` at some vertex `v₀`, then `v₀` is a cone point for
`H.coverIdeal k`, so `(multidegKoszulStrand b (H.coverIdeal k)).homology q` vanishes. -/
theorem multidegKoszulStrand_coverIdeal_homology_subsingleton_of_not_squarefree
    (H : SimpleGraph V) {b : V →₀ ℕ} (hb : ∃ v, 2 ≤ b v) (q : ℕ) :
    Subsingleton ((multidegKoszulStrand b (H.coverIdeal k)).homology q) := by
  obtain ⟨v₀, hv₀⟩ := hb
  have hv₀_supp : v₀ ∈ b.support := Finsupp.mem_support_iff.mpr (by omega)
  refine multidegKoszulStrand_homology_subsingleton_of_cone b (H.coverIdeal k)
    (v₀ := v₀) hv₀_supp (fun s _ ↦ ?_) q
  rw [mem_monomialUpperSet_coverIdeal_iff, mem_monomialUpperSet_coverIdeal_iff]
  have hsupp_eq : (b - indicatorFinsupp s).support =
      (b - indicatorFinsupp (insert v₀ s)).support := by
    ext w
    simp only [Finsupp.mem_support_iff, Finsupp.tsub_apply, indicatorFinsupp_apply,
      Finset.mem_insert]
    by_cases hw : w = v₀
    · subst hw; split_ifs <;> omega
    · simp [hw]
  rw [hsupp_eq]

/-- If a multidegree `b` has `2 ≤ b v₀` at some vertex `v₀`, then `v₀` is a cone point for
`H.edgeIdeal k`, so `(multidegKoszulStrand b (H.edgeIdeal k)).homology q` vanishes. -/
theorem multidegKoszulStrand_edgeIdeal_homology_subsingleton_of_not_squarefree
    (H : SimpleGraph V) {b : V →₀ ℕ} (hb : ∃ v, 2 ≤ b v) (q : ℕ) :
    Subsingleton ((multidegKoszulStrand b (H.edgeIdeal k)).homology q) := by
  obtain ⟨v₀, hv₀⟩ := hb
  have hv₀_supp : v₀ ∈ b.support := Finsupp.mem_support_iff.mpr (by omega)
  refine multidegKoszulStrand_homology_subsingleton_of_cone b (H.edgeIdeal k)
    (v₀ := v₀) hv₀_supp (fun s _ ↦ ?_) q
  rw [mem_monomialUpperSet_edgeIdeal_iff, mem_monomialUpperSet_edgeIdeal_iff]
  have hsupp_eq : (b - indicatorFinsupp s).support =
      (b - indicatorFinsupp (insert v₀ s)).support := by
    ext w
    simp only [Finsupp.mem_support_iff, Finsupp.tsub_apply, indicatorFinsupp_apply,
      Finset.mem_insert]
    by_cases hw : w = v₀
    · subst hw; split_ifs <;> omega
    · simp [hw]
  rw [hsupp_eq]

/-- If `W : Finset V` is nonempty and not a vertex cover of `H`, then no subset `W \ s` is a
vertex cover of `H`, so `(multidegKoszulStrand (indicatorFinsupp W) (H.coverIdeal k))` is the
full Boolean cube on `W` and its homology vanishes in every degree `q`. -/
theorem multidegKoszulStrand_coverIdeal_indicator_homology_subsingleton_of_not_isVertexCover
    (H : SimpleGraph V) {W : Finset V} (hW_ne : W.Nonempty) (hW : ¬ H.IsVertexCover (W : Set V))
    (q : ℕ) :
    Subsingleton ((multidegKoszulStrand (indicatorFinsupp W) (H.coverIdeal k)).homology q) := by
  have hnot_cov : ∀ s : Finset V, ¬ H.IsVertexCover ((W \ s : Finset V) : Set V) := by
    intro s hcov
    refine hW fun a b hab ↦ ?_
    rcases hcov hab with ha | hb
    · exact Or.inl (Finset.mem_coe.mpr (Finset.sdiff_subset (Finset.mem_coe.mp ha)))
    · exact Or.inr (Finset.mem_coe.mpr (Finset.sdiff_subset (Finset.mem_coe.mp hb)))
  obtain ⟨v₀, hv₀⟩ := hW_ne
  refine multidegKoszulStrand_homology_subsingleton_of_cone (indicatorFinsupp W) (H.coverIdeal k)
    (v₀ := v₀) (by simp [hv₀]) (fun s hs ↦ ?_) q
  have hsW : s ⊆ W := Finset.coe_subset.mp (by simpa [support_indicatorFinsupp] using hs)
  have hinsW : insert v₀ s ⊆ W := Finset.insert_subset hv₀ hsW
  rw [indicatorFinsupp_tsub_eq hsW, indicatorFinsupp_tsub_eq hinsW,
    mem_monomialUpperSet_coverIdeal_iff, mem_monomialUpperSet_coverIdeal_iff,
    support_indicatorFinsupp, support_indicatorFinsupp]
  exact ⟨fun h ↦ absurd h (hnot_cov s), fun h ↦ absurd h (hnot_cov (insert v₀ s))⟩

end SquarefreeVanishing

end Papers.arxiv_2607_04231

end
