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
public import Papers.arxiv_2607_04231.BooleanCubeDuality

import TauCeti.LinearAlgebra.ExteriorAlgebra.Contraction

/-!
# Induced-Subgraph Regularity Monotonicity and Terai's Identity

This module establishes induced-subgraph Castelnuovo–Mumford regularity monotonicity
`polyReg_ofIdealObj_edgeIdeal_induce_le` and Terai's identity
`((polyPd (S / H.coverIdeal k)).map Nat.cast) = polyReg (H.edgeIdeal k)` for every finite simple
graph `H` over a field `k`, proved in Lean with standard Lean axioms.

## Main declarations

- `Papers.arxiv_2607_04231.nontrivial_multidegKoszulStrand_edgeIdeal_mapDomain_iff`
- `Papers.arxiv_2607_04231.polyReg_ofIdealObj_edgeIdeal_induce_le`
- `Papers.arxiv_2607_04231.polyPd_quotientIdealObj_coverIdeal_eq_polyReg_edgeIdeal`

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

section TeraiAndInducedReg

universe u

attribute [local instance] TauCeti.mvPolynomialGradedAlgebra

private lemma coverIdeal_ne_top_of_edgeSet_nonempty {V k : Type u} [Field k]
    {H : SimpleGraph V} (hE : H.edgeSet.Nonempty) :
    H.coverIdeal k ≠ ⊤ := by
  intro htop
  have h1 : (1 : MvPolynomial V k) ∈ H.coverIdeal k := htop ▸ Submodule.mem_top
  rw [SimpleGraph.mem_coverIdeal_iff] at h1
  obtain ⟨e, he⟩ := hE
  induction e using Sym2.ind with
  | _ a b =>
      rcases h1 0 (by simp) he with ha | hb
      · simp at ha
      · simp at hb

private lemma edgeIdeal_ne_bot_of_edgeSet_nonempty {V k : Type u} [Field k]
    {H : SimpleGraph V} (hE : H.edgeSet.Nonempty) :
    H.edgeIdeal k ≠ ⊥ := by
  obtain ⟨e, he⟩ := hE
  induction e using Sym2.ind with
  | _ a b =>
      intro hbot
      have hmem : (MvPolynomial.X a * MvPolynomial.X b : MvPolynomial V k) ∈ H.edgeIdeal k := by
        rw [SimpleGraph.edgeIdeal_def]
        exact Ideal.subset_span ⟨a, b, he, rfl⟩
      rw [hbot, Submodule.mem_bot] at hmem
      have hev := congrArg (MvPolynomial.eval (fun _ : V ↦ (1 : k))) hmem
      simp at hev

private lemma edgeIdeal_ne_top {V k : Type u} [Field k] (H : SimpleGraph V) :
    H.edgeIdeal k ≠ ⊤ := by
  intro htop
  have h1 : (1 : MvPolynomial V k) ∈ H.edgeIdeal k := htop ▸ Submodule.mem_top
  rw [SimpleGraph.mem_edgeIdeal_iff] at h1
  apply h1 0 (by simp)
  intro a ha
  simp at ha

lemma two_le_polyReg_ofIdealObj_edgeIdeal {V k : Type u} [Field k] [Finite V]
    {H : SimpleGraph V} (hE : H.edgeSet.Nonempty) :
    ((2 : ℤ) : WithBot ℤ) ≤
      polyReg (ofIdealObj V k (H.edgeIdeal k) (isHomogeneous_edgeIdeal k H)) := by
  classical
  have : Fintype V := Fintype.ofFinite V
  let _ : LinearOrder V := LinearOrder.lift' (Fintype.equivFin V) (Fintype.equivFin V).injective
  let Q_edg := quotientIdealObj V k (H.edgeIdeal k) (isHomogeneous_edgeIdeal k H)
  have hreg_add := TauCeti.polyReg_quotientIdealObj_add_one (isHomogeneous_edgeIdeal k H)
    (edgeIdeal_ne_bot_of_edgeSet_nonempty hE) (edgeIdeal_ne_top H)
  rw [← hreg_add]
  have h1 : ((1 : ℤ) : WithBot ℤ) ≤ polyReg Q_edg := by
    obtain ⟨e, he⟩ := hE
    induction e using Sym2.ind with
    | _ a b =>
        have hab : a ≠ b := H.ne_of_adj he
        let b₀ := indicatorFinsupp ({a, b} : Finset V)
        have hb₀_deg : b₀ ∈ multidegFinset V 2 := by
          rw [mem_multidegFinset_iff, indicatorFinsupp_degree, Finset.card_pair hab]
          norm_num
        have hemp0 : IsEmpty (ValidKoszulSubset b₀ (H.edgeIdeal k) 0) :=
          ⟨fun s ↦ by
            have hs0 : s.1.val = ∅ := Finset.card_eq_zero.mp (Set.powersetCard.card_eq s.1)
            apply s.2.2
            rw [hs0, indicatorFinsupp_empty, tsub_zero, mem_monomialUpperSet_edgeIdeal_iff]
            intro h_ind
            exact h_ind (by simp [b₀]) (by simp [b₀]) hab he⟩
        have hsubX0 : Subsingleton ((multidegKoszulStrand b₀ (H.edgeIdeal k)).X 0) := by
          rw [multidegKoszulStrand_X]; infer_instance
        have hker1 : LinearMap.ker
            ((multidegKoszulStrand b₀ (H.edgeIdeal k)).d 1 0).hom = ⊤ := by
          rw [eq_top_iff]
          intro x _
          rw [LinearMap.mem_ker]
          exact Subsingleton.elim _ 0
        have hnot_ab : b₀ - indicatorFinsupp ({a, b} : Finset V) ∉
            MvPolynomial.monomialUpperSet (H.edgeIdeal k) := by
          rw [mem_monomialUpperSet_edgeIdeal_iff, not_not]
          intro x hx
          have hsub0 : ((b₀ - indicatorFinsupp ({a, b} : Finset V)).support : Set V) = ∅ := by
            rw [tsub_self, Finsupp.support_zero, Finset.coe_empty]
          rw [hsub0] at hx
          exact False.elim hx
        let sab : ValidKoszulSubset b₀ (H.edgeIdeal k) 2 :=
          ⟨Set.powersetCard.ofCard (Finset.card_pair hab),
            by simp [b₀, Set.powersetCard.ofCard], hnot_ab⟩
        have huniq2 : ∀ s : ValidKoszulSubset b₀ (H.edgeIdeal k) 2, s = sab := by
          intro s
          have hsub : s.1.val ⊆ ({a, b} : Finset V) :=
            Finset.coe_subset.mp (s.2.1.trans (by rw [support_indicatorFinsupp]))
          have hcard : ({a, b} : Finset V).card ≤ s.1.val.card := by
            rw [Finset.card_pair hab, Set.powersetCard.card_eq]
          apply Subtype.ext; apply Subtype.ext
          exact Finset.eq_of_subset_of_card_le hsub hcard
        have : Unique (ValidKoszulSubset b₀ (H.edgeIdeal k) 2) :=
          ⟨⟨sab⟩, huniq2⟩
        have : Module.Finite k ((multidegKoszulStrand b₀ (H.edgeIdeal k)).X 1) := by
          rw [multidegKoszulStrand_X]; infer_instance
        have : Module.Finite k ((multidegKoszulStrand b₀ (H.edgeIdeal k)).X 2) := by
          rw [multidegKoszulStrand_X]; infer_instance
        have hnot_a : b₀ - indicatorFinsupp ({a} : Finset V) ∉
            MvPolynomial.monomialUpperSet (H.edgeIdeal k) := by
          rw [mem_monomialUpperSet_edgeIdeal_iff, not_not]
          intro x hx y hy hxy _
          have hxb : x = b := by
            have hx' : x ∈ ({a, b} : Finset V) := by
              have := Finsupp.support_tsub (Finset.mem_coe.mp hx)
              rw [support_indicatorFinsupp] at this
              exact Finset.mem_coe.mp this
            rcases Finset.mem_insert.mp hx' with rfl | hxb
            · exfalso
              rw [Finset.mem_coe, Finsupp.mem_support_iff, Finsupp.tsub_apply,
                indicatorFinsupp_apply, indicatorFinsupp_apply] at hx
              simp at hx
            · exact Finset.mem_singleton.mp hxb
          have hyb : y = b := by
            have hy' : y ∈ ({a, b} : Finset V) := by
              have := Finsupp.support_tsub (Finset.mem_coe.mp hy)
              rw [support_indicatorFinsupp] at this
              exact Finset.mem_coe.mp this
            rcases Finset.mem_insert.mp hy' with rfl | hyb
            · exfalso
              rw [Finset.mem_coe, Finsupp.mem_support_iff, Finsupp.tsub_apply,
                indicatorFinsupp_apply, indicatorFinsupp_apply] at hy
              simp at hy
            · exact Finset.mem_singleton.mp hyb
          exact hxy (hxb.trans hyb.symm)
        have hnot_b : b₀ - indicatorFinsupp ({b} : Finset V) ∉
            MvPolynomial.monomialUpperSet (H.edgeIdeal k) := by
          rw [mem_monomialUpperSet_edgeIdeal_iff, not_not]
          intro x hx y hy hxy _
          have hxa : x = a := by
            have hx' : x ∈ ({a, b} : Finset V) := by
              have := Finsupp.support_tsub (Finset.mem_coe.mp hx)
              rw [support_indicatorFinsupp] at this
              exact Finset.mem_coe.mp this
            rcases Finset.mem_insert.mp hx' with rfl | hxb
            · rfl
            · exfalso
              rw [Finset.mem_singleton.mp hxb, Finset.mem_coe, Finsupp.mem_support_iff,
                Finsupp.tsub_apply, indicatorFinsupp_apply, indicatorFinsupp_apply] at hx
              simp at hx
          have hya : y = a := by
            have hy' : y ∈ ({a, b} : Finset V) := by
              have := Finsupp.support_tsub (Finset.mem_coe.mp hy)
              rw [support_indicatorFinsupp] at this
              exact Finset.mem_coe.mp this
            rcases Finset.mem_insert.mp hy' with rfl | hyb
            · rfl
            · exfalso
              rw [Finset.mem_singleton.mp hyb, Finset.mem_coe, Finsupp.mem_support_iff,
                Finsupp.tsub_apply, indicatorFinsupp_apply, indicatorFinsupp_apply] at hy
              simp at hy
          exact hxy (hxa.trans hya.symm)
        let sa : ValidKoszulSubset b₀ (H.edgeIdeal k) 1 :=
          ⟨Set.powersetCard.ofCard (Finset.card_singleton a),
            by simp [b₀, Set.powersetCard.ofCard], hnot_a⟩
        let sb : ValidKoszulSubset b₀ (H.edgeIdeal k) 1 :=
          ⟨Set.powersetCard.ofCard (Finset.card_singleton b),
            by simp [b₀, Set.powersetCard.ofCard], hnot_b⟩
        have hsab : sa ≠ sb := by
          intro h
          have hval : ({a} : Finset V) = {b} := congrArg (fun s ↦ s.1.val) h
          exact hab (Finset.singleton_injective hval)
        have hcard1 : 2 ≤ Fintype.card (ValidKoszulSubset b₀ (H.edgeIdeal k) 1) := by
          have hsub : ({sa, sb} : Finset (ValidKoszulSubset b₀ (H.edgeIdeal k) 1)) ⊆
              Finset.univ := Finset.subset_univ _
          calc 2 = ({sa, sb} : Finset (ValidKoszulSubset b₀ (H.edgeIdeal k) 1)).card :=
                (Finset.card_pair hsab).symm
            _ ≤ (Finset.univ : Finset (ValidKoszulSubset b₀ (H.edgeIdeal k) 1)).card :=
                Finset.card_le_card hsub
            _ = Fintype.card (ValidKoszulSubset b₀ (H.edgeIdeal k) 1) := Finset.card_univ
        have hfin_ker : 2 ≤ Module.finrank k
            (LinearMap.ker ((multidegKoszulStrand b₀ (H.edgeIdeal k)).d 1 0).hom) := by
          rw [hker1, finrank_top, multidegKoszulStrand_X]
          change 2 ≤ Module.finrank k (ValidKoszulSubset b₀ (H.edgeIdeal k) 1 → k)
          rw [Module.finrank_pi]
          simpa using hcard1
        have hfin_rng : Module.finrank k
            ((LinearMap.range ((multidegKoszulStrand b₀ (H.edgeIdeal k)).d 2 1).hom).comap
              (LinearMap.ker ((multidegKoszulStrand b₀ (H.edgeIdeal k)).d 1 0).hom).subtype) ≤
            1 := by
          let K₁ := LinearMap.ker ((multidegKoszulStrand b₀ (H.edgeIdeal k)).d 1 0).hom
          let R₂ := LinearMap.range ((multidegKoszulStrand b₀ (H.edgeIdeal k)).d 2 1).hom
          have hle1 : Module.finrank k (R₂.comap K₁.subtype) ≤ Module.finrank k R₂ := by
            rw [(Submodule.equivMapOfInjective K₁.subtype
              (Submodule.subtype_injective K₁) (R₂.comap K₁.subtype)).finrank_eq]
            exact Submodule.finrank_mono (Submodule.map_comap_le K₁.subtype R₂)
          have hle2 : Module.finrank k R₂ ≤
              Module.finrank k ((multidegKoszulStrand b₀ (H.edgeIdeal k)).X 2) :=
            LinearMap.finrank_range_le _
          have hfinX2 : Module.finrank k ((multidegKoszulStrand b₀ (H.edgeIdeal k)).X 2) = 1 := by
            rw [multidegKoszulStrand_X]
            change Module.finrank k (ValidKoszulSubset b₀ (H.edgeIdeal k) 2 → k) = 1
            rw [Module.finrank_pi]
            simp
          change Module.finrank k (R₂.comap K₁.subtype) ≤ 1
          omega
        have hnt_quot : Nontrivial
            ((LinearMap.ker ((multidegKoszulStrand b₀ (H.edgeIdeal k)).d 1 0).hom) ⧸
              ((LinearMap.range ((multidegKoszulStrand b₀ (H.edgeIdeal k)).d 2 1).hom).comap
                (LinearMap.ker
                  ((multidegKoszulStrand b₀ (H.edgeIdeal k)).d 1 0).hom).subtype)) := by
          rw [← not_subsingleton_iff_nontrivial]
          intro hsub_q
          have hfin_q : Module.finrank k
              ((LinearMap.ker ((multidegKoszulStrand b₀ (H.edgeIdeal k)).d 1 0).hom) ⧸
                ((LinearMap.range ((multidegKoszulStrand b₀ (H.edgeIdeal k)).d 2 1).hom).comap
                  (LinearMap.ker ((multidegKoszulStrand b₀ (H.edgeIdeal k)).d 1 0).hom).subtype)) =
              0 := Module.finrank_zero_of_subsingleton
          have hadd := Submodule.finrank_quotient_add_finrank
            ((LinearMap.range ((multidegKoszulStrand b₀ (H.edgeIdeal k)).d 2 1).hom).comap
              (LinearMap.ker ((multidegKoszulStrand b₀ (H.edgeIdeal k)).d 1 0).hom).subtype)
          omega
        have hnt_H1 : Nontrivial ((multidegKoszulStrand b₀ (H.edgeIdeal k)).homology 1) :=
          @Equiv.nontrivial _ _ (chainHomologySuccEquiv _ 0).toEquiv hnt_quot
        have hbetti1 : polyBetti Q_edg 1 2 ≠ 0 :=
          (polyBetti_quotientIdealObj_ne_zero_iff_exists_multideg
            (isMonomialIdeal_edgeIdeal k H) (isHomogeneous_edgeIdeal k H) 1 2).mpr
            ⟨b₀, hb₀_deg, hnt_H1⟩
        have hreg := TauCeti.le_polyReg_of_polyBetti_ne_zero hbetti1
        simpa using hreg
  have hstep : ((1 : ℤ) : WithBot ℤ) + 1 ≤ polyReg Q_edg + 1 := add_le_add_left h1 1
  exact le_trans (by norm_cast) hstep

/-- Restricting a multidegree `b₀ : {x : V // x ∈ U} →₀ ℕ` along `Subtype.val` preserves
`ValidKoszulSubset` and the multidegree Koszul strand homology of `H.edgeIdeal k`. -/
lemma nontrivial_multidegKoszulStrand_edgeIdeal_mapDomain_iff
    {V k : Type u} [Field k] [Fintype V] [LinearOrder V]
    (H : SimpleGraph V) (U : Finset V)
    (b₀ : {x : V // x ∈ U} →₀ ℕ) (q : ℕ) :
    Nontrivial ((multidegKoszulStrand b₀
      ((H.comap (Subtype.val : {x : V // x ∈ U} → V)).edgeIdeal k)).homology q) ↔
    Nontrivial ((multidegKoszulStrand
      (b₀.mapDomain (Subtype.val : {x : V // x ∈ U} → V)) (H.edgeIdeal k)).homology q) := by
  let V₀ := {x : V // x ∈ U}
  let H₀ := H.comap (Subtype.val : V₀ → V)
  let b := b₀.mapDomain (Subtype.val : V₀ → V)
  have hb_supp : ∀ w ∈ b.support, ∃ hw : w ∈ U, (⟨w, hw⟩ : V₀) ∈ b₀.support := by
    intro w hw
    rw [Finsupp.mem_support_iff] at hw
    by_cases hwU : w ∈ U
    · refine ⟨hwU, Finsupp.mem_support_iff.mpr fun h0 ↦ hw ?_⟩
      rw [Finsupp.mapDomain_apply]
      refine (Finsupp.sum_eq_single (⟨w, hwU⟩ : V₀)
        (g := fun (a : V₀) (m : ℕ) ↦ (Finsupp.single (↑a) m) w)
        (fun a _ ha ↦ Finsupp.single_eq_of_ne (fun h ↦ ha (Subtype.ext h.symm)))
        (fun _ ↦ by simp)).trans ?_
      simp [h0]
    · exfalso
      apply hw
      exact Finsupp.mapDomain_of_notMem_range b₀ w (by rintro ⟨⟨y, hy⟩, rfl⟩; exact hwU hy)
  have hmap_val : ∀ (w : V) (hw : w ∈ U), b w = b₀ ⟨w, hw⟩ := by
    intro w hw
    rw [Finsupp.mapDomain_apply]
    refine (Finsupp.sum_eq_single (⟨w, hw⟩ : V₀)
      (g := fun (a : V₀) (m : ℕ) ↦ (Finsupp.single (↑a) m) w)
      (fun a _ ha ↦ Finsupp.single_eq_of_ne (fun h ↦ ha (Subtype.ext h.symm)))
      (fun _ ↦ by simp)).trans ?_
    simp
  let eSub : ∀ m, ValidKoszulSubset b₀ (H₀.edgeIdeal k) m ≃ ValidKoszulSubset b (H.edgeIdeal k) m :=
    fun m ↦
      { toFun := fun s₀ ↦
          let s : Finset V := s₀.1.val.map ⟨Subtype.val, Subtype.val_injective⟩
          have hs_card : s.card = m := by
            rw [Finset.card_map, Set.powersetCard.card_eq]
          have hs_sub : (s : Set V) ⊆ (b.support : Set V) := by
            intro w hw
            rcases Finset.mem_map.mp (Finset.mem_coe.mp hw) with ⟨x, hx, rfl⟩
            have hx₀ : x ∈ b₀.support := Finset.mem_coe.mp (s₀.2.1 (Finset.mem_coe.mpr hx))
            rw [Finsupp.mem_support_iff] at hx₀
            rw [Finset.mem_coe, Finsupp.mem_support_iff]
            change b x.1 ≠ 0
            rwa [hmap_val x.1 x.2]
          have hs_not : b - indicatorFinsupp s ∉ MvPolynomial.monomialUpperSet (H.edgeIdeal k) := by
            rw [mem_monomialUpperSet_edgeIdeal_iff, not_not]
            intro x hx y hy hxy hadj
            obtain ⟨hxU, _⟩ :=
              hb_supp x (Finset.mem_coe.mp (Finsupp.support_tsub (Finset.mem_coe.mp hx)))
            obtain ⟨hyU, _⟩ :=
              hb_supp y (Finset.mem_coe.mp (Finsupp.support_tsub (Finset.mem_coe.mp hy)))
            have hind₀ := s₀.2.2
            rw [mem_monomialUpperSet_edgeIdeal_iff, not_not] at hind₀
            have hx₀ :
                (⟨x, hxU⟩ : V₀) ∈ ((b₀ - indicatorFinsupp s₀.1.val).support : Set V₀) := by
              rw [Finset.mem_coe, Finsupp.mem_support_iff, Finsupp.tsub_apply,
                indicatorFinsupp_apply]
              rw [Finset.mem_coe, Finsupp.mem_support_iff, Finsupp.tsub_apply,
                indicatorFinsupp_apply, hmap_val x hxU] at hx
              have hmem_iff : (⟨x, hxU⟩ : V₀) ∈ s₀.1.val ↔ x ∈ s :=
                ⟨fun h ↦ Finset.mem_map.mpr ⟨⟨x, hxU⟩, h, rfl⟩,
                  fun h ↦ by
                    rcases Finset.mem_map.mp h with ⟨z, hz, hzx⟩
                    have hzeq : z = ⟨x, hxU⟩ := Subtype.ext (show z.1 = x from hzx)
                    exact hzeq ▸ hz⟩
              by_cases hm₁ : (⟨x, hxU⟩ : V₀) ∈ s₀.1.val
              · have hm₂ : x ∈ s := hmem_iff.mp hm₁
                rw [ite_eq_left hm₂] at hx
                rw [ite_eq_left hm₁]
                exact hx
              · have hm₂ : x ∉ s := fun h ↦ hm₁ (hmem_iff.mpr h)
                rw [ite_eq_right hm₂, tsub_zero] at hx
                rw [ite_eq_right hm₁, tsub_zero]
                exact hx
            have hy₀ :
                (⟨y, hyU⟩ : V₀) ∈ ((b₀ - indicatorFinsupp s₀.1.val).support : Set V₀) := by
              rw [Finset.mem_coe, Finsupp.mem_support_iff, Finsupp.tsub_apply,
                indicatorFinsupp_apply]
              rw [Finset.mem_coe, Finsupp.mem_support_iff, Finsupp.tsub_apply,
                indicatorFinsupp_apply, hmap_val y hyU] at hy
              have hmem_iff : (⟨y, hyU⟩ : V₀) ∈ s₀.1.val ↔ y ∈ s :=
                ⟨fun h ↦ Finset.mem_map.mpr ⟨⟨y, hyU⟩, h, rfl⟩,
                  fun h ↦ by
                    rcases Finset.mem_map.mp h with ⟨z, hz, hzy⟩
                    have hzeq : z = ⟨y, hyU⟩ := Subtype.ext (show z.1 = y from hzy)
                    exact hzeq ▸ hz⟩
              by_cases hm₁ : (⟨y, hyU⟩ : V₀) ∈ s₀.1.val
              · have hm₂ : y ∈ s := hmem_iff.mp hm₁
                rw [ite_eq_left hm₂] at hy
                rw [ite_eq_left hm₁]
                exact hy
              · have hm₂ : y ∉ s := fun h ↦ hm₁ (hmem_iff.mpr h)
                rw [ite_eq_right hm₂, tsub_zero] at hy
                rw [ite_eq_right hm₁, tsub_zero]
                exact hy
            exact hind₀ hx₀ hy₀ (fun h ↦ hxy (congrArg Subtype.val h)) hadj
          ⟨Set.powersetCard.ofCard hs_card, hs_sub, hs_not⟩
        invFun := fun s ↦
          let s₀ : Finset V₀ := s.1.val.subtype (· ∈ U)
          have hs_subU : s.1.val ⊆ U := fun w hw ↦
            (hb_supp w (Finset.mem_coe.mp (s.2.1 (Finset.mem_coe.mpr hw)))).1
          have hs₀_card : s₀.card = m := by
            rw [Finset.card_subtype,
              Finset.filter_true_of_mem (fun w hw ↦ hs_subU hw), Set.powersetCard.card_eq]
          have hs₀_sub : (s₀ : Set V₀) ⊆ (b₀.support : Set V₀) := by
            intro x hx
            have hxw : x.1 ∈ b.support :=
              Finset.mem_coe.mp (s.2.1 (Finset.mem_coe.mpr
                (Finset.mem_subtype.mp (Finset.mem_coe.mp hx))))
            rw [Finsupp.mem_support_iff] at hxw
            rw [Finset.mem_coe, Finsupp.mem_support_iff]
            rwa [← hmap_val x.1 x.2]
          have hs₀_not :
              b₀ - indicatorFinsupp s₀ ∉ MvPolynomial.monomialUpperSet (H₀.edgeIdeal k) := by
            rw [mem_monomialUpperSet_edgeIdeal_iff, not_not]
            intro x hx y hy hxy hadj
            have hind := s.2.2
            rw [mem_monomialUpperSet_edgeIdeal_iff, not_not] at hind
            have hx' : x.1 ∈ ((b - indicatorFinsupp s.1.val).support : Set V) := by
              rw [Finset.mem_coe, Finsupp.mem_support_iff, Finsupp.tsub_apply,
                indicatorFinsupp_apply, hmap_val x.1 x.2]
              rw [Finset.mem_coe, Finsupp.mem_support_iff, Finsupp.tsub_apply,
                indicatorFinsupp_apply] at hx
              have hmem_iff : x ∈ s₀ ↔ x.1 ∈ s.1.val := Finset.mem_subtype
              by_cases hm₁ : x ∈ s₀
              · have hm₂ : x.1 ∈ s.1.val := hmem_iff.mp hm₁
                rw [ite_eq_left hm₁] at hx
                rw [ite_eq_left hm₂]
                exact hx
              · have hm₂ : x.1 ∉ s.1.val := fun h ↦ hm₁ (hmem_iff.mpr h)
                rw [ite_eq_right hm₁, tsub_zero] at hx
                rw [ite_eq_right hm₂, tsub_zero]
                exact hx
            have hy' : y.1 ∈ ((b - indicatorFinsupp s.1.val).support : Set V) := by
              rw [Finset.mem_coe, Finsupp.mem_support_iff, Finsupp.tsub_apply,
                indicatorFinsupp_apply, hmap_val y.1 y.2]
              rw [Finset.mem_coe, Finsupp.mem_support_iff, Finsupp.tsub_apply,
                indicatorFinsupp_apply] at hy
              have hmem_iff : y ∈ s₀ ↔ y.1 ∈ s.1.val := Finset.mem_subtype
              by_cases hm₁ : y ∈ s₀
              · have hm₂ : y.1 ∈ s.1.val := hmem_iff.mp hm₁
                rw [ite_eq_left hm₁] at hy
                rw [ite_eq_left hm₂]
                exact hy
              · have hm₂ : y.1 ∉ s.1.val := fun h ↦ hm₁ (hmem_iff.mpr h)
                rw [ite_eq_right hm₁, tsub_zero] at hy
                rw [ite_eq_right hm₂, tsub_zero]
                exact hy
            exact hind hx' hy' (fun h ↦ hxy (Subtype.ext h)) hadj
          ⟨Set.powersetCard.ofCard hs₀_card, hs₀_sub, hs₀_not⟩
        left_inv := fun s₀ ↦ by
          apply Subtype.ext; apply Subtype.ext; ext x; simp
        right_inv := fun s ↦ by
          apply Subtype.ext; apply Subtype.ext; ext w
          simp only [Set.powersetCard.ofCard, Finset.mem_map, Function.Embedding.coeFn_mk,
            Finset.mem_subtype]
          exact ⟨fun ⟨y, hy, hyw⟩ ↦ hyw ▸ hy, fun hw ↦
            ⟨⟨w, (hb_supp w (Finset.mem_coe.mp (s.2.1 (Finset.mem_coe.mpr hw)))).1⟩, hw, rfl⟩⟩ }
  let φ : ∀ m, (ValidKoszulSubset b₀ (H₀.edgeIdeal k) m → k) ≃ₗ[k]
      (ValidKoszulSubset b (H.edgeIdeal k) m → k) :=
    fun m ↦
      { toFun := fun f s ↦ f ((eSub m).symm s)
        invFun := fun g s₀ ↦ g (eSub m s₀)
        left_inv := fun f ↦ funext fun s₀ ↦ by simp
        right_inv := fun g ↦ funext fun s ↦ by simp
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
  have hcomm : ∀ m, (φ m).toLinearMap.comp (multidegKoszulD b₀ (H₀.edgeIdeal k) m) =
      (multidegKoszulD b (H.edgeIdeal k) m).comp (φ (m + 1)).toLinearMap := by
    classical
    intro m
    apply LinearMap.ext; intro c; funext t
    simp only [LinearMap.comp_apply, φ, LinearMap.coe_mk, AddHom.coe_mk, multidegKoszulD_apply]
    rw [← (eSub (m + 1)).sum_comp
      (fun s ↦ koszulSign (k := k) m s.1 t.1 * c ((eSub (m + 1)).symm s))]
    refine Finset.sum_congr rfl fun s₀ _ ↦ ?_
    simp only [Equiv.symm_apply_apply]
    congr 1
    rw [koszulSign_def, koszulSign_def]
    have hbij : (∑ v ∈ s₀.1.val,
        if ((eSub m).symm t).1.val = s₀.1.val.erase v then
          ((ExteriorAlgebra.basisEraseSign v s₀.1.val : ℤ) : k) else 0) =
        ∑ w ∈ (eSub (m + 1) s₀).1.val,
          if t.1.val = (eSub (m + 1) s₀).1.val.erase w then
            ((ExteriorAlgebra.basisEraseSign w (eSub (m + 1) s₀).1.val : ℤ) : k) else 0 := by
      refine Finset.sum_bij (fun (v : V₀) (_ : v ∈ s₀.1.val) ↦ (v.1 : V))
        (fun v hv ↦ by simp [eSub, Set.powersetCard.ofCard, hv])
        (fun _ _ _ _ h ↦ Subtype.ext h)
        (fun w hw ↦ by
          rcases Finset.mem_map.mp hw with ⟨v, hv, rfl⟩
          exact ⟨v, hv, rfl⟩)
        fun v hv ↦ ?_
      have hset_iff : t.1.val = (eSub (m + 1) s₀).1.val.erase v.1 ↔
          ((eSub m).symm t).1.val = s₀.1.val.erase v := by
        constructor
        · intro heq
          ext z
          simp only [eSub, Equiv.coe_fn_symm_mk, Set.powersetCard.ofCard, Finset.mem_subtype,
            Finset.mem_erase]
          rw [heq]
          simp only [eSub, Equiv.coe_fn_mk, Set.powersetCard.ofCard, Finset.mem_erase,
            Finset.mem_map, Function.Embedding.coeFn_mk]
          exact ⟨fun ⟨hzv, y, hy, hyz⟩ ↦ ⟨fun h ↦ hzv (congrArg Subtype.val h),
            (Subtype.ext hyz) ▸ hy⟩, fun ⟨hzv, hz⟩ ↦ ⟨fun h ↦ hzv (Subtype.ext h), z, hz, rfl⟩⟩
        · intro heq
          have heq' := congrArg (Finset.map ⟨Subtype.val, Subtype.val_injective⟩) heq
          change (eSub m ((eSub m).symm t)).1.val = _ at heq'
          rw [(eSub m).apply_symm_apply t] at heq'
          rw [heq']
          ext w
          simp only [eSub, Equiv.coe_fn_mk, Set.powersetCard.ofCard, Finset.mem_map,
            Function.Embedding.coeFn_mk, Finset.mem_erase]
          exact ⟨fun ⟨z, ⟨hzv, hz⟩, hzw⟩ ↦ ⟨fun h ↦ hzv (Subtype.ext (hzw.trans h)), z, hz, hzw⟩,
            fun ⟨hwv, z, hz, hzw⟩ ↦
              ⟨z, ⟨fun h ↦ hwv (hzw.symm.trans (congrArg Subtype.val h)), hz⟩, hzw⟩⟩
      by_cases hteq : t.1.val = (eSub (m + 1) s₀).1.val.erase v.1
      · rw [ite_eq_left hteq, ite_eq_left (hset_iff.mp hteq),
          ExteriorAlgebra.basisEraseSign_eq_neg_one_pow_card_filter_lt,
          ExteriorAlgebra.basisEraseSign_eq_neg_one_pow_card_filter_lt]
        have hcard_lt : ((eSub (m + 1) s₀).1.val.filter (fun j ↦ j < v.1)).card =
            (s₀.1.val.filter (fun j ↦ j < v)).card := by
          refine Finset.card_bij (fun (j : V)
            (hj : j ∈ (eSub (m + 1) s₀).1.val.filter (fun j ↦ j < v.1)) ↦
            ⟨j, by
              have hj' := (Finset.mem_filter.mp hj).1
              rcases Finset.mem_map.mp hj' with ⟨z, _, rfl⟩
              exact z.2⟩) ?_ ?_ ?_
          · intro j hj
            rcases Finset.mem_filter.mp hj with ⟨hj1, hj2⟩
            rcases Finset.mem_map.mp hj1 with ⟨z, hz, rfl⟩
            exact Finset.mem_filter.mpr ⟨hz, hj2⟩
          · intro _ _ _ _ h; exact congrArg Subtype.val h
          · intro z hz
            rcases Finset.mem_filter.mp hz with ⟨hz1, hz2⟩
            exact ⟨z.1, Finset.mem_filter.mpr ⟨Finset.mem_map.mpr ⟨z, hz1, rfl⟩, hz2⟩, rfl⟩
        rw [hcard_lt]
      · rw [ite_eq_right hteq, ite_eq_right (fun h ↦ hteq (hset_iff.mpr h))]
    have hdec : (LinearOrder.toDecidableEq : DecidableEq V₀) = Subtype.instDecidableEq :=
      Subsingleton.elim _ _
    rw [hdec]
    exact hbij
  have hHomEquiv :
      (multidegKoszulStrand b₀ (H₀.edgeIdeal k)).homology q ≃ₗ[k]
        (multidegKoszulStrand b (H.edgeIdeal k)).homology q := by
    cases q with
    | zero =>
        have hrange_map :
            (LinearMap.range ((multidegKoszulStrand b₀ (H₀.edgeIdeal k)).d 1 0).hom).map
              (φ 0).toLinearMap =
            LinearMap.range ((multidegKoszulStrand b (H.edgeIdeal k)).d 1 0).hom := by
          ext y
          constructor
          · rintro ⟨_, ⟨z, rfl⟩, rfl⟩
            let z' : ValidKoszulSubset b₀ (H₀.edgeIdeal k) 1 → k := z
            refine ⟨φ 1 z', ?_⟩
            rw [multidegKoszulStrand_d, multidegKoszulStrand_d]
            have hc := LinearMap.congr_fun (hcomm 0) z'
            simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at hc
            exact hc.symm
          · rintro ⟨w, rfl⟩
            let w' : ValidKoszulSubset b (H.edgeIdeal k) 1 → k := w
            refine ⟨multidegKoszulD b₀ (H₀.edgeIdeal k) 0 ((φ 1).symm w'),
              ⟨(φ 1).symm w', by rw [multidegKoszulStrand_d]; rfl⟩, ?_⟩
            rw [multidegKoszulStrand_d]
            have hc := LinearMap.congr_fun (hcomm 0) ((φ 1).symm w')
            simp only [LinearMap.comp_apply, LinearEquiv.coe_coe,
              LinearEquiv.apply_symm_apply] at hc
            exact hc
        refine (chainHomologyZeroEquiv _).trans
          ((Submodule.Quotient.equiv (R := k) (R₂ := k)
            (LinearMap.range ((multidegKoszulStrand b₀ (H₀.edgeIdeal k)).d 1 0).hom)
            (LinearMap.range ((multidegKoszulStrand b (H.edgeIdeal k)).d 1 0).hom)
            (φ 0) hrange_map).trans (chainHomologyZeroEquiv _).symm)
    | succ p =>
        have hker_map :
            (LinearMap.ker ((multidegKoszulStrand b₀ (H₀.edgeIdeal k)).d (p + 1) p).hom).map
              (φ (p + 1)).toLinearMap =
            LinearMap.ker ((multidegKoszulStrand b (H.edgeIdeal k)).d (p + 1) p).hom := by
          ext x
          constructor
          · rintro ⟨y, hy, rfl⟩
            let y' : ValidKoszulSubset b₀ (H₀.edgeIdeal k) (p + 1) → k := y
            have hy₀ : multidegKoszulD b₀ (H₀.edgeIdeal k) p y' = 0 := by
              rw [multidegKoszulStrand_d] at hy; exact hy
            change ((multidegKoszulStrand b (H.edgeIdeal k)).d (p + 1) p).hom (φ (p + 1) y') = 0
            rw [multidegKoszulStrand_d]
            have hc := LinearMap.congr_fun (hcomm p) y'
            simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at hc
            exact hc.symm.trans ((congrArg (φ p) hy₀).trans (map_zero _))
          · intro hx
            let x' : ValidKoszulSubset b (H.edgeIdeal k) (p + 1) → k := x
            have hx₀ : multidegKoszulD b (H.edgeIdeal k) p x' = 0 := by
              rw [multidegKoszulStrand_d] at hx; exact hx
            refine ⟨(φ (p + 1)).symm x', ?_, (φ (p + 1)).apply_symm_apply x'⟩
            change ((multidegKoszulStrand b₀ (H₀.edgeIdeal k)).d (p + 1) p).hom
              ((φ (p + 1)).symm x') = 0
            rw [multidegKoszulStrand_d]
            apply (φ p).injective
            have hc := LinearMap.congr_fun (hcomm p) ((φ (p + 1)).symm x')
            simp only [LinearMap.comp_apply, LinearEquiv.coe_coe,
              LinearEquiv.apply_symm_apply] at hc
            exact hc.trans (hx₀.trans (map_zero (φ p)).symm)
        let eKer :
            LinearMap.ker ((multidegKoszulStrand b₀ (H₀.edgeIdeal k)).d (p + 1) p).hom ≃ₗ[k]
              LinearMap.ker ((multidegKoszulStrand b (H.edgeIdeal k)).d (p + 1) p).hom :=
          (Submodule.equivMapOfInjective (φ (p + 1)).toLinearMap (φ (p + 1)).injective _).trans
            (LinearEquiv.ofEq _ _ hker_map)
        have hsub_map :
            ((LinearMap.range
              ((multidegKoszulStrand b₀ (H₀.edgeIdeal k)).d (p + 2) (p + 1)).hom).comap
              (LinearMap.ker
                ((multidegKoszulStrand b₀ (H₀.edgeIdeal k)).d (p + 1) p).hom).subtype).map
              eKer.toLinearMap =
            (LinearMap.range
              ((multidegKoszulStrand b (H.edgeIdeal k)).d (p + 2) (p + 1)).hom).comap
              (LinearMap.ker
                ((multidegKoszulStrand b (H.edgeIdeal k)).d (p + 1) p).hom).subtype := by
          ext ⟨x, hx⟩
          simp only [Submodule.mem_map, Submodule.mem_comap, Submodule.coe_subtype,
            LinearMap.mem_range]
          constructor
          · rintro ⟨⟨y, hy⟩, ⟨z, hz⟩, heq⟩
            have hval : φ (p + 1) y = x := congrArg Subtype.val heq
            let z' : ValidKoszulSubset b₀ (H₀.edgeIdeal k) (p + 2) → k := z
            refine ⟨φ (p + 2) z', ?_⟩
            have hz₀ : multidegKoszulD b₀ (H₀.edgeIdeal k) (p + 1) z' = y := by
              rw [multidegKoszulStrand_d] at hz; exact hz
            rw [multidegKoszulStrand_d]
            have hc := LinearMap.congr_fun (hcomm (p + 1)) z'
            simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at hc
            exact hc.symm.trans ((congrArg (φ (p + 1)) hz₀).trans hval)
          · rintro ⟨z, hz⟩
            let x' : ValidKoszulSubset b (H.edgeIdeal k) (p + 1) → k := x
            let z' : ValidKoszulSubset b (H.edgeIdeal k) (p + 2) → k := z
            have hy_mem : (φ (p + 1)).symm x' ∈
                LinearMap.ker ((multidegKoszulStrand b₀ (H₀.edgeIdeal k)).d (p + 1) p).hom := by
              change ((multidegKoszulStrand b₀ (H₀.edgeIdeal k)).d (p + 1) p).hom
                ((φ (p + 1)).symm x') = 0
              rw [multidegKoszulStrand_d]
              apply (φ p).injective
              have hc := LinearMap.congr_fun (hcomm p) ((φ (p + 1)).symm x')
              simp only [LinearMap.comp_apply, LinearEquiv.coe_coe,
                LinearEquiv.apply_symm_apply] at hc
              have hx₀ : multidegKoszulD b (H.edgeIdeal k) p x' = 0 := by
                have h1 := LinearMap.mem_ker.mp hx
                rw [multidegKoszulStrand_d] at h1; exact h1
              exact hc.trans (hx₀.trans (map_zero (φ p)).symm)
            refine ⟨⟨(φ (p + 1)).symm x', hy_mem⟩, ⟨(φ (p + 2)).symm z', ?_⟩,
              Subtype.ext (LinearEquiv.apply_symm_apply (φ (p + 1)) x')⟩
            rw [multidegKoszulStrand_d]
            apply (φ (p + 1)).injective
            have hc := LinearMap.congr_fun (hcomm (p + 1)) ((φ (p + 2)).symm z')
            simp only [LinearMap.comp_apply, LinearEquiv.coe_coe,
              LinearEquiv.apply_symm_apply] at hc
            have hz₀ : multidegKoszulD b (H.edgeIdeal k) (p + 1) z' = x' := by
              rw [multidegKoszulStrand_d] at hz; exact hz
            exact hc.trans (hz₀.trans ((φ (p + 1)).apply_symm_apply x').symm)
        refine (chainHomologySuccEquiv _ p).trans
          ((Submodule.Quotient.equiv (R := k) (R₂ := k) _ _ eKer hsub_map).trans
            (chainHomologySuccEquiv _ p).symm)
  exact ⟨fun (h : Nontrivial ((multidegKoszulStrand b₀ (H₀.edgeIdeal k)).homology q)) ↦
      @Equiv.nontrivial
        (↑(HomologicalComplex.homology (multidegKoszulStrand b (H.edgeIdeal k)) q))
        (↑(HomologicalComplex.homology (multidegKoszulStrand b₀ (H₀.edgeIdeal k)) q))
        hHomEquiv.symm.toEquiv h,
    fun (h : Nontrivial ((multidegKoszulStrand b (H.edgeIdeal k)).homology q)) ↦
      @Equiv.nontrivial
        (↑(HomologicalComplex.homology (multidegKoszulStrand b₀ (H₀.edgeIdeal k)) q))
        (↑(HomologicalComplex.homology (multidegKoszulStrand b (H.edgeIdeal k)) q))
        hHomEquiv.toEquiv h⟩

/-- Induced-subgraph regularity monotonicity: for every finite simple graph `H` and subset
`U : Finset V`, `polyReg ((H.comap Subtype.val).edgeIdeal k) ≤ polyReg (H.edgeIdeal k)`. -/
theorem polyReg_ofIdealObj_edgeIdeal_induce_le {V k : Type u} [Field k] [Finite V]
    (H : SimpleGraph V) (U : Finset V) :
    polyReg (ofIdealObj {x : V // x ∈ U} k
        ((H.comap (Subtype.val : {x : V // x ∈ U} → V)).edgeIdeal k)
        (isHomogeneous_edgeIdeal k (H.comap _))) ≤
      polyReg (ofIdealObj V k (H.edgeIdeal k) (isHomogeneous_edgeIdeal k H)) := by
  classical
  have : Fintype V := Fintype.ofFinite V
  let _ : LinearOrder V := LinearOrder.lift' (Fintype.equivFin V) (Fintype.equivFin V).injective
  let V₀ := {x : V // x ∈ U}
  let H₀ := H.comap (Subtype.val : V₀ → V)
  by_cases hH₀_bot : H₀.edgeIdeal k = ⊥
  · have hsub : Subsingleton (ofIdealObj V₀ k (H₀.edgeIdeal k) (isHomogeneous_edgeIdeal k H₀)) := by
      rw [subsingleton_iff]
      intro ⟨x, hx⟩ ⟨y, hy⟩
      have hx0 : x = 0 := by rwa [hH₀_bot, Submodule.mem_bot] at hx
      have hy0 : y = 0 := by rwa [hH₀_bot, Submodule.mem_bot] at hy
      exact Subtype.ext (hx0.trans hy0.symm)
    rw [(TauCeti.polyReg_eq_bot_iff _).mpr hsub]
    exact bot_le
  · have hH_bot : H.edgeIdeal k ≠ ⊥ := by
      intro hbot
      apply hH₀_bot
      rw [SimpleGraph.edgeIdeal_def, Submodule.eq_bot_iff]
      intro f hf
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hf
      · rintro _ ⟨a, b, hab, rfl⟩
        have hmem : (MvPolynomial.X a.1 * MvPolynomial.X b.1 : MvPolynomial V k) ∈
            H.edgeIdeal k := by
          rw [SimpleGraph.edgeIdeal_def]
          exact Ideal.subset_span ⟨a.1, b.1, hab, rfl⟩
        rw [hbot, Submodule.mem_bot] at hmem
        have hev := congrArg (MvPolynomial.eval (fun _ : V ↦ (1 : k))) hmem
        simp at hev
      · rfl
      · intro a b _ _ ha hb; simp [ha, hb]
      · intro c a _ ha; simp [ha]
    rw [← TauCeti.polyReg_quotientIdealObj_add_one (isHomogeneous_edgeIdeal k H₀)
          hH₀_bot (edgeIdeal_ne_top (k := k) H₀),
      ← TauCeti.polyReg_quotientIdealObj_add_one (isHomogeneous_edgeIdeal k H)
          hH_bot (edgeIdeal_ne_top (k := k) H)]
    gcongr
    let Q₀ := quotientIdealObj V₀ k (H₀.edgeIdeal k) (isHomogeneous_edgeIdeal k H₀)
    let Q := quotientIdealObj V k (H.edgeIdeal k) (isHomogeneous_edgeIdeal k H)
    cases hreg : polyReg Q with
    | bot =>
        have hsub : Subsingleton Q := (TauCeti.polyReg_eq_bot_iff Q).mp hreg
        have htop : H.edgeIdeal k = ⊤ := Submodule.Quotient.subsingleton_iff.mp hsub
        exact absurd htop (edgeIdeal_ne_top (k := k) H)
    | coe r =>
        rw [TauCeti.polyReg_le_iff]
        intro i j hj
        by_contra hbi
        obtain ⟨b₀, hb₀_deg, hnt₀⟩ :=
          (polyBetti_quotientIdealObj_ne_zero_iff_exists_multideg
            (isMonomialIdeal_edgeIdeal k H₀) (isHomogeneous_edgeIdeal k H₀) i j).mp hbi
        have hnt := (nontrivial_multidegKoszulStrand_edgeIdeal_mapDomain_iff H U b₀ i).mp hnt₀
        have hb_deg : ((b₀.mapDomain (Subtype.val : V₀ → V)).degree : ℤ) = j := by
          rw [Finsupp.degree_mapDomain]
          exact (mem_multidegFinset_iff V₀).mp hb₀_deg
        have hbi' : polyBetti Q i j ≠ 0 :=
          (polyBetti_quotientIdealObj_ne_zero_iff_exists_multideg
            (isMonomialIdeal_edgeIdeal k H) (isHomogeneous_edgeIdeal k H) i j).mpr
            ⟨b₀.mapDomain (Subtype.val : V₀ → V), (mem_multidegFinset_iff V).mpr hb_deg, hnt⟩
        have hle := TauCeti.le_polyReg_of_polyBetti_ne_zero hbi'
        rw [hreg] at hle
        have : j - (i : ℤ) ≤ r := WithBot.coe_le_coe.mp hle
        omega

/-- **Terai's identity**: for every finite simple graph `H` and field `k`,
`((polyPd (S / H.coverIdeal k)).map Nat.cast) = polyReg (H.edgeIdeal k)`. -/
theorem polyPd_quotientIdealObj_coverIdeal_eq_polyReg_edgeIdeal
    {V k : Type u} [Field k] [Finite V] (H : SimpleGraph V) :
    ((polyPd (quotientIdealObj V k (H.coverIdeal k)
        (isHomogeneous_coverIdeal k H))).map (Nat.cast : ℕ → ℤ)) =
      polyReg (ofIdealObj V k (H.edgeIdeal k) (isHomogeneous_edgeIdeal k H)) := by
  classical
  have : Fintype V := Fintype.ofFinite V
  let _ : LinearOrder V := LinearOrder.lift' (Fintype.equivFin V) (Fintype.equivFin V).injective
  by_cases hE : H.edgeSet.Nonempty
  · have hcov_top := coverIdeal_ne_top_of_edgeSet_nonempty (k := k) hE
    have hedge_bot := edgeIdeal_ne_bot_of_edgeSet_nonempty (k := k) hE
    have hedge_top := edgeIdeal_ne_top (k := k) H
    let M_cov := quotientIdealObj V k (H.coverIdeal k) (isHomogeneous_coverIdeal k H)
    let M_edg := ofIdealObj V k (H.edgeIdeal k) (isHomogeneous_edgeIdeal k H)
    let Q_edg := quotientIdealObj V k (H.edgeIdeal k) (isHomogeneous_edgeIdeal k H)
    have hreg_add : polyReg Q_edg + 1 = polyReg M_edg :=
      TauCeti.polyReg_quotientIdealObj_add_one (isHomogeneous_edgeIdeal k H) hedge_bot hedge_top
    have hcov_bot : H.coverIdeal k ≠ ⊥ := by
      intro hbot
      have hmem : MvPolynomial.monomial (indicatorFinsupp (Finset.univ : Finset V)) (1 : k) ∈
          H.coverIdeal k := by
        rw [SimpleGraph.mem_coverIdeal_iff]
        intro m hm
        rw [MvPolynomial.support_monomial, ite_eq_right one_ne_zero, Finset.mem_singleton] at hm
        subst hm
        intro u v _
        exact Or.inl (by simp)
      rw [hbot, Submodule.mem_bot, MvPolynomial.monomial_eq_zero] at hmem
      exact one_ne_zero hmem
    have hnt_cov : Nontrivial M_cov := Ideal.Quotient.nontrivial_iff.mpr hcov_top
    obtain ⟨d, hd⟩ : ∃ d : ℕ, polyPd M_cov = d := by
      cases hp : polyPd M_cov with
      | bot => exact absurd ((TauCeti.polyPd_eq_bot_iff M_cov).mp hp) (not_subsingleton M_cov)
      | coe d => exact ⟨d, rfl⟩
    have hd_pos : 1 ≤ d := by
      let I_cov := ofIdealObj V k (H.coverIdeal k) (isHomogeneous_coverIdeal k H)
      have hnt_I : Nontrivial I_cov := by
        rw [Submodule.nontrivial_iff_ne_bot]
        exact hcov_bot
      obtain ⟨d₀, hd₀⟩ : ∃ d₀ : ℕ, polyPd I_cov = d₀ := by
        cases hp : polyPd I_cov with
        | bot => exact absurd ((TauCeti.polyPd_eq_bot_iff I_cov).mp hp) (not_subsingleton I_cov)
        | coe d₀ => exact ⟨d₀, rfl⟩
      have hadd_pd := TauCeti.polyPd_ofIdealObj_add_one
        (isHomogeneous_coverIdeal k H) hcov_bot hcov_top
      change polyPd I_cov + 1 = polyPd M_cov at hadd_pd
      rw [hd₀, hd] at hadd_pd
      have hcast : d₀ + 1 = d := WithBot.coe_inj.mp hadd_pd
      omega
    have hle_reg : ((d : ℤ) : WithBot ℤ) ≤ polyReg M_edg := by
      cases d with
      | zero =>
          exact le_trans (WithBot.coe_le_coe.mpr (by omega : ((0 : ℕ) : ℤ) ≤ 2))
            (two_le_polyReg_ofIdealObj_edgeIdeal hE)
      | succ d' =>
          have hbetti_ex : ∃ (i : ℕ) (j : ℤ), i = d' + 1 ∧ polyBetti M_cov i j ≠ 0 := by
            by_contra hall
            push Not at hall
            have hle_d' : polyPd M_cov ≤ (d' : WithBot ℕ) := by
              rw [TauCeti.polyPd_le_iff]
              intro i hi j
              by_cases hid : i = d' + 1
              · exact hall i j hid
              · have hgt : i > d' + 1 := by omega
                exact (TauCeti.polyPd_le_iff M_cov (d' + 1)).mp (by rw [hd]) i hgt j
            rw [hd] at hle_d'
            have : d' + 1 ≤ d' := WithBot.coe_le_coe.mp hle_d'
            omega
          obtain ⟨i, j, hid, hbi⟩ := hbetti_ex
          obtain ⟨b, hb_deg, hnt_b⟩ :=
            (polyBetti_quotientIdealObj_ne_zero_iff_exists_multideg
              (isMonomialIdeal_coverIdeal k H) (isHomogeneous_coverIdeal k H) i j).mp hbi
          have : Nontrivial ((multidegKoszulStrand b (H.coverIdeal k)).homology i) := hnt_b
          have hsq : ∀ v, b v ≤ 1 := fun v ↦ by
            by_contra h2
            have : Subsingleton ((multidegKoszulStrand b (H.coverIdeal k)).homology i) :=
              multidegKoszulStrand_coverIdeal_homology_subsingleton_of_not_squarefree
                H ⟨v, by omega⟩ i
            exact @false_of_nontrivial_of_subsingleton _ ‹Nontrivial _› ‹Subsingleton _›
          let W : Finset V := b.support
          have hb_ind : b = indicatorFinsupp W := by
            ext v
            simp only [W, indicatorFinsupp_apply, Finsupp.mem_support_iff]
            have hv1 := hsq v
            split_ifs <;> omega
          rw [hb_ind] at hnt_b
          have : Nontrivial
              ((multidegKoszulStrand (indicatorFinsupp W) (H.coverIdeal k)).homology i) := hnt_b
          have hW_ne : W.Nonempty := by
            by_contra hemp
            rw [Finset.not_nonempty_iff_eq_empty] at hemp
            rw [hemp] at hnt_b
            have : Nontrivial ((multidegKoszulStrand (indicatorFinsupp (∅ : Finset V))
                (H.coverIdeal k)).homology i) := hnt_b
            cases i with
            | zero => omega
            | succ m =>
                have hemp_m : IsEmpty (ValidKoszulSubset (indicatorFinsupp (∅ : Finset V))
                    (H.coverIdeal k) (m + 1)) :=
                  ⟨fun s ↦ by
                    have hsub0 : s.1.val ⊆ (∅ : Finset V) :=
                      Finset.coe_subset.mp (s.2.1.trans (by rw [support_indicatorFinsupp]))
                    have hle : s.1.val.card ≤ 0 := by
                      simpa using Finset.card_le_card hsub0
                    have hcard : s.1.val.card = m + 1 := Set.powersetCard.card_eq s.1
                    omega⟩
                have : Subsingleton ((multidegKoszulStrand (indicatorFinsupp (∅ : Finset V))
                    (H.coverIdeal k)).X (m + 1)) := by
                  rw [multidegKoszulStrand_X]; infer_instance
                have : Subsingleton ((multidegKoszulStrand (indicatorFinsupp (∅ : Finset V))
                    (H.coverIdeal k)).homology (m + 1)) :=
                  @Equiv.subsingleton _ _ (chainHomologySuccEquiv _ m).toEquiv inferInstance
                exact @false_of_nontrivial_of_subsingleton _ ‹Nontrivial _› ‹Subsingleton _›
          have hW_cov : H.IsVertexCover (W : Set V) := by
            by_contra hncov
            have : Subsingleton
                ((multidegKoszulStrand (indicatorFinsupp W) (H.coverIdeal k)).homology i) :=
              multidegKoszulStrand_coverIdeal_indicator_homology_subsingleton_of_not_isVertexCover
                H hW_ne hncov i
            exact @false_of_nontrivial_of_subsingleton _ ‹Nontrivial _› ‹Subsingleton _›
          obtain ⟨hi1, hi2⟩ := one_le_and_le_succ_of_nontrivial_coverIdeal_indicator_homology
            hW_ne hW_cov hnt_b
          have hnt_edg :=
            (nontrivial_coverIdeal_indicator_homology_iff hW_ne hW_cov hi1 hi2).mp hnt_b
          have : Nontrivial ((multidegKoszulStrand
              (indicatorFinsupp (Finset.univ : Finset {x : V // x ∈ interiorVertexCover H W}))
              ((H.comap
                (Subtype.val : {x : V // x ∈ interiorVertexCover H W} → V)).edgeIdeal k)).homology
              ((interiorVertexCover H W).card + 1 - i)) := hnt_edg
          let W₀ := interiorVertexCover H W
          let V₀ := {x : V // x ∈ W₀}
          let H₀ := H.comap (Subtype.val : V₀ → V)
          have hi2' : i ≤ W₀.card + 1 := hi2
          have hbetti_edg : polyBetti (quotientIdealObj V₀ k (H₀.edgeIdeal k)
              (isHomogeneous_edgeIdeal k H₀)) (W₀.card + 1 - i) (W₀.card : ℤ) ≠ 0 := by
            refine (polyBetti_quotientIdealObj_ne_zero_iff_exists_multideg
              (isMonomialIdeal_edgeIdeal k H₀) (isHomogeneous_edgeIdeal k H₀)
              (W₀.card + 1 - i) (W₀.card : ℤ)).mpr
              ⟨indicatorFinsupp (Finset.univ : Finset V₀), ?_, hnt_edg⟩
            rw [mem_multidegFinset_iff, indicatorFinsupp_degree, Finset.card_univ, Fintype.card_coe]
          have hle_edg := TauCeti.le_polyReg_of_polyBetti_ne_zero hbetti_edg
          have hdiff_eq : ((W₀.card : ℤ) - ((W₀.card + 1 - i : ℕ) : ℤ)) = (i : ℤ) - 1 := by
            have hsub_cast :
                ((W₀.card + 1 - i : ℕ) : ℤ) = (W₀.card : ℤ) + 1 - (i : ℤ) := by omega
            omega
          rw [hdiff_eq] at hle_edg
          by_cases hH₀_bot : H₀.edgeIdeal k = ⊥
          · have hW₀_card : W₀.card = 0 := by
              by_contra hpos
              have hV₀_ne : (Finset.univ : Finset V₀).Nonempty :=
                Finset.card_pos.mp (by rw [Finset.card_univ, Fintype.card_coe]; omega)
              have hstrand_eq : multidegKoszulStrand (indicatorFinsupp (Finset.univ : Finset V₀))
                  (H₀.edgeIdeal k) =
                  multidegKoszulStrand (indicatorFinsupp (Finset.univ : Finset V₀)) ⊥ := by
                rw [hH₀_bot]
              rw [hstrand_eq] at hnt_edg
              have : Nontrivial ((multidegKoszulStrand
                  (indicatorFinsupp (Finset.univ : Finset V₀))
                  (⊥ : Ideal (MvPolynomial V₀ k))).homology
                  (W₀.card + 1 - i)) := hnt_edg
              have : Subsingleton ((multidegKoszulStrand
                  (indicatorFinsupp (Finset.univ : Finset V₀))
                  (⊥ : Ideal (MvPolynomial V₀ k))).homology
                  (W₀.card + 1 - i)) :=
                multidegKoszulStrand_bot_homology_subsingleton hV₀_ne _
              exact @false_of_nontrivial_of_subsingleton _ ‹Nontrivial _› ‹Subsingleton _›
            have hi_eq1 : i = 1 := by omega
            exact le_trans (WithBot.coe_le_coe.mpr (by omega : ((d' + 1 : ℕ) : ℤ) ≤ 2))
              (two_le_polyReg_ofIdealObj_edgeIdeal hE)
          · have hreg₀_add := TauCeti.polyReg_quotientIdealObj_add_one
              (isHomogeneous_edgeIdeal k H₀) hH₀_bot (edgeIdeal_ne_top (k := k) H₀)
            have h1 : ((i : ℤ) : WithBot ℤ) ≤
                polyReg (ofIdealObj V₀ k (H₀.edgeIdeal k) (isHomogeneous_edgeIdeal k H₀)) := by
              rw [← hreg₀_add]
              have hstep : (((i : ℤ) - 1 : ℤ) : WithBot ℤ) + 1 ≤
                  polyReg (quotientIdealObj V₀ k (H₀.edgeIdeal k)
                    (isHomogeneous_edgeIdeal k H₀)) + 1 :=
                add_le_add_left hle_edg 1
              have hi_eq : (((i : ℤ) - 1 : ℤ) : WithBot ℤ) + 1 = ((i : ℤ) : WithBot ℤ) := by
                norm_cast
                omega
              rwa [hi_eq] at hstep
            rw [hid] at h1
            exact h1.trans (polyReg_ofIdealObj_edgeIdeal_induce_le H W₀)
    have hge_reg : polyReg M_edg ≤ ((d : ℤ) : WithBot ℤ) := by
      rw [← hreg_add]
      have hQ_le : polyReg Q_edg ≤ (((d : ℤ) - 1 : ℤ) : WithBot ℤ) := by
        rw [TauCeti.polyReg_le_iff]
        intro r j hj
        by_contra hbr
        cases r with
        | zero =>
            obtain ⟨b, hb_deg, hnt_b⟩ :=
              (polyBetti_quotientIdealObj_ne_zero_iff_exists_multideg
                (isMonomialIdeal_edgeIdeal k H) (isHomogeneous_edgeIdeal k H) 0 j).mp hbr
            have : Nontrivial ((multidegKoszulStrand b (H.edgeIdeal k)).homology 0) := hnt_b
            have hb0 : b = 0 := by
              by_contra hnz
              have hsupp_ne : b.support.Nonempty := Finsupp.support_nonempty_iff.mpr hnz
              by_cases hb_in : b ∈ MvPolynomial.monomialUpperSet (H.edgeIdeal k)
              · have hemp0 : IsEmpty (ValidKoszulSubset b (H.edgeIdeal k) 0) :=
                  ⟨fun s ↦ by
                    have hs0 : s.1.val = ∅ :=
                      Finset.card_eq_zero.mp (Set.powersetCard.card_eq s.1)
                    apply s.2.2
                    rwa [hs0, indicatorFinsupp_empty, tsub_zero]⟩
                have : Subsingleton ((multidegKoszulStrand b (H.edgeIdeal k)).X 0) := by
                  rw [multidegKoszulStrand_X]; infer_instance
                have : Subsingleton ((multidegKoszulStrand b (H.edgeIdeal k)).homology 0) :=
                  @Equiv.subsingleton _ _ (chainHomologyZeroEquiv _).toEquiv inferInstance
                exact @false_of_nontrivial_of_subsingleton _ ‹Nontrivial _› ‹Subsingleton _›
              · let v := hsupp_ne.choose
                have hv : v ∈ b.support := hsupp_ne.choose_spec
                let s₁ : ValidKoszulSubset b (H.edgeIdeal k) 1 :=
                  ⟨Set.powersetCard.ofCard (Finset.card_singleton v),
                    by simpa [Set.powersetCard.ofCard] using hv,
                    fun hmem ↦ hb_in ((MvPolynomial.monomialUpperSet (H.edgeIdeal k)).upper
                      (tsub_le_self : b - indicatorFinsupp {v} ≤ b) hmem)⟩
                have hsurj : Function.Surjective
                    ((multidegKoszulStrand b (H.edgeIdeal k)).d 1 0).hom := by
                  intro c
                  refine ⟨fun s ↦ if s = s₁ then c ⟨Set.powersetCard.ofCard Finset.card_empty,
                    by simp, by simpa⟩ else 0, ?_⟩
                  funext s₀
                  have hs₀_val : s₀.1.val = ∅ :=
                    Finset.card_eq_zero.mp (Set.powersetCard.card_eq s₀.1)
                  have hs₀_eq : s₀ = ⟨Set.powersetCard.ofCard Finset.card_empty,
                      by simp, by simpa⟩ := by
                    apply Subtype.ext; apply Subtype.ext
                    exact hs₀_val
                  rw [multidegKoszulStrand_d]
                  change multidegKoszulD b (H.edgeIdeal k) 0 _ _ = _
                  rw [multidegKoszulD_apply]
                  rw [Finset.sum_eq_single s₁
                    (fun s _ hs ↦ by simp [ite_eq_right hs])
                    (fun h ↦ absurd (Finset.mem_univ s₁) h)]
                  have hs₁_val : s₁.1.val = {v} := rfl
                  simp only [↓reduceIte]
                  rw [koszulSign_def]
                  simp only [hs₁_val, hs₀_val, Finset.sum_singleton,
                    Finset.erase_singleton, ↓reduceIte]
                  rw [ExteriorAlgebra.basisEraseSign_eq_neg_one_pow_card_filter_lt]
                  have hempty_flt : (({v} : Finset V).filter (fun j ↦ j < v)).card = 0 := by
                    simp
                  rw [hempty_flt, hs₀_eq]
                  simp
                have htop : LinearMap.range
                    ((multidegKoszulStrand b (H.edgeIdeal k)).d 1 0).hom = ⊤ :=
                  LinearMap.range_eq_top.mpr hsurj
                have : Subsingleton ((multidegKoszulStrand b (H.edgeIdeal k)).X 0 ⧸
                    LinearMap.range ((multidegKoszulStrand b (H.edgeIdeal k)).d 1 0).hom) := by
                  rw [htop]; infer_instance
                have : Subsingleton ((multidegKoszulStrand b (H.edgeIdeal k)).homology 0) :=
                  @Equiv.subsingleton _ _ (chainHomologyZeroEquiv _).toEquiv inferInstance
                exact @false_of_nontrivial_of_subsingleton _ ‹Nontrivial _› ‹Subsingleton _›
            have hj0 : j = 0 := by
              have := (mem_multidegFinset_iff V).mp hb_deg
              simp [hb0] at this
              exact this.symm
            have hj_neg : (d : ℤ) - 1 < 0 := by simpa [hj0] using hj
            omega
        | succ m =>
            obtain ⟨b, hb_deg, hnt_b⟩ :=
              (polyBetti_quotientIdealObj_ne_zero_iff_exists_multideg
                (isMonomialIdeal_edgeIdeal k H) (isHomogeneous_edgeIdeal k H) (m + 1) j).mp hbr
            have : Nontrivial ((multidegKoszulStrand b (H.edgeIdeal k)).homology (m + 1)) := hnt_b
            have hsq : ∀ v, b v ≤ 1 := fun v ↦ by
              by_contra h2
              have : Subsingleton ((multidegKoszulStrand b (H.edgeIdeal k)).homology (m + 1)) :=
                multidegKoszulStrand_edgeIdeal_homology_subsingleton_of_not_squarefree
                  H ⟨v, by omega⟩ (m + 1)
              exact @false_of_nontrivial_of_subsingleton _ ‹Nontrivial _› ‹Subsingleton _›
            let U : Finset V := b.support
            have hb_ind : b = indicatorFinsupp U := by
              ext v
              simp only [U, indicatorFinsupp_apply, Finsupp.mem_support_iff]
              have hv1 := hsq v
              split_ifs <;> omega
            have hj_eq : j = (U.card : ℤ) := by
              have := (mem_multidegFinset_iff V).mp hb_deg
              rw [hb_ind, indicatorFinsupp_degree] at this
              exact this.symm
            rw [hb_ind] at hnt_b
            have : Nontrivial
                ((multidegKoszulStrand (indicatorFinsupp U) (H.edgeIdeal k)).homology (m + 1)) :=
              hnt_b
            have hm_le : m + 1 ≤ U.card := by
              by_contra hgt
              have hemp : IsEmpty
                  (ValidKoszulSubset (indicatorFinsupp U) (H.edgeIdeal k) (m + 1)) :=
                ⟨fun s ↦ by
                  have hsubU : s.1.val ⊆ U :=
                    Finset.coe_subset.mp (s.2.1.trans (by rw [support_indicatorFinsupp]))
                  have hle := Finset.card_le_card hsubU
                  have hcard : s.1.val.card = m + 1 := Set.powersetCard.card_eq s.1
                  omega⟩
              have : Subsingleton ((multidegKoszulStrand (indicatorFinsupp U)
                  (H.edgeIdeal k)).X (m + 1)) := by
                rw [multidegKoszulStrand_X]; infer_instance
              have : Subsingleton ((multidegKoszulStrand (indicatorFinsupp U)
                  (H.edgeIdeal k)).homology (m + 1)) :=
                @Equiv.subsingleton _ _ (chainHomologySuccEquiv _ m).toEquiv inferInstance
              exact @false_of_nontrivial_of_subsingleton _ ‹Nontrivial _› ‹Subsingleton _›
            let V₀ := {x : V // x ∈ U}
            let H₀ := H.comap (Subtype.val : V₀ → V)
            have hmap_eq : (indicatorFinsupp (Finset.univ : Finset V₀)).mapDomain
                (Subtype.val : V₀ → V) = indicatorFinsupp U := by
              ext w
              by_cases hwU : w ∈ U
              · rw [Finsupp.mapDomain_apply, Finsupp.sum]
                rw [Finset.sum_eq_single (⟨w, hwU⟩ : V₀)
                  (fun a _ ha ↦ Finsupp.single_eq_of_ne (fun h ↦ ha (Subtype.ext h.symm)))
                  (fun hnot ↦ absurd (support_indicatorFinsupp _ ▸ Finset.mem_univ _) hnot)]
                simp [indicatorFinsupp_apply, hwU]
              · rw [Finsupp.mapDomain_of_notMem_range _ w
                  (by rintro ⟨⟨y, hy⟩, rfl⟩; exact hwU hy), indicatorFinsupp_apply,
                  ite_eq_right hwU]
            have hnt_edg₀ : Nontrivial ((multidegKoszulStrand
                (indicatorFinsupp (Finset.univ : Finset V₀)) (H₀.edgeIdeal k)).homology (m + 1)) :=
              (nontrivial_multidegKoszulStrand_edgeIdeal_mapDomain_iff H U
                (indicatorFinsupp (Finset.univ : Finset V₀)) (m + 1)).mpr (hmap_eq ▸ hnt_b)
            have hW₀_univ : interiorVertexCover H₀ (Finset.univ : Finset V₀) = Finset.univ :=
              interiorVertexCover_univ H₀
            let W₀' := interiorVertexCover H₀ (Finset.univ : Finset V₀)
            have hmap_univ : (indicatorFinsupp (Finset.univ : Finset {x : V₀ // x ∈ W₀'})).mapDomain
                (Subtype.val : {x : V₀ // x ∈ W₀'} → V₀) =
                indicatorFinsupp (Finset.univ : Finset V₀) := by
              ext w
              rw [Finsupp.mapDomain_apply, Finsupp.sum]
              have hwW₀ : w ∈ W₀' := by dsimp only [W₀']; rw [hW₀_univ]; exact Finset.mem_univ w
              rw [Finset.sum_eq_single (⟨w, hwW₀⟩ : {x : V₀ // x ∈ W₀'})
                (fun a _ ha ↦ Finsupp.single_eq_of_ne (fun h ↦ ha (Subtype.ext h.symm)))
                (fun hnot ↦ absurd (support_indicatorFinsupp _ ▸ Finset.mem_univ _) hnot)]
              simp [indicatorFinsupp_apply]
            have hnt_edg₀' : Nontrivial ((multidegKoszulStrand
                (indicatorFinsupp (Finset.univ : Finset {x : V₀ // x ∈ W₀'}))
                ((H₀.comap (Subtype.val : {x : V₀ // x ∈ W₀'} → V₀)).edgeIdeal k)).homology
                (m + 1)) :=
              (nontrivial_multidegKoszulStrand_edgeIdeal_mapDomain_iff H₀ W₀'
                (indicatorFinsupp (Finset.univ : Finset {x : V₀ // x ∈ W₀'})) (m + 1)).mpr
                (hmap_univ ▸ hnt_edg₀)
            have hcov_univ : H₀.IsVertexCover ((Finset.univ : Finset V₀) : Set V₀) := by
              intro _ _ _; exact Or.inl (Finset.mem_coe.mpr (Finset.mem_univ _))
            have hV₀_ne : (Finset.univ : Finset V₀).Nonempty :=
              Finset.card_pos.mp (by rw [Finset.card_univ, Fintype.card_coe]; omega)
            have hq1 : 1 ≤ U.card - m := by omega
            have hq2 : U.card - m ≤ W₀'.card + 1 := by
              change U.card - m ≤ (interiorVertexCover H₀ (Finset.univ : Finset V₀)).card + 1
              rw [hW₀_univ, Finset.card_univ, Fintype.card_coe]; omega
            have hdeg_match : W₀'.card + 1 - (U.card - m) = m + 1 := by
              change (interiorVertexCover H₀ (Finset.univ : Finset V₀)).card + 1 - (U.card - m) =
                m + 1
              rw [hW₀_univ, Finset.card_univ, Fintype.card_coe]; omega
            have hnt_cov₀ : Nontrivial ((multidegKoszulStrand
                (indicatorFinsupp (Finset.univ : Finset V₀)) (H₀.coverIdeal k)).homology
                (U.card - m)) := by
              refine (nontrivial_coverIdeal_indicator_homology_iff hV₀_ne hcov_univ hq1 hq2).mpr ?_
              change Nontrivial ((multidegKoszulStrand
                (indicatorFinsupp (Finset.univ : Finset {x : V₀ // x ∈ W₀'}))
                ((H₀.comap (Subtype.val : {x : V₀ // x ∈ W₀'} → V₀)).edgeIdeal k)).homology
                (W₀'.card + 1 - (U.card - m)))
              rw [hdeg_match]
              exact hnt_edg₀'
            have hbetti_cov₀ : polyBetti (quotientIdealObj V₀ k (H₀.coverIdeal k)
                (isHomogeneous_coverIdeal k H₀)) (U.card - m) (U.card : ℤ) ≠ 0 := by
              refine (polyBetti_quotientIdealObj_ne_zero_iff_exists_multideg
                (isMonomialIdeal_coverIdeal k H₀) (isHomogeneous_coverIdeal k H₀)
                (U.card - m) (U.card : ℤ)).mpr
                ⟨indicatorFinsupp (Finset.univ : Finset V₀), ?_, hnt_cov₀⟩
              rw [mem_multidegFinset_iff, indicatorFinsupp_degree, Finset.card_univ,
                Fintype.card_coe]
            have hpd_le := (TauCeti.le_polyPd_of_polyBetti_ne_zero hbetti_cov₀).trans
              (polyPd_quotientIdealObj_coverIdeal_induce_le H U)
            rw [hd] at hpd_le
            have hsub_le : U.card - m ≤ d := WithBot.coe_le_coe.mp hpd_le
            omega
      have hstep : polyReg Q_edg + 1 ≤ (((d : ℤ) - 1 : ℤ) : WithBot ℤ) + 1 :=
        add_le_add_left hQ_le 1
      have hsub1 : (((d : ℤ) - 1 : ℤ) : WithBot ℤ) + 1 = ((d : ℤ) : WithBot ℤ) := by
        norm_cast
        omega
      rwa [hsub1] at hstep
    rw [hd]
    exact le_antisymm hle_reg hge_reg
  · have hcov_top : H.coverIdeal k = ⊤ := by
      rw [eq_top_iff]
      intro f _
      have h1 : (1 : MvPolynomial V k) ∈ H.coverIdeal k := by
        rw [SimpleGraph.mem_coverIdeal_iff]
        intro m _ u v huv
        exact absurd ⟨s(u, v), huv⟩ hE
      have hmul := (H.coverIdeal k).mul_mem_left f h1
      rwa [mul_one] at hmul
    have hedge_bot : H.edgeIdeal k = ⊥ := by
      rw [SimpleGraph.edgeIdeal_def, Submodule.eq_bot_iff]
      intro f hf
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hf
      · rintro _ ⟨a, b, hab, rfl⟩
        exact absurd ⟨s(a, b), hab⟩ hE
      · rfl
      · intro a b _ _ ha hb; simp [ha, hb]
      · intro c a _ ha; simp [ha]
    have hsub₁ : Subsingleton (quotientIdealObj V k (H.coverIdeal k)
        (isHomogeneous_coverIdeal k H)) :=
      Submodule.Quotient.subsingleton_iff.mpr hcov_top
    have hsub₂ : Subsingleton (ofIdealObj V k (H.edgeIdeal k)
        (isHomogeneous_edgeIdeal k H)) := by
      rw [subsingleton_iff]
      intro ⟨x, hx⟩ ⟨y, hy⟩
      have hx0 : x = 0 := by rwa [hedge_bot, Submodule.mem_bot] at hx
      have hy0 : y = 0 := by rwa [hedge_bot, Submodule.mem_bot] at hy
      exact Subtype.ext (hx0.trans hy0.symm)
    rw [(TauCeti.polyPd_eq_bot_iff _).mpr hsub₁, (TauCeti.polyReg_eq_bot_iff _).mpr hsub₂]
    rfl

end TeraiAndInducedReg

end Papers.arxiv_2607_04231

end
