module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shrinit Singh, "Subgroup measures and
   profinite rigidity in free groups", arXiv:2602.12815 (v2), https://arxiv.org/abs/2602.12815v2.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_12815.SetwiseVsMarked
public import Papers.arxiv_2602_12815.VerbalSubgroups

import PaperLib.GroupTheory.FreeGroup.HallSeparability
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring
import TauCeti.Topology.Algebra.Group.ClosedSubgroup
import TauCeti.Topology.Algebra.Group.OpenNormalSubgroup
import TauCeti.Topology.Algebra.Group.Profinite.Basic
import TauCeti.Topology.Algebra.Group.Profinite.Completion
import TauCeti.Topology.Algebra.Group.Subgroup

/-!
# Setwise Profinite Rigidity Above the Commutator Subgroup

Formalization of `arXiv:2602.12815v2` (Shrinit Singh), Section 4.2 (`sec:commutator`):
classification above `[F_n, F_n]` (`thm:above-commutator`, `cor:count`, `thm:detected-char`,
`cor:classsize`), the index-`2` comparison remark, and the verbal lifting remark. Uses only
standard Lean axioms.
-/

public section

open scoped Pointwise commutatorElement

universe u

namespace Papers.arxiv_2602_12815

open CategoryTheory

private abbrev Comp (G : Type u) [Group G] :=
  ProfiniteGrp.ProfiniteCompletion.completion (GrpCat.of G)

private abbrev etaH (G : Type u) [Group G] : G →* Comp G :=
  (ProfiniteGrp.ProfiniteCompletion.eta (GrpCat.of G)).hom

private abbrev etaF (G : Type u) [Group G] : G → Comp G :=
  ProfiniteGrp.ProfiniteCompletion.etaFn (GrpCat.of G)

/-! ### Private Helpers -/

private lemma ne_bot_of_finiteIndex {n : ℕ} (hn : 1 ≤ n) (H : Subgroup (FreeGroup (Fin n)))
    [H.FiniteIndex] : H ≠ ⊥ := fun hbot ↦ by
  have : (⊥ : Subgroup (FreeGroup (Fin n))).FiniteIndex := hbot ▸ inferInstance
  have : Finite (FreeGroup (Fin n) ⧸ (⊥ : Subgroup (FreeGroup (Fin n)))) :=
    Subgroup.finite_quotient_of_finiteIndex
  have : Finite (FreeGroup (Fin n)) := Finite.of_equiv _ QuotientGroup.quotientBot.toEquiv
  have : Infinite (FreeGroup (Fin n)) := Infinite.of_injective
    (fun k : ℤ ↦ FreeGroup.of ⟨0, hn⟩ ^ k) fun a b h ↦ by
      have hab := congrArg (FreeGroup.expSum ⟨0, hn⟩) h; simpa [FreeGroup.expSum_zpow] using hab
  exact not_finite (FreeGroup (Fin n))

private lemma normal_of_commutator_le {G : Type*} [Group G] {H : Subgroup G}
    (hcomm : commutator G ≤ H) : H.Normal :=
  ⟨fun n hn g ↦ by
    have hc : ⁅g, n⁆ ∈ commutator G := by
      rw [commutator_def]
      exact Subgroup.commutator_mem_commutator (Subgroup.mem_top g) (Subgroup.mem_top n)
    simpa [commutatorElement_def, mul_assoc] using H.mul_mem (hcomm hc) hn⟩

private lemma normal_completionClosure {G : Type u} [Group G] (N : Subgroup G) [N.Normal] :
    (completionClosure N).toSubgroup.Normal := by
  rw [completionClosure_toSubgroup]; constructor; intro x hx g
  have hcont : Continuous (fun p : Comp G × Comp G ↦ p.1 * p.2 * p.1⁻¹) :=
    (continuous_fst.mul continuous_snd).mul continuous_fst.inv
  have hg : g ∈ closure (Set.range (etaF G)) := by
    rw [(ProfiniteGrp.ProfiniteCompletion.denseRange (G := GrpCat.of G)).closure_range]; trivial
  have hprod : (g, x) ∈ closure ((Set.range (etaF G)) ×ˢ (N.map (etaH G) : Set (Comp G))) := by
    rw [closure_prod_eq]; exact ⟨hg, hx⟩
  refine closure_mono ?_ (image_closure_subset_closure_image hcont ⟨(g, x), hprod, rfl⟩)
  rintro _ ⟨⟨a, b⟩, ⟨⟨c, rfl⟩, hy⟩, rfl⟩; rw [SetLike.mem_coe, Subgroup.mem_map] at hy
  rcases hy with ⟨n, hn, rfl⟩; refine ⟨c * n * c⁻¹, ‹N.Normal›.conj_mem n hn c, ?_⟩
  change etaH G (c * n * c⁻¹) = etaH G c * etaH G n * (etaH G c)⁻¹; simp

private lemma completionClosure_map_continuousHom {G : Type u} [Group G] {Q : Type*} [Group Q]
    [TopologicalSpace Q] [DiscreteTopology Q] (K : Subgroup G) (π : Comp G →ₜ* Q) :
    (completionClosure K).toSubgroup.map π.toMonoidHom = K.map (π.toMonoidHom.comp (etaH G)) := by
  apply le_antisymm
  · rw [Subgroup.map_le_iff_le_comap, completionClosure_toSubgroup]
    refine Subgroup.topologicalClosure_minimal _ ?_ ((isClosed_discrete _).preimage π.continuous)
    rintro _ ⟨k, hk, rfl⟩; exact ⟨k, hk, rfl⟩
  · rintro _ ⟨k, hk, rfl⟩; rw [completionClosure_toSubgroup]
    exact ⟨etaF G k, Subgroup.le_topologicalClosure _ ⟨k, hk, rfl⟩, rfl⟩

private noncomputable def completionClosureQuotientEquiv {G : Type u} [Group G]
    (N : Subgroup G) [N.Normal] [N.FiniteIndex] :
    have _ : (completionClosure N).toSubgroup.Normal := normal_completionClosure N
    (G ⧸ N) ≃* (Comp G ⧸ (completionClosure N).toSubgroup) := by
  have _ : (completionClosure N).toSubgroup.Normal := normal_completionClosure N
  have hopen := isOpen_completionClosure N
  let q : G →* (Comp G ⧸ (completionClosure N).toSubgroup) :=
    (QuotientGroup.mk' (completionClosure N).toSubgroup).comp (etaH G)
  have hker : q.ker = N := by
    ext g; simp only [q, MonoidHom.mem_ker, MonoidHom.comp_apply, QuotientGroup.mk'_apply,
      QuotientGroup.eq_one_iff, completionClosure_toSubgroup]
    exact SetLike.ext_iff.mp ((Subgroup.isSeparable_iff_comap_topologicalClosure_eq N).mp
      (Subgroup.IsSeparable.of_finiteIndex N)) g
  have hsurj : Function.Surjective q := fun y ↦ by
    obtain ⟨z, rfl⟩ := QuotientGroup.mk_surjective y
    let U : Set (Comp G) := (fun w ↦ z⁻¹ * w) ⁻¹' ((completionClosure N).toSubgroup : Set (Comp G))
    obtain ⟨_, hmem, x, rfl⟩ :=
      (ProfiniteGrp.ProfiniteCompletion.denseRange (G := GrpCat.of G)).inter_open_nonempty
        U (hopen.preimage (continuous_const_mul z⁻¹)) ⟨z, show z⁻¹ * z ∈
          ((completionClosure N).toSubgroup : Set (Comp G)) from by
            rw [inv_mul_cancel]; exact Subgroup.one_mem _⟩
    refine ⟨x, ?_⟩; change QuotientGroup.mk (etaF G x) = QuotientGroup.mk z; rw [QuotientGroup.eq]
    simpa using (completionClosure N).toSubgroup.inv_mem hmem
  exact (QuotientGroup.quotientMulEquivOfEq hker.symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective q hsurj)

private lemma finiteIndex_comap_abPiHom {n : ℕ} (M : Submodule ℤ (Fin n → ℤ))
    [M.toAddSubgroup.FiniteIndex] :
    (M.toAddSubgroup.toSubgroup.comap (FreeGroup.abPiHom n)).FiniteIndex := by
  rw [Subgroup.finiteIndex_iff,
    Subgroup.index_comap_of_surjective _ (FreeGroup.abPiHom_surjective n),
    AddSubgroup.index_toSubgroup]
  exact AddSubgroup.index_ne_zero

/-! ### 1. Classification Above `[F_n, F_n]` (`thm:above-commutator`, `cor:count`) -/

/-- **Theorem `thm:above-commutator` (`main.tex:1229-1279`)**: every nontrivial finitely generated
subgroup `H ≤ F_n` containing `[F_n, F_n]` is setwise profinitely rigid, and its measure class
coincides with its `Aut(F_n)`-orbit and with subgroups containing `[F_n, F_n]` having the same
Smith normal form invariants. -/
theorem isSetwiseProfinitelyRigid_of_commutator_le {n : ℕ} {H : Subgroup (FreeGroup (Fin n))}
    (hne : H ≠ ⊥) (hH : H.FG) (hcomm : commutator (FreeGroup (Fin n)) ≤ H) :
    H.FiniteIndex ∧ IsSetwiseProfinitelyRigid H ∧
      ∀ L : Subgroup (FreeGroup (Fin n)), L.FG →
        ((∃ α : H ≃* L, AreMeasureEquivalent α) ↔
          ∃ φ : MulAut (FreeGroup (Fin n)), H.map φ.toMonoidHom = L) ∧
        ((∃ φ : MulAut (FreeGroup (Fin n)), H.map φ.toMonoidHom = L) ↔
          commutator (FreeGroup (Fin n)) ≤ L ∧
            (abSubmodule H).snfChain = (abSubmodule L).snfChain) := by
  have hN : H.Normal := normal_of_commutator_le hcomm
  have hfi : H.FiniteIndex := IsFreeGroup.finiteIndex_of_fg_of_normal hH hN hne
  have hbridge : ∀ L : Subgroup (FreeGroup (Fin n)),
      (∃ φ : MulAut (FreeGroup (Fin n)), H.map φ.toMonoidHom = L) ↔
        commutator (FreeGroup (Fin n)) ≤ L ∧
          (abSubmodule H).snfChain = (abSubmodule L).snfChain := fun L ↦ by
    constructor
    · rintro ⟨φ, rfl⟩
      have hc : (commutator (FreeGroup (Fin n))).Characteristic := inferInstance
      refine ⟨((Subgroup.characteristic_iff_map_eq.mp hc) φ) ▸ Subgroup.map_mono hcomm, ?_⟩
      rw [abSubmodule_map_aut, Submodule.snfChain_map_glInt]
    · rintro ⟨hLcomm, hsnf⟩; obtain ⟨γ, hγ⟩ := Submodule.exists_glInt_map_eq_of_snfChain_eq hsnf
      obtain ⟨φ, -, hmap⟩ := FreeGroup.exists_aut_map_comap_addSubgroup γ; refine ⟨φ, ?_⟩
      have hγ_add : (abSubmodule H).toAddSubgroup.map
          (γ : Matrix (Fin n) (Fin n) ℤ).mulVecLin.toAddMonoidHom =
          (abSubmodule L).toAddSubgroup := by rw [← hγ]; rfl
      have hres := hmap (abSubmodule H).toAddSubgroup
      rw [comap_abSubmodule_eq hcomm, hγ_add, comap_abSubmodule_eq hLcomm] at hres; exact hres
  have hmeq_iff : ∀ L : Subgroup (FreeGroup (Fin n)), L.FG →
      ((∃ α : H ≃* L, AreMeasureEquivalent α) ↔
        ∃ φ : MulAut (FreeGroup (Fin n)), H.map φ.toMonoidHom = L) := fun L hL ↦ by
    constructor
    · rintro ⟨α, hα⟩
      obtain ⟨Θ, hΘ⟩ :=
        (areMeasureEquivalent_iff_exists_continuousMulEquiv_completion hH hL α).mp hα
      have hc_inv : (completionClosure (commutator (FreeGroup (Fin n)))).toSubgroup.map
          Θ.toMulEquiv.toMonoidHom =
            (completionClosure (commutator (FreeGroup (Fin n)))).toSubgroup := by
        rw [commutator_eq_verbalSubgroup]; exact completionClosure_verbalSubgroup_map_aut _ Θ
      have hLcomm : commutator (FreeGroup (Fin n)) ≤ L := by
        have hcl_comm : (completionClosure (commutator (FreeGroup (Fin n)))).toSubgroup ≤
            (completionClosure L).toSubgroup := by
          rw [completionClosure_eq_map_of_hΘ α Θ hΘ, ← hc_inv, completionClosure_toSubgroup,
            completionClosure_toSubgroup]
          exact Subgroup.map_mono (Subgroup.topologicalClosure_mono (Subgroup.map_mono hcomm))
        have hsep := (Subgroup.isSeparable_iff_comap_topologicalClosure_eq L).mp
          (IsFreeGroup.isSeparable_of_fg L hL)
        rw [← completionClosure_toSubgroup] at hsep
        intro x hx; rw [← hsep, Subgroup.mem_comap]
        exact hcl_comm (by
          rw [completionClosure_toSubgroup]; exact Subgroup.le_topologicalClosure _ ⟨x, hx, rfl⟩)
      exact (hbridge L).mpr ⟨hLcomm, (snfChain_map_abPiHom_eq_of_areMeasureEquivalent hH hL hα).1⟩
    · rintro ⟨φ, rfl⟩
      exact ⟨Subgroup.equivMapOfInjective H φ.toMonoidHom (fun _ _ h ↦ φ.injective h),
        areMeasureEquivalent_restrict_mulAut φ H⟩
  refine ⟨hfi, (isSetwiseProfinitelyRigid_iff H).mpr fun L hL h ↦ (hmeq_iff L hL).mp h,
    fun L hL ↦ ⟨hmeq_iff L hL, hbridge L⟩⟩

/-- **Corollary `cor:count` (`main.tex:1281-1302`), part 1**: for `1 ≤ n` and finite-index
subgroups `H, L ≤ F_n` containing `[F_n, F_n]`, measure equivalence, same invariant factors, and
same `Aut(F_n)`-orbit coincide. -/
theorem measureClass_above_commutator_iff_snfChain_eq {n : ℕ} (hn : 1 ≤ n)
    {H L : Subgroup (FreeGroup (Fin n))} [H.FiniteIndex] [L.FiniteIndex]
    (hH : commutator (FreeGroup (Fin n)) ≤ H) (hL : commutator (FreeGroup (Fin n)) ≤ L) :
    ((∃ α : H ≃* L, AreMeasureEquivalent α) ↔ (abSubmodule H).snfChain = (abSubmodule L).snfChain) ∧
    ((abSubmodule H).snfChain = (abSubmodule L).snfChain ↔
      ∃ φ : MulAut (FreeGroup (Fin n)), H.map φ.toMonoidHom = L) := by
  have hres := (isSetwiseProfinitelyRigid_of_commutator_le (ne_bot_of_finiteIndex hn H)
    (subgroup_fg_of_finiteIndex H) hH).2.2 L (subgroup_fg_of_finiteIndex L)
  exact ⟨⟨fun h ↦ (hres.2.mp (hres.1.mp h)).2, fun h ↦ hres.1.mpr (hres.2.mpr ⟨hL, h⟩)⟩,
    ⟨fun h ↦ hres.2.mpr ⟨hL, h⟩, fun h ↦ (hres.2.mp h).2⟩⟩

/-- Measure-equivalence setoid on index-`m` subgroups of `F_n` containing `[F_n, F_n]`. -/
def measureClassSetoid (n m : ℕ) :
    Setoid { H : Subgroup (FreeGroup (Fin n)) // commutator (FreeGroup (Fin n)) ≤ H ∧
      H.index = m } where
  r H L := ∃ α : H.1 ≃* L.1, AreMeasureEquivalent α
  iseqv :=
    { refl := fun _ ↦
        ⟨MulEquiv.refl _, (PaperLib.Subgroup.sameSubgroupMeasures_iff _).mpr fun _ _ _ _ ↦ rfl⟩
      symm := fun ⟨α, hα⟩ ↦ ⟨α.symm, areMeasureEquivalent_symm hα⟩
      trans := fun ⟨α, hα⟩ ⟨β, hβ⟩ ↦ ⟨α.trans β, areMeasureEquivalent_comp hα hβ⟩ }

@[simp]
theorem measureClassSetoid_iff {n m : ℕ}
    {H L : { H : Subgroup (FreeGroup (Fin n)) //
      commutator (FreeGroup (Fin n)) ≤ H ∧ H.index = m }} :
    (measureClassSetoid n m).r H L ↔ ∃ α : H.1 ≃* L.1, AreMeasureEquivalent α := Iff.rfl

/-- **Corollary `cor:count` (`main.tex:1281-1302`), part 2**: for `1 ≤ n` and `0 < m`, the number
of measure-equivalence classes of index-`m` subgroups of `F_n` containing `[F_n, F_n]` equals the
number of invariant-factor chains of length at most `n` and product `m`. -/
theorem card_measureClasses_index_eq {n m : ℕ} (hn : 1 ≤ n) (hm : 0 < m) :
    Nat.card (_root_.Quotient (measureClassSetoid n m)) =
      Nat.card { d : List ℕ // AddCommGroup.IsInvariantFactorChain d ∧ d.prod = m ∧
        d.length ≤ n } := by
  let S := { H : Subgroup (FreeGroup (Fin n)) // commutator (FreeGroup (Fin n)) ≤ H ∧ H.index = m }
  let T := { M : Submodule ℤ (Fin n → ℤ) // M.toAddSubgroup.index = m }
  let eST : S ≃ T :=
    { toFun := fun H ↦ ⟨abSubmodule H.1, by rw [abSubmodule_index_eq H.2.1, H.2.2]⟩
      invFun := fun M ↦ ⟨M.1.toAddSubgroup.toSubgroup.comap (FreeGroup.abPiHom n),
        by rw [← FreeGroup.ker_abPiHom n]; intro x hx; rw [Subgroup.mem_comap,
          MonoidHom.mem_ker.mp hx]
           exact Subgroup.one_mem _,
        by rw [Subgroup.index_comap_of_surjective _ (FreeGroup.abPiHom_surjective n),
          AddSubgroup.index_toSubgroup]; exact M.2⟩
      left_inv := fun H ↦ Subtype.ext (comap_abSubmodule_eq H.2.1)
      right_inv := fun M ↦ Subtype.ext (abSubmodule_comap_eq M.1) }
  have hrel : ∀ H L : S, (measureClassSetoid n m).r H L ↔
      (Submodule.glIntOrbitSetoid n m).r (eST H) (eST L) := fun H L ↦ by
    have _ : H.1.FiniteIndex := Subgroup.finiteIndex_iff.mpr (by rw [H.2.2]; exact hm.ne')
    have _ : L.1.FiniteIndex := Subgroup.finiteIndex_iff.mpr (by rw [L.2.2]; exact hm.ne')
    rw [measureClassSetoid_iff, Submodule.glIntOrbitSetoid_iff,
      (measureClass_above_commutator_iff_snfChain_eq hn H.2.1 L.2.1).1,
      ← Submodule.snfChain_eq_iff_exists_glInt_map_eq]; dsimp [eST]; rfl
  let eQ : _root_.Quotient (measureClassSetoid n m) ≃
      _root_.Quotient (Submodule.glIntOrbitSetoid n m) :=
    Equiv.ofBijective (_root_.Quotient.lift (fun H ↦ _root_.Quotient.mk _ (eST H))
      fun _ _ h ↦ _root_.Quotient.sound ((hrel _ _).mp h))
      ⟨fun q₁ q₂ hq ↦ _root_.Quotient.inductionOn₂ q₁ q₂
          (fun _ _ h ↦ _root_.Quotient.sound ((hrel _ _).mpr (_root_.Quotient.exact h))) hq,
        fun q ↦ _root_.Quotient.inductionOn q fun M ↦ ⟨_root_.Quotient.mk _ (eST.symm M), by simp⟩⟩
  let eC : { c : List ℕ // AddCommGroup.IsInvariantFactorChain c ∧ c.length ≤ n ∧ c.prod = m } ≃
      { d : List ℕ // AddCommGroup.IsInvariantFactorChain d ∧ d.prod = m ∧ d.length ≤ n } :=
    Equiv.subtypeEquivRight fun _ ↦ ⟨fun ⟨a, b, c⟩ ↦ ⟨a, c, b⟩, fun ⟨a, b, c⟩ ↦ ⟨a, c, b⟩⟩
  exact Nat.card_congr
    ((eQ.trans (Submodule.glIntOrbitQuotientEquivInvariantFactorChain n m hm)).trans eC)

private lemma snfChain_eq_replicate_append_prime {n p : ℕ} (hp : Nat.Prime p)
    {M : Submodule ℤ (Fin n → ℤ)} (hM : M.toAddSubgroup.index = p) :
    1 ≤ n ∧ M.snfChain = List.replicate (n - 1) 1 ++ [p] := by
  have _ : M.toAddSubgroup.FiniteIndex :=
    AddSubgroup.finiteIndex_iff.mpr (by rw [hM]; exact hp.ne_zero)
  have hlen : M.snfChain.length = n := M.snfChain_length_eq_of_finiteIndex
  have hprod : M.snfChain.prod = p := by rw [← M.index_eq_prod_snfChain, hM]
  have hn : 1 ≤ n := by
    by_contra h0; have hn0 : n = 0 := by omega
    have hnil : M.snfChain = [] := List.eq_nil_of_length_eq_zero (by omega)
    rw [hnil, List.prod_nil] at hprod; exact hp.ne_one hprod.symm
  let dSub : { d : List ℕ // (∀ x ∈ d, 0 < x) ∧ d.IsChain (· ∣ ·) ∧ d.length = n ∧ d.prod = p } :=
    ⟨M.snfChain, fun _ hx ↦ M.pos_of_mem_snfChain hx, M.isChain_dvd_snfChain, hlen, hprod⟩
  let cSub := Submodule.snfChainEquivInvariantFactorChain n p dSub
  have hc_prod : cSub.1.prod = p := cSub.2.2.2; have hch_c := cSub.2.1
  have hc_eq : cSub.1 = [p] := by
    rcases hc : cSub.1 with _ | ⟨a, _ | ⟨b, t⟩⟩
    · rw [hc, List.prod_nil] at hc_prod; exact absurd hc_prod.symm hp.ne_one
    · rw [hc, List.prod_singleton] at hc_prod; rw [hc_prod]
    · have ha1 : 1 < a := hch_c.one_lt (hc ▸ List.mem_cons_self)
      have hb1 : 1 < b := hch_c.one_lt (hc ▸ List.mem_cons_of_mem _ List.mem_cons_self)
      have htp : 1 ≤ t.prod := List.one_le_prod_of_one_le fun x hx ↦
        (hch_c.one_lt (hc ▸ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx))).le
      have had : a ∣ p := hc_prod ▸ ⟨b * t.prod, by rw [hc, List.prod_cons, List.prod_cons]⟩
      have hbd : b ∣ p := hc_prod ▸ ⟨a * t.prod, by rw [hc, List.prod_cons, List.prod_cons]; ring⟩
      have hge : p * p ≤ a * (b * t.prod) := by
        rw [(hp.eq_one_or_self_of_dvd a had).resolve_left ha1.ne',
          (hp.eq_one_or_self_of_dvd b hbd).resolve_left hb1.ne']
        exact Nat.mul_le_mul_left p (Nat.le_mul_of_pos_right p htp)
      rw [← List.prod_cons, ← List.prod_cons, ← hc, hc_prod] at hge
      have hp2 := hp.two_le; nlinarith
  have hsymm :=
    congrArg Subtype.val ((Submodule.snfChainEquivInvariantFactorChain n p).symm_apply_apply dSub)
  rw [Submodule.snfChainEquivInvariantFactorChain_symm_apply, hc_eq] at hsymm
  exact ⟨hn, by simpa [dSub] using hsymm.symm⟩

/-! ### 2. Index-2 Comparison Remark, Measure-Detected Equivalence, and Class Size -/

/-- **Unlabelled Remark (`main.tex:1304-1316`)**: for `2 ≤ n`, `H = π⁻¹(2ℤ ⊕ ℤ^{n-1})` has index `2`
and is neither characteristic nor profinitely characteristic, yet is setwise profinitely rigid with
measure class of size `2 ^ n - 1` (consisting of all index-`2` subgroups). -/
theorem remark_above_commutator_vs_measure_detected {n : ℕ} (hn : 2 ≤ n) :
    let φ₀ : (Fin n → ℤ) →ₗ[ℤ] ZMod 2 :=
      { toFun := fun v ↦ (v ⟨0, by omega⟩ : ZMod 2)
        map_add' := fun _ _ ↦ by simp
        map_smul' := fun c x ↦ by simp }
    let H : Subgroup (FreeGroup (Fin n)) :=
      (LinearMap.ker φ₀).toAddSubgroup.toSubgroup.comap (FreeGroup.abPiHom n)
    H.index = 2 ∧ ¬ H.Characteristic ∧ ¬ IsProfinitelyCharacteristic H ∧
      IsSetwiseProfinitelyRigid H ∧
      Nat.card { L : Subgroup (FreeGroup (Fin n)) // ∃ α : H ≃* L, AreMeasureEquivalent α } =
        2 ^ n - 1 := by
  let φ₀ : (Fin n → ℤ) →ₗ[ℤ] ZMod 2 :=
    { toFun := fun v ↦ (v ⟨0, by omega⟩ : ZMod 2)
      map_add' := fun _ _ ↦ by simp
      map_smul' := fun c x ↦ by simp }
  let H := (LinearMap.ker φ₀).toAddSubgroup.toSubgroup.comap (FreeGroup.abPiHom n)
  have hφ₀_surj : Function.Surjective φ₀.toAddMonoidHom := fun z ↦ by
    let i0 : Fin n := ⟨0, by omega⟩
    obtain ⟨k, rfl⟩ := ZMod.intCast_surjective z; refine ⟨Pi.single i0 k, ?_⟩
    change ((Pi.single i0 k : Fin n → ℤ) i0 : ZMod 2) = _; simp
  have hM₀_idx : (LinearMap.ker φ₀).toAddSubgroup.index = 2 := by
    have hker : (LinearMap.ker φ₀).toAddSubgroup = φ₀.toAddMonoidHom.ker := rfl
    have e := QuotientAddGroup.quotientKerEquivOfSurjective φ₀.toAddMonoidHom hφ₀_surj
    rw [hker, AddSubgroup.index_eq_card, Nat.card_congr e.toEquiv, Nat.card_zmod]
  have hH_idx : H.index = 2 := by
    rw [Subgroup.index_comap_of_surjective _ (FreeGroup.abPiHom_surjective n),
      AddSubgroup.index_toSubgroup, hM₀_idx]
  have hHfi : H.FiniteIndex := Subgroup.finiteIndex_iff.mpr (by rw [hH_idx]; decide)
  have hHfg : H.FG := subgroup_fg_of_finiteIndex H
  have hHcomm : commutator (FreeGroup (Fin n)) ≤ H := commutator_le_of_index_two hH_idx
  have hHne : H ≠ ⊥ := ne_bot_of_finiteIndex (by omega) H
  have hnonchar : ¬ H.Characteristic := (index_two_subgroups_count_and_nonchar hn).2.1 H hH_idx
  have hnonpchar : ¬ IsProfinitelyCharacteristic H := fun hp ↦
    hnonchar (characteristic_and_finiteIndex_of_profinite_invariant hHne hHfg
      ((isProfinitelyCharacteristic_iff H).mp hp).2).1
  have hres := isSetwiseProfinitelyRigid_of_commutator_le hHne hHfg hHcomm
  have e : { L : Subgroup (FreeGroup (Fin n)) // ∃ α : H ≃* L, AreMeasureEquivalent α } ≃
      { L : Subgroup (FreeGroup (Fin n)) // L.index = 2 } :=
    { toFun := fun p ↦ ⟨p.1, by
        obtain ⟨α, hα⟩ := p.2; have hLfg := fg_of_mulEquiv hHfg α
        obtain ⟨hLcomm, hsnf⟩ := (hres.2.2 p.1 hLfg).2.mp ((hres.2.2 p.1 hLfg).1.mp ⟨α, hα⟩)
        have hMfi : (abSubmodule H).toAddSubgroup.FiniteIndex := abSubmodule_finiteIndex hHcomm
        have hMLfi : (abSubmodule p.1).toAddSubgroup.FiniteIndex :=
          (abSubmodule p.1).finiteIndex_iff_snfChain_length_eq.mpr
            (by rw [← hsnf]; exact (abSubmodule H).snfChain_length_eq_of_finiteIndex)
        rw [← abSubmodule_index_eq hLcomm, (abSubmodule p.1).index_eq_prod_snfChain, ← hsnf,
          ← (abSubmodule H).index_eq_prod_snfChain, abSubmodule_index_eq hHcomm, hH_idx]⟩
      invFun := fun p ↦ ⟨p.1, by
        have _ : p.1.FiniteIndex := Subgroup.finiteIndex_iff.mpr (by rw [p.2]; decide)
        have hLcomm := commutator_le_of_index_two p.2
        have hM_H := (snfChain_eq_replicate_append_prime Nat.prime_two
          (by rw [abSubmodule_index_eq hHcomm, hH_idx])).2
        have hM_L := (snfChain_eq_replicate_append_prime Nat.prime_two
          (by rw [abSubmodule_index_eq hLcomm, p.2])).2
        exact (measureClass_above_commutator_iff_snfChain_eq (by omega) hHcomm hLcomm).1.mpr
          (hM_H.trans hM_L.symm)⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }
  refine ⟨hH_idx, hnonchar, hnonpchar, hres.2.1, ?_⟩
  rw [Nat.card_congr e]; exact (index_two_subgroups_count_and_nonchar hn).1

/-- **Theorem `thm:detected-char` (`main.tex:1321-1366`)**: for `1 ≤ n` and a finite-index subgroup
`H ≤ F_n` containing `[F_n, F_n]`, measure detection, profinite characteristicity, ordinary
characteristicity, `GL_n(ℤ)`-invariance of `π(H)`, and `H = F_n^m [F_n, F_n]` (`1 ≤ m`) are
equivalent (and equivalent to constant Smith normal form invariants `d₁ = ⋯ = dₙ`). -/
theorem tfae_measureDetected_above_commutator {n : ℕ} (_hn : 1 ≤ n)
    {H : Subgroup (FreeGroup (Fin n))} [H.FiniteIndex]
    (hcomm : commutator (FreeGroup (Fin n)) ≤ H) :
    List.TFAE
      [ IsMeasureDetected H, IsProfinitelyCharacteristic H, H.Characteristic,
        ∀ γ : Matrix.GeneralLinearGroup (Fin n) ℤ,
          (abSubmodule H).map (γ : Matrix (Fin n) (Fin n) ℤ).mulVecLin = abSubmodule H,
        ∃ m : ℕ, 1 ≤ m ∧ H = modMAbSubgroup n m ] ∧
    ((∃ m : ℕ, 1 ≤ m ∧ H = modMAbSubgroup n m) ↔
      ∃ m : ℕ, 0 < m ∧ (abSubmodule H).snfChain = List.replicate n m) := by
  have hMfi : (abSubmodule H).toAddSubgroup.FiniteIndex := abSubmodule_finiteIndex hcomm
  have h13 : IsMeasureDetected H → H.Characteristic := fun hdet ↦
    Subgroup.characteristic_iff_map_eq.mpr fun φ ↦
      (isMeasureDetected_iff H).mp hdet _ (fg_map_aut (subgroup_fg_of_finiteIndex H) φ)
        ⟨Subgroup.equivMapOfInjective H φ.toMonoidHom (fun _ _ h ↦ φ.injective h),
          areMeasureEquivalent_restrict_mulAut φ H⟩
  have h34 : H.Characteristic → ∀ γ : Matrix.GeneralLinearGroup (Fin n) ℤ,
      (abSubmodule H).map (γ : Matrix (Fin n) (Fin n) ℤ).mulVecLin = abSubmodule H := fun hc γ ↦ by
    obtain ⟨φ, hφ⟩ := FreeGroup.abGLHom_surjective n γ
    rw [← hφ, ← abSubmodule_map_aut φ H, (Subgroup.characteristic_iff_map_eq.mp hc) φ]
  have h45 : (∀ γ : Matrix.GeneralLinearGroup (Fin n) ℤ,
      (abSubmodule H).map (γ : Matrix (Fin n) (Fin n) ℤ).mulVecLin = abSubmodule H) →
      ∃ m : ℕ, 1 ≤ m ∧ H = modMAbSubgroup n m := fun h4 ↦ by
    obtain ⟨m, hm, hmEq⟩ :=
      (Submodule.finiteIndex_glInt_invariant_iff_eq_smul_top (abSubmodule H)).mp h4
    exact ⟨m, hm, by rw [← comap_abSubmodule_eq hcomm, hmEq, modMAbSubgroup_def]⟩
  have h52 : (∃ m : ℕ, 1 ≤ m ∧ H = modMAbSubgroup n m) → IsProfinitelyCharacteristic H := by
    rintro ⟨m, hm, rfl⟩; exact isProfinitelyCharacteristic_modMAbSubgroup hm
  have h21 : IsProfinitelyCharacteristic H → IsMeasureDetected H :=
    fun h2 ↦ (isMeasureDetected_of_isProfinitelyCharacteristic h2).1
  have htfae : List.TFAE
      [ IsMeasureDetected H, IsProfinitelyCharacteristic H, H.Characteristic,
        ∀ γ : Matrix.GeneralLinearGroup (Fin n) ℤ,
          (abSubmodule H).map (γ : Matrix (Fin n) (Fin n) ℤ).mulVecLin = abSubmodule H,
        ∃ m : ℕ, 1 ≤ m ∧ H = modMAbSubgroup n m ] := by
    tfae_have 1 → 3 := h13; tfae_have 3 → 4 := h34; tfae_have 4 → 5 := h45
    tfae_have 5 → 2 := h52; tfae_have 2 → 1 := h21; tfae_finish
  exact ⟨htfae,
    (htfae.out 5 4).trans (Submodule.finiteIndex_glInt_invariant_iff_snfChain_eq_replicate _)⟩

private lemma measure_equiv_comm_snf {n : ℕ} (hn : 1 ≤ n)
    {H L : Subgroup (FreeGroup (Fin n))} [H.FiniteIndex]
    (hcomm : commutator (FreeGroup (Fin n)) ≤ H) (hL : ∃ α : H ≃* L, AreMeasureEquivalent α) :
    commutator (FreeGroup (Fin n)) ≤ L ∧ (abSubmodule H).snfChain = (abSubmodule L).snfChain := by
  obtain ⟨α, hα⟩ := hL
  have hres := (isSetwiseProfinitelyRigid_of_commutator_le (ne_bot_of_finiteIndex hn H)
    (subgroup_fg_of_finiteIndex H) hcomm).2.2 L (fg_of_mulEquiv (subgroup_fg_of_finiteIndex H) α)
  exact hres.2.mp (hres.1.mp ⟨α, hα⟩)

/-- **Corollary `cor:classsize` (`main.tex:1368-1394`)**: the measure class of a finite-index
subgroup `H ≤ F_n` containing `[F_n, F_n]` is in bijection with the sublattices of `ℤⁿ` having
the same invariant factors as `π(H)`. -/
noncomputable def measureClassEquivSnfChainSubmodules {n : ℕ}
    {H : Subgroup (FreeGroup (Fin n))} [H.FiniteIndex]
    (hcomm : commutator (FreeGroup (Fin n)) ≤ H) :
    { L : Subgroup (FreeGroup (Fin n)) // ∃ α : H ≃* L, AreMeasureEquivalent α } ≃
      { M : Submodule ℤ (Fin n → ℤ) // M.snfChain = (abSubmodule H).snfChain } :=
  have hMfi : (abSubmodule H).toAddSubgroup.FiniteIndex := abSubmodule_finiteIndex hcomm
  { toFun := fun p ↦ ⟨abSubmodule p.1, by
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · exact (Subsingleton.elim (abSubmodule p.1) (abSubmodule H)) ▸ rfl
      · exact (measure_equiv_comm_snf hn hcomm p.2).2.symm⟩
    invFun := fun p ↦ ⟨p.1.toAddSubgroup.toSubgroup.comap (FreeGroup.abPiHom n), by
      have _ : p.1.toAddSubgroup.FiniteIndex := p.1.finiteIndex_iff_snfChain_length_eq.mpr
        (by rw [p.2]; exact (abSubmodule H).snfChain_length_eq_of_finiteIndex)
      have _ : (p.1.toAddSubgroup.toSubgroup.comap (FreeGroup.abPiHom n)).FiniteIndex :=
        finiteIndex_comap_abPiHom p.1
      have hLcomm :
          commutator (FreeGroup (Fin n)) ≤
            p.1.toAddSubgroup.toSubgroup.comap (FreeGroup.abPiHom n) := by
        rw [← FreeGroup.ker_abPiHom n]; intro x hx; rw [Subgroup.mem_comap, MonoidHom.mem_ker.mp hx]
        exact Subgroup.one_mem _
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · have hHL : H = p.1.toAddSubgroup.toSubgroup.comap (FreeGroup.abPiHom 0) :=
          Subsingleton.elim _ _
        rw [← hHL]; exact ⟨MulEquiv.refl H,
          (PaperLib.Subgroup.sameSubgroupMeasures_iff _).mpr fun _ _ _ _ ↦ rfl⟩
      · exact (measureClass_above_commutator_iff_snfChain_eq hn hcomm hLcomm).1.mpr
          (by rw [abSubmodule_comap_eq, p.2])⟩
    left_inv := fun p ↦ Subtype.ext (by
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · exact Subsingleton.elim _ _
      · exact comap_abSubmodule_eq (measure_equiv_comm_snf hn hcomm p.2).1)
    right_inv := fun p ↦ Subtype.ext (abSubmodule_comap_eq p.1) }

theorem measureClass_subsingleton_iff {n : ℕ} {H : Subgroup (FreeGroup (Fin n))} [H.FiniteIndex]
    (hcomm : commutator (FreeGroup (Fin n)) ≤ H) :
    Subsingleton { L : Subgroup (FreeGroup (Fin n)) // ∃ α : H ≃* L, AreMeasureEquivalent α } ↔
      ∃ m : ℕ, 0 < m ∧ (abSubmodule H).snfChain = List.replicate n m := by
  have hMfi : (abSubmodule H).toAddSubgroup.FiniteIndex := abSubmodule_finiteIndex hcomm
  rw [(measureClassEquivSnfChainSubmodules hcomm).subsingleton_congr,
    ← Submodule.finiteIndex_glInt_invariant_iff_snfChain_eq_replicate (abSubmodule H)]
  constructor
  · intro hsub γ
    exact congrArg Subtype.val (hsub.elim ⟨_, Submodule.snfChain_map_glInt _ γ⟩ ⟨abSubmodule H,
      rfl⟩)
  · intro hinv; refine ⟨fun ⟨M₁, h₁⟩ ⟨M₂, h₂⟩ ↦ Subtype.ext ?_⟩
    dsimp only
    obtain ⟨γ₁, rfl⟩ := Submodule.exists_glInt_map_eq_of_snfChain_eq h₁.symm
    obtain ⟨γ₂, rfl⟩ := Submodule.exists_glInt_map_eq_of_snfChain_eq h₂.symm; rw [hinv γ₁, hinv γ₂]

theorem card_measureClass_prime_index {n p : ℕ} (hp : Nat.Prime p)
    {H : Subgroup (FreeGroup (Fin n))} (hH : H.index = p)
    (hcomm : commutator (FreeGroup (Fin n)) ≤ H) :
    Nat.card { L : Subgroup (FreeGroup (Fin n)) // ∃ α : H ≃* L, AreMeasureEquivalent α } =
      (p ^ n - 1) / (p - 1) := by
  have _ : H.FiniteIndex := Subgroup.finiteIndex_iff.mpr (by rw [hH]; exact hp.ne_zero)
  have hMfi : (abSubmodule H).toAddSubgroup.FiniteIndex := abSubmodule_finiteIndex hcomm
  have hsnfH := (snfChain_eq_replicate_append_prime hp (by rw [abSubmodule_index_eq hcomm, hH])).2
  have e2 : { M : Submodule ℤ (Fin n → ℤ) // M.snfChain = (abSubmodule H).snfChain } ≃
      { M : Submodule ℤ (Fin n → ℤ) // M.toAddSubgroup.index = p } :=
    { toFun := fun pM ↦ ⟨pM.1, by
        have : pM.1.toAddSubgroup.FiniteIndex := pM.1.finiteIndex_iff_snfChain_length_eq.mpr
          (by rw [pM.2]; exact (abSubmodule H).snfChain_length_eq_of_finiteIndex)
        rw [pM.1.index_eq_prod_snfChain, pM.2, ← (abSubmodule H).index_eq_prod_snfChain,
          abSubmodule_index_eq hcomm, hH]⟩
      invFun := fun pM ↦ ⟨pM.1, (snfChain_eq_replicate_append_prime hp pM.2).2.trans hsnfH.symm⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }
  rw [Nat.card_congr ((measureClassEquivSnfChainSubmodules hcomm).trans e2)]
  exact Submodule.card_index_prime_eq_div hp

/-! ### 3. Verbal Lifting Remark (`main.tex:1398-1408`) -/

/-- **Unlabelled Remark (`main.tex:1398-1408`)**: if `N = V(F_n)` is a finite-index verbal
subgroup of `F_n` such that every automorphism of `F_n / N` lifts to `Aut(F_n)`, then every
subgroup `H` containing `N` is setwise profinitely rigid in `F_n`. -/
theorem isSetwiseProfinitelyRigid_of_verbal_lift {α : Type*} {n : ℕ} (V : Set (FreeGroup α))
    (hNfi : (Group.verbalSubgroup (FreeGroup (Fin n)) V).FiniteIndex)
    (hlift : ∀ ψ : MulAut (FreeGroup (Fin n) ⧸ Group.verbalSubgroup (FreeGroup (Fin n)) V),
      ∃ φ : MulAut (FreeGroup (Fin n)), ∀ x : FreeGroup (Fin n),
        QuotientGroup.mk (φ x) = ψ (QuotientGroup.mk x))
    {H : Subgroup (FreeGroup (Fin n))} (hNH : Group.verbalSubgroup (FreeGroup (Fin n)) V ≤ H) :
    IsSetwiseProfinitelyRigid H := by
  let N := Group.verbalSubgroup (FreeGroup (Fin n)) V
  have hHfi : H.FiniteIndex := Subgroup.finiteIndex_of_le hNH
  have hHfg : H.FG := subgroup_fg_of_finiteIndex H
  rw [isSetwiseProfinitelyRigid_iff]; intro L hL ⟨eHL, hα⟩
  obtain ⟨Θ, hΘ⟩ :=
    (areMeasureEquivalent_iff_exists_continuousMulEquiv_completion hHfg hL eHL).mp hα
  have hcl : (completionClosure L).toSubgroup =
      (completionClosure H).toSubgroup.map Θ.toMulEquiv.toMonoidHom :=
    completionClosure_eq_map_of_hΘ eHL Θ hΘ
  have hNinv : ∀ Ψ : Comp (FreeGroup (Fin n)) ≃ₜ* Comp (FreeGroup (Fin n)),
      (completionClosure N).toSubgroup.map Ψ.toMulEquiv.toMonoidHom =
        (completionClosure N).toSubgroup := fun Ψ ↦ completionClosure_verbalSubgroup_map_aut V Ψ
  have hNL : N ≤ L := by
    have hcl_N : (completionClosure N).toSubgroup ≤ (completionClosure L).toSubgroup := by
      rw [hcl, ← hNinv Θ, completionClosure_toSubgroup, completionClosure_toSubgroup]
      exact Subgroup.map_mono (Subgroup.topologicalClosure_mono (Subgroup.map_mono hNH))
    have hsep := (Subgroup.isSeparable_iff_comap_topologicalClosure_eq L).mp
      (IsFreeGroup.isSeparable_of_fg L hL)
    rw [← completionClosure_toSubgroup] at hsep; intro x hx; rw [← hsep, Subgroup.mem_comap]
    exact hcl_N (by
      rw [completionClosure_toSubgroup]; exact Subgroup.le_topologicalClosure _ ⟨x, hx, rfl⟩)
  let Nhat := (completionClosure N).toSubgroup
  have _ : Nhat.Normal := normal_completionClosure N
  let e : (FreeGroup (Fin n) ⧸ N) ≃* (Comp (FreeGroup (Fin n)) ⧸ Nhat) :=
    completionClosureQuotientEquiv N
  let Θbar : MulAut (Comp (FreeGroup (Fin n)) ⧸ Nhat) :=
    QuotientGroup.congr Nhat Nhat Θ.toMulEquiv (hNinv Θ)
  let ψ : MulAut (FreeGroup (Fin n) ⧸ N) := (e.trans Θbar).trans e.symm
  obtain ⟨φ, hφ⟩ := hlift ψ
  let : TopologicalSpace (FreeGroup (Fin n) ⧸ N) := ⊥
  have : DiscreteTopology (FreeGroup (Fin n) ⧸ N) := ⟨rfl⟩
  have hopen : IsOpen (Nhat : Set (Comp (FreeGroup (Fin n)))) := isOpen_completionClosure N
  let f : Comp (FreeGroup (Fin n)) →* FreeGroup (Fin n) ⧸ N :=
    e.symm.toMonoidHom.comp (QuotientGroup.mk' Nhat)
  have hf_cont : Continuous f := continuous_discrete_rng.mpr fun q ↦
    isOpen_iff_mem_nhds.mpr fun z (hz : f z = q) ↦
      Filter.mem_of_superset ((hopen.preimage (continuous_const_mul z⁻¹)).mem_nhds
        (by change z⁻¹ * z ∈ (Nhat : Set (Comp (FreeGroup (Fin n))))
            rw [inv_mul_cancel]; exact Subgroup.one_mem _)) fun w hw ↦ by
        have hmk : (QuotientGroup.mk' Nhat w : Comp (FreeGroup (Fin n)) ⧸ Nhat) =
            QuotientGroup.mk' Nhat z :=
          QuotientGroup.eq.mpr (by simpa using Nhat.inv_mem hw)
        change f w = q; rw [show f w = f z from congrArg e.symm hmk, hz]
  let π : Comp (FreeGroup (Fin n)) →ₜ* (FreeGroup (Fin n) ⧸ N) := ⟨f, hf_cont⟩
  have hπ_eta : π.toMonoidHom.comp (etaH (FreeGroup (Fin n))) = QuotientGroup.mk' N :=
    MonoidHom.ext fun x ↦ by
      change e.symm (QuotientGroup.mk (etaF (FreeGroup (Fin n)) x)) = QuotientGroup.mk x
      exact e.symm_apply_apply (QuotientGroup.mk x : FreeGroup (Fin n) ⧸ N)
  have hπ_Θ : ∀ g : FreeGroup (Fin n),
      π (Θ (etaF (FreeGroup (Fin n)) g)) = QuotientGroup.mk (φ g) := fun g ↦ by
    change e.symm (QuotientGroup.mk (Θ (etaF (FreeGroup (Fin n)) g))) = QuotientGroup.mk (φ g)
    have hΘbar : QuotientGroup.mk (Θ (etaF (FreeGroup (Fin n)) g)) =
        Θbar (e (QuotientGroup.mk g)) := rfl
    have hψ : e.symm (Θbar (e (QuotientGroup.mk g))) = ψ (QuotientGroup.mk g) := rfl
    rw [hΘbar, hψ, ← hφ g]
  have hπ_Θsymm : ∀ g : FreeGroup (Fin n),
      π (Θ.symm (etaF (FreeGroup (Fin n)) g)) = QuotientGroup.mk (φ.symm g) := fun g ↦ by
    change e.symm (QuotientGroup.mk (Θ.symm (etaF (FreeGroup (Fin n)) g))) =
      QuotientGroup.mk (φ.symm g)
    have hΘbar_s : QuotientGroup.mk (Θ.symm (etaF (FreeGroup (Fin n)) g)) =
        Θbar.symm (e (QuotientGroup.mk g)) := rfl
    have hψ_s : e.symm (Θbar.symm (e (QuotientGroup.mk g))) = ψ.symm (QuotientGroup.mk g) := rfl
    rw [hΘbar_s, hψ_s]; apply ψ.injective
    rw [ψ.apply_symm_apply, ← hφ, φ.apply_symm_apply]
  refine ⟨φ, le_antisymm ?_ ?_⟩
  · rintro _ ⟨h, hh, rfl⟩
    have hmem : π (Θ (etaF (FreeGroup (Fin n)) h)) ∈ L.map (QuotientGroup.mk' N) := by
      rw [← hπ_eta, ← completionClosure_map_continuousHom L π, hcl, Subgroup.mem_map]
      exact ⟨Θ (etaF (FreeGroup (Fin n)) h), ⟨etaF (FreeGroup (Fin n)) h,
        by rw [completionClosure_toSubgroup]
           exact Subgroup.le_topologicalClosure _ ⟨h, hh, rfl⟩, rfl⟩, rfl⟩
    rw [hπ_Θ, Subgroup.mem_map] at hmem; rcases hmem with ⟨l, hl, hlk⟩
    simpa using L.mul_mem hl (hNL ((QuotientGroup.eq).mp hlk))
  · intro l hl
    have hmem : π (Θ.symm (etaF (FreeGroup (Fin n)) l)) ∈ H.map (QuotientGroup.mk' N) := by
      rw [← hπ_eta, ← completionClosure_map_continuousHom H π, Subgroup.mem_map]
      refine ⟨Θ.symm (etaF (FreeGroup (Fin n)) l), ?_, rfl⟩
      have hl' : etaF (FreeGroup (Fin n)) l ∈ (completionClosure L).toSubgroup := by
        rw [completionClosure_toSubgroup]; exact Subgroup.le_topologicalClosure _ ⟨l, hl, rfl⟩
      rw [hcl, Subgroup.mem_map] at hl'; rcases hl' with ⟨z, hz, hzl⟩
      exact (show Θ.symm (etaF (FreeGroup (Fin n)) l) = z by
        rw [← hzl]; change Θ.symm (Θ z) = z; exact Θ.symm_apply_apply z) ▸ hz
    rw [hπ_Θsymm, Subgroup.mem_map] at hmem; rcases hmem with ⟨h, hh, hhk⟩
    exact ⟨φ.symm l, by simpa using H.mul_mem hh (hNH ((QuotientGroup.eq).mp hhk)),
      φ.apply_symm_apply l⟩

end Papers.arxiv_2602_12815
