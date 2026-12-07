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

public import PaperLib.Combinatorics.SimpleGraph.Chordal.Defs
public import Papers.arxiv_2607_04231.AdmissibleSubgraphRegularity

import Mathlib.Combinatorics.SimpleGraph.Basic
import TauCeti.Combinatorics.SimpleGraph.CycleGraph

/-!
# Depth of Symbolic Powers of Cover Ideals via Ordered Alternating Paths

This module formalizes the main theorems and open conjecture of Hang, Tam, and Vu
(`arXiv:2607.04231v1`) in Lean under standard Lean axioms:

1. **Upper bound for arbitrary graphs (`depth_quotientIdealObj_coverIdeal_minimalSymbolicPow_le`)**:
   for every finite simple graph `G` with `G.edgeSet.Nonempty` and `t ≥ 1`,
   `depth (S / J(G)^{(t)}) ≤ |V| - 1 - orderedAlternatingNumber G t`.
2. **Exact depth formula for forests
   (`depth_quotientIdealObj_coverIdeal_minimalSymbolicPow_eq_of_isAcyclic`)**:
   when `G` is a forest (`G.IsAcyclic`), equality holds:
   `depth (S / J(G)^{(t)}) = |V| - 1 - orderedAlternatingNumber G t`.
3. **Ordinary powers of cover ideals of forests
   (`depth_quotientIdealObj_coverIdeal_pow_eq_of_isAcyclic`)**:
   for every finite forest `T` with `T.edgeSet.Nonempty` and `t ≥ 1`,
   `depth (S / J(T)^t) = |V| - 1 - max { |M| | T.IsMatchingSet M ∧ ℓ(M) ≤ 2t - 1 }`.
4. **Weakly chordal graphs and open conjecture (`IsWeaklyChordal`,
   `WeaklyChordalCoverDepthConjecture`)**:
   canonical `Prop` statement predicting `depth (S / J(G)^{(t)}) = |V| - 1 - α_t(G)` for every
   weakly chordal graph `G` and every `t ≥ 1`, together with chordal and forest membership
   (`IsChordal.isWeaklyChordal`, `IsAcyclic.isWeaklyChordal`) and separation benchmarks on
   `cycleGraph 4` and `cycleGraph 5`.
5. **Concrete depth witnesses on `pathGraph 4` (`P₄`) over `ℚ`**:
   `depth (ℚ[x₀,x₁,x₂,x₃] / J(P₄)^{(1)}) = 2` and `depth (ℚ[x₀,x₁,x₂,x₃] / J(P₄)^{(2)}) = 1`.

## Source correspondence

- `depth_quotientIdealObj_coverIdeal_minimalSymbolicPow_le`,
  `depth_quotientIdealObj_coverIdeal_minimalSymbolicPow_eq_of_isAcyclic` — Theorem 1.3 of
  `Depth_Powers_Cover_Tree.tex`
  (`arXiv:2607.04231v1`).
- `orderedAlternatingNumber_eq_sSup_isMatchingSet_of_isAcyclic`,
  `depth_quotientIdealObj_coverIdeal_pow_eq_of_isAcyclic` — Corollary 2.12 of
  `Depth_Powers_Cover_Tree.tex`
  (`arXiv:2607.04231v1`).
- `IsWeaklyChordal`, `WeaklyChordalCoverDepthConjecture` — Conjecture 2.13 of
  `Depth_Powers_Cover_Tree.tex` (`arXiv:2607.04231v1`).

## Formalization Notes

The standing assumption of `Depth_Powers_Cover_Tree.tex` (Section 2.2, line 192) that `G` has no
isolated vertices is replaced by the strictly weaker sharp condition `G.edgeSet.Nonempty` (which
holds for every nonempty graph with no isolated vertices, extends the results to graphs with
isolated vertices whenever `E(G)` is nonempty, and avoids the degenerate edge-empty case where
`J(G) = S` and `S / J(G)^{(t)} = 0`). The standing `1 ≤ t` condition is also stated explicitly
in Corollary 2.12 (`depth_quotientIdealObj_coverIdeal_pow_eq_of_isAcyclic`).
-/

public section

open scoped BigOperators DirectSum

namespace Papers.arxiv_2607_04231

open CategoryTheory TauCeti

universe u

/-! ### 1. Main depth bounds and exact formulas on forests -/

section MainTheorems

attribute [local instance] mvPolynomialGradedAlgebra

private lemma isAcyclic_fromEdgeSet_matching {V : Type*} {M : Set (Sym2 V)}
    (hM : ∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁ ≠ e₂ → Disjoint (e₁ : Set V) e₂) :
    (SimpleGraph.fromEdgeSet M).IsAcyclic := by
  intro v p hp
  have hlen3 : 3 ≤ p.length := hp.three_le_length
  cases p with
  | nil => simp at hlen3
  | @cons _ w _ h01 p1 =>
      cases p1 with
      | nil => simp at hlen3
      | @cons _ u _ h12 _ =>
          have he01 : s(v, w) ∈ M := ((SimpleGraph.fromEdgeSet_adj M).mp h01).1
          have he12 : s(w, u) ∈ M := ((SimpleGraph.fromEdgeSet_adj M).mp h12).1
          have hne_e : s(v, w) ≠ s(w, u) := by
            have hnodup := hp.isTrail.edges_nodup
            simp only [SimpleGraph.Walk.edges_cons, List.nodup_cons] at hnodup
            exact fun h ↦ hnodup.1 (h ▸ List.mem_cons_self)
          have hdisj := hM _ he01 _ he12 hne_e
          rw [Set.disjoint_left] at hdisj
          exact hdisj (Sym2.mem_mk_right _ _) (Sym2.mem_mk_left _ _)

private lemma inducedMatchingNumber_fromEdgeSet_matching {V : Type*} [Fintype V]
    {M : Finset (Sym2 V)}
    (hM : ∀ e₁ ∈ (M : Set (Sym2 V)), ∀ e₂ ∈ (M : Set (Sym2 V)),
      e₁ ≠ e₂ → Disjoint (e₁ : Set V) e₂)
    (hloopless : ∀ e ∈ (M : Set (Sym2 V)), ¬ e.IsDiag) :
    inducedMatchingNumber (SimpleGraph.fromEdgeSet (M : Set (Sym2 V))) = M.card := by
  classical
  let H := SimpleGraph.fromEdgeSet (M : Set (Sym2 V))
  have hH_edges : H.edgeSet = (M : Set (Sym2 V)) := by
    rw [SimpleGraph.edgeSet_fromEdgeSet, sdiff_eq_left, Set.disjoint_left]
    exact fun e heM hediag ↦ hloopless e heM hediag
  have hM_ind : H.IsInducedMatching (M : Set (Sym2 V)) := by
    rw [SimpleGraph.isInducedMatching_iff]
    refine ⟨fun e he ↦ by rwa [hH_edges], ?_⟩
    intro e₁ he₁ e₂ he₂ hne u hu v hv
    have hdisj := hM _ he₁ _ he₂ hne
    rw [Set.disjoint_left] at hdisj
    refine ⟨fun huv ↦ hdisj hu (huv ▸ hv), fun hadj ↦ ?_⟩
    have huv_in : s(u, v) ∈ (M : Set (Sym2 V)) :=
      ((SimpleGraph.fromEdgeSet_adj (M : Set (Sym2 V))).mp hadj).1
    by_cases h1 : s(u, v) = e₁
    · subst h1
      exact hdisj (Sym2.mem_mk_right u v) hv
    · have hdisj' := hM _ huv_in _ he₁ h1
      rw [Set.disjoint_left] at hdisj'
      exact hdisj' (Sym2.mem_mk_left u v) hu
  refine le_antisymm ?_ (card_le_inducedMatchingNumber hM_ind)
  rw [inducedMatchingNumber_def]
  refine Finset.sup_le fun N hN ↦ ?_
  have hN_ind : H.IsInducedMatching (N : Set (Sym2 V)) := (Finset.mem_filter.mp hN).2
  refine Finset.card_le_card fun e he ↦ ?_
  have heH := hN_ind.subset_edgeSet (Finset.mem_coe.mpr he)
  rwa [hH_edges, Finset.mem_coe] at heH

private lemma exists_isInducedMatching_card_eq {V : Type*} [Fintype V] (H : SimpleGraph V) :
    ∃ M : Finset (Sym2 V), H.IsInducedMatching (M : Set (Sym2 V)) ∧
      M.card = inducedMatchingNumber H := by
  classical
  let s := Finset.univ.filter fun M : Finset (Sym2 V) ↦ H.IsInducedMatching (M : Set (Sym2 V))
  have hempty : ∅ ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ ∅, by simp⟩
  obtain ⟨M, hMs, hmax⟩ := s.exists_max_image Finset.card ⟨∅, hempty⟩
  refine ⟨M, (Finset.mem_filter.mp hMs).2, le_antisymm ?_ ?_⟩
  · rw [inducedMatchingNumber_def]
    exact Finset.le_sup (f := Finset.card) hMs
  · rw [inducedMatchingNumber_def]
    exact Finset.sup_le fun N hN ↦ hmax N hN

/-- Upper bound on the depth of symbolic powers of cover ideals for arbitrary graphs: for any
finite simple graph `G` on `V` with `G.edgeSet.Nonempty` and any `t ≥ 1`,
`depth (S / J(G)^{(t)}) ≤ |V| - 1 - orderedAlternatingNumber G t`. -/
theorem depth_quotientIdealObj_coverIdeal_minimalSymbolicPow_le
    {V k : Type u} [Field k] [Fintype V]
    (G : SimpleGraph V) (hE : G.edgeSet.Nonempty) {t : ℕ} (ht : 1 ≤ t) :
    (MvPolynomial.idealOfVars V k).depth
        (GradedModuleCat.toModuleCat.obj
          (quotientIdealObj V k ((G.coverIdeal k).minimalSymbolicPow t)
            (isHomogeneous_ideal_of_isMonomialIdeal V k
              (isMonomialIdeal_coverIdeal_minimalSymbolicPow G t)))) ≤
      ((Fintype.card V - 1 - orderedAlternatingNumber G t : ℕ) : ℕ∞) := by
  classical
  obtain ⟨M, hM_ord, hM_len, hM_card⟩ :=
    exists_isOrderedMatching_card_eq_orderedAlternatingNumber G t
  have hα_pos : 1 ≤ orderedAlternatingNumber G t :=
    one_le_orderedAlternatingNumber_of_edgeSet_nonempty ht hE
  have hM_ne : M.Nonempty := Finset.card_pos.mp (by omega)
  let H : SimpleGraph V := SimpleGraph.fromEdgeSet (M : Set (Sym2 V))
  have hH_adm : IsAdmissibleSubgraph G t H :=
    isAdmissibleSubgraph_of_isOrderedMatching_alternatingLength_le ht hM_ord hM_len
  have hM_match := hM_ord.isMatchingSet
  have hH_acyc : H.IsAcyclic := isAcyclic_fromEdgeSet_matching hM_match.2
  have hH_E : H.edgeSet.Nonempty := by
    obtain ⟨e, he⟩ := hM_ne
    refine ⟨e, ?_⟩
    rw [SimpleGraph.edgeSet_fromEdgeSet]
    exact ⟨Finset.mem_coe.mpr he,
      G.not_isDiag_of_mem_edgeSet (hM_match.1 (Finset.mem_coe.mpr he))⟩
  have hH_reg : polyReg (ofIdealObj V k (H.edgeIdeal k) (isHomogeneous_edgeIdeal k H)) =
      (((1 + orderedAlternatingNumber G t : ℕ) : ℤ) : WithBot ℤ) := by
    rw [polyReg_ofIdealObj_edgeIdeal_of_isAcyclic (isHomogeneous_edgeIdeal k H) hH_acyc hH_E,
      inducedMatchingNumber_fromEdgeSet_matching hM_match.2
        (fun e he ↦ G.not_isDiag_of_mem_edgeSet (hM_match.1 he)), hM_card]
    norm_cast
  let S_adm : Set (WithBot ℤ) :=
    { r : WithBot ℤ | ∃ H' : SimpleGraph V, IsAdmissibleSubgraph G t H' ∧
      r = polyReg (ofIdealObj V k (H'.edgeIdeal k) (isHomogeneous_edgeIdeal k H')) }
  have hS_bdd : BddAbove S_adm :=
    ((Set.finite_range fun H' : SimpleGraph V ↦
      polyReg (ofIdealObj V k (H'.edgeIdeal k) (isHomogeneous_edgeIdeal k H'))).subset
      (by rintro _ ⟨H', _, rfl⟩; exact ⟨H', rfl⟩)).bddAbove
  have hpd_map := polyPd_quotientIdealObj_coverIdeal_minimalSymbolicPow_eq_sSup (k := k) G ht
  have hle_sSup : (((1 + orderedAlternatingNumber G t : ℕ) : ℤ) : WithBot ℤ) ≤ sSup S_adm := by
    rw [← hH_reg]
    exact le_csSup hS_bdd ⟨H, hH_adm, rfl⟩
  rw [← hpd_map] at hle_sSup
  let I := (G.coverIdeal k).minimalSymbolicPow t
  have hI_hom := isHomogeneous_ideal_of_isMonomialIdeal V k
    (isMonomialIdeal_coverIdeal_minimalSymbolicPow G t)
  let Q := quotientIdealObj V k I hI_hom
  have hItop : I ≠ ⊤ := by
    intro htop
    have h1 : (1 : MvPolynomial V k) ∈ I := htop ▸ Submodule.mem_top
    rw [mem_coverIdeal_minimalSymbolicPow_iff] at h1
    obtain ⟨e, he⟩ := hE
    induction e using Sym2.ind with
    | _ u w =>
        have hle := h1 0 (by simp) u w he
        simp at hle
        omega
  have : Nontrivial Q := Ideal.Quotient.nontrivial_iff.mpr hItop
  have hab := TauCeti.polyPd_add_depth_eq_card Q
  cases hp : polyPd Q with
  | bot => rw [hp] at hle_sSup; exact absurd hle_sSup (by simp)
  | coe p =>
      rw [hp] at hle_sSup
      have hp_ge : ((1 + orderedAlternatingNumber G t : ℕ) : ℤ) ≤ (p : ℤ) :=
        WithBot.coe_le_coe.mp hle_sSup
      rw [hp] at hab
      have hab' : (p : ℕ∞) + (MvPolynomial.idealOfVars V k).depth
          (GradedModuleCat.toModuleCat.obj Q) = Fintype.card V :=
        WithBot.coe_eq_coe.mp hab
      cases hdep : (MvPolynomial.idealOfVars V k).depth (GradedModuleCat.toModuleCat.obj Q) with
      | top => rw [hdep, add_top] at hab'; exact absurd hab' (ENat.top_ne_natCast _)
      | coe m =>
          rw [hdep] at hab'
          have hsum : p + m = Fintype.card V := ENat.natCast_inj.mp (by norm_cast at hab' ⊢)
          exact ENat.natCast_le_natCast.mpr (by omega)

/-- Exact formula for the depth of symbolic powers of cover ideals of forests: for any finite
forest `G` (`G.IsAcyclic`) on `V` with `G.edgeSet.Nonempty` and any `t ≥ 1`,
`depth (S / J(G)^{(t)}) = |V| - 1 - orderedAlternatingNumber G t`. -/
theorem depth_quotientIdealObj_coverIdeal_minimalSymbolicPow_eq_of_isAcyclic
    {V k : Type u} [Field k] [Fintype V]
    (G : SimpleGraph V) (hG : G.IsAcyclic) (hE : G.edgeSet.Nonempty) {t : ℕ} (ht : 1 ≤ t) :
    (MvPolynomial.idealOfVars V k).depth
        (GradedModuleCat.toModuleCat.obj
          (quotientIdealObj V k ((G.coverIdeal k).minimalSymbolicPow t)
            (isHomogeneous_ideal_of_isMonomialIdeal V k
              (isMonomialIdeal_coverIdeal_minimalSymbolicPow G t)))) =
      ((Fintype.card V - 1 - orderedAlternatingNumber G t : ℕ) : ℕ∞) := by
  classical
  let S_adm : Set (WithBot ℤ) :=
    { r : WithBot ℤ | ∃ H : SimpleGraph V, IsAdmissibleSubgraph G t H ∧
      r = polyReg (ofIdealObj V k (H.edgeIdeal k) (isHomogeneous_edgeIdeal k H)) }
  have hS_bdd : BddAbove S_adm :=
    ((Set.finite_range fun H' : SimpleGraph V ↦
      polyReg (ofIdealObj V k (H'.edgeIdeal k) (isHomogeneous_edgeIdeal k H'))).subset
      (by rintro _ ⟨H', _, rfl⟩; exact ⟨H', rfl⟩)).bddAbove
  obtain ⟨M₀, hM₀_ord, hM₀_len, hM₀_card⟩ :=
    exists_isOrderedMatching_card_eq_orderedAlternatingNumber G t
  have hα_pos : 1 ≤ orderedAlternatingNumber G t :=
    one_le_orderedAlternatingNumber_of_edgeSet_nonempty ht hE
  have hM₀_ne : M₀.Nonempty := Finset.card_pos.mp (by omega)
  let H₀ : SimpleGraph V := SimpleGraph.fromEdgeSet (M₀ : Set (Sym2 V))
  have hH₀_adm : IsAdmissibleSubgraph G t H₀ :=
    isAdmissibleSubgraph_of_isOrderedMatching_alternatingLength_le ht hM₀_ord hM₀_len
  have hM₀_match := hM₀_ord.isMatchingSet
  have hH₀_acyc : H₀.IsAcyclic := isAcyclic_fromEdgeSet_matching hM₀_match.2
  have hH₀_E : H₀.edgeSet.Nonempty := by
    obtain ⟨e, he⟩ := hM₀_ne
    refine ⟨e, ?_⟩
    rw [SimpleGraph.edgeSet_fromEdgeSet]
    exact ⟨Finset.mem_coe.mpr he,
      G.not_isDiag_of_mem_edgeSet (hM₀_match.1 (Finset.mem_coe.mpr he))⟩
  have hH₀_reg : polyReg (ofIdealObj V k (H₀.edgeIdeal k) (isHomogeneous_edgeIdeal k H₀)) =
      (((1 + orderedAlternatingNumber G t : ℕ) : ℤ) : WithBot ℤ) := by
    rw [polyReg_ofIdealObj_edgeIdeal_of_isAcyclic (isHomogeneous_edgeIdeal k H₀) hH₀_acyc hH₀_E,
      inducedMatchingNumber_fromEdgeSet_matching hM₀_match.2
        (fun e he ↦ G.not_isDiag_of_mem_edgeSet (hM₀_match.1 he)), hM₀_card]
    norm_cast
  have hsSup_eq : sSup S_adm = (((1 + orderedAlternatingNumber G t : ℕ) : ℤ) : WithBot ℤ) := by
    refine le_antisymm (csSup_le ⟨_, ⟨H₀, hH₀_adm, rfl⟩⟩ ?_) ?_
    · rintro _ ⟨H, hH_adm, rfl⟩
      have hH_le : H ≤ G := by
        obtain ⟨a, rfl⟩ := hH_adm
        exact fun _ _ huw ↦ huw.1
      have hH_acyc : H.IsAcyclic := hG.anti hH_le
      by_cases hH_E : H.edgeSet.Nonempty
      · rw [polyReg_ofIdealObj_edgeIdeal_of_isAcyclic (isHomogeneous_edgeIdeal k H) hH_acyc hH_E]
        obtain ⟨M, hM_ind, hM_card⟩ := exists_isInducedMatching_card_eq H
        have hM_ord : IsOrderedMatching G (M : Set (Sym2 V)) :=
          IsInducedMatching.isOrderedMatching_of_isAdmissibleSubgraph hH_adm hM_ind
        have hM_len : alternatingLength G (M : Set (Sym2 V)) ≤ ((2 * t - 1 : ℕ) : ℕ∞) :=
          IsInducedMatching.alternatingLength_le_of_isAdmissibleSubgraph hH_adm hM_ind
        have hM_le : inducedMatchingNumber H ≤ orderedAlternatingNumber G t := by
          rw [← hM_card]; exact le_orderedAlternatingNumber hM_ord hM_len
        exact_mod_cast (by omega : 1 + inducedMatchingNumber H ≤ 1 + orderedAlternatingNumber G t)
      · rw [Set.not_nonempty_iff_eq_empty, SimpleGraph.edgeSet_eq_empty] at hH_E
        subst hH_E
        have hbot : (⊥ : SimpleGraph V).edgeIdeal k = ⊥ := SimpleGraph.edgeIdeal_bot k
        have hsub : Subsingleton (ofIdealObj V k ((⊥ : SimpleGraph V).edgeIdeal k)
            (isHomogeneous_edgeIdeal k ⊥)) := by
          rw [subsingleton_iff]
          intro ⟨x, hx⟩ ⟨y, hy⟩
          rw [hbot, Submodule.mem_bot] at hx hy
          exact Subtype.ext (hx.trans hy.symm)
        rw [(TauCeti.polyReg_eq_bot_iff _).mpr hsub]
        exact bot_le
    · rw [← hH₀_reg]
      exact le_csSup hS_bdd ⟨H₀, hH₀_adm, rfl⟩
  have hthm := (depth_quotientIdealObj_coverIdeal_minimalSymbolicPow (k := k) G hE ht hsSup_eq).2
  have hsub : Fintype.card V - (1 + orderedAlternatingNumber G t) =
      Fintype.card V - 1 - orderedAlternatingNumber G t := by omega
  rwa [hsub] at hthm

/-- For any finite forest `T` (`T.IsAcyclic`) and `t : ℕ`, `orderedAlternatingNumber T t` equals
the maximum cardinality of an ordinary matching `M` of `T` with
`alternatingLength T M ≤ 2 * t - 1`. -/
theorem orderedAlternatingNumber_eq_sSup_isMatchingSet_of_isAcyclic
    {V : Type*} [Fintype V] {T : SimpleGraph V} (hT : T.IsAcyclic) (t : ℕ) :
    orderedAlternatingNumber T t =
      sSup { r : ℕ | ∃ M : Finset (Sym2 V),
        T.IsMatchingSet (M : Set (Sym2 V)) ∧
          alternatingLength T (M : Set (Sym2 V)) ≤ ((2 * t - 1 : ℕ) : ℕ∞) ∧
          r = M.card } := by
  classical
  let S_m : Set ℕ := { r : ℕ | ∃ M : Finset (Sym2 V),
    T.IsMatchingSet (M : Set (Sym2 V)) ∧
      alternatingLength T (M : Set (Sym2 V)) ≤ ((2 * t - 1 : ℕ) : ℕ∞) ∧
      r = M.card }
  have hbdd : BddAbove S_m := ⟨Fintype.card (Sym2 V), by
    rintro _ ⟨M, _, _, rfl⟩; exact M.card_le_univ⟩
  refine le_antisymm ?_ ?_
  · obtain ⟨M, hM_ord, hM_len, hM_card⟩ :=
      exists_isOrderedMatching_card_eq_orderedAlternatingNumber T t
    rw [← hM_card]
    exact le_csSup hbdd ⟨M, hM_ord.isMatchingSet, hM_len, rfl⟩
  · refine csSup_le ⟨0, ⟨∅, by simp, by simp, rfl⟩⟩ ?_
    rintro _ ⟨M, hM_match, hM_len, rfl⟩
    exact le_orderedAlternatingNumber (IsAcyclic.isOrderedMatching_of_isMatchingSet hT hM_match)
      hM_len

/-- Exact depth formula for ordinary powers of the cover ideal of a forest: for any finite forest
`T` (`T.IsAcyclic`) on `V` with `T.edgeSet.Nonempty` and any `t ≥ 1`, ordinary and symbolic powers
of `J(T)` coincide and
`depth (S / J(T)^t) = |V| - 1 - max { |M| | T.IsMatchingSet M ∧ ℓ(M) ≤ 2t - 1 }`. -/
theorem depth_quotientIdealObj_coverIdeal_pow_eq_of_isAcyclic
    {V k : Type u} [Field k] [Fintype V]
    (T : SimpleGraph V) (hT : T.IsAcyclic) (hE : T.edgeSet.Nonempty) {t : ℕ} (ht : 1 ≤ t) :
    (MvPolynomial.idealOfVars V k).depth
        (GradedModuleCat.toModuleCat.obj
          (quotientIdealObj V k ((T.coverIdeal k) ^ t)
            (isHomogeneous_ideal_of_isMonomialIdeal V k
              (by rw [← coverIdeal_minimalSymbolicPow_eq_pow_of_isAcyclic hT t];
                  exact isMonomialIdeal_coverIdeal_minimalSymbolicPow T t)))) =
      ((Fintype.card V - 1 -
          sSup { r : ℕ | ∃ M : Finset (Sym2 V),
            T.IsMatchingSet (M : Set (Sym2 V)) ∧
              alternatingLength T (M : Set (Sym2 V)) ≤ ((2 * t - 1 : ℕ) : ℕ∞) ∧
              r = M.card } : ℕ) : ℕ∞) := by
  have hcongr : quotientIdealObj V k ((T.coverIdeal k) ^ t)
        (isHomogeneous_ideal_of_isMonomialIdeal V k
          (by rw [← coverIdeal_minimalSymbolicPow_eq_pow_of_isAcyclic hT t];
              exact isMonomialIdeal_coverIdeal_minimalSymbolicPow T t)) =
      quotientIdealObj V k ((T.coverIdeal k).minimalSymbolicPow t)
        (isHomogeneous_ideal_of_isMonomialIdeal V k
          (isMonomialIdeal_coverIdeal_minimalSymbolicPow T t)) := by
    congr 1
    exact (coverIdeal_minimalSymbolicPow_eq_pow_of_isAcyclic hT t).symm
  rw [hcongr, depth_quotientIdealObj_coverIdeal_minimalSymbolicPow_eq_of_isAcyclic T hT hE ht,
    orderedAlternatingNumber_eq_sSup_isMatchingSet_of_isAcyclic hT t]

end MainTheorems

/-! ### 2. Weakly chordal graphs and open depth conjecture -/

section WeaklyChordalConjecture

/-- A simple graph `G` is **weakly chordal** (Hayward, 1985) if neither `G` nor its complement `Gᶜ`
contains a chordless simple cycle of length at least `5`. -/
def IsWeaklyChordal {V : Type*} (G : SimpleGraph V) : Prop :=
  (∀ ⦃u : V⦄ ⦃c : G.Walk u u⦄, c.IsCycle → 5 ≤ c.length → ¬ c.IsChordless) ∧
    (∀ ⦃u : V⦄ ⦃c : Gᶜ.Walk u u⦄, c.IsCycle → 5 ≤ c.length → ¬ c.IsChordless)

/-- Definitional expansion of `IsWeaklyChordal`. -/
lemma isWeaklyChordal_def {V : Type*} (G : SimpleGraph V) :
    IsWeaklyChordal G =
      ((∀ ⦃u : V⦄ ⦃c : G.Walk u u⦄, c.IsCycle → 5 ≤ c.length → ¬ c.IsChordless) ∧
        (∀ ⦃u : V⦄ ⦃c : Gᶜ.Walk u u⦄, c.IsCycle → 5 ≤ c.length → ¬ c.IsChordless)) := by
  unfold IsWeaklyChordal
  rfl

/-- Logical characterization of `IsWeaklyChordal`. -/
theorem isWeaklyChordal_iff {V : Type*} {G : SimpleGraph V} :
    IsWeaklyChordal G ↔
      (∀ ⦃u : V⦄ ⦃c : G.Walk u u⦄, c.IsCycle → 5 ≤ c.length → ¬ c.IsChordless) ∧
        (∀ ⦃u : V⦄ ⦃c : Gᶜ.Walk u u⦄, c.IsCycle → 5 ≤ c.length → ¬ c.IsChordless) := by
  rw [isWeaklyChordal_def]

/-- Graph complementation preserves weak chordality. -/
theorem IsWeaklyChordal.compl {V : Type*} {G : SimpleGraph V} (h : IsWeaklyChordal G) :
    IsWeaklyChordal Gᶜ := by
  rw [isWeaklyChordal_iff] at h ⊢
  refine ⟨h.2, ?_⟩
  rw [compl_compl]
  exact h.1

/-- Weak chordality is self-dual under graph complementation. -/
@[simp]
theorem isWeaklyChordal_compl_iff {V : Type*} (G : SimpleGraph V) :
    IsWeaklyChordal Gᶜ ↔ IsWeaklyChordal G :=
  ⟨fun h ↦ by have hc := h.compl; rwa [compl_compl] at hc, IsWeaklyChordal.compl⟩

private def embeddingCycleGraphOfChordless {V : Type*} {H : SimpleGraph V} {u : V}
    {c : H.Walk u u} (hc : c.IsCycle) (hcl : c.IsChordless) :
    SimpleGraph.cycleGraph c.length ↪g H where
  toFun i := c.getVert i.val
  inj' _ _ hij := Fin.ext <| hc.getVert_injOn' (by simp; omega) (by simp; omega) hij
  map_rel_iff' {i j} := by
    have h3 : 3 ≤ c.length := hc.three_le_length
    have key {a b : Fin c.length} (hab : (b - a).val = 1) :
        H.Adj (c.getVert a) (c.getVert b) := by
      rcases Nat.lt_or_ge b.val a.val with hlt | hge
      · rw [Fin.coe_sub_iff_lt.mpr (Fin.lt_def.mpr hlt)] at hab
        rw [show a.val = c.length - 1 by omega, show b.val = 0 by omega,
          SimpleGraph.Walk.getVert_zero]
        exact c.adj_penultimate hc.not_nil
      · rw [Fin.sub_val_of_le (Fin.le_def.mpr hge)] at hab
        exact (show b.val = a.val + 1 by omega) ▸ c.adj_getVert_succ a.isLt
    refine ⟨fun hadj ↦ ?_,
      fun hcg ↦ (SimpleGraph.cycleGraph_adj'.mp hcg).elim (fun h ↦ (key h).symm) key⟩
    obtain ⟨k, hk, heq⟩ := c.mk_mem_edges_iff_exists.mp
      (hcl.mem_edges (c.getVert_mem_support i.val) (c.getVert_mem_support j.val) hadj)
    have step {a b : Fin c.length} (ha : c.getVert k = c.getVert a.val)
        (hb : c.getVert (k + 1) = c.getVert b.val) : (b - a).val = 1 := by
      have hka : k = a.val := hc.getVert_injOn' (by simp; omega) (by simp; omega) ha
      rw [hka] at hb
      by_cases hlast : a.val + 1 = c.length
      · rw [hlast, c.getVert_length] at hb
        have hb0 : 0 = b.val := hc.getVert_injOn' (by simp) (by simp; omega)
          (c.getVert_zero.trans hb)
        rw [Fin.coe_sub_iff_lt.mpr (Fin.lt_def.mpr (by omega))]; omega
      · have hb1 : a.val + 1 = b.val := hc.getVert_injOn' (by simp; omega) (by simp; omega) hb
        rw [Fin.sub_val_of_le (Fin.le_def.mpr (by omega))]; omega
    exact SimpleGraph.cycleGraph_adj'.mpr ((Sym2.eq_iff.mp heq).elim
      (fun ⟨hi, hj⟩ ↦ .inr (step hi hj)) (fun ⟨hj, hi⟩ ↦ .inl (step hj hi)))

private lemma not_compl_cycleGraph_embedding_of_isChordal {V : Type*} {G : SimpleGraph V}
    (hG : G.IsChordal) {m : ℕ} (hm : 5 ≤ m) (fc : (SimpleGraph.cycleGraph m)ᶜ ↪g G) :
    False := by
  have hno := SimpleGraph.isChordal_iff_forall_isEmpty_cycleGraph_embedding.mp hG
  by_cases hm5 : m = 5
  · subst hm5
    let f5 : Fin 5 → Fin 5 := ![0, 2, 4, 1, 3]
    let g5 : SimpleGraph.cycleGraph 5 ↪g (SimpleGraph.cycleGraph 5)ᶜ :=
      { toFun := f5
        inj' := fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all [f5]
        map_rel_iff' := @fun i j ↦ by
          change (SimpleGraph.cycleGraph 5)ᶜ.Adj (f5 i) (f5 j) ↔
            (SimpleGraph.cycleGraph 5).Adj i j
          fin_cases i <;> fin_cases j <;> decide }
    exact (hno 5 (by omega)).false (g5.trans fc)
  · have hm6 : 6 ≤ m := by omega
    have adj_small {a b : Fin m} (ha : a.val ≤ 4) (hb : b.val ≤ 4) :
        (SimpleGraph.cycleGraph m).Adj a b ↔ a.val + 1 = b.val ∨ b.val + 1 = a.val := by
      rcases lt_trichotomy a.val b.val with hlt | heq | hgt
      · rw [SimpleGraph.cycleGraph_adj',
          Fin.coe_sub_iff_lt.mpr (Fin.lt_def.mpr hlt),
          Fin.sub_val_of_le (Fin.le_def.mpr hlt.le)]
        omega
      · have hab : a = b := Fin.ext heq
        subst hab
        simp
      · rw [SimpleGraph.cycleGraph_adj',
          Fin.sub_val_of_le (Fin.le_def.mpr hgt.le),
          Fin.coe_sub_iff_lt.mpr (Fin.lt_def.mpr hgt)]
        omega
    let idx : Fin 4 → Fin m :=
      ![⟨0, by omega⟩, ⟨3, by omega⟩, ⟨1, by omega⟩, ⟨4, by omega⟩]
    let g4 : SimpleGraph.cycleGraph 4 ↪g (SimpleGraph.cycleGraph m)ᶜ :=
      { toFun := idx
        inj' := fun i j hij ↦ by
          fin_cases i <;> fin_cases j <;> simp_all [idx, Fin.ext_iff]
        map_rel_iff' := @fun i j ↦ by
          change (SimpleGraph.cycleGraph m)ᶜ.Adj (idx i) (idx j) ↔
            (SimpleGraph.cycleGraph 4).Adj i j
          have hi : (idx i).val ≤ 4 := by fin_cases i <;> simp [idx]
          have hj : (idx j).val ≤ 4 := by fin_cases j <;> simp [idx]
          rw [SimpleGraph.compl_adj, adj_small hi hj, ne_eq, Fin.ext_iff]
          fin_cases i <;> fin_cases j <;> (dsimp [idx]; decide) }
    exact (hno 4 (by omega)).false (g4.trans fc)

/-- Every chordal graph is weakly chordal. -/
theorem IsChordal.isWeaklyChordal {V : Type*} {G : SimpleGraph V} (hG : G.IsChordal) :
    IsWeaklyChordal G := by
  rw [isWeaklyChordal_iff]
  refine ⟨fun _ _ hc hlen ↦ hG hc (by omega), fun u c hc hlen hcl ↦ ?_⟩
  let f : SimpleGraph.cycleGraph c.length ↪g Gᶜ := embeddingCycleGraphOfChordless hc hcl
  let fc : (SimpleGraph.cycleGraph c.length)ᶜ ↪g G :=
    { toFun := f
      inj' := f.injective
      map_rel_iff' := @fun i j ↦ by
        simp only [Function.Embedding.coeFn_mk]
        rw [SimpleGraph.compl_adj, ← f.injective.ne_iff, ← f.map_adj_iff,
          ← SimpleGraph.compl_adj, compl_compl] }
  exact not_compl_cycleGraph_embedding_of_isChordal hG hlen fc

/-- Every acyclic simple graph (forest) is weakly chordal. -/
theorem IsAcyclic.isWeaklyChordal {V : Type*} {G : SimpleGraph V} (hG : G.IsAcyclic) :
    IsWeaklyChordal G :=
  IsChordal.isWeaklyChordal hG.isChordal

/-- Every simple graph on at most `4` vertices is weakly chordal. -/
theorem isWeaklyChordal_of_card_le_four {V : Type*} [Fintype V]
    (hV : Fintype.card V ≤ 4) (G : SimpleGraph V) :
    IsWeaklyChordal G := by
  classical
  have hno : ∀ (H : SimpleGraph V) {u : V} {c : H.Walk u u},
      c.IsCycle → 5 ≤ c.length → False := by
    intro H u c hc hlen
    have hnodup : c.support.tail.Nodup := hc.support_nodup
    have hcard : c.support.tail.toFinset.card ≤ Fintype.card V := Finset.card_le_univ _
    rw [List.toFinset_card_of_nodup hnodup] at hcard
    have htail : c.support.tail.length = c.length := by
      rw [List.length_tail, c.length_support]
      simp
    omega
  exact ⟨fun _ _ hc hlen _ ↦ hno G hc hlen, fun _ _ hc hlen _ ↦ hno Gᶜ hc hlen⟩

/-- Positive benchmark: the `4`-cycle `SimpleGraph.cycleGraph 4` is weakly chordal (yet not a
forest or chordal graph). -/
theorem isWeaklyChordal_cycleGraph_four : IsWeaklyChordal (SimpleGraph.cycleGraph 4) :=
  isWeaklyChordal_of_card_le_four (by decide) _

/-- Negative benchmark: the `5`-cycle `SimpleGraph.cycleGraph 5` is not weakly chordal. -/
theorem not_isWeaklyChordal_cycleGraph_five : ¬ IsWeaklyChordal (SimpleGraph.cycleGraph 5) := by
  intro hwc
  have hc : (SimpleGraph.cycleGraph.cycle 2).IsCycle := SimpleGraph.cycleGraph.isCycle_cycle
  have hlen : 5 ≤ (SimpleGraph.cycleGraph.cycle 2).length := by simp
  refine hwc.1 hc hlen ?_
  rw [SimpleGraph.Walk.isChordless_iff_forall_mem_edges]
  intro u v _ _ hadj
  have hmem_add : ∀ x : Fin 5, s(x, x + 1) ∈ (SimpleGraph.cycleGraph.cycle 2).edges := by
    intro x
    rw [SimpleGraph.Walk.mk_mem_edges_iff_exists]
    fin_cases x
    · refine ⟨4, by simp, ?_⟩
      rw [SimpleGraph.cycleGraph.getVert_cycle (by omega),
        SimpleGraph.cycleGraph.getVert_cycle (by omega)]
      decide
    · refine ⟨3, by simp, ?_⟩
      rw [SimpleGraph.cycleGraph.getVert_cycle (by omega),
        SimpleGraph.cycleGraph.getVert_cycle (by omega)]
      decide
    · refine ⟨2, by simp, ?_⟩
      rw [SimpleGraph.cycleGraph.getVert_cycle (by omega),
        SimpleGraph.cycleGraph.getVert_cycle (by omega)]
      decide
    · refine ⟨1, by simp, ?_⟩
      rw [SimpleGraph.cycleGraph.getVert_cycle (by omega),
        SimpleGraph.cycleGraph.getVert_cycle (by omega)]
      decide
    · refine ⟨0, by simp, ?_⟩
      rw [SimpleGraph.cycleGraph.getVert_cycle (by omega),
        SimpleGraph.cycleGraph.getVert_cycle (by omega)]
      decide
  rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj hadj with rfl | rfl
  · exact hmem_add u
  · rw [Sym2.eq_swap]; exact hmem_add v

/-- Open conjecture on weakly chordal graphs: for every finite weakly chordal graph `G` on `V`
with `G.edgeSet.Nonempty` and every `t ≥ 1`,
`depth (S / J(G)^{(t)}) = |V| - 1 - orderedAlternatingNumber G t`. -/
def WeaklyChordalCoverDepthConjecture.{w} : Prop :=
  ∀ (V k : Type w) [Field k] [Fintype V]
    (G : SimpleGraph V), IsWeaklyChordal G → G.edgeSet.Nonempty →
    ∀ (t : ℕ), 1 ≤ t →
      (MvPolynomial.idealOfVars V k).depth
          (GradedModuleCat.toModuleCat.obj
            (quotientIdealObj V k ((G.coverIdeal k).minimalSymbolicPow t)
              (isHomogeneous_ideal_of_isMonomialIdeal V k
                (isMonomialIdeal_coverIdeal_minimalSymbolicPow G t)))) =
        ((Fintype.card V - 1 - orderedAlternatingNumber G t : ℕ) : ℕ∞)

/-- Definitional expansion of `WeaklyChordalCoverDepthConjecture`. -/
lemma weaklyChordalCoverDepthConjecture_def.{w} :
    WeaklyChordalCoverDepthConjecture.{w} =
      ∀ (V k : Type w) [Field k] [Fintype V]
        (G : SimpleGraph V), IsWeaklyChordal G → G.edgeSet.Nonempty →
        ∀ (t : ℕ), 1 ≤ t →
          (MvPolynomial.idealOfVars V k).depth
              (GradedModuleCat.toModuleCat.obj
                (quotientIdealObj V k ((G.coverIdeal k).minimalSymbolicPow t)
                   (isHomogeneous_ideal_of_isMonomialIdeal V k
                    (isMonomialIdeal_coverIdeal_minimalSymbolicPow G t)))) =
            ((Fintype.card V - 1 - orderedAlternatingNumber G t : ℕ) : ℕ∞) := by
  unfold WeaklyChordalCoverDepthConjecture
  rfl

/-- Logical characterization of `WeaklyChordalCoverDepthConjecture`. -/
@[simp]
theorem weaklyChordalCoverDepthConjecture_iff.{w} :
    WeaklyChordalCoverDepthConjecture.{w} ↔
      ∀ (V k : Type w) [Field k] [Fintype V]
        (G : SimpleGraph V), IsWeaklyChordal G → G.edgeSet.Nonempty →
        ∀ (t : ℕ), 1 ≤ t →
          (MvPolynomial.idealOfVars V k).depth
              (GradedModuleCat.toModuleCat.obj
                (quotientIdealObj V k ((G.coverIdeal k).minimalSymbolicPow t)
                  (isHomogeneous_ideal_of_isMonomialIdeal V k
                    (isMonomialIdeal_coverIdeal_minimalSymbolicPow G t)))) =
            ((Fintype.card V - 1 - orderedAlternatingNumber G t : ℕ) : ℕ∞) := by
  rw [weaklyChordalCoverDepthConjecture_def]

end WeaklyChordalConjecture

/-! ### 3. Concrete depth witnesses on `pathGraph 4` over `ℚ` -/

section DepthWitnesses

/-- Concrete witness on `P₄ = SimpleGraph.pathGraph 4` over `ℚ` at `t = 1`:
`depth (ℚ[x₀, x₁, x₂, x₃] / J(P₄)^{(1)}) = 2`. -/
theorem depth_quotientIdealObj_coverIdeal_minimalSymbolicPow_pathGraph_four_one :
    (MvPolynomial.idealOfVars (Fin 4) ℚ).depth
        (GradedModuleCat.toModuleCat.obj
          (quotientIdealObj (Fin 4) ℚ
            (((SimpleGraph.pathGraph 4).coverIdeal ℚ).minimalSymbolicPow 1)
            (isHomogeneous_ideal_of_isMonomialIdeal (Fin 4) ℚ
              (isMonomialIdeal_coverIdeal_minimalSymbolicPow (SimpleGraph.pathGraph 4) 1)))) =
      2 := by
  have hedge : (SimpleGraph.pathGraph 4).edgeSet.Nonempty :=
    ⟨s((0 : Fin 4), (1 : Fin 4)), by simp [SimpleGraph.pathGraph_adj]⟩
  rw [depth_quotientIdealObj_coverIdeal_minimalSymbolicPow_eq_of_isAcyclic
      (SimpleGraph.pathGraph 4) (SimpleGraph.isAcyclic_pathGraph 4) hedge le_rfl,
    orderedAlternatingNumber_pathGraph_four_one_eq_one, Fintype.card_fin]
  rfl

/-- Concrete witness on `P₄ = SimpleGraph.pathGraph 4` over `ℚ` at `t = 2`:
`depth (ℚ[x₀, x₁, x₂, x₃] / J(P₄)^{(2)}) = 1`. -/
theorem depth_quotientIdealObj_coverIdeal_minimalSymbolicPow_pathGraph_four_two :
    (MvPolynomial.idealOfVars (Fin 4) ℚ).depth
        (GradedModuleCat.toModuleCat.obj
          (quotientIdealObj (Fin 4) ℚ
            (((SimpleGraph.pathGraph 4).coverIdeal ℚ).minimalSymbolicPow 2)
            (isHomogeneous_ideal_of_isMonomialIdeal (Fin 4) ℚ
              (isMonomialIdeal_coverIdeal_minimalSymbolicPow (SimpleGraph.pathGraph 4) 2)))) =
      1 := by
  have hedge : (SimpleGraph.pathGraph 4).edgeSet.Nonempty :=
    ⟨s((0 : Fin 4), (1 : Fin 4)), by simp [SimpleGraph.pathGraph_adj]⟩
  rw [depth_quotientIdealObj_coverIdeal_minimalSymbolicPow_eq_of_isAcyclic
      (SimpleGraph.pathGraph 4) (SimpleGraph.isAcyclic_pathGraph 4) hedge (by omega),
    orderedAlternatingNumber_pathGraph_four_two_eq_two, Fintype.card_fin]
  rfl

end DepthWitnesses

end Papers.arxiv_2607_04231

end
