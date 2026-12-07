module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sawyer Jack Robertson, "Mixing Times of
   Switch Chains via High-Dimensional Expansion", arXiv:2610.09506 (v1),
   https://arxiv.org/abs/2610.09506v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.EdgeSwitch
public import Papers.arxiv_2610_09506.SimplicialMixing

/-!
# Classical Switch Chain and Spectral Comparison with the Simplicial Chain

This module formalizes the classical two-edge switch chain $\mathbf{S}$ on labelled realizations
of a graphical degree sequence, its bridge to `SimpleGraph.edgeSwitch`, and its Dirichlet energy
and spectral gap comparison with the simplicial two-edge chain $\mathbf{P}_2$ from Section 6 of
`v4.tex` (`arXiv:2610.09506v1`).

## Main declarations

- `Papers.arxiv_2610_09506.disjointEdgePairCount`,
  `Papers.arxiv_2610_09506.disjointEdgePairs`,
  `Papers.arxiv_2610_09506.card_disjointEdgePairs_eq`.
- `Papers.arxiv_2610_09506.classicalSwitchChain`,
  `Papers.arxiv_2610_09506.classicalSwitchChain_edgeSwitch_eq`.
- `Papers.arxiv_2610_09506.classical_simplicial_comparison`,
  `Papers.arxiv_2610_09506.classical_switch_eigenvalue`.

## Source correspondence

- `v4.tex` (`arXiv:2610.09506v1`):
  - Section 6:
    `disjointEdgePairCount`, `classicalSwitchChain`, `classicalSwitchChain_edgeSwitch_eq`.
  - `\label{prop:classical-simplicial-comparison}`,
    `\label{eq:classical-simplicial-eigenvalue}`:
    `classical_simplicial_comparison`.
  - `\label{cor:classical-switch-eigenvalue}`:
    `classical_switch_eigenvalue`.

## Formalization Notes

None.
-/

public section

open scoped BigOperators Matrix
open Finset ProbabilityTheory

namespace Papers.arxiv_2610_09506

/-! ### 1. Disjoint Edge-Pair Counts and Two-Switch Structure -/

section DisjointEdgePairs

/-- Number $a = \binom{m}{2} - \sum_{v \in V} \binom{d_v}{2}$ of unordered pairs of
vertex-disjoint edges in every realization of a graphical degree sequence $\mathbf{d}$. -/
def disjointEdgePairCount {V : Type*} [Fintype V] (d : V → ℕ) : ℕ :=
  Nat.choose (edgeCount d) 2 - ∑ v : V, Nat.choose (d v) 2

lemma disjointEdgePairCount_def {V : Type*} [Fintype V] (d : V → ℕ) :
    disjointEdgePairCount d = Nat.choose (edgeCount d) 2 - ∑ v : V, Nat.choose (d v) 2 := by
  unfold disjointEdgePairCount; rfl

/-- Family of unordered pairs of vertex-disjoint edges contained in a finite edge set $F$. -/
def disjointEdgePairs {V : Type*} [Fintype V] [DecidableEq V]
    (F : Finset (Sym2 V)) : Finset (Finset (Sym2 V)) :=
  (powersetCard 2 F).filter (fun P ↦ ∀ v : V, (P.filter (fun e ↦ v ∈ e)).card ≤ 1)

lemma disjointEdgePairs_def {V : Type*} [Fintype V] [DecidableEq V]
    (F : Finset (Sym2 V)) :
    disjointEdgePairs F =
      (powersetCard 2 F).filter (fun P ↦ ∀ v : V, (P.filter (fun e ↦ v ∈ e)).card ≤ 1) := by
  unfold disjointEdgePairs; rfl

private lemma sym2_eq_mk_of_mem_ne {V : Type*} {e : Sym2 V} {v₁ v₂ : V}
    (hne : v₁ ≠ v₂) (h1 : v₁ ∈ e) (h2 : v₂ ∈ e) : e = s(v₁, v₂) := by
  induction e using Sym2.ind with
  | _ a b =>
    rcases Sym2.mem_iff.mp h1 with rfl | rfl <;> rcases Sym2.mem_iff.mp h2 with rfl | rfl
    · exact absurd rfl hne
    · rfl
    · exact Sym2.eq_swap
    · exact absurd rfl hne

private lemma sym2_eq_of_mem_iff_of_not_isDiag {V : Type*} {e₁ e₂ : Sym2 V}
    (h1 : ¬ e₁.IsDiag) (h2 : ¬ e₂.IsDiag) (heq : ∀ v : V, v ∈ e₁ ↔ v ∈ e₂) :
    e₁ = e₂ := by
  induction e₁ using Sym2.ind with
  | _ a b =>
    have hab : a ≠ b := by rwa [Sym2.mk_isDiag_iff] at h1
    have _ := h2
    exact (sym2_eq_mk_of_mem_ne hab
      ((heq a).mp (Sym2.mem_mk_left a b))
      ((heq b).mp (Sym2.mem_mk_right a b))).symm

/-- In every realization $\tau \in \mathcal{R}_{\mathbf{d}}(m)$, the number of unordered pairs of
vertex-disjoint edges equals $a = \binom{m}{2} - \sum_{v \in V} \binom{d_v}{2}$, and
$\sum_{v \in V} \binom{d_v}{2} \le \binom{m}{2}$. -/
theorem card_disjointEdgePairs_eq {V : Type*} [Fintype V] [DecidableEq V]
    {d : V → ℕ} (hd : SimpleGraph.IsGraphical d)
    {τ : Finset (Sym2 V)} (hτ : τ ∈ (switchComplex d).level (edgeCount d)) :
    (disjointEdgePairs τ).card = disjointEdgePairCount d ∧
      ∑ v : V, Nat.choose (d v) 2 ≤ Nat.choose (edgeCount d) 2 := by
  have hreal : IsRealizationEdgeSet d τ := (mem_switchComplex_level_top_iff hd τ).mp hτ
  obtain ⟨_, hdeg⟩ := isRealizationEdgeSet_def d τ ▸ hreal
  have hτ_card : τ.card = edgeCount d := ((switchComplex d).mem_level_iff _ τ).mp hτ |>.2
  let pred : Finset (Sym2 V) → Prop := fun P ↦ ∀ v : V, (P.filter (fun e ↦ v ∈ e)).card ≤ 1
  let AdjP := (powersetCard 2 τ).filter (fun P ↦ ¬ pred P)
  have hpart : (disjointEdgePairs τ).card + AdjP.card = Nat.choose (edgeCount d) 2 := by
    rw [disjointEdgePairs_def]
    have hf := card_filter_add_card_filter_not (s := powersetCard 2 τ) pred
    rwa [card_powersetCard, hτ_card] at hf
  let fib : V → Finset (Finset (Sym2 V)) := fun v ↦ powersetCard 2 (τ.filter (fun e ↦ v ∈ e))
  have hAdj_eq : AdjP = univ.biUnion fib := by
    ext P
    simp only [AdjP, pred, fib, mem_filter, mem_powersetCard, mem_biUnion, mem_univ, true_and]
    refine ⟨fun ⟨⟨hPτ, hPc⟩, hnot⟩ ↦ ?_, fun ⟨v, hP_sub, hPc⟩ ↦ ?_⟩
    · push Not at hnot
      obtain ⟨v, hv⟩ := hnot
      have hsub_f : P.filter (fun e ↦ v ∈ e) = P :=
        eq_of_subset_of_card_le (filter_subset _ P) (by omega)
      refine ⟨v, fun e he ↦ ?_, hPc⟩
      have he' : e ∈ P.filter (fun e ↦ v ∈ e) := by rw [hsub_f]; exact he
      exact mem_filter.mpr ⟨hPτ he, (mem_filter.mp he').2⟩
    · refine ⟨⟨fun e he ↦ (mem_filter.mp (hP_sub he)).1, hPc⟩, fun hall ↦ ?_⟩
      have hv := hall v
      have hf_eq : P.filter (fun e ↦ v ∈ e) = P :=
        filter_true_of_mem fun e he ↦ (mem_filter.mp (hP_sub he)).2
      rw [hf_eq, hPc] at hv; omega
  have hdisj : ((univ : Finset V) : Set V).PairwiseDisjoint fib := by
    intro v₁ _ v₂ _ hne
    refine disjoint_left.mpr fun P h1 h2 ↦ ?_
    obtain ⟨hsub1, hPc⟩ := mem_powersetCard.mp h1
    obtain ⟨hsub2, _⟩ := mem_powersetCard.mp h2
    obtain ⟨e₁, e₂, he_ne, rfl⟩ := card_eq_two.mp hPc
    have he1_v1 := (mem_filter.mp (hsub1 (mem_insert_self e₁ {e₂}))).2
    have he1_v2 := (mem_filter.mp (hsub2 (mem_insert_self e₁ {e₂}))).2
    have he2_v1 := (mem_filter.mp (hsub1 (mem_insert_of_mem (mem_singleton_self e₂)))).2
    have he2_v2 := (mem_filter.mp (hsub2 (mem_insert_of_mem (mem_singleton_self e₂)))).2
    exact he_ne ((sym2_eq_mk_of_mem_ne hne he1_v1 he1_v2).trans
      (sym2_eq_mk_of_mem_ne hne he2_v1 he2_v2).symm)
  have hAdj_card : AdjP.card = ∑ v : V, Nat.choose (d v) 2 := by
    rw [hAdj_eq, card_biUnion hdisj]
    refine sum_congr rfl fun v _ ↦ ?_
    rw [card_powersetCard, ← edgeSetDeg_def, hdeg v]
  rw [hAdj_card] at hpart
  exact ⟨by rw [disjointEdgePairCount_def]; omega, by omega⟩

private lemma exists_neighbor_of_edgeSetDeg_pos {V : Type*} [DecidableEq V]
    {A : Finset (Sym2 V)} (hloop : IsLooplessEdgeSet A) {v : V}
    (hpos : 1 ≤ edgeSetDeg A v) :
    ∃ w : V, w ≠ v ∧ s(v, w) ∈ A := by
  rw [edgeSetDeg_def] at hpos
  obtain ⟨e, he⟩ := card_pos.mp (by omega : 0 < (A.filter (fun e ↦ v ∈ e)).card)
  obtain ⟨heA, hve⟩ := mem_filter.mp he
  obtain ⟨w, rfl⟩ := Sym2.mem_iff_exists.mp hve
  have hnd : ¬ (s(v, w)).IsDiag := (isLooplessEdgeSet_def A ▸ hloop) _ heA
  have hvw : v ≠ w := by rwa [Sym2.mk_isDiag_iff] at hnd
  exact ⟨w, hvw.symm, heA⟩

private lemma not_both_mem_pair_of_distinct {V : Type*} {a b c d₀ : V}
    (hac : a ≠ c) (had : a ≠ d₀) (hbc : b ≠ c) (hbd : b ≠ d₀) (v : V) :
    ¬ (v ∈ s(a, b) ∧ v ∈ s(c, d₀)) := by
  rintro ⟨h1, h2⟩
  rcases Sym2.mem_iff.mp h1 with rfl | rfl <;> rcases Sym2.mem_iff.mp h2 with h | h
  · exact hac h
  · exact had h
  · exact hbc h
  · exact hbd h

/-- Any realization of $\mathbf{d}$ that differs from another realization of $\mathbf{d}$ contains
at least one pair of vertex-disjoint edges. -/
theorem exists_disjoint_edges_of_ne_realizations {V : Type*} [Finite V] [DecidableEq V]
    {d : V → ℕ} {F₁ F₂ : Finset (Sym2 V)}
    (h1 : IsRealizationEdgeSet d F₁) (h2 : IsRealizationEdgeSet d F₂) (hne : F₁ ≠ F₂) :
    ∃ e₁ ∈ F₁, ∃ e₂ ∈ F₁, e₁ ≠ e₂ ∧ ∀ v : V, ¬ (v ∈ e₁ ∧ v ∈ e₂) := by
  cases nonempty_fintype V
  obtain ⟨hl1, hd1⟩ := isRealizationEdgeSet_def d F₁ ▸ h1
  obtain ⟨hl2, hd2⟩ := isRealizationEdgeSet_def d F₂ ▸ h2
  have hc_eq : F₁.card = F₂.card :=
    (card_of_isRealizationEdgeSet h1).trans (card_of_isRealizationEdgeSet h2).symm
  let A := F₁ \ F₂
  let B := F₂ \ F₁
  have hA_loop : IsLooplessEdgeSet A := isLooplessEdgeSet_subset hl1 sdiff_subset
  have hB_loop : IsLooplessEdgeSet B := isLooplessEdgeSet_subset hl2 sdiff_subset
  have hAB_disj : Disjoint A B :=
    disjoint_left.mpr fun e heA heB ↦ (mem_sdiff.mp heB).2 (mem_sdiff.mp heA).1
  have hdegAB : ∀ v : V, edgeSetDeg A v = edgeSetDeg B v := fun v ↦ by
    have hu1 : F₁ = (F₁ ∩ F₂) ∪ A := by
      ext e; simp only [A, mem_union, mem_inter, mem_sdiff]; tauto
    have hu2 : F₂ = (F₁ ∩ F₂) ∪ B := by
      ext e; simp only [B, mem_union, mem_inter, mem_sdiff]; tauto
    have hd_u1 : Disjoint (F₁ ∩ F₂) A :=
      disjoint_left.mpr fun e hi ha ↦ (mem_sdiff.mp ha).2 (mem_inter.mp hi).2
    have hd_u2 : Disjoint (F₁ ∩ F₂) B :=
      disjoint_left.mpr fun e hi hb ↦ (mem_sdiff.mp hb).2 (mem_inter.mp hi).1
    have h_eq : edgeSetDeg F₁ v = edgeSetDeg F₂ v := (hd1 v).trans (hd2 v).symm
    have h_eq1 : edgeSetDeg ((F₁ ∩ F₂) ∪ A) v = edgeSetDeg F₁ v :=
      congrArg (edgeSetDeg · v) hu1.symm
    have h_eq2 : edgeSetDeg ((F₁ ∩ F₂) ∪ B) v = edgeSetDeg F₂ v :=
      congrArg (edgeSetDeg · v) hu2.symm
    rw [edgeSetDeg_union_of_disjoint hd_u1] at h_eq1
    rw [edgeSetDeg_union_of_disjoint hd_u2] at h_eq2
    omega
  have hA_ne : A.Nonempty := by
    by_contra hempty
    have hsub : F₁ ⊆ F₂ := sdiff_eq_empty_iff_subset.mp (not_nonempty_iff_eq_empty.mp hempty)
    exact hne (eq_of_subset_of_card_le hsub hc_eq.symm.le)
  obtain ⟨e₁, he₁A⟩ := hA_ne
  induction e₁ using Sym2.ind with
  | _ u w =>
    have huw : u ≠ w := by
      have hnd := (isLooplessEdgeSet_def A ▸ hA_loop) s(u, w) he₁A
      rwa [Sym2.mk_isDiag_iff] at hnd
    have hdeg_u : 1 ≤ edgeSetDeg B u := by
      rw [← hdegAB u, edgeSetDeg_def]
      exact card_pos.mpr ⟨s(u, w), mem_filter.mpr ⟨he₁A, Sym2.mem_mk_left u w⟩⟩
    obtain ⟨x, hxu, huxB⟩ := exists_neighbor_of_edgeSetDeg_pos hB_loop hdeg_u
    have hxw : x ≠ w := fun h ↦ disjoint_left.mp hAB_disj he₁A (h ▸ huxB)
    have hdeg_x : 1 ≤ edgeSetDeg A x := by
      rw [hdegAB x, edgeSetDeg_def]
      exact card_pos.mpr ⟨s(u, x), mem_filter.mpr ⟨huxB, Sym2.mem_mk_right u x⟩⟩
    obtain ⟨y, hyx, hxyA⟩ := exists_neighbor_of_edgeSetDeg_pos hA_loop hdeg_x
    have hyu : y ≠ u := fun h ↦ disjoint_left.mp hAB_disj (by rwa [h, Sym2.eq_swap] at hxyA) huxB
    by_cases hyw : y = w
    · subst hyw
      have hdeg_w2 : 2 ≤ edgeSetDeg B y := by
        rw [← hdegAB y, edgeSetDeg_def]
        have hsub_pair : ({s(u, y), s(x, y)} : Finset (Sym2 V)) ⊆ A.filter (fun e ↦ y ∈ e) := by
          intro e he
          rcases mem_insert.mp he with rfl | he2
          · exact mem_filter.mpr ⟨he₁A, Sym2.mem_mk_right u y⟩
          · rw [mem_singleton.mp he2]; exact mem_filter.mpr ⟨hxyA, Sym2.mem_mk_right x y⟩
        have hne_pair : s(u, y) ≠ s(x, y) := fun h ↦ by
          rcases Sym2.eq_iff.mp h with ⟨rfl, _⟩ | ⟨rfl, rfl⟩
          · exact hxu rfl
          · exact huw rfl
        exact (card_pair hne_pair).symm ▸ card_le_card hsub_pair
      have hB_pos : 0 < ((B.filter (fun e ↦ y ∈ e)).erase s(u, y)).card := by
        by_cases hm : s(u, y) ∈ B.filter (fun e ↦ y ∈ e)
        · have hc := card_erase_of_mem hm; rw [← edgeSetDeg_def] at hc; omega
        · rw [erase_eq_of_notMem hm, ← edgeSetDeg_def]; omega
      obtain ⟨g, hg⟩ := card_pos.mp hB_pos
      obtain ⟨hg_ne, hg_f⟩ := mem_erase.mp hg
      obtain ⟨hgB, hyg⟩ := mem_filter.mp hg_f
      obtain ⟨z, rfl⟩ := Sym2.mem_iff_exists.mp hyg
      have hyz : y ≠ z := by
        have hnd := (isLooplessEdgeSet_def B ▸ hB_loop) s(y, z) hgB
        rwa [Sym2.mk_isDiag_iff] at hnd
      have hzu : z ≠ u := fun h ↦ hg_ne (by rw [h, Sym2.eq_swap])
      have hzx : z ≠ x := fun h ↦ disjoint_left.mp hAB_disj hxyA (by rwa [h, Sym2.eq_swap] at hgB)
      have hdeg_z : 1 ≤ edgeSetDeg A z := by
        rw [hdegAB z, edgeSetDeg_def]
        exact card_pos.mpr ⟨s(y, z), mem_filter.mpr ⟨hgB, Sym2.mem_mk_right y z⟩⟩
      obtain ⟨t, htz, hztA⟩ := exists_neighbor_of_edgeSetDeg_pos hA_loop hdeg_z
      have hty : t ≠ y := fun h ↦ disjoint_left.mp hAB_disj (by rwa [h, Sym2.eq_swap] at hztA) hgB
      by_cases htu : t = u
      · subst htu
        have hdisj := not_both_mem_pair_of_distinct hzx.symm hxu hyz hyu
        exact ⟨s(x, y), sdiff_subset hxyA, s(z, t), sdiff_subset hztA,
          fun h ↦ hdisj x ⟨Sym2.mem_mk_left x y, h ▸ Sym2.mem_mk_left x y⟩, hdisj⟩
      · have hdisj := not_both_mem_pair_of_distinct hzu.symm (Ne.symm htu) hyz hty.symm
        exact ⟨s(u, y), sdiff_subset he₁A, s(z, t), sdiff_subset hztA,
          fun h ↦ hdisj u ⟨Sym2.mem_mk_left u y, h ▸ Sym2.mem_mk_left u y⟩, hdisj⟩
    · have hdisj := not_both_mem_pair_of_distinct hxu.symm hyu.symm hxw.symm (Ne.symm hyw)
      exact ⟨s(u, w), sdiff_subset he₁A, s(x, y), sdiff_subset hxyA,
        fun h ↦ hdisj u ⟨Sym2.mem_mk_left u w, h ▸ Sym2.mem_mk_left u w⟩, hdisj⟩

/-- Every degree sequence with at least two realizations satisfies $a \ge 1$ and $m \ge 2$. -/
theorem one_le_disjointEdgePairCount_of_hasTwoRealizations {V : Type*} [Fintype V] [DecidableEq V]
    {d : V → ℕ} (hd2 : HasTwoRealizations d) :
    1 ≤ disjointEdgePairCount d ∧ 2 ≤ edgeCount d := by
  have hd : SimpleGraph.IsGraphical d := (hasTwoRealizations_def d ▸ hd2).1
  have hnt : Nontrivial ((switchComplex d).Level (edgeCount d)) :=
    nontrivial_switchComplex_top_of_hasTwoRealizations hd2
  obtain ⟨τ, τ', hne⟩ := exists_pair_ne ((switchComplex d).Level (edgeCount d))
  have h1 := (mem_switchComplex_level_top_iff hd τ.1).mp τ.2
  have h2 := (mem_switchComplex_level_top_iff hd τ'.1).mp τ'.2
  have hne_val : τ.1 ≠ τ'.1 := fun h ↦ hne (Subtype.ext h)
  obtain ⟨e₁, he₁, e₂, he₂, he_ne, hdisj⟩ := exists_disjoint_edges_of_ne_realizations h1 h2 hne_val
  have hmemP : ({e₁, e₂} : Finset (Sym2 V)) ∈ disjointEdgePairs τ.1 := by
    rw [disjointEdgePairs_def]
    refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨?_, card_pair he_ne⟩, fun v ↦ ?_⟩
    · intro e he
      rcases mem_insert.mp he with rfl | hs
      · exact he₁
      · exact (mem_singleton.mp hs) ▸ he₂
    · by_contra hgt; push Not at hgt
      have hf_eq : (({e₁, e₂} : Finset (Sym2 V)).filter (fun e ↦ v ∈ e)) = {e₁, e₂} :=
        eq_of_subset_of_card_le (filter_subset _ _) (by rw [card_pair he_ne]; omega)
      have hm1 : e₁ ∈ ({e₁, e₂} : Finset (Sym2 V)).filter (fun e ↦ v ∈ e) := by
        rw [hf_eq]; exact mem_insert_self e₁ {e₂}
      have hm2 : e₂ ∈ ({e₁, e₂} : Finset (Sym2 V)).filter (fun e ↦ v ∈ e) := by
        rw [hf_eq]; exact mem_insert_of_mem (mem_singleton_self e₂)
      exact hdisj v ⟨(mem_filter.mp hm1).2, (mem_filter.mp hm2).2⟩
  have ha_pos : 0 < (disjointEdgePairs τ.1).card := card_pos.mpr ⟨{e₁, e₂}, hmemP⟩
  rw [(card_disjointEdgePairs_eq hd τ.2).1] at ha_pos
  have hle_c := card_le_card (s := ({e₁, e₂} : Finset (Sym2 V))) (t := τ.1)
    (fun e he ↦ by rcases mem_insert.mp he with rfl | hs; exacts [he₁, mem_singleton.mp hs ▸ he₂])
  rw [card_pair he_ne, ((switchComplex d).mem_level_iff _ τ.1).mp τ.2 |>.2] at hle_c
  exact ⟨ha_pos, hle_c⟩

/-- Any two distinct realizations share at most $m - 2$ edges. -/
theorem inter_card_le_sub_two_of_ne {V : Type*} [Fintype V] [DecidableEq V]
    {d : V → ℕ} (hd : SimpleGraph.IsGraphical d)
    {τ τ' : (switchComplex d).Level (edgeCount d)} (hne : τ ≠ τ') :
    (τ.1 ∩ τ'.1).card ≤ edgeCount d - 2 := by
  let m := edgeCount d
  have hτc := ((switchComplex d).mem_level_iff m τ.1).mp τ.2 |>.2
  have hτ'c := ((switchComplex d).mem_level_iff m τ'.1).mp τ'.2 |>.2
  have hne_val : τ.1 ≠ τ'.1 := fun h ↦ hne (Subtype.ext h)
  have hlt_m : (τ.1 ∩ τ'.1).card < m := by
    by_contra hge
    have heq1 : τ.1 ∩ τ'.1 = τ.1 := eq_of_subset_of_card_le inter_subset_left (by omega)
    have heq2 : τ.1 ∩ τ'.1 = τ'.1 := eq_of_subset_of_card_le inter_subset_right (by omega)
    exact hne_val (heq1.symm.trans heq2)
  by_contra hgt
  have hm1 : 1 ≤ m := by omega
  have heq_m1 : (τ.1 ∩ τ'.1).card = m - 1 := by omega
  let ρ := τ.1 ∩ τ'.1
  obtain ⟨hl1, hd1⟩ := isRealizationEdgeSet_def d τ.1 ▸
    (mem_switchComplex_level_top_iff hd τ.1).mp τ.2
  obtain ⟨hl2, hd2⟩ := isRealizationEdgeSet_def d τ'.1 ▸
    (mem_switchComplex_level_top_iff hd τ'.1).mp τ'.2
  have hs1 : (τ.1 \ ρ).card = 1 := by
    rw [card_sdiff_of_subset inter_subset_left, hτc, heq_m1]; omega
  have hs2 : (τ'.1 \ ρ).card = 1 := by
    rw [card_sdiff_of_subset inter_subset_right, hτ'c, heq_m1]; omega
  obtain ⟨e₁, he₁_eq⟩ := card_eq_one.mp hs1
  obtain ⟨e₂, he₂_eq⟩ := card_eq_one.mp hs2
  have he₁_mem : e₁ ∈ τ.1 := sdiff_subset (he₁_eq ▸ mem_singleton_self e₁)
  have he₂_mem : e₂ ∈ τ'.1 := sdiff_subset (he₂_eq ▸ mem_singleton_self e₂)
  have hmem_iff : ∀ v : V, v ∈ e₁ ↔ v ∈ e₂ := fun v ↦ by
    have hu1 : τ.1 = ρ ∪ {e₁} := by
      rw [← he₁_eq, union_sdiff_of_subset inter_subset_left]
    have hu2 : τ'.1 = ρ ∪ {e₂} := by
      rw [← he₂_eq, union_sdiff_of_subset inter_subset_right]
    have hd_u1 : Disjoint ρ {e₁} := by rw [← he₁_eq]; exact disjoint_sdiff_self_right
    have hd_u2 : Disjoint ρ {e₂} := by rw [← he₂_eq]; exact disjoint_sdiff_self_right
    have hdeg_eq : edgeSetDeg τ.1 v = edgeSetDeg τ'.1 v := (hd1 v).trans (hd2 v).symm
    rw [hu1, hu2, edgeSetDeg_union_of_disjoint hd_u1, edgeSetDeg_union_of_disjoint hd_u2] at hdeg_eq
    have hc_eq : edgeSetDeg {e₁} v = edgeSetDeg {e₂} v := by omega
    simp only [edgeSetDeg_def, filter_singleton] at hc_eq
    by_cases hv1 : v ∈ e₁ <;> by_cases hv2 : v ∈ e₂ <;> simp [hv1, hv2] at hc_eq ⊢
  have he12 : e₁ = e₂ := sym2_eq_of_mem_iff_of_not_isDiag
    ((isLooplessEdgeSet_def τ.1 ▸ hl1) e₁ he₁_mem)
    ((isLooplessEdgeSet_def τ'.1 ▸ hl2) e₂ he₂_mem) hmem_iff
  apply hne_val
  calc τ.1 = ρ ∪ (τ.1 \ ρ) := (union_sdiff_of_subset inter_subset_left).symm
    _ = ρ ∪ {e₁} := by rw [he₁_eq]
    _ = ρ ∪ {e₂} := by rw [he12]
    _ = ρ ∪ (τ'.1 \ ρ) := by rw [he₂_eq]
    _ = τ'.1 := union_sdiff_of_subset inter_subset_right

/-- Structural properties of a single-switch pair $\tau \ne \tau'$ with $|\tau \cap \tau'| = m - 2$:
$\rho = \tau \cap \tau' \in \mathcal{R}_{\mathbf{d}}(m - 2)$ has $g(\rho) \in \{2, 3\}$ two-edge
completions, $\tau \setminus \rho$ is a vertex-disjoint edge pair in $\tau$, and every vertex has
residual degree $\le 1$ in $\rho$. -/
theorem switch_pair_structure {V : Type*} [Fintype V] [DecidableEq V]
    {d : V → ℕ} (hd : SimpleGraph.IsGraphical d)
    {τ τ' : (switchComplex d).Level (edgeCount d)} (hne : τ ≠ τ')
    (hcard : (τ.1 ∩ τ'.1).card = edgeCount d - 2) :
    let ρ := τ.1 ∩ τ'.1
    ρ ∈ (switchComplex d).level (edgeCount d - 2) ∧
      2 ≤ (((switchComplex d).link ρ).level 2).card ∧
      (((switchComplex d).link ρ).level 2).card ≤ 3 ∧
      τ.1 \ ρ ∈ disjointEdgePairs τ.1 ∧
      ∀ v : V, resDeg d ρ v ≤ 1 := by
  let m := edgeCount d
  intro ρ
  obtain ⟨hτX, hτc⟩ := ((switchComplex d).mem_level_iff m τ.1).mp τ.2
  obtain ⟨hτ'X, hτ'c⟩ := ((switchComplex d).mem_level_iff m τ'.1).mp τ'.2
  have hne_val : τ.1 ≠ τ'.1 := fun h ↦ hne (Subtype.ext h)
  have hm2 : 2 ≤ m := by
    have hd2 : HasTwoRealizations d := by
      rw [hasTwoRealizations_def]
      refine ⟨hd, ?_⟩
      rw [← Fintype.card_coe, ← card_univ]
      have hc := card_le_card (subset_univ ({τ, τ'} : Finset ((switchComplex d).Level m)))
      rwa [card_pair hne] at hc
    exact (one_le_disjointEdgePairCount_of_hasTwoRealizations hd2).2
  have hρX : ρ ∈ switchComplex d := (switchComplex d).down_closed hτX inter_subset_left
  have hρ_lvl : ρ ∈ (switchComplex d).level (m - 2) :=
    ((switchComplex d).mem_level_iff (m - 2) ρ).mpr ⟨hρX, hcard⟩
  have hd1_mem : τ.1 \ ρ ∈ ((switchComplex d).link ρ).level 2 :=
    (SimplicialComplex.mem_link_level_iff hρX 2 _).mpr
      ⟨disjoint_sdiff_self_right, by rwa [union_sdiff_of_subset inter_subset_left],
        by rw [card_sdiff_of_subset inter_subset_left, hτc, hcard]; omega⟩
  have hd2_mem : τ'.1 \ ρ ∈ ((switchComplex d).link ρ).level 2 :=
    (SimplicialComplex.mem_link_level_iff hρX 2 _).mpr
      ⟨disjoint_sdiff_self_right, by rwa [union_sdiff_of_subset inter_subset_right],
        by rw [card_sdiff_of_subset inter_subset_right, hτ'c, hcard]; omega⟩
  have hd_ne : τ.1 \ ρ ≠ τ'.1 \ ρ := fun heq ↦ hne_val <| by
    calc τ.1 = ρ ∪ (τ.1 \ ρ) := (union_sdiff_of_subset inter_subset_left).symm
      _ = ρ ∪ (τ'.1 \ ρ) := by rw [heq]
      _ = τ'.1 := union_sdiff_of_subset inter_subset_right
  have hge2 : 2 ≤ (((switchComplex d).link ρ).level 2).card := by
    have hsub_l : ({τ.1 \ ρ, τ'.1 \ ρ} : Finset (Finset (Sym2 V))) ⊆
        ((switchComplex d).link ρ).level 2 := fun x hx ↦ by
      rcases mem_insert.mp hx with rfl | hs
      · exact hd1_mem
      · exact mem_singleton.mp hs ▸ hd2_mem
    have hc := card_le_card hsub_l
    rwa [card_pair hd_ne] at hc
  have hle3 : (((switchComplex d).link ρ).level 2).card ≤ 3 :=
    card_switchComplex_link_two_le_three hd hm2 hρ_lvl
  obtain ⟨hl1, hdeg1⟩ := isRealizationEdgeSet_def d τ.1 ▸
    (mem_switchComplex_level_top_iff hd τ.1).mp τ.2
  obtain ⟨hl2, hdeg2⟩ := isRealizationEdgeSet_def d τ'.1 ▸
    (mem_switchComplex_level_top_iff hd τ'.1).mp τ'.2
  have hres1 : ∀ v : V, resDeg d ρ v = edgeSetDeg (τ.1 \ ρ) v := fun v ↦ by
    have hu := (union_sdiff_of_subset (s := ρ) (t := τ.1) inter_subset_left).symm
    have hdeg_u := hdeg1 v
    rw [hu, edgeSetDeg_union_of_disjoint disjoint_sdiff_self_right] at hdeg_u
    rw [resDeg_def]; omega
  have hres2 : ∀ v : V, resDeg d ρ v = edgeSetDeg (τ'.1 \ ρ) v := fun v ↦ by
    have hu := (union_sdiff_of_subset (s := ρ) (t := τ'.1) inter_subset_right).symm
    have hdeg_u := hdeg2 v
    rw [hu, edgeSetDeg_union_of_disjoint disjoint_sdiff_self_right] at hdeg_u
    rw [resDeg_def]; omega
  have hres_le1 : ∀ v : V, resDeg d ρ v ≤ 1 := by
    intro u
    by_contra hgt1
    have hs1_c : (τ.1 \ ρ).card = 2 := by
      rw [card_sdiff_of_subset inter_subset_left, hτc, hcard]; omega
    have hs2_c : (τ'.1 \ ρ).card = 2 := by
      rw [card_sdiff_of_subset inter_subset_right, hτ'c, hcard]; omega
    have hf1_eq : (τ.1 \ ρ).filter (fun e ↦ u ∈ e) = τ.1 \ ρ :=
      eq_of_subset_of_card_le (filter_subset _ _)
        (by rw [← edgeSetDeg_def, ← hres1 u, hs1_c]; omega)
    have hf2_eq : (τ'.1 \ ρ).filter (fun e ↦ u ∈ e) = τ'.1 \ ρ :=
      eq_of_subset_of_card_le (filter_subset _ _)
        (by rw [← edgeSetDeg_def, ← hres2 u, hs2_c]; omega)
    apply hd_ne
    ext e
    refine ⟨fun he1 ↦ ?_, fun he2 ↦ ?_⟩
    · have hm1 : e ∈ (τ.1 \ ρ).filter (fun e ↦ u ∈ e) := by rw [hf1_eq]; exact he1
      have hue : u ∈ e := (mem_filter.mp hm1).2
      obtain ⟨w, rfl⟩ := Sym2.mem_iff_exists.mp hue
      have huw : u ≠ w := by
        have hnd := (isLooplessEdgeSet_def τ.1 ▸ hl1) s(u, w) (sdiff_subset he1)
        rwa [Sym2.mk_isDiag_iff] at hnd
      have hw_pos : 1 ≤ edgeSetDeg (τ'.1 \ ρ) w := by
        rw [← hres2 w, hres1 w, edgeSetDeg_def]
        exact card_pos.mpr ⟨s(u, w), mem_filter.mpr ⟨he1, Sym2.mem_mk_right u w⟩⟩
      rw [edgeSetDeg_def] at hw_pos
      obtain ⟨e', he'⟩ := card_pos.mp (by omega : 0 < ((τ'.1 \ ρ).filter (fun e ↦ w ∈ e)).card)
      obtain ⟨he'2, hwe'⟩ := mem_filter.mp he'
      have hm2' : e' ∈ (τ'.1 \ ρ).filter (fun e ↦ u ∈ e) := by rw [hf2_eq]; exact he'2
      have hue' : u ∈ e' := (mem_filter.mp hm2').2
      exact (sym2_eq_mk_of_mem_ne huw hue' hwe') ▸ he'2
    · have hm2 : e ∈ (τ'.1 \ ρ).filter (fun e ↦ u ∈ e) := by rw [hf2_eq]; exact he2
      have hue : u ∈ e := (mem_filter.mp hm2).2
      obtain ⟨w, rfl⟩ := Sym2.mem_iff_exists.mp hue
      have huw : u ≠ w := by
        have hnd := (isLooplessEdgeSet_def τ'.1 ▸ hl2) s(u, w) (sdiff_subset he2)
        rwa [Sym2.mk_isDiag_iff] at hnd
      have hw_pos : 1 ≤ edgeSetDeg (τ.1 \ ρ) w := by
        rw [← hres1 w, hres2 w, edgeSetDeg_def]
        exact card_pos.mpr ⟨s(u, w), mem_filter.mpr ⟨he2, Sym2.mem_mk_right u w⟩⟩
      rw [edgeSetDeg_def] at hw_pos
      obtain ⟨e', he'⟩ := card_pos.mp (by omega : 0 < ((τ.1 \ ρ).filter (fun e ↦ w ∈ e)).card)
      obtain ⟨he'1, hwe'⟩ := mem_filter.mp he'
      have hm1' : e' ∈ (τ.1 \ ρ).filter (fun e ↦ u ∈ e) := by rw [hf1_eq]; exact he'1
      have hue' : u ∈ e' := (mem_filter.mp hm1').2
      exact (sym2_eq_mk_of_mem_ne huw hue' hwe') ▸ he'1
  have hmem_disj : τ.1 \ ρ ∈ disjointEdgePairs τ.1 := by
    rw [disjointEdgePairs_def]
    refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨sdiff_subset, ?_⟩, fun v ↦ ?_⟩
    · rw [card_sdiff_of_subset inter_subset_left, hτc, hcard]; omega
    · rw [← edgeSetDeg_def, ← hres1 v]; exact hres_le1 v
  exact ⟨hρ_lvl, hge2, hle3, hmem_disj, hres_le1⟩

/-- Every realization $\tau \in \mathcal{R}_{\mathbf{d}}(m)$ has at most $2 a$ distinct
single-switch neighbors $\tau' \ne \tau$ with $|\tau \cap \tau'| = m - 2$. -/
theorem card_switch_neighbors_le {V : Type*} [Fintype V] [DecidableEq V]
    {d : V → ℕ} (hd : SimpleGraph.IsGraphical d)
    (τ : (switchComplex d).Level (edgeCount d)) :
    (univ.filter (fun τ' : (switchComplex d).Level (edgeCount d) ↦
      τ ≠ τ' ∧ (τ.1 ∩ τ'.1).card = edgeCount d - 2)).card ≤
      2 * disjointEdgePairCount d := by
  let m := edgeCount d
  let Sw := univ.filter (fun τ' : (switchComplex d).Level m ↦
    τ ≠ τ' ∧ (τ.1 ∩ τ'.1).card = m - 2)
  change Sw.card ≤ 2 * disjointEdgePairCount d
  by_cases hSw : Sw.Nonempty
  · obtain ⟨τ₀, hτ₀⟩ := hSw
    have hm2 : 2 ≤ m := by
      have hd2 : HasTwoRealizations d := by
        rw [hasTwoRealizations_def]
        refine ⟨hd, ?_⟩
        rw [← Fintype.card_coe, ← card_univ]
        have hc := card_le_card (subset_univ ({τ, τ₀} : Finset ((switchComplex d).Level m)))
        rwa [card_pair (mem_filter.mp hτ₀).2.1] at hc
      exact (one_le_disjointEdgePairCount_of_hasTwoRealizations hd2).2
    let g : (switchComplex d).Level m → Finset (Sym2 V) := fun τ' ↦ τ.1 \ (τ.1 ∩ τ'.1)
    have hmaps : ∀ τ' ∈ Sw, g τ' ∈ disjointEdgePairs τ.1 := fun τ' hτ' ↦
      (switch_pair_structure hd (mem_filter.mp hτ').2.1 (mem_filter.mp hτ').2.2).2.2.2.1
    rw [card_eq_sum_card_fiberwise hmaps]
    have hfib_le : ∀ P ∈ disjointEdgePairs τ.1,
        (Sw.filter (fun τ' ↦ g τ' = P)).card ≤ 2 := fun P hP ↦ by
      have hP_f := (mem_filter.mp (disjointEdgePairs_def τ.1 ▸ hP)).1
      obtain ⟨hP_sub, hPc⟩ := mem_powersetCard.mp hP_f
      obtain ⟨hτX, hτc⟩ := ((switchComplex d).mem_level_iff m τ.1).mp τ.2
      let ρ := τ.1 \ P
      have hρX : ρ ∈ switchComplex d := (switchComplex d).down_closed hτX sdiff_subset
      have hρc : ρ.card = m - 2 := by rw [card_sdiff_of_subset hP_sub, hτc, hPc]
      have hρ_lvl : ρ ∈ (switchComplex d).level (m - 2) :=
        ((switchComplex d).mem_level_iff (m - 2) ρ).mpr ⟨hρX, hρc⟩
      have hP_link : P ∈ ((switchComplex d).link ρ).level 2 :=
        (SimplicialComplex.mem_link_level_iff hρX 2 P).mpr
          ⟨disjoint_sdiff_self_left, by rwa [sdiff_union_of_subset hP_sub], hPc⟩
      have hle3 := card_switchComplex_link_two_le_three hd hm2 hρ_lvl
      have herase_le : ((((switchComplex d).link ρ).level 2).erase P).card ≤ 2 := by
        have hc := card_erase_of_mem hP_link; omega
      refine le_trans ?_ herase_le
      refine card_le_card_of_injOn (fun τ' ↦ τ'.1 \ ρ) (fun τ' hτ' ↦ ?_) (fun τ₁ h₁ τ₂ h₂ heq ↦ ?_)
      · obtain ⟨hSw', hg_eq⟩ := mem_filter.mp hτ'
        obtain ⟨_, hne, hcard_i⟩ := mem_filter.mp hSw'
        have hinter_eq : τ.1 ∩ τ'.1 = ρ := by
          dsimp [ρ]; rw [← hg_eq]; dsimp [g]
          exact (Finset.sdiff_sdiff_eq_self (inter_subset_left : τ.1 ∩ τ'.1 ⊆ τ.1)).symm
        obtain ⟨hτ'X, hτ'c⟩ := ((switchComplex d).mem_level_iff m τ'.1).mp τ'.2
        have hmem_l : τ'.1 \ ρ ∈ ((switchComplex d).link ρ).level 2 :=
          (SimplicialComplex.mem_link_level_iff hρX 2 _).mpr
            ⟨disjoint_sdiff_self_right,
              by rw [← hinter_eq, union_sdiff_of_subset inter_subset_right]; exact hτ'X,
              by rw [← hinter_eq, card_sdiff_of_subset inter_subset_right, hτ'c, hcard_i]; omega⟩
        have hne_P : τ'.1 \ ρ ≠ P := fun h_eq ↦ hne <| Subtype.ext <| by
          calc τ.1 = ρ ∪ P := (sdiff_union_of_subset hP_sub).symm
            _ = ρ ∪ (τ'.1 \ ρ) := by rw [h_eq]
            _ = τ'.1 := by rw [← hinter_eq, union_sdiff_of_subset inter_subset_right]
        exact mem_erase.mpr ⟨hne_P, hmem_l⟩
      · dsimp only at heq
        have hi1 : τ.1 ∩ τ₁.1 = ρ := by
          dsimp [ρ]; rw [← (mem_filter.mp h₁).2]; dsimp [g]
          exact (Finset.sdiff_sdiff_eq_self (inter_subset_left : τ.1 ∩ τ₁.1 ⊆ τ.1)).symm
        have hi2 : τ.1 ∩ τ₂.1 = ρ := by
          dsimp [ρ]; rw [← (mem_filter.mp h₂).2]; dsimp [g]
          exact (Finset.sdiff_sdiff_eq_self (inter_subset_left : τ.1 ∩ τ₂.1 ⊆ τ.1)).symm
        apply Subtype.ext
        calc τ₁.1 = ρ ∪ (τ₁.1 \ ρ) := by rw [← hi1, union_sdiff_of_subset inter_subset_right]
          _ = ρ ∪ (τ₂.1 \ ρ) := by rw [heq]
          _ = τ₂.1 := by rw [← hi2, union_sdiff_of_subset inter_subset_right]
    calc ∑ P ∈ disjointEdgePairs τ.1, (Sw.filter (fun τ' ↦ g τ' = P)).card
        ≤ ∑ _P ∈ disjointEdgePairs τ.1, 2 := sum_le_sum hfib_le
      _ = 2 * disjointEdgePairCount d := by
          rw [sum_const, (card_disjointEdgePairs_eq hd τ.2).1, smul_eq_mul, mul_comm]
  · rw [not_nonempty_iff_eq_empty.mp hSw, card_empty]; exact Nat.zero_le _

/-- Arithmetic comparison $a \le b \le 2 a$ between $b = \binom{m}{2}$ and
$a = \mathrm{disjointEdgePairCount}(d)$ when $m \ge 4 \Delta$ and $\Delta \ge 1$. -/
theorem disjointEdgePairCount_bounds_of_four_mul_maxDegree {V : Type*} [Fintype V]
    {d : V → ℕ} (hd : SimpleGraph.IsGraphical d)
    (hΔ : 1 ≤ maxDegree d) (hm : 4 * maxDegree d ≤ edgeCount d) :
    disjointEdgePairCount d ≤ Nat.choose (edgeCount d) 2 ∧
      Nat.choose (edgeCount d) 2 ≤ 2 * disjointEdgePairCount d := by
  let m := edgeCount d
  refine ⟨Nat.sub_le _ _, ?_⟩
  have hsum_deg := two_mul_edgeCount hd
  have h2_ch : ∀ k : ℕ, 2 * Nat.choose k 2 = k * (k - 1) := fun k ↦ by
    have hd2 := Nat.descFactorial_eq_factorial_mul_choose k 2
    simp [Nat.descFactorial_succ] at hd2; linarith
  have hsum_ch : 2 * ∑ v : V, Nat.choose (d v) 2 ≤ 2 * (m * (maxDegree d - 1)) := by
    calc 2 * ∑ v : V, Nat.choose (d v) 2
        = ∑ v : V, 2 * Nat.choose (d v) 2 := mul_sum _ _ _
      _ = ∑ v : V, d v * (d v - 1) := sum_congr rfl fun v _ ↦ h2_ch (d v)
      _ ≤ ∑ v : V, d v * (maxDegree d - 1) := sum_le_sum fun v _ ↦
          Nat.mul_le_mul_left (d v) (Nat.sub_le_sub_right (le_maxDegree d v) 1)
      _ = (∑ v : V, d v) * (maxDegree d - 1) := (sum_mul _ _ _).symm
      _ = (2 * m) * (maxDegree d - 1) := by rw [← hsum_deg]
      _ = 2 * (m * (maxDegree d - 1)) := by ring
  have hsum_le : ∑ v : V, Nat.choose (d v) 2 ≤ m * (maxDegree d - 1) := by omega
  have h2_b : 2 * Nat.choose m 2 = m * (m - 1) := h2_ch m
  have h4_le : 4 * (m * (maxDegree d - 1)) ≤ 2 * Nat.choose m 2 := by
    rw [h2_b]
    have h1 : 4 * maxDegree d - 4 ≤ m - 1 := by omega
    have hsub4 : 4 * (maxDegree d - 1) = 4 * maxDegree d - 4 := by omega
    calc 4 * (m * (maxDegree d - 1))
        = m * (4 * (maxDegree d - 1)) := by ring
      _ = m * (4 * maxDegree d - 4) := by rw [hsub4]
      _ ≤ m * (m - 1) := Nat.mul_le_mul_left m h1
  have h4_sum : 4 * ∑ v : V, Nat.choose (d v) 2 ≤ 2 * Nat.choose m 2 :=
    (Nat.mul_le_mul_left 4 hsum_le).trans h4_le
  rw [disjointEdgePairCount_def]
  change Nat.choose m 2 ≤ 2 * (Nat.choose m 2 - ∑ v : V, Nat.choose (d v) 2)
  omega

end DisjointEdgePairs

/-! ### 2. The Classical Switch Chain $\mathbf{S}$ and `SimpleGraph.edgeSwitch` Bridge -/

section ClassicalSwitchKernel

/-- Markov kernel $\mathbf{S}$ of the classical lazy two-edge switch chain on the realizations
$\mathcal{R}_{\mathbf{d}}(m)$ of $\mathbf{d}$: distinct realizations related by a single switch
transition with probability $\frac{1}{6 a}$, and all remaining mass stays at the current
realization. -/
noncomputable def classicalSwitchChain {V : Type*} [Fintype V] [DecidableEq V] (d : V → ℕ) :
    Matrix ((switchComplex d).Level (edgeCount d)) ((switchComplex d).Level (edgeCount d)) ℝ :=
  let m := edgeCount d
  let a := disjointEdgePairCount d
  Matrix.of fun τ τ' ↦
    if a = 0 then
      if τ = τ' then 1 else 0
    else if τ = τ' then
      1 - ((univ.filter (fun η : (switchComplex d).Level m ↦
        τ ≠ η ∧ (τ.1 ∩ η.1).card = m - 2)).card : ℝ) / (6 * (a : ℝ))
    else if (τ.1 ∩ τ'.1).card = m - 2 then
      1 / (6 * (a : ℝ))
    else 0

lemma classicalSwitchChain_apply {V : Type*} [Fintype V] [DecidableEq V] (d : V → ℕ)
    (τ τ' : (switchComplex d).Level (edgeCount d)) :
    classicalSwitchChain d τ τ' =
      if disjointEdgePairCount d = 0 then
        if τ = τ' then 1 else 0
      else if τ = τ' then
        1 - ((univ.filter (fun η : (switchComplex d).Level (edgeCount d) ↦
          τ ≠ η ∧ (τ.1 ∩ η.1).card = edgeCount d - 2)).card : ℝ) /
          (6 * (disjointEdgePairCount d : ℝ))
      else if (τ.1 ∩ τ'.1).card = edgeCount d - 2 then
        1 / (6 * (disjointEdgePairCount d : ℝ))
      else 0 := by
  unfold classicalSwitchChain; rfl

/-- Off-diagonal transition probability $\mathbf{S}(\tau, \tau') = \frac{1}{6 a}$ for distinct
realizations related by a single switch (and $0$ otherwise) when $a \ge 1$. -/
theorem classicalSwitchChain_of_ne {V : Type*} [Fintype V] [DecidableEq V]
    {d : V → ℕ} (ha : 1 ≤ disjointEdgePairCount d)
    {τ τ' : (switchComplex d).Level (edgeCount d)} (hne : τ ≠ τ') :
    classicalSwitchChain d τ τ' =
      if (τ.1 ∩ τ'.1).card = edgeCount d - 2 then
        1 / (6 * (disjointEdgePairCount d : ℝ))
      else 0 := by
  rw [classicalSwitchChain_apply, ite_eq_right (by omega), ite_eq_right hne]

/-- Holding probability bound $\mathbf{S}(\tau, \tau) \ge 2/3$ for every realization $\tau$. -/
theorem two_thirds_le_classicalSwitchChain_diag {V : Type*} [Fintype V] [DecidableEq V]
    {d : V → ℕ} (hd : SimpleGraph.IsGraphical d)
    (τ : (switchComplex d).Level (edgeCount d)) :
    (2 / 3 : ℝ) ≤ classicalSwitchChain d τ τ := by
  rw [classicalSwitchChain_apply]
  by_cases ha0 : disjointEdgePairCount d = 0
  · simp [ha0]; norm_num
  · simp only [ha0, ↓reduceIte]
    have ha_pos : 0 < (disjointEdgePairCount d : ℝ) := Nat.cast_pos.mpr (by omega)
    have hnbr : ((univ.filter (fun η : (switchComplex d).Level (edgeCount d) ↦
        τ ≠ η ∧ (τ.1 ∩ η.1).card = edgeCount d - 2)).card : ℝ) ≤
        2 * (disjointEdgePairCount d : ℝ) := by
      exact_mod_cast card_switch_neighbors_le hd τ
    have hdiv : ((univ.filter (fun η : (switchComplex d).Level (edgeCount d) ↦
        τ ≠ η ∧ (τ.1 ∩ η.1).card = edgeCount d - 2)).card : ℝ) /
        (6 * (disjointEdgePairCount d : ℝ)) ≤ 1 / 3 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    linarith

/-- Symmetry $\mathbf{S}(\tau, \tau') = \mathbf{S}(\tau', \tau)$ of the classical switch chain. -/
theorem classicalSwitchChain_symm {V : Type*} [Fintype V] [DecidableEq V]
    (d : V → ℕ) (τ τ' : (switchComplex d).Level (edgeCount d)) :
    classicalSwitchChain d τ τ' = classicalSwitchChain d τ' τ := by
  rw [classicalSwitchChain_apply, classicalSwitchChain_apply]
  by_cases ha0 : disjointEdgePairCount d = 0
  · by_cases heq : τ = τ'
    · subst heq; rfl
    · simp [ha0, heq, Ne.symm heq]
  · by_cases heq : τ = τ'
    · subst heq; rfl
    · simp [ha0, heq, Ne.symm heq, inter_comm]

/-- Stochasticity, uniform reversibility, and positive semidefiniteness of
`classicalSwitchChain d`. -/
theorem classicalSwitchChain_markov_props {V : Type*} [Fintype V] [DecidableEq V]
    {d : V → ℕ} (hd : SimpleGraph.IsGraphical d) :
    IsStochasticMatrix (classicalSwitchChain d) ∧
      IsReversibleMeasure (classicalSwitchChain d)
        ((switchComplex d).faceProb (edgeCount d) (edgeCount d)) ∧
      IsPSDMarkov ((switchComplex d).faceProb (edgeCount d) (edgeCount d))
        (classicalSwitchChain d) := by
  have hpure := isPureOfDim_switchComplex hd
  have hπ_prob := (switchComplex d).isProbDist_faceProb hpure le_rfl
  have hstoch : IsStochasticMatrix (classicalSwitchChain d) := by
    refine ⟨fun τ τ' ↦ ?_, fun τ ↦ ?_⟩
    · by_cases heq : τ = τ'
      · subst heq; linarith [two_thirds_le_classicalSwitchChain_diag hd τ]
      · rw [classicalSwitchChain_apply]
        by_cases ha0 : disjointEdgePairCount d = 0
        · simp [ha0, heq]
        · simp only [ha0, heq, ↓reduceIte]
          split_ifs <;> positivity
    · by_cases ha0 : disjointEdgePairCount d = 0
      · rw [sum_eq_single τ]
        · rw [classicalSwitchChain_apply]; simp [ha0]
        · intro τ' _ hne; rw [classicalSwitchChain_apply]; simp [ha0, Ne.symm hne]
        · intro habs; exact absurd (mem_univ τ) habs
      · rw [← add_sum_erase _ _ (mem_univ τ)]
        have hdiag : classicalSwitchChain d τ τ =
            1 - ((univ.filter (fun η : (switchComplex d).Level (edgeCount d) ↦
              τ ≠ η ∧ (τ.1 ∩ η.1).card = edgeCount d - 2)).card : ℝ) /
              (6 * (disjointEdgePairCount d : ℝ)) := by
          rw [classicalSwitchChain_apply]; simp [ha0]
        have hoff : (∑ τ' ∈ univ.erase τ, classicalSwitchChain d τ τ') =
            ((univ.filter (fun η : (switchComplex d).Level (edgeCount d) ↦
              τ ≠ η ∧ (τ.1 ∩ η.1).card = edgeCount d - 2)).card : ℝ) /
              (6 * (disjointEdgePairCount d : ℝ)) := by
          have hterm : ∀ τ' ∈ univ.erase τ, classicalSwitchChain d τ τ' =
              if (τ.1 ∩ τ'.1).card = edgeCount d - 2 then
                1 / (6 * (disjointEdgePairCount d : ℝ)) else 0 := fun τ' hτ' ↦
            classicalSwitchChain_of_ne (by omega) (Ne.symm (mem_erase.mp hτ').1)
          rw [sum_congr rfl hterm, ← sum_filter, sum_const, nsmul_eq_mul, mul_one_div]
          refine congrArg (fun c : ℕ ↦ (c : ℝ) / _) (congrArg Finset.card ?_)
          ext η; simp only [mem_filter, mem_erase, mem_univ, true_and, and_true, ne_comm]
        rw [hdiag, hoff, sub_add_cancel]
  have hrev : IsReversibleMeasure (classicalSwitchChain d)
      ((switchComplex d).faceProb (edgeCount d) (edgeCount d)) := fun τ τ' ↦ by
    rw [SimplicialComplex.faceProb_top, SimplicialComplex.faceProb_top,
      classicalSwitchChain_symm d τ τ']
  have hpsd : IsPSDMarkov ((switchComplex d).faceProb (edgeCount d) (edgeCount d))
      (classicalSwitchChain d) :=
    isPSDMarkov_of_diag_ge_half hstoch hrev hπ_prob.nonneg fun τ ↦
      le_trans (by norm_num) (two_thirds_le_classicalSwitchChain_diag hd τ)
  exact ⟨hstoch, hrev, hpsd⟩

/-- Bridge between `SimpleGraph.edgeSwitch` and `classicalSwitchChain`: if `G` is a simple graph
realizing degree sequence `d` and `(u, v, w, t)` is a valid four-vertex two-edge switch on `G`,
then both `G.edgeFinset` and `(G.edgeSwitch u v w t).edgeFinset` are facets in
`(switchComplex d).level (edgeCount d)` and `classicalSwitchChain d` transitions between them with
probability $\frac{1}{6 a}$. -/
theorem classicalSwitchChain_edgeSwitch_eq {V : Type*} [Fintype V] [DecidableEq V]
    {d : V → ℕ} (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdeg : ∀ x : V, G.degree x = d x)
    {u v w t : V} (huw : u ≠ w) (hut : u ≠ t) (hvw : v ≠ w) (hvt : v ≠ t)
    (huv : G.Adj u v) (hwt : G.Adj w t) (hnuw : ¬ G.Adj u w) (hnvt : ¬ G.Adj v t) :
    ∃ (hG : G.edgeFinset ∈ (switchComplex d).level (edgeCount d))
      (hG' : (G.edgeSwitch u v w t).edgeFinset ∈ (switchComplex d).level (edgeCount d)),
      (⟨G.edgeFinset, hG⟩ : (switchComplex d).Level (edgeCount d)) ≠
        ⟨(G.edgeSwitch u v w t).edgeFinset, hG'⟩ ∧
      classicalSwitchChain d ⟨G.edgeFinset, hG⟩ ⟨(G.edgeSwitch u v w t).edgeFinset, hG'⟩ =
        1 / (6 * (disjointEdgePairCount d : ℝ)) := by
  have hd : SimpleGraph.IsGraphical d :=
    (SimpleGraph.isGraphical_iff_exists_degree d).mpr ⟨G, inferInstance, hdeg⟩
  have hreal_of_deg : ∀ (H : SimpleGraph V) [DecidableRel H.Adj],
      (∀ x : V, H.degree x = d x) → IsRealizationEdgeSet d H.edgeFinset := by
    intro H _ hH
    rw [isRealizationEdgeSet_def, isLooplessEdgeSet_def]
    refine ⟨fun e he ↦ H.not_isDiag_of_mem_edgeSet (SimpleGraph.mem_edgeFinset.mp he), fun x ↦ ?_⟩
    rw [edgeSetDeg_def, ← hH x, SimpleGraph.degree]
    refine card_bij (fun (y : V) _ ↦ s(x, y)) ?_ ?_ ?_ |> Eq.symm
    · intro y hy
      exact mem_filter.mpr ⟨SimpleGraph.mem_edgeFinset.mpr ((H.mem_neighborFinset x y).mp hy),
        Sym2.mem_mk_left x y⟩
    · intro y₁ _ y₂ _ heq
      rcases Sym2.eq_iff.mp heq with ⟨_, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
    · intro e he
      obtain ⟨heH, hxe⟩ := mem_filter.mp he
      obtain ⟨y, rfl⟩ := Sym2.mem_iff_exists.mp hxe
      exact ⟨y, (H.mem_neighborFinset x y).mpr (SimpleGraph.mem_edgeFinset.mp heH), rfl⟩
  have hG_mem : G.edgeFinset ∈ (switchComplex d).level (edgeCount d) :=
    (mem_switchComplex_level_top_iff hd _).mpr (hreal_of_deg G hdeg)
  have hdeg' : ∀ x : V, (G.edgeSwitch u v w t).degree x = d x :=
    fun x ↦ (G.degree_edgeSwitch huw hut hvw hvt huv hwt hnuw hnvt x).trans (hdeg x)
  have hG'_mem : (G.edgeSwitch u v w t).edgeFinset ∈ (switchComplex d).level (edgeCount d) :=
    (mem_switchComplex_level_top_iff hd _).mpr (hreal_of_deg (G.edgeSwitch u v w t) hdeg')
  have hef_eq := G.edgeFinset_edgeSwitch huw hut hvw hvt huv hwt hnuw hnvt
  let E₀ : Finset (Sym2 V) := (G.edgeFinset.erase s(u, v)).erase s(w, t)
  have huv_mem : s(u, v) ∈ G.edgeFinset := G.mem_edgeFinset.mpr huv
  have hwt_ne_uv : s(w, t) ≠ s(u, v) := fun h ↦ by
    rcases Sym2.eq_iff.mp h with ⟨rfl, _⟩ | ⟨rfl, _⟩
    · exact huw rfl
    · exact hvw rfl
  have hwt_mem : s(w, t) ∈ G.edgeFinset.erase s(u, v) :=
    mem_erase.mpr ⟨hwt_ne_uv, G.mem_edgeFinset.mpr hwt⟩
  have huw_not_G : s(u, w) ∉ G.edgeFinset := fun h ↦ hnuw (G.mem_edgeFinset.mp h)
  have hvt_not_G : s(v, t) ∉ G.edgeFinset := fun h ↦ hnvt (G.mem_edgeFinset.mp h)
  have hne_lvl : (⟨G.edgeFinset, hG_mem⟩ : (switchComplex d).Level (edgeCount d)) ≠
      ⟨(G.edgeSwitch u v w t).edgeFinset, hG'_mem⟩ := fun h ↦ by
    have heq_f : G.edgeFinset = (G.edgeSwitch u v w t).edgeFinset := congrArg Subtype.val h
    exact huw_not_G (heq_f.symm ▸ hef_eq.symm ▸ mem_insert_self _ _)
  have hinter_eq : G.edgeFinset ∩ (G.edgeSwitch u v w t).edgeFinset = E₀ := by
    rw [hef_eq]
    ext e
    simp only [E₀, mem_inter, mem_insert, mem_erase]
    refine ⟨fun ⟨heG, hor⟩ ↦ ?_, fun ⟨hne1, hne2, heG⟩ ↦ ⟨heG, Or.inr (Or.inr ⟨hne1, hne2, heG⟩)⟩⟩
    rcases hor with rfl | rfl | hE₀
    · exact absurd heG huw_not_G
    · exact absurd heG hvt_not_G
    · exact hE₀
  have hGc := ((switchComplex d).mem_level_iff (edgeCount d) G.edgeFinset).mp hG_mem |>.2
  have hE₀_card : E₀.card = edgeCount d - 2 := by
    have hc1 := card_erase_of_mem huv_mem
    have hc2 := card_erase_of_mem hwt_mem
    dsimp [E₀]; omega
  have hd2 : HasTwoRealizations d := by
    rw [hasTwoRealizations_def]
    refine ⟨hd, ?_⟩
    rw [← Fintype.card_coe, ← card_univ]
    have hc := card_le_card (subset_univ ({⟨G.edgeFinset, hG_mem⟩,
      ⟨(G.edgeSwitch u v w t).edgeFinset, hG'_mem⟩} : Finset ((switchComplex d).Level _)))
    rwa [card_pair hne_lvl] at hc
  have ha1 := (one_le_disjointEdgePairCount_of_hasTwoRealizations hd2).1
  refine ⟨hG_mem, hG'_mem, hne_lvl, ?_⟩
  rw [classicalSwitchChain_of_ne ha1 hne_lvl, hinter_eq, ite_eq_left hE₀_card]

end ClassicalSwitchKernel

/-! ### 3. Simplicial Comparison and Spectral Gap Bounds -/

section SimplicialComparison

/-- Comparison of Dirichlet energies and spectral gaps between the simplicial two-edge chain
$\mathbf{P}_2$ and the classical switch chain $\mathbf{S}$: for $b = \binom{m}{2}$ and
$a = \mathrm{disjointEdgePairCount}(d)$, every $f \in \ell^2(\mathcal{R}_{\mathbf{d}}(m), \pi_m)$
satisfies
$$\frac{b}{3 a} \mathcal{E}_{\mathbf{P}_2}(f, f) \le \mathcal{E}_{\mathbf{S}}(f, f) \le
\frac{b}{2 a} \mathcal{E}_{\mathbf{P}_2}(f, f),$$
and consequently
$$\frac{b}{3 a} (1 - \lambda_2(\mathbf{P}_2)) \le 1 - \lambda_2(\mathbf{S}) \le
\frac{b}{2 a} (1 - \lambda_2(\mathbf{P}_2)).$$ -/
theorem classical_simplicial_comparison {V : Type*} [Fintype V] [DecidableEq V]
    {d : V → ℕ} (hd2 : HasTwoRealizations d) :
    let m := edgeCount d
    let b := (Nat.choose m 2 : ℝ)
    let a := (disjointEdgePairCount d : ℝ)
    let π := (switchComplex d).faceProb m m
    let P2 := (switchComplex d).downUpWalk m 2
    let S := classicalSwitchChain d
    (∀ f : (switchComplex d).Level m → ℝ,
      (b / (3 * a)) * dirichletEnergy π P2 f ≤ dirichletEnergy π S f ∧
        dirichletEnergy π S f ≤ (b / (2 * a)) * dirichletEnergy π P2 f) ∧
      ((b / (3 * a)) * (1 - P2.secondEigenvalue) ≤ 1 - S.secondEigenvalue ∧
        1 - S.secondEigenvalue ≤ (b / (2 * a)) * (1 - P2.secondEigenvalue)) := by
  intro m b a π P2 S
  have hd : SimpleGraph.IsGraphical d := (hasTwoRealizations_def d ▸ hd2).1
  obtain ⟨ha1, hm2⟩ := one_le_disjointEdgePairCount_of_hasTwoRealizations hd2
  have hnt : Nontrivial ((switchComplex d).Level m) :=
    nontrivial_switchComplex_top_of_hasTwoRealizations hd2
  have hpure := isPureOfDim_switchComplex hd
  have hb_pos : 0 < b := Nat.cast_pos.mpr (Nat.choose_pos hm2)
  have ha_pos : 0 < a := Nat.cast_pos.mpr ha1
  have hπ_prob := (switchComplex d).isProbDist_faceProb hpure le_rfl
  have hπ_pos := (switchComplex d).faceProb_pos hpure le_rfl
  have hP2_stoch := (switchComplex d).isStochasticMatrix_downUpWalk hpure hm2
  have hP2_rev := (switchComplex d).isReversibleMeasure_downUpWalk m 2
  obtain ⟨hS_stoch, hS_rev, _⟩ := classicalSwitchChain_markov_props hd
  have hoff_cmp : ∀ τ τ' : (switchComplex d).Level m, τ ≠ τ' →
      (b / (3 * a)) * P2 τ τ' ≤ S τ τ' ∧ S τ τ' ≤ (b / (2 * a)) * P2 τ τ' := by
    intro τ τ' hne
    by_cases hcard : (τ.1 ∩ τ'.1).card = m - 2
    · obtain ⟨hρ_lvl, hg2, hg3, _, _⟩ := switch_pair_structure hd hne hcard
      let ρ : (switchComplex d).Level (m - 2) := ⟨τ.1 ∩ τ'.1, hρ_lvl⟩
      have hP2_eq : P2 τ τ' = 1 / (b * ((((switchComplex d).link ρ.1).level 2).card : ℝ)) := by
        dsimp [P2]; rw [(switchComplex d).downUpWalk_apply, Nat.choose_symm hm2,
          sum_eq_single ρ]
        · have hsub : ρ.1 ⊆ τ.1 ∧ ρ.1 ⊆ τ'.1 := ⟨inter_subset_left, inter_subset_right⟩
          rw [ite_eq_left hsub]; ring
        · intro σ _ hσ_ne
          have hnot : ¬ (σ.1 ⊆ τ.1 ∧ σ.1 ⊆ τ'.1) := by
            rintro ⟨hs1, hs2⟩
            have hσc := ((switchComplex d).mem_level_iff (m - 2) σ.1).mp σ.2 |>.2
            have heq : σ.1 = ρ.1 :=
              eq_of_subset_of_card_le (subset_inter hs1 hs2) (by dsimp [ρ]; omega)
            exact hσ_ne (Subtype.ext heq)
          exact ite_eq_right hnot
        · intro habs; exact absurd (mem_univ ρ) habs
      have hS_eq : S τ τ' = 1 / (6 * a) := by
        dsimp [S]; rw [classicalSwitchChain_of_ne ha1 hne, ite_eq_left hcard]
      rw [hP2_eq, hS_eq]
      let g : ℝ := ((((switchComplex d).link ρ.1).level 2).card : ℝ)
      have hg2_r : (2 : ℝ) ≤ g := by
        change ((2 : ℕ) : ℝ) ≤ ((((switchComplex d).link ρ.1).level 2).card : ℝ)
        exact Nat.cast_le.mpr hg2
      have hg3_r : g ≤ 3 := by
        change ((((switchComplex d).link ρ.1).level 2).card : ℝ) ≤ ((3 : ℕ) : ℝ)
        exact Nat.cast_le.mpr hg3
      have hg_pos : 0 < g := by linarith
      refine ⟨?_, ?_⟩
      · have h1 : (b / (3 * a)) * (1 / (b * g)) = 1 / (3 * a * g) := by
          field_simp [hb_pos.ne', ha_pos.ne', hg_pos.ne']
        rw [h1]
        exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
      · have h1 : (b / (2 * a)) * (1 / (b * g)) = 1 / (2 * a * g) := by
          field_simp [hb_pos.ne', ha_pos.ne', hg_pos.ne']
        rw [h1]
        exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
    · have hlt : (τ.1 ∩ τ'.1).card < m - 2 :=
        lt_of_le_of_ne (inter_card_le_sub_two_of_ne hd hne) hcard
      have hP2_0 : P2 τ τ' = 0 := by
        dsimp [P2]; rw [(switchComplex d).downUpWalk_apply]
        have hs0 : (∑ σ : (switchComplex d).Level (m - 2),
            if σ.1 ⊆ τ.1 ∧ σ.1 ⊆ τ'.1 then
              1 / ((((switchComplex d).link σ.1).level 2).card : ℝ) else 0) = 0 :=
          sum_eq_zero fun σ _ ↦ ite_eq_right fun ⟨hs1, hs2⟩ ↦ by
            have hσc := ((switchComplex d).mem_level_iff (m - 2) σ.1).mp σ.2 |>.2
            have hle := card_le_card (subset_inter hs1 hs2)
            omega
        rw [hs0, mul_zero]
      have hS_0 : S τ τ' = 0 := by
        dsimp [S]; rw [classicalSwitchChain_of_ne ha1 hne, ite_eq_right hcard]
      rw [hP2_0, hS_0]; simp
  have henergy : ∀ f : (switchComplex d).Level m → ℝ,
      (b / (3 * a)) * dirichletEnergy π P2 f ≤ dirichletEnergy π S f ∧
        dirichletEnergy π S f ≤ (b / (2 * a)) * dirichletEnergy π P2 f := by
    intro f
    refine ⟨?_, ?_⟩
    · rw [dirichletEnergy_def, dirichletEnergy_def, ← mul_assoc, mul_comm (b / (3 * a)), mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
      rw [mul_sum]
      refine sum_le_sum fun τ _ ↦ ?_
      rw [mul_sum]
      refine sum_le_sum fun τ' _ ↦ ?_
      by_cases hne : τ = τ'
      · subst hne; simp
      · calc (b / (3 * a)) * (π τ * P2 τ τ' * (f τ - f τ') ^ 2)
            = π τ * ((b / (3 * a)) * P2 τ τ') * (f τ - f τ') ^ 2 := by ring
          _ ≤ π τ * S τ τ' * (f τ - f τ') ^ 2 :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left (hoff_cmp τ τ' hne).1 (hπ_pos τ).le) (sq_nonneg _)
    · rw [dirichletEnergy_def, dirichletEnergy_def, ← mul_assoc, mul_comm (b / (2 * a)), mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
      rw [mul_sum]
      refine sum_le_sum fun τ _ ↦ ?_
      rw [mul_sum]
      refine sum_le_sum fun τ' _ ↦ ?_
      by_cases hne : τ = τ'
      · subst hne; simp
      · calc π τ * S τ τ' * (f τ - f τ') ^ 2
            ≤ π τ * ((b / (2 * a)) * P2 τ τ') * (f τ - f τ') ^ 2 :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left (hoff_cmp τ τ' hne).2 (hπ_pos τ).le) (sq_nonneg _)
          _ = (b / (2 * a)) * (π τ * P2 τ τ' * (f τ - f τ') ^ 2) := by ring
  refine ⟨henergy, ?_, ?_⟩
  · refine le_one_sub_secondEigenvalue_of_poincare hS_stoch hS_rev hπ_prob hπ_pos fun f ↦ ?_
    calc ((b / (3 * a)) * (1 - P2.secondEigenvalue)) * probVar π f
        = (b / (3 * a)) * ((1 - P2.secondEigenvalue) * probVar π f) := by ring
      _ ≤ (b / (3 * a)) * dirichletEnergy π P2 f :=
          mul_le_mul_of_nonneg_left
            (spectralGap_mul_probVar_le_dirichletEnergy hP2_stoch hP2_rev hπ_prob hπ_pos f)
            (by positivity)
      _ ≤ dirichletEnergy π S f := (henergy f).1
  · have hpos_c : 0 < 2 * a / b := by positivity
    have hpoin_P2 : ((2 * a / b) * (1 - S.secondEigenvalue)) ≤ 1 - P2.secondEigenvalue := by
      refine le_one_sub_secondEigenvalue_of_poincare hP2_stoch hP2_rev hπ_prob hπ_pos fun f ↦ ?_
      have hS_poin := spectralGap_mul_probVar_le_dirichletEnergy hS_stoch hS_rev hπ_prob hπ_pos f
      have hle := hS_poin.trans (henergy f).2
      have hmul := mul_le_mul_of_nonneg_left hle hpos_c.le
      have hrhs : (2 * a / b) * ((b / (2 * a)) * dirichletEnergy π P2 f) =
          dirichletEnergy π P2 f := by
        field_simp [hb_pos.ne', ha_pos.ne']
      rwa [← mul_assoc, hrhs] at hmul
    have hmul2 := mul_le_mul_of_nonneg_left hpoin_P2 (by positivity : 0 ≤ b / (2 * a))
    have hlhs2 : (b / (2 * a)) * ((2 * a / b) * (1 - S.secondEigenvalue)) =
        1 - S.secondEigenvalue := by
      field_simp [hb_pos.ne', ha_pos.ne']
    rwa [hlhs2] at hmul2

/-- Two-sided second eigenvalue estimate for the classical switch chain $\mathbf{S}$:
there exists an absolute constant $C > 0$ such that whenever $m \ge C \Delta^8$,
$$1 - \frac{2}{m} \le \lambda_2(\mathbf{S}) \le 1 - \frac{1}{C m}.$$ -/
theorem classical_switch_eigenvalue.{u} :
    ∃ C : ℝ, 0 < C ∧
      ∀ {V : Type u} [Fintype V] [DecidableEq V] {d : V → ℕ},
        HasTwoRealizations d →
        C * (maxDegree d : ℝ) ^ 8 ≤ (edgeCount d : ℝ) →
        1 - 2 / (edgeCount d : ℝ) ≤ (classicalSwitchChain d).secondEigenvalue ∧
          (classicalSwitchChain d).secondEigenvalue ≤
            1 - 1 / (C * (edgeCount d : ℝ)) := by
  obtain ⟨C₀, hC₀_pos, heig_P2⟩ := two_edge_eigenvalue.{u}
  let C : ℝ := 3 * max C₀ 4
  have hC_pos : 0 < C := by
    have : 0 < max C₀ 4 := lt_of_lt_of_le hC₀_pos (le_max_left _ _)
    positivity
  refine ⟨C, hC_pos, ?_⟩
  intro V _ _ d hd2 hmC
  have hd : SimpleGraph.IsGraphical d := (hasTwoRealizations_def d ▸ hd2).1
  obtain ⟨ha1, hm2⟩ := one_le_disjointEdgePairCount_of_hasTwoRealizations hd2
  let m := edgeCount d
  have hΔ : 1 ≤ maxDegree d := one_le_maxDegree_of_edgeCount_pos (by omega)
  have hm_4Δ : 4 * maxDegree d ≤ m := by
    have hΔ7 : 1 ≤ maxDegree d ^ 7 := one_le_pow₀ hΔ
    have hΔ_le : maxDegree d ≤ maxDegree d ^ 8 := by
      calc maxDegree d = maxDegree d * 1 := (mul_one _).symm
        _ ≤ maxDegree d * maxDegree d ^ 7 := Nat.mul_le_mul_left _ hΔ7
        _ = maxDegree d ^ 8 := by ring
    have h4_le_C : (4 : ℝ) ≤ C := by
      have : (4 : ℝ) ≤ max C₀ 4 := le_max_right _ _
      linarith
    have hreal : (4 * maxDegree d : ℝ) ≤ (m : ℝ) := by
      have hΔ_r : (maxDegree d : ℝ) ≤ (maxDegree d : ℝ) ^ 8 := by exact_mod_cast hΔ_le
      calc (4 * maxDegree d : ℝ)
          ≤ 4 * (maxDegree d : ℝ) ^ 8 := mul_le_mul_of_nonneg_left hΔ_r (by norm_num)
        _ ≤ C * (maxDegree d : ℝ) ^ 8 := mul_le_mul_of_nonneg_right h4_le_C (by positivity)
        _ ≤ (m : ℝ) := hmC
    exact_mod_cast hreal
  obtain ⟨ha_le_b, hb_le_2a⟩ := disjointEdgePairCount_bounds_of_four_mul_maxDegree hd hΔ hm_4Δ
  have hm_C0 : C₀ * (maxDegree d : ℝ) ^ 8 ≤ (m : ℝ) := by
    have hC0_le_C : C₀ ≤ C := by
      have : C₀ ≤ max C₀ 4 := le_max_left _ _
      linarith [hC₀_pos]
    exact (mul_le_mul_of_nonneg_right hC0_le_C (by positivity)).trans hmC
  obtain ⟨hP2_lb, hP2_ub⟩ := heig_P2 hd2 hm_C0
  obtain ⟨_, hgap_lb, hgap_ub⟩ := classical_simplicial_comparison hd2
  let b : ℝ := (Nat.choose m 2 : ℝ)
  let a : ℝ := (disjointEdgePairCount d : ℝ)
  have ha_pos : 0 < a := Nat.cast_pos.mpr ha1
  have hm_pos : 0 < (m : ℝ) := by positivity
  have hratio_ub : b / (2 * a) ≤ 1 := by
    rw [div_le_one (by positivity)]
    have hr : (Nat.choose m 2 : ℝ) ≤ ((2 * disjointEdgePairCount d : ℕ) : ℝ) :=
      Nat.cast_le.mpr hb_le_2a
    push_cast at hr
    exact hr
  have hratio_lb : (1 / 3 : ℝ) ≤ b / (3 * a) := by
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    have hr : a ≤ b := Nat.cast_le.mpr ha_le_b
    linarith
  have hP2_gap_nn : 0 ≤ 1 - ((switchComplex d).downUpWalk m 2).secondEigenvalue := by
    have : 0 ≤ 1 / (C₀ * (m : ℝ)) := by positivity
    linarith
  refine ⟨?_, ?_⟩
  · have h1 : 1 - (classicalSwitchChain d).secondEigenvalue ≤ 2 / (m : ℝ) := by
      calc 1 - (classicalSwitchChain d).secondEigenvalue
          ≤ (b / (2 * a)) * (1 - ((switchComplex d).downUpWalk m 2).secondEigenvalue) := hgap_ub
        _ ≤ 1 * (1 - ((switchComplex d).downUpWalk m 2).secondEigenvalue) :=
            mul_le_mul_of_nonneg_right hratio_ub hP2_gap_nn
        _ ≤ 2 / (m : ℝ) := by linarith
    linarith
  · have hC0_le_max : C₀ ≤ max C₀ 4 := le_max_left _ _
    have h1 : 1 / (C * (m : ℝ)) ≤ 1 - (classicalSwitchChain d).secondEigenvalue := by
      calc 1 / (C * (m : ℝ))
          ≤ 1 / ((3 * C₀) * (m : ℝ)) := by
            refine one_div_le_one_div_of_le (by positivity) ?_
            have : 3 * C₀ ≤ C := by dsimp [C]; linarith
            exact mul_le_mul_of_nonneg_right this hm_pos.le
        _ = (1 / 3 : ℝ) * (1 / (C₀ * (m : ℝ))) := by
            field_simp [hC₀_pos.ne', hm_pos.ne']
        _ ≤ (b / (3 * a)) * (1 - ((switchComplex d).downUpWalk m 2).secondEigenvalue) :=
            mul_le_mul hratio_lb (by linarith) (by positivity) (by positivity)
        _ ≤ 1 - (classicalSwitchChain d).secondEigenvalue := hgap_lb
    linarith

end SimplicialComparison

end Papers.arxiv_2610_09506
