module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John Byrne, Colby Sherwood, Brian Wilmarth,
   "Clean handshake sequences", arXiv:2610.17602 (v2), https://arxiv.org/abs/2610.17602.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.Set.Card
public import Papers.arxiv_2610_17602.DirectContam

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Combinatorics.SimpleGraph.Maps
import Mathlib.Data.Finset.Card
import Mathlib.Order.Filter.AtTopBot.Archimedean

/-!
# `moc`-Stability Reduction, Asymptotic Glove Number, and Prism Non-Example

This module formalizes the induced-subgraph reduction to `moc`, the main asymptotic theorem for
`moc`-stable graph sequences (`\label{generalization}`), and the matched-cliques prism non-example
from Byrne, Sherwood, and Wilmarth (*Clean handshake sequences*, `arXiv:2610.17602v2`), under
standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2610.17602».exists_induced_subgraph_moc_le_gloveNumber`
- `Papers.«arxiv-2610.17602».gloveNumber_ge_moc_sub_of_isMocStable`
- `Papers.«arxiv-2610.17602».isLittleO_moc_sub_gloveNumber_of_isMocStable`
- `Papers.«arxiv-2610.17602».generalization`
- `Papers.«arxiv-2610.17602».moc_matchedCliques`
- `Papers.«arxiv-2610.17602».not_isLittleO_moc_sub_gloveNumber_matchedCliques`
- `Papers.«arxiv-2610.17602».not_isMocStable_matchedCliques`

## Source correspondence

- `revised.tex` (`arXiv:2610.17602v2`, lines 242–249, 399–403): `\label{generalization}` and the
  matched-cliques prism non-example (line 248).
-/

public section

namespace Papers.arxiv_2610_17602

open SimpleGraph

/-! ### Quantitative core reduction and asymptotic theorem for `moc`-stable sequences -/

/-- Quantitative subgraph reduction for any finite graph `G` and threshold `C ≥ 1`: deleting
vertices touching at least `C` gloves in an optimal clean sequence (`Sᶜ.ncard * C ≤ 2 * gl(G)`)
and deleting single-gloved, `(α, α)`, and unstable edges (`≤ (C^2 + 5) * |V|` edges) produces a
subgraph `H₁ ≤ G[S]` satisfying `moc(H₁) ≤ gl(G)`. -/
theorem exists_induced_subgraph_moc_le_gloveNumber {V : Type*} [Finite V]
    (G : SimpleGraph V) {C : ℕ} (_hC : 1 ≤ C) :
    ∃ (S : Set V) (H₁ : SimpleGraph S),
      Sᶜ.ncard * C ≤ 2 * gloveNumber G ∧
      H₁ ≤ G.induce S ∧
      (((G.induce S).edgeSet \ H₁.edgeSet).ncard) ≤ (C ^ 2 + 5) * Nat.card V ∧
      moc H₁ ≤ gloveNumber G := by
  classical
  have : Fintype V := Fintype.ofFinite V
  obtain ⟨s, hs, hc, hcost⟩ := exists_clean_handshakeSeq_cost_eq_gloveNumber G
  have hgl_le_card : gloveNumber G ≤ Nat.card V := (gloveNumber_le_moc G).trans (moc_le_card G)
  let V₁ : Set V := {v : V | C ≤ {g : ℕ | ∃ h ∈ s, h.TouchesGlove v g}.ncard}
  let S : Set V := V₁ᶜ
  have hSc_bound : Sᶜ.ncard * C ≤ 2 * gloveNumber G := by
    rw [compl_compl, ← hcost]
    exact ncard_highTouchVerts_mul_le_two_mul_cost hc C
  let E_single : Set (Sym2 V) := {e : Sym2 V | ∃ h ∈ s, ¬ h.IsDouble ∧ h.edge = e}
  have hEs_bound : E_single.ncard ≤ Nat.card V :=
    (ncard_singleGloved_edges_le_cost hc).trans (hcost.trans_le hgl_le_card)
  let HV : SimpleGraph V :=
    { Adj u v := G.Adj u v ∧ u ∈ S ∧ v ∈ S ∧ s(u, v) ∉ E_single
      symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.2.1, h.2.1, by simpa [Sym2.eq_swap] using h.2.2.2⟩⟩
      loopless := ⟨fun _ h ↦ h.1.ne rfl⟩ }
  have hHV_le : HV ≤ G := fun _ _ h ↦ h.1
  obtain ⟨s', hsub', hs', hc', hcost', htsub'⟩ := subseq_isClean_of_subgraph hHV_le hs hc
  have hdbl' : ∀ h ∈ s', h.IsDouble := by
    intro h hh; by_contra hnd
    have hedge : h.edge ∈ HV.edgeSet := hs'.edge_mem hh
    rw [Handshake.edge_def, mem_edgeSet] at hedge
    exact hedge.2.2.2 ⟨h, hsub'.mem hh, hnd, rfl⟩
  have htouch' : ∀ v : V, {g : ℕ | ∃ h ∈ s', h.TouchesGlove v g}.ncard ≤ C := by
    intro v
    by_cases hvS : v ∈ S
    · have hfin : {g : ℕ | ∃ h ∈ s, h.TouchesGlove v g}.Finite :=
        (usedGloves_finite s).subset fun g ⟨h, hh, htg⟩ ↦
          mem_usedGloves.mpr ⟨h, hh, Handshake.touchesGlove_mem_usedGloves htg⟩
      exact (Set.ncard_le_ncard (htsub' v) hfin).trans (Nat.le_of_lt (not_le.mp hvS))
    · have hemp : {g : ℕ | ∃ h ∈ s', h.TouchesGlove v g} = ∅ := by
        refine Set.eq_empty_iff_forall_notMem.mpr ?_
        rintro g ⟨h, hh, side, _, hts⟩
        have hadj := hs'.adj hh
        rcases h with ⟨x, a, y⟩ | ⟨x, a, b, hab, y⟩
        · exact hdbl' _ hh
        · rw [Handshake.touchesSide_double] at hts
          rcases hts with ⟨rfl, _⟩ | ⟨rfl, _⟩
          · exact hvS hadj.2.1
          · exact hvS hadj.2.2.1
      rw [hemp, Set.ncard_empty]; exact Nat.zero_le C
  obtain ⟨s'', hs'', hc'', hdbl'', hcost'', htouch'', hdir''⟩ :=
    exists_clean_seq_direct_sameSingle hs' hc' hdbl' htouch'
  have hcost''_le : cost s'' ≤ gloveNumber G := (hcost''.trans hcost').trans_eq hcost
  let BadIdx : Finset (Fin s''.length) := Finset.univ.filter fun i ↦
    handshakeContamType (contamBefore s'' i.1) s''[i.1] = .sameSingle ∨
      ¬ (handshakeContamType (contamBefore s'' i.1) s''[i.1]).IsStable
  have hBad_card : BadIdx.card ≤ (C ^ 2 + 4) * Nat.card V := by
    have hunion : BadIdx =
        (Finset.univ.filter fun i : Fin s''.length ↦
          handshakeContamType (contamBefore s'' i.1) s''[i.1] = .sameSingle) ∪
        (Finset.univ.filter fun i : Fin s''.length ↦
          ¬ (handshakeContamType (contamBefore s'' i.1) s''[i.1]).IsStable) := by
      ext i; simp [BadIdx]
    rw [hunion]
    calc _ ≤ _ + _ := Finset.card_union_le _ _
      _ ≤ C ^ 2 * Nat.card V + 4 * cost s'' :=
          add_le_add (count_sameSingle_le hs'' hc'' hdbl'' htouch'' hdir'')
            (count_unstable_double_le hdbl'')
      _ ≤ C ^ 2 * Nat.card V + 4 * Nat.card V :=
          Nat.add_le_add_left (Nat.mul_le_mul_left 4 (hcost''_le.trans hgl_le_card)) _
      _ = (C ^ 2 + 4) * Nat.card V := by ring
  let H₁V : SimpleGraph V :=
    { Adj u v := ∃ i : Fin s''.length, i ∉ BadIdx ∧ s''[i.1].edge = s(u, v)
      symm := ⟨fun _ _ ⟨i, hi, he⟩ ↦ ⟨i, hi, he.trans Sym2.eq_swap⟩⟩
      loopless := ⟨fun u ⟨i, _, he⟩ ↦
        HV.loopless.irrefl u (HV.mem_edgeSet.mp (he ▸ hs''.edge_mem (List.getElem_mem i.2)))⟩ }
  have hH₁V_le_HV : H₁V ≤ HV := fun _ _ ⟨i, _, he⟩ ↦
    HV.mem_edgeSet.mp (he ▸ hs''.edge_mem (List.getElem_mem i.2))
  let U_set : Set V := {v : V | ∃ g : ℕ, GetsFreshGlove s'' v g}
  let W_set : Set V := {v : V | ∃ p : Fin s''.length × GloveSide ℕ,
    s''[p.1.1].TouchesSide v p.2 ∧ 2 ≤ (contamBefore s'' p.1.1 p.2.flip).ncard}
  have hU_card : U_set.ncard ≤ cost s'' := by
    let fU : U_set → ℕ := fun v ↦ v.2.choose
    have hfU_mem : ∀ v : U_set, fU v ∈ usedGloves s'' := fun v ↦ by
      obtain ⟨side, hsg, hfs⟩ := getsFreshGlove_iff.mp v.2.choose_spec
      obtain ⟨j, hj, hts, _, _⟩ := getsFreshSide_iff.mp hfs
      exact mem_usedGloves.mpr ⟨s''[j], List.getElem_mem hj,
        hsg ▸ Handshake.touchesGlove_mem_usedGloves ⟨side, rfl, hts⟩⟩
    have hfU_inj : Function.Injective fU := fun v₁ v₂ hg ↦ by
      obtain ⟨s₁, hs₁g, hfs₁⟩ := getsFreshGlove_iff.mp v₁.2.choose_spec
      obtain ⟨s₂, hs₂g, hfs₂⟩ := getsFreshGlove_iff.mp v₂.2.choose_spec
      exact Subtype.ext (getsFreshSide_unique_of_isDouble hdbl'' hfs₁ hfs₂
        (hs₁g.trans (hg.trans hs₂g.symm))).1
    have hrg : U_set.ncard = (Set.range fU).ncard :=
      (Nat.card_coe_set_eq U_set).symm.trans (Set.ncard_range_of_injective hfU_inj).symm
    rw [hrg, cost_def]
    exact Set.ncard_le_ncard (Set.range_subset_iff.mpr hfU_mem) (usedGloves_finite s'')
  have hW_card : W_set.ncard ≤ cost s'' := by
    let pickW : W_set → Fin s''.length × GloveSide ℕ := fun v ↦ v.2.choose
    have hpickW : ∀ v : W_set, s''[(pickW v).1.1].TouchesSide v.1 (pickW v).2 ∧
        2 ≤ (contamBefore s'' (pickW v).1.1 (pickW v).2.flip).ncard := fun v ↦ v.2.choose_spec
    let fW : W_set → ℕ := fun v ↦ (pickW v).2.glove
    have hfW_mem : ∀ v : W_set, fW v ∈ usedGloves s'' := fun v ↦
      mem_usedGloves.mpr ⟨s''[(pickW v).1.1], List.getElem_mem (pickW v).1.2,
        Handshake.touchesGlove_mem_usedGloves ⟨(pickW v).2, rfl, (hpickW v).1⟩⟩
    have hfW_inj : Function.Injective fW := by
      intro v₁ v₂ hg
      have hs₁ := hpickW v₁; have hs₂ := hpickW v₂
      rcases GloveSide.eq_or_eq_flip_of_glove_eq
        (hg : (pickW v₁).2.glove = (pickW v₂).2.glove) with hside | hside
      · exact Subtype.ext (hc''.touchesSide_unique (List.getElem_mem (pickW v₁).1.2)
          (List.getElem_mem (pickW v₂).1.2) hs₁.1 (hside ▸ hs₂.1))
      · exfalso
        have hbad : ∀ (j₁ j₂ : Fin s''.length) (d₁ d₂ : GloveSide ℕ) (w₂ : V),
            j₁.1 ≤ j₂.1 → d₁.flip = d₂ → 2 ≤ (contamBefore s'' j₁.1 d₁.flip).ncard →
            s''[j₂.1].TouchesSide w₂ d₂ → False := by
          intro j₁ j₂ d₁ d₂ w₂ hle hdf h2 hts₂
          have hsub : contamBefore s'' j₁.1 d₁.flip ⊆ {w₂} := hdf ▸
            (contamBefore_mono s'' hle d₂).trans
              (stepIsClean_touchesSide ((isClean_iff_forall_getElem s'').mp hc'' j₂.1 j₂.2) hts₂)
          have hle1 : (contamBefore s'' j₁.1 d₁.flip).ncard ≤ 1 := by
            simpa using Set.ncard_le_ncard hsub (Set.finite_singleton _)
          exact absurd (h2.trans hle1) (by decide)
        rcases le_total (pickW v₁).1.1 (pickW v₂).1.1 with hle | hle
        · exact hbad (pickW v₁).1 (pickW v₂).1 (pickW v₁).2 (pickW v₂).2 v₂.1 hle
            hside.symm hs₁.2 hs₂.1
        · exact hbad (pickW v₂).1 (pickW v₁).1 (pickW v₂).2 (pickW v₁).2 v₁.1 hle
            (by rw [hside, GloveSide.flip_flip]) hs₂.2 hs₁.1
    have hrg : W_set.ncard = (Set.range fW).ncard :=
      (Nat.card_coe_set_eq W_set).symm.trans (Set.ncard_range_of_injective hfW_inj).symm
    rw [hrg, cost_def]
    exact Set.ncard_le_ncard (Set.range_subset_iff.mpr hfW_mem) (usedGloves_finite s'')
  have hcov_H₁V : IsTwoCliqueCover H₁V U_set W_set := by
    rw [isTwoCliqueCover_iff]
    rintro u v ⟨i, hi_good, hedge⟩
    simp only [BadIdx, Finset.mem_filter, Finset.mem_univ, true_and, not_or, not_not] at hi_good
    rcases hsi : s''[i.1] with ⟨x, a, y⟩ | ⟨x, a, b, hab, y⟩
    · exact (not_single_of_isDouble hdbl'' i.2 hsi).elim
    · rw [hsi, handshakeContamType_double] at hi_good
      have hdich := stable_double_dichotomy
        (contamBefore_finite s'' i.1 a.flip) (contamBefore_finite s'' i.1 b.flip)
        hi_good.2 hi_good.1
      rw [hsi, Handshake.edge_double] at hedge
      have huv_eq := Sym2.eq_iff.mp hedge
      rcases hdich with ⟨ha0, hb0⟩ | ⟨ha2, hb2⟩
      · have hxU : x ∈ U_set := ⟨a.glove, getsFreshGlove_iff.mpr ⟨a, rfl,
          getsFreshSide_of_touchesSide_of_flip_empty hc'' hdbl'' i.2
            (by rw [hsi, Handshake.touchesSide_double]; exact Or.inl ⟨rfl, rfl⟩) ha0⟩⟩
        have hyU : y ∈ U_set := ⟨b.glove, getsFreshGlove_iff.mpr ⟨b, rfl,
          getsFreshSide_of_touchesSide_of_flip_empty hc'' hdbl'' i.2
            (by rw [hsi, Handshake.touchesSide_double]; exact Or.inr ⟨rfl, rfl⟩) hb0⟩⟩
        rcases huv_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Or.inl ⟨hxU, hyU⟩
        · exact Or.inl ⟨hyU, hxU⟩
      · have hxW : x ∈ W_set :=
          ⟨(i, a), by rw [hsi, Handshake.touchesSide_double]; exact Or.inl ⟨rfl, rfl⟩, ha2⟩
        have hyW : y ∈ W_set :=
          ⟨(i, b), by rw [hsi, Handshake.touchesSide_double]; exact Or.inr ⟨rfl, rfl⟩, hb2⟩
        rcases huv_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Or.inr ⟨hxW, hyW⟩
        · exact Or.inr ⟨hyW, hxW⟩
  have hmoc_H₁V : moc H₁V ≤ gloveNumber G :=
    (moc_le_of_isTwoCliqueCover H₁V hcov_H₁V).trans ((max_le hU_card hW_card).trans hcost''_le)
  let H₁ : SimpleGraph S := H₁V.induce S
  have hH₁_le : H₁ ≤ G.induce S := fun _ _ h ↦ hHV_le (hH₁V_le_HV h)
  have hmoc_H₁ : moc H₁ ≤ gloveNumber G :=
    (moc_le_of_embedding (SimpleGraph.Embedding.induce S)).trans hmoc_H₁V
  have hedge_del : ((G.induce S).edgeSet \ H₁.edgeSet).ncard ≤ (C ^ 2 + 5) * Nat.card V := by
    let ι : S ↪ V := Function.Embedding.subtype (· ∈ S)
    let BadEdges : Set (Sym2 V) := (fun i : Fin s''.length ↦ s''[i.1].edge) '' (BadIdx : Set _)
    have hBadE_card : BadEdges.ncard ≤ (C ^ 2 + 4) * Nat.card V := by
      calc BadEdges.ncard
          = ((BadIdx.image fun i : Fin s''.length ↦ s''[i.1].edge) : Set (Sym2 V)).ncard := by
              rw [Finset.coe_image]
        _ = (BadIdx.image fun i : Fin s''.length ↦ s''[i.1].edge).card := Set.ncard_coe_finset _
        _ ≤ BadIdx.card := Finset.card_image_le
        _ ≤ (C ^ 2 + 4) * Nat.card V := hBad_card
    have himg_sub : ι.sym2Map '' ((G.induce S).edgeSet \ H₁.edgeSet) ⊆ E_single ∪ BadEdges := by
      rintro _ ⟨e, ⟨heG, he_notH₁⟩, rfl⟩
      induction e using Sym2.ind with | _ u v =>
      rw [mem_edgeSet] at heG he_notH₁
      change G.Adj u.1 v.1 at heG
      change ¬ H₁V.Adj u.1 v.1 at he_notH₁
      change s(u.1, v.1) ∈ E_single ∪ BadEdges
      by_cases hes : s(u.1, v.1) ∈ E_single
      · exact Or.inl hes
      · right
        obtain ⟨h, hh, hhe⟩ := hs''.2 s(u.1, v.1) (HV.mem_edgeSet.mpr ⟨heG, u.2, v.2, hes⟩)
        obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hh
        exact ⟨⟨idx, hidx⟩, by by_contra hi_not; exact he_notH₁ ⟨⟨idx, hidx⟩, hi_not, hhe⟩, hhe⟩
    calc ((G.induce S).edgeSet \ H₁.edgeSet).ncard
        = (ι.sym2Map '' ((G.induce S).edgeSet \ H₁.edgeSet)).ncard :=
            (Set.ncard_image_of_injective _ ι.sym2Map.injective).symm
      _ ≤ (E_single ∪ BadEdges).ncard := Set.ncard_le_ncard himg_sub (Set.toFinite _)
      _ ≤ E_single.ncard + BadEdges.ncard := Set.ncard_union_le _ _
      _ ≤ Nat.card V + (C ^ 2 + 4) * Nat.card V := add_le_add hEs_bound hBadE_card
      _ = (C ^ 2 + 5) * Nat.card V := by ring
  exact ⟨S, H₁, hSc_bound, hH₁_le, hedge_del, hmoc_H₁⟩

/-- Quantitative lower bound for `moc`-stable graph sequences: for every `ε > 0` there exists `M`
such that `gl(G n) ≥ moc(G n) - ε * |V(G n)| - M` for all `n`. -/
theorem gloveNumber_ge_moc_sub_of_isMocStable {V : ℕ → Type*} [∀ n, Finite (V n)]
    {G : ∀ n : ℕ, SimpleGraph (V n)} (hG : IsMocStable G) {ε : ℝ} (hε : 0 < ε) :
    ∃ M : ℝ, ∀ n : ℕ,
      (moc (G n) : ℝ) - ε * (Nat.card (V n) : ℝ) - M ≤ (gloveNumber (G n) : ℝ) := by
  obtain ⟨δ, hδ, hstab⟩ := isMocStable_iff.mp hG ε hε
  obtain ⟨C₀, hC₀⟩ := exists_nat_gt (2 / δ)
  let C : ℕ := max 1 C₀
  have hC1 : 1 ≤ C := le_max_left 1 C₀
  have hC_pos : (0 : ℝ) < (C : ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hC1
  have h2_le : (2 : ℝ) ≤ δ * (C : ℝ) := by
    have hlt : 2 / δ < (C : ℝ) := lt_of_lt_of_le hC₀ (by exact_mod_cast le_max_right 1 C₀)
    exact mul_comm (C : ℝ) δ ▸ ((div_lt_iff₀ hδ).mp hlt).le
  let K : ℝ := ((C ^ 2 + 5 : ℕ) : ℝ)
  obtain ⟨M, hM⟩ := hstab K (Nat.cast_nonneg _)
  refine ⟨M, fun n ↦ ?_⟩
  obtain ⟨S, H₁, hSc, hH₁_le, hedge, hmoc_le⟩ :=
    exists_induced_subgraph_moc_le_gloveNumber (G n) hC1
  have hgl_le_n : gloveNumber (G n) ≤ Nat.card (V n) :=
    (gloveNumber_le_moc (G n)).trans (moc_le_card (G n))
  have hSc_real : (Sᶜ.ncard : ℝ) ≤ δ * (Nat.card (V n) : ℝ) := by
    have hmul : (Sᶜ.ncard : ℝ) * (C : ℝ) ≤ δ * (Nat.card (V n) : ℝ) * (C : ℝ) := by
      calc (Sᶜ.ncard : ℝ) * (C : ℝ)
          ≤ 2 * (gloveNumber (G n) : ℝ) := by exact_mod_cast hSc
        _ ≤ 2 * (Nat.card (V n) : ℝ) :=
            mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hgl_le_n) (by norm_num)
        _ ≤ (δ * (C : ℝ)) * (Nat.card (V n) : ℝ) :=
            mul_le_mul_of_nonneg_right h2_le (Nat.cast_nonneg _)
        _ = δ * (Nat.card (V n) : ℝ) * (C : ℝ) := by ring
    exact le_of_mul_le_mul_right hmul hC_pos
  have hedge_real : ((((G n).induce S).edgeSet \ H₁.edgeSet).ncard : ℝ) ≤
      K * (Nat.card (V n) : ℝ) := by dsimp only [K]; exact_mod_cast hedge
  exact (hM n S H₁ hSc_real hH₁_le hedge_real).trans (Nat.cast_le.mpr hmoc_le)

/-- Asymptotic equivalence `moc(G n) - o(|V n|) ≤ gl(G n) ≤ moc(G n)` for any `moc`-stable graph
sequence whose vertex counts tend to infinity. -/
theorem isLittleO_moc_sub_gloveNumber_of_isMocStable {V : ℕ → Type*} [∀ n, Finite (V n)]
    {G : ∀ n : ℕ, SimpleGraph (V n)} (hG : IsMocStable G)
    (hcard : Filter.Tendsto (fun n : ℕ ↦ Nat.card (V n)) Filter.atTop Filter.atTop) :
    (∀ n : ℕ, gloveNumber (G n) ≤ moc (G n)) ∧
      ((fun n : ℕ ↦ (moc (G n) : ℝ) - (gloveNumber (G n) : ℝ)) =o[Filter.atTop]
        (fun n : ℕ ↦ (Nat.card (V n) : ℝ))) := by
  refine ⟨fun n ↦ gloveNumber_le_moc (G n), Asymptotics.isLittleO_iff.mpr fun c hc ↦ ?_⟩
  obtain ⟨M, hM⟩ := gloveNumber_ge_moc_sub_of_isMocStable hG (half_pos hc)
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (2 * max M 0 / c)
  filter_upwards [Filter.tendsto_atTop.mp hcard N₀] with n hn
  have hsub_nonneg : 0 ≤ (moc (G n) : ℝ) - (gloveNumber (G n) : ℝ) :=
    sub_nonneg.mpr (Nat.cast_le.mpr (gloveNumber_le_moc (G n)))
  have hM_bound : max M 0 ≤ (c / 2) * (Nat.card (V n) : ℝ) := by
    have hmul := (div_lt_iff₀ hc).mp (lt_of_lt_of_le hN₀ (Nat.cast_le.mpr hn))
    linarith
  have hMn := hM n
  have hM_le : M ≤ max M 0 := le_max_left M 0
  rw [Real.norm_of_nonneg hsub_nonneg, Real.norm_of_nonneg (Nat.cast_nonneg _)]
  linarith

/-- Main asymptotic theorem for `moc`-stable sequences of `n`-vertex graphs:
`moc(G_n) - o(n) ≤ gl(G_n) ≤ moc(G_n)`. -/
theorem generalization {G : ∀ n : ℕ, SimpleGraph (Fin n)} (hG : IsMocStable G) :
    (∀ n : ℕ, gloveNumber (G n) ≤ moc (G n)) ∧
      ((fun n : ℕ ↦ (moc (G n) : ℝ) - (gloveNumber (G n) : ℝ)) =o[Filter.atTop]
        (fun n : ℕ ↦ (n : ℝ))) := by
  have hcard : Filter.Tendsto (fun n : ℕ ↦ Nat.card (Fin n)) Filter.atTop Filter.atTop := by
    simp only [Nat.card_eq_fintype_card, Fintype.card_fin]
    exact Filter.tendsto_id
  have ⟨hub, ho⟩ := isLittleO_moc_sub_gloveNumber_of_isMocStable hG hcard
  exact ⟨hub, by simpa using ho⟩

/-! ### Prism non-example (`matchedCliques`) -/

/-- Exact minimum order of covering by two cliques for `matchedCliques p` (`K_p ∪ K_p` with a
perfect matching on `n = 2p` vertices): `moc(matchedCliques p) = ⌈3p / 2⌉ = (6 * p + 3) / 4`. -/
theorem moc_matchedCliques (p : ℕ) :
    moc (matchedCliques p) = (6 * p + 3) / 4 := by
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · have hbot : matchedCliques 0 = ⊥ := by ext (i | i) _ <;> exact i.elim0
    rw [hbot, moc_bot]
  · have hnoniso : nonIsolatedSet (matchedCliques p) = Set.univ := by
      ext u; simp only [mem_nonIsolatedSet, Set.mem_univ, iff_true]
      rcases u with i | i
      · exact ⟨.inr i, matchedCliques_adj_inl_inr.mpr rfl⟩
      · exact ⟨.inl i, matchedCliques_adj_inr_inl.mpr rfl⟩
    have hv' : nonIsolatedVerts (matchedCliques p) = 2 * p := by
      rw [nonIsolatedVerts_def, hnoniso, Set.ncard_univ]; simp; omega
    have hmax_le : maxComplBipartite (matchedCliques p) ≤ p / 2 := by
      refine maxComplBipartite_le fun t ht ↦ ?_
      rcases Nat.eq_zero_or_pos t with rfl | ht_pos
      · exact Nat.zero_le _
      · obtain ⟨A, B, _, _, hdisj, hAc, hBc, hno⟩ := ht
        have hhalf : ∀ (X Y : Set (Fin p ⊕ Fin p)), Disjoint X Y →
            X.ncard = t → Y.ncard = t → (∀ a ∈ X, ∀ b ∈ Y, ¬ (matchedCliques p).Adj a b) →
            ∀ i₀ : Fin p, .inl i₀ ∈ X → 2 * t ≤ p := by
          intro X Y hXY hXc hYc hnoXY i₀ hi₀
          obtain ⟨y₀, hy₀⟩ := (Set.ncard_pos (Set.toFinite Y)).mp (hYc ▸ ht_pos)
          have hY_inr : ∀ u ∈ Y, ∃ j, u = .inr j := by
            rintro (j | j) hj
            · have hij : i₀ ≠ j := fun h ↦ Set.disjoint_left.mp hXY hi₀ (h ▸ hj)
              exact (hnoXY _ hi₀ _ hj (matchedCliques_adj_inl_inl.mpr hij)).elim
            · exact ⟨j, rfl⟩
          obtain ⟨j₀, rfl⟩ := hY_inr y₀ hy₀
          have hX_inl : ∀ u ∈ X, ∃ i, u = .inl i := by
            rintro (i | i) hi
            · exact ⟨i, rfl⟩
            · have hij : i ≠ j₀ := fun h ↦ Set.disjoint_left.mp hXY (h ▸ hi) hy₀
              exact (hnoXY _ hi _ hy₀ (matchedCliques_adj_inr_inr.mpr hij)).elim
          let X' : Set (Fin p) := Sum.inl ⁻¹' X
          let Y' : Set (Fin p) := Sum.inr ⁻¹' Y
          have hX_eq : X = Sum.inl '' X' := Set.ext fun u ↦
            ⟨fun hu ↦ by obtain ⟨i, rfl⟩ := hX_inl u hu; exact ⟨i, hu, rfl⟩,
             fun ⟨_, hi, h⟩ ↦ h ▸ hi⟩
          have hY_eq : Y = Sum.inr '' Y' := Set.ext fun u ↦
            ⟨fun hu ↦ by obtain ⟨j, rfl⟩ := hY_inr u hu; exact ⟨j, hu, rfl⟩,
             fun ⟨_, hj, h⟩ ↦ h ▸ hj⟩
          have hX'c : X'.ncard = t := by
            rw [← Set.ncard_image_of_injective X' Sum.inl_injective, ← hX_eq, hXc]
          have hY'c : Y'.ncard = t := by
            rw [← Set.ncard_image_of_injective Y' Sum.inr_injective, ← hY_eq, hYc]
          have hdisj' : Disjoint X' Y' := Set.disjoint_left.mpr fun i hiX hiY ↦
            hnoXY (.inl i) hiX (.inr i) hiY (matchedCliques_adj_inl_inr.mpr rfl)
          have hun : (X' ∪ Y').ncard = 2 * t := by
            rw [Set.ncard_union_eq hdisj' (Set.toFinite _) (Set.toFinite _), hX'c, hY'c]; omega
          have hle_p : (X' ∪ Y').ncard ≤ p := by
            simpa using Set.ncard_le_ncard (Set.subset_univ (X' ∪ Y')) Set.finite_univ
          omega
        obtain ⟨a₀, ha₀⟩ := (Set.ncard_pos (Set.toFinite A)).mp (hAc ▸ ht_pos)
        obtain ⟨b₀, hb₀⟩ := (Set.ncard_pos (Set.toFinite B)).mp (hBc ▸ ht_pos)
        have h2t_le : 2 * t ≤ p := by
          rcases a₀ with i₀ | i₀
          · exact hhalf A B hdisj hAc hBc hno i₀ ha₀
          · rcases b₀ with j₀ | j₀
            · exact hhalf B A hdisj.symm hBc hAc
                (fun b hb a ha hadj ↦ hno a ha b hb hadj.symm) j₀ hb₀
            · have hij : i₀ ≠ j₀ := fun h ↦ Set.disjoint_left.mp hdisj ha₀ (h ▸ hb₀)
              exact (hno _ ha₀ _ hb₀ (matchedCliques_adj_inr_inr.mpr hij)).elim
        omega
    have hmax_ge : p / 2 ≤ maxComplBipartite (matchedCliques p) := by
      let k := p / 2
      let fA : Fin k → Fin p ⊕ Fin p := fun m ↦ .inl ⟨m.1, by omega⟩
      let fB : Fin k → Fin p ⊕ Fin p := fun m ↦ .inr ⟨k + m.1, by omega⟩
      have hfA : Function.Injective fA := fun _ _ h ↦ Fin.ext (Fin.mk.inj (Sum.inl.inj h))
      have hfB : Function.Injective fB := fun _ _ h ↦ by
        have hm := Fin.mk.inj (Sum.inr.inj h); exact Fin.ext (by omega)
      refine le_maxComplBipartite ⟨Set.range fA, Set.range fB, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hnoniso]; exact Set.subset_univ _
      · rw [hnoniso]; exact Set.subset_univ _
      · rw [Set.disjoint_left]; rintro _ ⟨m₁, rfl⟩ ⟨m₂, hm₂⟩; cases hm₂
      · rw [Set.ncard_range_of_injective hfA]; simp [k]
      · rw [Set.ncard_range_of_injective hfB]; simp [k]
      · rintro _ ⟨m₁, rfl⟩ _ ⟨m₂, rfl⟩ hadj
        have hm := Fin.mk.inj (matchedCliques_adj_inl_inr.mp hadj)
        omega
    have hmax_eq : maxComplBipartite (matchedCliques p) = p / 2 := le_antisymm hmax_le hmax_ge
    rw [moc_eq_sub_maxComplBipartite, hv', hmax_eq]
    omega

/-- The conclusion `moc(G_p) - gl(G_p) = o(|V(G_p)|)` fails for `matchedCliques`: for `p = 2k`,
`moc = 3k` whereas `gl = 2k` on `4k` vertices. -/
theorem not_isLittleO_moc_sub_gloveNumber_matchedCliques :
    ¬ ((fun p : ℕ ↦ (moc (matchedCliques p) : ℝ) - (gloveNumber (matchedCliques p) : ℝ))
        =o[Filter.atTop] (fun p : ℕ ↦ (Nat.card (Fin p ⊕ Fin p) : ℝ))) := by
  intro ho
  have hev := (Asymptotics.isLittleO_iff.mp ho) (by norm_num : (0 : ℝ) < 1 / 8)
  rw [Filter.eventually_atTop] at hev
  obtain ⟨N, hN⟩ := hev
  let k := N + 1
  have hbound := hN (2 * k) (by omega)
  have hmoc : moc (matchedCliques (2 * k)) = 3 * k := by rw [moc_matchedCliques]; omega
  have hgl : gloveNumber (matchedCliques (2 * k)) = 2 * k := gloveNumber_matchedCliques (2 * k)
  have hcard : Nat.card (Fin (2 * k) ⊕ Fin (2 * k)) = 4 * k := by simp; omega
  rw [hmoc, hgl, hcard] at hbound
  have hdiff : ((3 * k : ℕ) : ℝ) - ((2 * k : ℕ) : ℝ) = (k : ℝ) := by push_cast; ring
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast Nat.succ_pos N
  rw [hdiff, Real.norm_of_nonneg hk_pos.le, Real.norm_of_nonneg (Nat.cast_nonneg _)] at hbound
  have h4k : ((4 * k : ℕ) : ℝ) = 4 * (k : ℝ) := by push_cast; ring
  rw [h4k] at hbound
  linarith

/-- The matched-cliques prism family `matchedCliques` is not `moc`-stable. -/
theorem not_isMocStable_matchedCliques : ¬ IsMocStable matchedCliques := by
  intro hst
  have hcard : Filter.Tendsto (fun p : ℕ ↦ Nat.card (Fin p ⊕ Fin p))
      Filter.atTop Filter.atTop := by
    refine Filter.tendsto_atTop_mono (f := id) (fun p ↦ ?_) Filter.tendsto_id
    simp
  exact not_isLittleO_moc_sub_gloveNumber_matchedCliques
    (isLittleO_moc_sub_gloveNumber_of_isMocStable hst hcard).2

end Papers.arxiv_2610_17602
