module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhidan Li, Kuan Yang, "Rapid Mixing for
   Sampling Colorings of Random Graphs up to Tree Uniqueness Threshold", arXiv:2610.25391,
   https://arxiv.org/abs/2610.25391v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.LabeledTree.Cayley
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2610_25391.GraphBalls
public import Papers.arxiv_2610_25391.RandomGraphDefs
public import Papers.arxiv_2610_25391.RandomGraphLocality
public import Papers.arxiv_2610_25391.TreeOrUnicyclic

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Sym.Card

/-!
# Small Occupancy of High-Degree Vertices on Long Paths

Formalizes `lem:high-degree-small-occupancy` from `arXiv:2610.25391v2`
(`section/random-graph-property.tex`): deterministic witness extraction on locally
tree-or-unicyclic graphs (`exists_treeOrUnicyclic_highDeg_of_not_majorGood`), conditional
high-degree bound (`cond_witness_highDeg_le`), tree/unicyclic enumeration giving the explicit
joint bound (`prob_not_majorGood_inter_localTreeOrUnicyclic_le`), and the asymptotic
conditional limit (`high_degree_small_occupancy_tendsto` and its explicit/bounded variants).

All declarations reside in `namespace Papers.arxiv_2610_25391`.

## Source correspondence

`section/random-graph-property.tex`
(`lem:high-degree-small-occupancy`, `arXiv:2610.25391v2`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2610_25391

open Filter MeasureTheory ProbabilityTheory Real unitInterval SimpleGraph
open scoped ENNReal Finset ProbabilityTheory Topology

/-! ### 1. Exponential Rate Constant and Elementary Bounds -/

section RateAndAlgebra

/-- Exponential decay rate `C_η = (1 / 2) * ((1 + η / 4) * log (1 + η / 4) - η / 4)` appearing
in the high-degree occupancy bound (`arXiv:2610.25391v2`, `lem:high-degree-small-occupancy`). -/
noncomputable def occupancyDecayConst (η : ℝ) : ℝ :=
  (1 / 2) * ((1 + η / 4) * Real.log (1 + η / 4) - η / 4)

lemma occupancyDecayConst_def (η : ℝ) :
    occupancyDecayConst η = (1 / 2) * ((1 + η / 4) * Real.log (1 + η / 4) - η / 4) := rfl

/-- For every `η > 0`, `occupancyDecayConst η > 0`. -/
theorem occupancyDecayConst_pos {η : ℝ} (hη : 0 < η) : 0 < occupancyDecayConst η := by
  rw [occupancyDecayConst_def]; set a : ℝ := 1 + η / 4
  have ha1 : 1 < a := by dsimp [a]; linarith
  have ha0 : 0 < a := zero_lt_one.trans ha1
  have hlog : Real.log a⁻¹ < a⁻¹ - 1 :=
    Real.log_lt_sub_one_of_pos (inv_pos.mpr ha0) (inv_ne_one.mpr ha1.ne')
  rw [Real.log_inv] at hlog
  have hmul := mul_lt_mul_of_pos_left hlog ha0
  rw [mul_sub, mul_inv_cancel₀ ha0.ne', mul_one] at hmul; dsimp [a] at hmul ⊢; linarith

private lemma mul_log_sub_add_one_mono {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) :
    a * Real.log a - a + 1 ≤ b * Real.log b - b + 1 := by
  have ha0 : 0 < a := zero_lt_one.trans_le ha
  have hb0 : 0 < b := ha0.trans_le hab
  have h1 : Real.log a - Real.log b ≤ a / b - 1 := by
    simpa [Real.log_div ha0.ne' hb0.ne'] using Real.log_le_sub_one_of_pos (div_pos ha0 hb0)
  have hm := mul_le_mul_of_nonneg_left (by linarith : 1 - a / b ≤ Real.log b - Real.log a) hb0.le
  rw [mul_sub, mul_one, mul_div_cancel₀ _ hb0.ne'] at hm
  have h3 : 0 ≤ (b - a) * Real.log a := mul_nonneg (sub_nonneg.mpr hab) (Real.log_nonneg ha)
  linarith

private lemma choose_le_exp_pow (n k : ℕ) (hk : 1 ≤ k) :
    (n.choose k : ℝ) ≤ (Real.exp 1 * n / k) ^ k := by
  have hk0 : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hfac : (Nat.factorial k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_pos k).ne'
  have hexp : (k : ℝ) ^ k / (Nat.factorial k : ℝ) ≤ (Real.exp 1) ^ k := by
    simpa [← Real.exp_nat_mul] using Real.pow_div_factorial_le_exp (k : ℝ) (Nat.cast_nonneg k) k
  calc (n.choose k : ℝ) = (n.descFactorial k : ℝ) / (Nat.factorial k : ℝ) :=
        eq_div_of_mul_eq hfac (by exact_mod_cast
          (Nat.mul_comm _ _).trans (Nat.descFactorial_eq_factorial_mul_choose n k).symm)
    _ ≤ (n : ℝ) ^ k / (Nat.factorial k : ℝ) :=
        div_le_div_of_nonneg_right (by exact_mod_cast Nat.descFactorial_le_pow n k) (by positivity)
    _ = ((n : ℝ) / k) ^ k * ((k : ℝ) ^ k / (Nat.factorial k : ℝ)) := by
        rw [div_pow, div_mul_div_comm, mul_comm ((n : ℝ) ^ k),
          mul_div_mul_left _ _ (pow_ne_zero k hk0.ne')]
    _ ≤ (Real.exp 1 * n / k) ^ k := (mul_le_mul_of_nonneg_left hexp (by positivity)).trans_eq
        (by rw [← mul_pow, mul_comm ((n : ℝ) / k), mul_div_assoc'])

private lemma geom_Icc_le {r : ℝ} (hr : 1 < r) (m : ℕ) :
    ∑ k ∈ Finset.Icc 1 m, r ^ k ≤ r ^ (m + 1) / (r - 1) := by
  induction m with
  | zero => simp [div_nonneg, (by linarith : (0 : ℝ) ≤ r), (sub_pos.mpr hr).le]
  | succ m ih =>
    rw [Finset.sum_Icc_succ_top (by omega)]; refine (add_le_add ih le_rfl).trans_eq ?_
    have hden : r - 1 ≠ 0 := (sub_pos.mpr hr).ne'; rw [pow_succ' r (m + 1)]; field_simp [hden]; ring

end RateAndAlgebra

/-! ### 2. Deterministic Witness Extraction from Long Bad Paths -/

section DeterministicWitness

private lemma card_edgeFinset_eq_ncard {V : Type*} (H : SimpleGraph V) [Fintype H.edgeSet] :
    H.edgeFinset.card = H.edgeSet.ncard := by
  rw [H.edgeFinset_card, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]

private lemma fintypeCard_finset_coe {V : Type*} (S : Finset V) [Fintype (S : Set V)] :
    Fintype.card (S : Set V) = S.card := by
  rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, Set.ncard_coe_finset]

private lemma walk_length_takeUntil_le {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {u v z : V} (p : G.Walk u v) (hz : z ∈ p.support) : (p.takeUntil z hz).length ≤ p.length := by
  have := congrArg Walk.length (Walk.take_spec p hz); rw [Walk.length_append] at this; omega

private lemma walk_length_induce {V : Type*} {G : SimpleGraph V} {s : Set V} {u v : V}
    (p : G.Walk u v) (hp : ∀ z ∈ p.support, z ∈ s) : (p.induce s hp).length = p.length := by
  induction p with | nil => rfl | cons _ _ ih => simp [Walk.induce_cons, ih]

private lemma walk_of_isChain_getElem {V : Type*} {G : SimpleGraph V} {p : List V}
    (hch : p.IsChain G.Adj) (h0 : 0 < p.length) :
    ∀ k (hk : k < p.length), ∃ q : G.Walk p[0] p[k], q.length = k ∧ ∀ z ∈ q.support, z ∈ p
  | 0, _ => ⟨Walk.nil, rfl, fun z hz ↦ by
      rw [Walk.support_nil, List.mem_singleton] at hz; exact hz ▸ List.getElem_mem h0⟩
  | k + 1, hk => by
    obtain ⟨q, hqlen, hqsupp⟩ := walk_of_isChain_getElem hch h0 k (by omega)
    refine ⟨q.concat ((List.isChain_iff_getElem.mp hch) k hk), by simp [hqlen], fun z hz ↦ ?_⟩
    rw [Walk.support_concat, List.mem_append, List.mem_singleton] at hz
    exact hz.elim (hqsupp z) (fun h ↦ h ▸ List.getElem_mem hk)

private lemma isTreeOrUnicyclic_induce_subset_closedBall {n ℓ : ℕ} {G : SimpleGraph (Fin n)}
    (hloc : G ∈ EventLocalTreeOrUnicyclic n ℓ) (u : Fin n) {VJ : Finset (Fin n)}
    (hsub : VJ ⊆ closedBall G u ℓ) (hconn : (G.induce (VJ : Set (Fin n))).Connected)
    [DecidableRel (G.induce (VJ : Set (Fin n))).Adj] :
    IsTreeOrUnicyclic (G.induce (VJ : Set (Fin n))) := by
  classical
  let B := closedBall G u ℓ; let GB := G.induce (B : Set (Fin n))
  have hGB : IsTreeOrUnicyclic GB := by
    have hreach : ∀ x : B, GB.Reachable ⟨u, mem_closedBall_self G u ℓ⟩ x := fun x ↦ by
      obtain ⟨hru, hdu⟩ := mem_closedBall.mp x.2; obtain ⟨p, hp⟩ := hru.exists_walk_length_eq_dist
      exact ⟨p.induce (B : Set (Fin n)) fun z hz ↦ mem_closedBall.mpr
        ⟨(p.takeUntil z hz).reachable, (dist_le (p.takeUntil z hz)).trans
          ((walk_length_takeUntil_le p hz).trans (hp.le.trans hdu))⟩⟩
    refine ⟨Connected.mk (nonempty := ⟨⟨u, mem_closedBall_self G u ℓ⟩⟩)
      (fun x y ↦ (hreach x).symm.trans (hreach y)), ?_⟩
    have hBset : (B : Set (Fin n)) = {w | G.Reachable u w ∧ G.dist u w ≤ ℓ} := by ext w; simp [B]
    have hnc := hloc u; rw [← hBset] at hnc
    rwa [card_edgeFinset_eq_ncard, fintypeCard_finset_coe B, ← Set.ncard_coe_finset B]
  let VJB : Finset (B : Set (Fin n)) := Finset.univ.filter (fun x : B ↦ x.1 ∈ VJ)
  let gIso : G.induce (VJ : Set (Fin n)) ≃g GB.induce (VJB : Set (B : Set (Fin n))) :=
    { toFun := fun x ↦ ⟨⟨x.1, hsub x.2⟩, by simp [VJB]⟩
      invFun := fun y ↦ ⟨y.1.1, (Finset.mem_filter.mp y.2).2⟩
      left_inv := fun _ ↦ Subtype.ext rfl, right_inv := fun _ ↦ Subtype.ext (Subtype.ext rfl)
      map_rel_iff' := Iff.rfl }
  have hVJB := hGB.induce_of_connected ((gIso.connected_iff).mp hconn)
  rw [isTreeOrUnicyclic_iff] at hVJB ⊢; refine ⟨hconn, ?_⟩
  rw [← gIso.card_edgeFinset_eq, ← Fintype.card_congr gIso.toEquiv] at hVJB; exact hVJB.2

/-- **Deterministic witness extraction** (`arXiv:2610.25391v2`, Proof of Lemma
`lem:high-degree-small-occupancy`): on `EventLocalTreeOrUnicyclic n ℓ`, every failure of
`EventMajorGood n D L₀ r` with `L₀ - 1 + r ≤ ℓ` yields `1 ≤ L₀`, a connected
tree-or-unicyclic subgraph `H` on `1 ≤ |V_J| ≤ (r + 1) * L₀` vertices, and a high-degree
witness set `S` satisfying `L₀ ≤ (8r + 4)|S|`, `|S| ≤ L₀`, and `|E(H)| ≤ (r + 1)(8r + 4)|S|`. -/
theorem exists_treeOrUnicyclic_highDeg_of_not_majorGood {n D L₀ r ℓ : ℕ}
    (hrℓ : L₀ - 1 + r ≤ ℓ) {G : SimpleGraph (Fin n)}
    (hG : G ∈ (EventMajorGood n D L₀ r)ᶜ ∩ EventLocalTreeOrUnicyclic n ℓ) :
    1 ≤ L₀ ∧ ∃ (VJ : Finset (Fin n)) (H : SimpleGraph (VJ : Set (Fin n)))
      (S : Finset (VJ : Set (Fin n))),
      1 ≤ VJ.card ∧ VJ.card ≤ (r + 1) * L₀ ∧
      (∀ [DecidableRel H.Adj], IsTreeOrUnicyclic H) ∧
      H.map (Function.Embedding.subtype (· ∈ VJ)) ≤ G ∧
      L₀ ≤ (8 * r + 4) * S.card ∧ S.card ≤ L₀ ∧
      H.edgeSet.ncard ≤ (r + 1) * (8 * r + 4) * S.card ∧
      S.map (Function.Embedding.subtype (· ∈ VJ)) ⊆ highDegVerts G D := by
  classical
  rcases hG with ⟨hnot, hloc⟩
  change ¬ ∀ p : List (Fin n), p.Nodup → p.IsChain G.Adj → p.length = L₀ →
    L₀ ≤ 2 * (p.filter _).length at hnot
  push Not at hnot; obtain ⟨p, hp_nd, hp_ch, hp_len, hp_bad⟩ := hnot
  have hL0 : 1 ≤ L₀ := by omega
  have hp0 : 0 < p.length := by omega
  let u : Fin n := p[0]; have hu_p : u ∈ p := List.getElem_mem hp0
  let goodPred : Fin n → Prop := fun v ↦ ∀ w ∈ highDegVerts G D, G.Reachable v w → r < G.dist v w
  let badVerts : Finset (Fin n) := p.toFinset.filter (fun v ↦ ¬ goodPred v)
  have hgood_eq : ∀ (dec : DecidablePred goodPred),
      (p.filter (fun v ↦ @decide (goodPred v) (dec v))).length =
        (p.toFinset.filter goodPred).card := fun dec ↦ by
    rw [← List.toFinset_card_of_nodup (hp_nd.filter _)]; congr 1; ext x; simp
  have hsplit : (p.toFinset.filter goodPred).card + badVerts.card = L₀ := by
    have h := Finset.card_filter_add_card_filter_not (s := p.toFinset) (p := goodPred)
    rwa [List.toFinset_card_of_nodup hp_nd, hp_len] at h
  rw [hgood_eq _] at hp_bad
  have hbad_gt : L₀ < 2 * badVerts.card := by omega
  have hbad_le : badVerts.card ≤ L₀ := by omega
  have hex_walk : ∀ v : badVerts, ∃ w ∈ highDegVerts G D, ∃ q : G.Walk v.1 w, q.length ≤ r :=
    fun v ↦ by
      have hv := (Finset.mem_filter.mp v.2).2; dsimp only [goodPred] at hv; push Not at hv
      obtain ⟨w, hwHD, hreach, hdist⟩ := hv; obtain ⟨q, hq⟩ := hreach.exists_walk_length_eq_dist
      exact ⟨w, hwHD, q, hq ▸ hdist⟩
  choose wFn hwHD qFn hqLen using hex_walk
  let VJ : Finset (Fin n) :=
    p.toFinset ∪ Finset.univ.biUnion (fun v : badVerts ↦ (qFn v).support.toFinset)
  have hpVJ : ∀ x ∈ p, x ∈ VJ := fun x hx ↦ Finset.mem_union_left _ (List.mem_toFinset.mpr hx)
  have hqVJ : ∀ (v : badVerts) {z : Fin n}, z ∈ (qFn v).support → z ∈ VJ := fun v z hz ↦
    Finset.mem_union_right _
      (Finset.mem_biUnion.mpr ⟨v, Finset.mem_univ _, List.mem_toFinset.mpr hz⟩)
  have hwVJ : ∀ v : badVerts, wFn v ∈ VJ := fun v ↦ hqVJ v (qFn v).end_mem_support
  have hVJ_pos : 1 ≤ VJ.card := Finset.card_pos.mpr ⟨u, hpVJ u hu_p⟩
  have hVJ_le : VJ.card ≤ (r + 1) * L₀ := by
    have hsub : VJ ⊆ p.toFinset ∪
        Finset.univ.biUnion (fun v : badVerts ↦ (qFn v).support.toFinset.erase v.1) := by
      intro z hz; rcases Finset.mem_union.mp hz with hzp | hzq
      · exact Finset.mem_union_left _ hzp
      · obtain ⟨v, _, hvz⟩ := Finset.mem_biUnion.mp hzq
        exact if hzv : z = v.1 then Finset.mem_union_left _ (hzv ▸ (Finset.mem_filter.mp v.2).1)
          else Finset.mem_union_right _ (Finset.mem_biUnion.mpr
            ⟨v, Finset.mem_univ _, Finset.mem_erase.mpr ⟨hzv, hvz⟩⟩)
    have h_er : ∀ v : badVerts, ((qFn v).support.toFinset.erase v.1).card ≤ r := fun v ↦ by
      have := Finset.card_erase_add_one (List.mem_toFinset.mpr (qFn v).start_mem_support)
      have := ((qFn v).support.toFinset_card_le).trans_eq (qFn v).length_support
      have := hqLen v; omega
    have hbi : (Finset.univ.biUnion
        (fun v : badVerts ↦ (qFn v).support.toFinset.erase v.1)).card ≤ badVerts.card * r :=
      Finset.card_biUnion_le.trans ((Finset.sum_le_sum fun v _ ↦ h_er v).trans_eq (by simp))
    have hplen : p.toFinset.card = L₀ := by rw [List.toFinset_card_of_nodup hp_nd, hp_len]
    have := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _); nlinarith
  have hp_ball : ∀ x ∈ p, G.Reachable u x ∧ G.dist u x ≤ L₀ - 1 := fun x hx ↦ by
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hx
    obtain ⟨q, _, _⟩ := walk_of_isChain_getElem hp_ch hp0 k hk
    exact ⟨q.reachable, (dist_le q).trans (by omega)⟩
  have hVJ_ball : VJ ⊆ closedBall G u ℓ := fun z hz ↦ by
    rw [mem_closedBall]; rcases Finset.mem_union.mp hz with hzp | hzq
    · obtain ⟨hr, hd⟩ := hp_ball z (List.mem_toFinset.mp hzp); exact ⟨hr, hd.trans (by omega)⟩
    · obtain ⟨v, _, hvz⟩ := Finset.mem_biUnion.mp hzq
      have hzv : z ∈ (qFn v).support := List.mem_toFinset.mp hvz
      have hdv : G.dist v.1 z ≤ r := (dist_le ((qFn v).takeUntil z hzv)).trans
        ((walk_length_takeUntil_le (qFn v) hzv).trans (hqLen v))
      obtain ⟨hru, _⟩ := hp_ball v.1 (List.mem_toFinset.mp (Finset.mem_filter.mp v.2).1)
      exact ⟨hru.trans ((qFn v).takeUntil z hzv).reachable,
        (hru.dist_triangle_left z).trans (by omega)⟩
  let H : SimpleGraph (VJ : Set (Fin n)) := G.induce (VJ : Set (Fin n))
  have hH_conn : H.Connected := by
    have hto : ∀ z : (VJ : Set (Fin n)), H.Reachable ⟨u, hpVJ u hu_p⟩ z := fun z ↦ by
      rcases Finset.mem_union.mp z.2 with hzp | hzq
      · obtain ⟨k, hk, hkx⟩ := List.getElem_of_mem (List.mem_toFinset.mp hzp)
        obtain ⟨q, _, hqs⟩ := walk_of_isChain_getElem hp_ch hp0 k hk
        exact ⟨(q.induce (VJ : Set (Fin n)) fun t ht ↦ hpVJ t (hqs t ht)).copy rfl
          (Subtype.ext hkx)⟩
      · obtain ⟨v, _, hvz⟩ := Finset.mem_biUnion.mp hzq
        have hzv : z.1 ∈ (qFn v).support := List.mem_toFinset.mp hvz
        obtain ⟨k, hk, hkv⟩ := List.getElem_of_mem
          (List.mem_toFinset.mp (Finset.mem_filter.mp v.2).1)
        obtain ⟨qp, _, hqps⟩ := walk_of_isChain_getElem hp_ch hp0 k hk
        exact ⟨((qp.induce (VJ : Set (Fin n)) fun t ht ↦ hpVJ t (hqps t ht)).copy rfl
          (Subtype.ext hkv)).append (((qFn v).takeUntil z.1 hzv).induce (VJ : Set (Fin n))
          fun t ht ↦ hqVJ v (Walk.support_takeUntil_subset_support (qFn v) hzv ht))⟩
    exact Connected.mk (nonempty := ⟨⟨u, hpVJ u hu_p⟩⟩) fun x y ↦ (hto x).symm.trans (hto y)
  have hH_tu : ∀ [DecidableRel H.Adj], IsTreeOrUnicyclic H :=
    fun {_} ↦ isTreeOrUnicyclic_induce_subset_closedBall hloc u hVJ_ball hH_conn
  let S : Finset (VJ : Set (Fin n)) := Finset.univ.image (fun v : badVerts ↦ ⟨wFn v, hwVJ v⟩)
  have hS_le : S.card ≤ L₀ :=
    Finset.card_image_le.trans (by rw [Finset.card_univ, Fintype.card_coe]; exact hbad_le)
  let pH : List (VJ : Set (Fin n)) := p.pmap (fun x hx ↦ ⟨x, hpVJ x hx⟩) (fun _ hx ↦ hx)
  have hpH_nd : pH.Nodup := hp_nd.pmap (fun _ _ _ _ h ↦ congrArg Subtype.val h)
  have hpH_ch : pH.IsChain H.Adj := List.isChain_iff_getElem.mpr fun i hi ↦ by
    simp only [pH, List.length_pmap] at hi; simp only [pH, List.getElem_pmap]
    exact (List.isChain_iff_getElem.mp hp_ch) i hi
  have hL_S : L₀ ≤ (8 * r + 4) * S.card := by
    have hfib : ∀ w ∈ S,
        (Finset.univ.filter (fun v : badVerts ↦ (⟨wFn v, hwVJ v⟩ : VJ) = w)).card ≤ 4 * r + 2 := by
      intro w _
      refine (Finset.card_le_card_of_injOn
        (fun v : badVerts ↦
          (⟨v.1, hpVJ v.1 (List.mem_toFinset.mp (Finset.mem_filter.mp v.2).1)⟩ : VJ))
        (fun v hv ↦ ?_)
        (fun x _ y _ heq ↦ by rw [Subtype.ext_iff] at heq ⊢; exact heq)).trans
        (hH_tu.card_path_inter_closedBall_le w r pH hpH_nd hpH_ch)
      have hv_p : v.1 ∈ p := List.mem_toFinset.mp (Finset.mem_filter.mp v.2).1
      let q' : H.Walk ⟨v.1, hpVJ v.1 hv_p⟩ w := ((qFn v).induce (VJ : Set (Fin n))
        fun t ht ↦ hqVJ v ht).copy rfl (Finset.mem_filter.mp hv).2
      have hqlen : q'.length ≤ r := by
        dsimp [q']; rw [Walk.length_copy, walk_length_induce]; exact hqLen v
      rw [Finset.mem_coe, Finset.mem_inter, mem_closedBall]
      exact ⟨List.mem_toFinset.mpr (List.mem_pmap.mpr ⟨v.1, hv_p, rfl⟩),
        q'.reverse.reachable, (dist_le q'.reverse).trans (by simpa using hqlen)⟩
    have hpart : badVerts.card =
        ∑ w ∈ S, (Finset.univ.filter (fun v : badVerts ↦ (⟨wFn v, hwVJ v⟩ : VJ) = w)).card := by
      rw [← Fintype.card_coe badVerts, ← Finset.card_univ]
      exact Finset.card_eq_sum_card_fiberwise
        fun v _ ↦ Finset.mem_image_of_mem _ (Finset.mem_univ v)
    have hsum : badVerts.card ≤ S.card * (4 * r + 2) :=
      hpart ▸ (Finset.sum_le_sum hfib).trans_eq (by simp)
    nlinarith
  have hH_edges : H.edgeSet.ncard ≤ VJ.card := by
    rw [← card_edgeFinset_eq_ncard, ← fintypeCard_finset_coe VJ]; exact hH_tu.2
  refine ⟨hL0, VJ, H, S, hVJ_pos, hVJ_le, hH_tu, ?_, hL_S, hS_le, ?_, ?_⟩
  · intro x y hxy; rw [map_adj] at hxy; obtain ⟨a, b, hab, rfl, rfl⟩ := hxy; exact hab
  · exact hH_edges.trans (hVJ_le.trans (by nlinarith))
  · intro x hx; obtain ⟨y, hyS, rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hyS; exact hwHD v

end DeterministicWitness

/-! ### 3. Conditional High-Degree Bound and Tree/Unicyclic Enumeration -/

section ConditionalBoundAndCounting

private lemma ncard_edgeSet_map_of_injective {α β : Type*} (f : α ↪ β) (H : SimpleGraph α) :
    (H.map f).edgeSet.ncard = H.edgeSet.ncard := by
  have heq : (H.map f).edgeSet = Sym2.map f '' H.edgeSet := by
    ext e; induction e using Sym2.ind with | _ x y =>
      simp only [mem_edgeSet, map_adj, Set.mem_image]
      refine ⟨fun ⟨a, b, hab, hax, hby⟩ ↦ ⟨s(a, b), hab, by simp [hax, hby]⟩, ?_⟩
      rintro ⟨e', he', hm⟩; induction e' using Sym2.ind with | _ a b =>
        rcases Sym2.eq_iff.mp (by simpa using hm) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨a, b, he', rfl, rfl⟩
        · exact ⟨b, a, he'.symm, rfl, rfl⟩
  rw [heq, Set.ncard_image_of_injective _ (Sym2.map.injective f.injective)]

/-- **Conditional witness high-degree bound** (`arXiv:2610.25391v2`, Proof of Lemma
`lem:high-degree-small-occupancy`): applying `cond_joint_highDegVerts_bound` at
`z = (1 / 2) * log ((D - 8(r + 1)(2r + 1)) / d)` bounds the conditional probability of
`S ⊆ highDegVerts G D` given `J ≤ G` by `exp (-C_η d L₀ / (8r + 4))`. -/
theorem cond_witness_highDeg_le {n D L₀ r : ℕ} {η d : ℝ}
    (hη : 0 < η) (hd : 0 < d) (hdn : d ≤ n)
    (hgap : (1 + η / 4) * d ≤ (D : ℝ) - 8 * ((r : ℝ) + 1) * (2 * (r : ℝ) + 1))
    (VJ : Finset (Fin n)) (H : SimpleGraph (VJ : Set (Fin n))) (S : Finset (VJ : Set (Fin n)))
    (hSL : L₀ ≤ (8 * r + 4) * S.card)
    (hEH : H.edgeSet.ncard ≤ (r + 1) * (8 * r + 4) * S.card) :
    ((G(Fin n, erEdgeProb d n))[|{G : SimpleGraph (Fin n) |
        H.map (Function.Embedding.subtype (· ∈ VJ)) ≤ G}]).real
      {G : SimpleGraph (Fin n) |
        S.map (Function.Embedding.subtype (· ∈ VJ)) ⊆ highDegVerts G D} ≤
      Real.exp (-(occupancyDecayConst η * d * L₀ / (8 * (r : ℝ) + 4))) := by
  classical
  let J := H.map (Function.Embedding.subtype (· ∈ VJ))
  let S' := S.map (Function.Embedding.subtype (· ∈ VJ))
  let x : ℝ := ((D : ℝ) - 8 * ((r : ℝ) + 1) * (2 * (r : ℝ) + 1)) / d
  have hx_ge : 1 + η / 4 ≤ x := (le_div_iff₀ hd).mpr hgap; have hx1 : 1 < x := by linarith
  let z : ℝ := (1 / 2) * Real.log x
  have hz : 0 < z := mul_pos (by norm_num) (Real.log_pos hx1)
  have hE_le : (J.edgeFinset.card : ℝ) ≤ ((r : ℝ) + 1) * (8 * r + 4) * S.card := by
    rw [card_edgeFinset_eq_ncard, ncard_edgeSet_map_of_injective]; exact_mod_cast hEH
  have hexp2z : Real.exp (2 * z) = x := by
    rw [show 2 * z = Real.log x by dsimp [z]; ring, Real.exp_log (zero_lt_one.trans hx1)]
  have h2J : 2 * z * J.edgeFinset.card ≤ z * (8 * ((r : ℝ) + 1) * (2 * r + 1)) * S.card :=
    (mul_le_mul_of_nonneg_left hE_le (mul_nonneg (by norm_num) hz.le)).trans_eq (by ring)
  have hdx : (D : ℝ) - 8 * ((r : ℝ) + 1) * (2 * (r : ℝ) + 1) = d * x := by
    dsimp [x]; field_simp [hd.ne']
  have hSL_real : (L₀ : ℝ) / (8 * (r : ℝ) + 4) ≤ (S.card : ℝ) := by
    rw [div_le_iff₀ (by positivity)]; exact_mod_cast (by linarith : L₀ ≤ S.card * (8 * r + 4))
  have hmono := mul_log_sub_add_one_mono (by linarith : 1 ≤ 1 + η / 4) hx_ge
  refine (cond_joint_highDegVerts_bound (n := n) (D := D) hd hdn hz J S').trans
    (Real.exp_le_exp.mpr ?_)
  rw [Finset.card_map, hexp2z]
  calc -z * D * S.card + 2 * z * J.edgeFinset.card + (S.card * d / 2) * (x - 1)
      ≤ -z * ((D : ℝ) - 8 * ((r : ℝ) + 1) * (2 * (r : ℝ) + 1)) * S.card +
          (S.card * d / 2) * (x - 1) := by linarith
    _ = -(S.card * d / 2) * (x * Real.log x - x + 1) := by rw [hdx]; dsimp [z]; ring
    _ ≤ -(S.card * d / 2) * ((1 + η / 4) * Real.log (1 + η / 4) - (1 + η / 4) + 1) :=
          mul_le_mul_of_nonpos_left hmono (by linarith [mul_nonneg (Nat.cast_nonneg S.card) hd.le])
    _ = -((S.card : ℝ) * (d * occupancyDecayConst η)) := by rw [occupancyDecayConst_def]; ring
    _ ≤ -((L₀ : ℝ) / (8 * (r : ℝ) + 4) * (d * occupancyDecayConst η)) :=
          neg_le_neg (mul_le_mul_of_nonneg_right hSL_real
            (mul_nonneg hd.le (occupancyDecayConst_pos hη).le))
    _ = -(occupancyDecayConst η * d * L₀ / (8 * (r : ℝ) + 4)) := by ring

private noncomputable def treeFinset {n : ℕ} (VJ : Finset (Fin n)) :
    Finset (SimpleGraph (VJ : Set (Fin n))) :=
  (Set.toFinite {T : SimpleGraph (VJ : Set (Fin n)) | T.IsTree}).toFinset

private noncomputable def unicycFinset {n : ℕ} (VJ : Finset (Fin n)) :
    Finset (SimpleGraph (VJ : Set (Fin n))) :=
  (Set.toFinite {H : SimpleGraph (VJ : Set (Fin n)) |
    H.Connected ∧ H.edgeSet.ncard = VJ.card}).toFinset

private lemma card_treeFinset {n : ℕ} (VJ : Finset (Fin n)) (hm : 1 ≤ VJ.card) :
    (treeFinset VJ).card = VJ.card ^ (VJ.card - 2) := by
  have _ : Nonempty (VJ : Set (Fin n)) := Finset.Nonempty.to_subtype (Finset.card_pos.mp hm)
  rw [treeFinset, ← Set.ncard_eq_toFinset_card _ (Set.toFinite _),
    SimpleGraph.ncard_setOf_isTree, Nat.card_coe_set_eq, Set.ncard_coe_finset]

private lemma card_unicycFinset_le {n : ℕ} (VJ : Finset (Fin n)) (hm : 1 ≤ VJ.card) :
    (unicycFinset VJ).card ≤ VJ.card ^ (VJ.card - 2) * VJ.card.choose 2 := by
  classical
  let nonDiag : Set (Sym2 (VJ : Set (Fin n))) := Sym2.diagSetᶜ
  have hnonDiag : nonDiag.ncard = VJ.card.choose 2 := by
    rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card, Sym2.card_diagSet_compl,
      fintypeCard_finset_coe VJ]
  let f : SimpleGraph (VJ : Set (Fin n)) × Sym2 (VJ : Set (Fin n)) →
      SimpleGraph (VJ : Set (Fin n)) :=
    fun p ↦ p.1 ⊔ SimpleGraph.fromEdgeSet ({p.2} : Set (Sym2 (VJ : Set (Fin n))))
  have hsub : (unicycFinset VJ : Set (SimpleGraph (VJ : Set (Fin n)))) ⊆
      f '' ((treeFinset VJ : Set _) ×ˢ nonDiag) := by
    intro H hH; rw [Finset.mem_coe, unicycFinset, Set.Finite.mem_toFinset] at hH
    obtain ⟨T, hTH, hT⟩ := hH.1.exists_isTree_le
    have hTc : T.edgeFinset.card = VJ.card - 1 := by
      have h1 := hT.card_edgeFinset; rw [fintypeCard_finset_coe VJ] at h1; omega
    have hsdiff : (H.edgeFinset \ T.edgeFinset).card = 1 := by
      have := Finset.card_sdiff_add_card_eq_card (edgeFinset_mono hTH)
      rw [card_edgeFinset_eq_ncard H, hH.2, hTc] at this; omega
    obtain ⟨e, he_eq⟩ := Finset.card_eq_one.mp hsdiff
    have he_mem := he_eq ▸ Finset.mem_singleton_self e
    rw [Finset.mem_sdiff, mem_edgeFinset] at he_mem
    refine ⟨(T, e), ⟨by simpa [treeFinset] using hT, H.not_isDiag_of_mem_edgeSet he_mem.1⟩, ?_⟩
    have hE_eq : H.edgeFinset = insert e T.edgeFinset := by
      rw [← Finset.sdiff_union_of_subset (edgeFinset_mono hTH), he_eq, Finset.singleton_union]
    symm; ext a b
    have hab : s(a, b) ∈ H.edgeFinset ↔ s(a, b) ∈ insert e T.edgeFinset := by rw [hE_eq]
    simp only [mem_edgeFinset, Finset.mem_insert, mem_edgeSet] at hab
    rw [sup_adj, fromEdgeSet_adj, Set.mem_singleton_iff]
    exact ⟨fun h ↦ (hab.mp h).elim (fun h1 ↦ Or.inr ⟨h1, h.ne⟩) Or.inl,
      fun h ↦ h.elim (fun ht ↦ hTH ht) (fun ⟨he1, _⟩ ↦ hab.mpr (Or.inl he1))⟩
  rw [← Set.ncard_coe_finset]
  refine ((Set.ncard_le_ncard hsub (Set.toFinite _)).trans
    (Set.ncard_image_le (Set.toFinite _))).trans ?_
  rw [Set.ncard_prod, Set.ncard_coe_finset, card_treeFinset VJ hm, hnonDiag]

private lemma sum_treeOrUnicyclic_on_finset_le {n : ℕ} {d : ℝ} (hd : 0 < d)
    (VJ : Finset (Fin n)) (hm : 1 ≤ VJ.card) :
    (∑ H ∈ (Set.toFinite {H : SimpleGraph (VJ : Set (Fin n)) |
        H.Connected ∧ H.edgeSet.ncard ≤ VJ.card}).toFinset, (d / n) ^ H.edgeSet.ncard) ≤
      (VJ.card : ℝ) ^ (VJ.card - 2) * (d / n) ^ (VJ.card - 1) +
        (VJ.card : ℝ) ^ (VJ.card - 2) * ((VJ.card : ℝ) ^ 2 / 2) * (d / n) ^ VJ.card := by
  classical
  have hdn_nn : 0 ≤ d / n := div_nonneg hd.le (Nat.cast_nonneg n)
  have hsub : (Set.toFinite {H : SimpleGraph (VJ : Set (Fin n)) |
      H.Connected ∧ H.edgeSet.ncard ≤ VJ.card}).toFinset ⊆ treeFinset VJ ∪ unicycFinset VJ := by
    intro H hH; rw [Set.Finite.mem_toFinset] at hH
    have htu : IsTreeOrUnicyclic H :=
      ⟨hH.1, by rw [card_edgeFinset_eq_ncard, fintypeCard_finset_coe VJ]; exact hH.2⟩
    rcases (isTreeOrUnicyclic_iff_isTree_or_isUnicyclic H).mp htu with hT | hU
    · exact Finset.mem_union_left _ (by simpa [treeFinset] using hT)
    · rw [isUnicyclic_iff, card_edgeFinset_eq_ncard, fintypeCard_finset_coe VJ] at hU
      exact Finset.mem_union_right _ (by simpa [unicycFinset] using hU)
  have hsum_ui : ∑ H ∈ treeFinset VJ ∪ unicycFinset VJ, (d / n) ^ H.edgeSet.ncard ≤
      (∑ H ∈ treeFinset VJ, (d / n) ^ H.edgeSet.ncard) +
        ∑ H ∈ unicycFinset VJ, (d / n) ^ H.edgeSet.ncard := by
    have h := Finset.sum_union_inter (s₁ := treeFinset VJ) (s₂ := unicycFinset VJ)
      (f := fun H : SimpleGraph (VJ : Set (Fin n)) ↦ (d / n) ^ H.edgeSet.ncard)
    have hnn : 0 ≤ ∑ H ∈ treeFinset VJ ∩ unicycFinset VJ, (d / n) ^ H.edgeSet.ncard :=
      Finset.sum_nonneg fun _ _ ↦ pow_nonneg hdn_nn _
    linarith
  refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ pow_nonneg hdn_nn _).trans
    (hsum_ui.trans ?_)
  have hTrees : ∑ H ∈ treeFinset VJ, (d / n) ^ H.edgeSet.ncard =
      ∑ _H ∈ treeFinset VJ, (d / n) ^ (VJ.card - 1) :=
    Finset.sum_congr rfl fun H hH ↦ by
      rw [treeFinset, Set.Finite.mem_toFinset] at hH
      have h1 := hH.card_edgeFinset; rw [card_edgeFinset_eq_ncard, fintypeCard_finset_coe VJ] at h1
      rw [show H.edgeSet.ncard = VJ.card - 1 by omega]
  have hUnicyc : ∑ H ∈ unicycFinset VJ, (d / n) ^ H.edgeSet.ncard =
      ∑ _H ∈ unicycFinset VJ, (d / n) ^ VJ.card :=
    Finset.sum_congr rfl fun H hH ↦ by
      rw [unicycFinset, Set.Finite.mem_toFinset] at hH; rw [hH.2]
  have hch_le : (VJ.card.choose 2 : ℝ) ≤ (VJ.card : ℝ) ^ 2 / 2 := by
    rw [Nat.choose_two_right, le_div_iff₀ (by norm_num)]
    exact_mod_cast (Nat.div_mul_le_self (VJ.card * (VJ.card - 1)) 2).trans
      (by rw [sq]; exact Nat.mul_le_mul_left _ (Nat.sub_le _ _))
  have hU_le : ((unicycFinset VJ).card : ℝ) ≤
      (VJ.card : ℝ) ^ (VJ.card - 2) * ((VJ.card : ℝ) ^ 2 / 2) :=
    (Nat.cast_le.mpr (card_unicycFinset_le VJ hm)).trans
      (by push_cast; exact mul_le_mul_of_nonneg_left hch_le (pow_nonneg (Nat.cast_nonneg _) _))
  rw [hTrees, hUnicyc, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul,
    show ((treeFinset VJ).card : ℝ) = (VJ.card : ℝ) ^ (VJ.card - 2) by
      exact_mod_cast card_treeFinset VJ hm]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hU_le (pow_nonneg hdn_nn _))

private lemma count_treeOrUnicyclic_expected_le {n m : ℕ} {d : ℝ}
    (hm : 1 ≤ m) (hd : 0 < d) (hdn : d ≤ n) :
    (n.choose m : ℝ) *
      ((m : ℝ) ^ (m - 2) * (d / n) ^ (m - 1) +
        (m : ℝ) ^ (m - 2) * ((m : ℝ) ^ 2 / 2) * (d / n) ^ m) ≤
      ((n : ℝ) / (d * (m : ℝ) ^ 2) + 1 / 2) * (Real.exp 1 * d) ^ m := by
  have hn0 : (0 : ℝ) < n := lt_of_lt_of_le hd hdn; have hm0 : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have he1 : 1 ≤ Real.exp 1 := Real.one_le_exp zero_le_one
  rcases eq_or_lt_of_le hm with rfl | hm2
  · simp only [Nat.cast_one, Nat.reduceSub, pow_zero, mul_one, one_pow, one_mul,
      Nat.choose_one_right, pow_one, mul_add]
    have h1 : (n : ℝ) ≤ (n : ℝ) / d * (Real.exp 1 * d) := by
      rw [show (n : ℝ) / d * (Real.exp 1 * d) = (n : ℝ) * Real.exp 1 by field_simp [hd.ne']]
      exact le_mul_of_one_le_right hn0.le he1
    have h2 : (n : ℝ) * (1 / 2 * (d / n)) ≤ 1 / 2 * (Real.exp 1 * d) := by
      rw [show (n : ℝ) * (1 / 2 * (d / n)) = 1 / 2 * d by field_simp [hn0.ne']]
      exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hd.le he1) (by norm_num)
    linarith
  · have hm_pow : (m : ℝ) ^ (m - 2) = (m : ℝ) ^ m / (m : ℝ) ^ 2 :=
      eq_div_of_mul_eq (pow_ne_zero 2 hm0.ne') (by rw [← pow_add, show m - 2 + 2 = m by omega])
    have hdn_pow : (d / n) ^ (m - 1) = (d / n) ^ m * (n / d) := by
      conv_rhs => lhs; rw [show m = (m - 1) + 1 by omega, pow_succ]
      field_simp [(div_pos hd hn0).ne', hd.ne', hn0.ne']
    refine (mul_le_mul_of_nonneg_right (choose_le_exp_pow n m hm) (by positivity)).trans_eq ?_
    rw [hm_pow, hdn_pow, div_pow, mul_pow, div_pow]; field_simp [hm0.ne', hd.ne', hn0.ne']; ring

end ConditionalBoundAndCounting

/-! ### 4. Joint Non-Asymptotic Bound and Asymptotic Conditional Limit -/

section MainTheorems

private lemma prob_witnessSet_le {n D L₀ r : ℕ} {η d : ℝ}
    (hη : 0 < η) (hd : 0 < d) (hdn : d ≤ n)
    (hgap : (1 + η / 4) * d ≤ (D : ℝ) - 8 * ((r : ℝ) + 1) * (2 * (r : ℝ) + 1))
    (VJ : Finset (Fin n)) (H : SimpleGraph (VJ : Set (Fin n))) (S : Finset (VJ : Set (Fin n)))
    (hSL : L₀ ≤ (8 * r + 4) * S.card)
    (hEH : H.edgeSet.ncard ≤ (r + 1) * (8 * r + 4) * S.card) :
    (G(Fin n, erEdgeProb d n)).real
        ({G : SimpleGraph (Fin n) | S.map (Function.Embedding.subtype (· ∈ VJ)) ⊆
            highDegVerts G D} ∩
          {G : SimpleGraph (Fin n) | H.map (Function.Embedding.subtype (· ∈ VJ)) ≤ G}) ≤
      (d / n) ^ H.edgeSet.ncard *
        Real.exp (-(occupancyDecayConst η * d * L₀ / (8 * (r : ℝ) + 4))) := by
  let μ := G(Fin n, erEdgeProb d n)
  let J := H.map (Function.Embedding.subtype (· ∈ VJ))
  let S' := S.map (Function.Embedding.subtype (· ∈ VJ))
  have hmJ : MeasurableSet {G : SimpleGraph (Fin n) | J ≤ G} := (Set.toFinite _).measurableSet
  have hn0 : (0 : ℝ) < n := lt_of_lt_of_le hd hdn
  have hJprob : (μ {G : SimpleGraph (Fin n) | J ≤ G}).toReal = (d / n) ^ H.edgeSet.ncard := by
    rw [← measureReal_def, binomialRandom_real_le (erEdgeProb d n) (Set.toFinite _),
      erEdgeProb_coe_eq_div hd.le hdn, ncard_edgeSet_map_of_injective]; rfl
  have hcond_eq : μ.real ({G | S' ⊆ highDegVerts G D} ∩ {G | J ≤ G}) =
      (d / n) ^ H.edgeSet.ncard * (μ[|{G | J ≤ G}]).real {G | S' ⊆ highDegVerts G D} := by
    simp only [measureReal_def, ProbabilityTheory.cond_apply hmJ, ENNReal.toReal_mul,
      ENNReal.toReal_inv, Set.inter_comm, hJprob]
    field_simp [pow_ne_zero _ (div_pos hd hn0).ne']
  rw [hcond_eq]
  exact mul_le_mul_of_nonneg_left (cond_witness_highDeg_le hη hd hdn hgap VJ H S hSL hEH)
    (pow_nonneg (div_nonneg hd.le hn0.le) _)

/-- **Explicit non-asymptotic joint high-degree occupancy bound** (`arXiv:2610.25391v2`, Proof
of Lemma `lem:high-degree-small-occupancy`): for `η > 0`, `d > 1`, `d ≤ n`, `L₀ + r ≤ 5L`, and
`(1 + η / 4) d ≤ D - 8(r + 1)(2r + 1)`, the joint probability of
`(EventMajorGood n D L₀ r)ᶜ ∩ EventLocalTreeOrUnicyclic n (5L)` is bounded by
`n (1/d + 1/2) (2ed / (2ed - 1)) exp (-(C_η d / (8r + 4) - (r + 1) ln (2ed)) L₀)`. -/
theorem prob_not_majorGood_inter_localTreeOrUnicyclic_le {n r : ℕ} {η d : ℝ}
    (hη : 0 < η) (hd : 1 < d) (hdn : d ≤ n)
    (hrL : erL d n / 4 + r ≤ 5 * erL d n)
    (hgap : (1 + η / 4) * d ≤ (erCutoffD η d : ℝ) - 8 * ((r : ℝ) + 1) * (2 * (r : ℝ) + 1)) :
    (G(Fin n, erEdgeProb d n)).real
        ((EventMajorGood n (erCutoffD η d) (erL d n / 4) r)ᶜ ∩
          EventLocalTreeOrUnicyclic n (5 * erL d n)) ≤
      (n : ℝ) * (1 / d + 1 / 2) * ((2 * Real.exp 1 * d) / (2 * Real.exp 1 * d - 1)) *
        Real.exp (-(occupancyDecayConst η * d / (8 * (r : ℝ) + 4) -
          ((r : ℝ) + 1) * Real.log (2 * Real.exp 1 * d)) * (erL d n / 4 : ℕ)) := by
  classical
  let D := erCutoffD η d; let L₀ := erL d n / 4; let μ := G(Fin n, erEdgeProb d n)
  let eExp := Real.exp (-(occupancyDecayConst η * d * L₀ / (8 * (r : ℝ) + 4)))
  have hd0 : 0 < d := zero_lt_one.trans hd; have hn0 : (0 : ℝ) < n := lt_of_lt_of_le hd0 hdn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by linarith : (1 : ℝ) ≤ n)
  have hed2 : 1 < 2 * Real.exp 1 * d := by nlinarith [Real.one_le_exp zero_le_one]
  have heExp_nn : 0 ≤ eExp := (Real.exp_pos _).le
  have hcoef_nn : 0 ≤ 1 / d + 1 / 2 := add_nonneg (one_div_nonneg.mpr hd0.le) (by norm_num)
  by_cases hL0 : L₀ = 0
  · have hemp : (EventMajorGood n D L₀ r)ᶜ = ∅ := by ext G; simp [mem_eventMajorGood, hL0]
    rw [show (EventMajorGood n D (erL d n / 4) r)ᶜ ∩ EventLocalTreeOrUnicyclic n (5 * erL d n) =
        ∅ by change (EventMajorGood n D L₀ r)ᶜ ∩ _ = ∅; rw [hemp, Set.empty_inter],
      measureReal_empty]
    exact mul_nonneg (mul_nonneg (mul_nonneg hn0.le hcoef_nn)
      (div_nonneg (by positivity) (sub_pos.mpr hed2).le)) (Real.exp_pos _).le
  let graphSet (VJ : Finset (Fin n)) : Finset (SimpleGraph (VJ : Set (Fin n))) :=
    (Set.toFinite {H : SimpleGraph (VJ : Set (Fin n)) |
      H.Connected ∧ H.edgeSet.ncard ≤ VJ.card}).toFinset
  let subSet (VJ : Finset (Fin n)) : Finset (Finset (VJ : Set (Fin n))) :=
    (Set.toFinite {S : Finset (VJ : Set (Fin n)) | L₀ ≤ (8 * r + 4) * S.card}).toFinset
  let WitnessSet (VJ : Finset (Fin n)) (H : SimpleGraph (VJ : Set (Fin n)))
      (S : Finset (VJ : Set (Fin n))) : Set (SimpleGraph (Fin n)) :=
    {G : SimpleGraph (Fin n) | S.map (Function.Embedding.subtype (· ∈ VJ)) ⊆ highDegVerts G D} ∩
      {G : SimpleGraph (Fin n) | H.map (Function.Embedding.subtype (· ∈ VJ)) ≤ G}
  have hsub_union :
      (EventMajorGood n D L₀ r)ᶜ ∩ EventLocalTreeOrUnicyclic n (5 * erL d n) ⊆
        ⋃ m ∈ Finset.Icc 1 ((r + 1) * L₀),
          ⋃ VJ ∈ (Finset.univ : Finset (Fin n)).powersetCard m,
            ⋃ H ∈ graphSet VJ, ⋃ S ∈ subSet VJ, WitnessSet VJ H S := by
    intro G hG
    obtain ⟨_, VJ, H, S, hVJ1, hVJle, hHtu, hJle, hSL, _, _, hSHD⟩ :=
      exists_treeOrUnicyclic_highDeg_of_not_majorGood (by omega : L₀ - 1 + r ≤ 5 * erL d n) hG
    have hHcond : H ∈ graphSet VJ := by
      rw [Set.Finite.mem_toFinset]; have htu := (isTreeOrUnicyclic_iff H).mp hHtu
      rwa [card_edgeFinset_eq_ncard, fintypeCard_finset_coe VJ] at htu
    simp only [Set.mem_iUnion, Finset.mem_powersetCard, Finset.subset_univ, true_and]
    exact ⟨VJ.card, Finset.mem_Icc.mpr ⟨hVJ1, hVJle⟩, VJ, rfl, H, hHcond, S,
      (Set.Finite.mem_toFinset _).mpr hSL, hSHD, hJle⟩
  have h1 : μ.real ((EventMajorGood n D L₀ r)ᶜ ∩ EventLocalTreeOrUnicyclic n (5 * erL d n)) ≤
      ∑ m ∈ Finset.Icc 1 ((r + 1) * L₀),
        ∑ VJ ∈ (Finset.univ : Finset (Fin n)).powersetCard m,
          ∑ H ∈ graphSet VJ, ∑ S ∈ subSet VJ, μ.real (WitnessSet VJ H S) :=
    (measureReal_mono hsub_union (measure_ne_top _ _)).trans
      ((measureReal_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun _ _ ↦
        (measureReal_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun _ _ ↦
          (measureReal_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun _ _ ↦
            measureReal_biUnion_finset_le _ _))))
  have h2 : (∑ m ∈ Finset.Icc 1 ((r + 1) * L₀),
      ∑ VJ ∈ (Finset.univ : Finset (Fin n)).powersetCard m,
        ∑ H ∈ graphSet VJ, ∑ S ∈ subSet VJ, μ.real (WitnessSet VJ H S)) ≤
      ∑ m ∈ Finset.Icc 1 ((r + 1) * L₀),
        ((n : ℝ) / (d * (m : ℝ) ^ 2) + 1 / 2) * (Real.exp 1 * d) ^ m * (2 : ℝ) ^ m * eExp := by
    refine Finset.sum_le_sum fun m hm ↦ ?_
    have hm_b := Finset.mem_Icc.mp hm
    have h2m_nn : 0 ≤ (2 : ℝ) ^ m * eExp := mul_nonneg (pow_nonneg (by norm_num) _) heExp_nn
    have hVJ_sum : ∀ VJ ∈ (Finset.univ : Finset (Fin n)).powersetCard m,
        (∑ H ∈ graphSet VJ, ∑ S ∈ subSet VJ, μ.real (WitnessSet VJ H S)) ≤
          ((m : ℝ) ^ (m - 2) * (d / n) ^ (m - 1) +
            (m : ℝ) ^ (m - 2) * ((m : ℝ) ^ 2 / 2) * (d / n) ^ m) * ((2 : ℝ) ^ m * eExp) := by
      intro VJ hVJ; have hVJm : VJ.card = m := (Finset.mem_powersetCard.mp hVJ).2
      have hScard_le : ((subSet VJ).card : ℝ) ≤ (2 : ℝ) ^ m := by
        have hle := Finset.card_le_univ (subSet VJ)
        rw [Fintype.card_finset, fintypeCard_finset_coe VJ, hVJm] at hle; exact_mod_cast hle
      have hH_sum : ∀ H ∈ graphSet VJ,
          (∑ S ∈ subSet VJ, μ.real (WitnessSet VJ H S)) ≤
            (d / n) ^ H.edgeSet.ncard * ((2 : ℝ) ^ m * eExp) := fun H hH ↦ by
        have hHc := (Set.Finite.mem_toFinset _).mp hH
        have hdn_pow_nn : 0 ≤ (d / n) ^ H.edgeSet.ncard :=
          pow_nonneg (div_nonneg hd0.le hn0.le) _
        calc ∑ S ∈ subSet VJ, μ.real (WitnessSet VJ H S)
            ≤ ∑ _S ∈ subSet VJ, (d / n) ^ H.edgeSet.ncard * eExp := Finset.sum_le_sum fun S hS ↦
                prob_witnessSet_le hη hd0 hdn hgap VJ H S ((Set.Finite.mem_toFinset _).mp hS)
                  (hHc.2.trans ((hVJm ▸ hm_b.2).trans ((Nat.mul_le_mul_left (r + 1)
                    ((Set.Finite.mem_toFinset _).mp hS)).trans_eq (Nat.mul_assoc _ _ _).symm)))
          _ ≤ (2 : ℝ) ^ m * ((d / n) ^ H.edgeSet.ncard * eExp) := by
              rw [Finset.sum_const, nsmul_eq_mul]
              exact mul_le_mul_of_nonneg_right hScard_le (mul_nonneg hdn_pow_nn heExp_nn)
          _ = (d / n) ^ H.edgeSet.ncard * ((2 : ℝ) ^ m * eExp) := by ring
      refine (Finset.sum_le_sum hH_sum).trans ?_; rw [← Finset.sum_mul]
      refine mul_le_mul_of_nonneg_right ?_ h2m_nn
      simpa [graphSet, hVJm] using sum_treeOrUnicyclic_on_finset_le hd0 VJ (hVJm.symm ▸ hm_b.1)
    refine (Finset.sum_le_sum hVJ_sum).trans ?_
    rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← mul_assoc]
    exact (mul_le_mul_of_nonneg_right
      (count_treeOrUnicyclic_expected_le hm_b.1 hd0 hdn) h2m_nn).trans_eq (by ring)
  have h3 : (∑ m ∈ Finset.Icc 1 ((r + 1) * L₀),
      ((n : ℝ) / (d * (m : ℝ) ^ 2) + 1 / 2) * (Real.exp 1 * d) ^ m * (2 : ℝ) ^ m * eExp) ≤
      (n : ℝ) * (1 / d + 1 / 2) * ((2 * Real.exp 1 * d) / (2 * Real.exp 1 * d - 1)) *
        (2 * Real.exp 1 * d) ^ ((r + 1) * L₀) * eExp := by
    have hcoeff : ∀ m ∈ Finset.Icc 1 ((r + 1) * L₀),
        ((n : ℝ) / (d * (m : ℝ) ^ 2) + 1 / 2) * (Real.exp 1 * d) ^ m * (2 : ℝ) ^ m * eExp ≤
          (n : ℝ) * (1 / d + 1 / 2) * eExp * (2 * Real.exp 1 * d) ^ m := fun m hm ↦ by
      have hm1 : (1 : ℝ) ≤ (m : ℝ) ^ 2 := by
        have := (Finset.mem_Icc.mp hm).1; exact_mod_cast (by nlinarith : 1 ≤ m ^ 2)
      have hndm := div_le_div_of_nonneg_left hn0.le hd0 (le_mul_of_one_le_right hd0.le hm1)
      have hsum_le : (n : ℝ) / (d * (m : ℝ) ^ 2) + 1 / 2 ≤ (n : ℝ) * (1 / d + 1 / 2) := by
        have : (n : ℝ) / d + (n : ℝ) / 2 = (n : ℝ) * (1 / d + 1 / 2) := by ring
        linarith
      have hpow : (Real.exp 1 * d) ^ m * (2 : ℝ) ^ m = (2 * Real.exp 1 * d) ^ m := by
        rw [← mul_pow]; ring
      rw [mul_assoc _ ((Real.exp 1 * d) ^ m), mul_assoc _ _ eExp, hpow]
      exact (mul_le_mul_of_nonneg_right hsum_le
        (mul_nonneg (pow_nonneg (zero_lt_one.trans hed2).le _) heExp_nn)).trans_eq (by ring)
    refine (Finset.sum_le_sum hcoeff).trans ?_; rw [← Finset.mul_sum]
    have hg : ∑ m ∈ Finset.Icc 1 ((r + 1) * L₀), (2 * Real.exp 1 * d) ^ m ≤
        (2 * Real.exp 1 * d) / (2 * Real.exp 1 * d - 1) *
          (2 * Real.exp 1 * d) ^ ((r + 1) * L₀) := by
      refine (geom_Icc_le hed2 ((r + 1) * L₀)).trans_eq ?_; rw [pow_succ']; ring
    exact (mul_le_mul_of_nonneg_left hg
      (mul_nonneg (mul_nonneg hn0.le hcoef_nn) heExp_nn)).trans_eq (by ring)
  refine (h1.trans (h2.trans h3)).trans_eq ?_
  have hpow_exp : (2 * Real.exp 1 * d) ^ ((r + 1) * L₀) =
      Real.exp (((r : ℝ) + 1) * Real.log (2 * Real.exp 1 * d) * (L₀ : ℝ)) := by
    rw [← Real.rpow_natCast, Real.rpow_def_of_pos (zero_lt_one.trans hed2)]
    congr 1; push_cast; ring
  rw [mul_assoc ((n : ℝ) * _ * _), hpow_exp]; dsimp only [eExp]; rw [← Real.exp_add]; congr 2; ring

private lemma erL_tendsto_atTop {d : ℝ} (hd : 1 < d) :
    Tendsto (fun n : ℕ ↦ erL d n) atTop atTop := by
  have hlog_pos : 0 < 1000 * Real.log (2 * Real.exp 1 * d) :=
    mul_pos (by norm_num) (Real.log_pos (by nlinarith [Real.one_le_exp zero_le_one]))
  have ht := (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).atTop_div_const hlog_pos
  rw [tendsto_atTop_atTop] at ht ⊢
  intro M; obtain ⟨N, hN⟩ := ht (M : ℝ); exact ⟨N, fun n hn ↦ Nat.le_floor (hN n hn)⟩

/-- **Asymptotic joint vanishing under explicit degree conditions**: when `d > 1`,
`(1 + η / 4) d ≤ D - 8(r + 1)(2r + 1)`, and
`20000 ln (2ed) ≤ C_η d / (8r + 4) - (r + 1) ln (2ed)`, the joint failure probability tends to
`0` as `n → ∞`. -/
theorem high_degree_small_occupancy_joint_tendsto_of_bound {r : ℕ} {η d : ℝ}
    (hη : 0 < η) (hd : 1 < d)
    (hgap : (1 + η / 4) * d ≤ (erCutoffD η d : ℝ) - 8 * ((r : ℝ) + 1) * (2 * (r : ℝ) + 1))
    (hrate : 20000 * Real.log (2 * Real.exp 1 * d) ≤
      occupancyDecayConst η * d / (8 * (r : ℝ) + 4) -
        ((r : ℝ) + 1) * Real.log (2 * Real.exp 1 * d)) :
    Tendsto (fun n : ℕ ↦ (G(Fin n, erEdgeProb d n)).real
      ((EventMajorGood n (erCutoffD η d) (erL d n / 4) r)ᶜ ∩
        EventLocalTreeOrUnicyclic n (5 * erL d n))) atTop (𝓝 0) := by
  let a : ℝ := 2 * Real.exp 1 * d
  have ha1 : 1 < a := by dsimp [a]; nlinarith [Real.one_le_exp zero_le_one]
  have hloga : 0 < Real.log a := Real.log_pos ha1
  let C₀ : ℝ := (1 / d + 1 / 2) * (a / (a - 1)) * Real.exp (25000 * Real.log a)
  have ht_rpow : Tendsto (fun n : ℕ ↦ C₀ * (n : ℝ) ^ (-4 : ℝ)) atTop (𝓝 0) := by
    simpa using ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 4)).comp
      tendsto_natCast_atTop_atTop).const_mul C₀
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht_rpow
    (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
  filter_upwards [(tendsto_atTop.mp (erL_tendsto_atTop hd)) r,
    eventually_ge_atTop (max 1 (Nat.ceil d))] with n hrL_n hn_d
  have hn1 : 1 ≤ n := le_trans (le_max_left _ _) hn_d
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  have hdn : d ≤ n := (Nat.le_ceil d).trans (by exact_mod_cast le_trans (le_max_right _ _) hn_d)
  have hbound := prob_not_majorGood_inter_localTreeOrUnicyclic_le hη hd hdn
    (by omega : erL d n / 4 + r ≤ 5 * erL d n) hgap
  have hL0_lb : Real.log n / (4000 * Real.log a) - 5 / 4 ≤ ((erL d n / 4 : ℕ) : ℝ) := by
    have hL_lt : Real.log n / (1000 * Real.log a) - 1 < (erL d n : ℝ) := by
      rw [erL_def]; linarith [Nat.lt_floor_add_one (Real.log n / (1000 * Real.log a))]
    have hdiv_lt : (erL d n : ℝ) < 4 * (((erL d n / 4 : ℕ) : ℝ) + 1) := by
      exact_mod_cast (by omega : erL d n < 4 * (erL d n / 4 + 1))
    have h4 : Real.log n / (4000 * Real.log a) = (Real.log n / (1000 * Real.log a)) / 4 := by ring
    linarith
  have hrate_pos : 0 ≤ occupancyDecayConst η * d / (8 * (r : ℝ) + 4) -
      ((r : ℝ) + 1) * Real.log a := (mul_nonneg (by norm_num) hloga.le).trans hrate
  have hexp_le : Real.exp (-(occupancyDecayConst η * d / (8 * (r : ℝ) + 4) -
        ((r : ℝ) + 1) * Real.log a) * (erL d n / 4 : ℕ)) ≤
      Real.exp (25000 * Real.log a) * (n : ℝ) ^ (-5 : ℝ) := by
    rw [Real.rpow_def_of_pos hn0, ← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
    have hmul1 : (20000 * Real.log a) * (Real.log n / (4000 * Real.log a) - 5 / 4) ≤
        (occupancyDecayConst η * d / (8 * (r : ℝ) + 4) - ((r : ℝ) + 1) * Real.log a) *
          (erL d n / 4 : ℕ) := by
      rcases le_total (Real.log n / (4000 * Real.log a) - 5 / 4) 0 with hneg | hpos
      · exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) hneg).trans
          (mul_nonneg hrate_pos (Nat.cast_nonneg _))
      · exact mul_le_mul hrate hL0_lb hpos hrate_pos
    have hid : (20000 * Real.log a) * (Real.log n / (4000 * Real.log a) - 5 / 4) =
        5 * Real.log n - 25000 * Real.log a := by field_simp [hloga.ne']; ring
    linarith
  have hrpow_eq : (n : ℝ) * (n : ℝ) ^ (-5 : ℝ) = (n : ℝ) ^ (-4 : ℝ) := by
    conv_lhs => lhs; rw [← Real.rpow_one (n : ℝ)]
    rw [← Real.rpow_add hn0]; norm_num
  refine hbound.trans ((mul_le_mul_of_nonneg_left hexp_le
    (mul_nonneg (mul_nonneg hn0.le (by positivity))
      (div_nonneg (by positivity) (sub_pos.mpr ha1).le))).trans_eq ?_)
  calc (n : ℝ) * (1 / d + 1 / 2) * (a / (a - 1)) *
        (Real.exp (25000 * Real.log a) * (n : ℝ) ^ (-5 : ℝ))
      = C₀ * ((n : ℝ) * (n : ℝ) ^ (-5 : ℝ)) := by dsimp [C₀]; ring
    _ = C₀ * (n : ℝ) ^ (-4 : ℝ) := by rw [hrpow_eq]

/-- **Asymptotic conditional limit under explicit degree conditions** (`arXiv:2610.25391v2`,
Lemma `lem:high-degree-small-occupancy`): under the explicit degree threshold conditions on
`d` and `r`, the conditional probability of `EventMajorGood` given
`EventLocalTreeOrUnicyclic n (5 * erL d n)` tends to `1` as `n → ∞`. -/
theorem high_degree_small_occupancy_tendsto_of_bound {r : ℕ} {η d : ℝ}
    (hη : 0 < η) (hd : 1 < d)
    (hgap : (1 + η / 4) * d ≤ (erCutoffD η d : ℝ) - 8 * ((r : ℝ) + 1) * (2 * (r : ℝ) + 1))
    (hrate : 20000 * Real.log (2 * Real.exp 1 * d) ≤
      occupancyDecayConst η * d / (8 * (r : ℝ) + 4) -
        ((r : ℝ) + 1) * Real.log (2 * Real.exp 1 * d)) :
    Tendsto (fun n : ℕ ↦
      ((G(Fin n, erEdgeProb d n))[|EventLocalTreeOrUnicyclic n (5 * erL d n)]).real
        (EventMajorGood n (erCutoffD η d) (erL d n / 4) r)) atTop (𝓝 1) := by
  have hloc := locally_tree_or_unicyclic_tendsto hd
  have hjoint := high_degree_small_occupancy_joint_tendsto_of_bound hη hd hgap hrate
  have hquot : Tendsto (fun n : ℕ ↦
      ((G(Fin n, erEdgeProb d n)).real (EventLocalTreeOrUnicyclic n (5 * erL d n)) -
        (G(Fin n, erEdgeProb d n)).real
          ((EventMajorGood n (erCutoffD η d) (erL d n / 4) r)ᶜ ∩
            EventLocalTreeOrUnicyclic n (5 * erL d n))) /
      (G(Fin n, erEdgeProb d n)).real (EventLocalTreeOrUnicyclic n (5 * erL d n)))
      atTop (𝓝 ((1 - 0) / 1)) := (hloc.sub hjoint).div hloc one_ne_zero
  rw [sub_zero, div_one] at hquot
  refine hquot.congr' (Eventually.of_forall fun n ↦ ?_); dsimp only
  let μ := G(Fin n, erEdgeProb d n)
  let A := EventMajorGood n (erCutoffD η d) (erL d n / 4) r
  let B := EventLocalTreeOrUnicyclic n (5 * erL d n)
  have hmB : MeasurableSet B := (Set.toFinite B).measurableSet
  have hmAcB : MeasurableSet (Aᶜ ∩ B) := (Set.toFinite _).measurableSet
  have hpart : B = (A ∩ B) ∪ (Aᶜ ∩ B) := by ext G; by_cases hGA : G ∈ A <;> simp [hGA]
  have hadd : μ.real B = μ.real (A ∩ B) + μ.real (Aᶜ ∩ B) := by
    conv_lhs => rw [hpart]
    exact measureReal_union (Set.disjoint_left.mpr fun _ h1 h2 ↦ h2.1 h1.1) hmAcB
  have hcond : (μ[|B]).real A = μ.real (A ∩ B) / μ.real B := by
    rw [measureReal_def, ProbabilityTheory.cond_apply hmB, ENNReal.toReal_mul, ENNReal.toReal_inv,
      Set.inter_comm, ← measureReal_def, ← measureReal_def, div_eq_inv_mul]
  rw [hcond, hadd, show μ.real (A ∩ B) + μ.real (Aᶜ ∩ B) - μ.real (Aᶜ ∩ B) = μ.real (A ∩ B) by
    ring]

private lemma eventually_mul_log5_le {c K : ℝ} (hc : 0 < c) (hK : 0 < K) :
    ∀ᶠ x : ℝ in atTop, K * (Real.log x) ^ 5 ≤ c * x := by
  have hlog5 : Tendsto (fun x : ℝ ↦ (Real.log x) ^ 5 / x) atTop (𝓝 0) := by
    have h5 := ((_root_.isLittleO_log_rpow_atTop
      (by norm_num : (0 : ℝ) < 1 / 5)).tendsto_div_nhds_zero).pow 5
    simp only [zero_pow (by norm_num : 5 ≠ 0)] at h5
    refine h5.congr' (by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
      rw [div_pow, ← Real.rpow_natCast (x ^ (1 / 5 : ℝ)) 5, ← Real.rpow_mul hx.le]; norm_num)
  filter_upwards [hlog5.eventually_le_const (div_pos hc hK),
    eventually_gt_atTop (0 : ℝ)] with x hx hx0
  rw [div_le_iff₀ hx0] at hx
  exact (mul_le_mul_of_nonneg_left hx hK.le).trans_eq (by field_simp [hK.ne'])

/-- **High-degree small-occupancy theorem for `r ≤ C (ln d)^2`** (`arXiv:2610.25391v2`,
Lemma `lem:high-degree-small-occupancy`): for any `η > 0` and `C ≥ 0`, there exists `d₀ > 1`
such that for all `d ≥ d₀` and all `r : ℕ` with `(r : ℝ) ≤ C * (Real.log d) ^ 2`, the
conditional probability of `EventMajorGood` given `EventLocalTreeOrUnicyclic n (5 * erL d n)`
tends to `1` as `n → ∞`. -/
theorem high_degree_small_occupancy_tendsto_of_le {η C : ℝ} (hη : 0 < η) (hC : 0 ≤ C) :
    ∃ d₀ : ℝ, 1 < d₀ ∧ ∀ d ≥ d₀, ∀ r : ℕ, (r : ℝ) ≤ C * (Real.log d) ^ 2 →
      Tendsto (fun n : ℕ ↦
        ((G(Fin n, erEdgeProb d n))[|EventLocalTreeOrUnicyclic n (5 * erL d n)]).real
          (EventMajorGood n (erCutoffD η d) (erL d n / 4) r)) atTop (𝓝 1) := by
  let K₁ : ℝ := 16 * (C + 1) ^ 2 + 1; let K₂ : ℝ := 24 * 20001 * (C + 1) ^ 2
  have hCpos : 0 < occupancyDecayConst η := occupancyDecayConst_pos hη
  obtain ⟨d₀, hd₀⟩ := eventually_atTop.mp ((eventually_ge_atTop (Real.exp 1)).and
    ((eventually_mul_log5_le (by positivity : 0 < η / 12) (by positivity : 0 < K₁)).and
      (eventually_mul_log5_le hCpos (by positivity : 0 < K₂))))
  refine ⟨max d₀ (Real.exp 1), lt_of_lt_of_le (by linarith [Real.add_one_lt_exp one_ne_zero])
    (le_max_right _ _), fun d hd r hr ↦ ?_⟩
  obtain ⟨hd_exp, hK₁, hK₂⟩ := hd₀ d (le_trans (le_max_left _ _) hd)
  have hd1 : 1 < d := lt_of_lt_of_le (by linarith [Real.add_one_lt_exp one_ne_zero]) hd_exp
  have hlog_ge1 : 1 ≤ Real.log d := (Real.log_exp 1).symm ▸ Real.log_le_log (Real.exp_pos 1) hd_exp
  have hlog2ed_le : Real.log (2 * Real.exp 1 * d) ≤ 3 * Real.log d := by
    rw [Real.log_mul (by positivity) (zero_lt_one.trans hd1).ne']
    have h2e : Real.log (2 * Real.exp 1) ≤ 2 := by
      have : 2 * Real.exp 1 ≤ Real.exp 2 := by
        rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
        nlinarith [Real.add_one_lt_exp one_ne_zero, Real.exp_pos 1]
      exact (Real.log_le_log (by positivity) this).trans_eq (Real.log_exp 2)
    linarith
  have hr1_le : (r : ℝ) + 1 ≤ (C + 1) * (Real.log d) ^ 2 := by
    have hsq : 1 ≤ (Real.log d) ^ 2 := by nlinarith
    nlinarith
  have hlog4_le5 : (Real.log d) ^ 4 ≤ (Real.log d) ^ 5 := by
    have : 0 ≤ (Real.log d) ^ 4 := by positivity
    nlinarith
  have hD_lb : (1 + η / 3) * d - 1 < (erCutoffD η d : ℝ) := by
    rw [erCutoffD_def]; exact Nat.sub_one_lt_floor _
  have hgap : (1 + η / 4) * d ≤ (erCutoffD η d : ℝ) - 8 * ((r : ℝ) + 1) * (2 * (r : ℝ) + 1) := by
    have hquad : 8 * ((r : ℝ) + 1) * (2 * (r : ℝ) + 1) ≤ 16 * ((r : ℝ) + 1) ^ 2 := by nlinarith
    have hpow4 : 16 * ((r : ℝ) + 1) ^ 2 ≤ 16 * (C + 1) ^ 2 * (Real.log d) ^ 4 :=
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hr1_le 2)
        (by norm_num)).trans_eq (by ring)
    have hone : (1 : ℝ) ≤ (Real.log d) ^ 5 := one_le_pow₀ hlog_ge1
    have hpow5 := mul_le_mul_of_nonneg_left hlog4_le5 (show 0 ≤ 16 * (C + 1) ^ 2 by positivity)
    have hK1_eq : K₁ * (Real.log d) ^ 5 =
        16 * (C + 1) ^ 2 * (Real.log d) ^ 5 + (Real.log d) ^ 5 := by dsimp [K₁]; ring
    linarith
  have hrate : 20000 * Real.log (2 * Real.exp 1 * d) ≤
      occupancyDecayConst η * d / (8 * (r : ℝ) + 4) -
        ((r : ℝ) + 1) * Real.log (2 * Real.exp 1 * d) := by
    rw [le_sub_iff_add_le, le_div_iff₀ (by positivity)]
    have hr2 : (r : ℝ) + 20001 ≤ 20001 * ((r : ℝ) + 1) := by linarith
    have hr8 : 8 * (r : ℝ) + 4 ≤ 8 * ((r : ℝ) + 1) := by linarith
    have hlog_nn : 0 ≤ Real.log (2 * Real.exp 1 * d) :=
      Real.log_nonneg (by nlinarith [Real.one_le_exp zero_le_one])
    have hprod : ((r : ℝ) + 20001) * Real.log (2 * Real.exp 1 * d) * (8 * (r : ℝ) + 4) ≤
        K₂ * (Real.log d) ^ 5 :=
      calc ((r : ℝ) + 20001) * Real.log (2 * Real.exp 1 * d) * (8 * (r : ℝ) + 4)
          ≤ (20001 * ((r : ℝ) + 1)) * (3 * Real.log d) * (8 * ((r : ℝ) + 1)) := by gcongr
        _ = 24 * 20001 * ((r : ℝ) + 1) ^ 2 * Real.log d := by ring
        _ ≤ 24 * 20001 * ((C + 1) * (Real.log d) ^ 2) ^ 2 * Real.log d := by gcongr
        _ = K₂ * (Real.log d) ^ 5 := by dsimp [K₂]; ring
    linarith
  exact high_degree_small_occupancy_tendsto_of_bound hη hd1 hgap hrate

/-- **High-degree small-occupancy theorem for `r = ⌈C (ln d)^2⌉`** (`arXiv:2610.25391v2`,
Lemma `lem:high-degree-small-occupancy`): for any `η > 0` and `C ≥ 0`, there exists `d₀ > 1`
such that for all `d ≥ d₀`, taking `r = Nat.ceil (C * (Real.log d) ^ 2)`, the conditional
probability of `EventMajorGood` given `EventLocalTreeOrUnicyclic n (5 * erL d n)` tends to `1`
as `n → ∞`. -/
theorem high_degree_small_occupancy_tendsto {η C : ℝ} (hη : 0 < η) (hC : 0 ≤ C) :
    ∃ d₀ : ℝ, 1 < d₀ ∧ ∀ d ≥ d₀,
      let r := Nat.ceil (C * (Real.log d) ^ 2)
      Tendsto (fun n : ℕ ↦
        ((G(Fin n, erEdgeProb d n))[|EventLocalTreeOrUnicyclic n (5 * erL d n)]).real
          (EventMajorGood n (erCutoffD η d) (erL d n / 4) r)) atTop (𝓝 1) := by
  obtain ⟨d₀, hd₀1, hd₀⟩ := high_degree_small_occupancy_tendsto_of_le hη (by linarith : 0 ≤ C + 1)
  refine ⟨max d₀ (Real.exp 1), lt_of_lt_of_le hd₀1 (le_max_left _ _), fun d hd ↦ ?_⟩
  have hlog1 : 1 ≤ Real.log d := (Real.log_exp 1).symm ▸
    Real.log_le_log (Real.exp_pos 1) (le_trans (le_max_right _ _) hd)
  have hceil : (Nat.ceil (C * (Real.log d) ^ 2) : ℝ) ≤ (C + 1) * (Real.log d) ^ 2 := by
    have hlt := Nat.ceil_lt_add_one (by positivity : 0 ≤ C * (Real.log d) ^ 2)
    have hsq : 1 ≤ (Real.log d) ^ 2 := by nlinarith
    linarith
  exact hd₀ d (le_trans (le_max_left _ _) hd) (Nat.ceil (C * (Real.log d) ^ 2)) hceil

end MainTheorems

end Papers.arxiv_2610_25391
