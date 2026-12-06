module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yue Bi, Michèle Wigger, "Necessity of
   Cooperative Transmissions for Wireless MapReduce", arXiv:2601.11844 (v1),
   https://arxiv.org/abs/2601.11844. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_11844.JacobianCertExtract

import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Ring
import Papers.arxiv_2601_11844.PrecodingScheme

/-!
# Canonical Pair Correspondence, Determinant Derivatives, and $\mathbb{F}_{241}$ Minor Inverses

Connects the boolean canonical-pair predicate `isCanonPair` to `precodingPairs`, establishes the
partial-derivative expansion of `effectiveChannelMinorMatrix` determinants via the adjugate matrix,
and proves correctness of `computeAndCheckB` and `certSelectedCol`.
-/

public section

namespace Papers.arxiv_2601_11844

open MvPolynomial

/-! ### 1. Canonical Pairs and List Correspondence -/

lemma list_eq_of_pairwise_lt_nat :
    ∀ {l₁ l₂ : List ℕ}, l₁.Pairwise (· < ·) → l₂.Pairwise (· < ·) →
      (∀ x, x ∈ l₁ ↔ x ∈ l₂) → l₁ = l₂
  | [], [], _, _, _ => rfl
  | [], b :: bs, _, _, hmem => False.elim (List.not_mem_nil ((hmem b).mpr List.mem_cons_self))
  | a :: as, [], _, _, hmem => False.elim (List.not_mem_nil ((hmem a).mp List.mem_cons_self))
  | a :: as, b :: bs, hp1, hp2, hmem => by
    obtain ⟨ha_lt, has⟩ := List.pairwise_cons.mp hp1
    obtain ⟨hb_lt, hbs⟩ := List.pairwise_cons.mp hp2
    have hab : a = b := by
      rcases List.mem_cons.mp ((hmem a).mp List.mem_cons_self) with heq | h_in_bs
      · exact heq
      · rcases List.mem_cons.mp ((hmem b).mpr List.mem_cons_self) with heq | h_in_as
        · exact heq.symm
        · exact False.elim (lt_asymm (ha_lt b h_in_as) (hb_lt a h_in_bs))
    subst hab
    congr 1
    refine list_eq_of_pairwise_lt_nat has hbs fun x ↦ ?_
    constructor
    · intro hx
      rcases List.mem_cons.mp ((hmem x).mp (List.mem_cons_of_mem a hx)) with rfl | hx'
      · exact False.elim (lt_irrefl x (ha_lt x hx))
      · exact hx'
    · intro hx
      rcases List.mem_cons.mp ((hmem x).mpr (List.mem_cons_of_mem a hx)) with rfl | hx'
      · exact False.elim (lt_irrefl x (hb_lt x hx))
      · exact hx'

lemma listSorted_lt_pairwise : ∀ {l : List ℕ},
    listSorted (· < ·) l = true → l.Pairwise (· < ·)
  | [], _ => List.Pairwise.nil
  | [x], _ => List.pairwise_singleton _ _
  | a :: b :: rest, h => by
    rw [listSorted_def, Bool.and_eq_true, decide_eq_true_eq] at h
    have ih := listSorted_lt_pairwise h.2
    rw [List.pairwise_cons]
    refine ⟨fun x hx ↦ ?_, ih⟩
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact h.1
    · exact h.1.trans ((List.pairwise_cons.mp ih).1 x hx')

/-- Convert a list of node indices into a `Finset (Fin K)`. -/
@[expose] def finsetOfList (K : ℕ) (T : List ℕ) : Finset (Fin K) :=
  (Finset.univ : Finset (Fin K)).filter fun x ↦ T.contains x.1

lemma mem_finsetOfList_iff {K : ℕ} {T : List ℕ} {x : Fin K} :
    x ∈ finsetOfList K T ↔ x.1 ∈ T := by
  simp [finsetOfList]

lemma sortedNodes_finsetOfList_val {K : ℕ} {T : List ℕ}
    (hs : listSorted (· < ·) T = true) (hall : T.all (· < K) = true) :
    (sortedNodes (finsetOfList K T)).map Fin.val = T := by
  refine list_eq_of_pairwise_lt_nat ?_ (listSorted_lt_pairwise hs) fun x ↦ ?_
  · exact (pairwise_lt_sortedNodes _).map _ fun _ _ h ↦ h
  · simp only [List.mem_map, mem_sortedNodes_iff, mem_finsetOfList_iff]
    constructor
    · rintro ⟨y, hy, rfl⟩; exact hy
    · intro hx
      have hxK : x < K := by
        rw [List.all_eq_true] at hall
        simpa using hall x hx
      exact ⟨⟨x, hxK⟩, hx, rfl⟩

private lemma sortedNodes_active_canon_val (K : ℕ) :
    (sortedNodes (activeNodes (canonicalInterfSet K))).map Fin.val =
      List.range (2 * halfLoad K) := by
  refine list_eq_of_pairwise_lt_nat ?_ List.pairwise_lt_range fun x ↦ ?_
  · exact (pairwise_lt_sortedNodes _).map _ fun _ _ h ↦ h
  · simp only [List.mem_map, mem_sortedNodes_iff, mem_activeNodes_iff, mem_canonicalInterfSet_iff,
      not_le, List.mem_range]
    constructor
    · rintro ⟨y, hy, rfl⟩; exact hy
    · intro hx
      have hxK : x < K := hx.trans_le (two_mul_halfLoad_le K)
      exact ⟨⟨x, hxK⟩, hx, rfl⟩

lemma sortedNodes_zfNodeSet_canon_val {K : ℕ} (k : ℕ) (hk : k < K) (T : List ℕ) :
    (sortedNodes (zfNodeSet K (canonicalInterfSet K) ⟨k, hk⟩ (finsetOfList K T))).map Fin.val =
      (List.range (2 * halfLoad K)).filter (fun i ↦ i != k && !(T.contains i)) := by
  refine list_eq_of_pairwise_lt_nat ?_ (List.pairwise_lt_range.filter _) fun x ↦ ?_
  · exact (pairwise_lt_sortedNodes _).map _ fun _ _ h ↦ h
  · simp only [List.mem_map, mem_sortedNodes_iff, mem_zfNodeSet_iff, mem_finsetOfList_iff,
      mem_canonicalInterfSet_iff, not_le, List.mem_filter, List.mem_range, Bool.and_eq_true,
      bne_iff_ne, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not, ne_eq,
      Fin.ext_iff]
    constructor
    · rintro ⟨y, ⟨hyT, hy2r, hyk⟩, rfl⟩; exact ⟨hy2r, hyk, hyT⟩
    · rintro ⟨hx2r, hxk, hxT⟩
      have hxK : x < K := hx2r.trans_le (two_mul_halfLoad_le K)
      exact ⟨⟨x, hxK⟩, ⟨hxT, hx2r, hxk⟩, rfl⟩

private lemma mod_sub_back_nat {m idx d : ℕ} (hidx : idx < m) (hd : d < m) :
    (idx + m - ((idx + m - d) % m)) % m = d := by
  by_cases hle : d ≤ idx
  · have h1 : (idx + m - d) % m = idx - d := by
      have : idx + m - d = (idx - d) + m := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [h1, show idx + m - (idx - d) = d + m by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hd]
  · have h1 : (idx + m - d) % m = idx + m - d := Nat.mod_eq_of_lt (by omega)
    rw [h1, show idx + m - (idx + m - d) = d by omega, Nat.mod_eq_of_lt hd]

private lemma mem_precodingPairs_canon_of_pred (K : ℕ) (hK : 5 ≤ K)
    {k : ℕ} (hk : k < 2 * halfLoad K) {T : Finset (Fin K)} (hT_card : T.card = halfLoad K)
    (hk_notT : (⟨k, hk.trans_le (two_mul_halfLoad_le K)⟩ : Fin K) ∉ T)
    (hT_active : ∀ x ∈ T, x.1 < 2 * halfLoad K)
    (hpred : ∀ d ∈ Finset.Icc 1 (halfLoad K - 1),
      (⟨(k + 2 * halfLoad K - d) % (2 * halfLoad K),
        (Nat.mod_lt _ (by have := two_le_halfLoad hK; omega)).trans_le (two_mul_halfLoad_le K)⟩ :
        Fin K) ∈ T) :
    (⟨k, hk.trans_le (two_mul_halfLoad_le K)⟩, T) ∈ precodingPairs K (canonicalInterfSet K) := by
  set r := halfLoad K
  set m := 2 * r
  have hr2 : 2 ≤ r := two_le_halfLoad hK
  have hmK : m ≤ K := two_mul_halfLoad_le K
  set A := activeNodes (canonicalInterfSet K)
  set nodes := sortedNodes A
  have hm_eq : nodes.length = m := by
    rw [length_sortedNodes, card_activeNodes (canonicalInterfSet_mem_rSubsets K)]
  have hm_pos : 0 < nodes.length := by omega
  have hnodes_val : ∀ j : Fin nodes.length, nodes[j.1].1 = j.1 := by
    intro j
    have hval := congrArg (fun l ↦ l[j.1]?) (sortedNodes_active_canon_val K)
    have hj_rng : j.1 < (List.range m).length := by rw [List.length_range]; omega
    rw [List.getElem?_map, List.getElem?_eq_getElem j.2, List.getElem?_eq_getElem hj_rng,
      List.getElem_range] at hval
    exact Option.some.inj (by simpa using hval)
  set idxF : Fin nodes.length := ⟨k, by omega⟩
  set P_idx := (cyclicPredIndices nodes.length r idxF).image fun j ↦ nodes[j.1]
  have hP_sub : P_idx ⊆ T := by
    intro x hx
    rw [Finset.mem_image] at hx
    obtain ⟨j, hj, rfl⟩ := hx
    rw [mem_cyclicPredIndices_iff] at hj
    have hj_lt : j.1 < m := hm_eq ▸ j.2
    have hd1 : 1 ≤ (k + m - j.1) % m ∧ (k + m - j.1) % m ≤ r - 1 := by
      simpa only [hm_eq] using hj
    set d := (k + m - j.1) % m
    have hj_back : j.1 = (k + m - d) % m := (mod_sub_back_nat hk hj_lt).symm
    have hmem := hpred d (Finset.mem_Icc.mpr hd1)
    have hnode_eq : nodes[j.1] = ⟨(k + m - d) % m,
        (Nat.mod_lt _ (by omega)).trans_le hmK⟩ := Fin.ext ((hnodes_val j).trans hj_back)
    rwa [hnode_eq]
  have hP_card : P_idx.card = r - 1 := by
    rw [Finset.card_image_of_injective _ (fun j₁ j₂ heq ↦ by
      apply Fin.ext; simpa [hnodes_val] using congrArg Fin.val heq)]
    exact card_cyclicPredIndices (by omega) hm_eq idxF
  have hex_t : ∃ x ∈ T, x ∉ P_idx := by
    by_contra hnone
    push Not at hnone
    have hcard_le : T.card ≤ P_idx.card := Finset.card_le_card hnone
    rw [hT_card, hP_card] at hcard_le
    omega
  obtain ⟨x, hxT, hx_notP⟩ := hex_t
  have hx_lt_m : x.1 < m := hT_active x hxT
  set t : Fin nodes.length := ⟨x.1, by omega⟩
  have hnodes_t : nodes[t.1] = x := Fin.ext (hnodes_val t)
  have ht_not : t ∉ insert idxF (cyclicPredIndices nodes.length r idxF) := by
    intro ht_ins
    rcases Finset.mem_insert.mp ht_ins with heq | htP
    · have hxk : x.1 = k := by simpa [t, idxF] using congrArg Fin.val heq
      exact hk_notT ((Fin.ext hxk : x = ⟨k, hk.trans_le hmK⟩) ▸ hxT)
    · exact hx_notP (hnodes_t ▸ Finset.mem_image_of_mem _ htP)
  have hT_eq : insert nodes[t.1] P_idx = T := by
    refine Finset.eq_of_subset_of_card_le
      (Finset.insert_subset_iff.mpr ⟨hnodes_t.symm ▸ hxT, hP_sub⟩) ?_
    have hnt_P : nodes[t.1] ∉ P_idx := by rw [hnodes_t]; exact hx_notP
    rw [Finset.card_insert_of_notMem hnt_P, hP_card, hT_card]
    omega
  have hk_eq : nodes[idxF.1] = ⟨k, hk.trans_le hmK⟩ := Fin.ext (hnodes_val idxF)
  rw [precodingPairs_def]
  simp only [show 0 < (sortedNodes (activeNodes (canonicalInterfSet K))).length from hm_pos,
    ↓reduceDIte, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
  refine ⟨idxF, t, ht_not, ?_⟩
  change ((⟨k, hk.trans_le hmK⟩, T) ∈
    (if Odd K ∧ nodes[(cyclicSucc hm_pos idxF).1] ∉ insert nodes[t.1] P_idx then
      {(nodes[idxF.1], insert nodes[t.1] P_idx),
        (nodes[(cyclicSucc hm_pos idxF).1], insert nodes[t.1] P_idx)}
    else {(nodes[idxF.1], insert nodes[t.1] P_idx)} : Finset (Fin K × Finset (Fin K))))
  rw [hT_eq, hk_eq]
  split_ifs <;> simp

private lemma mem_precodingPairs_canon_of_odd_succ (K : ℕ) (hK : 5 ≤ K) (hodd : Odd K)
    {k : ℕ} (hk : k < 2 * halfLoad K) {T : Finset (Fin K)} (hT_card : T.card = halfLoad K)
    (hk_notT : (⟨k, hk.trans_le (two_mul_halfLoad_le K)⟩ : Fin K) ∉ T)
    (hT_active : ∀ x ∈ T, x.1 < 2 * halfLoad K)
    (hidx_notT : (⟨(k + 2 * halfLoad K - 1) % (2 * halfLoad K),
      (Nat.mod_lt _ (by have := two_le_halfLoad hK; omega)).trans_le (two_mul_halfLoad_le K)⟩ :
      Fin K) ∉ T)
    (hpred : ∀ d ∈ Finset.Icc 1 (halfLoad K - 1),
      (⟨((k + 2 * halfLoad K - 1) % (2 * halfLoad K) + 2 * halfLoad K - d) % (2 * halfLoad K),
        (Nat.mod_lt _ (by have := two_le_halfLoad hK; omega)).trans_le (two_mul_halfLoad_le K)⟩ :
        Fin K) ∈ T) :
    (⟨k, hk.trans_le (two_mul_halfLoad_le K)⟩, T) ∈ precodingPairs K (canonicalInterfSet K) := by
  set r := halfLoad K
  set m := 2 * r
  have hr2 : 2 ≤ r := two_le_halfLoad hK
  have hmK : m ≤ K := two_mul_halfLoad_le K
  set A := activeNodes (canonicalInterfSet K)
  set nodes := sortedNodes A
  have hm_eq : nodes.length = m := by
    rw [length_sortedNodes, card_activeNodes (canonicalInterfSet_mem_rSubsets K)]
  have hm_pos : 0 < nodes.length := by omega
  have hnodes_val : ∀ j : Fin nodes.length, nodes[j.1].1 = j.1 := by
    intro j
    have hval := congrArg (fun l ↦ l[j.1]?) (sortedNodes_active_canon_val K)
    have hj_rng : j.1 < (List.range m).length := by rw [List.length_range]; omega
    rw [List.getElem?_map, List.getElem?_eq_getElem j.2, List.getElem?_eq_getElem hj_rng,
      List.getElem_range] at hval
    exact Option.some.inj (by simpa using hval)
  set idx := (k + m - 1) % m
  have hidx_lt : idx < m := Nat.mod_lt _ (by omega)
  set idxF : Fin nodes.length := ⟨idx, by omega⟩
  set P_idx := (cyclicPredIndices nodes.length r idxF).image fun j ↦ nodes[j.1]
  have hP_sub : P_idx ⊆ T := by
    intro x hx
    rw [Finset.mem_image] at hx
    obtain ⟨j, hj, rfl⟩ := hx
    rw [mem_cyclicPredIndices_iff] at hj
    have hj_lt : j.1 < m := hm_eq ▸ j.2
    have hd1 : 1 ≤ (idx + m - j.1) % m ∧ (idx + m - j.1) % m ≤ r - 1 := by
      simpa only [hm_eq] using hj
    set d := (idx + m - j.1) % m
    have hj_back : j.1 = (idx + m - d) % m := (mod_sub_back_nat hidx_lt hj_lt).symm
    have hmem := hpred d (Finset.mem_Icc.mpr hd1)
    have hnode_eq : nodes[j.1] = ⟨(idx + m - d) % m,
        (Nat.mod_lt _ (by omega)).trans_le hmK⟩ := Fin.ext ((hnodes_val j).trans hj_back)
    rwa [hnode_eq]
  have hP_card : P_idx.card = r - 1 := by
    rw [Finset.card_image_of_injective _ (fun j₁ j₂ heq ↦ by
      apply Fin.ext; simpa [hnodes_val] using congrArg Fin.val heq)]
    exact card_cyclicPredIndices (by omega) hm_eq idxF
  have hex_t : ∃ x ∈ T, x ∉ P_idx := by
    by_contra hnone
    push Not at hnone
    have hcard_le : T.card ≤ P_idx.card := Finset.card_le_card hnone
    rw [hT_card, hP_card] at hcard_le
    omega
  obtain ⟨x, hxT, hx_notP⟩ := hex_t
  have hx_lt_m : x.1 < m := hT_active x hxT
  set t : Fin nodes.length := ⟨x.1, by omega⟩
  have hnodes_t : nodes[t.1] = x := Fin.ext (hnodes_val t)
  have ht_not : t ∉ insert idxF (cyclicPredIndices nodes.length r idxF) := by
    intro ht_ins
    rcases Finset.mem_insert.mp ht_ins with heq | htP
    · have hxidx : x.1 = idx := by simpa [t, idxF] using congrArg Fin.val heq
      exact hidx_notT ((Fin.ext hxidx : x = ⟨idx, hidx_lt.trans_le hmK⟩) ▸ hxT)
    · exact hx_notP (hnodes_t ▸ Finset.mem_image_of_mem _ htP)
  have hT_eq : insert nodes[t.1] P_idx = T := by
    refine Finset.eq_of_subset_of_card_le
      (Finset.insert_subset_iff.mpr ⟨hnodes_t.symm ▸ hxT, hP_sub⟩) ?_
    have hnt_P : nodes[t.1] ∉ P_idx := by rw [hnodes_t]; exact hx_notP
    rw [Finset.card_insert_of_notMem hnt_P, hP_card, hT_card]
    omega
  have hsucc_val : (cyclicSucc hm_pos idxF).1 = k := by
    rw [cyclicSucc_val]
    have hval : idxF.1 = idx := rfl
    rw [hval, hm_eq]
    dsimp [idx]
    by_cases hk0 : k = 0
    · subst hk0
      rw [show (0 + m - 1) % m = m - 1 by rw [Nat.zero_add]; exact Nat.mod_eq_of_lt (by omega)]
      rw [show m - 1 + 1 = m by omega, Nat.mod_self]
    · have hsub : (k + m - 1) % m = k - 1 := by
        rw [show k + m - 1 = (k - 1) + m by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [hsub, show k - 1 + 1 = k by omega, Nat.mod_eq_of_lt hk]
  have hk_next : nodes[(cyclicSucc hm_pos idxF).1] = ⟨k, hk.trans_le hmK⟩ :=
    Fin.ext ((hnodes_val ⟨(cyclicSucc hm_pos idxF).1, _⟩).trans hsucc_val)
  rw [precodingPairs_def]
  simp only [show 0 < (sortedNodes (activeNodes (canonicalInterfSet K))).length from hm_pos,
    ↓reduceDIte, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
  refine ⟨idxF, t, ht_not, ?_⟩
  change ((⟨k, hk.trans_le hmK⟩, T) ∈
    (if Odd K ∧ nodes[(cyclicSucc hm_pos idxF).1] ∉ insert nodes[t.1] P_idx then
      {(nodes[idxF.1], insert nodes[t.1] P_idx),
        (nodes[(cyclicSucc hm_pos idxF).1], insert nodes[t.1] P_idx)}
    else {(nodes[idxF.1], insert nodes[t.1] P_idx)} : Finset (Fin K × Finset (Fin K))))
  rw [hT_eq, hk_next]
  simp [hodd, hk_notT]

lemma mem_precodingPairs_of_isCanonPair {K : ℕ} (hK : 6 ≤ K) (p : ℕ × List ℕ)
    (hp : isCanonPair K p = true) :
    ∃ (hk : p.1 < K),
      (⟨p.1, hk⟩, finsetOfList K p.2) ∈ precodingPairs K (canonicalInterfSet K) := by
  rw [isCanonPair_def] at hp
  rcases p with ⟨k, T⟩
  dsimp only at hp
  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq,
    decide_eq_true_eq, List.contains_eq_mem] at hp
  rcases hp with ⟨⟨⟨⟨⟨hTlen, hTsort⟩, hTall⟩, hk_lt⟩, hk_notT⟩, hcase⟩
  set r := (K - 1) / 2
  set m := 2 * r
  have hr2 : 2 ≤ r := by omega
  have hr_eq : halfLoad K = r := by rw [halfLoad_def]
  have hmK : m ≤ K := by
    have h2 : 2 * halfLoad K ≤ K := two_mul_halfLoad_le K
    omega
  have hkK : k < K := hk_lt.trans_le hmK
  refine ⟨hkK, ?_⟩
  have hT_all_K : T.all (· < K) = true := by
    rw [List.all_eq_true]
    intro x hx
    have hxm := (List.all_eq_true.mp hTall) x hx
    simp only [decide_eq_true_eq] at hxm ⊢
    exact Nat.lt_of_lt_of_le hxm hmK
  have hT_card : (finsetOfList K T).card = halfLoad K := by
    have hlen_sn := sortedNodes_finsetOfList_val hTsort hT_all_K
    have hcard := congrArg List.length hlen_sn
    rw [List.length_map, length_sortedNodes] at hcard
    rw [hr_eq]
    exact hcard.trans hTlen
  have hT_active : ∀ x ∈ finsetOfList K T, x.1 < 2 * halfLoad K := by
    intro x hx
    rw [mem_finsetOfList_iff] at hx
    have hxm := (List.all_eq_true.mp hTall) x.1 hx
    simp only [decide_eq_true_eq] at hxm
    rwa [hr_eq]
  have hk_not_fin : (⟨k, hkK⟩ : Fin K) ∉ finsetOfList K T := by
    intro hmem
    rw [mem_finsetOfList_iff] at hmem
    have hdec : decide (k ∈ T) = true := decide_eq_true hmem
    rw [hdec] at hk_notT
    cases hk_notT
  have hk_lt_hl : k < 2 * halfLoad K := by rwa [hr_eq]
  rcases hcase with hpreds | ⟨hKodd, hidx_notT, hpreds⟩
  · refine mem_precodingPairs_canon_of_pred K (by omega) hk_lt_hl hT_card hk_not_fin hT_active ?_
    intro d hd
    rw [Finset.mem_Icc] at hd
    rw [hasPreds_def, List.all_eq_true] at hpreds
    have hmem := hpreds (d - 1) (by rw [List.mem_range]; omega)
    simp only [List.contains_eq_mem, decide_eq_true_eq] at hmem
    rw [show d - 1 + 1 = d by omega] at hmem
    have heq_mod : (k + 2 * halfLoad K - d) % (2 * halfLoad K) = (k + m - d) % m := by
      simp [m, hr_eq]
    rw [mem_finsetOfList_iff]
    dsimp only
    rwa [heq_mod]
  · have hoddK : Odd K := Nat.odd_iff.mpr hKodd
    have hidx_not_fin : (⟨(k + 2 * halfLoad K - 1) % (2 * halfLoad K),
        (Nat.mod_lt _ (by omega)).trans_le (two_mul_halfLoad_le K)⟩ : Fin K) ∉
          finsetOfList K T := by
      intro hmem
      rw [mem_finsetOfList_iff] at hmem
      have heq_idx : (k + 2 * halfLoad K - 1) % (2 * halfLoad K) = (k + m - 1) % m := by
        simp [m, hr_eq]
      dsimp only at hmem
      rw [heq_idx] at hmem
      have hdec : decide ((k + m - 1) % m ∈ T) = true := decide_eq_true hmem
      rw [hdec] at hidx_notT
      cases hidx_notT
    refine mem_precodingPairs_canon_of_odd_succ K (by omega) hoddK hk_lt_hl hT_card hk_not_fin
      hT_active hidx_not_fin ?_
    intro d hd
    rw [Finset.mem_Icc] at hd
    rw [hasPreds_def, List.all_eq_true] at hpreds
    have hmem := hpreds (d - 1) (by rw [List.mem_range]; omega)
    simp only [List.contains_eq_mem, decide_eq_true_eq] at hmem
    rw [show d - 1 + 1 = d by omega] at hmem
    have heq_mod : ((k + 2 * halfLoad K - 1) % (2 * halfLoad K) + 2 * halfLoad K - d) %
        (2 * halfLoad K) = ((k + m - 1) % m + m - d) % m := by
      simp [m, hr_eq]
    rw [mem_finsetOfList_iff]
    dsimp only
    rwa [heq_mod]

lemma isCanonPair_inj {K : ℕ} {p₁ p₂ : ℕ × List ℕ}
    (h1 : isCanonPair K p₁ = true) (h2 : isCanonPair K p₂ = true)
    (hk : p₁.1 = p₂.1) (hT : finsetOfList K p₁.2 = finsetOfList K p₂.2) : p₁ = p₂ := by
  rw [isCanonPair_def] at h1 h2
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h1 h2
  have hs1 := listSorted_lt_pairwise h1.1.1.1.1.2
  have hs2 := listSorted_lt_pairwise h2.1.1.1.1.2
  have hmK : 2 * ((K - 1) / 2) ≤ K := by rw [← halfLoad_def]; exact two_mul_halfLoad_le K
  have hT_eq : p₁.2 = p₂.2 := by
    refine list_eq_of_pairwise_lt_nat hs1 hs2 fun x ↦ ?_
    have hall1 : ∀ y ∈ p₁.2, y < K := by
      intro y hy
      have := (List.all_eq_true.mp h1.1.1.1.2) y hy
      simp only [decide_eq_true_eq] at this
      exact this.trans_le hmK
    have hall2 : ∀ y ∈ p₂.2, y < K := by
      intro y hy
      have := (List.all_eq_true.mp h2.1.1.1.2) y hy
      simp only [decide_eq_true_eq] at this
      exact this.trans_le hmK
    constructor
    · intro hx
      have hmem1 : (⟨x, hall1 x hx⟩ : Fin K) ∈ finsetOfList K p₁.2 :=
        mem_finsetOfList_iff.mpr hx
      rw [hT] at hmem1
      exact mem_finsetOfList_iff.mp hmem1
    · intro hx
      have hmem2 : (⟨x, hall2 x hx⟩ : Fin K) ∈ finsetOfList K p₂.2 :=
        mem_finsetOfList_iff.mpr hx
      rw [← hT] at hmem2
      exact mem_finsetOfList_iff.mp hmem2
  exact Prod.ext hk hT_eq

/-! ### 2. Determinant Partial Derivatives and $\mathbb{F}_{241}$ Minor Inverses -/

private lemma pderiv_finset_prod {R σ ι : Type*} [CommRing R] [DecidableEq ι]
    (v : σ → R) (w : σ) (s : Finset ι) (g : ι → MvPolynomial σ R) :
    MvPolynomial.eval v (MvPolynomial.pderiv w (∏ i ∈ s, g i)) =
      ∑ i ∈ s, MvPolynomial.eval v (MvPolynomial.pderiv w (g i)) *
        ∏ j ∈ s.erase i, MvPolynomial.eval v (g j) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, MvPolynomial.pderiv_mul, map_add, map_mul, map_mul, ih,
      Finset.sum_insert hi, Finset.erase_insert hi, Finset.mul_sum]
    congr 1
    · rw [map_prod]
    · refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hki : k ≠ i := fun heq ↦ hi (heq ▸ hk)
      rw [Finset.erase_insert_of_ne hki.symm, Finset.prod_insert (by simp [hi])]
      ring

private lemma eval_pderiv_det_of_X {R σ : Type*} [CommRing R] [DecidableEq σ] {n : ℕ}
    (f : Fin n → Fin n → σ) (v : σ → R) (w : σ) :
    MvPolynomial.eval v (MvPolynomial.pderiv w
      (Matrix.det (Matrix.of fun a c ↦ MvPolynomial.X (f a c)))) =
      ∑ a : Fin n, ∑ c : Fin n,
        if f a c = w then (Matrix.of fun r s ↦ v (f r s)).adjugate c a else 0 := by
  rw [Matrix.det_apply']
  have hmap_sum : ∀ (τ : Equiv.Perm (Fin n)),
      MvPolynomial.eval v (MvPolynomial.pderiv w
        (((Equiv.Perm.sign τ : ℤ) : MvPolynomial σ R) *
          ∏ j : Fin n, MvPolynomial.X (f (τ j) j))) =
      ((Equiv.Perm.sign τ : ℤ) : R) *
        ∑ j : Fin n, (if f (τ j) j = w then (1 : R) else 0) *
          ∏ k ∈ Finset.univ.erase j, v (f (τ k) k) := by
    intro τ
    rw [MvPolynomial.pderiv_mul, ← map_intCast (MvPolynomial.C : R →+* _), MvPolynomial.pderiv_C,
      zero_mul, zero_add, map_mul, MvPolynomial.eval_C, pderiv_finset_prod]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [MvPolynomial.pderiv_X, Pi.single_apply]
  have hpderiv_eval :
      MvPolynomial.eval v (MvPolynomial.pderiv w
        (∑ τ : Equiv.Perm (Fin n),
          ((Equiv.Perm.sign τ : ℤ) : MvPolynomial σ R) *
            ∏ j : Fin n, (Matrix.of fun a c ↦ MvPolynomial.X (f a c)) (τ j) j)) =
      ∑ τ : Equiv.Perm (Fin n),
        MvPolynomial.eval v (MvPolynomial.pderiv w
          (((Equiv.Perm.sign τ : ℤ) : MvPolynomial σ R) *
            ∏ j : Fin n, MvPolynomial.X (f (τ j) j))) := by
    rw [map_sum (MvPolynomial.pderiv w), map_sum (MvPolynomial.eval v)]
    rfl
  rw [hpderiv_eval]
  simp_rw [hmap_sum, Finset.mul_sum]
  have hrhs : ∀ a c : Fin n,
      (if f a c = w then (Matrix.of fun r s ↦ v (f r s)).adjugate c a else 0) =
      ∑ τ : Equiv.Perm (Fin n), ((Equiv.Perm.sign τ : ℤ) : R) *
        ((if f a c = w then (1 : R) else 0) *
          if τ c = a then ∏ k ∈ Finset.univ.erase c, v (f (τ k) k) else 0) := by
    intro a c
    split_ifs with hfw
    · rw [Matrix.adjugate_apply, Matrix.det_apply']
      refine Finset.sum_congr rfl fun τ _ ↦ ?_
      congr 1
      by_cases hτ : τ c = a
      · simp only [hτ, ↓reduceIte, one_mul]
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ c)]
        have hc : (Matrix.updateRow (Matrix.of fun r s ↦ v (f r s)) a (Pi.single c 1)) (τ c) c =
            1 := by
          rw [hτ, Matrix.updateRow_self, Pi.single_eq_same]
        rw [hc, one_mul]
        refine Finset.prod_congr rfl fun k hk ↦ ?_
        have hkc : k ≠ c := (Finset.mem_erase.mp hk).1
        have hτk : τ k ≠ a := fun heq ↦ hkc (τ.injective (heq.trans hτ.symm))
        simp [Matrix.updateRow_ne hτk]
      · simp only [hτ, ↓reduceIte, mul_zero]
        have hzero : ∏ i : Fin n,
            (Matrix.updateRow (Matrix.of fun r s ↦ v (f r s)) a (Pi.single c 1)) (τ i) i = 0 := by
          refine Finset.prod_eq_zero (Finset.mem_univ (τ.symm a)) ?_
          have hne : τ.symm a ≠ c := fun heq ↦ hτ (heq ▸ Equiv.apply_symm_apply τ a)
          simp [Matrix.updateRow_self, hne]
        exact hzero
    · simp
  simp_rw [hrhs]
  calc
    ∑ τ : Equiv.Perm (Fin n), ∑ j : Fin n, ((Equiv.Perm.sign τ : ℤ) : R) *
        ((if f (τ j) j = w then 1 else 0) * ∏ k ∈ Finset.univ.erase j, v (f (τ k) k))
        = ∑ τ : Equiv.Perm (Fin n), ∑ a : Fin n, ∑ c : Fin n, ((Equiv.Perm.sign τ : ℤ) : R) *
            ((if f a c = w then 1 else 0) *
              if τ c = a then ∏ k ∈ Finset.univ.erase c, v (f (τ k) k) else 0) := by
          refine Finset.sum_congr rfl fun τ _ ↦ ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun c _ ↦ ?_
          rw [Finset.sum_eq_single (τ c) (fun a _ ha ↦ by simp [Ne.symm ha])
            (fun h ↦ False.elim (h (Finset.mem_univ _)))]
          simp
    _ = ∑ a : Fin n, ∑ τ : Equiv.Perm (Fin n), ∑ c : Fin n, _ := Finset.sum_comm
    _ = ∑ a : Fin n, ∑ c : Fin n, ∑ τ : Equiv.Perm (Fin n), _ := by
          refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_comm

lemma effectiveChannelMinorMatrix_def (R : Type*) [CommRing R] {K : ℕ}
    {L : Finset (Fin K)} (b : PrecodingPairIdx K L) (p' : Fin K) :
    effectiveChannelMinorMatrix R b p' =
      if h : (sortedNodes (zfNodeSet K L b.1.1 b.1.2)).length + 1 =
          (sortedNodes b.1.2).length ∧ p' ∉ b.1.2 then
        (Matrix.of (Fin.lastCases
          (fun c : Fin ((sortedNodes (zfNodeSet K L b.1.1 b.1.2)).length + 1) ↦
            have hc_lt : c.1 < (sortedNodes b.1.2).length := h.1 ▸ c.2
            have hc : (sortedNodes b.1.2)[c.1] ∈ b.1.2 :=
              mem_sortedNodes_iff.mp (List.getElem_mem hc_lt)
            have hne : p' ≠ (sortedNodes b.1.2)[c.1] := fun heq ↦ h.2 (heq ▸ hc)
            X (Sum.inr ⟨(p', (sortedNodes b.1.2)[c.1]), hne⟩))
          (fun (a : Fin (sortedNodes (zfNodeSet K L b.1.1 b.1.2)).length)
              (c : Fin ((sortedNodes (zfNodeSet K L b.1.1 b.1.2)).length + 1)) ↦
            have hc_lt : c.1 < (sortedNodes b.1.2).length := h.1 ▸ c.2
            have ha :
                (sortedNodes (zfNodeSet K L b.1.1 b.1.2))[a.1] ∈ zfNodeSet K L b.1.1 b.1.2 :=
              mem_sortedNodes_iff.mp (List.getElem_mem a.2)
            have hc : (sortedNodes b.1.2)[c.1] ∈ b.1.2 :=
              mem_sortedNodes_iff.mp (List.getElem_mem hc_lt)
            have hne : (sortedNodes (zfNodeSet K L b.1.1 b.1.2))[a.1] ≠
                (sortedNodes b.1.2)[c.1] :=
              fun heq ↦ (mem_zfNodeSet_iff.mp ha).1 (heq ▸ hc)
            X (Sum.inr ⟨((sortedNodes (zfNodeSet K L b.1.1 b.1.2))[a.1],
              (sortedNodes b.1.2)[c.1]), hne⟩))) :
          Matrix (Fin ((sortedNodes (zfNodeSet K L b.1.1 b.1.2)).length + 1))
            (Fin ((sortedNodes (zfNodeSet K L b.1.1 b.1.2)).length + 1))
            (MvPolynomial (SchemeVar K L) R))
      else 0 := by
  rfl

lemma zmod241_natCast_mod (n : ℕ) : ((n % 241 : ℕ) : ZMod 241) = (n : ZMod 241) := by
  conv_rhs => rw [← Nat.div_add_mod n 241]
  rw [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, zero_add]

lemma zmod241_natCast_sub {b1 b0 : ℕ} (hb0 : b0 < 241) :
    (((b1 + 241 - b0) % 241 : ℕ) : ZMod 241) = (b1 : ZMod 241) - (b0 : ZMod 241) := by
  rw [zmod241_natCast_mod]
  refine eq_sub_of_add_eq ?_
  rw [← Nat.cast_add, show b1 + 241 - b0 + b0 = b1 + 241 by omega, Nat.cast_add,
    ZMod.natCast_self, add_zero]

private lemma packMRow_eq_sum (H : BTree (BTree ℕ)) (a : ℕ) : ∀ (T : List ℕ),
    packMRow H a T = ∑ c ∈ Finset.range T.length,
      (match T[c]? with | some t => getH H a t | none => 0) * 2 ^ (24 * c) := by
  intro T
  induction T with
  | nil => rw [packMRow_def]; simp
  | cons t ts ih =>
    rw [packMRow_def]
    dsimp only
    rw [Nat.shiftLeft_eq, List.length_cons, Finset.sum_range_succ', ih, Finset.sum_mul, add_comm]
    refine congrArg₂ (· + ·) ?_ (by simp)
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    have hexp : 24 * c + 24 = 24 * (c + 1) := by ring
    calc
      (match ts[c]? with | some x => getH H a x | none => 0) * 2 ^ (24 * c) * 2 ^ 24
          = (match ts[c]? with | some x => getH H a x | none => 0) *
              (2 ^ (24 * c) * 2 ^ 24) := mul_assoc _ _ _
      _ = (match ts[c]? with | some x => getH H a x | none => 0) * 2 ^ (24 * (c + 1)) := by
            rw [← pow_add, hexp]
      _ = (match (t :: ts)[c + 1]? with | some x => getH H a x | none => 0) *
            2 ^ (24 * (c + 1)) := by
            simp

private lemma packBListRow_eq_sum (r m : ℕ) : ∀ (j0 : ℕ) (row : List ℕ),
    packBListRow r m j0 row = ∑ j ∈ Finset.range row.length,
      (match row[j]? with | some b => b | none => 0) *
        2 ^ (24 * (2 * r * (j0 + j) + (r - 1 - m))) := by
  intro j0 row
  induction row generalizing j0 with
  | nil => rw [packBListRow_def]; simp
  | cons b bs ih =>
    rw [packBListRow_def]
    dsimp only
    rw [Nat.shiftLeft_eq, List.length_cons, Finset.sum_range_succ', ih (j0 + 1), add_comm]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [List.getElem?_cons_succ, show j0 + 1 + j = j0 + (j + 1) by ring]

private lemma packBList_eq_sum (r : ℕ) : ∀ (m0 : ℕ) (B : List (List ℕ)),
    m0 + B.length ≤ r →
    (∀ row ∈ B, row.length = r) →
    packBList r m0 B = ∑ m ∈ Finset.range B.length, ∑ j ∈ Finset.range r,
      (match B[m]? with
        | some row => match row[j]? with | some x => x | none => 0
        | none => 0) * 2 ^ (24 * (2 * r * j + (r - 1 - (m0 + m)))) := by
  intro m0 B hm0 hrows
  induction B generalizing m0 with
  | nil => rw [packBList_def]; simp
  | cons row rest ih =>
    have hrow_len : row.length = r := hrows row (by simp)
    rw [packBList_def]
    dsimp only
    rw [List.length_cons, Finset.sum_range_succ']
    rw [ih (m0 + 1) (by simp at hm0; omega) (fun r' hr' ↦ hrows r' (by simp [hr']))]
    rw [packBListRow_eq_sum, hrow_len, add_comm]
    congr 1
    · refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      simp [Nat.add_assoc, add_comm 1 m]
    · simp

private lemma checkProdRowFast_extract : ∀ (remJ r i j0 prod : ℕ),
    checkProdRowFast r i j0 remJ prod = true →
    ∀ q < remJ,
      (((prod / 2 ^ (24 * 2 * r * q)) % 2 ^ 24) % 241) = if i = j0 + q then 1 else 0
  | 0, _, _, _, _, _, _, hq => by cases hq
  | remJ + 1, r, i, j0, prod, hchk, q, hq => by
    rw [checkProdRowFast_def, Bool.and_eq_true, beq_iff_eq] at hchk
    rcases hchk with ⟨hcur, hrest⟩
    cases q with
    | zero =>
      simpa [show (16777216 : ℕ) = 2 ^ 24 by norm_num] using hcur
    | succ q' =>
      have ih := checkProdRowFast_extract remJ r i (j0 + 1) (prod >>> (24 * 2 * r)) hrest q'
        (by omega)
      rw [Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul, ← pow_add,
        show 24 * 2 * r + 24 * 2 * r * q' = 24 * 2 * r * (q' + 1) by ring] at ih
      simpa [add_assoc, add_comm 1 q'] using ih

private lemma checkMRowsFast_extract (H : BTree (BTree ℕ)) (T : List ℕ) (r Bp : ℕ) :
    ∀ (i0 : ℕ) (rn : List ℕ),
    checkMRowsFast H T r Bp i0 rn = true →
    ∀ a (ha : a < rn.length) (j : ℕ), j < r →
      ((((packMRow H (rn[a]'ha) T * Bp) / 2 ^ (24 * (r - 1 + 2 * r * j))) % 2 ^ 24) % 241) =
        if i0 + a = j then 1 else 0
  | _, [], _, _, ha, _, _ => by cases ha
  | i0, a :: rest, hchk, idx, hidx, j, hj => by
    rw [checkMRowsFast_def, Bool.and_eq_true] at hchk
    rcases hchk with ⟨hcur, hrest⟩
    cases idx with
    | zero =>
      have hprod := checkProdRowFast_extract r r i0 0
        ((packMRow H a T * Bp) >>> (24 * (r - 1))) hcur j hj
      rw [Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul, ← pow_add,
        show 24 * (r - 1) + 24 * 2 * r * j = 24 * (r - 1 + 2 * r * j) by ring] at hprod
      simpa using hprod
    | succ idx' =>
      have ih := checkMRowsFast_extract H T r Bp (i0 + 1) rest hrest idx'
        (by simpa using hidx) j hj
      simpa [add_assoc, add_comm 1 idx'] using ih

private lemma computeAndCheckB_spec {K r : ℕ} (hr : 1 ≤ r) (hr7 : r ≤ 7)
    (H : BTree (BTree ℕ)) (hHwf : H.wf = true) (hHsz : H.size = K)
    (hHall : H.all (fun row ↦ row.wf && row.size == K && row.all (· < 241)) = true)
    (rn T : List ℕ) (hrn_len : rn.length = r) (hT_len : T.length = r)
    (hrn_K : ∀ x ∈ rn, x < K) (hT_K : ∀ x ∈ T, x < K)
    {B : List (List ℕ)} (hB : computeAndCheckB H rn T r = some B) :
    isValidB r B = true ∧
      ∀ (hBlen : B.length = r) (hBrows : ∀ row ∈ B, row.length = r) (i j : Fin r),
        ∑ c : Fin r, (getH H (rn[i.1]'(hrn_len ▸ i.2)) (T[c.1]'(hT_len ▸ c.2)) : ZMod 241) *
          (((B[c.1]'(hBlen ▸ c.2))[j.1]'(by
            rw [hBrows _ (List.getElem_mem (hBlen ▸ c.2))]
            exact j.2) : ℕ) : ZMod 241) =
          if i = j then 1 else 0 := by
  rw [computeAndCheckB_def] at hB
  dsimp only at hB
  cases hinv : invMatList (rn.map fun a ↦ T.map fun c ↦ getH H a c) with
  | none => simp [hinv] at hB
  | some B' =>
    simp only [hinv] at hB
    split_ifs at hB with hv hc
    injection hB with hBeq
    rcases hBeq with rfl
    refine ⟨hv, fun _ _ i j ↦ ?_⟩
    rw [isValidB_def, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hv
    obtain ⟨hBlen, hBrows⟩ := hv
    have hgetH_lt : ∀ a < K, ∀ c < K, getH H a c < 241 := by
      intro a ha c hc
      rw [getH_def]
      have hrow_all := bTree_all_get _ (.leaf 0) H hHwf hHall a (hHsz ▸ ha)
      simp only [Bool.and_eq_true, beq_iff_eq] at hrow_all
      have hcol_all := bTree_all_get _ 0 (H.get (.leaf 0) a) hrow_all.1.1 hrow_all.2 c
        (hrow_all.1.2 ▸ hc)
      simpa using hcol_all
    let aFn : ℕ → ℕ := fun c ↦
      if hc' : c < r then getH H (rn[i.1]'(hrn_len ▸ i.2)) (T[c]'(hT_len ▸ hc')) else 0
    let bCoeff : ℕ → ℕ := fun s ↦
      if hs : s < 2 * r * r then
        let j' := s / (2 * r)
        let rem := s % (2 * r)
        if hrem : rem < r then
          let m := r - 1 - rem
          (B'[m]'(hBlen ▸ (by omega : m < r)))[j']'(by
            have hrow := hBrows _ (List.getElem_mem (hBlen ▸ (by omega : m < r)))
            simp only [Bool.and_eq_true, beq_iff_eq] at hrow
            have hj_lt : j' < r := by
              rw [Nat.div_lt_iff_lt_mul (by omega)]; simpa [mul_comm] using hs
            exact hrow.1 ▸ hj_lt)
        else 0
      else 0
    have haFn_lt : ∀ c < r, aFn c < 241 := by
      intro c hc'
      dsimp [aFn]
      simp only [hc', ↓reduceDIte]
      exact hgetH_lt _ (hrn_K _ (List.getElem_mem _)) _ (hT_K _ (List.getElem_mem _))
    have hbCoeff_lt : ∀ s, bCoeff s < 241 := by
      intro s
      dsimp [bCoeff]
      split_ifs with hs hrem
      · have hm_lt : r - 1 - s % (2 * r) < B'.length := hBlen ▸ (by omega)
        have hrow := hBrows _ (List.getElem_mem hm_lt)
        simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hrow
        have hj_r : s / (2 * r) < r := by
          rw [Nat.div_lt_iff_lt_mul (by omega)]; simpa [mul_comm] using hs
        have hj_len : B'[r - 1 - s % (2 * r)].length = r := hrow.1
        have hj_lt : s / (2 * r) < B'[r - 1 - s % (2 * r)].length := by rw [hj_len]; exact hj_r
        have hmem := hrow.2 (B'[r - 1 - s % (2 * r)][s / (2 * r)]'hj_lt) (List.getElem_mem hj_lt)
        simpa using hmem
      · norm_num
      · norm_num
    have hpackM : packMRow H (rn[i.1]'(hrn_len ▸ i.2)) T =
        ∑ c ∈ Finset.range r, aFn c * 2 ^ (24 * c) := by
      rw [packMRow_eq_sum]
      refine Finset.sum_congr (by rw [hT_len]) fun c hc' ↦ ?_
      rw [Finset.mem_range] at hc'
      have hc_r : c < r := by omega
      have hc_len : c < T.length := hT_len ▸ hc_r
      simp [aFn, hc_r, List.getElem?_eq_getElem hc_len]
    have hpackB : packBList r 0 B' = ∑ s ∈ Finset.range (2 * r * r), bCoeff s * 2 ^ (24 * s) := by
      rw [packBList_eq_sum r 0 B' (by omega) (fun row hr' ↦ by
        have := hBrows row hr'
        simp only [Bool.and_eq_true, beq_iff_eq] at this
        exact this.1)]
      have hB_match : ∀ m (hm : m < B'.length) j' (hj' : j' < r),
          (match B'[m]? with
            | some row => match row[j']? with | some x => x | none => 0
            | none => 0) =
            B'[m][j']'(by
              have hrow := hBrows _ (List.getElem_mem hm)
              simp only [Bool.and_eq_true, beq_iff_eq] at hrow
              omega) := by
        intro m hm j' hj'
        have hrow := hBrows _ (List.getElem_mem hm)
        simp only [Bool.and_eq_true, beq_iff_eq] at hrow
        have hj_len : j' < B'[m].length := hrow.1 ▸ hj'
        simp [hm, hj_len]
      calc
        ∑ m ∈ Finset.range B'.length, ∑ j' ∈ Finset.range r,
            (match B'[m]? with
              | some row => match row[j']? with | some x => x | none => 0
              | none => 0) * 2 ^ (24 * (2 * r * j' + (r - 1 - (0 + m))))
            = ∑ j' ∈ Finset.range r, ∑ m ∈ Finset.range r,
                (if hm : m < r then
                  if hj' : j' < r then
                    (B'[m]'(hBlen ▸ hm))[j']'(by
                      have hrow := hBrows _ (List.getElem_mem (hBlen ▸ hm))
                      simp only [Bool.and_eq_true, beq_iff_eq] at hrow
                      rw [hrow.1]; exact hj')
                  else 0
                else 0) * 2 ^ (24 * (2 * r * j' + (r - 1 - m))) := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun j' hj' ↦ ?_
              rw [Finset.mem_range] at hj'
              refine Finset.sum_congr (by rw [hBlen]) fun m hm ↦ ?_
              rw [Finset.mem_range] at hm
              have hm' : m < B'.length := hBlen ▸ hm
              rw [zero_add, hB_match m hm' j' hj']
              have hm_r : m < r := hm
              simp [hm_r, hj']
        _ = ∑ s ∈ Finset.range (2 * r * r), bCoeff s * 2 ^ (24 * s) := by
          have hsplit : 2 * r * r = r * (2 * r) := mul_comm _ _
          rw [hsplit]
          have hdiv_sum : ∀ n, ∑ s ∈ Finset.range (n * (2 * r)), bCoeff s * 2 ^ (24 * s) =
              ∑ j' ∈ Finset.range n, ∑ rem ∈ Finset.range (2 * r),
                bCoeff (j' * (2 * r) + rem) * 2 ^ (24 * (j' * (2 * r) + rem)) := by
            intro n
            induction n with
            | zero => simp
            | succ n' ihn =>
              rw [Nat.succ_mul, Finset.sum_range_add, ihn, Finset.sum_range_succ]
          rw [hdiv_sum r]
          refine Finset.sum_congr rfl fun j' hj' ↦ ?_
          rw [Finset.mem_range] at hj'
          have hhalf : 2 * r = r + r := two_mul r
          conv_rhs =>
            rw [hhalf]
            arg 2
            ext rem
            rw [← hhalf]
          rw [Finset.sum_range_add]
          have htail : ∑ rem ∈ Finset.range r,
              bCoeff (j' * (2 * r) + (r + rem)) * 2 ^ (24 * (j' * (2 * r) + (r + rem))) = 0 := by
            refine Finset.sum_eq_zero fun rem hrem ↦ ?_
            rw [Finset.mem_range] at hrem
            have hrem_mod : (j' * (2 * r) + (r + rem)) % (2 * r) = r + rem := by
              rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
            simp [bCoeff, show ¬ r + rem < r by omega, hrem_mod]
          rw [htail, add_zero]
          have hflip : ∑ rem ∈ Finset.range r,
              bCoeff (j' * (2 * r) + rem) * 2 ^ (24 * (j' * (2 * r) + rem)) =
              ∑ m ∈ Finset.range r,
                (if hm : m < r then
                  if hj'' : j' < r then
                    (B'[m]'(hBlen ▸ hm))[j']'(by
                      have hrow := hBrows _ (List.getElem_mem (hBlen ▸ hm))
                      simp only [Bool.and_eq_true, beq_iff_eq] at hrow
                      rw [hrow.1]; exact hj'')
                  else 0
                else 0) * 2 ^ (24 * (2 * r * j' + (r - 1 - m))) := by
            refine Finset.sum_bij (fun rem _ ↦ r - 1 - rem) ?_ ?_ ?_ ?_
            · intro rem hrem; rw [Finset.mem_range] at hrem ⊢; omega
            · intro a₁ ha₁ a₂ ha₂ heq
              rw [Finset.mem_range] at ha₁ ha₂; omega
            · intro m hm; rw [Finset.mem_range] at hm
              refine ⟨r - 1 - m, Finset.mem_range.mpr (by omega), by omega⟩
            · intro rem hrem
              rw [Finset.mem_range] at hrem
              have hs_lt : j' * (2 * r) + rem < 2 * r * r := by
                have : (j' + 1) * (2 * r) ≤ r * (2 * r) := Nat.mul_le_mul_right _ hj'
                nlinarith
              have hdiv_eq : (j' * (2 * r) + rem) / (2 * r) = j' := by
                rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega),
                  Nat.div_eq_of_lt (by omega), zero_add]
              have hmod_eq : (j' * (2 * r) + rem) % (2 * r) = rem := by
                rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
              rw [mul_comm (2 * r) j']
              simp only [bCoeff, hs_lt, ↓reduceDIte, hdiv_eq, hmod_eq, hrem,
                show r - 1 - rem < r by omega, hj', show r - 1 - (r - 1 - rem) = rem by omega]
          exact hflip.symm
    have hD_lt : ∀ s < r + 2 * r * r,
        (∑ c ∈ Finset.range r, ∑ s' ∈ Finset.range (2 * r * r),
          if c + s' = s then aFn c * bCoeff s' else 0) < 2 ^ 24 := by
      intro s _
      have hterm : ∀ c ∈ Finset.range r,
          (∑ s' ∈ Finset.range (2 * r * r), if c + s' = s then aFn c * bCoeff s' else 0) <
            241 * 241 := by
        intro c hc'
        rw [Finset.mem_range] at hc'
        by_cases hcs : c ≤ s ∧ s - c < 2 * r * r
        · rw [Finset.sum_eq_single (s - c) (fun s' _ hne ↦ by simp [show c + s' ≠ s by omega])
            (fun hnot ↦ False.elim (hnot (Finset.mem_range.mpr hcs.2)))]
          simp only [show c + (s - c) = s by omega, ↓reduceIte]
          have h1 := haFn_lt c hc'
          have h2 := hbCoeff_lt (s - c)
          nlinarith
        · have h0 : (∑ s' ∈ Finset.range (2 * r * r),
              if c + s' = s then aFn c * bCoeff s' else 0) = 0 :=
            Finset.sum_eq_zero fun s' hs' ↦ by
              rw [Finset.mem_range] at hs'
              simp [show c + s' ≠ s by omega]
          rw [h0]; norm_num
      have hsum_le : (∑ c ∈ Finset.range r, ∑ s' ∈ Finset.range (2 * r * r),
          if c + s' = s then aFn c * bCoeff s' else 0) ≤ r * (241 * 241) := by
        calc
          ∑ c ∈ Finset.range r, _ ≤ ∑ _c ∈ Finset.range r, (241 * 241) :=
            Finset.sum_le_sum fun c hc' ↦ (hterm c hc').le
          _ = r * (241 * 241) := by simp
      calc
        _ ≤ r * (241 * 241) := hsum_le
        _ ≤ 7 * (241 * 241) := Nat.mul_le_mul_right _ hr7
        _ < 2 ^ 24 := by norm_num
    have hs0_lt : r - 1 + 2 * r * j.1 < r + 2 * r * r := by
      have hmul : 2 * r * j.1 + 2 * r ≤ 2 * r * r := by
        have : j.1 + 1 ≤ r := j.2
        nlinarith
      omega
    have hcauchy := cauchy_limb24_extract r (2 * r * r) (r - 1 + 2 * r * j.1) aFn bCoeff hD_lt
    rw [← hpackM, ← hpackB] at hcauchy
    simp only [hs0_lt, ↓reduceIte] at hcauchy
    have hchk := checkMRowsFast_extract H T r (packBList r 0 B') 0 rn hc i.1 (hrn_len ▸ i.2) j.1 j.2
    rw [zero_add, hcauchy] at hchk
    have hD_eq : (∑ c ∈ Finset.range r, ∑ s' ∈ Finset.range (2 * r * r),
        if c + s' = r - 1 + 2 * r * j.1 then aFn c * bCoeff s' else 0) =
        ∑ c ∈ Finset.range r, aFn c * (if hc' : c < r then
          (B'[c]'(hBlen ▸ hc'))[j.1]'(by
            have hm' : c < B'.length := hBlen ▸ hc'
            have hrow := hBrows _ (List.getElem_mem hm')
            simp only [Bool.and_eq_true, beq_iff_eq] at hrow
            rw [hrow.1]; exact j.2)
          else 0) := by
      refine Finset.sum_congr rfl fun c hc' ↦ ?_
      rw [Finset.mem_range] at hc'
      set s_target := 2 * r * j.1 + (r - 1 - c)
      have hs_lt : s_target < 2 * r * r := by
        have hmul : 2 * r * (j.1 + 1) ≤ 2 * r * r := Nat.mul_le_mul_left _ j.2
        have hstep : 2 * r * (j.1 + 1) = 2 * r * j.1 + 2 * r := by ring
        dsimp [s_target]
        omega
      rw [Finset.sum_eq_single s_target]
      · simp only [show c + s_target = r - 1 + 2 * r * j.1 by omega, ↓reduceIte]
        have hdiv_t : s_target / (2 * r) = j.1 := by
          dsimp [s_target]
          rw [Nat.add_comm, mul_comm (2 * r) j.1, Nat.add_mul_div_right _ _ (by omega),
            Nat.div_eq_of_lt (by omega), zero_add]
        have hmod_t : s_target % (2 * r) = r - 1 - c := by
          dsimp [s_target]
          rw [Nat.add_comm, mul_comm (2 * r) j.1, Nat.add_mul_mod_self_right,
            Nat.mod_eq_of_lt (by omega)]
        simp only [bCoeff, hs_lt, ↓reduceDIte, hdiv_t, hmod_t, show r - 1 - c < r by omega,
          show r - 1 - (r - 1 - c) = c by omega, hc']
      · intro s' _ hne; simp [show c + s' ≠ r - 1 + 2 * r * j.1 by omega]
      · intro hnot; exact False.elim (hnot (Finset.mem_range.mpr hs_lt))
    rw [hD_eq] at hchk
    have hcast : ((∑ c ∈ Finset.range r,
        aFn c * (if hc' : c < r then
          (B'[c]'(hBlen ▸ hc'))[j.1]'(by
            have hm' : c < B'.length := hBlen ▸ hc'
            have hrow := hBrows _ (List.getElem_mem hm')
            simp only [Bool.and_eq_true, beq_iff_eq] at hrow
            rw [hrow.1]; exact j.2)
          else 0) : ℕ) : ZMod 241) = if i = j then 1 else 0 := by
      rw [← zmod241_natCast_mod, hchk]
      by_cases heq : i = j
      · simp [heq]
      · have hval : i.1 ≠ j.1 := fun h ↦ heq (Fin.ext h)
        simp [heq, hval]
    have hfin : ∑ c : Fin r, (aFn c.1 : ZMod 241) *
        ((if hc' : c.1 < r then
          (B'[c.1]'(hBlen ▸ hc'))[j.1]'(by
            have hm' : c.1 < B'.length := hBlen ▸ hc'
            have hrow := hBrows _ (List.getElem_mem hm')
            simp only [Bool.and_eq_true, beq_iff_eq] at hrow
            rw [hrow.1]; exact j.2)
          else 0 : ℕ) : ZMod 241) = if i = j then 1 else 0 := by
      have hcast' : ∑ c ∈ Finset.range r, (aFn c : ZMod 241) *
          ((if hc' : c < r then
            (B'[c]'(hBlen ▸ hc'))[j.1]'(by
              have hm' : c < B'.length := hBlen ▸ hc'
              have hrow := hBrows _ (List.getElem_mem hm')
              simp only [Bool.and_eq_true, beq_iff_eq] at hrow
              rw [hrow.1]; exact j.2)
            else 0 : ℕ) : ZMod 241) = if i = j then 1 else 0 := by
        rw [← hcast, Nat.cast_sum]
        refine Finset.sum_congr rfl fun c hc' ↦ ?_
        rw [Nat.cast_mul]
      rw [← hcast']
      exact Fin.sum_univ_eq_sum_range (fun c ↦ (aFn c : ZMod 241) *
        ((if hc' : c < r then
          (B'[c]'(hBlen ▸ hc'))[j.1]'(by
            have hm' : c < B'.length := hBlen ▸ hc'
            have hrow := hBrows _ (List.getElem_mem hm')
            simp only [Bool.and_eq_true, beq_iff_eq] at hrow
            rw [hrow.1]; exact j.2)
          else 0 : ℕ) : ZMod 241)) r
    refine Eq.trans ?_ hfin
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    simp [aFn, c.2]

/-- Certified $\mathbb{F}_{241}$ evaluation point on `SchemeVar c.K (canonicalInterfSet c.K)`. -/
noncomputable def certVarFn (c : CertData) :
    SchemeVar c.K (canonicalInterfSet c.K) → ZMod 241
  | Sum.inl _ => 1
  | Sum.inr e => (getH c.HTree e.1.1.1 e.1.2.1 : ZMod 241)

/-- Integer lift of the certified evaluation point `certVarFn`. -/
noncomputable def certVarInt (c : CertData) : SchemeVar c.K (canonicalInterfSet c.K) → ℤ
  | Sum.inl _ => 1
  | Sum.inr e => (getH c.HTree e.1.1.1 e.1.2.1 : ℤ)

lemma certVarFn_inl (c : CertData) (b : PrecodingPairIdx c.K (canonicalInterfSet c.K)) :
    certVarFn c (Sum.inl b) = 1 := by rfl

lemma certVarFn_inr (c : CertData) (e : OffDiagPair c.K) :
    certVarFn c (Sum.inr e) = (getH c.HTree e.1.1.1 e.1.2.1 : ZMod 241) := by rfl

lemma certVarFn_eq_intCast (c : CertData) :
    certVarFn c = (Int.castRingHom (ZMod 241)) ∘ (certVarInt c) := by
  ext w
  rcases w with b | e <;> simp [certVarFn, certVarInt]

private lemma certCol_isSome (c : CertData) (hm : CertMetaSpec c.K c) (e : Fin c.N) :
    ∃ (u : Fin c.K) (v : Fin c.K) (_huv : u ≠ v),
      edgeIdxOf c.K c.r c.N u.1 v.1 = some e.1 := by
  have hr2 : 2 ≤ c.r := by have := hm.hK6; rw [hm.hcr]; omega
  have hmK : 2 * c.r ≤ c.K := by
    rw [hm.hcr, ← halfLoad_def]; exact two_mul_halfLoad_le c.K
  have hN_le : c.N ≤ 2 * c.r * (c.K - 1) := by
    rw [hm.hcN, ← hm.hcr]
    by_cases heven : c.K % 2 = 0
    · simp only [heven, ↓reduceIte]
      have hmul : 2 * c.r * c.r * 2 = 2 * c.r * (2 * c.r) := by ring
      have hle : 2 * c.r ≤ c.K - 1 := by
        have := hm.hK6; rw [hm.hcr]; omega
      rw [hmul]
      exact Nat.mul_le_mul_left _ hle
    · simp only [heven, ↓reduceIte, mul_one]
      have hle : c.K - 2 ≤ c.K - 1 := by omega
      exact Nat.mul_le_mul_left _ hle
  obtain ⟨huK, hv, huv, hedge⟩ := edgeIdxOf_colOfIdx hr2 hmK hN_le e.2
  have hvK : (colOfIdx c.r e.1).2 < c.K := hv.trans_le hmK
  refine ⟨⟨(colOfIdx c.r e.1).1, huK⟩, ⟨(colOfIdx c.r e.1).2, hvK⟩, ?_, hedge⟩
  intro h
  exact huv (congrArg Fin.val h)

/-- Canonical pivot column selector mapping each edge index `e` and pair `b` to a `SchemeVar`. -/
noncomputable def certSelectedCol (c : CertData) (hm : CertMetaSpec c.K c) :
    Fin c.N ⊕ PrecodingPairIdx c.K (canonicalInterfSet c.K) →
      SchemeVar c.K (canonicalInterfSet c.K)
  | Sum.inl e =>
    let u := (certCol_isSome c hm e).choose
    let v := (certCol_isSome c hm e).choose_spec.choose
    let huv := (certCol_isSome c hm e).choose_spec.choose_spec.choose
    Sum.inr ⟨(u, v), huv⟩
  | Sum.inr b => Sum.inl b

lemma certSelectedCol_inr (c : CertData) (hm : CertMetaSpec c.K c)
    (b : PrecodingPairIdx c.K (canonicalInterfSet c.K)) :
    certSelectedCol c hm (Sum.inr b) = Sum.inl b := by rfl

lemma certSelectedCol_inl_edgeIdxOf (c : CertData) (hm : CertMetaSpec c.K c) (e : Fin c.N) :
    ∃ u v huv, certSelectedCol c hm (Sum.inl e) = Sum.inr ⟨(u, v), huv⟩ ∧
      edgeIdxOf c.K c.r c.N u.1 v.1 = some e.1 := by
  refine ⟨_, _, _, rfl, (certCol_isSome c hm e).choose_spec.choose_spec.choose_spec⟩

lemma pderiv_det_minor_eq_adj_sum {K : ℕ} {L : Finset (Fin K)}
    (b : PrecodingPairIdx K L) (p' : Fin K) (hp' : p' ∉ b.1.2)
    (hcard : (sortedNodes (zfNodeSet K L b.1.1 b.1.2)).length + 1 =
      (sortedNodes b.1.2).length)
    (v : SchemeVar K L → ZMod 241) (u_e v_e : Fin K) (huv : u_e ≠ v_e) :
    let sNodes := sortedNodes (zfNodeSet K L b.1.1 b.1.2)
    let tNodes := sortedNodes b.1.2
    let M : Matrix (Fin (sNodes.length + 1)) (Fin (sNodes.length + 1)) (ZMod 241) :=
      Matrix.of (Fin.lastCases
        (fun c ↦ have hc : tNodes[c.1]'(hcard ▸ c.2) ∈ b.1.2 :=
            mem_sortedNodes_iff.mp (List.getElem_mem _)
          have hne : p' ≠ tNodes[c.1]'(hcard ▸ c.2) := fun h ↦ hp' (h ▸ hc)
          v (Sum.inr ⟨(p', tNodes[c.1]'(hcard ▸ c.2)), hne⟩))
        (fun a c ↦
          have ha : sNodes[a.1] ∈ zfNodeSet K L b.1.1 b.1.2 :=
            mem_sortedNodes_iff.mp (List.getElem_mem a.2)
          have hc : tNodes[c.1]'(hcard ▸ c.2) ∈ b.1.2 :=
            mem_sortedNodes_iff.mp (List.getElem_mem _)
          have hne : sNodes[a.1] ≠ tNodes[c.1]'(hcard ▸ c.2) :=
            fun h ↦ (mem_zfNodeSet_iff.mp ha).1 (h ▸ hc)
          v (Sum.inr ⟨(sNodes[a.1], tNodes[c.1]'(hcard ▸ c.2)), hne⟩)))
    MvPolynomial.eval v (MvPolynomial.pderiv (Sum.inr ⟨(u_e, v_e), huv⟩ : SchemeVar K L)
      (Matrix.det (effectiveChannelMinorMatrix (ZMod 241) b p'))) =
      ∑ c : Fin (sNodes.length + 1),
        ((∑ a : Fin sNodes.length,
          if sNodes[a.1] = u_e ∧ tNodes[c.1]'(hcard ▸ c.2) = v_e then
            M.adjugate c a.castSucc
          else 0) +
        (if p' = u_e ∧ tNodes[c.1]'(hcard ▸ c.2) = v_e then
          M.adjugate c (Fin.last sNodes.length)
        else 0)) := by
  intro sNodes tNodes M
  rw [effectiveChannelMinorMatrix_def]
  simp only [hcard, hp', not_false_eq_true, and_self, ↓reduceDIte]
  let f : Fin (sNodes.length + 1) → Fin (sNodes.length + 1) → SchemeVar K L :=
    Fin.lastCases
      (fun c ↦
        have hc : tNodes[c.1]'(hcard ▸ c.2) ∈ b.1.2 :=
          mem_sortedNodes_iff.mp (List.getElem_mem _)
        have hne : p' ≠ tNodes[c.1]'(hcard ▸ c.2) := fun h ↦ hp' (h ▸ hc)
        Sum.inr ⟨(p', tNodes[c.1]'(hcard ▸ c.2)), hne⟩)
      (fun a c ↦
        have ha : sNodes[a.1] ∈ zfNodeSet K L b.1.1 b.1.2 :=
          mem_sortedNodes_iff.mp (List.getElem_mem a.2)
        have hc : tNodes[c.1]'(hcard ▸ c.2) ∈ b.1.2 :=
          mem_sortedNodes_iff.mp (List.getElem_mem _)
        have hne : sNodes[a.1] ≠ tNodes[c.1]'(hcard ▸ c.2) :=
          fun h ↦ (mem_zfNodeSet_iff.mp ha).1 (h ▸ hc)
        Sum.inr ⟨(sNodes[a.1], tNodes[c.1]'(hcard ▸ c.2)), hne⟩)
  have hmat_X : Matrix.of (Fin.lastCases
      (fun c : Fin (sNodes.length + 1) ↦
        have hc_lt : c.1 < tNodes.length := hcard ▸ c.2
        have hc : tNodes[c.1] ∈ b.1.2 := mem_sortedNodes_iff.mp (List.getElem_mem hc_lt)
        have hne : p' ≠ tNodes[c.1] := fun heq ↦ hp' (heq ▸ hc)
        (X (Sum.inr ⟨(p', tNodes[c.1]), hne⟩) : MvPolynomial (SchemeVar K L) (ZMod 241)))
      (fun (a : Fin sNodes.length) (c : Fin (sNodes.length + 1)) ↦
        have hc_lt : c.1 < tNodes.length := hcard ▸ c.2
        have ha : sNodes[a.1] ∈ zfNodeSet K L b.1.1 b.1.2 :=
          mem_sortedNodes_iff.mp (List.getElem_mem a.2)
        have hc : tNodes[c.1] ∈ b.1.2 := mem_sortedNodes_iff.mp (List.getElem_mem hc_lt)
        have hne : sNodes[a.1] ≠ tNodes[c.1] := fun heq ↦ (mem_zfNodeSet_iff.mp ha).1 (heq ▸ hc)
        X (Sum.inr ⟨(sNodes[a.1], tNodes[c.1]), hne⟩))) =
      Matrix.of (fun a c ↦ X (f a c)) := by
    refine Matrix.ext fun a c ↦ ?_
    cases a using Fin.lastCases with
    | last => simp [f]
    | cast a => simp [f]
  have hmat_M : (Matrix.of fun r s ↦ v (f r s)) = M := by
    refine Matrix.ext fun a c ↦ ?_
    cases a using Fin.lastCases with
    | last => simp [M, f]
    | cast a => simp [M, f]
  rw [hmat_X, eval_pderiv_det_of_X, hmat_M, Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [Fin.sum_univ_castSucc]
  refine congrArg₂ (· + ·) ?_ ?_
  · refine Finset.sum_congr rfl fun a _ ↦ ?_
    have heq : (f a.castSucc c = Sum.inr ⟨(u_e, v_e), huv⟩) ↔
        (sNodes[a.1] = u_e ∧ tNodes[c.1]'(hcard ▸ c.2) = v_e) := by
      simp [f, Sum.inr.injEq, Subtype.ext_iff, Prod.ext_iff]
    by_cases h : f a.castSucc c = Sum.inr ⟨(u_e, v_e), huv⟩
    · simp [h, heq.mp h]
    · have h' : ¬ (sNodes[a.1] = u_e ∧ tNodes[c.1]'(hcard ▸ c.2) = v_e) := fun hh ↦ h (heq.mpr hh)
      simp [h, h']
  · have heq : (f (Fin.last sNodes.length) c = Sum.inr ⟨(u_e, v_e), huv⟩) ↔
        (p' = u_e ∧ tNodes[c.1]'(hcard ▸ c.2) = v_e) := by
      simp [f, Sum.inr.injEq, Subtype.ext_iff, Prod.ext_iff]
    by_cases h : f (Fin.last sNodes.length) c = Sum.inr ⟨(u_e, v_e), huv⟩
    · simp [h, heq.mp h]
    · have h' : ¬ (p' = u_e ∧ tNodes[c.1]'(hcard ▸ c.2) = v_e) := fun hh ↦ h (heq.mpr hh)
      simp [h, h']

lemma sortedNodes_S_T_lens {K r : ℕ} {b : PrecodingPairIdx K (canonicalInterfSet K)}
    {S T : List ℕ}
    (hS_eq : (sortedNodes (zfNodeSet K (canonicalInterfSet K) b.1.1 b.1.2)).map Fin.val = S)
    (hS_len : S.length = r - 1)
    (hT_eq : (sortedNodes b.1.2).map Fin.val = T)
    (hT_len : T.length = r)
    (hr2 : 2 ≤ r) :
    (sortedNodes (zfNodeSet K (canonicalInterfSet K) b.1.1 b.1.2)).length = r - 1 ∧
      (sortedNodes b.1.2).length = r ∧
      (sortedNodes (zfNodeSet K (canonicalInterfSet K) b.1.1 b.1.2)).length + 1 =
        (sortedNodes b.1.2).length ∧
      (sortedNodes (zfNodeSet K (canonicalInterfSet K) b.1.1 b.1.2)).length + 1 = r := by
  have hsLen : (sortedNodes (zfNodeSet K (canonicalInterfSet K) b.1.1 b.1.2)).length = r - 1 := by
    have := congrArg List.length hS_eq
    simpa [List.length_map, hS_len] using this
  have htLen : (sortedNodes b.1.2).length = r := by
    have := congrArg List.length hT_eq
    simpa [List.length_map, hT_len] using this
  exact ⟨hsLen, htLen, by omega, by omega⟩

lemma minor_det_and_adj_of_computeAndCheckB {c : CertData} (hm : CertMetaSpec c.K c)
    (b : PrecodingPairIdx c.K (canonicalInterfSet c.K)) (p' : Fin c.K) (hp' : p' ∉ b.1.2)
    (T : List ℕ) (hT_eq : (sortedNodes b.1.2).map Fin.val = T) (hT_len : T.length = c.r)
    (hT_K : ∀ x ∈ T, x < c.K)
    (S : List ℕ) (hS_eq : (sortedNodes (zfNodeSet c.K (canonicalInterfSet c.K) b.1.1 b.1.2)).map
      Fin.val = S)
    (hS_len : S.length = c.r - 1) (hS_K : ∀ x ∈ S, x < c.K)
    {B : List (List ℕ)}
    (hB : computeAndCheckB c.HTree (S ++ [p'.1]) T c.r = some B) :
    isValidB c.r B = true ∧
      let M_poly := effectiveChannelMinorMatrix (ZMod 241) b p'
      let M_eval : Matrix (Fin ((sortedNodes (zfNodeSet c.K (canonicalInterfSet c.K)
          b.1.1 b.1.2)).length + 1)) (Fin ((sortedNodes (zfNodeSet c.K (canonicalInterfSet c.K)
          b.1.1 b.1.2)).length + 1)) (ZMod 241) :=
        M_poly.map (MvPolynomial.eval (certVarFn c))
      M_eval.det ≠ 0 ∧
        ∀ (hBlen : B.length = c.r) (hBrows : ∀ row ∈ B, row.length = c.r)
          (hcard : (sortedNodes (zfNodeSet c.K (canonicalInterfSet c.K)
            b.1.1 b.1.2)).length + 1 = c.r)
          (c_idx a_idx : Fin ((sortedNodes (zfNodeSet c.K (canonicalInterfSet c.K)
            b.1.1 b.1.2)).length + 1)),
          M_eval.adjugate c_idx a_idx = M_eval.det *
            (((B[c_idx.1]'(by rw [hBlen, ← hcard]; exact c_idx.2))[a_idx.1]'(by
              rw [hBrows _ (List.getElem_mem (by rw [hBlen, ← hcard]; exact c_idx.2)), ← hcard]
              exact a_idx.2) : ℕ) : ZMod 241) := by
  have hr2 : 2 ≤ c.r := by have := hm.hK6; rw [hm.hcr]; omega
  have hr7 : c.r ≤ 7 := by have := hm.hK15; rw [hm.hcr]; omega
  have hSp_len : (S ++ [p'.1]).length = c.r := by rw [List.length_append, hS_len]; simp; omega
  have hSp_K : ∀ x ∈ S ++ [p'.1], x < c.K := by
    intro x hx
    rw [List.mem_append] at hx
    rcases hx with hxS | hxp
    · exact hS_K x hxS
    · simp only [List.mem_singleton] at hxp; rw [hxp]; exact p'.2
  have hspec := computeAndCheckB_spec (by omega) hr7 c.HTree hm.hHwf
    (hm.hcK.symm ▸ hm.hHsz) hm.hHall (S ++ [p'.1]) T hSp_len hT_len hSp_K hT_K hB
  refine ⟨hspec.1, ?_⟩
  intro M_poly M_eval
  obtain ⟨hsLen, htLen, hcard, hcard_r⟩ :=
    sortedNodes_S_T_lens hS_eq hS_len hT_eq hT_len hr2
  rw [isValidB_def, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hspec
  have hBlen : B.length = c.r := hspec.1.1
  have hBrows : ∀ row ∈ B, row.length = c.r := fun row hr ↦ by
    have := hspec.1.2 row hr
    simp only [Bool.and_eq_true, beq_iff_eq] at this
    exact this.1
  let Bmat : Matrix (Fin ((sortedNodes (zfNodeSet c.K (canonicalInterfSet c.K)
      b.1.1 b.1.2)).length + 1)) (Fin ((sortedNodes (zfNodeSet c.K (canonicalInterfSet c.K)
      b.1.1 b.1.2)).length + 1)) (ZMod 241) :=
    Matrix.of fun c_idx a_idx ↦
      (((B[c_idx.1]'(by rw [hBlen, ← hcard_r]; exact c_idx.2))[a_idx.1]'(by
        rw [hBrows _ (List.getElem_mem (by rw [hBlen, ← hcard_r]; exact c_idx.2)), ← hcard_r]
        exact a_idx.2) : ℕ) : ZMod 241)
  have hM_mul_B : M_eval * Bmat = 1 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    have hi_r : i.1 < c.r := by rw [← hcard_r]; exact i.2
    have hj_r : j.1 < c.r := by rw [← hcard_r]; exact j.2
    let i' : Fin c.r := ⟨i.1, hi_r⟩
    let j' : Fin c.r := ⟨j.1, hj_r⟩
    have hspec_ij := hspec.2 hBlen hBrows i' j'
    have hsum_eq : ∑ x : Fin ((sortedNodes (zfNodeSet c.K (canonicalInterfSet c.K)
        b.1.1 b.1.2)).length + 1), M_eval i x * Bmat x j =
        ∑ c_r : Fin c.r, (getH c.HTree ((S ++ [p'.1])[i'.1]'(by rw [hSp_len]; exact i'.2))
          (T[c_r.1]'(by rw [hT_len]; exact c_r.2)) : ZMod 241) *
          (((B[c_r.1]'(by rw [hBlen]; exact c_r.2))[j'.1]'(by
            rw [hBrows _ (List.getElem_mem (by rw [hBlen]; exact c_r.2))]
            exact j'.2) : ℕ) : ZMod 241) := by
      let eFin : Fin ((sortedNodes (zfNodeSet c.K (canonicalInterfSet c.K)
          b.1.1 b.1.2)).length + 1) ≃ Fin c.r := (Fin.castOrderIso hcard_r).toEquiv
      rw [← Equiv.sum_comp eFin.symm]
      refine Finset.sum_congr rfl fun c_r _ ↦ ?_
      have hB_eq : Bmat (eFin.symm c_r) j =
          (((B[c_r.1]'(by rw [hBlen]; exact c_r.2))[j'.1]'(by
            rw [hBrows _ (List.getElem_mem (by rw [hBlen]; exact c_r.2))]
            exact j'.2) : ℕ) : ZMod 241) := rfl
      rw [hB_eq]
      congr 1
      have hT_c : (sortedNodes b.1.2)[c_r.1]'(by rw [htLen]; exact c_r.2) =
          T[c_r.1]'(by rw [hT_len]; exact c_r.2) := by
        have hv := congrArg (fun l ↦ l[c_r.1]?) hT_eq
        rw [List.getElem?_map, List.getElem?_eq_getElem (by rw [htLen]; exact c_r.2),
          List.getElem?_eq_getElem (by rw [hT_len]; exact c_r.2)] at hv
        exact Option.some.inj (by simpa using hv)
      have hM_entry : M_eval i (eFin.symm c_r) =
          (getH c.HTree ((S ++ [p'.1])[i'.1]'(by rw [hSp_len]; exact i'.2))
            ((sortedNodes b.1.2)[c_r.1]'(by rw [htLen]; exact c_r.2)).1 : ZMod 241) := by
        dsimp only [M_eval, M_poly, Matrix.map_apply]
        rw [effectiveChannelMinorMatrix_def]
        simp only [hcard, hp', not_false_eq_true, and_self, ↓reduceDIte, Matrix.of_apply]
        cases i using Fin.lastCases with
        | last =>
          simp only [Fin.lastCases_last, MvPolynomial.eval_X, certVarFn]
          have hi_last : (S ++ [p'.1])[i'.1]'(by rw [hSp_len]; exact i'.2) = p'.1 := by
            have heq : i'.1 = S.length := by
              change (sortedNodes (zfNodeSet c.K (canonicalInterfSet c.K)
                b.1.1 b.1.2)).length = S.length
              omega
            simp only [heq]
            rw [List.getElem_append_right (le_refl S.length)]
            simp
          rw [hi_last]
          rfl
        | cast a =>
          simp only [Fin.lastCases_castSucc, MvPolynomial.eval_X, certVarFn]
          have ha_lt : a.1 < S.length := by rw [← hS_eq, List.length_map]; exact a.2
          have hi_cast : (S ++ [p'.1])[i'.1]'(by rw [hSp_len]; exact i'.2) = S[a.1]'ha_lt := by
            have heq : i'.1 = a.1 := rfl
            simp only [heq]
            exact List.getElem_append_left ha_lt
          have hS_a : (sortedNodes (zfNodeSet c.K (canonicalInterfSet c.K)
              b.1.1 b.1.2))[a.1].1 = S[a.1]'ha_lt := by
            have hv := congrArg (fun l ↦ l[a.1]?) hS_eq
            rw [List.getElem?_map, List.getElem?_eq_getElem a.2,
              List.getElem?_eq_getElem ha_lt] at hv
            exact Option.some.inj (by simpa using hv)
          rw [hi_cast, hS_a]
          rfl
      rw [hM_entry, hT_c]
    rw [hsum_eq, hspec_ij]
    have hij : i = j ↔ i' = j' := by simp [i', j', Fin.ext_iff]
    split_ifs with h1 h2 <;> simp_all
  have hdet_mul : M_eval.det * Bmat.det = 1 := by
    rw [← Matrix.det_mul, hM_mul_B, Matrix.det_one]
  have hM_det_ne : M_eval.det ≠ 0 := fun h0 ↦ by rw [h0, zero_mul] at hdet_mul; cases hdet_mul
  refine ⟨hM_det_ne, fun _ _ _ c_idx a_idx ↦ ?_⟩
  have hadj : M_eval.adjugate = M_eval.det • Bmat := by
    have hBM : Bmat * M_eval = 1 := (Matrix.mul_eq_one_comm_of_equiv (Equiv.refl _)).mp hM_mul_B
    calc
      M_eval.adjugate = 1 * M_eval.adjugate := by rw [Matrix.one_mul]
      _ = (Bmat * M_eval) * M_eval.adjugate := by rw [hBM]
      _ = Bmat * (M_eval * M_eval.adjugate) := by rw [Matrix.mul_assoc]
      _ = Bmat * (M_eval.det • 1) := by rw [Matrix.mul_adjugate]
      _ = M_eval.det • (Bmat * 1) := by rw [Matrix.mul_smul]
      _ = M_eval.det • Bmat := by rw [Matrix.mul_one]
  rw [hadj, Matrix.smul_apply, smul_eq_mul]
  rfl

end Papers.arxiv_2601_11844
