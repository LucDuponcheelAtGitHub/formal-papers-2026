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

public import Papers.arxiv_2601_11844.Defs

import Mathlib.Data.Finset.Card
import Mathlib.Order.Hom.Basic

/-!
# Cyclic Precoding Assignment (Algorithm 1), Tables I & II, and Column Counts

Formalizes the cyclic Interference Alignment and Zero-Forcing (IA & ZF) precoding matrix
assignment (Algorithm 1) for $\mathsf{r} = \lfloor (\mathsf{K} - 1) / 2 \rfloor$, computable
increasing node enumerations, exact verification of Tables I and II for $\mathsf{K} = 6$ and
$\mathsf{K} = 5$, and general per-column and total message-pair counts for all $\mathsf{K} \ge 5$.

## Main declarations

- `halfLoad`, `interfCard`, `canonicalInterfSet`: parameter regime
  $\mathsf{r} = \lfloor (\mathsf{K}-1)/2 \rfloor$, interference set size $\mathsf{K} - 2\mathsf{r}$,
  and canonical interference set $\{\mathsf{2r}, \dots, \mathsf{K}-1\}$.
- `sortedNodes`, `sortedNodeAt`, `sortedNodesOrderIso`: computable increasing enumeration of any
  node subset $S \subseteq \mathrm{Fin}\;\mathsf{K}$ and its canonical `OrderIso`.
- `activeNodes`, `cyclicPredIndices`, `cyclicSucc`, `cyclicPred`, `precodingPairs`,
  `mem_precodingPairs_valid`: cyclic order on $[\mathsf{K}] \setminus \mathcal{L}$ and Algorithm 1
  assignment $\mathcal{B}_{\mathcal{L}}$.
- `tableI_K6_eq`, `tableI_K6_card_and_col`, `tableII_K5_eq`: exact kernel verification of Tables I
  and II.
- `card_precodingPairs_col_of_even`, `card_precodingPairs_col_of_odd`, `colCount`,
  `card_precodingPairs_col`, `card_precodingPairs`: column counts ($\mathsf{r}$ for even
  $\mathsf{K}$, $\mathsf{K} - 2$ for odd $\mathsf{K}$) and total pair count per $\mathcal{L}$.

## Source correspondence

In `isit2026_ver7.tex` (`arXiv:2601.11844v1`):
- Section IV-A, Algorithm 1 (`isit2026_ver7.tex:352–392`): `precodingPairs`,
  `card_precodingPairs_col_of_even`, `card_precodingPairs_col_of_odd`, `card_precodingPairs_col`.
- Section IV-A, Table I and Table II (`isit2026_ver7.tex:394–453`): `tableI_K6_eq`, `tableII_K5_eq`.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2601_11844

/-! ### 1. Parameter Regime and Canonical Interference Set -/

/-- Target computation load $\mathsf{r} = \lfloor (\mathsf{K} - 1) / 2 \rfloor$. -/
@[expose]
def halfLoad (K : ℕ) : ℕ := (K - 1) / 2

lemma halfLoad_def (K : ℕ) : halfLoad K = (K - 1) / 2 := by rfl

/-- Interference set cardinality $|\mathcal{L}| = \mathsf{K} - 2\mathsf{r}$ ($2$ when $\mathsf{K}$
is even and $\ge 2$, $1$ when $\mathsf{K}$ is odd). -/
@[expose]
def interfCard (K : ℕ) : ℕ := K - 2 * halfLoad K

lemma interfCard_def (K : ℕ) : interfCard K = K - 2 * halfLoad K := by rfl

lemma two_mul_halfLoad_le (K : ℕ) : 2 * halfLoad K ≤ K := by
  rw [halfLoad]
  omega

lemma interfCard_of_even {K : ℕ} (hK : 2 ≤ K) (heven : Even K) : interfCard K = 2 := by
  obtain ⟨m, rfl⟩ := heven
  rw [interfCard, halfLoad]
  omega

lemma interfCard_of_odd {K : ℕ} (hodd : Odd K) : interfCard K = 1 := by
  obtain ⟨m, rfl⟩ := hodd
  rw [interfCard, halfLoad]
  omega

lemma two_le_halfLoad {K : ℕ} (hK : 5 ≤ K) : 2 ≤ halfLoad K := by
  rw [halfLoad]
  omega

/-- Canonical interference set $\mathcal{L}_0 = \{2\mathsf{r}, \dots, \mathsf{K}-1\} \subseteq
\mathrm{Fin}\;\mathsf{K}$ (corresponding in 1-indexed node labels to $\{5\}$ for $\mathsf{K}=5$ and
$\{5, 6\}$ for $\mathsf{K}=6$). -/
@[expose]
def canonicalInterfSet (K : ℕ) : Finset (Fin K) :=
  Finset.univ.filter fun x : Fin K ↦ 2 * halfLoad K ≤ x.1

@[simp]
lemma mem_canonicalInterfSet_iff {K : ℕ} {x : Fin K} :
    x ∈ canonicalInterfSet K ↔ 2 * halfLoad K ≤ x.1 := by
  simp [canonicalInterfSet]

@[simp]
lemma card_canonicalInterfSet (K : ℕ) : (canonicalInterfSet K).card = interfCard K := by
  have hle := two_mul_halfLoad_le K
  rw [canonicalInterfSet, interfCard]
  have hbij : (Finset.univ.filter fun x : Fin K ↦ 2 * halfLoad K ≤ x.1).card =
      (Finset.Ico (2 * halfLoad K) K).card := by
    refine Finset.card_bij (fun (x : Fin K) _ ↦ x.1) ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      exact Finset.mem_Ico.mpr ⟨hx, x.2⟩
    · intro x₁ _ x₂ _ h
      exact Fin.ext h
    · intro v hv
      rw [Finset.mem_Ico] at hv
      exact ⟨⟨v, hv.2⟩, by simp [hv.1], rfl⟩
  rw [hbij, Nat.card_Ico]

lemma canonicalInterfSet_mem_rSubsets (K : ℕ) :
    canonicalInterfSet K ∈ rSubsets K (interfCard K) := by
  rw [mem_rSubsets_iff, card_canonicalInterfSet]

/-! ### 2. Computable Increasing Node Enumeration -/

/-- Increasing list of elements of $S \subseteq \mathrm{Fin}\;\mathsf{K}$, computed by filtering
`List.finRange K`. -/
@[expose]
def sortedNodes {K : ℕ} (S : Finset (Fin K)) : List (Fin K) :=
  (List.finRange K).filter (· ∈ S)

@[simp]
lemma mem_sortedNodes_iff {K : ℕ} {S : Finset (Fin K)} {x : Fin K} :
    x ∈ sortedNodes S ↔ x ∈ S := by
  simp [sortedNodes, List.mem_finRange]

lemma nodup_sortedNodes {K : ℕ} (S : Finset (Fin K)) : (sortedNodes S).Nodup :=
  (List.nodup_finRange K).filter _

lemma pairwise_lt_sortedNodes {K : ℕ} (S : Finset (Fin K)) :
    (sortedNodes S).Pairwise (· < ·) :=
  (List.pairwise_lt_finRange K).filter _

@[simp]
lemma length_sortedNodes {K : ℕ} (S : Finset (Fin K)) :
    (sortedNodes S).length = S.card := by
  have hto : (sortedNodes S).toFinset = S := by
    ext x
    simp [mem_sortedNodes_iff]
  rw [← List.toFinset_card_of_nodup (nodup_sortedNodes S), hto]

/-- `i`-th node of $S \subseteq \mathrm{Fin}\;\mathsf{K}$ in strictly increasing order. -/
@[expose]
def sortedNodeAt {K : ℕ} (S : Finset (Fin K)) (i : Fin (sortedNodes S).length) :
    {x : Fin K // x ∈ S} :=
  ⟨(sortedNodes S)[i.1], mem_sortedNodes_iff.mp (List.getElem_mem i.2)⟩

@[simp]
lemma sortedNodeAt_val {K : ℕ} (S : Finset (Fin K)) (i : Fin (sortedNodes S).length) :
    (sortedNodeAt S i).1 = (sortedNodes S)[i.1] := by
  rfl

lemma strictMono_sortedNodeAt {K : ℕ} (S : Finset (Fin K)) :
    StrictMono (sortedNodeAt S) := by
  intro i j hij
  exact List.pairwise_iff_getElem.mp (pairwise_lt_sortedNodes S) i.1 j.1 i.2 j.2 hij

lemma surjective_sortedNodeAt {K : ℕ} (S : Finset (Fin K)) :
    Function.Surjective (sortedNodeAt S) := by
  intro ⟨x, hx⟩
  obtain ⟨i, hi, heq⟩ := List.mem_iff_getElem.mp (mem_sortedNodes_iff.mpr hx)
  exact ⟨⟨i, hi⟩, Subtype.ext heq⟩

/-- Canonical order isomorphism between `Fin (sortedNodes S).length` and `{x : Fin K // x ∈ S}`. -/
noncomputable def sortedNodesOrderIso {K : ℕ} (S : Finset (Fin K)) :
    Fin (sortedNodes S).length ≃o {x : Fin K // x ∈ S} :=
  (strictMono_sortedNodeAt S).orderIsoOfSurjective (sortedNodeAt S) (surjective_sortedNodeAt S)

@[simp]
lemma sortedNodesOrderIso_apply {K : ℕ} (S : Finset (Fin K)) (i : Fin (sortedNodes S).length) :
    sortedNodesOrderIso S i = sortedNodeAt S i := by
  rfl

/-! ### 3. Cyclic Order on $[\mathsf{K}] \setminus \mathcal{L}$ and Algorithm 1 -/

/-- Non-interference node set $[\mathsf{K}] \setminus \mathcal{L}$. -/
@[expose]
def activeNodes {K : ℕ} (L : Finset (Fin K)) : Finset (Fin K) :=
  Finset.univ \ L

@[simp]
lemma mem_activeNodes_iff {K : ℕ} {L : Finset (Fin K)} {x : Fin K} :
    x ∈ activeNodes L ↔ x ∉ L := by
  simp [activeNodes]

lemma card_activeNodes {K : ℕ} {L : Finset (Fin K)} (hL : L ∈ rSubsets K (interfCard K)) :
    (activeNodes L).card = 2 * halfLoad K := by
  have hsub : L ⊆ Finset.univ := Finset.subset_univ L
  rw [activeNodes, Finset.card_sdiff_of_subset hsub, Finset.card_univ, Fintype.card_fin,
    mem_rSubsets_iff.mp hL, interfCard]
  have hle := two_mul_halfLoad_le K
  omega

/-- Indices of the $\mathsf{r} - 1$ consecutive cyclic predecessors of `idx` inside `Fin m`. -/
@[expose]
def cyclicPredIndices (m r : ℕ) (idx : Fin m) : Finset (Fin m) :=
  Finset.univ.filter fun j : Fin m ↦
    1 ≤ (idx.1 + m - j.1) % m ∧ (idx.1 + m - j.1) % m ≤ r - 1

@[simp]
lemma mem_cyclicPredIndices_iff {m r : ℕ} {idx j : Fin m} :
    j ∈ cyclicPredIndices m r idx ↔
      1 ≤ (idx.1 + m - j.1) % m ∧ (idx.1 + m - j.1) % m ≤ r - 1 := by
  simp [cyclicPredIndices]

lemma notMem_cyclicPredIndices {m r : ℕ} (idx : Fin m) :
    idx ∉ cyclicPredIndices m r idx := by
  simp only [mem_cyclicPredIndices_iff]
  have h0 : (idx.1 + m - idx.1) % m = 0 := by
    have h1 : idx.1 + m - idx.1 = m := by omega
    rw [h1, Nat.mod_self]
  omega

private lemma mod_sub_back {m a b : ℕ} (ha : a < m) (hb : b < m) :
    (a + m - ((a + m - b) % m)) % m = b := by
  by_cases hle : b ≤ a
  · have h1 : (a + m - b) % m = a - b := by
      have heq : a + m - b = (a - b) + m := by omega
      rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [h1]
    have h2 : a + m - (a - b) = b + m := by omega
    rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt hb]
  · have h1 : (a + m - b) % m = a + m - b := Nat.mod_eq_of_lt (by omega)
    rw [h1]
    have h2 : a + m - (a + m - b) = b := by omega
    rw [h2, Nat.mod_eq_of_lt hb]

lemma card_cyclicPredIndices {m r : ℕ} (hr : 1 ≤ r) (hm : m = 2 * r) (idx : Fin m) :
    (cyclicPredIndices m r idx).card = r - 1 := by
  subst hm
  have hmpos : 0 < 2 * r := by omega
  have hIcc : (Finset.Icc 1 (r - 1)).card = r - 1 := by simp
  rw [← hIcc]
  refine Finset.card_bij (fun (j : Fin (2 * r)) _ ↦ (idx.1 + 2 * r - j.1) % (2 * r)) ?_ ?_ ?_
  · intro j hj
    exact Finset.mem_Icc.mpr (mem_cyclicPredIndices_iff.mp hj)
  · intro j₁ _ j₂ _ heq
    apply Fin.ext
    have h1 := mod_sub_back idx.2 j₁.2
    have h2 := mod_sub_back idx.2 j₂.2
    rw [heq] at h1
    exact h1.symm.trans h2
  · intro d hd
    rw [Finset.mem_Icc] at hd
    have hdlt : d < 2 * r := by omega
    refine ⟨⟨(idx.1 + 2 * r - d) % (2 * r), Nat.mod_lt _ hmpos⟩, ?_, ?_⟩
    · rw [mem_cyclicPredIndices_iff, mod_sub_back idx.2 hdlt]
      exact hd
    · exact mod_sub_back idx.2 hdlt

/-- Cyclic successor `idx + 1` in `Fin m` when `0 < m`. -/
@[expose]
def cyclicSucc {m : ℕ} (hm : 0 < m) (idx : Fin m) : Fin m :=
  ⟨(idx.1 + 1) % m, Nat.mod_lt _ hm⟩

@[simp]
lemma cyclicSucc_val {m : ℕ} (hm : 0 < m) (idx : Fin m) :
    (cyclicSucc hm idx).1 = (idx.1 + 1) % m := by
  rfl

/-- Cyclic predecessor `idx - 1` in `Fin m` when `0 < m`. -/
@[expose]
def cyclicPred {m : ℕ} (hm : 0 < m) (idx : Fin m) : Fin m :=
  ⟨(idx.1 + m - 1) % m, Nat.mod_lt _ hm⟩

lemma cyclicSucc_ne_self {m : ℕ} (hm : 2 ≤ m) (idx : Fin m) :
    cyclicSucc (by omega) idx ≠ idx := by
  intro h
  have hval := congrArg Fin.val h
  simp only [cyclicSucc] at hval
  have hi : idx.1 < m := idx.2
  by_cases hlt : idx.1 + 1 < m
  · rw [Nat.mod_eq_of_lt hlt] at hval
    omega
  · have heq : idx.1 + 1 = m := by omega
    rw [heq, Nat.mod_self] at hval
    omega

lemma cyclicSucc_eq_iff_eq_cyclicPred {m : ℕ} (hm : 0 < m) (idx target : Fin m) :
    cyclicSucc hm idx = target ↔ idx = cyclicPred hm target := by
  have hi : idx.1 < m := idx.2
  have ht : target.1 < m := target.2
  simp only [cyclicSucc, cyclicPred, Fin.ext_iff]
  by_cases hlt : idx.1 + 1 < m
  · rw [Nat.mod_eq_of_lt hlt]
    by_cases ht0 : target.1 = 0
    · rw [ht0]
      have hm1 : (0 + m - 1) % m = m - 1 := by
        rw [Nat.zero_add]
        exact Nat.mod_eq_of_lt (by omega)
      rw [hm1]
      omega
    · have hsub : (target.1 + m - 1) % m = target.1 - 1 := by
        have heq : target.1 + m - 1 = (target.1 - 1) + m := by omega
        rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [hsub]
      omega
  · have heq : idx.1 + 1 = m := by omega
    rw [heq, Nat.mod_self]
    by_cases ht0 : target.1 = 0
    · rw [ht0]
      have hm1 : (0 + m - 1) % m = m - 1 := by
        rw [Nat.zero_add]
        exact Nat.mod_eq_of_lt (by omega)
      rw [hm1]
      omega
    · have hsub : (target.1 + m - 1) % m = target.1 - 1 := by
        have heq2 : target.1 + m - 1 = (target.1 - 1) + m := by omega
        rw [heq2, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [hsub]
      omega

lemma cyclicPred_mem_cyclicPredIndices {m r : ℕ} (hr : 2 ≤ r) (hm : m = 2 * r)
    (idx : Fin m) :
    cyclicPred (by omega) idx ∈ cyclicPredIndices m r idx := by
  subst hm
  simp only [cyclicPred, cyclicPredIndices, Finset.mem_filter, Finset.mem_univ, true_and]
  have h1 : 1 < 2 * r := by omega
  rw [mod_sub_back idx.2 h1]
  omega

lemma cyclicSucc_notMem_cyclicPredIndices {m r : ℕ} (hr : 1 ≤ r) (hm : m = 2 * r) (idx : Fin m) :
    cyclicSucc (by omega) idx ∉ cyclicPredIndices m r idx := by
  subst hm
  simp only [cyclicPredIndices, cyclicSucc, Finset.mem_filter, Finset.mem_univ, true_and]
  have hi : idx.1 < 2 * r := idx.2
  have hmod : (idx.1 + 2 * r - ((idx.1 + 1) % (2 * r))) % (2 * r) = 2 * r - 1 := by
    by_cases hlt : idx.1 + 1 < 2 * r
    · rw [Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt (by omega)]
      omega
    · have heq : idx.1 + 1 = 2 * r := by omega
      rw [heq, Nat.mod_self]
      have h2 : idx.1 + 2 * r - 0 = idx.1 + 2 * r := rfl
      rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt hi]
      omega
  rw [hmod]
  omega

/-- Algorithm 1: set $\mathcal{B}_{\mathcal{L}}$ of pairs
$(k, \mathcal{T})$ assigned precoding matrix $\mathbf{U}_{\mathcal{L}}$ for a given interference
set $\mathcal{L} \subseteq \mathrm{Fin}\;\mathsf{K}$ of size $\mathsf{K} - 2\mathsf{r}$. -/
@[expose]
def precodingPairs (K : ℕ) (L : Finset (Fin K)) : Finset (Fin K × Finset (Fin K)) :=
  let r := halfLoad K
  let A := activeNodes L
  let nodes := sortedNodes A
  let m := nodes.length
  if hm : 0 < m then
    Finset.univ.biUnion fun idx : Fin m ↦
      let P_idx := (cyclicPredIndices m r idx).image (fun j ↦ nodes[j.1])
      let k := nodes[idx.1]
      let k_next := nodes[(cyclicSucc hm idx).1]
      let rem := Finset.univ.filter fun t : Fin m ↦ t ∉ insert idx (cyclicPredIndices m r idx)
      rem.biUnion fun t ↦
        let T := insert nodes[t.1] P_idx
        if Odd K ∧ k_next ∉ T then {(k, T), (k_next, T)} else {(k, T)}
  else ∅

lemma precodingPairs_def (K : ℕ) (L : Finset (Fin K)) :
    precodingPairs K L =
      let r := halfLoad K
      let A := activeNodes L
      let nodes := sortedNodes A
      let m := nodes.length
      if hm : 0 < m then
        Finset.univ.biUnion fun idx : Fin m ↦
          let P_idx := (cyclicPredIndices m r idx).image (fun j ↦ nodes[j.1])
          let k := nodes[idx.1]
          let k_next := nodes[(cyclicSucc hm idx).1]
          let rem := Finset.univ.filter fun t : Fin m ↦ t ∉ insert idx (cyclicPredIndices m r idx)
          rem.biUnion fun t ↦
            let T := insert nodes[t.1] P_idx
            if Odd K ∧ k_next ∉ T then {(k, T), (k_next, T)} else {(k, T)}
      else ∅ := by
  rfl

lemma mem_precodingPairs_valid {K : ℕ} (hK : 5 ≤ K) {L : Finset (Fin K)}
    (hL : L ∈ rSubsets K (interfCard K)) {p : Fin K × Finset (Fin K)}
    (hp : p ∈ precodingPairs K L) :
    p.1 ∉ L ∧ Disjoint p.2 L ∧ p.2 ∈ rSubsets K (halfLoad K) ∧ p.1 ∉ p.2 := by
  have hr2 : 2 ≤ halfLoad K := two_le_halfLoad hK
  have hm_eq : (sortedNodes (activeNodes L)).length = 2 * halfLoad K := by
    rw [length_sortedNodes, card_activeNodes hL]
  have hm_pos : 0 < (sortedNodes (activeNodes L)).length := by omega
  simp only [precodingPairs, hm_pos, ↓reduceDIte, Finset.mem_biUnion, Finset.mem_univ,
    true_and, Finset.mem_filter] at hp
  set A := activeNodes L
  set nodes := sortedNodes A
  have hnode_notL : ∀ j : Fin nodes.length, nodes[j.1] ∉ L := fun j ↦
    mem_activeNodes_iff.mp (sortedNodeAt A j).2
  have hnode_inj : Function.Injective (fun j : Fin nodes.length ↦ nodes[j.1]) :=
    Subtype.val_injective.comp (strictMono_sortedNodeAt A).injective
  obtain ⟨idx, t, ht_notMem, hp_in⟩ := hp
  set P_idx := (cyclicPredIndices nodes.length (halfLoad K) idx).image (fun j ↦ nodes[j.1])
  set T := insert nodes[t.1] P_idx
  have hP_card : P_idx.card = halfLoad K - 1 := by
    rw [Finset.card_image_of_injective _ hnode_inj]
    exact card_cyclicPredIndices (by omega) hm_eq idx
  have ht_notP : nodes[t.1] ∉ P_idx := by
    rw [Finset.mem_image]
    rintro ⟨j, hj, heq⟩
    have hjt : j = t := hnode_inj heq
    subst hjt
    exact ht_notMem (Finset.mem_insert_of_mem hj)
  have hT_card : T.card = halfLoad K := by
    rw [Finset.card_insert_of_notMem ht_notP, hP_card]
    omega
  have hT_disj : Disjoint T L := by
    rw [Finset.disjoint_left]
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hxP
    · exact hnode_notL t
    · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hxP
      exact hnode_notL j
  have hk_notT : nodes[idx.1] ∉ T := by
    intro hkT
    rcases Finset.mem_insert.mp hkT with heq | hkP
    · have hidx_t : idx = t := hnode_inj heq
      exact ht_notMem (hidx_t ▸ Finset.mem_insert_self idx _)
    · obtain ⟨j, hj, heq⟩ := Finset.mem_image.mp hkP
      have hji : j = idx := hnode_inj heq
      exact notMem_cyclicPredIndices idx (hji ▸ hj)
  split_ifs at hp_in with hodd
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hp_in
    rcases hp_in with rfl | rfl
    · exact ⟨hnode_notL idx, hT_disj, mem_rSubsets_iff.mpr hT_card, hk_notT⟩
    · exact ⟨hnode_notL _, hT_disj, mem_rSubsets_iff.mpr hT_card, hodd.2⟩
  · simp only [Finset.mem_singleton] at hp_in
    subst hp_in
    exact ⟨hnode_notL idx, hT_disj, mem_rSubsets_iff.mpr hT_card, hk_notT⟩

/-! ### 4. Verification of Tables I and II and Column Counts -/

/-- Verification of Table I: exact set of $8$ pairs $(k, \mathcal{T})$
assigned precoding matrix $\mathbf{U}_{\{5, 6\}}$ for $\mathsf{K} = 6$, $\mathsf{r} = 2$, and
0-indexed $\mathcal{L}_0 = \{4, 5\}$ (1-indexed $\{5, 6\}$). -/
theorem tableI_K6_eq :
    precodingPairs 6 (canonicalInterfSet 6) =
      {(2, {0, 1}), (1, {0, 2}), (3, {0, 2}), (1, {0, 3}),
       (3, {1, 2}), (0, {1, 3}), (2, {1, 3}), (0, {2, 3})} := by
  decide

/-- Column-count summary of Table I. -/
theorem tableI_K6_card_and_col :
    (precodingPairs 6 (canonicalInterfSet 6)).card = 8 ∧
    ∀ k : Fin 6, k ∉ canonicalInterfSet 6 →
      ((precodingPairs 6 (canonicalInterfSet 6)).filter fun p ↦ p.1 = k).card = 2 := by
  decide

/-- Verification of Table II: for $\mathsf{K} = 5$, $\mathsf{r} = 2$,
and $\mathcal{L}_0 = \{4\}$ (0-indexed `{4}`, i.e., 1-indexed `{5}`), Algorithm 1 assigns all $12$
pairs $(k, \mathcal{T})$ with $\mathcal{T} \subseteq \{0, 1, 2, 3\}$, $|\mathcal{T}| = 2$, and
$k \in \{0, 1, 2, 3\} \setminus \mathcal{T}$ ($3$ transmit sets per column). -/
theorem tableII_K5_eq :
    precodingPairs 5 (canonicalInterfSet 5) =
      (((Finset.univ : Finset (Fin 5)).filter fun k ↦ k.1 < 4).product
        (((Finset.univ : Finset (Fin 5)).filter fun x ↦ x.1 < 4).powersetCard 2)).filter
        fun p ↦ p.1 ∉ p.2 := by
  decide

/-- General even-$\mathsf{K}$ column count: for every even $\mathsf{K} \ge 5$,
$\mathcal{L} \in [[\mathsf{K}]]^{\mathsf{K} - 2\mathsf{r}}$, and $k \notin \mathcal{L}$, column `k`
in Algorithm 1 contains exactly $\mathsf{r} = \lfloor(\mathsf{K}-1)/2\rfloor$ pairs. -/
theorem card_precodingPairs_col_of_even {K : ℕ} (hK : 5 ≤ K) (heven : Even K)
    {L : Finset (Fin K)} (hL : L ∈ rSubsets K (interfCard K)) {k : Fin K} (hk : k ∉ L) :
    ((precodingPairs K L).filter fun p ↦ p.1 = k).card = halfLoad K := by
  have hr2 : 2 ≤ halfLoad K := two_le_halfLoad hK
  have hnotOdd : ¬ Odd K := Nat.not_odd_iff_even.mpr heven
  have hm_eq' : (sortedNodes (activeNodes L)).length = 2 * halfLoad K := by
    rw [length_sortedNodes, card_activeNodes hL]
  have hm_pos' : 0 < (sortedNodes (activeNodes L)).length := by omega
  let A := activeNodes L
  let nodes := sortedNodes A
  have hm_eq : nodes.length = 2 * halfLoad K := hm_eq'
  let iso := sortedNodesOrderIso A
  have hkA : k ∈ A := mem_activeNodes_iff.mpr hk
  let idx₀ : Fin nodes.length := iso.symm ⟨k, hkA⟩
  have hiso_idx₀ : nodes[idx₀.1] = k := congrArg Subtype.val (iso.apply_symm_apply ⟨k, hkA⟩)
  have hnode_inj : Function.Injective (fun j : Fin nodes.length ↦ nodes[j.1]) :=
    Subtype.val_injective.comp (strictMono_sortedNodeAt A).injective
  let rem₀ := Finset.univ.filter fun t : Fin nodes.length ↦
    t ∉ insert idx₀ (cyclicPredIndices nodes.length (halfLoad K) idx₀)
  let P₀ := (cyclicPredIndices nodes.length (halfLoad K) idx₀).image (fun j ↦ nodes[j.1])
  have hfilter : ((precodingPairs K L).filter fun p ↦ p.1 = k) =
      rem₀.image (fun t ↦ (k, insert nodes[t.1] P₀)) := by
    ext ⟨k', T'⟩
    simp only [Finset.mem_filter, precodingPairs, hm_pos', ↓reduceDIte, hnotOdd, false_and,
      ↓reduceIte, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_singleton,
      Finset.mem_image, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨idx, t, ht, rfl, rfl⟩, hk_eq⟩
      have hidx : idx = idx₀ := hnode_inj (hk_eq.trans hiso_idx₀.symm)
      subst hidx
      exact ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht⟩, hiso_idx₀.symm, rfl⟩
    · rintro ⟨t, ht, rfl, rfl⟩
      exact ⟨⟨idx₀, t, (Finset.mem_filter.mp ht).2, hiso_idx₀.symm, rfl⟩, rfl⟩
  have hinj : Set.InjOn (fun t : Fin nodes.length ↦ (k, insert nodes[t.1] P₀)) rem₀ := by
    intro t₁ ht₁ t₂ _ h
    have hT : insert nodes[t₁.1] P₀ = insert nodes[t₂.1] P₀ := (Prod.mk.inj h).2
    have ht₁_notP : nodes[t₁.1] ∉ P₀ := by
      simp only [P₀, Finset.mem_image]
      rintro ⟨j, hj, heq⟩
      have hjt : j = t₁ := hnode_inj heq
      subst hjt
      exact (Finset.mem_filter.mp (Finset.mem_coe.mp ht₁)).2 (Finset.mem_insert_of_mem hj)
    rcases Finset.mem_insert.mp (hT ▸ Finset.mem_insert_self _ _) with heq | hP
    · exact hnode_inj heq
    · exact False.elim (ht₁_notP hP)
  rw [hfilter, Finset.card_image_of_injOn hinj]
  have hcard_ins :
      (insert idx₀ (cyclicPredIndices nodes.length (halfLoad K) idx₀)).card = halfLoad K := by
    rw [Finset.card_insert_of_notMem (notMem_cyclicPredIndices idx₀),
      card_cyclicPredIndices (by omega) hm_eq idx₀]
    omega
  have hrem : rem₀ =
      Finset.univ \ insert idx₀ (cyclicPredIndices nodes.length (halfLoad K) idx₀) := by
    ext t; simp [rem₀]
  rw [hrem, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
    Fintype.card_fin, hcard_ins]
  have hm_val : (sortedNodes (activeNodes L)).length = nodes.length := rfl
  omega

/-- General odd-$\mathsf{K}$ column count: for every odd $\mathsf{K} \ge 5$,
$\mathcal{L} \in [[\mathsf{K}]]^{\mathsf{K} - 2\mathsf{r}}$, and $k \notin \mathcal{L}$, column `k`
in Algorithm 1 contains exactly $2\mathsf{r} - 1 = \mathsf{K} - 2$ pairs. -/
theorem card_precodingPairs_col_of_odd {K : ℕ} (hK : 5 ≤ K) (hodd : Odd K)
    {L : Finset (Fin K)} (hL : L ∈ rSubsets K (interfCard K)) {k : Fin K} (hk : k ∉ L) :
    ((precodingPairs K L).filter fun p ↦ p.1 = k).card = K - 2 := by
  have hr2 : 2 ≤ halfLoad K := two_le_halfLoad hK
  have hK_eq : 2 * halfLoad K + 1 = K := by
    obtain ⟨c, rfl⟩ := hodd
    rw [halfLoad]
    omega
  have hm_eq' : (sortedNodes (activeNodes L)).length = 2 * halfLoad K := by
    rw [length_sortedNodes, card_activeNodes hL]
  have hm_pos' : 0 < (sortedNodes (activeNodes L)).length := by omega
  let A := activeNodes L
  let nodes := sortedNodes A
  have hm_eq : nodes.length = 2 * halfLoad K := hm_eq'
  have hm_pos : 0 < nodes.length := hm_pos'
  let iso := sortedNodesOrderIso A
  have hkA : k ∈ A := mem_activeNodes_iff.mpr hk
  let idx₀ : Fin nodes.length := iso.symm ⟨k, hkA⟩
  let idx₁ : Fin nodes.length := cyclicPred hm_pos idx₀
  have hiso_idx₀ : nodes[idx₀.1] = k := congrArg Subtype.val (iso.apply_symm_apply ⟨k, hkA⟩)
  have hnode_inj : Function.Injective (fun j : Fin nodes.length ↦ nodes[j.1]) :=
    Subtype.val_injective.comp (strictMono_sortedNodeAt A).injective
  have hsucc_idx₁ : cyclicSucc hm_pos idx₁ = idx₀ :=
    (cyclicSucc_eq_iff_eq_cyclicPred hm_pos idx₁ idx₀).mpr rfl
  have hnode_succ_idx₁ : nodes[(cyclicSucc hm_pos idx₁).1] = k :=
    (congrArg (fun j : Fin nodes.length ↦ nodes[j.1]) hsucc_idx₁).trans hiso_idx₀
  have hidx₁_mem_pred₀ : idx₁ ∈ cyclicPredIndices nodes.length (halfLoad K) idx₀ :=
    cyclicPred_mem_cyclicPredIndices hr2 hm_eq idx₀
  have hidx₀_notMem_pred₁ : idx₀ ∉ cyclicPredIndices nodes.length (halfLoad K) idx₁ := by
    rw [← hsucc_idx₁]
    exact cyclicSucc_notMem_cyclicPredIndices (by omega) hm_eq idx₁
  have hidx₀_ne_idx₁ : idx₀ ≠ idx₁ := by
    rw [← hsucc_idx₁]
    exact cyclicSucc_ne_self (by omega) idx₁
  let P₀ := (cyclicPredIndices nodes.length (halfLoad K) idx₀).image (fun j ↦ nodes[j.1])
  let P₁ := (cyclicPredIndices nodes.length (halfLoad K) idx₁).image (fun j ↦ nodes[j.1])
  let rem₀ := Finset.univ.filter fun t : Fin nodes.length ↦
    t ∉ insert idx₀ (cyclicPredIndices nodes.length (halfLoad K) idx₀)
  let rem₁ := Finset.univ.filter fun t : Fin nodes.length ↦
    t ∉ insert idx₀ (insert idx₁ (cyclicPredIndices nodes.length (halfLoad K) idx₁))
  let S₀ := rem₀.image (fun t ↦ (k, insert nodes[t.1] P₀))
  let S₁ := rem₁.image (fun t ↦ (k, insert nodes[t.1] P₁))
  have hk_notP₁ : k ∉ P₁ := by
    simp only [P₁, Finset.mem_image]
    rintro ⟨j, hj, heq⟩
    have hj₀ : j = idx₀ := hnode_inj (heq.trans hiso_idx₀.symm)
    exact hidx₀_notMem_pred₁ (hj₀ ▸ hj)
  have hfilter : ((precodingPairs K L).filter fun p ↦ p.1 = k) = S₀ ∪ S₁ := by
    ext ⟨k', T'⟩
    simp only [Finset.mem_filter, Finset.mem_union, S₀, S₁, Finset.mem_image, Prod.mk.injEq]
    constructor
    · rintro ⟨hp, rfl⟩
      simp only [precodingPairs, hm_pos', ↓reduceDIte, hodd, true_and, Finset.mem_biUnion,
        Finset.mem_univ, Finset.mem_filter] at hp
      obtain ⟨idx, t, ht, hp_in⟩ := hp
      split_ifs at hp_in with hkn
      · simp only [Finset.mem_singleton, Prod.mk.injEq] at hp_in
        rcases hp_in with ⟨hk_eq, rfl⟩
        have hidx : idx = idx₀ := hnode_inj (hk_eq.symm.trans hiso_idx₀.symm)
        subst hidx
        exact Or.inl ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht⟩, rfl, rfl⟩
      · simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hp_in
        rcases hp_in with ⟨hk_eq, rfl⟩ | ⟨hk_eq, rfl⟩
        · have hidx : idx = idx₀ := hnode_inj (hk_eq.symm.trans hiso_idx₀.symm)
          subst hidx
          exact Or.inl ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht⟩, rfl, rfl⟩
        · have hsucc_eq : cyclicSucc hm_pos idx = idx₀ :=
            hnode_inj (hk_eq.symm.trans hiso_idx₀.symm)
          have hidx : idx = idx₁ :=
            (cyclicSucc_eq_iff_eq_cyclicPred hm_pos idx idx₀).mp hsucc_eq
          subst hidx
          have ht_ne₀ : t ≠ idx₀ := by
            rintro rfl
            apply hkn
            rw [hnode_succ_idx₁, ← hiso_idx₀]
            exact Finset.mem_insert_self _ _
          refine Or.inr ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl, rfl⟩
          simp only [Finset.mem_insert, not_or]
          exact ⟨ht_ne₀, fun h ↦ ht (Finset.mem_insert.mpr (Or.inl h)),
            fun h ↦ ht (Finset.mem_insert.mpr (Or.inr h))⟩
    · rintro (⟨t, ht, rfl, rfl⟩ | ⟨t, ht, rfl, rfl⟩)
      · refine ⟨?_, rfl⟩
        simp only [precodingPairs, hm_pos', ↓reduceDIte, hodd, true_and, Finset.mem_biUnion,
          Finset.mem_univ, Finset.mem_filter]
        refine ⟨idx₀, t, (Finset.mem_filter.mp ht).2, ?_⟩
        split_ifs
        · rw [Finset.mem_singleton, Prod.mk.injEq]
          exact ⟨hiso_idx₀.symm, rfl⟩
        · rw [Finset.mem_insert, Prod.mk.injEq]
          exact Or.inl ⟨hiso_idx₀.symm, rfl⟩
      · refine ⟨?_, rfl⟩
        simp only [precodingPairs, hm_pos', ↓reduceDIte, hodd, true_and, Finset.mem_biUnion,
          Finset.mem_univ, Finset.mem_filter]
        have ht' := (Finset.mem_filter.mp ht).2
        simp only [Finset.mem_insert, not_or] at ht'
        have hk_not_ins : nodes[(cyclicSucc hm_pos idx₁).1] ∉ insert nodes[t.1] P₁ := by
          rw [hnode_succ_idx₁, Finset.mem_insert, not_or]
          exact ⟨fun h ↦ ht'.1 (hnode_inj (h.symm.trans hiso_idx₀.symm)), hk_notP₁⟩
        refine ⟨idx₁, t, fun h ↦ (Finset.mem_insert.mp h).elim ht'.2.1 ht'.2.2, ?_⟩
        split_ifs with hkn
        · exact False.elim (hk_not_ins hkn)
        · rw [Finset.mem_insert, Finset.mem_singleton]
          refine Or.inr ?_
          rw [Prod.mk.injEq]
          exact ⟨hnode_succ_idx₁.symm, rfl⟩
  have hdisj : Disjoint S₀ S₁ := by
    rw [Finset.disjoint_left]
    intro p hp₀ hp₁
    simp only [S₀, Finset.mem_image] at hp₀
    simp only [S₁, Finset.mem_image] at hp₁
    obtain ⟨t₀, _, rfl⟩ := hp₀
    obtain ⟨t₁, ht₁, heq⟩ := hp₁
    have hT : insert nodes[t₁.1] P₁ = insert nodes[t₀.1] P₀ := (Prod.mk.inj heq).2
    have hin₀ : nodes[idx₁.1] ∈ insert nodes[t₀.1] P₀ :=
      Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hidx₁_mem_pred₀)
    have hin₁ : nodes[idx₁.1] ∈ insert nodes[t₁.1] P₁ := hT.symm ▸ hin₀
    have ht₁' := (Finset.mem_filter.mp ht₁).2
    simp only [Finset.mem_insert, not_or] at ht₁'
    rcases Finset.mem_insert.mp hin₁ with heq₁ | hP₁
    · exact ht₁'.2.1 (hnode_inj heq₁).symm
    · obtain ⟨j, hj, heq_j⟩ := Finset.mem_image.mp hP₁
      have hj₁ : j = idx₁ := hnode_inj heq_j
      exact notMem_cyclicPredIndices idx₁ (hj₁ ▸ hj)
  have hcard₀ : S₀.card = halfLoad K := by
    have hinj₀ : Set.InjOn (fun t : Fin nodes.length ↦ (k, insert nodes[t.1] P₀)) rem₀ := by
      intro t₁ ht₁ t₂ _ h
      have hT : insert nodes[t₁.1] P₀ = insert nodes[t₂.1] P₀ := (Prod.mk.inj h).2
      have ht₁_notP : nodes[t₁.1] ∉ P₀ := by
        simp only [P₀, Finset.mem_image]
        rintro ⟨j, hj, heq⟩
        have hjt : j = t₁ := hnode_inj heq
        subst hjt
        exact (Finset.mem_filter.mp (Finset.mem_coe.mp ht₁)).2 (Finset.mem_insert_of_mem hj)
      rcases Finset.mem_insert.mp (hT ▸ Finset.mem_insert_self _ _) with heq | hP
      · exact hnode_inj heq
      · exact False.elim (ht₁_notP hP)
    rw [Finset.card_image_of_injOn hinj₀]
    have hrem : rem₀ =
        Finset.univ \ insert idx₀ (cyclicPredIndices nodes.length (halfLoad K) idx₀) := by
      ext t; simp [rem₀]
    have hcard_ins :
        (insert idx₀ (cyclicPredIndices nodes.length (halfLoad K) idx₀)).card = halfLoad K := by
      rw [Finset.card_insert_of_notMem (notMem_cyclicPredIndices idx₀),
        card_cyclicPredIndices (by omega) hm_eq idx₀]
      omega
    rw [hrem, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
      Fintype.card_fin, hcard_ins]
    omega
  have hcard₁ : S₁.card = halfLoad K - 1 := by
    have hinj₁ : Set.InjOn (fun t : Fin nodes.length ↦ (k, insert nodes[t.1] P₁)) rem₁ := by
      intro t₁ ht₁ t₂ _ h
      have hT : insert nodes[t₁.1] P₁ = insert nodes[t₂.1] P₁ := (Prod.mk.inj h).2
      have ht₁_notP : nodes[t₁.1] ∉ P₁ := by
        simp only [P₁, Finset.mem_image]
        rintro ⟨j, hj, heq⟩
        have hjt : j = t₁ := hnode_inj heq
        subst hjt
        have ht₁' := (Finset.mem_filter.mp (Finset.mem_coe.mp ht₁)).2
        exact ht₁' (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hj))
      rcases Finset.mem_insert.mp (hT ▸ Finset.mem_insert_self _ _) with heq | hP
      · exact hnode_inj heq
      · exact False.elim (ht₁_notP hP)
    rw [Finset.card_image_of_injOn hinj₁]
    have hrem : rem₁ = Finset.univ \
        insert idx₀ (insert idx₁ (cyclicPredIndices nodes.length (halfLoad K) idx₁)) := by
      ext t; simp [rem₁]
    have hnot₀ : idx₀ ∉ insert idx₁ (cyclicPredIndices nodes.length (halfLoad K) idx₁) := by
      simp [hidx₀_ne_idx₁, hidx₀_notMem_pred₁]
    have hcard_ins :
        (insert idx₀ (insert idx₁ (cyclicPredIndices nodes.length (halfLoad K) idx₁))).card =
          halfLoad K + 1 := by
      rw [Finset.card_insert_of_notMem hnot₀,
        Finset.card_insert_of_notMem (notMem_cyclicPredIndices idx₁),
        card_cyclicPredIndices (by omega) hm_eq idx₁]
      omega
    rw [hrem, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
      Fintype.card_fin, hcard_ins]
    omega
  rw [hfilter, Finset.card_union_of_disjoint hdisj, hcard₀, hcard₁]
  omega

/-- Unified per-column message count in Algorithm 1: $\mathsf{r}$ when $\mathsf{K}$ is even and
$\mathsf{K} - 2$ when $\mathsf{K}$ is odd. -/
@[expose]
def colCount (K : ℕ) : ℕ :=
  if Even K then halfLoad K else K - 2

lemma colCount_of_even {K : ℕ} (hK : Even K) : colCount K = halfLoad K := by
  simp [colCount, hK]

lemma colCount_of_odd {K : ℕ} (hK : Odd K) : colCount K = K - 2 := by
  simp [colCount, Nat.not_even_iff_odd.mpr hK]

theorem card_precodingPairs_col {K : ℕ} (hK : 5 ≤ K) {L : Finset (Fin K)}
    (hL : L ∈ rSubsets K (interfCard K)) {k : Fin K} (hk : k ∉ L) :
    ((precodingPairs K L).filter fun p ↦ p.1 = k).card = colCount K := by
  rcases Nat.even_or_odd K with heven | hodd
  · rw [colCount_of_even heven]
    exact card_precodingPairs_col_of_even hK heven hL hk
  · rw [colCount_of_odd hodd]
    exact card_precodingPairs_col_of_odd hK hodd hL hk

theorem card_precodingPairs {K : ℕ} (hK : 5 ≤ K) {L : Finset (Fin K)}
    (hL : L ∈ rSubsets K (interfCard K)) :
    (precodingPairs K L).card = 2 * halfLoad K * colCount K := by
  have hpart : precodingPairs K L =
      (activeNodes L).biUnion fun k ↦ (precodingPairs K L).filter fun p ↦ p.1 = k := by
    ext p
    simp only [Finset.mem_biUnion, Finset.mem_filter, mem_activeNodes_iff]
    constructor
    · intro hp
      exact ⟨p.1, (mem_precodingPairs_valid hK hL hp).1, hp, rfl⟩
    · rintro ⟨_, _, hp, _⟩
      exact hp
  rw [hpart, Finset.card_biUnion]
  · calc
      (∑ k ∈ activeNodes L, ((precodingPairs K L).filter fun p ↦ p.1 = k).card)
          = ∑ _k ∈ activeNodes L, colCount K := by
            refine Finset.sum_congr rfl fun k hk ↦ ?_
            exact card_precodingPairs_col hK hL (mem_activeNodes_iff.mp hk)
      _ = (activeNodes L).card * colCount K := by simp
      _ = 2 * halfLoad K * colCount K := by rw [card_activeNodes hL]
  · intro k₁ _ k₂ _ hne
    exact Finset.disjoint_left.mpr fun p hp₁ hp₂ ↦
      hne ((Finset.mem_filter.mp hp₁).2.symm.trans (Finset.mem_filter.mp hp₂).2)

end Papers.arxiv_2601_11844
