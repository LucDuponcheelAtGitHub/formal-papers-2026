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

public import Papers.arxiv_2601_11844.CoopChannelDefs
public import Papers.arxiv_2601_11844.PrecodingAssignment

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Section V Subsystem Message Sets, Hockey-Stick Cardinalities, and Permutation Symmetry

Combinatorial structure for the non-cooperative sub-IVA converse in Section V of Bi and Wigger
(`arXiv:2601.11844v1`). Parameterizes the subsystem message sets
$\mathcal{V}^{\mathrm{Rx}}$, $\mathcal{V}^{\mathrm{Tx}, i}$, $\mathcal{V}^{\mathrm{Tx}}$, and
$\mathcal{V} = \mathcal{V}^{\mathrm{Rx}} \cup \mathcal{V}^{\mathrm{Tx}}$ by an arbitrary node
ordering $\sigma \in \mathfrak{S}_{\mathsf{K}}$ (`Equiv.Perm (Fin K)`), alongside the paper's
cyclic ordering `cyclicSubsysPerm` matching Lemma 2.

## Main declarations

- `rxSubIvaSet`, `txStepSubIvaSet`, `txSubIvaSet`, `subsysSubIvaSet`: subsystem sub-IVA sets
  indexed by an arbitrary node permutation $\sigma \in \mathfrak{S}_{\mathsf{K}}$.
- `cyclicSubsysPerm`, `cyclicSubsysSubIvaSet`: natural cyclic node ordering of
  $[\mathsf{K}] \setminus \{t\}$ after $j$ and Lemma 2's literal subsystem set.
- `disjoint_rxSubIvaSet_txStepSubIvaSet`, `pairwise_disjoint_txStepSubIvaSet`,
  `disjoint_rxSubIvaSet_txSubIvaSet`, `notMem_subsysSubIvaSet_of_mem`,
  `known_subIvas_mem_of_step`, `known_subIvas_subset_of_step`: pairwise disjointness and the
  sequential known-message inclusion (Eq. (39)).
- `card_subIvaIdx`, `card_rxSubIvaSet`, `card_txStepSubIvaSet`, `card_txSubIvaSet`,
  `card_subsysSubIvaSet`, `subIva_card_div_subsys_card_eq`: exact cardinalities via the
  hockey-stick identity and algebraic reduction to $\frac{\mathsf{K}(\mathsf{K}-1)\mathsf{r}}
  {(\mathsf{K}-2)\mathsf{r} + \mathsf{K} - 1}$.
- `fixed_cycle_multiplicity_not_uniform_K5_r2`: counterexample for $\mathsf{K} = 5, \mathsf{r} = 2$
  showing that the fixed cyclic order in Lemma 2 produces nonuniform multiplicities ($6$, $5$, and
  $4$) across ordered pairs $(t, j)$.
- `sum_perm_subsysSubIvaSet_eq`: exact double-counting identity over all $\mathsf{K}!$ node
  orderings $\sigma \in \mathfrak{S}_{\mathsf{K}}$ via transitive action on `SubIvaIdx K r`.

## Source correspondence

In `isit2026_ver7.tex` (`arXiv:2601.11844v1`):
- Section V, Lemma 2 (lines 786–802) and Eq. (39)
  (line 817): `rxSubIvaSet`, `txStepSubIvaSet`, `txSubIvaSet`, `subsysSubIvaSet`,
  `cyclicSubsysPerm`, `cyclicSubsysSubIvaSet`, `known_subIvas_subset_of_step`.
- Section V, Eq. (45)–line 989: `card_subIvaIdx`, `card_rxSubIvaSet`,
  `card_txStepSubIvaSet`, `card_txSubIvaSet`, `card_subsysSubIvaSet`,
  `subIva_card_div_subsys_card_eq`, `fixed_cycle_multiplicity_not_uniform_K5_r2`,
  `sum_perm_subsysSubIvaSet_eq`.

## Formalization Notes

- Section V, line 951: the justification that summing Lemma 2 over the $\mathsf{K}(\mathsf{K}-1)$
  fixed cyclic subsystems gives uniform multiplicity is incomplete
  (`fixed_cycle_multiplicity_not_uniform_K5_r2`); averaging over all $\mathsf{K}!$ node orderings
  restores exact uniformity (`sum_perm_subsysSubIvaSet_eq`).
-/

public section

namespace Papers.arxiv_2601_11844

/-! ### 1. Permutation-Parameterized Subsystem Message Sets -/

/-- Receiver-decoded sub-IVA set $\mathcal{V}^{\mathrm{Rx}}(j) = \{a^j_{u, \mathcal{T}} :
|\mathcal{T}| = \mathsf{r},\; u \in \mathcal{T},\; j \notin \mathcal{T}\}$. -/
@[expose]
def rxSubIvaSet {K r : ℕ} (j : Fin K) : Finset (SubIvaIdx K r) :=
  Finset.univ.filter fun a ↦ a.1.1 = j

lemma rxSubIvaSet_def {K r : ℕ} (j : Fin K) :
    rxSubIvaSet (r := r) j = Finset.univ.filter fun a ↦ a.1.1 = j := by
  rfl

@[simp]
lemma mem_rxSubIvaSet_iff {K r : ℕ} (j : Fin K) (a : SubIvaIdx K r) :
    a ∈ rxSubIvaSet (r := r) j ↔ a.1.1 = j := by
  simp [rxSubIvaSet]

/-- Step-`m` transmitter sub-IVA set $\mathcal{V}^{\mathrm{Tx}, \sigma(m)}(\sigma)$ consisting of
sub-IVAs intended for $\sigma(m)$ ($2 \le m$), transmitted by $\sigma(0)$, whose bundles omit
$\sigma(1), \dots, \sigma(m)$. -/
@[expose]
def txStepSubIvaSet {K r : ℕ} (σ : Equiv.Perm (Fin K)) (m : Fin K) (hm : 2 ≤ m.1) :
    Finset (SubIvaIdx K r) :=
  Finset.univ.filter fun a ↦
    a.1.1 = σ m ∧
    a.1.2.1 = σ ⟨0, by omega⟩ ∧
    ∀ s : Fin K, 1 ≤ s.1 → s.1 ≤ m.1 → σ s ∉ a.1.2.2

lemma txStepSubIvaSet_def {K r : ℕ} (σ : Equiv.Perm (Fin K)) (m : Fin K) (hm : 2 ≤ m.1) :
    txStepSubIvaSet (r := r) σ m hm = Finset.univ.filter fun a ↦
      a.1.1 = σ m ∧ a.1.2.1 = σ ⟨0, by omega⟩ ∧
      ∀ s : Fin K, 1 ≤ s.1 → s.1 ≤ m.1 → σ s ∉ a.1.2.2 := by
  rfl

@[simp]
lemma mem_txStepSubIvaSet_iff {K r : ℕ} (σ : Equiv.Perm (Fin K)) (m : Fin K) (hm : 2 ≤ m.1)
    (a : SubIvaIdx K r) :
    a ∈ txStepSubIvaSet (r := r) σ m hm ↔
      a.1.1 = σ m ∧ a.1.2.1 = σ ⟨0, by omega⟩ ∧
      ∀ s : Fin K, 1 ≤ s.1 → s.1 ≤ m.1 → σ s ∉ a.1.2.2 := by
  simp [txStepSubIvaSet]

/-- Combined transmitter sub-IVA set
$\mathcal{V}^{\mathrm{Tx}}(\sigma) =
\bigcup_{m \ge 2} \mathcal{V}^{\mathrm{Tx}, \sigma(m)}(\sigma)$. -/
@[expose]
def txSubIvaSet {K r : ℕ} (σ : Equiv.Perm (Fin K)) : Finset (SubIvaIdx K r) :=
  (Finset.univ : Finset {m : Fin K // 2 ≤ m.1}).biUnion fun m ↦
    txStepSubIvaSet σ m.1 m.2

lemma txSubIvaSet_def {K r : ℕ} (σ : Equiv.Perm (Fin K)) :
    txSubIvaSet (r := r) σ =
      (Finset.univ : Finset {m : Fin K // 2 ≤ m.1}).biUnion fun m ↦
        txStepSubIvaSet σ m.1 m.2 := by
  rfl

@[simp]
lemma mem_txSubIvaSet_iff {K r : ℕ} (σ : Equiv.Perm (Fin K)) (a : SubIvaIdx K r) :
    a ∈ txSubIvaSet (r := r) σ ↔ ∃ (m : Fin K) (hm : 2 ≤ m.1), a ∈ txStepSubIvaSet σ m hm := by
  simp [txSubIvaSet]

/-- Subsystem sub-IVA set
$\mathcal{V}(\sigma) = \mathcal{V}^{\mathrm{Rx}}(\sigma(1)) \cup \mathcal{V}^{\mathrm{Tx}}(\sigma)$
for `2 ≤ K` (empty when `K < 2`). -/
@[expose]
def subsysSubIvaSet {K r : ℕ} (σ : Equiv.Perm (Fin K)) : Finset (SubIvaIdx K r) :=
  if hK : 2 ≤ K then rxSubIvaSet (σ ⟨1, by omega⟩) ∪ txSubIvaSet σ else ∅

lemma subsysSubIvaSet_def {K r : ℕ} (σ : Equiv.Perm (Fin K)) :
    subsysSubIvaSet (r := r) σ =
      if hK : 2 ≤ K then rxSubIvaSet (σ ⟨1, by omega⟩) ∪ txSubIvaSet σ else ∅ := by
  rfl

@[simp]
lemma mem_subsysSubIvaSet_iff {K r : ℕ} (hK : 2 ≤ K) (σ : Equiv.Perm (Fin K))
    (a : SubIvaIdx K r) :
    a ∈ subsysSubIvaSet (r := r) σ ↔
      a ∈ rxSubIvaSet (σ ⟨1, by omega⟩) ∨ a ∈ txSubIvaSet σ := by
  simp [subsysSubIvaSet, hK]

lemma subsysSubIvaSet_eq_empty_of_lt_two {K r : ℕ} (hK : K < 2) (σ : Equiv.Perm (Fin K)) :
    subsysSubIvaSet (r := r) σ = ∅ := by
  have hnot : ¬ 2 ≤ K := by omega
  simp [subsysSubIvaSet, hnot]

/-! ### 2. Natural Cyclic Ordering and Lemma 2's Literal Subsystem -/

private lemma length_sortedNodes_erase {K : ℕ} (t : Fin K) :
    (sortedNodes (Finset.univ.erase t)).length = K - 1 := by
  rw [length_sortedNodes, Finset.card_erase_of_mem (Finset.mem_univ t), Finset.card_univ,
    Fintype.card_fin]

private lemma idxOf_lt_sub_one {K : ℕ} {t x : Fin K} (hxt : x ≠ t) :
    (sortedNodes (Finset.univ.erase t)).idxOf x < K - 1 := by
  rw [← length_sortedNodes_erase t, List.idxOf_lt_length_iff, mem_sortedNodes_iff]
  exact Finset.mem_erase.mpr ⟨hxt, Finset.mem_univ x⟩

private lemma mod_add_sub_cancel {M a d : ℕ} (ha : a < M) (hd : d < M) :
    ((a + d) % M + M - a) % M = d := by
  by_cases had : a + d < M
  · rw [Nat.mod_eq_of_lt had]
    have heq : a + d + M - a = d + M := by omega
    rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt hd]
  · have hlt : a + d - M < M := by omega
    have heq1 : a + d = (a + d - M) + M := by omega
    rw [heq1, Nat.add_mod_right, Nat.mod_eq_of_lt hlt]
    have heq2 : a + d - M + M - a = d := by omega
    rw [heq2, Nat.mod_eq_of_lt hd]

private lemma add_mod_sub_cancel {M a b : ℕ} (ha : a < M) (hb : b < M) :
    (a + (b + M - a) % M) % M = b := by
  by_cases hab : a ≤ b
  · have h1 : (b + M - a) % M = b - a := by
      have heq : b + M - a = (b - a) + M := by omega
      rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [h1]
    have h2 : a + (b - a) = b := by omega
    rw [h2, Nat.mod_eq_of_lt hb]
  · have h1 : (b + M - a) % M = b + M - a := Nat.mod_eq_of_lt (by omega)
    rw [h1]
    have h2 : a + (b + M - a) = b + M := by omega
    rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt hb]

/-- Natural cyclic ordering of `Fin K` placing `t` at `0`, `j` at `1`, and `2, ..., K-1` along
the increasing cyclic order of `Finset.univ.erase t` starting from `j`. -/
@[expose]
def cyclicSubsysPerm {K : ℕ} (hK : 2 ≤ K) (t j : Fin K) (hjt : j ≠ t) :
    Equiv.Perm (Fin K) :=
  let L := sortedNodes (Finset.univ.erase t)
  let posJ := L.idxOf j
  { toFun := fun m ↦
      if hm : m.1 = 0 then t
      else
        have hidx : (posJ + (m.1 - 1)) % (K - 1) < L.length := by
          rw [length_sortedNodes_erase t]
          exact Nat.mod_lt _ (by omega)
        L[(posJ + (m.1 - 1)) % (K - 1)]
    invFun := fun x ↦
      if x = t then ⟨0, by omega⟩
      else ⟨1 + (L.idxOf x + (K - 1) - posJ) % (K - 1), by
        have hmod : (L.idxOf x + (K - 1) - posJ) % (K - 1) < K - 1 := Nat.mod_lt _ (by omega)
        omega⟩
    left_inv := fun m ↦ by
      dsimp only
      by_cases hm : m.1 = 0
      · simp [hm, Fin.ext_iff]
      · simp only [hm, ↓reduceDIte]
        have hm1 : m.1 - 1 < K - 1 := by omega
        have hidx : (posJ + (m.1 - 1)) % (K - 1) < L.length := by
          rw [length_sortedNodes_erase t]
          exact Nat.mod_lt _ (by omega)
        have hmem : L[(posJ + (m.1 - 1)) % (K - 1)] ∈ Finset.univ.erase t :=
          mem_sortedNodes_iff.mp (List.getElem_mem hidx)
        have hne : L[(posJ + (m.1 - 1)) % (K - 1)] ≠ t := (Finset.mem_erase.mp hmem).1
        simp only [hne, ↓reduceIte, Fin.ext_iff]
        rw [(nodup_sortedNodes (Finset.univ.erase t)).idxOf_getElem]
        rw [mod_add_sub_cancel (idxOf_lt_sub_one hjt) hm1]
        omega
    right_inv := fun x ↦ by
      dsimp only
      by_cases hxt : x = t
      · simp [hxt]
      · simp only [hxt, ↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, false_and, ↓reduceDIte]
        have h1 : 1 + (L.idxOf x + (K - 1) - posJ) % (K - 1) - 1 =
            (L.idxOf x + (K - 1) - posJ) % (K - 1) := by omega
        simp_rw [h1]
        have heq : (posJ + (L.idxOf x + (K - 1) - posJ) % (K - 1)) % (K - 1) = L.idxOf x :=
          add_mod_sub_cancel (idxOf_lt_sub_one hjt) (idxOf_lt_sub_one hxt)
        have hxL : x ∈ L := mem_sortedNodes_iff.mpr (Finset.mem_erase.mpr ⟨hxt, Finset.mem_univ x⟩)
        have hlen : L.idxOf x < L.length := List.idxOf_lt_length_iff.mpr hxL
        have hidx : (posJ + (L.idxOf x + (K - 1) - posJ) % (K - 1)) % (K - 1) < L.length := by
          rw [length_sortedNodes_erase t]
          exact Nat.mod_lt _ (by omega)
        have hget : L[L.idxOf x]'hlen = x := List.getElem_idxOf hlen
        exact Option.some.inj
          ((List.getElem?_eq_getElem hidx).symm.trans
            (by rw [heq, List.getElem?_eq_getElem hlen, hget])) }

@[simp]
lemma cyclicSubsysPerm_zero {K : ℕ} (hK : 2 ≤ K) (t j : Fin K) (hjt : j ≠ t) :
    cyclicSubsysPerm hK t j hjt ⟨0, by omega⟩ = t := by
  simp [cyclicSubsysPerm]

@[simp]
lemma cyclicSubsysPerm_one {K : ℕ} (hK : 2 ≤ K) (t j : Fin K) (hjt : j ≠ t) :
    cyclicSubsysPerm hK t j hjt ⟨1, by omega⟩ = j := by
  have hjL : j ∈ sortedNodes (Finset.univ.erase t) :=
    mem_sortedNodes_iff.mpr (Finset.mem_erase.mpr ⟨hjt, Finset.mem_univ j⟩)
  have hjidx : (sortedNodes (Finset.univ.erase t)).idxOf j < K - 1 := idxOf_lt_sub_one hjt
  have hjlen : (sortedNodes (Finset.univ.erase t)).idxOf j <
      (sortedNodes (Finset.univ.erase t)).length := List.idxOf_lt_length_iff.mpr hjL
  simp only [cyclicSubsysPerm, Equiv.coe_fn_mk, one_ne_zero, ↓reduceDIte, Nat.sub_self, add_zero,
    Nat.mod_eq_of_lt hjidx]
  exact List.getElem_idxOf hjlen

/-- Lemma 2's cyclic subsystem message set $\mathcal{V}(t, j)$ for distinct
$t, j \in \mathrm{Fin}\;K$. -/
@[expose]
def cyclicSubsysSubIvaSet {K r : ℕ} (hK : 2 ≤ K) (t j : Fin K) (hjt : j ≠ t) :
    Finset (SubIvaIdx K r) :=
  subsysSubIvaSet (cyclicSubsysPerm hK t j hjt)

lemma cyclicSubsysSubIvaSet_def {K r : ℕ} (hK : 2 ≤ K) (t j : Fin K) (hjt : j ≠ t) :
    cyclicSubsysSubIvaSet (r := r) hK t j hjt =
      subsysSubIvaSet (cyclicSubsysPerm hK t j hjt) := by
  rfl

lemma mem_cyclicSubsysSubIvaSet_iff {K r : ℕ} (hK : 2 ≤ K) (t j : Fin K) (hjt : j ≠ t)
    (a : SubIvaIdx K r) :
    a ∈ cyclicSubsysSubIvaSet hK t j hjt ↔
      a.1.1 = j ∨ ∃ m : Fin K, 2 ≤ m.1 ∧
        a.1.1 = cyclicSubsysPerm hK t j hjt m ∧ a.1.2.1 = t ∧
        ∀ s : Fin K, 1 ≤ s.1 → s.1 ≤ m.1 → cyclicSubsysPerm hK t j hjt s ∉ a.1.2.2 := by
  rw [cyclicSubsysSubIvaSet_def, mem_subsysSubIvaSet_iff hK, mem_rxSubIvaSet_iff,
    cyclicSubsysPerm_one, mem_txSubIvaSet_iff]
  constructor
  · rintro (h | ⟨m, hm, hm'⟩)
    · exact Or.inl h
    · rw [mem_txStepSubIvaSet_iff, cyclicSubsysPerm_zero] at hm'
      exact Or.inr ⟨m, hm, hm'⟩
  · rintro (h | ⟨m, hm, h1, h2, h3⟩)
    · exact Or.inl h
    · exact Or.inr ⟨m, hm, (mem_txStepSubIvaSet_iff _ _ _ _).mpr ⟨h1, by simpa, h3⟩⟩

/-! ### 3. Disjointness and Known-Message Inclusion -/

lemma disjoint_rxSubIvaSet_txStepSubIvaSet {K r : ℕ} (hK : 2 ≤ K) (σ : Equiv.Perm (Fin K))
    (m : Fin K) (hm : 2 ≤ m.1) :
    Disjoint (rxSubIvaSet (r := r) (σ ⟨1, by omega⟩)) (txStepSubIvaSet (r := r) σ m hm) := by
  rw [Finset.disjoint_left]
  intro a ha_rx ha_tx
  rw [mem_rxSubIvaSet_iff] at ha_rx
  rw [mem_txStepSubIvaSet_iff] at ha_tx
  have hm_ne : m ≠ ⟨1, by omega⟩ := by
    intro h
    have hv := congrArg Fin.val h
    dsimp only at hv
    omega
  exact hm_ne (σ.injective (ha_tx.1.symm.trans ha_rx))

lemma pairwise_disjoint_txStepSubIvaSet {K r : ℕ} (σ : Equiv.Perm (Fin K)) :
    Set.PairwiseDisjoint (Set.univ : Set {m : Fin K // 2 ≤ m.1})
      fun m ↦ txStepSubIvaSet (r := r) σ m.1 m.2 := by
  intro m₁ _ m₂ _ hne
  rw [Function.onFun, Finset.disjoint_left]
  intro a ha₁ ha₂
  rw [mem_txStepSubIvaSet_iff] at ha₁ ha₂
  have hm : m₁.1 = m₂.1 := σ.injective (ha₁.1.symm.trans ha₂.1)
  exact hne (Subtype.ext hm)

lemma disjoint_rxSubIvaSet_txSubIvaSet {K r : ℕ} (hK : 2 ≤ K) (σ : Equiv.Perm (Fin K)) :
    Disjoint (rxSubIvaSet (r := r) (σ ⟨1, by omega⟩)) (txSubIvaSet (r := r) σ) := by
  rw [Finset.disjoint_left]
  intro a ha_rx ha_tx
  rw [mem_txSubIvaSet_iff] at ha_tx
  obtain ⟨m, hm, ha_step⟩ := ha_tx
  exact Finset.disjoint_left.mp (disjoint_rxSubIvaSet_txStepSubIvaSet hK σ m hm) ha_rx ha_step

lemma mem_txSubIvaSet_tx_eq {K r : ℕ} (hK : 2 ≤ K) {σ : Equiv.Perm (Fin K)}
    {a : SubIvaIdx K r} (ha : a ∈ txSubIvaSet σ) :
    a.1.2.1 = σ ⟨0, by omega⟩ := by
  rw [mem_txSubIvaSet_iff] at ha
  obtain ⟨m, hm, ha_step⟩ := ha
  exact ((mem_txStepSubIvaSet_iff σ m hm a).mp ha_step).2.1

lemma notMem_txSubIvaSet_of_tx_ne {K r : ℕ} (hK : 2 ≤ K) {σ : Equiv.Perm (Fin K)}
    {a : SubIvaIdx K r} (hne : a.1.2.1 ≠ σ ⟨0, by omega⟩) :
    a ∉ txSubIvaSet σ :=
  fun ha ↦ hne (mem_txSubIvaSet_tx_eq hK ha)

lemma notMem_subsysSubIvaSet_of_mem {K r : ℕ} (hK : 2 ≤ K) {σ : Equiv.Perm (Fin K)}
    {a : SubIvaIdx K r} (ha : σ ⟨1, by omega⟩ ∈ a.1.2.2) :
    a ∉ subsysSubIvaSet σ := by
  rw [mem_subsysSubIvaSet_iff hK]
  rintro (hrx | htx)
  · rw [mem_rxSubIvaSet_iff] at hrx
    exact a.2.2.2 (hrx.symm ▸ ha)
  · rw [mem_txSubIvaSet_iff] at htx
    obtain ⟨m, hm, ha_step⟩ := htx
    have hforb := ((mem_txStepSubIvaSet_iff σ m hm a).mp ha_step).2.2
    exact hforb ⟨1, by omega⟩ (by dsimp only; omega) (by dsimp only; omega) ha

/-- Sequential known-message membership (Eq. (39)): any sub-IVA stored at node `σ(m)`
($2 \le m$) either lies outside $\mathcal{V}(\sigma)$, in $\mathcal{V}^{\mathrm{Rx}}(\sigma(1))$,
or in $\mathcal{V}^{\mathrm{Tx}, \sigma(s)}(\sigma)$ for some strictly earlier step $2 \le s < m$.
-/
theorem known_subIvas_mem_of_step {K r : ℕ} (σ : Equiv.Perm (Fin K)) (m : Fin K) (hm : 2 ≤ m.1)
    {a : SubIvaIdx K r} (ha : σ m ∈ a.1.2.2) :
    a ∉ subsysSubIvaSet σ ∨
      a ∈ rxSubIvaSet (σ ⟨1, by omega⟩) ∨
      ∃ (s : Fin K) (hs : 2 ≤ s.1), s.1 < m.1 ∧ a ∈ txStepSubIvaSet σ s hs := by
  have hK : 2 ≤ K := by omega
  by_cases hsub : a ∈ subsysSubIvaSet σ
  · rw [mem_subsysSubIvaSet_iff hK] at hsub
    rcases hsub with hrx | htx
    · exact Or.inr (Or.inl hrx)
    · rw [mem_txSubIvaSet_iff] at htx
      obtain ⟨s, hs, ha_step⟩ := htx
      have hlt : s.1 < m.1 := by
        by_contra hnot
        have hle : m.1 ≤ s.1 := by omega
        exact ((mem_txStepSubIvaSet_iff σ s hs a).mp ha_step).2.2 m (by omega) hle ha
      exact Or.inr (Or.inr ⟨s, hs, hlt, ha_step⟩)
  · exact Or.inl hsub

/-- `Finset` subset form of Eq. (39). -/
theorem known_subIvas_subset_of_step {K r : ℕ} (σ : Equiv.Perm (Fin K)) (m : Fin K) (hm : 2 ≤ m.1) :
    (Finset.univ.filter fun a : SubIvaIdx K r ↦ σ m ∈ a.1.2.2) ⊆
      (Finset.univ \ subsysSubIvaSet σ) ∪ rxSubIvaSet (σ ⟨1, by omega⟩) ∪
        ((Finset.univ.filter fun s : {s : Fin K // 2 ≤ s.1} ↦ s.1.1 < m.1).biUnion
          fun s ↦ txStepSubIvaSet σ s.1 s.2) := by
  intro a ha
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
  simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_biUnion,
    Finset.mem_filter, Subtype.exists]
  rcases known_subIvas_mem_of_step σ m hm ha with hbar | hrx | ⟨s, hs, hlt, hstep⟩
  · exact Or.inl (Or.inl hbar)
  · exact Or.inl (Or.inr hrx)
  · exact Or.inr ⟨s, hs, hlt, hstep⟩

/-! ### 4. Exact Cardinalities via Hockey-Stick Identity and Ratio Simplification -/

private lemma card_sdiff_singleton_univ {K : ℕ} (T : Finset (Fin K)) :
    (Finset.univ \ T).card = K - T.card := by
  rw [Finset.card_sdiff_of_subset (Finset.subset_univ T), Finset.card_univ, Fintype.card_fin]

/-- Total sub-IVA count (Eq. (46)):
$|\mathcal{V}_{\mathrm{total}}| =
\mathsf{r} \binom{\mathsf{K}}{\mathsf{r}} (\mathsf{K} - \mathsf{r})$. -/
theorem card_subIvaIdx (K r : ℕ) :
    Fintype.card (SubIvaIdx K r) = r * Nat.choose K r * (K - r) := by
  let S := Σ (T : {T : Finset (Fin K) // T ∈ rSubsets K r}),
    {u : Fin K // u ∈ T.1} × {q : Fin K // q ∉ T.1}
  let e : SubIvaIdx K r ≃ S :=
    { toFun := fun a ↦ ⟨⟨a.1.2.2, a.2.1⟩, ⟨a.1.2.1, a.2.2.1⟩, ⟨a.1.1, a.2.2.2⟩⟩
      invFun := fun s ↦ ⟨(s.2.2.1, s.2.1.1, s.1.1), s.1.2, s.2.1.2, s.2.2.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [Fintype.card_congr e, Fintype.card_sigma]
  have hterm : ∀ T : {T : Finset (Fin K) // T ∈ rSubsets K r},
      Fintype.card ({u : Fin K // u ∈ T.1} × {q : Fin K // q ∉ T.1}) = r * (K - r) := fun T ↦ by
    have hT : T.1.card = r := mem_rSubsets_iff.mp T.2
    rw [Fintype.card_prod, Fintype.card_coe, hT]
    have hcomp : Fintype.card {q : Fin K // q ∉ T.1} = K - r := by
      have heq : Fintype.card {q : Fin K // q ∉ T.1} = (Finset.univ \ T.1).card := by
        rw [← Fintype.card_coe]
        refine Fintype.card_congr ⟨fun q ↦ ⟨q.1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, q.2⟩⟩,
          fun q ↦ ⟨q.1, (Finset.mem_sdiff.mp q.2).2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
      rw [heq, card_sdiff_singleton_univ, hT]
    rw [hcomp]
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_coe, card_rSubsets, smul_eq_mul]
  ring

/-- Receiver-decoded subsystem cardinality:
$|\mathcal{V}^{\mathrm{Rx}}(j)| = \mathsf{r} \binom{\mathsf{K}-1}{\mathsf{r}}$. -/
theorem card_rxSubIvaSet {K r : ℕ} (j : Fin K) :
    (rxSubIvaSet (r := r) j).card = r * Nat.choose (K - 1) r := by
  let S := Σ (T : {T : Finset (Fin K) // T ∈ (Finset.univ.erase j).powersetCard r}),
    {u : Fin K // u ∈ T.1}
  have heq : (rxSubIvaSet (r := r) j).card = Fintype.card S := by
    rw [← Fintype.card_coe]
    refine Fintype.card_congr
      { toFun := fun ⟨a, ha⟩ ↦
          have hT : a.1.2.2 ∈ (Finset.univ.erase j).powersetCard r := by
            rw [Finset.mem_powersetCard]
            refine ⟨Finset.subset_iff.mpr fun x hx ↦ Finset.mem_erase.mpr ?_,
              mem_rSubsets_iff.mp a.2.1⟩
            refine ⟨fun hxj ↦ a.2.2.2 ?_, Finset.mem_univ x⟩
            have hqj : a.1.1 = j := (mem_rxSubIvaSet_iff j a).mp ha
            rw [hqj, ← hxj]
            exact hx
          ⟨⟨a.1.2.2, hT⟩, ⟨a.1.2.1, a.2.2.1⟩⟩
        invFun := fun s ↦
          have hmem := Finset.mem_powersetCard.mp s.1.2
          have hjnot : j ∉ s.1.1 := fun hj ↦ (Finset.mem_erase.mp (hmem.1 hj)).1 rfl
          ⟨⟨(j, s.2.1, s.1.1), mem_rSubsets_iff.mpr hmem.2, s.2.2, hjnot⟩,
            (mem_rxSubIvaSet_iff j _).mpr rfl⟩
        left_inv := fun ⟨⟨⟨q, u, T⟩, ha⟩, hmem⟩ ↦ by
          have hq : q = j := (mem_rxSubIvaSet_iff j _).mp hmem
          subst hq
          rfl
        right_inv := fun _ ↦ rfl }
  rw [heq, Fintype.card_sigma]
  have hterm : ∀ T : {T : Finset (Fin K) // T ∈ (Finset.univ.erase j).powersetCard r},
      Fintype.card {u : Fin K // u ∈ T.1} = r := fun T ↦ by
    rw [Fintype.card_coe, (Finset.mem_powersetCard.mp T.2).2]
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_coe, Finset.card_powersetCard,
    Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  ring

/-- Step-`m` transmitter sub-IVA count:
$|\mathcal{V}^{\mathrm{Tx}, \sigma(m)}(\sigma)| = \binom{\mathsf{K}-1-m}{\mathsf{r}-1}$. -/
theorem card_txStepSubIvaSet {K r : ℕ} (hr : 1 ≤ r) (σ : Equiv.Perm (Fin K)) (m : Fin K)
    (hm : 2 ≤ m.1) :
    (txStepSubIvaSet (r := r) σ m hm).card = Nat.choose (K - 1 - m.1) (r - 1) := by
  let t := σ ⟨0, by omega⟩
  let S_rem : Finset (Fin K) := Finset.univ.filter fun x : Fin K ↦ m.1 < (σ.symm x).1
  have hS_card : S_rem.card = K - 1 - m.1 := by
    have hbij : S_rem.card = (Finset.Ico (m.1 + 1) K).card := by
      refine Finset.card_bij (fun x _ ↦ (σ.symm x).1) ?_ ?_ ?_
      · intro x hx
        rw [Finset.mem_filter] at hx
        exact Finset.mem_Ico.mpr ⟨hx.2, (σ.symm x).2⟩
      · intro x₁ _ x₂ _ h
        exact σ.symm.injective (Fin.ext h)
      · intro v hv
        rw [Finset.mem_Ico] at hv
        refine ⟨σ ⟨v, hv.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
        · simp only [Equiv.symm_apply_apply]
          omega
        · simp
    rw [hbij, Nat.card_Ico]
    omega
  have hcard_bij : (txStepSubIvaSet (r := r) σ m hm).card =
      (S_rem.powersetCard (r - 1)).card := by
    refine Finset.card_bij (fun a _ ↦ a.1.2.2.erase t) ?_ ?_ ?_
    · intro a ha
      obtain ⟨hq, hu, hforb⟩ := (mem_txStepSubIvaSet_iff σ m hm a).mp ha
      rw [Finset.mem_powersetCard]
      refine ⟨Finset.subset_iff.mpr fun x hx ↦ ?_, ?_⟩
      · rw [Finset.mem_erase] at hx
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ x, ?_⟩
        by_contra hnot
        have hle : (σ.symm x).1 ≤ m.1 := by omega
        rcases Nat.eq_zero_or_pos (σ.symm x).1 with h0 | hpos
        · have hx0 : x = t := by
            have hfin : σ.symm x = ⟨0, by omega⟩ := Fin.ext h0
            simpa [t] using congrArg σ hfin
          exact hx.1 hx0
        · exact hforb (σ.symm x) hpos hle (by simpa using hx.2)
      · have htu : t ∈ a.1.2.2 := by dsimp only [t]; rw [← hu]; exact a.2.2.1
        rw [Finset.card_erase_of_mem htu, mem_rSubsets_iff.mp a.2.1]
    · intro a₁ ha₁ a₂ ha₂ heq
      obtain ⟨hq₁, hu₁, _⟩ := (mem_txStepSubIvaSet_iff σ m hm a₁).mp ha₁
      obtain ⟨hq₂, hu₂, _⟩ := (mem_txStepSubIvaSet_iff σ m hm a₂).mp ha₂
      have ht₁ : t ∈ a₁.1.2.2 := by dsimp only [t]; rw [← hu₁]; exact a₁.2.2.1
      have ht₂ : t ∈ a₂.1.2.2 := by dsimp only [t]; rw [← hu₂]; exact a₂.2.2.1
      have hT : a₁.1.2.2 = a₂.1.2.2 := by
        rw [← Finset.insert_erase ht₁, ← Finset.insert_erase ht₂, heq]
      exact Subtype.ext (Prod.ext (hq₁.trans hq₂.symm) (Prod.ext (hu₁.trans hu₂.symm) hT))
    · intro T' hT'
      rw [Finset.mem_powersetCard] at hT'
      have ht_not : t ∉ T' := by
        intro hmem
        have hgt := (Finset.mem_filter.mp (hT'.1 hmem)).2
        simp [t] at hgt
      have hqm_not : σ m ∉ insert t T' := by
        rw [Finset.mem_insert]
        rintro (heq | hmem)
        · have hm0 : m = ⟨0, by omega⟩ := σ.injective heq
          have hv := congrArg Fin.val hm0
          dsimp only at hv
          omega
        · have hgt := (Finset.mem_filter.mp (hT'.1 hmem)).2
          simp at hgt
      have hcard : (insert t T').card = r := by
        rw [Finset.card_insert_of_notMem ht_not, hT'.2]
        omega
      let a : SubIvaIdx K r :=
        ⟨(σ m, t, insert t T'), mem_rSubsets_iff.mpr hcard, Finset.mem_insert_self t T', hqm_not⟩
      refine ⟨a, (mem_txStepSubIvaSet_iff σ m hm a).mpr ⟨rfl, rfl, ?_⟩, ?_⟩
      · intro s hs1 hsm hmem
        rw [Finset.mem_insert] at hmem
        rcases hmem with heq | hmem
        · have hs0 : s = ⟨0, by omega⟩ := σ.injective heq
          have hv := congrArg Fin.val hs0
          dsimp only at hv
          omega
        · have hgt := (Finset.mem_filter.mp (hT'.1 hmem)).2
          simp only [Equiv.symm_apply_apply] at hgt
          omega
      · exact Finset.erase_insert ht_not
  rw [hcard_bij, Finset.card_powersetCard, hS_card]

private lemma sum_range_choose_eq (n k : ℕ) :
    ∑ j ∈ Finset.range n, Nat.choose j k = Nat.choose n (k + 1) := by
  induction n with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ, ih, add_comm, ← Nat.choose_succ_succ]

/-- Transmitter-side subsystem cardinality via the hockey-stick identity (line 975):
$|\mathcal{V}^{\mathrm{Tx}}(\sigma)| = \binom{\mathsf{K}-2}{\mathsf{r}}$. -/
theorem card_txSubIvaSet {K r : ℕ} (hK : 2 ≤ K) (hr : 1 ≤ r) (σ : Equiv.Perm (Fin K)) :
    (txSubIvaSet (r := r) σ).card = Nat.choose (K - 2) r := by
  rw [txSubIvaSet_def, Finset.card_biUnion]
  · simp_rw [card_txStepSubIvaSet hr]
    have hbij : (∑ m : {m : Fin K // 2 ≤ m.1}, Nat.choose (K - 1 - m.1) (r - 1)) =
        ∑ j ∈ Finset.range (K - 2), Nat.choose j (r - 1) := by
      refine Finset.sum_bij (fun m _ ↦ K - 1 - m.1.1) ?_ ?_ ?_ ?_
      · intro m _
        exact Finset.mem_range.mpr (by omega)
      · intro m₁ _ m₂ _ h
        exact Subtype.ext (Fin.ext (by omega))
      · intro j hj
        rw [Finset.mem_range] at hj
        refine ⟨⟨⟨K - 1 - j, by omega⟩, by dsimp only; omega⟩, Finset.mem_univ _, ?_⟩
        dsimp only
        omega
      · intro _ _; rfl
    rw [hbij, sum_range_choose_eq, Nat.sub_add_cancel hr]
  · intro m₁ _ m₂ _ hne
    exact pairwise_disjoint_txStepSubIvaSet σ (Set.mem_univ m₁) (Set.mem_univ m₂) hne

/-- Combined subsystem cardinality (Eq. (50)):
$|\mathcal{V}(\sigma)| = \binom{\mathsf{K}-2}{\mathsf{r}} +
\mathsf{r} \binom{\mathsf{K}-1}{\mathsf{r}}$. -/
theorem card_subsysSubIvaSet {K r : ℕ} (hK : 2 ≤ K) (hr : 1 ≤ r) (σ : Equiv.Perm (Fin K)) :
    (subsysSubIvaSet (r := r) σ).card = Nat.choose (K - 2) r + r * Nat.choose (K - 1) r := by
  simp only [subsysSubIvaSet, hK, ↓reduceDIte]
  rw [Finset.card_union_of_disjoint (disjoint_rxSubIvaSet_txSubIvaSet hK σ),
    card_rxSubIvaSet, card_txSubIvaSet hK hr σ, add_comm]

private lemma choose_mul_sub_eq_mul_choose (m r : ℕ) :
    Nat.choose (m + 1) r * (m + 1 - r) = (m + 1) * Nat.choose m r := by
  by_cases hrm : r ≤ m
  · have hpos : 0 < Nat.factorial r * Nat.factorial (m - r) :=
      Nat.mul_pos (Nat.factorial_pos r) (Nat.factorial_pos (m - r))
    refine Nat.mul_right_cancel hpos ?_
    have h1 : m + 1 - r = (m - r) + 1 := by omega
    calc
      Nat.choose (m + 1) r * (m + 1 - r) * (Nat.factorial r * Nat.factorial (m - r))
          = Nat.choose (m + 1) r * Nat.factorial r * ((m - r + 1) * Nat.factorial (m - r)) := by
            rw [h1]; ring
      _ = Nat.choose (m + 1) r * Nat.factorial r * Nat.factorial (m + 1 - r) := by
            rw [← Nat.factorial_succ (m - r), h1]
      _ = Nat.factorial (m + 1) := Nat.choose_mul_factorial_mul_factorial (by omega)
      _ = (m + 1) * Nat.factorial m := Nat.factorial_succ m
      _ = (m + 1) * (Nat.choose m r * Nat.factorial r * Nat.factorial (m - r)) := by
            rw [Nat.choose_mul_factorial_mul_factorial hrm]
      _ = (m + 1) * Nat.choose m r * (Nat.factorial r * Nat.factorial (m - r)) := by ring
  · have hcase : r = m + 1 ∨ m + 1 < r := by omega
    rcases hcase with rfl | hgt
    · simp
    · simp [Nat.choose_eq_zero_of_lt hgt, Nat.choose_eq_zero_of_lt (by omega : m < r)]

/-- Closed-form ratio simplification (Eq. (45)–line 988, `isit2026_ver7.tex:956–988`):
$\frac{|\mathcal{V}_{\mathrm{total}}|}{|\mathcal{V}|} =
\frac{\mathsf{K}(\mathsf{K}-1)\mathsf{r}}{(\mathsf{K}-2)\mathsf{r} + \mathsf{K} - 1}$. -/
theorem subIva_card_div_subsys_card_eq {K r : ℕ} (hK : 3 ≤ K) (hrK : r < K) :
    ((r * Nat.choose K r * (K - r) : ℕ) : ℝ) /
        ((Nat.choose (K - 2) r + r * Nat.choose (K - 1) r : ℕ) : ℝ) =
      ((K : ℝ) * ((K : ℝ) - 1) * (r : ℝ)) / (((K : ℝ) - 2) * (r : ℝ) + (K : ℝ) - 1) := by
  have hc_pos : 0 < Nat.choose (K - 1) r := Nat.choose_pos (by omega)
  have hc_posR : (0 : ℝ) < (Nat.choose (K - 1) r : ℝ) := by exact_mod_cast hc_pos
  have hK1 : K = (K - 1) + 1 := by omega
  have hK2 : K - 1 = (K - 2) + 1 := by omega
  have hnum_nat : r * Nat.choose K r * (K - r) = K * r * Nat.choose (K - 1) r := by
    have hmul := choose_mul_sub_eq_mul_choose (K - 1) r
    rw [← hK1] at hmul
    calc
      r * Nat.choose K r * (K - r) = r * (Nat.choose K r * (K - r)) := by ring
      _ = r * (K * Nat.choose (K - 1) r) := by rw [hmul]
      _ = K * r * Nat.choose (K - 1) r := by ring
  have hden_nat : (K - 1) * (Nat.choose (K - 2) r + r * Nat.choose (K - 1) r) =
      ((K - 2) * r + K - 1) * Nat.choose (K - 1) r := by
    have hmul := choose_mul_sub_eq_mul_choose (K - 2) r
    rw [← hK2] at hmul
    rw [mul_add, ← hmul]
    have hlin : Nat.choose (K - 1) r * (K - 1 - r) + (K - 1) * (r * Nat.choose (K - 1) r) =
        ((K - 1 - r) + (K - 1) * r) * Nat.choose (K - 1) r := by ring
    rw [hlin]
    have harith : K - 1 - r + (K - 1) * r = (K - 2) * r + K - 1 := by
      have h1 : (K - 1) * r = (K - 2) * r + r := by
        rw [show K - 1 = (K - 2) + 1 by omega, add_mul, one_mul]
      rw [h1]
      omega
    rw [harith]
  have hnumR : ((r * Nat.choose K r * (K - r) : ℕ) : ℝ) =
      (K : ℝ) * (r : ℝ) * (Nat.choose (K - 1) r : ℝ) := by exact_mod_cast hnum_nat
  have hdenR : ((K : ℝ) - 1) * ((Nat.choose (K - 2) r + r * Nat.choose (K - 1) r : ℕ) : ℝ) =
      (((K : ℝ) - 2) * (r : ℝ) + (K : ℝ) - 1) * (Nat.choose (K - 1) r : ℝ) := by
    have h1 : (((K - 1) * (Nat.choose (K - 2) r + r * Nat.choose (K - 1) r) : ℕ) : ℝ) =
        ((((K - 2) * r + K - 1) * Nat.choose (K - 1) r : ℕ) : ℝ) := by exact_mod_cast hden_nat
    push_cast [show 1 ≤ K by omega, show 2 ≤ K by omega,
      show 1 ≤ (K - 2) * r + K by nlinarith] at h1 ⊢
    exact h1
  have hK1_pos : (0 : ℝ) < (K : ℝ) - 1 := by
    have : (3 : ℝ) ≤ K := by exact_mod_cast hK
    linarith
  have hd1_pos : (0 : ℝ) < ((Nat.choose (K - 2) r + r * Nat.choose (K - 1) r : ℕ) : ℝ) := by
    have hmul_pos : (0 : ℝ) < ((K : ℝ) - 1) *
        ((Nat.choose (K - 2) r + r * Nat.choose (K - 1) r : ℕ) : ℝ) := by
      rw [hdenR]
      have hK2_nonneg : (0 : ℝ) ≤ (K : ℝ) - 2 := by
        have : (3 : ℝ) ≤ K := by exact_mod_cast hK
        linarith
      have hr_nonneg : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
      have hfac_pos : 0 < ((K : ℝ) - 2) * (r : ℝ) + (K : ℝ) - 1 := by nlinarith
      exact mul_pos hfac_pos hc_posR
    exact (mul_pos_iff_of_pos_left hK1_pos).mp hmul_pos
  have hd2_pos : (0 : ℝ) < ((K : ℝ) - 2) * (r : ℝ) + (K : ℝ) - 1 := by
    have : (3 : ℝ) ≤ K := by exact_mod_cast hK
    have hr_nonneg : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
    nlinarith
  rw [div_eq_div_iff hd1_pos.ne' hd2_pos.ne', hnumR]
  have hcross : (K : ℝ) * (r : ℝ) * (Nat.choose (K - 1) r : ℝ) *
        (((K : ℝ) - 2) * (r : ℝ) + (K : ℝ) - 1) =
      (K : ℝ) * ((K : ℝ) - 1) * (r : ℝ) *
        ((Nat.choose (K - 2) r + r * Nat.choose (K - 1) r : ℕ) : ℝ) := by
    calc
      (K : ℝ) * (r : ℝ) * (Nat.choose (K - 1) r : ℝ) *
          (((K : ℝ) - 2) * (r : ℝ) + (K : ℝ) - 1)
          = (K : ℝ) * (r : ℝ) *
              ((((K : ℝ) - 2) * (r : ℝ) + (K : ℝ) - 1) * (Nat.choose (K - 1) r : ℝ)) := by ring
      _ = (K : ℝ) * (r : ℝ) *
            (((K : ℝ) - 1) * ((Nat.choose (K - 2) r + r * Nat.choose (K - 1) r : ℕ) : ℝ)) := by
            rw [← hdenR]
      _ = (K : ℝ) * ((K : ℝ) - 1) * (r : ℝ) *
            ((Nat.choose (K - 2) r + r * Nat.choose (K - 1) r : ℕ) : ℝ) := by ring
  exact hcross

/-! ### 5. Fixed-Cycle Counterexample (L952) and Permutation-Averaged Double Counting -/

/-- Counterexample for $\mathsf{K} = 5, \mathsf{r} = 2$ showing that summing Lemma 2 over the $20$
fixed cyclic subsystems `cyclicSubsysSubIvaSet` yields nonuniform multiplicities ($6$, $5$, and $4$
respectively on `(3, 0, {0, 4})`, `(3, 0, {0, 1})`, and `(3, 0, {0, 2})`, corresponding to
$a^4_{1,\{1,5\}}$, $a^4_{1,\{1,2\}}$, and $a^4_{1,\{1,3\}}$ in 1-indexed notation). -/
theorem fixed_cycle_multiplicity_not_uniform_K5_r2 :
    ∃ (a₁ a₂ a₃ : SubIvaIdx 5 2),
      a₁.1 = (3, 0, ({0, 4} : Finset (Fin 5))) ∧
      a₂.1 = (3, 0, ({0, 1} : Finset (Fin 5))) ∧
      a₃.1 = (3, 0, ({0, 2} : Finset (Fin 5))) ∧
      (∑ t : Fin 5, ∑ j : Fin 5,
        if hjt : j ≠ t then
          if a₁ ∈ cyclicSubsysSubIvaSet (by omega) t j hjt then (1 : ℕ) else 0
        else 0) = 6 ∧
      (∑ t : Fin 5, ∑ j : Fin 5,
        if hjt : j ≠ t then
          if a₂ ∈ cyclicSubsysSubIvaSet (by omega) t j hjt then (1 : ℕ) else 0
        else 0) = 5 ∧
      (∑ t : Fin 5, ∑ j : Fin 5,
        if hjt : j ≠ t then
          if a₃ ∈ cyclicSubsysSubIvaSet (by omega) t j hjt then (1 : ℕ) else 0
        else 0) = 4 := by
  let a₁ : SubIvaIdx 5 2 :=
    ⟨(3, 0, ({0, 4} : Finset (Fin 5))), mem_rSubsets_iff.mpr (by decide), by decide, by decide⟩
  let a₂ : SubIvaIdx 5 2 :=
    ⟨(3, 0, ({0, 1} : Finset (Fin 5))), mem_rSubsets_iff.mpr (by decide), by decide, by decide⟩
  let a₃ : SubIvaIdx 5 2 :=
    ⟨(3, 0, ({0, 2} : Finset (Fin 5))), mem_rSubsets_iff.mpr (by decide), by decide, by decide⟩
  refine ⟨a₁, a₂, a₃, rfl, rfl, rfl, ?_, ?_, ?_⟩ <;>
  · simp only [mem_cyclicSubsysSubIvaSet_iff (K := 5) (r := 2) (by omega)]
    decide

private def permSubIva {K r : ℕ} (τ : Equiv.Perm (Fin K)) (a : SubIvaIdx K r) :
    SubIvaIdx K r :=
  ⟨(τ a.1.1, τ a.1.2.1, a.1.2.2.image τ),
    mem_rSubsets_iff.mpr ((Finset.card_image_of_injective _ τ.injective).trans
      (mem_rSubsets_iff.mp a.2.1)),
    Finset.mem_image_of_mem τ a.2.2.1,
    fun hmem ↦ by
      obtain ⟨x, hx, heq⟩ := Finset.mem_image.mp hmem
      exact a.2.2.2 (τ.injective heq ▸ hx)⟩

private lemma mem_subsysSubIvaSet_permSubIva_mul {K r : ℕ} (hK : 2 ≤ K)
    (τ σ : Equiv.Perm (Fin K)) (a : SubIvaIdx K r) :
    permSubIva τ a ∈ subsysSubIvaSet (τ * σ) ↔ a ∈ subsysSubIvaSet σ := by
  simp only [mem_subsysSubIvaSet_iff hK, mem_rxSubIvaSet_iff, mem_txSubIvaSet_iff,
    mem_txStepSubIvaSet_iff, permSubIva, Equiv.Perm.mul_apply]
  constructor
  · rintro (h | ⟨m, hm, h1, h2, h3⟩)
    · exact Or.inl (τ.injective h)
    · refine Or.inr ⟨m, hm, τ.injective h1, τ.injective h2, fun s hs1 hsm hs ↦ ?_⟩
      exact h3 s hs1 hsm (Finset.mem_image_of_mem τ hs)
  · rintro (h | ⟨m, hm, h1, h2, h3⟩)
    · exact Or.inl (congrArg τ h)
    · refine Or.inr ⟨m, hm, congrArg τ h1, congrArg τ h2, fun s hs1 hsm hmem ↦ ?_⟩
      obtain ⟨x, hx, heq⟩ := Finset.mem_image.mp hmem
      exact h3 s hs1 hsm (τ.injective heq ▸ hx)

private lemma exists_permSubIva_eq {K r : ℕ} (a₁ a₂ : SubIvaIdx K r) :
    ∃ τ : Equiv.Perm (Fin K), permSubIva τ a₁ = a₂ := by
  classical
  let q₁ := a₁.1.1; let u₁ := a₁.1.2.1; let T₁ := a₁.1.2.2
  let q₂ := a₂.1.1; let u₂ := a₂.1.2.1; let T₂ := a₂.1.2.2
  have hT_card : (T₁.erase u₁).card = (T₂.erase u₂).card := by
    rw [Finset.card_erase_of_mem a₁.2.2.1, Finset.card_erase_of_mem a₂.2.2.1,
      mem_rSubsets_iff.mp a₁.2.1, mem_rSubsets_iff.mp a₂.2.1]
  have hR_card : (Finset.univ \ insert q₁ T₁).card = (Finset.univ \ insert q₂ T₂).card := by
    rw [card_sdiff_singleton_univ, card_sdiff_singleton_univ,
      Finset.card_insert_of_notMem a₁.2.2.2, Finset.card_insert_of_notMem a₂.2.2.2,
      mem_rSubsets_iff.mp a₁.2.1, mem_rSubsets_iff.mp a₂.2.1]
  let eT : ↥(T₁.erase u₁) ≃ ↥(T₂.erase u₂) :=
    Fintype.equivOfCardEq (by simpa only [Fintype.card_coe] using hT_card)
  let eR : ↥(Finset.univ \ insert q₁ T₁) ≃ ↥(Finset.univ \ insert q₂ T₂) :=
    Fintype.equivOfCardEq (by simpa only [Fintype.card_coe] using hR_card)
  have hqu₁ : q₁ ≠ u₁ := fun h ↦ a₁.2.2.2 (by dsimp only [q₁, u₁] at h; rw [h]; exact a₁.2.2.1)
  have hqu₂ : q₂ ≠ u₂ := fun h ↦ a₂.2.2.2 (by dsimp only [q₂, u₂] at h; rw [h]; exact a₂.2.2.1)
  let toF : Fin K → Fin K := fun x ↦
    if x = q₁ then q₂
    else if x = u₁ then u₂
    else if hx : x ∈ T₁.erase u₁ then (eT ⟨x, hx⟩).1
    else if hx' : x ∈ Finset.univ \ insert q₁ T₁ then (eR ⟨x, hx'⟩).1
    else x
  let invF : Fin K → Fin K := fun y ↦
    if y = q₂ then q₁
    else if y = u₂ then u₁
    else if hy : y ∈ T₂.erase u₂ then (eT.symm ⟨y, hy⟩).1
    else if hy' : y ∈ Finset.univ \ insert q₂ T₂ then (eR.symm ⟨y, hy'⟩).1
    else y
  have hleft : Function.LeftInverse invF toF := fun x ↦ by
    dsimp only [toF, invF]
    by_cases h1 : x = q₁
    · simp [h1]
    · by_cases h2 : x = u₁
      · subst h2
        simp [h1, hqu₂.symm]
      · by_cases h3 : x ∈ T₁.erase u₁
        · have hy := (eT ⟨x, h3⟩).2
          have hy_q : (eT ⟨x, h3⟩).1 ≠ q₂ := fun h ↦
            a₂.2.2.2 (by change q₂ ∈ T₂; rw [← h]; exact (Finset.mem_erase.mp hy).2)
          have hy_u : (eT ⟨x, h3⟩).1 ≠ u₂ := (Finset.mem_erase.mp hy).1
          simp [h1, h2, h3, hy_q, hy_u, hy]
        · have h4 : x ∈ Finset.univ \ insert q₁ T₁ := by
            rw [Finset.mem_sdiff, Finset.mem_insert, not_or]
            exact ⟨Finset.mem_univ _, h1, fun hxT ↦ h3 (Finset.mem_erase.mpr ⟨h2, hxT⟩)⟩
          have hy := (eR ⟨x, h4⟩).2
          have hnot_ins := (Finset.mem_sdiff.mp hy).2
          rw [Finset.mem_insert, not_or] at hnot_ins
          have hy_q : (eR ⟨x, h4⟩).1 ≠ q₂ := hnot_ins.1
          have hy_u : (eR ⟨x, h4⟩).1 ≠ u₂ := fun h ↦
            hnot_ins.2 (by rw [h]; exact a₂.2.2.1)
          have hy_T : (eR ⟨x, h4⟩).1 ∉ T₂.erase u₂ := fun h ↦
            hnot_ins.2 (Finset.mem_erase.mp h).2
          simp [h1, h2, h3, h4, hy_q, hy_u, hy_T, hy]
  have hright : Function.RightInverse invF toF := fun y ↦ by
    dsimp only [toF, invF]
    by_cases h1 : y = q₂
    · simp [h1]
    · by_cases h2 : y = u₂
      · subst h2
        simp [h1, hqu₁.symm]
      · by_cases h3 : y ∈ T₂.erase u₂
        · have hx := (eT.symm ⟨y, h3⟩).2
          have hx_q : (eT.symm ⟨y, h3⟩).1 ≠ q₁ := fun h ↦
            a₁.2.2.2 (by change q₁ ∈ T₁; rw [← h]; exact (Finset.mem_erase.mp hx).2)
          have hx_u : (eT.symm ⟨y, h3⟩).1 ≠ u₁ := (Finset.mem_erase.mp hx).1
          simp [h1, h2, h3, hx_q, hx_u, hx]
        · have h4 : y ∈ Finset.univ \ insert q₂ T₂ := by
            rw [Finset.mem_sdiff, Finset.mem_insert, not_or]
            exact ⟨Finset.mem_univ _, h1, fun hyT ↦ h3 (Finset.mem_erase.mpr ⟨h2, hyT⟩)⟩
          have hx := (eR.symm ⟨y, h4⟩).2
          have hnot_ins := (Finset.mem_sdiff.mp hx).2
          rw [Finset.mem_insert, not_or] at hnot_ins
          have hx_q : (eR.symm ⟨y, h4⟩).1 ≠ q₁ := hnot_ins.1
          have hx_u : (eR.symm ⟨y, h4⟩).1 ≠ u₁ := fun h ↦
            hnot_ins.2 (by rw [h]; exact a₁.2.2.1)
          have hx_T : (eR.symm ⟨y, h4⟩).1 ∉ T₁.erase u₁ := fun h ↦
            hnot_ins.2 (Finset.mem_erase.mp h).2
          simp [h1, h2, h3, h4, hx_q, hx_u, hx_T, hx]
  let τ : Equiv.Perm (Fin K) := ⟨toF, invF, hleft, hright⟩
  refine ⟨τ, Subtype.ext (Prod.ext ?_ (Prod.ext ?_ ?_))⟩
  · dsimp only [permSubIva, τ, toF]
    change (if a₁.1.1 = q₁ then q₂ else _) = a₂.1.1
    simp [q₁, q₂]
  · dsimp only [permSubIva, τ, toF]
    change (if a₁.1.2.1 = q₁ then q₂ else if a₁.1.2.1 = u₁ then u₂ else _) = a₂.1.2.1
    simp [u₁, u₂, hqu₁.symm]
  · ext y
    dsimp only [permSubIva]
    rw [Finset.mem_image]
    constructor
    · rintro ⟨x, hx, rfl⟩
      by_cases hxu : x = u₁
      · subst hxu
        simp [τ, toF, u₁, u₂, hqu₁.symm, a₂.2.2.1]
      · have hxq : x ≠ q₁ := fun h ↦ a₁.2.2.2 (by change q₁ ∈ T₁; rw [← h]; exact hx)
        have hxe : x ∈ T₁.erase u₁ := Finset.mem_erase.mpr ⟨hxu, hx⟩
        have hy := (eT ⟨x, hxe⟩).2
        simp only [τ, Equiv.coe_fn_mk, toF, hxq, ↓reduceIte, hxu, ↓reduceDIte, hxe]
        exact (Finset.mem_erase.mp hy).2
    · intro hy
      by_cases hyu : y = u₂
      · subst hyu
        exact ⟨u₁, a₁.2.2.1, by simp [τ, toF, u₁, u₂, hqu₁.symm]⟩
      · have hyq : y ≠ q₂ := fun h ↦ a₂.2.2.2 (by change q₂ ∈ T₂; rw [← h]; exact hy)
        have hye : y ∈ T₂.erase u₂ := Finset.mem_erase.mpr ⟨hyu, hy⟩
        let x := (eT.symm ⟨y, hye⟩).1
        have hx : x ∈ T₁.erase u₁ := (eT.symm ⟨y, hye⟩).2
        have hxu : x ≠ u₁ := (Finset.mem_erase.mp hx).1
        have hxq : x ≠ q₁ := fun h ↦
          a₁.2.2.2 (by change q₁ ∈ T₁; rw [← h]; exact (Finset.mem_erase.mp hx).2)
        refine ⟨x, (Finset.mem_erase.mp hx).2, ?_⟩
        simp only [τ, Equiv.coe_fn_mk, toF, hxq, ↓reduceIte, hxu, ↓reduceDIte, hx]
        change (eT (eT.symm ⟨y, hye⟩)).1 = y
        rw [Equiv.apply_symm_apply]

/-- Permutation-averaged symmetry of the subsystem converse bound: summing over all $\mathsf{K}!$
node orderings $\sigma \in \mathfrak{S}_{\mathsf{K}}$ covers every sub-IVA in
$\mathcal{V}_{\mathrm{total}}$ the exact same number of times. -/
theorem sum_perm_subsysSubIvaSet_eq {K r : ℕ} (hK : 3 ≤ K) (hr1 : 1 ≤ r) (hrK : r < K)
    (R : SubIvaIdx K r → ℝ) :
    ∑ σ : Equiv.Perm (Fin K), ∑ a ∈ subsysSubIvaSet σ, R a =
      ((Nat.factorial K * (Nat.choose (K - 2) r + r * Nat.choose (K - 1) r) : ℕ) : ℝ) /
        ((r * Nat.choose K r * (K - r) : ℕ) : ℝ) * ∑ a : SubIvaIdx K r, R a := by
  classical
  let count : SubIvaIdx K r → ℕ := fun a ↦
    (Finset.univ.filter fun σ : Equiv.Perm (Fin K) ↦ a ∈ subsysSubIvaSet σ).card
  have hcount_eq : ∀ a₁ a₂ : SubIvaIdx K r, count a₁ = count a₂ := by
    intro a₁ a₂
    obtain ⟨τ, rfl⟩ := exists_permSubIva_eq a₁ a₂
    refine Finset.card_bij (fun σ _ ↦ τ * σ) ?_ ?_ ?_
    · intro σ hσ
      rw [Finset.mem_filter] at hσ ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      exact (mem_subsysSubIvaSet_permSubIva_mul (by omega) τ σ a₁).mpr hσ.2
    · intro σ₁ _ σ₂ _ h
      exact mul_left_cancel h
    · intro ρ hρ
      rw [Finset.mem_filter] at hρ
      refine ⟨τ⁻¹ * ρ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, by simp⟩
      rw [← mem_subsysSubIvaSet_permSubIva_mul (by omega) τ (τ⁻¹ * ρ) a₁]
      simpa [mul_inv_cancel_left] using hρ.2
  have htot_nonempty : Nonempty (SubIvaIdx K r) := by
    have hpos : 0 < Fintype.card (SubIvaIdx K r) := by
      rw [card_subIvaIdx]
      exact Nat.mul_pos (Nat.mul_pos hr1 (Nat.choose_pos (by omega))) (by omega)
    exact Fintype.card_pos_iff.mp hpos
  obtain ⟨a₀⟩ := htot_nonempty
  have hsum_count : (∑ a : SubIvaIdx K r, count a) =
      Nat.factorial K * (Nat.choose (K - 2) r + r * Nat.choose (K - 1) r) := by
    calc
      (∑ a : SubIvaIdx K r, count a)
          = ∑ a : SubIvaIdx K r, ∑ σ : Equiv.Perm (Fin K),
              if a ∈ subsysSubIvaSet σ then 1 else 0 := by
            refine Finset.sum_congr rfl fun a _ ↦ ?_
            dsimp only [count]
            rw [Finset.card_eq_sum_ones, Finset.sum_filter]
      _ = ∑ σ : Equiv.Perm (Fin K), ∑ a : SubIvaIdx K r,
            if a ∈ subsysSubIvaSet σ then 1 else 0 := Finset.sum_comm
      _ = ∑ σ : Equiv.Perm (Fin K), (subsysSubIvaSet (r := r) σ).card := by
            refine Finset.sum_congr rfl fun σ _ ↦ ?_
            rw [← Finset.sum_filter, Finset.filter_univ_mem, Finset.card_eq_sum_ones]
      _ = ∑ _σ : Equiv.Perm (Fin K), (Nat.choose (K - 2) r + r * Nat.choose (K - 1) r) := by
            refine Finset.sum_congr rfl fun σ _ ↦ card_subsysSubIvaSet (by omega) hr1 σ
      _ = Nat.factorial K * (Nat.choose (K - 2) r + r * Nat.choose (K - 1) r) := by
            simp [Fintype.card_perm]
  have hconst_prod : Fintype.card (SubIvaIdx K r) * count a₀ =
      Nat.factorial K * (Nat.choose (K - 2) r + r * Nat.choose (K - 1) r) := by
    calc
      Fintype.card (SubIvaIdx K r) * count a₀
          = ∑ _a : SubIvaIdx K r, count a₀ := by simp
      _ = ∑ a : SubIvaIdx K r, count a := Finset.sum_congr rfl fun a _ ↦ (hcount_eq a₀ a)
      _ = Nat.factorial K * (Nat.choose (K - 2) r + r * Nat.choose (K - 1) r) := hsum_count
  have hc_real : (count a₀ : ℝ) =
      ((Nat.factorial K * (Nat.choose (K - 2) r + r * Nat.choose (K - 1) r) : ℕ) : ℝ) /
        ((r * Nat.choose K r * (K - r) : ℕ) : ℝ) := by
    have hden_pos : (0 : ℝ) < ((r * Nat.choose K r * (K - r) : ℕ) : ℝ) := by
      exact_mod_cast Nat.mul_pos (Nat.mul_pos hr1 (Nat.choose_pos (by omega))) (by omega)
    rw [eq_div_iff hden_pos.ne']
    have hnat : count a₀ * (r * Nat.choose K r * (K - r)) =
        Nat.factorial K * (Nat.choose (K - 2) r + r * Nat.choose (K - 1) r) := by
      rw [mul_comm, ← card_subIvaIdx K r]
      exact hconst_prod
    exact_mod_cast hnat
  calc
    (∑ σ : Equiv.Perm (Fin K), ∑ a ∈ subsysSubIvaSet σ, R a)
        = ∑ σ : Equiv.Perm (Fin K), ∑ a : SubIvaIdx K r,
            if a ∈ subsysSubIvaSet σ then R a else 0 := by
          refine Finset.sum_congr rfl fun σ _ ↦ ?_
          rw [← Finset.sum_filter, Finset.filter_univ_mem]
    _ = ∑ a : SubIvaIdx K r, ∑ σ : Equiv.Perm (Fin K),
          if a ∈ subsysSubIvaSet σ then R a else 0 := Finset.sum_comm
    _ = ∑ a : SubIvaIdx K r, (count a : ℝ) * R a := by
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    _ = ∑ a : SubIvaIdx K r, (count a₀ : ℝ) * R a := by
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [hcount_eq a a₀]
    _ = (count a₀ : ℝ) * ∑ a : SubIvaIdx K r, R a := (Finset.mul_sum _ _ _).symm
    _ = ((Nat.factorial K * (Nat.choose (K - 2) r + r * Nat.choose (K - 1) r) : ℕ) : ℝ) /
          ((r * Nat.choose K r * (K - r) : ℕ) : ℝ) * ∑ a : SubIvaIdx K r, R a := by
          rw [hc_real]

end Papers.arxiv_2601_11844
