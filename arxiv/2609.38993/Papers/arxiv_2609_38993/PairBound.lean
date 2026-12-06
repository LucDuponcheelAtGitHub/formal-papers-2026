module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saman Farhat, Mehrak Shirkhani,
   "Pair-Defensive Silver Colourings of Hypercubes", arXiv:2609.38993,
   https://arxiv.org/abs/2609.38993. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_38993.Basic

import Mathlib.Data.Set.Card

/-!
# The Pair-Defense Bound and Odd-Critical Equality Conditions

Formalizes the bounds and equality-case counting theory from the first half of
Section 3 (lines 452–653) of *Pair-Defensive Silver Colourings of Hypercubes*
(`arXiv:2609.38993v1`) under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2609_38993.defensiveSilverCube_elementary_bounds`: elementary lower and upper
  bounds `2 ≤ σ_k(Q_d) ≤ min (d + 1) (2^d / min k (2^(d-1)))`.
- `Papers.arxiv_2609_38993.closedProfileCount`, `Papers.arxiv_2609_38993.IsSingletonIncidence`,
  `Papers.arxiv_2609_38993.uniqueDefender`, `Papers.arxiv_2609_38993.singletonIncidenceCount`,
  `Papers.arxiv_2609_38993.singletonIncidenceDefender`: closed-neighbourhood multiplicity
  `a_i(x) = |N[x] ∩ C_i|`, singleton incidences `a_i(x) = 1`, unique defenders, and counts `s_i`.
- `Papers.arxiv_2609_38993.card_le_of_isDefensiveSilver_two_of_isRegularOfDegree`,
  `Papers.arxiv_2609_38993.card_le_of_isDefensiveSilver_two_of_isBipartiteWith`: regular-graph
  pair-defense bound `q ≤ ⌊(r + 1 + |V(G)| / |I|) / 2⌋` and bipartite specialization
  `q ≤ ⌊(r + 3) / 2⌋`.
- `Papers.arxiv_2609_38993.card_le_of_isDefensiveSilver_hypercubeGraph`,
  `Papers.arxiv_2609_38993.defensiveSilverCube_le_pair_bound`: the hypercube pair bound
  `σ_k(Q_d) ≤ ⌊(d + 3) / 2⌋` for `d ≥ 1` and `k ≥ 2`.
- `Papers.arxiv_2609_38993.sum_singletonIncidenceCount_eq_odd_critical`,
  `Papers.arxiv_2609_38993.singletonIncidenceCount_eq_ncard_preimage_odd_critical`,
  `Papers.arxiv_2609_38993.closedProfileCount_eq_one_or_two_odd_critical`,
  `Papers.arxiv_2609_38993.singletonIncidenceDefenderEquiv`,
  `Papers.arxiv_2609_38993.existsUnique_evenParity_singletonIncidence_of_mem_oddParity`,
  `Papers.arxiv_2609_38993.exists_even_critical_strict_singletonIncidence_sum`: odd critical
  dimension `d = 2q - 3` equality conditions and even critical dimension `d = 2q - 2` witness.

## Source correspondence

- Proposition 3.1: `two_le_defensiveSilverCube`,
  `defensiveSilverCube_le_add_one`, `defensiveSilverCube_le_two_pow_div_min`,
  `defensiveSilverCube_elementary_bounds`.
- Theorem 3.2: `card_le_of_isDefensiveSilver_two_of_isRegularOfDegree`,
  `card_le_of_isDefensiveSilver_two_of_isBipartiteWith`.
- Corollary 3.3: `card_le_of_isDefensiveSilver_hypercubeGraph`,
  `defensiveSilverCube_le_pair_bound`.
- Odd critical dimension equality analysis (L621–652): `hypercube_pair_counting_chain`,
  `sum_singletonIncidenceCount_eq_odd_critical`,
  `singletonIncidenceCount_eq_ncard_preimage_odd_critical`,
  `closedProfileCount_eq_one_or_two_odd_critical`,
  `closedProfileCount_eq_two_of_not_isSingletonIncidence_odd_critical`,
  `singletonIncidenceDefender_bijective_odd_critical`, `singletonIncidenceDefenderEquiv`,
  `existsUnique_evenParity_singletonIncidence_of_mem_oddParity`,
  `existsUnique_evenParity_adj_singletonIncidence_of_mem_oddParity`,
  `exists_even_critical_strict_singletonIncidence_sum`.

## Formalization Notes

None.
-/

public section

open Finset Function SimpleGraph

namespace Papers.arxiv_2609_38993

section ElementaryBounds

variable {V α : Type*}

private lemma sum_ncard_preimage_singleton [Fintype V] [Fintype α] (c : V → α) :
    ∑ i : α, (c ⁻¹' {i}).ncard = Fintype.card V := by
  classical
  have hfib : ∀ i : α, (c ⁻¹' {i}).ncard = (Finset.univ.filter fun v : V ↦ c v = i).card := by
    intro i
    have hcoe : ((Finset.univ.filter fun v : V ↦ c v = i : Finset V) : Set V) = c ⁻¹' {i} := by
      ext v; simp
    rw [← hcoe, Set.ncard_coe_finset]
  simp_rw [hfib]
  rw [← Finset.card_univ]
  exact (Finset.card_eq_sum_card_fiberwise (f := c) (t := Finset.univ) fun _ _ ↦
    Finset.mem_univ _).symm

/-- Cardinality of `evenParity d` as `Set.ncard` for `1 ≤ d`. -/
theorem ncard_evenParity {d : ℕ} (hd : 1 ≤ d) :
    (evenParity d).ncard = 2 ^ (d - 1) :=
  (Nat.card_coe_set_eq (evenParity d)).symm.trans (card_evenParity hd)

/-- Cardinality of `oddParity d` as `Set.ncard` for `1 ≤ d`. -/
theorem ncard_oddParity {d : ℕ} (hd : 1 ≤ d) :
    (oddParity d).ncard = 2 ^ (d - 1) :=
  (Nat.card_coe_set_eq (oddParity d)).symm.trans (card_oddParity hd)

/-- Singleton defense implies every colour appears in `N[x]` for each attacked vertex `x ∈ I`,
bounding the number of colours by `deg(x) + 1`. -/
theorem card_le_degree_add_one_of_isDefensiveSilver [Finite V] {G : SimpleGraph V}
    [G.LocallyFinite] {I : Set V} {k : ℕ} [Fintype α] {c : V → α}
    (hc : IsDefensiveSilver G I k c) (hk : 1 ≤ k) {x : V} (hx : x ∈ I) :
    Fintype.card α ≤ G.degree x + 1 := by
  classical
  have _ : Fintype V := Fintype.ofFinite V
  have hall : ∀ i : α, ∃ z ∈ G.closedNeighborFinset x, c z = i := by
    intro i
    obtain ⟨f, _, hfmem⟩ := hc.defends i {x} (by simp [hx]) (by simpa using hk)
    exact ⟨(f ⟨x, by simp⟩).1, by simpa [coe_closedNeighborFinset] using hfmem ⟨x, by simp⟩,
      (f ⟨x, by simp⟩).2⟩
  let g : α → G.closedNeighborFinset x := fun i ↦ ⟨(hall i).choose, (hall i).choose_spec.1⟩
  have hinj : Injective g := fun i j hij ↦ by
    have hval : (hall i).choose = (hall j).choose := congrArg Subtype.val hij
    rw [← (hall i).choose_spec.2, ← (hall j).choose_spec.2, hval]
  have hle := Fintype.card_le_of_injective g hinj
  rwa [Fintype.card_coe, closedNeighborFinset_def,
    Finset.card_insert_of_notMem (G.notMem_neighborFinset_self x),
    G.card_neighborFinset_eq_degree] at hle

/-- Large-attack Hall bound: every colour class has size at least `min k |I|`, so a finite graph
admits at most `|V| / min k |I|` colours whenever `1 ≤ k` and `I` is nonempty. -/
theorem card_le_div_min_of_isDefensiveSilver [Fintype V] {G : SimpleGraph V} {I : Set V}
    {k : ℕ} [Fintype α] {c : V → α} (hc : IsDefensiveSilver G I k c) (hk : 1 ≤ k)
    (hI : I.Nonempty) :
    Fintype.card α ≤ Fintype.card V / min k I.ncard := by
  classical
  let Ifin : Finset V := Finset.univ.filter (· ∈ I)
  have hIcoe : (Ifin : Set V) = I := by ext v; simp [Ifin]
  have hIcard : Ifin.card = I.ncard := by rw [← hIcoe, Set.ncard_coe_finset]
  obtain ⟨S, hSsub, hScard⟩ := Finset.exists_subset_card_eq (n := min k I.ncard)
    (by rw [hIcard]; exact min_le_right k I.ncard)
  have hSI : (S : Set V) ⊆ I := hIcoe ▸ Finset.coe_subset.mpr hSsub
  have hSk : S.card ≤ k := by rw [hScard]; exact min_le_left k I.ncard
  have hCi : ∀ i : α, min k I.ncard ≤ (c ⁻¹' {i}).ncard := fun i ↦ by
    have hhall := (setDefends_iff_ncard_hall.mp (hc.defends i)) S hSI hSk
    rw [hScard] at hhall
    exact hhall.trans (Set.ncard_le_ncard Set.inter_subset_right (Set.toFinite _))
  have hmul : Fintype.card α * min k I.ncard ≤ Fintype.card V := by
    calc Fintype.card α * min k I.ncard = ∑ _i : α, min k I.ncard := by simp
      _ ≤ ∑ i : α, (c ⁻¹' {i}).ncard := Finset.sum_le_sum fun i _ ↦ hCi i
      _ = Fintype.card V := sum_ncard_preimage_singleton c
  have htpos : 0 < min k I.ncard := lt_min_iff.mpr ⟨hk, (Set.ncard_pos (Set.toFinite I)).mpr hI⟩
  exact (Nat.le_div_iff_mul_le htpos).mpr hmul

/-- Parity 2-colouring lower bound `2 ≤ σ_k(Q_d)` for `d ≥ 1`. -/
theorem two_le_defensiveSilverCube {d k : ℕ} (hd : 1 ≤ d) :
    2 ≤ defensiveSilverCube d k := by
  obtain ⟨c, hc⟩ := exists_isDefensiveSilver_hypercubeGraph_two (d := d) (k := k) hd
  rw [defensiveSilverCube_def]
  simpa using le_defensiveSilverNumber_of_isDefensiveSilver hc

/-- Singleton-Hall upper bound `σ_k(Q_d) ≤ d + 1` for `k ≥ 1`. -/
theorem defensiveSilverCube_le_add_one {d k : ℕ} (hk : 1 ≤ k) :
    defensiveSilverCube d k ≤ d + 1 := by
  rw [defensiveSilverCube_def]
  refine defensiveSilverNumber_le_of_forall _ _ fun q ⟨c, hc⟩ ↦ ?_
  simpa [degree_hypercubeGraph] using
    card_le_degree_add_one_of_isDefensiveSilver hc hk (x := fun _ : Fin d ↦ false) (by simp)

/-- Large-attack Hall upper bound `σ_k(Q_d) ≤ 2^d / min k (2^(d-1))` for `d ≥ 1` and `k ≥ 1`. -/
theorem defensiveSilverCube_le_two_pow_div_min {d k : ℕ} (hd : 1 ≤ d) (hk : 1 ≤ k) :
    defensiveSilverCube d k ≤ 2 ^ d / min k (2 ^ (d - 1)) := by
  rw [defensiveSilverCube_def]
  refine defensiveSilverNumber_le_of_forall _ _ fun q ⟨c, hc⟩ ↦ ?_
  have hle := card_le_div_min_of_isDefensiveSilver hc hk ⟨fun _ ↦ false, by simp⟩
  simpa [ncard_evenParity hd] using hle

/-- Elementary lower and upper bounds on the defensive silver number of the hypercube: for
`1 ≤ d` and `1 ≤ k`, `2 ≤ σ_k(Q_d) ≤ min (d + 1) ⌊2^d / min k (2^(d-1))⌋`. -/
theorem defensiveSilverCube_elementary_bounds {d k : ℕ} (hd : 1 ≤ d) (hk : 1 ≤ k) :
    2 ≤ defensiveSilverCube d k ∧
      defensiveSilverCube d k ≤ min (d + 1) (2 ^ d / min k (2 ^ (d - 1))) :=
  ⟨two_le_defensiveSilverCube hd,
    le_min (defensiveSilverCube_le_add_one hk) (defensiveSilverCube_le_two_pow_div_min hd hk)⟩

end ElementaryBounds

section ProfileAndSingletonIncidences

variable {V W α β : Type*}

/-- Closed-neighbourhood colour multiplicity `a_i(x) = |N[x] ∩ C_i|`: the number of vertices of
colour `i` in `G.closedNeighborSet x`. -/
noncomputable def closedProfileCount (G : SimpleGraph V) (c : V → α) (x : V) (i : α) : ℕ :=
  (G.closedNeighborSet x ∩ c ⁻¹' {i}).ncard

theorem closedProfileCount_def (G : SimpleGraph V) (c : V → α) (x : V) (i : α) :
    closedProfileCount G c x i = (G.closedNeighborSet x ∩ c ⁻¹' {i}).ncard := by rfl

theorem closedProfileCount_eq_card_filter [Fintype V] [DecidableEq V] [DecidableEq α]
    (G : SimpleGraph V) (c : V → α) (x : V) (i : α) :
    closedProfileCount G c x i =
      ((G.closedNeighborFinset x).filter fun z ↦ c z = i).card := by
  rw [closedProfileCount_def]
  have hcoe : (((G.closedNeighborFinset x).filter fun z ↦ c z = i : Finset V) : Set V) =
      G.closedNeighborSet x ∩ c ⁻¹' {i} := by ext z; simp
  rw [← hcoe, Set.ncard_coe_finset]

@[simp, grind =]
theorem closedProfileCount_comp_equiv (G : SimpleGraph V) (c : V → α) (e : α ≃ β) (x : V)
    (i : α) :
    closedProfileCount G (e ∘ c) x (e i) = closedProfileCount G c x i := by
  rw [closedProfileCount_def, closedProfileCount_def]
  congr 1; ext z; simp [e.injective.eq_iff]

@[simp, grind =]
theorem closedProfileCount_comap_iso {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (c : W → α) (x : V) (i : α) :
    closedProfileCount G (c ∘ e) x i = closedProfileCount H c (e x) i := by
  rw [closedProfileCount_def, closedProfileCount_def]
  have himg : e '' (G.closedNeighborSet x ∩ (c ∘ e) ⁻¹' {i}) =
      H.closedNeighborSet (e x) ∩ c ⁻¹' {i} := by
    ext w; constructor
    · rintro ⟨z, ⟨hzN, hzc⟩, rfl⟩
      exact ⟨e.image_closedNeighborSet x ▸ Set.mem_image_of_mem e hzN, hzc⟩
    · rintro ⟨hwN, hwc⟩
      rw [← e.image_closedNeighborSet x] at hwN
      obtain ⟨z, hzN, rfl⟩ := hwN
      exact ⟨z, ⟨hzN, hwc⟩, rfl⟩
  rw [← himg, Set.ncard_image_of_injective _ e.injective]

/-- For a colour `i ≠ c x`, the closed-neighbourhood count agrees with the open-neighbourhood
count `|N(x) ∩ C_i|`. -/
theorem closedProfileCount_eq_ncard_neighborSet_inter_of_ne (G : SimpleGraph V) (c : V → α)
    (x : V) {i : α} (hxi : c x ≠ i) :
    closedProfileCount G c x i = (G.neighborSet x ∩ c ⁻¹' {i}).ncard := by
  rw [closedProfileCount_def]
  congr 1; ext z
  simp only [Set.mem_inter_iff, mem_closedNeighborSet, Set.mem_preimage, Set.mem_singleton_iff,
    mem_neighborSet]
  exact ⟨fun ⟨h, hcz⟩ ↦ ⟨h.resolve_left fun hzx ↦ hxi (hzx ▸ hcz), hcz⟩,
    fun ⟨hadj, hcz⟩ ↦ ⟨Or.inr hadj, hcz⟩⟩

/-- In any proper colouring, `x` is the unique vertex of colour `c x` in `N[x]`. -/
theorem closedNeighborSet_inter_preimage_self_of_isProperColoring {G : SimpleGraph V}
    {c : V → α} (hc : G.IsProperColoring c) (x : V) :
    G.closedNeighborSet x ∩ c ⁻¹' {c x} = {x} := by
  ext z
  simp only [Set.mem_inter_iff, mem_closedNeighborSet, Set.mem_preimage, Set.mem_singleton_iff]
  exact ⟨fun ⟨h, hcz⟩ ↦ h.elim id fun hadj ↦ (hc hadj hcz.symm).elim,
    fun h ↦ ⟨Or.inl h, h ▸ rfl⟩⟩

/-- Properness implies `a_{c(x)}(x) = 1` for every vertex `x`. -/
theorem closedProfileCount_self_of_isProperColoring {G : SimpleGraph V} {c : V → α}
    (hc : G.IsProperColoring c) (x : V) :
    closedProfileCount G c x (c x) = 1 := by
  rw [closedProfileCount_def, closedNeighborSet_inter_preimage_self_of_isProperColoring hc x,
    Set.ncard_singleton]

/-- A vertex-colour pair `(x, i)` is a singleton incidence if colour `i` appears exactly once
in `N[x]`, i.e., `a_i(x) = 1`. -/
def IsSingletonIncidence (G : SimpleGraph V) (c : V → α) (x : V) (i : α) : Prop :=
  closedProfileCount G c x i = 1

theorem isSingletonIncidence_def (G : SimpleGraph V) (c : V → α) (x : V) (i : α) :
    IsSingletonIncidence G c x i = (closedProfileCount G c x i = 1) := by rfl

@[simp, grind =]
theorem isSingletonIncidence_iff (G : SimpleGraph V) (c : V → α) (x : V) (i : α) :
    IsSingletonIncidence G c x i ↔ closedProfileCount G c x i = 1 := by rfl

/-- A pair `(x, i)` is a singleton incidence iff `N[x]` contains a unique vertex of colour `i`. -/
theorem isSingletonIncidence_iff_existsUnique {G : SimpleGraph V} {c : V → α} {x : V} {i : α} :
    IsSingletonIncidence G c x i ↔ ∃! z : V, z ∈ G.closedNeighborSet x ∧ c z = i := by
  rw [isSingletonIncidence_iff, closedProfileCount_def, Set.ncard_eq_one]
  constructor
  · rintro ⟨z, hz⟩
    have hmem : z ∈ G.closedNeighborSet x ∩ c ⁻¹' {i} := hz ▸ Set.mem_singleton z
    refine ⟨z, ⟨hmem.1, hmem.2⟩, fun w ⟨hwN, hwc⟩ ↦ ?_⟩
    exact Set.mem_singleton_iff.mp (hz ▸ ⟨hwN, hwc⟩)
  · rintro ⟨z, ⟨hzN, hzc⟩, huniq⟩
    refine ⟨z, Set.ext fun w ↦ ?_⟩
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff]
    exact ⟨fun hw ↦ huniq w hw, fun hw ↦ hw ▸ ⟨hzN, hzc⟩⟩

theorem isSingletonIncidence_self_of_isProperColoring {G : SimpleGraph V} {c : V → α}
    (hc : G.IsProperColoring c) (x : V) :
    IsSingletonIncidence G c x (c x) := by
  rw [isSingletonIncidence_iff]
  exact closedProfileCount_self_of_isProperColoring hc x

/-- The unique vertex of colour `i` in `N[x]` associated to a singleton incidence `(x, i)`. -/
noncomputable def uniqueDefender (G : SimpleGraph V) (c : V → α) (x : V) (i : α)
    (h : IsSingletonIncidence G c x i) : V :=
  (isSingletonIncidence_iff_existsUnique.mp h).choose

theorem uniqueDefender_def (G : SimpleGraph V) (c : V → α) (x : V) (i : α)
    (h : IsSingletonIncidence G c x i) :
    uniqueDefender G c x i h = (isSingletonIncidence_iff_existsUnique.mp h).choose := by rfl

theorem uniqueDefender_mem_closedNeighborSet {G : SimpleGraph V} {c : V → α} {x : V} {i : α}
    (h : IsSingletonIncidence G c x i) :
    uniqueDefender G c x i h ∈ G.closedNeighborSet x :=
  (isSingletonIncidence_iff_existsUnique.mp h).choose_spec.1.1

theorem color_uniqueDefender {G : SimpleGraph V} {c : V → α} {x : V} {i : α}
    (h : IsSingletonIncidence G c x i) :
    c (uniqueDefender G c x i h) = i :=
  (isSingletonIncidence_iff_existsUnique.mp h).choose_spec.1.2

theorem eq_uniqueDefender_of_mem {G : SimpleGraph V} {c : V → α} {x z : V} {i : α}
    (h : IsSingletonIncidence G c x i) (hz : z ∈ G.closedNeighborSet x) (hcz : c z = i) :
    z = uniqueDefender G c x i h :=
  (isSingletonIncidence_iff_existsUnique.mp h).choose_spec.2 z ⟨hz, hcz⟩

theorem eq_uniqueDefender_iff {G : SimpleGraph V} {c : V → α} {x z : V} {i : α}
    (h : IsSingletonIncidence G c x i) :
    z = uniqueDefender G c x i h ↔ z ∈ G.closedNeighborSet x ∧ c z = i := by
  constructor
  · rintro rfl
    exact ⟨uniqueDefender_mem_closedNeighborSet h, color_uniqueDefender h⟩
  · exact fun ⟨hz, hcz⟩ ↦ eq_uniqueDefender_of_mem h hz hcz

theorem uniqueDefender_self {G : SimpleGraph V} {c : V → α} {x : V}
    (h : IsSingletonIncidence G c x (c x)) :
    uniqueDefender G c x (c x) h = x :=
  (eq_uniqueDefender_of_mem h (self_mem_closedNeighborSet G x) rfl).symm

theorem uniqueDefender_self_of_isProperColoring {G : SimpleGraph V} {c : V → α}
    (hc : G.IsProperColoring c) (x : V) :
    uniqueDefender G c x (c x) (isSingletonIncidence_self_of_isProperColoring hc x) = x :=
  uniqueDefender_self _

/-- Number of singleton incidences `s_i` of colour `i` on the attacked set `I`. -/
noncomputable def singletonIncidenceCount (G : SimpleGraph V) (I : Set V) (c : V → α)
    (i : α) : ℕ :=
  {x ∈ I | IsSingletonIncidence G c x i}.ncard

theorem singletonIncidenceCount_def (G : SimpleGraph V) (I : Set V) (c : V → α) (i : α) :
    singletonIncidenceCount G I c i = {x ∈ I | IsSingletonIncidence G c x i}.ncard := by rfl

theorem singletonIncidenceCount_eq_ncard_subtype (G : SimpleGraph V) (I : Set V) (c : V → α)
    (i : α) :
    singletonIncidenceCount G I c i = {x : I | IsSingletonIncidence G c x.1 i}.ncard := by
  rw [singletonIncidenceCount_def]
  have himg : Subtype.val '' {x : I | IsSingletonIncidence G c x.1 i} =
      {x ∈ I | IsSingletonIncidence G c x i} := by ext x; simp [and_comm]
  rw [← himg, Set.ncard_image_of_injective _ Subtype.coe_injective]

theorem singletonIncidenceCount_eq_card_filter [Fintype V] (G : SimpleGraph V) (I : Set V)
    (c : V → α) (i : α) [DecidablePred (· ∈ I)]
    [DecidablePred fun x ↦ IsSingletonIncidence G c x i] :
    singletonIncidenceCount G I c i =
      (Finset.univ.filter fun x : V ↦ x ∈ I ∧ IsSingletonIncidence G c x i).card := by
  rw [singletonIncidenceCount_def]
  have hcoe :
      ((Finset.univ.filter fun x : V ↦ x ∈ I ∧ IsSingletonIncidence G c x i : Finset V) :
        Set V) = {x ∈ I | IsSingletonIncidence G c x i} := by ext x; simp
  rw [← hcoe, Set.ncard_coe_finset]

/-- Total cardinality of the singleton-incidence type equals `∑_i s_i`. -/
theorem natCard_singletonIncidence_eq_sum [Finite V] [Fintype α] (G : SimpleGraph V)
    (I : Set V) (c : V → α) :
    Nat.card {p : I × α // IsSingletonIncidence G c p.1.1 p.2} =
      ∑ i : α, singletonIncidenceCount G I c i := by
  classical
  have _ : Fintype V := Fintype.ofFinite V
  let e : {p : I × α // IsSingletonIncidence G c p.1.1 p.2} ≃
      Σ i : α, {x : I // IsSingletonIncidence G c x.1 i} :=
    { toFun := fun p ↦ ⟨p.1.2, ⟨p.1.1, p.2⟩⟩
      invFun := fun s ↦ ⟨(s.2.1, s.1), s.2.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_sigma]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Nat.card_eq_fintype_card, singletonIncidenceCount_eq_ncard_subtype]
  exact Nat.card_coe_set_eq {x : I | IsSingletonIncidence G c x.1 i}

/-- Assignment sending each singleton incidence `(x, i)` with `x ∈ I` to its unique defender
in `V`. -/
noncomputable def singletonIncidenceDefender (G : SimpleGraph V) (I : Set V) (c : V → α)
    (p : {p : I × α // IsSingletonIncidence G c p.1.1 p.2}) : V :=
  uniqueDefender G c p.1.1.1 p.1.2 p.2

theorem singletonIncidenceDefender_def (G : SimpleGraph V) (I : Set V) (c : V → α) :
    singletonIncidenceDefender G I c =
      fun p ↦ uniqueDefender G c p.1.1.1 p.1.2 p.2 := by rfl

@[simp, grind =]
theorem singletonIncidenceDefender_apply (G : SimpleGraph V) (I : Set V) (c : V → α)
    (p : {p : I × α // IsSingletonIncidence G c p.1.1 p.2}) :
    singletonIncidenceDefender G I c p = uniqueDefender G c p.1.1.1 p.1.2 p.2 := by rfl

/-- Singleton Hall implies `1 ≤ a_i(x)` for every `x ∈ I` and every colour `i` whenever
`1 ≤ k`. -/
theorem one_le_closedProfileCount [Finite V] {G : SimpleGraph V} {I : Set V} {k : ℕ}
    {c : V → α} (hc : IsDefensiveSilver G I k c) (hk : 1 ≤ k) {x : V} (hx : x ∈ I) (i : α) :
    1 ≤ closedProfileCount G c x i := by
  classical
  have hhall := (setDefends_iff_ncard_hall.mp (hc.defends i)) {x} (by simp [hx]) (by simpa using hk)
  simpa [closedProfileCount_def, setClosedNeighborSet_singleton] using hhall

/-- Partitioning `N[x]` by colour classes yields `∑_i a_i(x) = deg(x) + 1`. -/
theorem sum_closedProfileCount_eq_degree_add_one [Finite V] {G : SimpleGraph V}
    [G.LocallyFinite] [Fintype α] (c : V → α) (x : V) :
    ∑ i : α, closedProfileCount G c x i = G.degree x + 1 := by
  classical
  have _ : Fintype V := Fintype.ofFinite V
  simp_rw [closedProfileCount_eq_card_filter]
  have hsum : ∑ i : α, ((G.closedNeighborFinset x).filter fun z ↦ c z = i).card =
      (G.closedNeighborFinset x).card :=
    (Finset.card_eq_sum_card_fiberwise (f := c) (t := Finset.univ) fun _ _ ↦
      Finset.mem_univ _).symm
  rw [hsum, closedNeighborFinset_def,
    Finset.card_insert_of_notMem (G.notMem_neighborFinset_self x),
    G.card_neighborFinset_eq_degree]

/-- On an `r`-regular graph, `∑_i a_i(x) = r + 1` for every vertex `x`. -/
theorem sum_closedProfileCount_eq_of_isRegularOfDegree [Finite V] {G : SimpleGraph V}
    [G.LocallyFinite] {r : ℕ} (hG : G.IsRegularOfDegree r) [Fintype α] (c : V → α) (x : V) :
    ∑ i : α, closedProfileCount G c x i = r + 1 := by
  rw [sum_closedProfileCount_eq_degree_add_one, hG.degree_eq x]

/-- Pair Hall implies that for each fixed colour `i`, distinct attacked vertices `x, y ∈ I`
cannot share the same unique colour-`i` defender. -/
theorem uniqueDefender_injective_of_isDefensiveSilver_two [Finite V] {G : SimpleGraph V}
    {I : Set V} {c : V → α} (hc : IsDefensiveSilver G I 2 c) {x y z : V} {i : α}
    (hx : x ∈ I) (hy : y ∈ I) (hsx : IsSingletonIncidence G c x i)
    (hsy : IsSingletonIncidence G c y i) (hzx : z ∈ G.closedNeighborSet x)
    (hzy : z ∈ G.closedNeighborSet y) (hcz : c z = i) :
    x = y := by
  classical
  by_contra hxy
  let S : Finset V := {x, y}
  have hSI : (S : Set V) ⊆ I := fun w hw ↦ by
    rcases Finset.mem_insert.mp hw with rfl | hw'
    · exact hx
    · exact Finset.mem_singleton.mp hw' ▸ hy
  have hS2 : S.card = 2 := Finset.card_pair hxy
  have hhall := (setDefends_iff_ncard_hall.mp (hc.defends i)) S hSI hS2.le
  have hsub : G.setClosedNeighborSet (S : Set V) ∩ c ⁻¹' {i} ⊆ {z} := by
    rintro w ⟨hwN, hwc⟩
    rw [Set.mem_preimage, Set.mem_singleton_iff] at hwc
    rw [setClosedNeighborSet_eq_biUnion_closedNeighborSet, Set.mem_iUnion₂] at hwN
    obtain ⟨u, huS, hwu⟩ := hwN
    rcases Finset.mem_insert.mp huS with rfl | hu'
    · exact Set.mem_singleton_iff.mpr ((eq_uniqueDefender_of_mem hsx hwu hwc).trans
        (eq_uniqueDefender_of_mem hsx hzx hcz).symm)
    · rw [Finset.mem_singleton.mp hu'] at hwu
      exact Set.mem_singleton_iff.mpr ((eq_uniqueDefender_of_mem hsy hwu hwc).trans
        (eq_uniqueDefender_of_mem hsy hzy hcz).symm)
  have hle1 : (G.setClosedNeighborSet (S : Set V) ∩ c ⁻¹' {i}).ncard ≤ 1 :=
    (Set.ncard_le_ncard hsub (Set.finite_singleton z)).trans (by simp)
  omega

/-- The map assigning each singleton incidence `(x, i)` on `I` to its unique defender in `V`
is globally injective for any `(I, 2, |α|)`-defensive silver colouring. -/
theorem singletonIncidenceDefender_injective [Finite V] {G : SimpleGraph V} {I : Set V}
    {c : V → α} (hc : IsDefensiveSilver G I 2 c) :
    Injective (singletonIncidenceDefender G I c) := by
  intro p q hpq
  simp only [singletonIncidenceDefender_apply] at hpq
  have hcp := color_uniqueDefender p.2
  have hi : p.1.2 = q.1.2 := hcp.symm.trans (hpq ▸ color_uniqueDefender q.2)
  have hx_eq : p.1.1.1 = q.1.1.1 :=
    uniqueDefender_injective_of_isDefensiveSilver_two hc p.1.1.2 q.1.1.2 p.2 (hi.symm ▸ q.2)
      (uniqueDefender_mem_closedNeighborSet p.2)
      (hpq.symm ▸ uniqueDefender_mem_closedNeighborSet q.2) hcp
  exact Subtype.ext (Prod.ext (Subtype.ext hx_eq) hi)

/-- Distinctness of unique defenders bounds singleton incidences of colour `i` by `|C_i|`:
`s_i ≤ |C_i|`. -/
theorem singletonIncidenceCount_le_ncard_preimage [Finite V] {G : SimpleGraph V} {I : Set V}
    {c : V → α} (hc : IsDefensiveSilver G I 2 c) (i : α) :
    singletonIncidenceCount G I c i ≤ (c ⁻¹' {i}).ncard := by
  classical
  rw [singletonIncidenceCount_def]
  let f : V → V := fun x ↦
    if hs : IsSingletonIncidence G c x i then uniqueDefender G c x i hs else x
  have hmaps : Set.MapsTo f {x ∈ I | IsSingletonIncidence G c x i} (c ⁻¹' {i}) := by
    rintro x ⟨_, hs⟩
    have hf : f x = uniqueDefender G c x i hs := by simp only [f, hs, ↓reduceDIte]
    simp only [Set.mem_preimage, Set.mem_singleton_iff, hf]
    exact color_uniqueDefender hs
  have hinj : Set.InjOn f {x ∈ I | IsSingletonIncidence G c x i} := by
    rintro x ⟨hxI, hsx⟩ y ⟨hyI, hsy⟩ hxy
    have hfx : f x = uniqueDefender G c x i hsx := by simp only [f, hsx, ↓reduceDIte]
    have hfy : f y = uniqueDefender G c y i hsy := by simp only [f, hsy, ↓reduceDIte]
    rw [hfx, hfy] at hxy
    exact uniqueDefender_injective_of_isDefensiveSilver_two hc hxI hyI hsx hsy
      (uniqueDefender_mem_closedNeighborSet hsx)
      (hxy ▸ uniqueDefender_mem_closedNeighborSet hsy) (color_uniqueDefender hsx)
  exact Set.ncard_le_ncard_of_injOn f hmaps hinj (Set.toFinite _)

/-- Summing `s_i ≤ |C_i|` over all colours yields `S = ∑_i s_i ≤ |V(G)|`. -/
theorem sum_singletonIncidenceCount_le_card [Fintype V] [Fintype α] {G : SimpleGraph V}
    {I : Set V} {c : V → α} (hc : IsDefensiveSilver G I 2 c) :
    ∑ i : α, singletonIncidenceCount G I c i ≤ Fintype.card V := by
  calc ∑ i : α, singletonIncidenceCount G I c i
      ≤ ∑ i : α, (c ⁻¹' {i}).ncard :=
        Finset.sum_le_sum fun i _ ↦ singletonIncidenceCount_le_ncard_preimage hc i
    _ = Fintype.card V := sum_ncard_preimage_singleton c

end ProfileAndSingletonIncidences

section RegularPairBound

variable {V α : Type*}

private lemma two_le_closedProfileCount_add_ite [Finite V] {G : SimpleGraph V} {I : Set V}
    {k : ℕ} {c : V → α} (hc : IsDefensiveSilver G I k c) (hk : 1 ≤ k) {x : V} (hx : x ∈ I)
    (i : α) [Decidable (IsSingletonIncidence G c x i)] :
    2 ≤ closedProfileCount G c x i + if IsSingletonIncidence G c x i then 1 else 0 := by
  have h1 : 1 ≤ closedProfileCount G c x i := one_le_closedProfileCount hc hk hx i
  split_ifs with hs <;> rw [isSingletonIncidence_iff] at hs <;> omega

private lemma sum_closedProfileCount_and_singleton [Fintype V] {G : SimpleGraph V}
    [G.LocallyFinite] {r : ℕ} (hG : G.IsRegularOfDegree r) (I : Set V) [Fintype α]
    (c : V → α) [DecidablePred (· ∈ I)] [∀ x i, Decidable (IsSingletonIncidence G c x i)] :
    (Finset.univ.filter (· ∈ I)).card = I.ncard ∧
      (∑ x ∈ Finset.univ.filter (· ∈ I), ∑ i : α, closedProfileCount G c x i =
        I.ncard * (r + 1)) ∧
      (∑ x ∈ Finset.univ.filter (· ∈ I), ∑ i : α,
          (if IsSingletonIncidence G c x i then 1 else 0) =
        ∑ i : α, singletonIncidenceCount G I c i) := by
  let Ifin : Finset V := Finset.univ.filter (· ∈ I)
  have hIcoe : (Ifin : Set V) = I := by ext v; simp [Ifin]
  have hIcard : Ifin.card = I.ncard := by rw [← hIcoe, Set.ncard_coe_finset]
  refine ⟨hIcard, ?_, ?_⟩
  · calc ∑ x ∈ Ifin, ∑ i : α, closedProfileCount G c x i
        = ∑ _x ∈ Ifin, (r + 1) :=
          Finset.sum_congr rfl fun x _ ↦ sum_closedProfileCount_eq_of_isRegularOfDegree hG c x
      _ = I.ncard * (r + 1) := by simp [hIcard]
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [singletonIncidenceCount_eq_card_filter]
    have hfilt : (Finset.univ.filter fun x : V ↦ x ∈ I ∧ IsSingletonIncidence G c x i) =
        Ifin.filter fun x ↦ IsSingletonIncidence G c x i := by ext x; simp [Ifin]
    rw [hfilt, Finset.card_filter]

/-- Incidence lower bound on an `r`-regular graph:
`2 * |α| * |I| ≤ |I| * (r + 1) + ∑_i s_i` (equivalently `|I| * (r + 1) ≥ 2 * |α| * |I| - S`). -/
theorem two_mul_card_mul_ncard_le_add_sum_singletonIncidenceCount [Finite V]
    {G : SimpleGraph V} [G.LocallyFinite] {r : ℕ} (hG : G.IsRegularOfDegree r) {I : Set V}
    [Fintype α] {c : V → α} (hc : IsDefensiveSilver G I 2 c) :
    2 * Fintype.card α * I.ncard ≤
      I.ncard * (r + 1) + ∑ i : α, singletonIncidenceCount G I c i := by
  classical
  have _ : Fintype V := Fintype.ofFinite V
  obtain ⟨hIcard, hsum_a, hsum_s⟩ := sum_closedProfileCount_and_singleton hG I c
  have h2 : 2 * Fintype.card α * I.ncard =
      ∑ _x ∈ Finset.univ.filter (· ∈ I), ∑ _i : α, 2 := by
    simp [← hIcard, mul_comm, mul_left_comm]
  rw [h2, ← hsum_a, ← hsum_s, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun x hx ↦ ?_
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ ↦
    two_le_closedProfileCount_add_ite hc (by omega) (Finset.mem_filter.mp hx).2 i

/-- Combined counting inequality `2 * |α| * |I| ≤ |I| * (r + 1) + |V(G)|` on an `r`-regular
graph. -/
theorem two_mul_card_mul_ncard_le_add_card [Fintype V] {G : SimpleGraph V} [G.LocallyFinite]
    {r : ℕ} (hG : G.IsRegularOfDegree r) {I : Set V} [Fintype α] {c : V → α}
    (hc : IsDefensiveSilver G I 2 c) :
    2 * Fintype.card α * I.ncard ≤ I.ncard * (r + 1) + Fintype.card V :=
  (two_mul_card_mul_ncard_le_add_sum_singletonIncidenceCount hG hc).trans
    (Nat.add_le_add_left (sum_singletonIncidenceCount_le_card hc) _)

/-- Regular-graph pair bound: if `G` is `r`-regular and `I` is a nonempty independent set,
then every `(I, 2, q)`-defensive silver colouring satisfies
`q ≤ ⌊(r + 1 + |V(G)| / |I|) / 2⌋`. -/
theorem card_le_of_isDefensiveSilver_two_of_isRegularOfDegree [Fintype V] {G : SimpleGraph V}
    [G.LocallyFinite] {r : ℕ} (hG : G.IsRegularOfDegree r) {I : Set V} (hI : I.Nonempty)
    [Fintype α] {c : V → α} (hc : IsDefensiveSilver G I 2 c) :
    Fintype.card α ≤ (r + 1 + Fintype.card V / I.ncard) / 2 := by
  have hm_pos : 0 < I.ncard := (Set.ncard_pos (Set.toFinite I)).mpr hI
  have hineq := two_mul_card_mul_ncard_le_add_card hG hc
  have hdiv : 2 * Fintype.card α ≤ r + 1 + Fintype.card V / I.ncard := by
    calc 2 * Fintype.card α
        = (2 * Fintype.card α * I.ncard) / I.ncard :=
          (Nat.mul_div_cancel _ hm_pos).symm
      _ ≤ (I.ncard * (r + 1) + Fintype.card V) / I.ncard :=
          Nat.div_le_div_right hineq
      _ = r + 1 + Fintype.card V / I.ncard := by
          rw [mul_comm I.ncard (r + 1), add_comm, Nat.add_mul_div_right _ _ hm_pos, add_comm]
  omega

/-- Nested-floor identity confirming that `⌊(r + 1 + ⌊|V| / |I|⌋) / 2⌋` coincides with the exact
rational floor `⌊((r + 1) * |I| + |V|) / (2 * |I|)⌋` whenever `0 < |I|`. -/
theorem regular_pair_bound_div_eq {r v m : ℕ} (hm : 0 < m) :
    (r + 1 + v / m) / 2 = ((r + 1) * m + v) / (2 * m) := by
  have hvm : m * (v / m) + v % m = v := Nat.div_add_mod v m
  have hlt_mod : v % m < m := Nat.mod_lt v hm
  set q2 := (r + 1 + v / m) / 2
  set r2 := (r + 1 + v / m) % 2
  have hdiv2 : 2 * q2 + r2 = r + 1 + v / m := Nat.div_add_mod (r + 1 + v / m) 2
  have hr2 : r2 < 2 := Nat.mod_lt _ (by decide)
  have hdecomp : (r + 1) * m + v = (m * r2 + v % m) + 2 * m * q2 := by
    calc (r + 1) * m + v = (r + 1) * m + (m * (v / m) + v % m) := by rw [hvm]
      _ = m * (r + 1 + v / m) + v % m := by ring
      _ = m * (2 * q2 + r2) + v % m := by rw [← hdiv2]
      _ = (m * r2 + v % m) + 2 * m * q2 := by ring
  have hrem_lt : m * r2 + v % m < 2 * m := by
    have hr01 : r2 = 0 ∨ r2 = 1 := by omega
    rcases hr01 with h0 | h1
    · rw [h0]; omega
    · rw [h1]; omega
  have h2m : 0 < 2 * m := by omega
  rw [hdecomp, Nat.add_mul_div_left _ _ h2m, Nat.div_eq_of_lt hrem_lt, zero_add]

/-- Single-fraction form of the regular-graph pair bound:
`q ≤ ⌊((r + 1) * |I| + |V(G)|) / (2 * |I|)⌋`. -/
theorem card_le_div_two_mul_ncard_of_isDefensiveSilver_two [Fintype V] {G : SimpleGraph V}
    [G.LocallyFinite] {r : ℕ} (hG : G.IsRegularOfDegree r) {I : Set V} (hI : I.Nonempty)
    [Fintype α] {c : V → α} (hc : IsDefensiveSilver G I 2 c) :
    Fintype.card α ≤ ((r + 1) * I.ncard + Fintype.card V) / (2 * I.ncard) := by
  rw [← regular_pair_bound_div_eq ((Set.ncard_pos (Set.toFinite I)).mpr hI)]
  exact card_le_of_isDefensiveSilver_two_of_isRegularOfDegree hG hI hc

/-- Equal-part bipartite specialization of the regular-graph pair bound: if `G` is `r`-regular
and bipartite with equal parts `I` and `D` covering `V`, then every `(I, 2, q)`-defensive
silver colouring satisfies `q ≤ ⌊(r + 3) / 2⌋`. -/
theorem card_le_of_isDefensiveSilver_two_of_isBipartiteWith [Finite V] {G : SimpleGraph V}
    [G.LocallyFinite] {r : ℕ} (hG : G.IsRegularOfDegree r) {I D : Set V}
    (hbip : G.IsBipartiteWith I D) (hcov : I ∪ D = Set.univ) (heq : I.ncard = D.ncard)
    [Fintype α] {c : V → α} (hc : IsDefensiveSilver G I 2 c) :
    Fintype.card α ≤ (r + 3) / 2 := by
  have _ : Fintype V := Fintype.ofFinite V
  by_cases hI : I.Nonempty
  · have hV : Fintype.card V = 2 * I.ncard := by
      have huniv : (Set.univ : Set V).ncard = Fintype.card V := by simp
      rw [← huniv, ← hcov, Set.ncard_union_eq hbip.disjoint (Set.toFinite I) (Set.toFinite D),
        ← heq, two_mul]
    have hm_pos : 0 < I.ncard := (Set.ncard_pos (Set.toFinite I)).mpr hI
    have hle := card_le_of_isDefensiveSilver_two_of_isRegularOfDegree hG hI hc
    rw [hV, Nat.mul_div_cancel _ hm_pos] at hle
    omega
  · have hIempty : I = ∅ := Set.not_nonempty_iff_eq_empty.mp hI
    have hDempty : D = ∅ :=
      (Set.ncard_eq_zero (s := D) (Set.toFinite D)).mp (by rw [← heq, hIempty, Set.ncard_empty])
    have _ : IsEmpty V :=
      Set.univ_eq_empty_iff.mp (by rw [← hcov, hIempty, hDempty, Set.empty_union])
    have hαempty : IsEmpty α := Function.isEmpty fun i ↦ (hc.surjective i).choose
    rw [@Fintype.card_eq_zero α _ hαempty]
    exact Nat.zero_le _

/-- Pair bound for defensive silver colourings of the hypercube `Q_d`: for `1 ≤ d` and `2 ≤ k`,
every `(evenParity d, k, q)`-defensive silver colouring has `q ≤ ⌊(d + 3) / 2⌋`. -/
theorem card_le_of_isDefensiveSilver_hypercubeGraph {d k : ℕ} (hd : 1 ≤ d) (hk : 2 ≤ k)
    [Fintype α] {c : (Fin d → Bool) → α}
    (hc : IsDefensiveSilver (hypercubeGraph d) (evenParity d) k c) :
    Fintype.card α ≤ (d + 3) / 2 := by
  have heq : (evenParity d).ncard = (oddParity d).ncard := by
    rw [ncard_evenParity hd, ncard_oddParity hd]
  exact card_le_of_isDefensiveSilver_two_of_isBipartiteWith
    (isRegularOfDegree_hypercubeGraph d) (isBipartiteWith_evenParity_oddParity d)
    (evenParity_union_oddParity d) heq (hc.mono_attack hk)

/-- Hypercube pair bound: for `1 ≤ d` and `2 ≤ k`, `σ_k(Q_d) ≤ ⌊(d + 3) / 2⌋`. -/
theorem defensiveSilverCube_le_pair_bound {d k : ℕ} (hd : 1 ≤ d) (hk : 2 ≤ k) :
    defensiveSilverCube d k ≤ (d + 3) / 2 := by
  rw [defensiveSilverCube_def]
  exact defensiveSilverNumber_le_of_forall _ _ fun q ⟨c, hc⟩ ↦ by
    simpa using card_le_of_isDefensiveSilver_hypercubeGraph hd hk hc

end RegularPairBound

section OddCriticalEquality

variable {α : Type*}

/-- Explicit hypercube counting chain for `d ≥ 1` and any pair-defensive colouring `c` of `Q_d`
with `m = 2^(d-1)`:
`2 * |α| * m - 2 * m ≤ 2 * |α| * m - S ∧ 2 * |α| * m - S ≤ m * (d + 1)`. -/
theorem hypercube_pair_counting_chain {d : ℕ} (hd : 1 ≤ d) [Fintype α]
    {c : (Fin d → Bool) → α}
    (hc : IsDefensiveSilver (hypercubeGraph d) (evenParity d) 2 c) :
    2 * Fintype.card α * 2 ^ (d - 1) - 2 * 2 ^ (d - 1) ≤
        2 * Fintype.card α * 2 ^ (d - 1) -
          ∑ i : α, singletonIncidenceCount (hypercubeGraph d) (evenParity d) c i ∧
      2 * Fintype.card α * 2 ^ (d - 1) -
          ∑ i : α, singletonIncidenceCount (hypercubeGraph d) (evenParity d) c i ≤
        2 ^ (d - 1) * (d + 1) := by
  have hm := ncard_evenParity hd
  have hpow : 2 ^ d = 2 * 2 ^ (d - 1) := by
    obtain ⟨t, rfl⟩ : ∃ t, d = t + 1 := ⟨d - 1, by omega⟩
    simp [pow_succ, mul_comm]
  have hS : ∑ i : α, singletonIncidenceCount (hypercubeGraph d) (evenParity d) c i ≤
      2 * 2 ^ (d - 1) := by simpa [hpow] using sum_singletonIncidenceCount_le_card hc
  have hineq := two_mul_card_mul_ncard_le_add_sum_singletonIncidenceCount
    (isRegularOfDegree_hypercubeGraph d) hc
  rw [hm] at hineq
  omega

/-- In the odd critical dimension `d = 2q - 3` (`q ≥ 2`), any extremal pair-defensive
`q`-colouring has total singleton-incidence count `S = 2^(2q - 3) = |V(Q_{2q-3})|`. -/
theorem sum_singletonIncidenceCount_eq_odd_critical {q : ℕ} (hq : 2 ≤ q) [Fintype α]
    (hα : Fintype.card α = q) {c : (Fin (2 * q - 3) → Bool) → α}
    (hc : IsDefensiveSilver (hypercubeGraph (2 * q - 3)) (evenParity (2 * q - 3)) 2 c) :
    ∑ i : α,
        singletonIncidenceCount (hypercubeGraph (2 * q - 3)) (evenParity (2 * q - 3)) c i =
      2 ^ (2 * q - 3) := by
  have hd : 1 ≤ 2 * q - 3 := by omega
  have hm : (evenParity (2 * q - 3)).ncard = 2 ^ (2 * q - 4) := ncard_evenParity hd
  have hpow : 2 ^ (2 * q - 3) = 2 * 2 ^ (2 * q - 4) := by
    have h1 : 2 * q - 3 = (2 * q - 4) + 1 := by omega
    rw [h1, pow_succ, mul_comm]
  have hle_S : ∑ i : α,
      singletonIncidenceCount (hypercubeGraph (2 * q - 3)) (evenParity (2 * q - 3)) c i ≤
      2 ^ (2 * q - 3) := by simpa using sum_singletonIncidenceCount_le_card hc
  have hge := two_mul_card_mul_ncard_le_add_sum_singletonIncidenceCount
    (isRegularOfDegree_hypercubeGraph (2 * q - 3)) hc
  have hd1 : 2 * q - 3 + 1 = 2 * (q - 1) := by omega
  rw [hα, hm, hd1] at hge
  have hmul : 2 * q * 2 ^ (2 * q - 4) =
      2 ^ (2 * q - 4) * (2 * (q - 1)) + 2 * 2 ^ (2 * q - 4) := by
    have hq1 : 2 * q = 2 * (q - 1) + 2 := by omega
    calc 2 * q * 2 ^ (2 * q - 4)
        = (2 * (q - 1) + 2) * 2 ^ (2 * q - 4) := by rw [hq1]
      _ = 2 ^ (2 * q - 4) * (2 * (q - 1)) + 2 * 2 ^ (2 * q - 4) := by ring
  omega

/-- In an extremal `q`-colouring of `Q_{2q-3}`, every colour `i` satisfies `s_i = |C_i|`. -/
theorem singletonIncidenceCount_eq_ncard_preimage_odd_critical {q : ℕ} (hq : 2 ≤ q) [Fintype α]
    (hα : Fintype.card α = q) {c : (Fin (2 * q - 3) → Bool) → α}
    (hc : IsDefensiveSilver (hypercubeGraph (2 * q - 3)) (evenParity (2 * q - 3)) 2 c)
    (i : α) :
    singletonIncidenceCount (hypercubeGraph (2 * q - 3)) (evenParity (2 * q - 3)) c i =
      (c ⁻¹' {i}).ncard := by
  have hsum_eq : ∑ j : α,
      singletonIncidenceCount (hypercubeGraph (2 * q - 3)) (evenParity (2 * q - 3)) c j =
      ∑ j : α, (c ⁻¹' {j}).ncard := by
    rw [sum_singletonIncidenceCount_eq_odd_critical hq hα hc, sum_ncard_preimage_singleton]
    simp
  exact (Finset.sum_eq_sum_iff_of_le fun j _ ↦ singletonIncidenceCount_le_ncard_preimage hc j).mp
    hsum_eq i (Finset.mem_univ i)

/-- In an extremal `q`-colouring of `Q_{2q-3}`, every closed-profile entry `a_i(x)` for
`x ∈ evenParity (2q - 3)` is equal to `1` or `2`. -/
theorem closedProfileCount_eq_one_or_two_odd_critical {q : ℕ} (hq : 2 ≤ q) [Fintype α]
    (hα : Fintype.card α = q) {c : (Fin (2 * q - 3) → Bool) → α}
    (hc : IsDefensiveSilver (hypercubeGraph (2 * q - 3)) (evenParity (2 * q - 3)) 2 c)
    {x : Fin (2 * q - 3) → Bool} (hx : x ∈ evenParity (2 * q - 3)) (i : α) :
    closedProfileCount (hypercubeGraph (2 * q - 3)) c x i = 1 ∨
      closedProfileCount (hypercubeGraph (2 * q - 3)) c x i = 2 := by
  classical
  have hd : 1 ≤ 2 * q - 3 := by omega
  have hm : (evenParity (2 * q - 3)).ncard = 2 ^ (2 * q - 4) := ncard_evenParity hd
  obtain ⟨hIcard, hsum_a, hsum_s⟩ := sum_closedProfileCount_and_singleton
    (isRegularOfDegree_hypercubeGraph (2 * q - 3)) (evenParity (2 * q - 3)) c
  let Ifin := Finset.univ.filter (· ∈ evenParity (2 * q - 3))
  have htot : ∑ y ∈ Ifin, ∑ j : α,
      (closedProfileCount (hypercubeGraph (2 * q - 3)) c y j +
        if IsSingletonIncidence (hypercubeGraph (2 * q - 3)) c y j then 1 else 0) =
      ∑ _y ∈ Ifin, ∑ _j : α, 2 := by
    have hsplit : ∑ y ∈ Ifin, ∑ j : α,
        (closedProfileCount (hypercubeGraph (2 * q - 3)) c y j +
          if IsSingletonIncidence (hypercubeGraph (2 * q - 3)) c y j then 1 else 0) =
        (∑ y ∈ Ifin, ∑ j : α, closedProfileCount (hypercubeGraph (2 * q - 3)) c y j) +
          ∑ y ∈ Ifin, ∑ j : α,
            (if IsSingletonIncidence (hypercubeGraph (2 * q - 3)) c y j then 1 else 0) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun y _ ↦ Finset.sum_add_distrib
    rw [hsplit, hsum_a, hsum_s, sum_singletonIncidenceCount_eq_odd_critical hq hα hc, hm]
    have hrhs : (∑ _y ∈ Ifin, ∑ _j : α, 2) = 2 ^ (2 * q - 4) * (2 * q) := by
      simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, Ifin, hIcard, hm, hα]
      ring
    have hd1 : (2 * q - 3) + 1 = 2 * (q - 1) := by omega
    have hpow : 2 ^ (2 * q - 3) = 2 * 2 ^ (2 * q - 4) := by
      have h1 : 2 * q - 3 = (2 * q - 4) + 1 := by omega
      rw [h1, pow_succ, mul_comm]
    have hq1 : 2 * q = 2 * (q - 1) + 2 := by omega
    rw [hrhs, hd1, hpow, hq1]
    ring
  have hx_eq := (Finset.sum_eq_sum_iff_of_le fun y hy ↦ Finset.sum_le_sum fun j _ ↦
      two_le_closedProfileCount_add_ite hc (by omega) (Finset.mem_filter.mp hy).2 j).mp
    htot.symm x (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩)
  have hij := (Finset.sum_eq_sum_iff_of_le fun j _ ↦
      two_le_closedProfileCount_add_ite hc (by omega) hx j).mp hx_eq i (Finset.mem_univ i)
  split_ifs at hij with hs
  · exact Or.inl ((isSingletonIncidence_iff _ _ _ _).mp hs)
  · exact Or.inr (by omega)

/-- Every colour appearing more than once in `N[x]` (`x ∈ evenParity (2q - 3)`) in an extremal
`q`-colouring of `Q_{2q-3}` appears with multiplicity `2`. -/
theorem closedProfileCount_eq_two_of_not_isSingletonIncidence_odd_critical {q : ℕ} (hq : 2 ≤ q)
    [Fintype α] (hα : Fintype.card α = q) {c : (Fin (2 * q - 3) → Bool) → α}
    (hc : IsDefensiveSilver (hypercubeGraph (2 * q - 3)) (evenParity (2 * q - 3)) 2 c)
    {x : Fin (2 * q - 3) → Bool} (hx : x ∈ evenParity (2 * q - 3)) {i : α}
    (hns : ¬ IsSingletonIncidence (hypercubeGraph (2 * q - 3)) c x i) :
    closedProfileCount (hypercubeGraph (2 * q - 3)) c x i = 2 := by
  rcases closedProfileCount_eq_one_or_two_odd_critical hq hα hc hx i with h1 | h2
  · exact (hns ((isSingletonIncidence_iff _ _ _ _).mpr h1)).elim
  · exact h2

/-- In an extremal `q`-colouring of `Q_{2q-3}`, assigning each singleton incidence `(x, i)` on
`evenParity (2q - 3)` to its unique defender is a bijection onto `V(Q_{2q-3})`. -/
theorem singletonIncidenceDefender_bijective_odd_critical {q : ℕ} (hq : 2 ≤ q) [Fintype α]
    (hα : Fintype.card α = q) {c : (Fin (2 * q - 3) → Bool) → α}
    (hc : IsDefensiveSilver (hypercubeGraph (2 * q - 3)) (evenParity (2 * q - 3)) 2 c) :
    Bijective
      (singletonIncidenceDefender (hypercubeGraph (2 * q - 3)) (evenParity (2 * q - 3)) c) := by
  classical
  have hinj := singletonIncidenceDefender_injective hc
  have hcard : Fintype.card
      {p : evenParity (2 * q - 3) × α //
        IsSingletonIncidence (hypercubeGraph (2 * q - 3)) c p.1.1 p.2} =
      Fintype.card (Fin (2 * q - 3) → Bool) := by
    rw [← Nat.card_eq_fintype_card, natCard_singletonIncidence_eq_sum,
      sum_singletonIncidenceCount_eq_odd_critical hq hα hc]
    simp
  exact (Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, hcard⟩

/-- Canonical equivalence between singleton incidences on `evenParity (2q - 3)` and vertices of
`Q_{2q-3}` in an extremal `q`-colouring. -/
noncomputable def singletonIncidenceDefenderEquiv {q : ℕ} (hq : 2 ≤ q) [Fintype α]
    (hα : Fintype.card α = q) {c : (Fin (2 * q - 3) → Bool) → α}
    (hc : IsDefensiveSilver (hypercubeGraph (2 * q - 3)) (evenParity (2 * q - 3)) 2 c) :
    {p : evenParity (2 * q - 3) × α //
      IsSingletonIncidence (hypercubeGraph (2 * q - 3)) c p.1.1 p.2} ≃
      (Fin (2 * q - 3) → Bool) :=
  Equiv.ofBijective
    (singletonIncidenceDefender (hypercubeGraph (2 * q - 3)) (evenParity (2 * q - 3)) c)
    (singletonIncidenceDefender_bijective_odd_critical hq hα hc)

theorem singletonIncidenceDefenderEquiv_def {q : ℕ} (hq : 2 ≤ q) [Fintype α]
    (hα : Fintype.card α = q) {c : (Fin (2 * q - 3) → Bool) → α}
    (hc : IsDefensiveSilver (hypercubeGraph (2 * q - 3)) (evenParity (2 * q - 3)) 2 c) :
    singletonIncidenceDefenderEquiv hq hα hc =
      Equiv.ofBijective
        (singletonIncidenceDefender (hypercubeGraph (2 * q - 3)) (evenParity (2 * q - 3)) c)
        (singletonIncidenceDefender_bijective_odd_critical hq hα hc) := by rfl

@[simp, grind =]
theorem singletonIncidenceDefenderEquiv_apply {q : ℕ} (hq : 2 ≤ q) [Fintype α]
    (hα : Fintype.card α = q) {c : (Fin (2 * q - 3) → Bool) → α}
    (hc : IsDefensiveSilver (hypercubeGraph (2 * q - 3)) (evenParity (2 * q - 3)) 2 c)
    (p : {p : evenParity (2 * q - 3) × α //
      IsSingletonIncidence (hypercubeGraph (2 * q - 3)) c p.1.1 p.2}) :
    singletonIncidenceDefenderEquiv hq hα hc p =
      uniqueDefender (hypercubeGraph (2 * q - 3)) c p.1.1.1 p.1.2 p.2 := by rfl

/-- In an extremal `q`-colouring of `Q_{2q-3}`, every vertex `v` of `Q_{2q-3}` is the unique
defender of a unique attacked vertex `x ∈ evenParity (2q - 3)` (in colour `c v`). -/
theorem existsUnique_evenParity_singletonIncidence_odd_critical {q : ℕ} (hq : 2 ≤ q)
    [Fintype α] (hα : Fintype.card α = q) {c : (Fin (2 * q - 3) → Bool) → α}
    (hc : IsDefensiveSilver (hypercubeGraph (2 * q - 3)) (evenParity (2 * q - 3)) 2 c)
    (v : Fin (2 * q - 3) → Bool) :
    ∃! x : evenParity (2 * q - 3),
      v ∈ (hypercubeGraph (2 * q - 3)).closedNeighborSet x.1 ∧
        IsSingletonIncidence (hypercubeGraph (2 * q - 3)) c x.1 (c v) := by
  obtain ⟨p, hp⟩ := (singletonIncidenceDefender_bijective_odd_critical hq hα hc).2 v
  simp only [singletonIncidenceDefender_apply] at hp
  have hcv : c v = p.1.2 := hp ▸ color_uniqueDefender p.2
  have hvN : v ∈ (hypercubeGraph (2 * q - 3)).closedNeighborSet p.1.1.1 :=
    hp ▸ uniqueDefender_mem_closedNeighborSet p.2
  have hsp : IsSingletonIncidence (hypercubeGraph (2 * q - 3)) c p.1.1.1 (c v) :=
    hcv ▸ p.2
  refine ⟨p.1.1, ⟨hvN, hsp⟩, fun y ⟨hyN, hsy⟩ ↦ Subtype.ext ?_⟩
  exact uniqueDefender_injective_of_isDefensiveSilver_two hc y.2 p.1.1.2 hsy hsp hyN hvN rfl

/-- In an extremal `q`-colouring of `Q_{2q-3}`, every defender-parity vertex
`u : oddParity (2q - 3)` is the unique defender of a unique attacked vertex
`x : evenParity (2q - 3)` (in colour `c u.1`). -/
theorem existsUnique_evenParity_singletonIncidence_of_mem_oddParity {q : ℕ} (hq : 2 ≤ q)
    [Fintype α] (hα : Fintype.card α = q) {c : (Fin (2 * q - 3) → Bool) → α}
    (hc : IsDefensiveSilver (hypercubeGraph (2 * q - 3)) (evenParity (2 * q - 3)) 2 c)
    (u : oddParity (2 * q - 3)) :
    ∃! x : evenParity (2 * q - 3),
      u.1 ∈ (hypercubeGraph (2 * q - 3)).closedNeighborSet x.1 ∧
        IsSingletonIncidence (hypercubeGraph (2 * q - 3)) c x.1 (c u.1) :=
  existsUnique_evenParity_singletonIncidence_odd_critical hq hα hc u.1

/-- Adjacency-level form of the odd-parity defender correspondence: every
`u ∈ oddParity (2q - 3)` is adjacent in `Q_{2q-3}` to a unique `x ∈ evenParity (2q - 3)` for
which `(x, c u)` is a singleton incidence. -/
theorem existsUnique_evenParity_adj_singletonIncidence_of_mem_oddParity {q : ℕ} (hq : 2 ≤ q)
    [Fintype α] (hα : Fintype.card α = q) {c : (Fin (2 * q - 3) → Bool) → α}
    (hc : IsDefensiveSilver (hypercubeGraph (2 * q - 3)) (evenParity (2 * q - 3)) 2 c)
    {u : Fin (2 * q - 3) → Bool} (hu : u ∈ oddParity (2 * q - 3)) :
    ∃! x : evenParity (2 * q - 3),
      (hypercubeGraph (2 * q - 3)).Adj x.1 u ∧
        IsSingletonIncidence (hypercubeGraph (2 * q - 3)) c x.1 (c u) := by
  have hcl : ∀ x : evenParity (2 * q - 3),
      u ∈ (hypercubeGraph (2 * q - 3)).closedNeighborSet x.1 ↔
        (hypercubeGraph (2 * q - 3)).Adj x.1 u := fun x ↦ by
    rw [mem_closedNeighborSet]
    exact ⟨fun h ↦ h.elim (fun hxu ↦ (Set.disjoint_left.mp
      (disjoint_evenParity_oddParity (2 * q - 3)) x.2 (hxu ▸ hu)).elim) id, Or.inr⟩
  simpa only [hcl] using
    existsUnique_evenParity_singletonIncidence_odd_critical hq hα hc u

/-- In the even critical dimension `d = 2q - 2` (witnessed at `q = 2, d = 2`), attaining the
rounded pair bound `⌊(d + 3) / 2⌋ = 2` does not force equality in `S ≤ |V(Q_d)|`. -/
theorem exists_even_critical_strict_singletonIncidence_sum :
    ∃ c : (Fin 2 → Bool) → Fin 2,
      IsDefensiveSilver (hypercubeGraph 2) (evenParity 2) 2 c ∧
        Fintype.card (Fin 2) = (2 + 3) / 2 ∧
        ∑ i : Fin 2, singletonIncidenceCount (hypercubeGraph 2) (evenParity 2) c i < 2 ^ 2 := by
  classical
  obtain ⟨c, hc⟩ := exists_isDefensiveSilver_hypercubeGraph_two (d := 2) (k := 2) (by decide)
  refine ⟨c, hc, by decide, ?_⟩
  obtain ⟨hIcard, _, hsum_s⟩ := sum_closedProfileCount_and_singleton
    (isRegularOfDegree_hypercubeGraph 2) (evenParity 2) c
  have hrow : ∀ x ∈ Finset.univ.filter (· ∈ evenParity 2),
      ∑ i : Fin 2, (if IsSingletonIncidence (hypercubeGraph 2) c x i then 1 else 0) = 1 := by
    intro x hx
    have hxI : x ∈ evenParity 2 := (Finset.mem_filter.mp hx).2
    have hsum3 : ∑ i : Fin 2, closedProfileCount (hypercubeGraph 2) c x i = 3 :=
      sum_closedProfileCount_eq_of_isRegularOfDegree (isRegularOfDegree_hypercubeGraph 2) c x
    rw [Fin.sum_univ_two] at hsum3 ⊢
    have h0 : 1 ≤ closedProfileCount (hypercubeGraph 2) c x 0 :=
      one_le_closedProfileCount hc (by decide) hxI 0
    have h1 : 1 ≤ closedProfileCount (hypercubeGraph 2) c x 1 :=
      one_le_closedProfileCount hc (by decide) hxI 1
    simp only [isSingletonIncidence_iff]
    split_ifs <;> omega
  have hS : ∑ i : Fin 2, singletonIncidenceCount (hypercubeGraph 2) (evenParity 2) c i = 2 := by
    rw [← hsum_s, Finset.sum_congr rfl hrow, Finset.sum_const, smul_eq_mul, mul_one, hIcard,
      ncard_evenParity (by decide)]
    decide
  omega

end OddCriticalEquality

end Papers.arxiv_2609_38993

end
