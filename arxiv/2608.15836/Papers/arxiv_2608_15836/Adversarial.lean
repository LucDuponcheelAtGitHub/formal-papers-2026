module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marcel Jackiewicz, Adam Kasperski, Pawel
   Zielinski, "Recoverable robust representatives selection problem under interval continuous
   budgeted uncertainty", arXiv:2608.15836, https://arxiv.org/abs/2608.15836. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Extreme
public import Papers.arxiv_2608_15836.AdversarialRank
public import Papers.arxiv_2608_15836.Defs

import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Sum
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2608_15836.Integrality

/-!
# Vertex characterization and candidate set `B` for the adversarial LP (Section 3, Part 2)

Formalizes Lemma 2 and the candidate set `B` of Section 3--4 of
`arXiv:2608.15836` over an arbitrary linearly ordered field `K`:

* `IsLemma2YVal` and `IsLemma2BetaVal`.
* `lemma_vertex_characterization` (Lemma 2): every vertex solution `(y, α, β)`
  of (Eqs. (15)–(20)) satisfies `y_{ij} ∈ {0, β, 1 - ℓβ}` (`0 ≤ ℓ < m`) and
  `β ∈ {1, 1/2, ..., 1/m, 0}` or `β = (r - l_2) / (l_1 - l_3)`.
* `betaCandidates`: explicit `O(n^2 m)` list of candidate `β ∈ [0, 1]` values containing every
  vertex `β` (`vertex_beta_mem_betaCandidates` and `betaCandidates_length_le`).
-/

public section

namespace Papers.arxiv_2608_15836

section Predicates

variable {K : Type*} [Field K]

/-- Predicate capturing the possible `y_{ij}` values in Lemma 2. -/
def IsLemma2YVal (m : ℕ) (β y : K) : Prop :=
  y = 0 ∨ y = β ∨ ∃ ℓ : ℕ, ℓ < m ∧ y = 1 - (ℓ : K) * β

/-- Predicate capturing the possible `β` values in Lemma 2. -/
def IsLemma2BetaVal (n m r : ℕ) (β : K) : Prop :=
  (β = 0 ∨ ∃ k : ℕ, 1 ≤ k ∧ k ≤ m ∧ β = (k : K)⁻¹) ∨
  ∃ l₁ l₂ l₃ : ℕ, l₁ ≤ n ∧ l₂ ≤ n ∧ l₁ + l₂ ≤ n ∧ l₃ ≤ l₂ * (m - 1) ∧
    (l₁ : K) - (l₃ : K) ≠ 0 ∧ β = ((r : K) - (l₂ : K)) / ((l₁ : K) - (l₃ : K))

/-- Unfolding `IsLemma2YVal`. -/
theorem isLemma2YVal_iff {m : ℕ} {β y : K} :
    IsLemma2YVal m β y ↔ y = 0 ∨ y = β ∨ ∃ ℓ : ℕ, ℓ < m ∧ y = 1 - (ℓ : K) * β :=
  Iff.rfl

/-- Unfolding `IsLemma2BetaVal`. -/
theorem isLemma2BetaVal_iff {n m r : ℕ} {β : K} :
    IsLemma2BetaVal n m r β ↔
      (β = 0 ∨ ∃ k : ℕ, 1 ≤ k ∧ k ≤ m ∧ β = (k : K)⁻¹) ∨
      ∃ l₁ l₂ l₃ : ℕ, l₁ ≤ n ∧ l₂ ≤ n ∧ l₁ + l₂ ≤ n ∧ l₃ ≤ l₂ * (m - 1) ∧
        (l₁ : K) - (l₃ : K) ≠ 0 ∧ β = ((r : K) - (l₂ : K)) / ((l₁ : K) - (l₃ : K)) :=
  Iff.rfl

end Predicates

section VertexCharacterization

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Helper: every `p ∈ posAlphaSet inst z` must have `AdvIneqCon.bound p ∈ W'` in Lemma 1. -/
private theorem bound_mem_of_mem_posAlphaSet {inst : RRRSInstance K} {x : ItemIdx inst → K}
    {z : AdvVar inst → K} {W' : Finset (AdvIneqCon inst)}
    (huniq : ∀ v : PosVar inst z → K,
      (∀ e : Fin inst.n ⊕ {c // c ∈ W'},
        restrictedDual inst x z (Sum.map id Subtype.val e) v =
          restrictedRhs inst (Sum.map id Subtype.val e)) ↔
      v = posVarRestrict inst z)
    {p : ItemIdx inst} (hp : p ∈ posAlphaSet inst z) :
    AdvIneqCon.bound p ∈ W' := by
  classical
  by_contra hnot
  let v : PosVar inst z → K :=
    posVarRestrict inst z + Pi.single (Sum.inr (Sum.inl ⟨p, hp⟩)) 1
  have hv_sat : ∀ e : Fin inst.n ⊕ {c // c ∈ W'},
      restrictedDual inst x z (Sum.map id Subtype.val e) v =
        restrictedRhs inst (Sum.map id Subtype.val e) := by
    intro e
    have hbase := (huniq (posVarRestrict inst z)).mpr rfl e
    rw [map_add, hbase]
    have hzero : restrictedDual inst x z (Sum.map id Subtype.val e)
        (Pi.single (Sum.inr (Sum.inl ⟨p, hp⟩)) 1) = 0 := by
      rcases e with i | ⟨c, hc⟩
      · simp only [Sum.map_inl, id_eq]
        rw [restrictedDual_eq]; refine Finset.sum_eq_zero fun j _ ↦ by
          by_cases h : ⟨i, j⟩ ∈ posYSet inst z <;> simp [h]
      · simp only [Sum.map_inr]
        cases c with
        | card =>
          rw [restrictedDual_card]; refine Finset.sum_eq_zero fun q _ ↦ by
            by_cases h : q ∈ posYSet inst z <;> simp [h]
        | bound q =>
          have hqp : q ≠ p := fun hEq ↦ hnot (hEq ▸ hc)
          rw [restrictedDual_bound]
          by_cases h1 : q ∈ posAlphaSet inst z <;> by_cases h2 : q ∈ posYSet inst z
          · simp only [h1, h2, ↓reduceDIte]
            have hne : (Sum.inr (Sum.inl ⟨q, h1⟩) : PosVar inst z) ≠
                Sum.inr (Sum.inl ⟨p, hp⟩) :=
              fun h ↦ hqp (Subtype.mk.inj (Sum.inl.inj (Sum.inr.inj h)))
            simp [Pi.single_eq_of_ne hne]
          · simp only [h1, h2, ↓reduceDIte]
            have hne : (Sum.inr (Sum.inl ⟨q, h1⟩) : PosVar inst z) ≠
                Sum.inr (Sum.inl ⟨p, hp⟩) :=
              fun h ↦ hqp (Subtype.mk.inj (Sum.inl.inj (Sum.inr.inj h)))
            simp [Pi.single_eq_of_ne hne]
          · simp [h1, h2]
          · simp [h1, h2]
    rw [hzero, add_zero]
  have hv_eq := (huniq v).mp hv_sat
  have hpt := congr_fun hv_eq (Sum.inr (Sum.inl ⟨p, hp⟩))
  simp only [v, Pi.add_apply, Pi.single_eq_same] at hpt
  linarith

/-- Helper: Lemma 2 Case `β = 0` (reduction to extreme points of `relaxedNeighborhood`). -/
private theorem lemma2_case_beta_zero {inst : RRRSInstance K} {x : ItemIdx inst → K}
    (hx : x ∈ firstStageSet inst) {z : AdvVar inst → K}
    (hz : z ∈ Set.extremePoints K (advPolyhedron inst x)) (hβ_zero : advBeta z = 0) :
    (∀ p : ItemIdx inst, IsLemma2YVal inst.maxGroupSize (advBeta z) (advY z p)) ∧
      IsLemma2BetaVal inst.n inst.maxGroupSize inst.r (advBeta z) := by
  have hmem := mem_advPolyhedron_iff.mp hz.1
  obtain ⟨heq, hcard, _, hy0, _, _⟩ := hmem
  have hα_eq : ∀ p, advAlpha z p = advY z p := vertex_alpha_eq_y_of_beta_zero hz hβ_zero
  have hy_ext : advY z ∈ Set.extremePoints K (relaxedNeighborhood inst x inst.r) := by
    rw [mem_extremePoints]
    refine ⟨?_, ?_⟩
    · rw [mem_relaxedNeighborhood_iff]
      refine ⟨fun ⟨i, j⟩ ↦ ⟨hy0 ⟨i, j⟩, ?_⟩, heq, hcard⟩
      have hle := Finset.single_le_sum (fun k _ ↦ hy0 ⟨i, k⟩) (Finset.mem_univ j)
      linarith [heq i]
    · intro y₁ hy₁ y₂ hy₂ ⟨a, b, ha, hb, hab, hcomb⟩
      have hy₁' := mem_relaxedNeighborhood_iff.mp hy₁
      have hy₂' := mem_relaxedNeighborhood_iff.mp hy₂
      have hy₁_eq : advY (advPack y₁ y₁ 0) = y₁ := funext fun p ↦ advY_pack y₁ y₁ 0 p
      have hy₂_eq : advY (advPack y₂ y₂ 0) = y₂ := funext fun p ↦ advY_pack y₂ y₂ 0 p
      have hz₁ : advPack y₁ y₁ 0 ∈ advPolyhedron inst x := by
        rw [mem_advPolyhedron_iff]
        simp only [hy₁_eq, advAlpha_pack, advBeta_pack, add_zero]
        exact ⟨hy₁'.2.1, hy₁'.2.2, fun _ ↦ le_rfl,
          fun p ↦ (hy₁'.1 p).1, fun p ↦ (hy₁'.1 p).1, le_rfl⟩
      have hz₂ : advPack y₂ y₂ 0 ∈ advPolyhedron inst x := by
        rw [mem_advPolyhedron_iff]
        simp only [hy₂_eq, advAlpha_pack, advBeta_pack, add_zero]
        exact ⟨hy₂'.2.1, hy₂'.2.2, fun _ ↦ le_rfl,
          fun p ↦ (hy₂'.1 p).1, fun p ↦ (hy₂'.1 p).1, le_rfl⟩
      have hmid : z ∈ openSegment K (advPack y₁ y₁ 0) (advPack y₂ y₂ 0) := by
        refine ⟨a, b, ha, hb, hab, ?_⟩
        funext var
        rcases var with p | (p | ⟨⟩)
        · have hp := congr_fun hcomb p
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hp ⊢
          rw [← advY_eq_apply (advPack y₁ y₁ 0) p, ← advY_eq_apply (advPack y₂ y₂ 0) p,
            ← advY_eq_apply z p, advY_pack, advY_pack]
          exact hp
        · have hp := congr_fun hcomb p
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hp ⊢
          rw [← advAlpha_eq_apply (advPack y₁ y₁ 0) p, ← advAlpha_eq_apply (advPack y₂ y₂ 0) p,
            ← advAlpha_eq_apply z p, advAlpha_pack, advAlpha_pack, hα_eq p]
          exact hp
        · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          rw [← advBeta_eq_apply (advPack y₁ y₁ 0), ← advBeta_eq_apply (advPack y₂ y₂ 0),
            ← advBeta_eq_apply z, advBeta_pack, advBeta_pack, hβ_zero]
          ring
      have heqz := (mem_extremePoints.mp hz).2 _ hz₁ _ hz₂ hmid
      refine ⟨funext fun p ↦ ?_, funext fun p ↦ ?_⟩
      · have h1 := congr_fun heqz.1 (Sum.inl p)
        rw [← advY_eq_apply (advPack y₁ y₁ 0) p, ← advY_eq_apply z p, advY_pack] at h1
        exact h1
      · have h2 := congr_fun heqz.2 (Sum.inl p)
        rw [← advY_eq_apply (advPack y₂ y₂ 0) p, ← advY_eq_apply z p, advY_pack] at h2
        exact h2
  have hy_bin := mem_firstStageSet_iff.mp
    (mem_neighborhood_iff.mp (extremePoints_relaxedNeighborhood_subset_neighborhood hx hy_ext)).1
  refine ⟨fun p ↦ ?_, Or.inl (Or.inl hβ_zero)⟩
  rcases hy_bin.1 p with h0 | h1
  · exact Or.inl h0
  · exact Or.inr (Or.inr ⟨0, inst.maxGroupSize_pos, by simp [h1]⟩)

/-- Helper: Lemma 2 Case 2a (`AdvIneqCon.card ∈ W'` and every group has exactly one unfixed
positive variable). -/
private theorem lemma2_case_2a {inst : RRRSInstance K} {x : ItemIdx inst → K}
    {σ : ∀ i : Fin inst.n, Fin (inst.m i)} (hσ : x = choiceToVec inst σ)
    {z : AdvVar inst → K} {W' : Finset (AdvIneqCon inst)}
    (hy0 : ∀ p, 0 ≤ advY z p)
    (hli : LinearIndependent K
      (fun e : Fin inst.n ⊕ {c // c ∈ W'} ↦
        restrictedDual inst x z (Sum.map id Subtype.val e)))
    (hcardW' : AdvIneqCon.card ∈ W')
    (hcard_tight : overlap inst x (advY z) = (inst.r : K))
    (hfixed_eq_β : ∀ p ∈ fixedYSet inst z W', advY z p = advBeta z)
    (U F : ∀ i : Fin inst.n, Finset (Fin (inst.m i)))
    (hU_def : ∀ i j, j ∈ U i ↔ ⟨i, j⟩ ∈ posYSet inst z ∧ ⟨i, j⟩ ∉ fixedYSet inst z W')
    (hF_def : ∀ i j, j ∈ F i ↔ ⟨i, j⟩ ∈ fixedYSet inst z W')
    (hUF_disj : ∀ i, Disjoint (U i) (F i))
    (hall1 : ∀ i, (U i).card = 1)
    (hU1_char : ∀ i : Fin inst.n, (U i).card = 1 →
      (F i).card < inst.maxGroupSize ∧
      (∀ j ∈ U i, advY z ⟨i, j⟩ = 1 - ((F i).card : K) * advBeta z) ∧
      (∀ j : Fin (inst.m i), IsLemma2YVal inst.maxGroupSize (advBeta z) (advY z ⟨i, j⟩))) :
    (∀ p : ItemIdx inst, IsLemma2YVal inst.maxGroupSize (advBeta z) (advY z p)) ∧
      IsLemma2BetaVal inst.n inst.maxGroupSize inst.r (advBeta z) := by
  classical
  refine ⟨fun ⟨i, j⟩ ↦ (hU1_char i (hall1 i)).2.2 j, Or.inr ?_⟩
  let S₁ : Finset (Fin inst.n) := Finset.univ.filter (fun i ↦ σ i ∈ F i)
  let S₂ : Finset (Fin inst.n) := Finset.univ.filter (fun i ↦ σ i ∈ U i)
  have hS12_disj : Disjoint S₁ S₂ := by
    rw [Finset.disjoint_left]
    intro i h1 h2
    exact Finset.disjoint_left.mp (hUF_disj i)
      (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
  let l₁ : ℕ := S₁.card
  let l₂ : ℕ := S₂.card
  let l₃ : ℕ := ∑ i ∈ S₂, (F i).card
  have hl1_le : l₁ ≤ inst.n := by simpa [l₁] using Finset.card_le_univ S₁
  have hl2_le : l₂ ≤ inst.n := by simpa [l₂] using Finset.card_le_univ S₂
  have hl12_le : l₁ + l₂ ≤ inst.n := by
    have : (S₁ ∪ S₂).card ≤ inst.n := by simpa using Finset.card_le_univ (S₁ ∪ S₂)
    rwa [Finset.card_union_of_disjoint hS12_disj] at this
  have hl3_le : l₃ ≤ l₂ * (inst.maxGroupSize - 1) := by
    calc l₃ = ∑ i ∈ S₂, (F i).card := rfl
      _ ≤ ∑ _i ∈ S₂, (inst.maxGroupSize - 1) :=
          Finset.sum_le_sum fun i _ ↦ by
            have := (hU1_char i (hall1 i)).1; omega
      _ = l₂ * (inst.maxGroupSize - 1) := by simp [l₂]
  have heq_r : ((l₁ : K) - (l₃ : K)) * advBeta z = (inst.r : K) - (l₂ : K) := by
    have hov : overlap inst x (advY z) =
        (l₁ : K) * advBeta z + (l₂ : K) - (l₃ : K) * advBeta z := by
      rw [hσ, overlap_choiceToVec]
      have hsub : ∀ i ∈ (Finset.univ : Finset (Fin inst.n)),
          i ∉ S₁ ∪ S₂ → advY z ⟨i, σ i⟩ = 0 := by
        intro i _ hnot
        rw [Finset.mem_union, not_or] at hnot
        have hnotF : ⟨i, σ i⟩ ∉ fixedYSet inst z W' := by
          intro hF; apply hnot.1
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hF_def i _).mpr hF⟩
        have hnotY : ⟨i, σ i⟩ ∉ posYSet inst z := by
          intro hY; apply hnot.2
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hU_def i _).mpr ⟨hY, hnotF⟩⟩
        rw [mem_posYSet_iff, not_lt] at hnotY
        exact le_antisymm hnotY (hy0 ⟨i, σ i⟩)
      rw [← Finset.sum_subset (Finset.subset_univ (S₁ ∪ S₂)) hsub,
        Finset.sum_union hS12_disj]
      have hsum1 : ∑ i ∈ S₁, advY z ⟨i, σ i⟩ = (l₁ : K) * advBeta z := by
        have ht : ∀ i ∈ S₁, advY z ⟨i, σ i⟩ = advBeta z := fun i hi ↦
          hfixed_eq_β ⟨i, σ i⟩ ((hF_def i _).mp (Finset.mem_filter.mp hi).2)
        rw [Finset.sum_congr rfl ht, Finset.sum_const, nsmul_eq_mul]
      have hsum2 : ∑ i ∈ S₂, advY z ⟨i, σ i⟩ = (l₂ : K) - (l₃ : K) * advBeta z := by
        have ht : ∀ i ∈ S₂, advY z ⟨i, σ i⟩ = 1 - ((F i).card : K) * advBeta z :=
          fun i hi ↦ (hU1_char i (hall1 i)).2.1 (σ i) (Finset.mem_filter.mp hi).2
        rw [Finset.sum_congr rfl ht, Finset.sum_sub_distrib, Finset.sum_const,
          nsmul_eq_mul, mul_one, ← Finset.sum_mul]
        simp [l₂, l₃]
      rw [hsum1, hsum2]; ring
    linarith
  have hdenom_ne : (l₁ : K) - (l₃ : K) ≠ 0 := by
    intro h0
    let coeff : Fin inst.n ⊕ {c // c ∈ W'} → K := fun e ↦
      match e with
      | Sum.inl i => if i ∈ S₂ then -1 else 0
      | Sum.inr ⟨c, _⟩ =>
        match c with
        | AdvIneqCon.card => 1
        | AdvIneqCon.bound p =>
          (if p.1 ∈ S₂ ∧ p.2 ∈ F p.1 then -1 else 0) +
          (if p.1 ∈ S₁ ∧ p.2 = σ p.1 then 1 else 0)
    have hcomb0 : ∑ e : Fin inst.n ⊕ {c // c ∈ W'},
        coeff e • restrictedDual inst x z (Sum.map id Subtype.val e) = 0 := by
      apply LinearMap.ext
      intro v
      simp only [Fintype.sum_sum_type, LinearMap.add_apply, LinearMap.sum_apply,
        LinearMap.smul_apply, smul_eq_mul, LinearMap.zero_apply, Sum.map_inl, id_eq, Sum.map_inr]
      have hA : ∑ i : Fin inst.n, coeff (Sum.inl i) * restrictedDual inst x z (Sum.inl i) v =
          -(∑ i ∈ S₂, restrictedDual inst x z (Sum.inl i) v) := by
        rw [← Finset.sum_neg_distrib, ← Finset.sum_subset (Finset.subset_univ S₂)]
        · refine Finset.sum_congr rfl fun i hi ↦ by simp [coeff, hi]
        · intro i _ hnot; simp [coeff, hnot]
      have hB : ∑ c : {c // c ∈ W'},
          coeff (Sum.inr c) * restrictedDual inst x z (Sum.inr c.1) v =
          restrictedDual inst x z (Sum.inr AdvIneqCon.card) v -
          (∑ i ∈ S₂, ∑ j ∈ F i,
            restrictedDual inst x z (Sum.inr (AdvIneqCon.bound ⟨i, j⟩)) v) +
          (∑ i ∈ S₁,
            restrictedDual inst x z (Sum.inr (AdvIneqCon.bound ⟨i, σ i⟩)) v) := by
        have hcard_split : ∑ c : {c // c ∈ W'},
            coeff (Sum.inr c) * restrictedDual inst x z (Sum.inr c.1) v =
            restrictedDual inst x z (Sum.inr AdvIneqCon.card) v +
            ∑ c ∈ Finset.univ.erase ⟨AdvIneqCon.card, hcardW'⟩,
              coeff (Sum.inr c) * restrictedDual inst x z (Sum.inr c.1) v := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ ⟨AdvIneqCon.card, hcardW'⟩)]
          simp [coeff]
        rw [hcard_split]
        let g₁ : {c // c ∈ W'} → K := fun c ↦
          match c.1 with
          | AdvIneqCon.card => 0
          | AdvIneqCon.bound p =>
            (if p.1 ∈ S₂ ∧ p.2 ∈ F p.1 then (-1 : K) else 0) *
              restrictedDual inst x z (Sum.inr c.1) v
        let g₂ : {c // c ∈ W'} → K := fun c ↦
          match c.1 with
          | AdvIneqCon.card => 0
          | AdvIneqCon.bound p =>
            (if p.1 ∈ S₁ ∧ p.2 = σ p.1 then (1 : K) else 0) *
              restrictedDual inst x z (Sum.inr c.1) v
        have hsplit_er : ∑ c ∈ Finset.univ.erase ⟨AdvIneqCon.card, hcardW'⟩,
            coeff (Sum.inr c) * restrictedDual inst x z (Sum.inr c.1) v =
            (∑ c : {c // c ∈ W'}, g₁ c) + (∑ c : {c // c ∈ W'}, g₂ c) := by
          rw [← Finset.sum_add_distrib,
            ← Finset.add_sum_erase _ _ (Finset.mem_univ ⟨AdvIneqCon.card, hcardW'⟩)]
          simp only [g₁, g₂, add_zero, zero_add]
          refine Finset.sum_congr rfl fun ⟨c, hc⟩ hne ↦ ?_
          cases c with
          | card => exact absurd (Subtype.ext rfl) (Finset.mem_erase.mp hne).1
          | bound p => simp only [coeff]; ring
        have hg1 : ∑ c : {c // c ∈ W'}, g₁ c =
            -(∑ i ∈ S₂, ∑ j ∈ F i,
              restrictedDual inst x z (Sum.inr (AdvIneqCon.bound ⟨i, j⟩)) v) := by
          rw [← Finset.sum_neg_distrib]
          let T₁ : Finset (Σ i : Fin inst.n, Fin (inst.m i)) := S₂.sigma F
          have hT1_in : ∀ p ∈ T₁, AdvIneqCon.bound p ∈ W' := fun ⟨i, j⟩ hp ↦
            (mem_fixedYSet_iff.mp ((hF_def i j).mp (Finset.mem_sigma.mp hp).2)).1
          let M₁ : Finset {c // c ∈ W'} :=
            T₁.attach.map ⟨fun p ↦ ⟨AdvIneqCon.bound p.1, hT1_in p.1 p.2⟩,
              fun a b h ↦ Subtype.ext (AdvIneqCon.bound.inj (Subtype.mk.inj h))⟩
          rw [← Finset.sum_subset (Finset.subset_univ M₁)]
          · simp only [M₁, Finset.sum_map]
            have hT1_eval : ∑ p ∈ T₁.attach,
                g₁ ⟨AdvIneqCon.bound p.1, hT1_in p.1 p.2⟩ =
                ∑ p ∈ T₁, -(restrictedDual inst x z (Sum.inr (AdvIneqCon.bound p)) v) := by
              rw [← Finset.sum_attach T₁]
              refine Finset.sum_congr rfl fun ⟨p, hp⟩ _ ↦ ?_
              have hp1 : p.1 ∈ S₂ := (Finset.mem_sigma.mp hp).1
              have hp2 : p.2 ∈ F p.1 := (Finset.mem_sigma.mp hp).2
              simp [g₁, hp1, hp2]
            change ∑ p ∈ T₁.attach, g₁ ⟨AdvIneqCon.bound p.1, hT1_in p.1 p.2⟩ = _
            rw [hT1_eval, Finset.sum_sigma]
            refine Finset.sum_congr rfl fun i _ ↦ by rw [Finset.sum_neg_distrib]
          · intro ⟨c, hc⟩ _ hnot
            cases c with
            | card => simp [g₁]
            | bound p =>
              have hnp : ¬ (p.1 ∈ S₂ ∧ p.2 ∈ F p.1) := by
                rintro ⟨h1, h2⟩
                apply hnot
                simp only [M₁, Finset.mem_map, Finset.mem_attach, true_and]
                exact ⟨⟨p, Finset.mem_sigma.mpr ⟨h1, h2⟩⟩, rfl⟩
              simp [g₁, hnp]
        have hg2 : ∑ c : {c // c ∈ W'}, g₂ c =
            ∑ i ∈ S₁, restrictedDual inst x z (Sum.inr (AdvIneqCon.bound ⟨i, σ i⟩)) v := by
          have hS1_in : ∀ i ∈ S₁, AdvIneqCon.bound ⟨i, σ i⟩ ∈ W' := fun i hi ↦
            (mem_fixedYSet_iff.mp ((hF_def i _).mp (Finset.mem_filter.mp hi).2)).1
          let M₂ : Finset {c // c ∈ W'} :=
            S₁.attach.map ⟨fun i ↦ ⟨AdvIneqCon.bound ⟨i.1, σ i.1⟩, hS1_in i.1 i.2⟩,
              fun a b h ↦ Subtype.ext
                (congrArg Sigma.fst (AdvIneqCon.bound.inj (Subtype.mk.inj h)))⟩
          rw [← Finset.sum_subset (Finset.subset_univ M₂)]
          · simp only [M₂, Finset.sum_map]
            rw [← Finset.sum_attach S₁]
            refine Finset.sum_congr rfl fun ⟨i, hi⟩ _ ↦ ?_
            change g₂ ⟨AdvIneqCon.bound ⟨i, σ i⟩, hS1_in i hi⟩ = _
            simp [g₂, hi]
          · intro ⟨c, hc⟩ _ hnot
            cases c with
            | card => simp [g₂]
            | bound p =>
              have hnp : ¬ (p.1 ∈ S₁ ∧ p.2 = σ p.1) := by
                rintro ⟨h1, h2⟩
                apply hnot
                rcases p with ⟨i, j⟩
                dsimp only at h1 h2
                subst h2
                simp only [M₂, Finset.mem_map, Finset.mem_attach, true_and]
                exact ⟨⟨i, h1⟩, rfl⟩
              simp [g₂, hnp]
        rw [hsplit_er, hg1, hg2]; ring
      rw [hA, hB]
      have hcard_v : restrictedDual inst x z (Sum.inr AdvIneqCon.card) v =
          (∑ i ∈ S₁,
            if h : ⟨i, σ i⟩ ∈ posYSet inst z then v (Sum.inl ⟨⟨i, σ i⟩, h⟩) else 0) +
          (∑ i ∈ S₂,
            if h : ⟨i, σ i⟩ ∈ posYSet inst z then v (Sum.inl ⟨⟨i, σ i⟩, h⟩) else 0) := by
        rw [restrictedDual_card, Fintype.sum_sigma]
        have hinner : ∀ i : Fin inst.n,
            ∑ j : Fin (inst.m i),
              x ⟨i, j⟩ *
                (if h : ⟨i, j⟩ ∈ posYSet inst z then v (Sum.inl ⟨⟨i, j⟩, h⟩) else 0) =
              if h : ⟨i, σ i⟩ ∈ posYSet inst z then v (Sum.inl ⟨⟨i, σ i⟩, h⟩) else 0 := by
          intro i
          rw [Finset.sum_eq_single (σ i)]
          · simp [hσ, choiceToVec_apply]
          · intro j _ hne; simp [hσ, choiceToVec_apply, hne]
          · intro h; exact absurd (Finset.mem_univ _) h
        simp only [hinner]
        rw [← Finset.sum_union hS12_disj]
        symm
        refine Finset.sum_subset (Finset.subset_univ _) fun i _ hnot ↦ ?_
        rw [Finset.mem_union, not_or] at hnot
        have hnotF : ⟨i, σ i⟩ ∉ fixedYSet inst z W' := by
          intro hF; apply hnot.1
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hF_def i _).mpr hF⟩
        have hnotY : ⟨i, σ i⟩ ∉ posYSet inst z := by
          intro hY; apply hnot.2
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hU_def i _).mpr ⟨hY, hnotF⟩⟩
        simp [hnotY]
      have hS1_v : ∑ i ∈ S₁,
          restrictedDual inst x z (Sum.inr (AdvIneqCon.bound ⟨i, σ i⟩)) v =
          (l₁ : K) * v (Sum.inr (Sum.inr ())) -
          ∑ i ∈ S₁,
            if h : ⟨i, σ i⟩ ∈ posYSet inst z then v (Sum.inl ⟨⟨i, σ i⟩, h⟩) else 0 := by
        have hconst : (l₁ : K) * v (Sum.inr (Sum.inr ())) =
            ∑ _i ∈ S₁, v (Sum.inr (Sum.inr ())) := by simp [l₁]
        rw [hconst, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hF_i : ⟨i, σ i⟩ ∈ fixedYSet inst z W' := (hF_def i _).mp (Finset.mem_filter.mp hi).2
        have hnotα : ⟨i, σ i⟩ ∉ posAlphaSet inst z := (mem_fixedYSet_iff.mp hF_i).2
        rw [restrictedDual_bound]
        simp only [hnotα, ↓reduceDIte, zero_add]
      have hS2_v : ∑ i ∈ S₂,
          (restrictedDual inst x z (Sum.inl i) v +
            ∑ j ∈ F i, restrictedDual inst x z (Sum.inr (AdvIneqCon.bound ⟨i, j⟩)) v) =
          (∑ i ∈ S₂,
            if h : ⟨i, σ i⟩ ∈ posYSet inst z then v (Sum.inl ⟨⟨i, σ i⟩, h⟩) else 0) +
          (l₃ : K) * v (Sum.inr (Sum.inr ())) := by
        have hterm : ∀ i ∈ S₂,
            restrictedDual inst x z (Sum.inl i) v +
              ∑ j ∈ F i, restrictedDual inst x z (Sum.inr (AdvIneqCon.bound ⟨i, j⟩)) v =
            (if h : ⟨i, σ i⟩ ∈ posYSet inst z then v (Sum.inl ⟨⟨i, σ i⟩, h⟩) else 0) +
            ((F i).card : K) * v (Sum.inr (Sum.inr ())) := by
          intro i hi
          have hσU : σ i ∈ U i := (Finset.mem_filter.mp hi).2
          have hU_eq : U i = {σ i} := by
            obtain ⟨j₀, hj₀⟩ := Finset.card_eq_one.mp (hall1 i)
            have : σ i = j₀ := Finset.mem_singleton.mp (hj₀ ▸ hσU)
            rw [this, hj₀]
          rw [restrictedDual_eq]
          have hsum_UF : ∑ j : Fin (inst.m i),
              (if h : ⟨i, j⟩ ∈ posYSet inst z then v (Sum.inl ⟨⟨i, j⟩, h⟩) else 0) =
              (if h : ⟨i, σ i⟩ ∈ posYSet inst z then v (Sum.inl ⟨⟨i, σ i⟩, h⟩) else 0) +
              ∑ j ∈ F i,
                (if h : ⟨i, j⟩ ∈ posYSet inst z then v (Sum.inl ⟨⟨i, j⟩, h⟩) else 0) := by
            have hsub : ∀ j ∈ (Finset.univ : Finset (Fin (inst.m i))),
                j ∉ U i ∪ F i →
                (if h : ⟨i, j⟩ ∈ posYSet inst z
                  then v (Sum.inl ⟨⟨i, j⟩, h⟩) else 0) = 0 := by
              intro j _ hnot
              rw [Finset.mem_union, not_or] at hnot
              have hnotF : ⟨i, j⟩ ∉ fixedYSet inst z W' := fun hF ↦ hnot.2 ((hF_def i j).mpr hF)
              have hnotY : ⟨i, j⟩ ∉ posYSet inst z := fun hY ↦
                hnot.1 ((hU_def i j).mpr ⟨hY, hnotF⟩)
              simp [hnotY]
            rw [← Finset.sum_subset (Finset.subset_univ (U i ∪ F i)) hsub,
              Finset.sum_union (hUF_disj i), hU_eq, Finset.sum_singleton]
          rw [hsum_UF, add_assoc, ← Finset.sum_add_distrib]
          congr 1
          have hFb : ∀ j ∈ F i,
              (if h : ⟨i, j⟩ ∈ posYSet inst z then v (Sum.inl ⟨⟨i, j⟩, h⟩) else 0) +
              restrictedDual inst x z (Sum.inr (AdvIneqCon.bound ⟨i, j⟩)) v =
              v (Sum.inr (Sum.inr ())) := by
            intro j hj
            have hnotα := (mem_fixedYSet_iff.mp ((hF_def i j).mp hj)).2
            rw [restrictedDual_bound]
            simp only [hnotα, ↓reduceDIte, zero_add]; ring
          rw [Finset.sum_congr rfl hFb, Finset.sum_const, nsmul_eq_mul]
        rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.sum_mul]
        simp [l₃]
      rw [Finset.sum_add_distrib] at hS2_v
      have h0v : ((l₁ : K) - (l₃ : K)) * v (Sum.inr (Sum.inr ())) = 0 := by
        rw [h0, zero_mul]
      linarith
    have hc_card := Fintype.linearIndependent_iff.mp hli coeff hcomb0
      (Sum.inr ⟨AdvIneqCon.card, hcardW'⟩)
    simp [coeff] at hc_card
  refine ⟨l₁, l₂, l₃, hl1_le, hl2_le, hl12_le, hl3_le, hdenom_ne, ?_⟩
  field_simp [hdenom_ne]
  linarith

/-- Helper: Lemma 2 Case 2b (`AdvIneqCon.card ∈ W'`, unique `i₁` with `(U i₁).card = 2`, unique
`i₂` with `(U i₂).card = 0`, and all other `i` with `(U i).card = 1`). -/
private theorem lemma2_case_2b {inst : RRRSInstance K} {x : ItemIdx inst → K}
    {σ : ∀ i : Fin inst.n, Fin (inst.m i)} (hσ : x = choiceToVec inst σ)
    {z : AdvVar inst → K} {W' : Finset (AdvIneqCon inst)}
    (hy0 : ∀ p, 0 ≤ advY z p) (hβ_pos : 0 < advBeta z)
    (huniq : ∀ v : PosVar inst z → K,
      (∀ e : Fin inst.n ⊕ {c // c ∈ W'},
        restrictedDual inst x z (Sum.map id Subtype.val e) v =
          restrictedRhs inst (Sum.map id Subtype.val e)) ↔
      v = posVarRestrict inst z)
    (hcard_tight : overlap inst x (advY z) = (inst.r : K))
    (hfixed_eq_β : ∀ p ∈ fixedYSet inst z W', advY z p = advBeta z)
    (U F : ∀ i : Fin inst.n, Finset (Fin (inst.m i)))
    (hU_def : ∀ i j, j ∈ U i ↔ ⟨i, j⟩ ∈ posYSet inst z ∧ ⟨i, j⟩ ∉ fixedYSet inst z W')
    (hF_def : ∀ i j, j ∈ F i ↔ ⟨i, j⟩ ∈ fixedYSet inst z W')
    (hUF_disj : ∀ i, Disjoint (U i) (F i))
    (hgroup_eq : ∀ i : Fin inst.n,
      (∑ j ∈ U i, advY z ⟨i, j⟩) + ((F i).card : K) * advBeta z = 1)
    (hU0_beta : ∀ i : Fin inst.n, (U i).card = 0 →
      1 ≤ (F i).card ∧ (F i).card ≤ inst.maxGroupSize ∧ advBeta z = ((F i).card : K)⁻¹)
    (hU1_char : ∀ i : Fin inst.n, (U i).card = 1 →
      (F i).card < inst.maxGroupSize ∧
      (∀ j ∈ U i, advY z ⟨i, j⟩ = 1 - ((F i).card : K) * advBeta z) ∧
      (∀ j : Fin (inst.m i), IsLemma2YVal inst.maxGroupSize (advBeta z) (advY z ⟨i, j⟩)))
    {i₁ i₂ : Fin inst.n} (hi₁_2 : (U i₁).card = 2) (hi₂_0 : (U i₂).card = 0)
    (hrest1 : ∀ i, i ≠ i₁ → i ≠ i₂ → (U i).card = 1) :
    (∀ p : ItemIdx inst, IsLemma2YVal inst.maxGroupSize (advBeta z) (advY z p)) ∧
      IsLemma2BetaVal inst.n inst.maxGroupSize inst.r (advBeta z) := by
  classical
  obtain ⟨hFi2_ge1, hFi2_le, hβ_eq⟩ := hU0_beta i₂ hi₂_0
  obtain ⟨j₁, j₂, hj12_ne, hUi1_eq⟩ := Finset.card_eq_two.mp hi₁_2
  have hUi1_j1 : j₁ ∈ U i₁ := by simp [hUi1_eq]
  have hUi1_j2 : j₂ ∈ U i₁ := by simp [hUi1_eq]
  have hj1_Y : ⟨i₁, j₁⟩ ∈ posYSet inst z := ((hU_def i₁ j₁).mp hUi1_j1).1
  have hj2_Y : ⟨i₁, j₂⟩ ∈ posYSet inst z := ((hU_def i₁ j₂).mp hUi1_j2).1
  have hj1_notF : ⟨i₁, j₁⟩ ∉ fixedYSet inst z W' := ((hU_def i₁ j₁).mp hUi1_j1).2
  have hj2_notF : ⟨i₁, j₂⟩ ∉ fixedYSet inst z W' := ((hU_def i₁ j₂).mp hUi1_j2).2
  have hσ_mem : σ i₁ = j₁ ∨ σ i₁ = j₂ := by
    by_contra hnot
    push Not at hnot
    let d : PosVar inst z → K := fun u ↦
      match u with
      | Sum.inl ⟨p, _⟩ => if p = ⟨i₁, j₁⟩ then 1 else if p = ⟨i₁, j₂⟩ then -1 else 0
      | Sum.inr (Sum.inl ⟨p, _⟩) =>
        if p = ⟨i₁, j₁⟩ then 1 else if p = ⟨i₁, j₂⟩ then -1 else 0
      | Sum.inr (Sum.inr ()) => 0
    have hd_ker : ∀ e : Fin inst.n ⊕ {c // c ∈ W'},
        restrictedDual inst x z (Sum.map id Subtype.val e) d = 0 := by
      intro e
      rcases e with i | ⟨c, hc⟩
      · simp only [Sum.map_inl, id_eq]
        rw [restrictedDual_eq]
        by_cases hi : i = i₁
        · subst hi
          have hsub : ∀ j ∈ (Finset.univ : Finset (Fin (inst.m i))),
              j ∉ ({j₁, j₂} : Finset (Fin (inst.m i))) →
              (if h : ⟨i, j⟩ ∈ posYSet inst z
                then d (Sum.inl ⟨⟨i, j⟩, h⟩) else 0) = 0 := by
            intro j _ hnotj
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnotj
            by_cases h : ⟨i, j⟩ ∈ posYSet inst z
            · simp [h, d, hnotj.1, hnotj.2]
            · simp [h]
          rw [← Finset.sum_subset (Finset.subset_univ {j₁, j₂}) hsub,
            Finset.sum_pair hj12_ne]
          have hne21 : (⟨i, j₂⟩ : ItemIdx inst) ≠ ⟨i, j₁⟩ := fun h ↦
            hj12_ne (eq_of_heq (Sigma.mk.inj h).2).symm
          simp [hj1_Y, hj2_Y, d, hne21]
        · refine Finset.sum_eq_zero fun j _ ↦ ?_
          by_cases h : ⟨i, j⟩ ∈ posYSet inst z
          · have h1 : (⟨i, j⟩ : ItemIdx inst) ≠ ⟨i₁, j₁⟩ :=
              fun hEq ↦ hi (congrArg Sigma.fst hEq)
            have h2 : (⟨i, j⟩ : ItemIdx inst) ≠ ⟨i₁, j₂⟩ :=
              fun hEq ↦ hi (congrArg Sigma.fst hEq)
            simp [h, d, h1, h2]
          · simp [h]
      · simp only [Sum.map_inr]
        cases c with
        | card =>
          rw [restrictedDual_card]
          refine Finset.sum_eq_zero fun p _ ↦ ?_
          by_cases hp1 : p = ⟨i₁, j₁⟩
          · subst hp1; simp [hσ, choiceToVec_apply, Ne.symm hnot.1]
          · by_cases hp2 : p = ⟨i₁, j₂⟩
            · subst hp2; simp [hσ, choiceToVec_apply, Ne.symm hnot.2]
            · by_cases h : p ∈ posYSet inst z <;> simp [h, d, hp1, hp2]
        | bound p =>
          rw [restrictedDual_bound]
          by_cases hp1 : p = ⟨i₁, j₁⟩
          · subst hp1
            have hpα : ⟨i₁, j₁⟩ ∈ posAlphaSet inst z := by
              by_contra hno
              exact hj1_notF (mem_fixedYSet_iff.mpr ⟨hc, hno⟩)
            simp [hpα, hj1_Y, d]
          · by_cases hp2 : p = ⟨i₁, j₂⟩
            · subst hp2
              have hpα : ⟨i₁, j₂⟩ ∈ posAlphaSet inst z := by
                by_contra hno
                exact hj2_notF (mem_fixedYSet_iff.mpr ⟨hc, hno⟩)
              simp [hpα, hj2_Y, d, hp1]
            · by_cases h1 : p ∈ posAlphaSet inst z <;> by_cases h2 : p ∈ posYSet inst z <;>
                simp [h1, h2, d, hp1, hp2]
    have hv_sat : ∀ e : Fin inst.n ⊕ {c // c ∈ W'},
        restrictedDual inst x z (Sum.map id Subtype.val e) (posVarRestrict inst z + d) =
          restrictedRhs inst (Sum.map id Subtype.val e) := by
      intro e
      rw [map_add, (huniq (posVarRestrict inst z)).mpr rfl e, hd_ker e, add_zero]
    have hEq := (huniq _).mp hv_sat
    have hpt := congr_fun hEq (Sum.inl ⟨⟨i₁, j₁⟩, hj1_Y⟩)
    simp only [Pi.add_apply, d, ↓reduceIte] at hpt
    linarith
  have hex_pair : ∃ a₁ a₂ : Fin (inst.m i₁), a₁ ≠ a₂ ∧ U i₁ = {a₁, a₂} ∧ a₁ = σ i₁ := by
    rcases hσ_mem with h1 | h2
    · exact ⟨j₁, j₂, hj12_ne, hUi1_eq, h1.symm⟩
    · exact ⟨j₂, j₁, hj12_ne.symm, by rw [hUi1_eq, Finset.pair_comm], h2.symm⟩
  obtain ⟨a₁, a₂, ha12_ne, hUi1_pair, ha1_σ⟩ := hex_pair
  have ha1_pos : 0 < advY z ⟨i₁, a₁⟩ :=
    mem_posYSet_iff.mp ((hU_def i₁ a₁).mp (by simp [hUi1_pair])).1
  have ha2_pos : 0 < advY z ⟨i₁, a₂⟩ :=
    mem_posYSet_iff.mp ((hU_def i₁ a₂).mp (by simp [hUi1_pair])).1
  have hsum_i1 : advY z ⟨i₁, a₁⟩ + advY z ⟨i₁, a₂⟩ =
      1 - ((F i₁).card : K) * advBeta z := by
    have h := hgroup_eq i₁
    rw [hUi1_pair, Finset.sum_pair ha12_ne] at h
    linarith
  let Rest := (Finset.univ.erase i₁).erase i₂
  let R₁ := (Finset.univ.erase i₁).filter (fun i ↦ σ i ∈ F i)
  let R₂ := Rest.filter (fun i ↦ σ i ∈ U i)
  have hR12_disj : Disjoint R₁ R₂ := by
    rw [Finset.disjoint_left]
    intro i h1 h2
    exact Finset.disjoint_left.mp (hUF_disj i)
      (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
  have hrest_ov : ∑ i ∈ Finset.univ.erase i₁, advY z ⟨i, σ i⟩ =
      (R₁.card : K) * advBeta z + (R₂.card : K) -
        ((∑ i ∈ R₂, (F i).card : ℕ) : K) * advBeta z := by
    have hR_sub : R₁ ∪ R₂ ⊆ Finset.univ.erase i₁ := by
      intro i hi
      rcases Finset.mem_union.mp hi with h1 | h2
      · exact (Finset.mem_filter.mp h1).1
      · exact (Finset.mem_erase.mp (Finset.mem_filter.mp h2).1).2
    have hzero_out : ∀ i ∈ Finset.univ.erase i₁, i ∉ R₁ ∪ R₂ → advY z ⟨i, σ i⟩ = 0 := by
      intro i hi hnot
      rw [Finset.mem_union, not_or] at hnot
      have hnotF : ⟨i, σ i⟩ ∉ fixedYSet inst z W' := fun hF ↦
        hnot.1 (Finset.mem_filter.mpr ⟨hi, (hF_def i _).mpr hF⟩)
      have hnotY : ⟨i, σ i⟩ ∉ posYSet inst z := by
        intro hY
        by_cases hi2 : i = i₂
        · subst hi2
          have : σ i ∈ U i := (hU_def i _).mpr ⟨hY, hnotF⟩
          rw [Finset.card_eq_zero.mp hi₂_0] at this; exact Finset.notMem_empty _ this
        · apply hnot.2
          exact Finset.mem_filter.mpr
            ⟨Finset.mem_erase.mpr ⟨hi2, hi⟩, (hU_def i _).mpr ⟨hY, hnotF⟩⟩
      rw [mem_posYSet_iff, not_lt] at hnotY
      exact le_antisymm hnotY (hy0 ⟨i, σ i⟩)
    rw [← Finset.sum_subset hR_sub hzero_out, Finset.sum_union hR12_disj]
    have h1 : ∑ i ∈ R₁, advY z ⟨i, σ i⟩ = (R₁.card : K) * advBeta z := by
      have ht : ∀ i ∈ R₁, advY z ⟨i, σ i⟩ = advBeta z := fun i hi ↦
        hfixed_eq_β ⟨i, σ i⟩ ((hF_def i _).mp (Finset.mem_filter.mp hi).2)
      rw [Finset.sum_congr rfl ht, Finset.sum_const, nsmul_eq_mul]
    have h2 : ∑ i ∈ R₂, advY z ⟨i, σ i⟩ =
        (R₂.card : K) - ((∑ i ∈ R₂, (F i).card : ℕ) : K) * advBeta z := by
      have ht : ∀ i ∈ R₂, advY z ⟨i, σ i⟩ = 1 - ((F i).card : K) * advBeta z := by
        intro i hi
        have hiR := Finset.mem_filter.mp hi
        have hne2 : i ≠ i₂ := (Finset.mem_erase.mp hiR.1).1
        have hne1 : i ≠ i₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hiR.1).2).1
        exact (hU1_char i (hrest1 i hne1 hne2)).2.1 (σ i) hiR.2
      rw [Finset.sum_congr rfl ht, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
        mul_one, ← Finset.sum_mul, Nat.cast_sum]
    rw [h1, h2]; ring
  have hya1_eq : advY z ⟨i₁, a₁⟩ =
      ((inst.r : K) - (R₂.card : K)) -
        ((R₁.card : K) - ((∑ i ∈ R₂, (F i).card : ℕ) : K)) * advBeta z := by
    have hov : overlap inst x (advY z) =
        advY z ⟨i₁, a₁⟩ + ∑ i ∈ Finset.univ.erase i₁, advY z ⟨i, σ i⟩ := by
      rw [hσ, overlap_choiceToVec, ← Finset.add_sum_erase _ _ (Finset.mem_univ i₁), ha1_σ]
    linarith [hcard_tight, hrest_ov]
  let ℓ₂ : ℕ := (F i₂).card
  have hℓ2_β : (ℓ₂ : K) * advBeta z = 1 := by
    have hne0 : (ℓ₂ : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [hβ_eq]; exact mul_inv_cancel₀ hne0
  let M : ℤ := ((inst.r : ℤ) - (R₂.card : ℤ)) * (ℓ₂ : ℤ) -
    ((R₁.card : ℤ) - ((∑ i ∈ R₂, (F i).card : ℕ) : ℤ))
  have hya1_M : advY z ⟨i₁, a₁⟩ = (M : K) * advBeta z := by
    have h1 : (M : K) * advBeta z =
        ((inst.r : K) - (R₂.card : K)) * ((ℓ₂ : K) * advBeta z) -
        ((R₁.card : K) - ((∑ i ∈ R₂, (F i).card : ℕ) : K)) * advBeta z := by
      simp only [M]; push_cast; ring
    rw [h1, hℓ2_β, mul_one, hya1_eq]
  have hM_pos_K : (0 : K) < (M : K) := by
    by_contra hle
    push Not at hle
    have : (M : K) * advBeta z ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hle hβ_pos.le
    linarith
  have hM_pos : 1 ≤ M := by
    have h0 : (0 : ℤ) < M := by exact_mod_cast hM_pos_K
    omega
  have hya1_lt1 : advY z ⟨i₁, a₁⟩ < 1 := by
    have hle0 : 0 ≤ ((F i₁).card : K) * advBeta z := by positivity
    linarith
  have hM_lt_ℓ2 : M < (ℓ₂ : ℤ) := by
    have hltK : (M : K) < (ℓ₂ : K) := by
      have : (M : K) * advBeta z < (ℓ₂ : K) * advBeta z := by linarith
      exact lt_of_mul_lt_mul_right this hβ_pos.le
    exact_mod_cast hltK
  let S_i1 : ℤ := ((F i₁).card : ℤ) + M
  have hya2_M : advY z ⟨i₁, a₂⟩ = 1 - (S_i1 : K) * advBeta z := by
    have hcast : (S_i1 : K) = ((F i₁).card : K) + (M : K) := by simp [S_i1]
    rw [hcast]; linarith [hsum_i1, hya1_M]
  have hℓ1M_lt_ℓ2 : S_i1 < (ℓ₂ : ℤ) := by
    have hltK : (S_i1 : K) * advBeta z < (ℓ₂ : K) * advBeta z := by
      linarith [hya2_M, ha2_pos, hℓ2_β]
    have hltS : (S_i1 : K) < ((ℓ₂ : ℤ) : K) := by
      simpa using lt_of_mul_lt_mul_right hltK hβ_pos.le
    exact_mod_cast hltS
  refine ⟨fun ⟨i, j⟩ ↦ ?_, Or.inl (Or.inr ⟨ℓ₂, hFi2_ge1, hFi2_le, hβ_eq⟩)⟩
  by_cases hi1 : i = i₁
  · subst hi1
    by_cases hF : j ∈ F i
    · exact Or.inr (Or.inl (hfixed_eq_β ⟨i, j⟩ ((hF_def i j).mp hF)))
    · by_cases hU : j ∈ U i
      · rw [hUi1_pair, Finset.mem_insert, Finset.mem_singleton] at hU
        rcases hU with rfl | rfl
        · let D : ℤ := (ℓ₂ : ℤ) - M
          refine Or.inr (Or.inr ⟨D.toNat, ?_, ?_⟩)
          · have : D.toNat < ℓ₂ := by dsimp only [D]; omega
            exact lt_of_lt_of_le this hFi2_le
          · have hD_nn : (0 : ℤ) ≤ D := by dsimp only [D]; omega
            have hcast : ((D.toNat : ℕ) : K) = (ℓ₂ : K) - (M : K) := by
              rw [← Int.cast_natCast, Int.toNat_of_nonneg hD_nn]
              simp [D]
            rw [hcast]
            have : 1 - ((ℓ₂ : K) - (M : K)) * advBeta z =
                (1 - (ℓ₂ : K) * advBeta z) + (M : K) * advBeta z := by ring
            rw [this, hℓ2_β, sub_self, zero_add, hya1_M]
        · refine Or.inr (Or.inr ⟨S_i1.toNat, ?_, ?_⟩)
          · have : S_i1.toNat < ℓ₂ := by dsimp only [S_i1]; omega
            exact lt_of_lt_of_le this hFi2_le
          · have hS_nn : (0 : ℤ) ≤ S_i1 := by dsimp only [S_i1]; omega
            have hcast : ((S_i1.toNat : ℕ) : K) = (S_i1 : K) := by
              rw [← Int.cast_natCast, Int.toNat_of_nonneg hS_nn]
            rw [hcast, hya2_M]
      · left
        have hnotF : ⟨i, j⟩ ∉ fixedYSet inst z W' := fun hf ↦ hF ((hF_def i j).mpr hf)
        have hnotY : ⟨i, j⟩ ∉ posYSet inst z := fun hY ↦ hU ((hU_def i j).mpr ⟨hY, hnotF⟩)
        rw [mem_posYSet_iff, not_lt] at hnotY
        exact le_antisymm hnotY (hy0 ⟨i, j⟩)
  · by_cases hi2 : i = i₂
    · subst hi2
      by_cases hF : j ∈ F i
      · exact Or.inr (Or.inl (hfixed_eq_β ⟨i, j⟩ ((hF_def i j).mp hF)))
      · left
        have hnotF : ⟨i, j⟩ ∉ fixedYSet inst z W' := fun hf ↦ hF ((hF_def i j).mpr hf)
        have hnotY : ⟨i, j⟩ ∉ posYSet inst z := by
          intro hY
          have : j ∈ U i := (hU_def i j).mpr ⟨hY, hnotF⟩
          rw [Finset.card_eq_zero.mp hi₂_0] at this; exact Finset.notMem_empty j this
        rw [mem_posYSet_iff, not_lt] at hnotY
        exact le_antisymm hnotY (hy0 ⟨i, j⟩)
    · exact (hU1_char i (hrest1 i hi1 hi2)).2.2 j

/-- **Lemma 2** of `arXiv:2608.15836`: for any binary first-stage solution
`x ∈ X` and any vertex solution `(y, α, β)` of the adversarial LP
(Eqs. (15)–(20)), every `y_{ij}` lies in `{0, β, 1 - ℓβ}` (`0 ≤ ℓ < m`) and
`β` satisfies. -/
theorem lemma_vertex_characterization {inst : RRRSInstance K} {x : ItemIdx inst → K}
    (hx : x ∈ firstStageSet inst) {z : AdvVar inst → K}
    (hz : z ∈ Set.extremePoints K (advPolyhedron inst x)) :
    (∀ p : ItemIdx inst, IsLemma2YVal inst.maxGroupSize (advBeta z) (advY z p)) ∧
      IsLemma2BetaVal inst.n inst.maxGroupSize inst.r (advBeta z) := by
  classical
  by_cases hβ_zero : advBeta z = 0
  · exact lemma2_case_beta_zero hx hz hβ_zero
  · obtain ⟨σ, hσ, _⟩ := existsUnique_choice_of_mem_firstStageSet hx
    have hmem := mem_advPolyhedron_iff.mp hz.1
    obtain ⟨heq, _, _, hy0, hα0, hβ0⟩ := hmem
    have hβ_pos : 0 < advBeta z := lt_of_le_of_ne hβ0 (Ne.symm hβ_zero)
    obtain ⟨W', hW'_sub, hcard_eq, hli, huniq⟩ := lemma_rank hz hβ_pos
    have hα_in_W' : ∀ p ∈ posAlphaSet inst z, AdvIneqCon.bound p ∈ W' :=
      fun p hp ↦ bound_mem_of_mem_posAlphaSet huniq hp
    have hfixed_eq_β : ∀ p ∈ fixedYSet inst z W', advY z p = advBeta z := by
      intro p hp
      obtain ⟨hbW', hnotα⟩ := mem_fixedYSet_iff.mp hp
      have htight := mem_tightIneqSet_iff.mp (hW'_sub hbW')
      simp only [AdvIneqCon.toAdvCon_bound, advDual_bound, advRhs_bound] at htight
      have hαp0 : advAlpha z p = 0 := by
        rw [mem_posAlphaSet_iff, not_lt] at hnotα
        exact le_antisymm hnotα (hα0 p)
      linarith
    have hfixed_sub_Y : fixedYSet inst z W' ⊆ posYSet inst z := fun p hp ↦ by
      rw [mem_posYSet_iff, hfixed_eq_β p hp]; exact hβ_pos
    have hW'_card : W'.card =
        (if AdvIneqCon.card ∈ W' then 1 else 0) +
        (posAlphaSet inst z).card + (fixedYSet inst z W').card := by
      let W_α : Finset (AdvIneqCon inst) := (posAlphaSet inst z).image AdvIneqCon.bound
      let W_y : Finset (AdvIneqCon inst) := (fixedYSet inst z W').image AdvIneqCon.bound
      let W_c : Finset (AdvIneqCon inst) := if AdvIneqCon.card ∈ W' then {AdvIneqCon.card} else ∅
      have hW'_decomp : W' = W_c ∪ (W_α ∪ W_y) := by
        ext c
        constructor
        · intro hc
          cases c with
          | card => simp [W_c, hc]
          | bound p =>
            by_cases hp : p ∈ posAlphaSet inst z
            · exact Finset.mem_union_right _ (Finset.mem_union_left _
                (Finset.mem_image_of_mem _ hp))
            · exact Finset.mem_union_right _ (Finset.mem_union_right _
                (Finset.mem_image_of_mem _ (mem_fixedYSet_iff.mpr ⟨hc, hp⟩)))
        · intro hc
          rcases Finset.mem_union.mp hc with hc1 | hc2
          · by_cases hmemc : AdvIneqCon.card ∈ W'
            · simp only [W_c, hmemc, ↓reduceIte, Finset.mem_singleton] at hc1
              exact hc1 ▸ hmemc
            · simp [W_c, hmemc] at hc1
          · rcases Finset.mem_union.mp hc2 with hcα | hcy
            · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hcα
              exact hα_in_W' p hp
            · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hcy
              exact (mem_fixedYSet_iff.mp hp).1
      have hdisj_αy : Disjoint W_α W_y := by
        rw [Finset.disjoint_left]
        intro c h1 h2
        obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp h1
        obtain ⟨q, hq, hEq⟩ := Finset.mem_image.mp h2
        have hpq := AdvIneqCon.bound.inj hEq
        subst hpq
        exact (mem_fixedYSet_iff.mp hq).2 hp
      have hdisj_c : Disjoint W_c (W_α ∪ W_y) := by
        rw [Finset.disjoint_left]
        intro c h1 h2
        by_cases hmemc : AdvIneqCon.card ∈ W'
        · simp only [W_c, hmemc, ↓reduceIte, Finset.mem_singleton] at h1
          subst h1
          rcases Finset.mem_union.mp h2 with h | h <;>
            · obtain ⟨p, _, hp⟩ := Finset.mem_image.mp h; cases hp
        · simp [W_c, hmemc] at h1
      have hinj : Function.Injective (AdvIneqCon.bound (inst := inst)) := fun _ _ h ↦
        AdvIneqCon.bound.inj h
      have hWc_card : W_c.card = if AdvIneqCon.card ∈ W' then 1 else 0 := by
        by_cases hmemc : AdvIneqCon.card ∈ W' <;> simp [W_c, hmemc]
      calc W'.card = (W_c ∪ (W_α ∪ W_y)).card := congrArg Finset.card hW'_decomp
        _ = W_c.card + (W_α.card + W_y.card) := by
            rw [Finset.card_union_of_disjoint hdisj_c, Finset.card_union_of_disjoint hdisj_αy]
        _ = (if AdvIneqCon.card ∈ W' then 1 else 0) +
              (posAlphaSet inst z).card + (fixedYSet inst z W').card := by
            rw [hWc_card, Finset.card_image_of_injective _ hinj,
              Finset.card_image_of_injective _ hinj, add_assoc]
    let U : ∀ i : Fin inst.n, Finset (Fin (inst.m i)) := fun i ↦
      Finset.univ.filter (fun j ↦ ⟨i, j⟩ ∈ posYSet inst z ∧ ⟨i, j⟩ ∉ fixedYSet inst z W')
    let F : ∀ i : Fin inst.n, Finset (Fin (inst.m i)) := fun i ↦
      Finset.univ.filter (fun j ↦ ⟨i, j⟩ ∈ fixedYSet inst z W')
    have hU_def : ∀ i j, j ∈ U i ↔ ⟨i, j⟩ ∈ posYSet inst z ∧ ⟨i, j⟩ ∉ fixedYSet inst z W' :=
      fun i j ↦ by simp [U]
    have hF_def : ∀ i j, j ∈ F i ↔ ⟨i, j⟩ ∈ fixedYSet inst z W' := fun i j ↦ by simp [F]
    have hUF_disj : ∀ i, Disjoint (U i) (F i) := fun i ↦ by
      rw [Finset.disjoint_left]
      intro j h1 h2
      exact ((hU_def i j).mp h1).2 ((hF_def i j).mp h2)
    have hU_sum : ∑ i : Fin inst.n, (U i).card =
        (posYSet inst z).card - (fixedYSet inst z W').card := by
      have hcard_sdiff : (posYSet inst z \ fixedYSet inst z W').card =
          (posYSet inst z).card - (fixedYSet inst z W').card :=
        Finset.card_sdiff_of_subset hfixed_sub_Y
      rw [← hcard_sdiff]
      have hbij : (posYSet inst z \ fixedYSet inst z W').card =
          ∑ i : Fin inst.n, (U i).card := by
        rw [← Finset.card_sigma]
        refine Finset.card_bij (fun p _ ↦ p) ?_ ?_ ?_
        · intro ⟨i, j⟩ hp
          simp only [Finset.mem_sdiff] at hp
          simp [U, hp.1, hp.2]
        · intro _ _ _ _ h; exact h
        · intro ⟨i, j⟩ hp
          simp only [Finset.mem_sigma, Finset.mem_univ, true_and, U, Finset.mem_filter] at hp
          exact ⟨⟨i, j⟩, Finset.mem_sdiff.mpr hp, rfl⟩
      exact hbij.symm
    have hgroup_eq : ∀ i : Fin inst.n,
        (∑ j ∈ U i, advY z ⟨i, j⟩) + ((F i).card : K) * advBeta z = 1 := by
      intro i
      have hsum : ∑ j : Fin (inst.m i), advY z ⟨i, j⟩ =
          ∑ j ∈ U i ∪ F i, advY z ⟨i, j⟩ := by
        symm
        refine Finset.sum_subset (Finset.subset_univ _) fun j _ hnot ↦ ?_
        rw [Finset.mem_union, not_or] at hnot
        have hnotF : ⟨i, j⟩ ∉ fixedYSet inst z W' := fun hF ↦ hnot.2 ((hF_def i j).mpr hF)
        have hnotY : ⟨i, j⟩ ∉ posYSet inst z := fun hY ↦ hnot.1 ((hU_def i j).mpr ⟨hY, hnotF⟩)
        rw [mem_posYSet_iff, not_lt] at hnotY
        exact le_antisymm hnotY (hy0 ⟨i, j⟩)
      rw [← heq i, hsum, Finset.sum_union (hUF_disj i)]
      congr 1
      have hFterm : ∀ j ∈ F i, advY z ⟨i, j⟩ = advBeta z := fun j hj ↦
        hfixed_eq_β ⟨i, j⟩ ((hF_def i j).mp hj)
      rw [Finset.sum_congr rfl hFterm, Finset.sum_const, nsmul_eq_mul]
    have hU0_beta : ∀ i : Fin inst.n, (U i).card = 0 →
        1 ≤ (F i).card ∧ (F i).card ≤ inst.maxGroupSize ∧ advBeta z = ((F i).card : K)⁻¹ := by
      intro i h0
      have hU_empty : U i = ∅ := Finset.card_eq_zero.mp h0
      have h1 := hgroup_eq i
      rw [hU_empty, Finset.sum_empty, zero_add] at h1
      have hF_pos : 1 ≤ (F i).card := by
        by_contra hle0
        have hF0 : (F i).card = 0 := by omega
        rw [hF0, Nat.cast_zero, zero_mul] at h1
        exact zero_ne_one h1
      have hF_le : (F i).card ≤ inst.maxGroupSize :=
        ((Finset.card_le_univ (F i)).trans (by simp)).trans (inst.le_maxGroupSize i)
      have hF_ne : ((F i).card : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      refine ⟨hF_pos, hF_le, ?_⟩
      field_simp [hF_ne] at h1 ⊢
      linarith
    have hU1_char : ∀ i : Fin inst.n, (U i).card = 1 →
        (F i).card < inst.maxGroupSize ∧
        (∀ j ∈ U i, advY z ⟨i, j⟩ = 1 - ((F i).card : K) * advBeta z) ∧
        (∀ j : Fin (inst.m i), IsLemma2YVal inst.maxGroupSize (advBeta z) (advY z ⟨i, j⟩)) := by
      intro i h1
      have hF_lt : (F i).card < inst.maxGroupSize := by
        have hcard_le : (U i ∪ F i).card ≤ inst.m i := by
          simpa using Finset.card_le_univ (U i ∪ F i)
        rw [Finset.card_union_of_disjoint (hUF_disj i), h1] at hcard_le
        have := inst.le_maxGroupSize i
        omega
      have hu_val : ∀ j ∈ U i, advY z ⟨i, j⟩ = 1 - ((F i).card : K) * advBeta z := by
        intro j hj
        obtain ⟨j₀, hj₀⟩ := Finset.card_eq_one.mp h1
        have hEq : j = j₀ := Finset.mem_singleton.mp (hj₀ ▸ hj)
        subst hEq
        have hsum := hgroup_eq i
        rw [hj₀, Finset.sum_singleton] at hsum
        linarith
      refine ⟨hF_lt, hu_val, fun j ↦ ?_⟩
      by_cases hF : j ∈ F i
      · exact Or.inr (Or.inl (hfixed_eq_β ⟨i, j⟩ ((hF_def i j).mp hF)))
      · by_cases hU : j ∈ U i
        · exact Or.inr (Or.inr ⟨(F i).card, hF_lt, hu_val j hU⟩)
        · left
          have hnotF : ⟨i, j⟩ ∉ fixedYSet inst z W' := fun hf ↦ hF ((hF_def i j).mpr hf)
          have hnotY : ⟨i, j⟩ ∉ posYSet inst z := fun hY ↦ hU ((hU_def i j).mpr ⟨hY, hnotF⟩)
          rw [mem_posYSet_iff, not_lt] at hnotY
          exact le_antisymm hnotY (hy0 ⟨i, j⟩)
    have hU_at_most_one_zero : ∀ i₁ i₂ : Fin inst.n,
        (U i₁).card = 0 → (U i₂).card = 0 → i₁ = i₂ := by
      intro i₁ i₂ h1 h2
      apply obs_at_most_one_all_fixed hz.1 hli
      · intro j hjY
        by_contra hnotF
        have : j ∈ U i₁ := (hU_def i₁ j).mpr ⟨hjY, hnotF⟩
        rw [Finset.card_eq_zero.mp h1] at this; exact Finset.notMem_empty j this
      · intro j hjY
        by_contra hnotF
        have : j ∈ U i₂ := (hU_def i₂ j).mpr ⟨hjY, hnotF⟩
        rw [Finset.card_eq_zero.mp h2] at this; exact Finset.notMem_empty j this
    by_cases hcardW' : AdvIneqCon.card ∈ W'
    · have hU_total : ∑ i : Fin inst.n, (U i).card = inst.n := by
        rw [hU_sum]
        have hF_le_Y : (fixedYSet inst z W').card ≤ (posYSet inst z).card :=
          Finset.card_le_card hfixed_sub_Y
        simp only [hcardW', ↓reduceIte] at hW'_card
        omega
      have hcard_tight : overlap inst x (advY z) = (inst.r : K) := by
        have ht := mem_tightIneqSet_iff.mp (hW'_sub hcardW')
        simpa [AdvIneqCon.toAdvCon_card, overlap_eq_sum] using ht
      rcases fin_sum_eq_n_cases (fun i ↦ (U i).card) hU_total hU_at_most_one_zero with
        hall1 | ⟨i₁, i₂, _, hi₁_2, hi₂_0, hrest1⟩
      · exact lemma2_case_2a hσ hy0 hli hcardW' hcard_tight hfixed_eq_β
          U F hU_def hF_def hUF_disj hall1 hU1_char
      · exact lemma2_case_2b hσ hy0 hβ_pos huniq hcard_tight hfixed_eq_β
          U F hU_def hF_def hUF_disj hgroup_eq hU0_beta hU1_char hi₁_2 hi₂_0 hrest1
    · -- Case 1: `AdvIneqCon.card ∉ W'`, so `∑ i, (U i).card = n - 1`.
      have hU_total : ∑ i : Fin inst.n, (U i).card = inst.n - 1 := by
        rw [hU_sum]
        have hF_le_Y : (fixedYSet inst z W').card ≤ (posYSet inst z).card :=
          Finset.card_le_card hfixed_sub_Y
        simp only [hcardW', ↓reduceIte, zero_add] at hW'_card
        omega
      obtain ⟨i', hi'0, hrest1⟩ :=
        fin_sum_eq_sub_one inst.hn (fun i ↦ (U i).card) hU_total hU_at_most_one_zero
      obtain ⟨hFi'_ge1, hFi'_le, hβ_eq⟩ := hU0_beta i' hi'0
      refine ⟨fun ⟨i, j⟩ ↦ ?_, Or.inl (Or.inr ⟨(F i').card, hFi'_ge1, hFi'_le, hβ_eq⟩)⟩
      by_cases hi : i = i'
      · subst hi
        by_cases hF : j ∈ F i
        · exact Or.inr (Or.inl (hfixed_eq_β ⟨i, j⟩ ((hF_def i j).mp hF)))
        · left
          have hnotF : ⟨i, j⟩ ∉ fixedYSet inst z W' := fun hf ↦ hF ((hF_def i j).mpr hf)
          have hnotY : ⟨i, j⟩ ∉ posYSet inst z := by
            intro hY
            have : j ∈ U i := (hU_def i j).mpr ⟨hY, hnotF⟩
            rw [Finset.card_eq_zero.mp hi'0] at this; exact Finset.notMem_empty j this
          rw [mem_posYSet_iff, not_lt] at hnotY
          exact le_antisymm hnotY (hy0 ⟨i, j⟩)
      · exact (hU1_char i (hrest1 i hi)).2.2 j

end VertexCharacterization

section BetaCandidates

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Explicit candidate set `B` of values for `β ∈ [0, 1]` from Lemma 2,
constructed with size `O(n^2 m)` by iterating over numerator `r - l₂` (`0 ≤ l₂ ≤ n`) and
denominator `d = l₁ - l₃ ∈ [-n(m-1), n]` (`d ≠ 0`). -/
def betaCandidates (n m r : ℕ) : List K :=
  let recips : List K :=
    (0 : K) :: (List.range m).map (fun k : ℕ ↦ ((k + 1 : ℕ) : K)⁻¹)
  let dens : List ℤ :=
    (List.range (n * m + 1)).map (fun t : ℕ ↦ (t : ℤ) - ((n * (m - 1) : ℕ) : ℤ))
  let fracs : List K :=
    (List.range (n + 1)).flatMap fun l₂ : ℕ ↦
      dens.filterMap fun d : ℤ ↦
        if d = 0 then none
        else
          let q : K := ((r : K) - (l₂ : K)) / (d : K)
          if 0 ≤ q ∧ q ≤ 1 then some q else none
  recips ++ fracs

omit [IsStrictOrderedRing K] in
/-- Membership characterization for `betaCandidates n m r`. -/
theorem mem_betaCandidates_iff {n m r : ℕ} {β : K} :
    β ∈ betaCandidates n m r ↔
      β = 0 ∨ (∃ k < m, β = ((k + 1 : ℕ) : K)⁻¹) ∨
      ∃ l₂ < n + 1, ∃ t < n * m + 1,
        let d : ℤ := (t : ℤ) - ((n * (m - 1) : ℕ) : ℤ)
        d ≠ 0 ∧ β = ((r : K) - (l₂ : K)) / (d : K) ∧ 0 ≤ β ∧ β ≤ 1 := by
  simp only [betaCandidates, List.mem_append, List.mem_cons, List.mem_map, List.mem_range,
    List.mem_flatMap, List.mem_filterMap]
  constructor
  · rintro ((rfl | ⟨k, hk, rfl⟩) | ⟨l₂, hl₂, d, ⟨t, ht, rfl⟩, hcond⟩)
    · exact Or.inl rfl
    · exact Or.inr (Or.inl ⟨k, hk, rfl⟩)
    · split_ifs at hcond with hd0 h01
      cases hcond
      exact Or.inr (Or.inr ⟨l₂, hl₂, t, ht, hd0, rfl, h01.1, h01.2⟩)
  · rintro (rfl | ⟨k, hk, rfl⟩ | ⟨l₂, hl₂, t, ht, hd0, rfl, h0, h1⟩)
    · exact Or.inl (Or.inl rfl)
    · exact Or.inl (Or.inr ⟨k, hk, rfl⟩)
    · refine Or.inr ⟨l₂, hl₂, (t : ℤ) - ((n * (m - 1) : ℕ) : ℤ), ⟨t, ht, rfl⟩, ?_⟩
      simp only [hd0, ↓reduceIte, h0, h1, and_self]

/-- Every element of `betaCandidates n m r` lies in `[0, 1]`. -/
theorem mem_betaCandidates_bounds {n m r : ℕ} {β : K} (hβ : β ∈ betaCandidates n m r) :
    0 ≤ β ∧ β ≤ 1 := by
  simp only [betaCandidates, List.mem_append, List.mem_cons, List.mem_map, List.mem_range,
    List.mem_flatMap, List.mem_filterMap] at hβ
  rcases hβ with (rfl | ⟨k, _, rfl⟩) | ⟨l₂, _, d, _, hd⟩
  · exact ⟨le_rfl, zero_le_one⟩
  · have hk1 : (1 : K) ≤ ((k + 1 : ℕ) : K) := by
      exact_mod_cast Nat.succ_le_succ (Nat.zero_le k)
    have hpos : (0 : K) < ((k + 1 : ℕ) : K) := by linarith
    refine ⟨inv_nonneg.mpr hpos.le, ?_⟩
    exact inv_le_one_of_one_le₀ hk1
  · split_ifs at hd with h0 h01
    cases hd
    exact h01

omit [IsStrictOrderedRing K] in
/-- Cardinality bound `|B| ≤ (m + 1) + (n + 1) * (n * m + 1) = O(n^2 m)` (Section 4, line 445). -/
theorem betaCandidates_length_le (n m r : ℕ) :
    (betaCandidates (K := K) n m r).length ≤ (m + 1) + (n + 1) * (n * m + 1) := by
  simp only [betaCandidates, List.length_append, List.length_cons, List.length_map,
    List.length_range]
  refine Nat.add_le_add_left ?_ (m + 1)
  rw [List.length_flatMap]
  calc ((List.range (n + 1)).map fun l₂ : ℕ ↦ _).sum
      ≤ ((List.range (n + 1)).map fun _ ↦ n * m + 1).sum := by
        apply List.sum_le_sum
        intro l₂ _
        exact (List.length_filterMap_le _ _).trans (by simp)
    _ = (n + 1) * (n * m + 1) := by simp

/-- Every `β ∈ [0, 1]` satisfying `IsLemma2BetaVal n m r β` (with `1 ≤ m`) belongs to
`betaCandidates n m r`. -/
theorem mem_betaCandidates_of_isLemma2BetaVal {n m r : ℕ} (hm : 1 ≤ m) {β : K}
    (h01 : 0 ≤ β ∧ β ≤ 1) (hβ : IsLemma2BetaVal n m r β) :
    β ∈ betaCandidates n m r := by
  simp only [betaCandidates, List.mem_append, List.mem_cons, List.mem_map, List.mem_range,
    List.mem_flatMap, List.mem_filterMap]
  rcases hβ with (rfl | ⟨k, hk1, hkm, rfl⟩) | ⟨l₁, l₂, l₃, hl1, hl2, _, hl3, hne, rfl⟩
  · exact Or.inl (Or.inl rfl)
  · exact Or.inl (Or.inr ⟨k - 1, by omega, by simp [Nat.sub_add_cancel hk1]⟩)
  · right
    refine ⟨l₂, by omega, (l₁ : ℤ) - (l₃ : ℤ), ?_, ?_⟩
    · have hl3_le : l₃ ≤ n * (m - 1) := hl3.trans (Nat.mul_le_mul_right _ hl2)
      let t : ℕ := l₁ + n * (m - 1) - l₃
      refine ⟨t, ?_, ?_⟩
      · have hle : n * (m - 1) + n = n * m := by
          obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
          simp [Nat.mul_succ]
        dsimp only [t]; omega
      · dsimp only [t]; omega
    · have hd_ne : ((l₁ : ℤ) - (l₃ : ℤ)) ≠ 0 := by
        intro h0
        apply hne
        have : (((l₁ : ℤ) - (l₃ : ℤ) : ℤ) : K) = 0 := by exact_mod_cast h0
        simpa using this
      have hcast : (((l₁ : ℤ) - (l₃ : ℤ) : ℤ) : K) = (l₁ : K) - (l₃ : K) := by push_cast; rfl
      simp only [hd_ne, ↓reduceIte, hcast, h01.1, h01.2, and_self]

/-- For every vertex solution `z` of LP (Eqs. (15)–(20)), its `β`-coordinate
lies in `betaCandidates inst.n inst.maxGroupSize inst.r`. -/
theorem vertex_beta_mem_betaCandidates {inst : RRRSInstance K} {x : ItemIdx inst → K}
    (hx : x ∈ firstStageSet inst) {z : AdvVar inst → K}
    (hz : z ∈ Set.extremePoints K (advPolyhedron inst x)) :
    advBeta z ∈ betaCandidates inst.n inst.maxGroupSize inst.r :=
  mem_betaCandidates_of_isLemma2BetaVal inst.maxGroupSize_pos (vertex_beta_bounds hz)
    (lemma_vertex_characterization hx hz).2

end BetaCandidates

end Papers.arxiv_2608_15836
