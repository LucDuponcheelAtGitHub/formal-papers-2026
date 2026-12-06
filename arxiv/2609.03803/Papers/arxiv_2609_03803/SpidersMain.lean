module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fei-Huang Chang, Ma-Lian Chia, David Kuo,
   Guan-Ting Lai, "List-distance consistent vertices in trees are confined to a path",
   arXiv:2609.03803, https://arxiv.org/abs/2609.03803. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_03803.SpiderNatural
public import Papers.arxiv_2609_03803.SpiderStructure
public import Papers.arxiv_2609_03803.TwoLeaves

import Mathlib.Tactic.IntervalCases

/-!
# Exact List-Distance Consistency of Spiders

Formalization of Sections 5.4, 5.5, and the complete spider classification theorem of
Chang–Chia–Kuo–Lai (`arXiv:2609.03803`):

* `theorem_spiderlong` (`thm:spiderlong`): `ldc(G)` for spiders with `k ≥ 3` and `ℓ_1 ≥ 2`.
* `theorem_spider3short` (`thm:spider3short`): `ldc(SP(w; 1, ℓ_2, ℓ_3)) = ℓ_3 + 2`.
* `proposition_spiderk4` (`prop:spiderk4`): `⌈ℓ_k / 2⌉ + 1 ≤ ldc(G) ≤ ⌈ℓ_k / 2⌉ + 2` for `k ≥ 4`,
  `ℓ_1 = 1`, `ℓ_k ≥ 2`, and structural characterization when `ldc(G) = ⌈ℓ_k / 2⌉ + 2` (`ℓ_k ≥ 3`).
* `IsExceptionalSpider` (`eq:exclist`) & `theorem_spiderexc` (`thm:spiderexc`): sufficiency of the
  exceptional parameter ranges (`spiders.tex:660-732`).
* `proposition_excnecessary` (`prop:excnecessary`) & `lemma_excrange` (`lem:excrange`): necessary
  ball-count bounds `M_t ≤ t + 2` (`spiders.tex:737-834`).
* `theorem_spiderfull` (`thm:spiderfull`) & `theorem_spidersummary` (`thm:spidersummary`): exact
  characterization for `k ≥ 4`, `ℓ_1 = 1`, `ℓ_k ≥ 2` and complete five-case determination.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_03803

open SimpleGraph

section SpiderHelpers

private theorem fin_zero_le {k : ℕ} (i : Fin k) :
    (⟨0, Nat.zero_lt_of_lt i.isLt⟩ : Fin k) ≤ i := Fin.le_def.mpr (Nat.zero_le _)

private theorem fin_le_sub_one {k : ℕ} (i : Fin k) :
    i ≤ ⟨k - 1, by have := i.isLt; omega⟩ := by change i.val ≤ k - 1; have := i.isLt; omega

private theorem fin4_one_le_of_ne_zero {i : Fin 4} (hi : i ≠ 0) : (1 : Fin 4) ≤ i := by
  fin_cases i <;> simp at hi ⊢

private theorem some_sigma_inj {k : ℕ} {legs : Fin k → ℕ} (i : Fin k) :
    Function.Injective (fun j : Fin (legs i) ↦
      (some ⟨i, j⟩ : Option (Σ i' : Fin k, Fin (legs i')))) := fun _ _ h ↦
  eq_of_heq (Sigma.mk.inj_iff.mp (Option.some.inj h)).2

private theorem card_univ_erase_erase {k : ℕ} {i₀ i₁ : Fin k} (hne : i₁ ≠ i₀) :
    (((Finset.univ : Finset (Fin k)).erase i₀).erase i₁).card = k - 2 := by
  rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩),
    Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]; omega

private theorem spiderLegVertex_eq_of_eq {ι : Type*} (legs : ι → ℕ) (i : ι) {j₁ j₂ : ℕ}
    (h11 : 1 ≤ j₁) (h12 : j₁ ≤ legs i) (h21 : 1 ≤ j₂) (h22 : j₂ ≤ legs i) (h : j₁ = j₂) :
    spiderLegVertex legs i j₁ h11 h12 = spiderLegVertex legs i j₂ h21 h22 := by subst h; rfl

private theorem spiderLegVertex_congr_idx {ι : Type*} (legs : ι → ℕ) {i₁ i₂ : ι} {j₁ j₂ : ℕ}
    (h11 : 1 ≤ j₁) (h12 : j₁ ≤ legs i₁) (h21 : 1 ≤ j₂) (h22 : j₂ ≤ legs i₂)
    (hi : i₁ = i₂) (hj : j₁ = j₂) :
    spiderLegVertex legs i₁ j₁ h11 h12 = spiderLegVertex legs i₂ j₂ h21 h22 := by subst hi hj; rfl

private theorem labelDist_eq_max_sub {V : Type*} [Fintype V] (c : VertexLabeling V) (u v : V) :
    labelDist c u v =
      (oneBasedLabel c u - oneBasedLabel c v) + (oneBasedLabel c v - oneBasedLabel c u) := by
  rcases le_total (oneBasedLabel c u) (oneBasedLabel c v) with h | h
  · rw [labelDist_of_le c h]; omega
  · rw [labelDist_of_ge c h]; omega

private theorem dist_spiderGraph_some_some_nat {ι : Type*} [DecidableEq ι] (legs : ι → ℕ)
    (p q : Σ i : ι, Fin (legs i)) :
    (spiderGraph legs).dist (some p) (some q) =
      if p.1 = q.1 then (p.2.val - q.2.val) + (q.2.val - p.2.val) else p.2.val + q.2.val + 2 := by
  rw [dist_spiderGraph_some_some]; split_ifs <;> omega

private theorem card_consistentSet_le_path_vertices {k : ℕ} (legs : Fin k → ℕ)
    (c : VertexLabeling (Option (Σ i : Fin k, Fin (legs i))))
    (hS : 2 ≤ (consistentSet (spiderGraph legs) c).card)
    {a b : Option (Σ i : Fin k, Fin (legs i))}
    (ha_mem : a ∈ consistentSet (spiderGraph legs) c)
    (hb_mem : b ∈ consistentSet (spiderGraph legs) c)
    (ha_min : ∀ x ∈ consistentSet (spiderGraph legs) c, oneBasedLabel c a ≤ oneBasedLabel c x)
    (hb_max : ∀ x ∈ consistentSet (spiderGraph legs) c, oneBasedLabel c x ≤ oneBasedLabel c b) :
    (consistentSet (spiderGraph legs) c).card ≤
      ((isTree_spiderGraph legs).uniquePath a b).length + 1 :=
  (Finset.card_le_card fun x hx ↦ List.mem_toFinset.mpr
    ((theorem_path (isTree_spiderGraph legs) c hS ha_mem hb_mem ha_min hb_max).1 x hx)).trans
    ((List.toFinset_card_le _).trans (by rw [Walk.length_support]))

private theorem exists_min_max_consistent {V : Type*} [Fintype V] (G : SimpleGraph V)
    (c : VertexLabeling V) (hS : 2 ≤ (consistentSet G c).card) :
    ∃ a b : V, a ∈ consistentSet G c ∧ b ∈ consistentSet G c ∧
      (∀ x ∈ consistentSet G c, oneBasedLabel c a ≤ oneBasedLabel c x) ∧
      (∀ x ∈ consistentSet G c, oneBasedLabel c x ≤ oneBasedLabel c b) := by
  have hne : (consistentSet G c).Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨a, ha_mem, ha_min⟩ := Finset.exists_min_image (consistentSet G c) (oneBasedLabel c) hne
  obtain ⟨b, hb_mem, hb_max⟩ := Finset.exists_max_image (consistentSet G c) (oneBasedLabel c) hne
  exact ⟨a, b, ha_mem, hb_mem, ha_min, hb_max⟩

private theorem satisfiesB2_bounds {k : ℕ} {legs : Fin k → ℕ}
    {a b : Option (Σ i : Fin k, Fin (legs i))} {i₀ i₁ : Fin k}
    (hb2 : SatisfiesB2 legs a b i₀ i₁) :
    let p := (isTree_spiderGraph legs).uniquePath a b; let m := p.length + 1
    i₀ ≠ i₁ ∧ 3 ≤ m ∧ 1 ≤ legs i₀ ∧ m - 2 ≤ legs i₁ ∧
      (∀ (h1 : 1 ≤ legs i₀), a = spiderLegVertex legs i₀ 1 le_rfl h1) ∧
      (∀ (hm1 : 1 ≤ m - 2) (hm2 : m - 2 ≤ legs i₁),
        b = spiderLegVertex legs i₁ (m - 2) hm1 hm2) ∧
      (∀ z ∈ p.support, z = none ∨
        (∃ (h1 : 1 ≤ legs i₀), z = spiderLegVertex legs i₀ 1 le_rfl h1) ∨
        (∃ (j : ℕ) (hj1 : 1 ≤ j) (hj2 : j ≤ legs i₁),
          j ≤ m - 2 ∧ z = spiderLegVertex legs i₁ j hj1 hj2)) := by
  dsimp only; let p := (isTree_spiderGraph legs).uniquePath a b
  have hplen_eq : p.length = ((isTree_spiderGraph legs).uniquePath a b).length := rfl
  obtain ⟨hne, hm3, ⟨h1_i₀, hp0⟩, hp1, hpr⟩ := hb2
  obtain ⟨hm2_i₁, hpm1⟩ := hpr p.length (by omega) (by omega)
  refine ⟨hne, hm3, h1_i₀, by omega, fun _ ↦ by rw [← p.getVert_zero, hp0],
    fun hm1 hm2 ↦ p.getVert_length.symm.trans
      (hpm1.trans (spiderLegVertex_eq_of_eq legs i₁ (by omega) hm2_i₁ hm1 hm2 (by omega))),
    fun z hz ↦ ?_⟩
  obtain ⟨r, hr_eq, hr_le⟩ := Walk.mem_support_iff_exists_getVert.mp hz
  by_cases hr0 : r = 0
  · exact Or.inr (Or.inl ⟨h1_i₀, by rw [← hr_eq, hr0, hp0]⟩)
  by_cases hr1 : r = 1
  · exact Or.inl (by rw [← hr_eq, hr1, hp1])
  · obtain ⟨hr_leg, hpr_eq⟩ := hpr r (by omega) (by omega)
    exact Or.inr (Or.inr ⟨r - 1, by omega, hr_leg, by omega, by rw [← hr_eq, hpr_eq]⟩)

private theorem exists_satisfiesB2_of_getVert_one_eq_none {k : ℕ} (legs : Fin k → ℕ)
    {a b : Option (Σ i : Fin k, Fin (legs i))}
    (hm3 : 3 ≤ ((isTree_spiderGraph legs).uniquePath a b).length + 1)
    (hp1 : ((isTree_spiderGraph legs).uniquePath a b).getVert 1 = none) :
    ∃ i₀ i₁ : Fin k, SatisfiesB2 legs a b i₀ i₁ := by
  let hT := isTree_spiderGraph legs; let p := hT.uniquePath a b
  have hplen_eq : p.length = ((isTree_spiderGraph legs).uniquePath a b).length := rfl
  have hP := hT.uniquePath_isPath a b; have hplen : 2 ≤ p.length := by omega
  have htwo : IsTwoLegThroughBodyPath legs p := by
    rcases lemma_bodypos_part1 legs hP with ⟨h1, _⟩ | ⟨⟨h2, _⟩ | ⟨h3, _⟩, _⟩
    · exact absurd (hp1 ▸ p.getVert_mem_support 1) h1.1
    · exfalso; rcases h2.2 with ⟨_, _, hlen0⟩ | ⟨_, _, _, _, _, ⟨hu, _, _, _⟩ | ⟨_, hv, _, _⟩⟩
      · omega
      · have := hP.getVert_injOn (by simp) (by change 1 ≤ p.length; omega)
          (p.getVert_zero.trans (hu.trans hp1.symm)); omega
      · have := hP.getVert_injOn (Set.mem_ofPred.mpr (le_rfl : p.length ≤ p.length))
          (by change 1 ≤ p.length; omega) (p.getVert_length.trans (hv.trans hp1.symm)); omega
    · exact h3
  obtain ⟨_, i₀, i₁, r₀, r₁, hr₀1, hr₀2, hr₁1, hr₁2, hne, ha_eq, _, hlen, hpr₀, _, hright⟩ := htwo
  have hr₀_eq : r₀ = 1 :=
    hP.getVert_injOn (by change r₀ ≤ p.length; omega) (by change 1 ≤ p.length; omega)
      (hpr₀.trans hp1.symm)
  subst hr₀_eq
  refine ⟨i₀, i₁, hne, hm3, ⟨hr₀2, p.getVert_zero.trans ha_eq⟩, hp1, fun r hr2 hrm ↦ ?_⟩
  obtain ⟨_, ht2, hget⟩ := hright (r - 1) (by omega) (by omega)
  rw [show 1 + (r - 1) = r by omega] at hget; exact ⟨ht2, hget⟩

private theorem exists_satisfiesB2_of_none_mem {k : ℕ} (hk : 3 ≤ k) (legs : Fin k → ℕ)
    (hpos : ∀ i : Fin k, 1 ≤ legs i)
    (c : VertexLabeling (Option (Σ i : Fin k, Fin (legs i))))
    (hS : 2 ≤ (consistentSet (spiderGraph legs) c).card)
    {a b : Option (Σ i : Fin k, Fin (legs i))}
    (ha_mem : a ∈ consistentSet (spiderGraph legs) c)
    (hb_mem : b ∈ consistentSet (spiderGraph legs) c)
    (ha_min : ∀ x ∈ consistentSet (spiderGraph legs) c, oneBasedLabel c a ≤ oneBasedLabel c x)
    (hb_max : ∀ x ∈ consistentSet (spiderGraph legs) c, oneBasedLabel c x ≤ oneBasedLabel c b)
    (hm4 : 4 ≤ ((isTree_spiderGraph legs).uniquePath a b).length + 1)
    (hnone : none ∈ ((isTree_spiderGraph legs).uniquePath a b).support)
    (hend_not : none ∉ ({((isTree_spiderGraph legs).uniquePath a b).getVert 0,
      ((isTree_spiderGraph legs).uniquePath a b).getVert
        (((isTree_spiderGraph legs).uniquePath a b).length + 1 - 1)} : Finset _)) :
    ∃ (c' : VertexLabeling (Option (Σ i : Fin k, Fin (legs i))))
      (i₀ i₁ : Fin k) (a' b' : Option (Σ i : Fin k, Fin (legs i))),
      (c' = c ∨ c' = reverseLabeling c) ∧
      (consistentSet (spiderGraph legs) c').card = (consistentSet (spiderGraph legs) c).card ∧
      a' ∈ consistentSet (spiderGraph legs) c' ∧ b' ∈ consistentSet (spiderGraph legs) c' ∧
      (∀ x ∈ consistentSet (spiderGraph legs) c', oneBasedLabel c' a' ≤ oneBasedLabel c' x) ∧
      (∀ x ∈ consistentSet (spiderGraph legs) c', oneBasedLabel c' x ≤ oneBasedLabel c' b') ∧
      SatisfiesB2 legs a' b' i₀ i₁ ∧
      ((isTree_spiderGraph legs).uniquePath a' b').length + 1 =
        ((isTree_spiderGraph legs).uniquePath a b).length + 1 := by
  let hT := isTree_spiderGraph legs; let p := hT.uniquePath a b
  have hplen_eq : p.length = ((isTree_spiderGraph legs).uniquePath a b).length := rfl
  have hpos4 : none ∈ ({p.getVert 0, p.getVert 1, p.getVert (p.length + 1 - 2),
      p.getVert (p.length + 1 - 1)} : Finset _) := by
    by_cases hm5 : 5 ≤ p.length + 1
    · exact (lemma_bodypos hk legs hpos c hS ha_mem hb_mem ha_min hb_max).2 hm5 hnone
    · obtain ⟨r, hr_eq, _⟩ := Walk.mem_support_iff_exists_getVert.mp hnone
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rcases (by omega : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3) with rfl | rfl | rfl | rfl
      · exact Or.inl hr_eq.symm
      · exact Or.inr (Or.inl hr_eq.symm)
      · exact Or.inr (Or.inr (Or.inl (hr_eq.symm.trans (congrArg p.getVert (by omega)))))
      · exact Or.inr (Or.inr (Or.inr (hr_eq.symm.trans (congrArg p.getVert (by omega)))))
  simp only [Finset.mem_insert, Finset.mem_singleton] at hend_not hpos4; push Not at hend_not
  rcases hpos4 with h0 | h1 | hm2' | hm1'
  · exact absurd h0 hend_not.1
  · obtain ⟨i₀, i₁, hb2⟩ := exists_satisfiesB2_of_getVert_one_eq_none legs (by omega) h1.symm
    exact ⟨c, i₀, i₁, a, b, Or.inl rfl, rfl, ha_mem, hb_mem, ha_min, hb_max, hb2, rfl⟩
  · have hrev_set := consistentSet_reverseLabeling (spiderGraph legs) c
    have hprev := (hT.uniquePath_reverse a b).symm
    have hp'1 : (hT.uniquePath b a).getVert 1 = none := by
      rw [hprev, p.getVert_reverse 1, show p.length - 1 = p.length + 1 - 2 by omega]
      exact hm2'.symm
    obtain ⟨i₀, i₁, hb2⟩ := exists_satisfiesB2_of_getVert_one_eq_none legs
      (by rw [hprev, Walk.length_reverse]; omega) hp'1
    refine ⟨reverseLabeling c, i₀, i₁, b, a, Or.inr rfl, congrArg Finset.card hrev_set,
      hrev_set ▸ hb_mem, hrev_set ▸ ha_mem, ?_, ?_, hb2, by rw [hprev, Walk.length_reverse]⟩
    · intro x hx; rw [hrev_set] at hx
      rw [oneBasedLabel_reverseLabeling, oneBasedLabel_reverseLabeling]; have := hb_max x hx; omega
    · intro x hx; rw [hrev_set] at hx
      rw [oneBasedLabel_reverseLabeling, oneBasedLabel_reverseLabeling]; have := ha_min x hx; omega
  · exact absurd hm1' hend_not.2

private theorem spider_ldc_le_of_path_bound {k : ℕ} (legs : Fin k → ℕ)
    (B : ℕ) (h1 : 1 ≤ B)
    (hpath : ∀ (c : VertexLabeling (Option (Σ i : Fin k, Fin (legs i))))
      (_hS : 2 ≤ (consistentSet (spiderGraph legs) c).card)
      {a b : Option (Σ i : Fin k, Fin (legs i))},
      a ∈ consistentSet (spiderGraph legs) c → b ∈ consistentSet (spiderGraph legs) c →
      (∀ x ∈ consistentSet (spiderGraph legs) c, oneBasedLabel c a ≤ oneBasedLabel c x) →
      (∀ x ∈ consistentSet (spiderGraph legs) c, oneBasedLabel c x ≤ oneBasedLabel c b) →
      ((isTree_spiderGraph legs).uniquePath a b).length + 1 ≤ B) :
    listDistanceConsistency (spiderGraph legs) ≤ B := by
  refine listDistanceConsistency_le_of_forall fun c ↦ ?_
  by_cases hS : 2 ≤ (consistentSet (spiderGraph legs) c).card
  · obtain ⟨a, b, ha_mem, hb_mem, ha_min, hb_max⟩ :=
      exists_min_max_consistent (spiderGraph legs) c hS
    exact (card_consistentSet_le_path_vertices legs c hS ha_mem hb_mem ha_min hb_max).trans
      (hpath c hS ha_mem hb_mem ha_min hb_max)
  · omega

private theorem consistentSet_sdiff_subset_leg {k : ℕ} (hk4 : 4 ≤ k) (legs : Fin k → ℕ)
    (hpos : ∀ i : Fin k, 1 ≤ legs i)
    (c : VertexLabeling (Option (Σ i : Fin k, Fin (legs i))))
    (hS : 2 ≤ (consistentSet (spiderGraph legs) c).card)
    {a b : Option (Σ i : Fin k, Fin (legs i))}
    (ha_mem : a ∈ consistentSet (spiderGraph legs) c)
    (hb_mem : b ∈ consistentSet (spiderGraph legs) c)
    (ha_min : ∀ x ∈ consistentSet (spiderGraph legs) c, oneBasedLabel c a ≤ oneBasedLabel c x)
    (hb_max : ∀ x ∈ consistentSet (spiderGraph legs) c, oneBasedLabel c x ≤ oneBasedLabel c b)
    {i₀ i₁ : Fin k} (hb2 : SatisfiesB2 legs a b i₀ i₁)
    (hm4 : 4 ≤ ((isTree_spiderGraph legs).uniquePath a b).length + 1) :
    ∀ x ∈ consistentSet (spiderGraph legs) c \ {a},
      ∃ (j : ℕ) (hj1 : 1 ≤ j) (hj2 : j ≤ legs i₁), x = spiderLegVertex legs i₁ j hj1 hj2 := by
  intro x hx; rw [Finset.mem_sdiff, Finset.mem_singleton] at hx
  have hnone_not := (lemma_B2short hk4 legs hpos c hS ha_mem hb_mem ha_min hb_max hb2 hm4).1
  let p := (isTree_spiderGraph legs).uniquePath a b
  obtain ⟨r, hr_eq, hr_le⟩ := Walk.mem_support_iff_exists_getVert.mp
    ((theorem_path (isTree_spiderGraph legs) c hS ha_mem hb_mem ha_min hb_max).1 x hx.1)
  change p.getVert r = x at hr_eq
  have hr_ne0 : r ≠ 0 := fun h0 ↦ hx.2 (by rw [← hr_eq, h0, p.getVert_zero])
  have hr_ne1 : r ≠ 1 := fun h1 ↦ hnone_not ((hr_eq.symm.trans (h1 ▸ hb2.2.2.2.1)) ▸ hx.1)
  obtain ⟨hr_leg, hpr⟩ := hb2.2.2.2.2 r (by omega) (by omega)
  exact ⟨r - 1, by omega, hr_leg, by rw [← hr_eq, hpr]⟩

private noncomputable def excludedLegBall {k : ℕ} (legs : Fin k → ℕ) (i₀ i₁ : Fin k) (t : ℕ) :
    Finset (Option (Σ i : Fin k, Fin (legs i))) :=
  ((Finset.univ.erase i₀).erase i₁).biUnion fun i ↦
    (Finset.Icc 1 (min (legs i) t)).attach.image fun j ↦
      spiderLegVertex legs i j.1 (by have := (Finset.mem_Icc.mp j.2).1; omega)
        ((Finset.mem_Icc.mp j.2).2.trans (Nat.min_le_left _ _))

private theorem card_excludedLegBall {k : ℕ} (legs : Fin k → ℕ) (i₀ i₁ : Fin k) (t : ℕ) :
    (excludedLegBall legs i₀ i₁ t).card = twoLegsExcludedBallCount legs i₀ i₁ t := by
  unfold excludedLegBall; rw [twoLegsExcludedBallCount_def, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.card_image_of_injective _ (fun _ _ heq ↦ Subtype.ext (spiderLegVertex_inj heq).2),
      Finset.card_attach, Nat.card_Icc]; omega
  · intro _ _ _ _ hne'
    simp only [Function.onFun, Finset.disjoint_left, Finset.mem_image, Finset.mem_attach,
      true_and, Subtype.exists]
    rintro x ⟨_, _, rfl⟩ ⟨_, _, heq⟩; exact hne' (spiderLegVertex_inj heq).1.symm

private theorem excludedLegBall_ball_and_not_support {k : ℕ} (legs : Fin k → ℕ)
    {a b : Option (Σ i : Fin k, Fin (legs i))} {i₀ i₁ : Fin k}
    (hb2 : SatisfiesB2 legs a b i₀ i₁) (t : ℕ)
    {x : Option (Σ i : Fin k, Fin (legs i))} (hx : x ∈ excludedLegBall legs i₀ i₁ t) :
    x ∈ (spiderGraph legs).closedBallFinset a (t + 1) ∧
      x ∉ ((isTree_spiderGraph legs).uniquePath a b).support := by
  simp only [excludedLegBall, Finset.mem_biUnion, Finset.mem_erase, Finset.mem_univ, and_true,
    Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists, Finset.mem_Icc] at hx
  obtain ⟨i, ⟨hi1, hi0'⟩, j, ⟨hj1, hj_min⟩, rfl⟩ := hx
  obtain ⟨_, _, h1_i₀, _, ha_f, _, hsupp⟩ := satisfiesB2_bounds hb2
  refine ⟨by rw [(isTree_spiderGraph legs).connected.mem_closedBallFinset_iff, ha_f h1_i₀,
    dist_spiderGraph_leg_diff legs hi0'.symm]; omega, fun hmem ↦ ?_⟩
  rcases hsupp _ hmem with hnone | ⟨_, heq⟩ | ⟨_, _, _, _, heq⟩
  · exact spiderLegVertex_ne_none legs i j hj1 _ hnone
  · exact hi0' (spiderLegVertex_inj heq).1
  · exact hi1 (spiderLegVertex_inj heq).1

private theorem some_leaf_eq {k : ℕ} (legs : Fin k → ℕ) {i : Fin k} (hi : legs i = 1)
    (j : Fin (legs i)) :
    (some ⟨i, j⟩ : Option (Σ i' : Fin k, Fin (legs i'))) = some ⟨i, ⟨0, by omega⟩⟩ := by
  have hj0 : j = ⟨0, by omega⟩ := Fin.ext (by have := j.isLt; omega); rw [hj0]

private theorem none_not_mem_endpoints_of_bodyend {k : ℕ} (hk4 : 4 ≤ k) (legs : Fin k → ℕ)
    (hpos : ∀ i : Fin k, 1 ≤ legs i)
    (c : VertexLabeling (Option (Σ i : Fin k, Fin (legs i))))
    (hS : 2 ≤ (consistentSet (spiderGraph legs) c).card)
    {a b : Option (Σ i : Fin k, Fin (legs i))}
    (ha_mem : a ∈ consistentSet (spiderGraph legs) c)
    (hb_mem : b ∈ consistentSet (spiderGraph legs) c)
    (ha_min : ∀ x ∈ consistentSet (spiderGraph legs) c, oneBasedLabel c a ≤ oneBasedLabel c x)
    (hb_max : ∀ x ∈ consistentSet (spiderGraph legs) c, oneBasedLabel c x ≤ oneBasedLabel c b)
    (hgt : (legs ⟨k - 1, by omega⟩ + 1) / 2 + 1 <
      ((isTree_spiderGraph legs).uniquePath a b).length + 1) :
    none ∉ ({((isTree_spiderGraph legs).uniquePath a b).getVert 0,
      ((isTree_spiderGraph legs).uniquePath a b).getVert
        (((isTree_spiderGraph legs).uniquePath a b).length + 1 - 1)} : Finset _) := fun hend ↦ by
  have hbe := (lemma_bodyend legs hpos c hS ha_mem hb_mem ha_min hb_max hend).1 hk4
  have := hpos ⟨k - 1, by omega⟩; omega

private theorem leafPriority_other_ge {k : ℕ} (legs : Fin k → ℕ)
    {i₀ i₁ : Fin k} (hne : i₁ ≠ i₀) (h0 : legs i₀ = 1)
    {iy : Fin k} (hy1 : iy ≠ i₁) (hy0 : iy ≠ i₀) (jy : Fin (legs iy)) :
    legs i₁ + 3 ≤ oneBasedLabel (leafPriorityNaturalLabeling legs hne) (some ⟨iy, jy⟩) := by
  set c := leafPriorityNaturalLabeling legs hne
  have hpos := (oneBasedLabel_bounds c (some ⟨iy, jy⟩)).1
  by_contra hlt
  have hle : oneBasedLabel c (some ⟨iy, jy⟩) ≤ legs i₁ + 2 := by omega
  rcases (by omega : oneBasedLabel c (some ⟨iy, jy⟩) = legs i₁ + 2 ∨
      oneBasedLabel c (some ⟨iy, jy⟩) = legs i₁ + 1 ∨
      oneBasedLabel c (some ⟨iy, jy⟩) ≤ legs i₁) with h2 | h1 | hleg
  · have h := oneBasedLabel_injective c
      (h2.trans (oneBasedLabel_leafPriorityNaturalLabeling_leaf legs hne h0).symm)
    exact hy0 (congrArg Sigma.fst (Option.some.inj h))
  · have h := oneBasedLabel_injective c
      (h1.trans (oneBasedLabel_leafPriorityNaturalLabeling_none legs hne).symm)
    simp at h
  · let j' : Fin (legs i₁) := ⟨legs i₁ - oneBasedLabel c (some ⟨iy, jy⟩), by omega⟩
    have hj'_lbl : oneBasedLabel c (some ⟨i₁, j'⟩) = oneBasedLabel c (some ⟨iy, jy⟩) := by
      have h1 := oneBasedLabel_leafPriorityNaturalLabeling_leg legs hne j'
      change oneBasedLabel c (some ⟨i₁, j'⟩) = legs i₁ - j'.val at h1
      rw [h1]; dsimp only [j']; omega
    have h := oneBasedLabel_injective c hj'_lbl.symm
    exact hy1 (congrArg Sigma.fst (Option.some.inj h))

private theorem leafPriority_other_lt_of_lt {k : ℕ} (legs : Fin k → ℕ)
    {i₀ i₁ : Fin k} (hne : i₁ ≠ i₀) (h0 : legs i₀ = 1)
    (hv₀ : some ⟨i₀, ⟨0, by omega⟩⟩ ∈
      consistentSet (spiderGraph legs) (leafPriorityNaturalLabeling legs hne))
    {ix iy : Fin k} (hx1 : ix ≠ i₁) (hx0 : ix ≠ i₀) (hy1 : iy ≠ i₁) (hy0 : iy ≠ i₀)
    (jx : Fin (legs ix)) (jy : Fin (legs iy)) (hlt : jx.val < jy.val) :
    oneBasedLabel (leafPriorityNaturalLabeling legs hne) (some ⟨ix, jx⟩) <
      oneBasedLabel (leafPriorityNaturalLabeling legs hne) (some ⟨iy, jy⟩) := by
  have hconn := (isTree_spiderGraph legs).connected
  have hcons := (lemma_ball hconn (leafPriorityNaturalLabeling legs hne)
    (some ⟨i₀, ⟨0, by omega⟩⟩)).mp (mem_consistentSet.mp hv₀) (jx.val + 2)
    (some ⟨ix, jx⟩) (some ⟨iy, jy⟩)
    (by rw [hconn.mem_closedBallFinset_iff, dist_spiderGraph_some_some]; simp [hx0.symm])
    (by rw [hconn.mem_closedBallFinset_iff, dist_spiderGraph_some_some]; simp [hy0.symm]; omega)
  have hge_x := leafPriority_other_ge legs hne h0 hx1 hx0 jx
  have hge_y := leafPriority_other_ge legs hne h0 hy1 hy0 jy
  have hle_lbl : oneBasedLabel (leafPriorityNaturalLabeling legs hne) (some ⟨ix, jx⟩) ≤
      oneBasedLabel (leafPriorityNaturalLabeling legs hne) (some ⟨iy, jy⟩) := by
    rw [labelDist_eq_max_sub, labelDist_eq_max_sub,
      oneBasedLabel_leafPriorityNaturalLabeling_leaf legs hne h0] at hcons
    omega
  have hne_lbl : oneBasedLabel (leafPriorityNaturalLabeling legs hne) (some ⟨ix, jx⟩) ≠
      oneBasedLabel (leafPriorityNaturalLabeling legs hne) (some ⟨iy, jy⟩) := by
    intro heq
    have hvinj := Option.some.inj (oneBasedLabel_injective _ heq)
    have hxi : ix = iy := congrArg Sigma.fst hvinj
    subst hxi
    have hji : jx = jy := eq_of_heq (Sigma.mk.inj_iff.mp hvinj).2
    subst hji; omega
  omega

private theorem leafPriority_leg_consistent_of_ge_half {k : ℕ} (legs : Fin k → ℕ)
    {i₀ i₁ : Fin k} (hne : i₁ ≠ i₀) (h0 : legs i₀ = 1)
    (hv₀ : some ⟨i₀, ⟨0, by omega⟩⟩ ∈
      consistentSet (spiderGraph legs) (leafPriorityNaturalLabeling legs hne))
    (j : Fin (legs i₁)) (hhalf : legs i₁ ≤ 2 * (j.val + 1) + 1) :
    some ⟨i₁, j⟩ ∈ consistentSet (spiderGraph legs) (leafPriorityNaturalLabeling legs hne) := by
  have hconn := (isTree_spiderGraph legs).connected
  rw [mem_consistentSet, lemma_ball hconn (leafPriorityNaturalLabeling legs hne)]
  intro r x y hx hy; rw [hconn.mem_closedBallFinset_iff] at hx hy
  have hu_lbl := oneBasedLabel_leafPriorityNaturalLabeling_leg legs hne j; have hjlt := j.isLt
  by_cases hr : r ≤ j.val + 1
  · have hdx : labelDist (leafPriorityNaturalLabeling legs hne) (some ⟨i₁, j⟩) x ≤ r := by
      rcases x with none | ⟨ix, jx⟩
      · rw [dist_spiderGraph_some_none] at hx
        rw [labelDist_eq_max_sub, hu_lbl, oneBasedLabel_leafPriorityNaturalLabeling_none]; omega
      · rw [dist_spiderGraph_some_some_nat] at hx; split_ifs at hx with hxi
        · change i₁ = ix at hxi; subst ix; dsimp only at hx
          rw [labelDist_eq_max_sub, hu_lbl, oneBasedLabel_leafPriorityNaturalLabeling_leg]; omega
        · dsimp only at hx; omega
    have hdy : r + 1 ≤ labelDist (leafPriorityNaturalLabeling legs hne) (some ⟨i₁, j⟩) y := by
      rcases y with none | ⟨iy, jy⟩
      · rw [dist_spiderGraph_some_none] at hy
        rw [labelDist_eq_max_sub, hu_lbl, oneBasedLabel_leafPriorityNaturalLabeling_none]; omega
      · rw [dist_spiderGraph_some_some_nat] at hy; split_ifs at hy with hyi
        · change i₁ = iy at hyi; subst iy; dsimp only at hy
          rw [labelDist_eq_max_sub, hu_lbl, oneBasedLabel_leafPriorityNaturalLabeling_leg]; omega
        · change i₁ ≠ iy at hyi; dsimp only at hy
          by_cases hy0 : iy = i₀
          · subst iy; rw [some_leaf_eq legs h0 jy, labelDist_eq_max_sub, hu_lbl,
              oneBasedLabel_leafPriorityNaturalLabeling_leaf legs hne h0]; omega
          · have := leafPriority_other_ge legs hne h0 hyi.symm hy0 jy
            rw [labelDist_eq_max_sub, hu_lbl]; omega
    omega
  · rcases y with none | ⟨iy, jy⟩
    · rw [dist_spiderGraph_some_none] at hy; omega
    · rw [dist_spiderGraph_some_some_nat] at hy; split_ifs at hy with hyi
      · change i₁ = iy at hyi; subst iy; have := jy.isLt; dsimp only at hy; omega
      · change i₁ ≠ iy at hyi; dsimp only at hy
        by_cases hy0 : iy = i₀
        · subst iy; have := jy.isLt; omega
        · have := leafPriority_other_ge legs hne h0 hyi.symm hy0 jy
          rw [labelDist_eq_max_sub, labelDist_eq_max_sub, hu_lbl]
          rcases x with none | ⟨ix, jx⟩
          · rw [oneBasedLabel_leafPriorityNaturalLabeling_none]; omega
          · rw [dist_spiderGraph_some_some_nat] at hx; split_ifs at hx with hxi
            · change i₁ = ix at hxi; subst ix; dsimp only at hx
              rw [oneBasedLabel_leafPriorityNaturalLabeling_leg]; omega
            · change i₁ ≠ ix at hxi; dsimp only at hx
              by_cases hx0 : ix = i₀
              · subst ix; rw [some_leaf_eq legs h0 jx,
                  oneBasedLabel_leafPriorityNaturalLabeling_leaf legs hne h0]; omega
              · have := leafPriority_other_lt_of_lt legs hne h0 hv₀ hxi.symm hx0
                  hyi.symm hy0 jx jy (by omega); omega

private theorem card_spider_leafPriority_lower {k : ℕ} (hk : 3 ≤ k) (legs : Fin k → ℕ)
    {i₀ i₁ : Fin k} (hne : i₁ ≠ i₀) (h0 : legs i₀ = 1) (hi1_pos : 1 ≤ legs i₁)
    (hcond : ∀ t : ℕ, 1 ≤ t → t ≤ legs i₁ - 1 →
      twoLegsExcludedBallCount legs i₀ i₁ t ≤ t + 2) :
    (legs i₁ + 1) / 2 + 2 ≤
      (consistentSet (spiderGraph legs) (leafPriorityNaturalLabeling legs hne)).card := by
  let S := consistentSet (spiderGraph legs) (leafPriorityNaturalLabeling legs hne)
  let v₀ : Option (Σ i : Fin k, Fin (legs i)) := some ⟨i₀, ⟨0, by omega⟩⟩
  have hv₀_mem : v₀ ∈ S := (lemma_leafconsistent hk legs hne h0).mpr hcond
  by_cases hi1_eq1 : legs i₁ = 1
  · have hconn := (isTree_spiderGraph legs).connected
    have hnone_mem : none ∈ S := by
      rw [mem_consistentSet, lemma_ball hconn (leafPriorityNaturalLabeling legs hne)]
      intro r x y hx hy; rw [hconn.mem_closedBallFinset_iff] at hx hy
      by_cases hr0 : r = 0
      · subst r; rcases x with none | _
        · simp [labelDist_self]
        · rw [dist_spiderGraph_none_some] at hx; omega
      · rcases y with none | ⟨iy, jy⟩
        · rw [dist_spiderGraph_none_none] at hy; omega
        · have hy1 : iy ≠ i₁ := fun h ↦ by
            subst iy; rw [dist_spiderGraph_none_some] at hy; have := jy.isLt; omega
          have hy0 : iy ≠ i₀ := fun h ↦ by
            subst iy; rw [dist_spiderGraph_none_some] at hy; have := jy.isLt; omega
          have := leafPriority_other_ge legs hne h0 hy1 hy0 jy
          rw [labelDist_eq_max_sub, labelDist_eq_max_sub,
            oneBasedLabel_leafPriorityNaturalLabeling_none]
          rcases x with none | ⟨ix, jx⟩
          · rw [oneBasedLabel_leafPriorityNaturalLabeling_none]; omega
          · by_cases hx1 : ix = i₁
            · subst ix; rw [oneBasedLabel_leafPriorityNaturalLabeling_leg]; omega
            · by_cases hx0 : ix = i₀
              · subst ix; rw [some_leaf_eq legs h0 jx,
                  oneBasedLabel_leafPriorityNaturalLabeling_leaf legs hne h0]; omega
              · rw [dist_spiderGraph_none_some] at hx hy
                have := leafPriority_other_lt_of_lt legs hne h0 hv₀_mem hx1 hx0 hy1 hy0
                  jx jy (by omega); omega
    have hle := Finset.card_le_card (show ({v₀, none, some ⟨i₁, ⟨0, by omega⟩⟩} :
        Finset (Option (Σ i : Fin k, Fin (legs i)))) ⊆ S from fun z hz ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl
      · exact hv₀_mem
      · exact hnone_mem
      · exact leafPriority_leg_consistent_of_ge_half legs hne h0 hv₀_mem ⟨0, by omega⟩
          (by dsimp; omega))
    rw [Finset.card_insert_of_notMem (by simp [v₀, hne.symm]),
      Finset.card_insert_of_notMem (by simp), Finset.card_singleton] at hle; dsimp [S] at hle; omega
  · let J := Finset.univ.filter fun j : Fin (legs i₁) ↦ legs i₁ ≤ 2 * (j.val + 1) + 1
    let A := J.image fun j : Fin (legs i₁) ↦
      (some ⟨i₁, j⟩ : Option (Σ i : Fin k, Fin (legs i)))
    have hJ_val : J.image Fin.val = Finset.Ico ((legs i₁ - 2) / 2) (legs i₁) := by
      ext m; simp only [J, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_Ico]
      exact ⟨by rintro ⟨⟨jv, hlt⟩, hj, rfl⟩; dsimp only at hj ⊢; omega,
        fun ⟨h1, h2⟩ ↦ ⟨⟨m, h2⟩, by dsimp only; omega, rfl⟩⟩
    have hsub : insert v₀ A ⊆ S := Finset.insert_subset hv₀_mem fun z hz ↦ by
      rw [Finset.mem_image] at hz; obtain ⟨j, hjJ, rfl⟩ := hz
      exact leafPriority_leg_consistent_of_ge_half legs hne h0 hv₀_mem j
        (Finset.mem_filter.mp hjJ).2
    have hle := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem (by simp [A, v₀, hne]),
      Finset.card_image_of_injective J (some_sigma_inj i₁),
      ← Finset.card_image_of_injective J Fin.val_injective, hJ_val, Nat.card_Ico] at hle
    dsimp [S] at hle; omega

private theorem hlbl_leg1_val_k3 (legs : Fin 3 → ℕ)
    (hl1 : legs 0 = 1) (hne : (2 : Fin 3) ≠ 0)
    (hv₀ : some ⟨0, ⟨0, by omega⟩⟩ ∈
      consistentSet (spiderGraph legs) (leafPriorityNaturalLabeling legs hne))
    (m : ℕ) (hm : m < legs 1) :
    oneBasedLabel (leafPriorityNaturalLabeling legs hne) (some ⟨1, ⟨m, hm⟩⟩) = legs 2 + 3 + m := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    have hge : legs 2 + 3 + m ≤
        oneBasedLabel (leafPriorityNaturalLabeling legs hne) (some ⟨1, ⟨m, hm⟩⟩) := by
      rcases Nat.eq_zero_or_pos m with rfl | hmpos
      · exact leafPriority_other_ge legs hne hl1 (by decide) (by decide) ⟨0, hm⟩
      · have := ih (m - 1) (by omega) (by omega)
        have := leafPriority_other_lt_of_lt legs hne hl1 hv₀ (ix := 1) (iy := 1)
          (by decide) (by decide) (by decide) (by decide) ⟨m - 1, by omega⟩ ⟨m, hm⟩
          (by dsimp only; omega)
        omega
    by_contra hne_eq
    obtain ⟨z, hz⟩ := exists_oneBasedLabel_eq (leafPriorityNaturalLabeling legs hne)
      (k := legs 2 + 3 + m) (by omega)
      (by have := (oneBasedLabel_bounds (leafPriorityNaturalLabeling legs hne)
            (some ⟨1, ⟨m, hm⟩⟩)).2; omega)
    rcases z with none | ⟨iz, jz⟩
    · rw [oneBasedLabel_leafPriorityNaturalLabeling_none] at hz; omega
    · fin_cases iz <;> dsimp only at jz hz <;> try simp only [Fin.zero_eta, Fin.mk_one] at jz hz
      · rw [some_leaf_eq legs hl1 jz,
          oneBasedLabel_leafPriorityNaturalLabeling_leaf legs hne hl1] at hz; omega
      · rcases lt_trichotomy jz.val m with hlt | rfl | hgt
        · have := ih jz.val hlt jz.isLt; rw [this] at hz; omega
        · exact hne_eq hz
        · have := leafPriority_other_lt_of_lt legs hne hl1 hv₀ (ix := 1) (iy := 1)
            (by decide) (by decide) (by decide) (by decide) ⟨m, hm⟩ jz hgt; omega
      · change oneBasedLabel (leafPriorityNaturalLabeling legs hne) (some ⟨(2 : Fin 3), jz⟩) =
          legs 2 + 3 + m at hz
        rw [oneBasedLabel_leafPriorityNaturalLabeling_leg legs hne jz] at hz; omega

private theorem leafPriority_consistent_k3 (legs : Fin 3 → ℕ)
    (_hpos : ∀ i : Fin 3, 1 ≤ legs i) (hl1 : legs 0 = 1) (hne : (2 : Fin 3) ≠ 0) :
    legs 2 + 2 ≤
      (consistentSet (spiderGraph legs) (leafPriorityNaturalLabeling legs hne)).card := by
  let S := consistentSet (spiderGraph legs) (leafPriorityNaturalLabeling legs hne)
  have hconn := (isTree_spiderGraph legs).connected
  let v₀ : Option (Σ i : Fin 3, Fin (legs i)) := some ⟨0, ⟨0, by simp [hl1]⟩⟩
  have hv₀_mem : v₀ ∈ S := (lemma_leafconsistent (by decide) legs hne hl1).mpr fun t ht1 _ ↦ by
    rw [twoLegsExcludedBallCount_def,
      show ((Finset.univ : Finset (Fin 3)).erase 0).erase 2 = {1} by decide, Finset.sum_singleton]
    omega
  let f3 : Option (Σ i : Fin 3, Fin (legs i)) → ℕ
    | none => legs 2 + 1 | some ⟨0, _⟩ => legs 2 + 2
    | some ⟨1, j⟩ => legs 2 + 3 + j.val | some ⟨2, j⟩ => legs 2 - j.val
  have hf3 : ∀ x, oneBasedLabel (leafPriorityNaturalLabeling legs hne) x = f3 x := by
    rintro (none | ⟨i, j⟩)
    · exact oneBasedLabel_leafPriorityNaturalLabeling_none legs hne
    · fin_cases i
      · exact (congrArg (oneBasedLabel (leafPriorityNaturalLabeling legs hne))
          (some_leaf_eq legs hl1 j)).trans
          (oneBasedLabel_leafPriorityNaturalLabeling_leaf legs hne hl1)
      · dsimp only at j; exact hlbl_leg1_val_k3 legs hl1 hne hv₀_mem j.val j.isLt
      · exact oneBasedLabel_leafPriorityNaturalLabeling_leg legs hne j
  have hnone_mem : none ∈ S := by
    rw [mem_consistentSet, lemma_ball hconn (leafPriorityNaturalLabeling legs hne)]
    intro r x y hx hy; rw [hconn.mem_closedBallFinset_iff] at hx hy
    rw [labelDist_eq_max_sub, labelDist_eq_max_sub, hf3, hf3, hf3]
    rcases x with none | ⟨ix, jx⟩ <;> rcases y with none | ⟨iy, jy⟩
    · exact absurd hx hy
    · rw [dist_spiderGraph_none_some] at hy; have := jy.isLt
      fin_cases iy <;> simp [f3, hl1] at this ⊢
    · simp at hy
    · rw [dist_spiderGraph_none_some] at hx hy; have := jx.isLt; have := jy.isLt
      fin_cases ix <;> fin_cases iy <;> simp [f3, hl1] at this ⊢ <;> omega
  have hleg2_mem : ∀ j : Fin (legs 2), some ⟨2, j⟩ ∈ S := by
    intro j; rw [mem_consistentSet, lemma_ball hconn (leafPriorityNaturalLabeling legs hne)]
    intro r x y hx hy; rw [hconn.mem_closedBallFinset_iff] at hx hy; have hjlt := j.isLt
    rw [labelDist_eq_max_sub, labelDist_eq_max_sub, hf3, hf3, hf3]
    rcases x with none | ⟨ix, jx⟩ <;> rcases y with none | ⟨iy, jy⟩
    · exact absurd hx hy
    · rw [dist_spiderGraph_some_none] at hx; rw [dist_spiderGraph_some_some_nat] at hy
      have := jy.isLt; fin_cases iy <;> simp [f3, hl1] at hy this ⊢ <;> omega
    · rw [dist_spiderGraph_some_none] at hy; rw [dist_spiderGraph_some_some_nat] at hx
      have := jx.isLt; fin_cases ix <;> simp [f3, hl1] at hx this ⊢ <;> omega
    · rw [dist_spiderGraph_some_some_nat] at hx hy; have := jx.isLt; have := jy.isLt
      fin_cases ix <;> fin_cases iy <;> simp [f3, hl1] at hx hy this ⊢ <;> omega
  let A := insert none (Finset.univ.image fun j : Fin (legs 2) ↦
    (some ⟨2, j⟩ : Option (Σ i : Fin 3, Fin (legs i))))
  have hsub : insert v₀ A ⊆ S := Finset.insert_subset hv₀_mem fun z hz ↦ by
    rw [Finset.mem_insert, Finset.mem_image] at hz
    rcases hz with rfl | ⟨j, _, rfl⟩
    · exact hnone_mem
    · exact hleg2_mem j
  have hle := Finset.card_le_card hsub
  have hcardA : (insert v₀ A).card = legs 2 + 2 := by
    rw [Finset.card_insert_of_notMem (by simp [A, v₀])]
    dsimp only [A]
    rw [Finset.card_insert_of_notMem (by simp),
      Finset.card_image_of_injective _ (some_sigma_inj 2), Finset.card_univ, Fintype.card_fin]
  change legs 2 + 2 ≤ S.card
  exact hcardA.symm.trans_le hle

end SpiderHelpers

section SpidersNoLengthOne

/-- **Theorem 5.9 (`thm:spiderlong`)**: For a spider `G = SP(w; ℓ_1, ..., ℓ_k)` with `k ≥ 3`,
`ℓ_1 ≤ ... ≤ ℓ_k`, and `ℓ_1 ≥ 2`, `ldc(G) = ⌊ℓ_3 / 2⌋ + 2` if `k = 3`, and
`ldc(G) = ⌈ℓ_k / 2⌉ + 1` if `k ≥ 4`. -/
theorem theorem_spiderlong {k : ℕ} (hk : 3 ≤ k) (legs : Fin k → ℕ)
    (hmono : Monotone legs) (hl1 : 2 ≤ legs ⟨0, by omega⟩) :
    listDistanceConsistency (spiderGraph legs) =
      if k = 3 then legs ⟨k - 1, by omega⟩ / 2 + 2
      else (legs ⟨k - 1, by omega⟩ + 1) / 2 + 1 := by
  have hpos : ∀ i : Fin k, 1 ≤ legs i := fun i ↦ by have := hmono (fin_zero_le i); omega
  have hlen2 : ∀ i : Fin k, 2 ≤ legs i := fun i ↦ by have := hmono (fin_zero_le i); omega
  apply le_antisymm
  · refine listDistanceConsistency_le_of_forall fun c ↦ ?_
    by_cases hS : 2 ≤ (consistentSet (spiderGraph legs) c).card
    · obtain ⟨a, b, ha_mem, hb_mem, ha_min, hb_max⟩ :=
        exists_min_max_consistent (spiderGraph legs) c hS
      set hT := isTree_spiderGraph legs; set p := hT.uniquePath a b
      have hplen_eq : p.length = ((isTree_spiderGraph legs).uniquePath a b).length := rfl
      have hcard_le := card_consistentSet_le_path_vertices legs c hS ha_mem hb_mem ha_min hb_max
      have := hlen2 ⟨k - 1, by omega⟩
      by_cases hnone : none ∈ p.support
      · by_cases hm2 : p.length + 1 ≤ 2
        · split_ifs <;> omega
        by_cases hm3 : p.length + 1 = 3
        · by_cases hend : none ∈ ({p.getVert 0, p.getVert (p.length + 1 - 1)} : Finset _)
          · have hbe := lemma_bodyend legs hpos c hS ha_mem hb_mem ha_min hb_max hend
            by_cases hk3 : k = 3
            · have := hbe.2 hk3 hlen2; split_ifs; omega
            · have := hbe.1 (by omega); omega
          · obtain ⟨r, hr_eq, _⟩ := Walk.mem_support_iff_exists_getVert.mp hnone
            have : r ≠ 0 := fun h0 ↦ hend (Finset.mem_insert.mpr (Or.inl (by rw [← h0, hr_eq])))
            have : r ≠ p.length + 1 - 1 := fun hm1 ↦ hend (Finset.mem_insert.mpr
              (Or.inr (Finset.mem_singleton.mpr (by rw [← hm1, hr_eq]))))
            obtain ⟨i₀, i₁, hb2⟩ := exists_satisfiesB2_of_getVert_one_eq_none legs (a := a) (b := b)
              (by omega) (by rw [← show r = 1 by omega, hr_eq])
            have hle2 := ((lemma_B2 hk legs hpos c hS ha_mem hb_mem ha_min hb_max hb2
              (hlen2 i₀)).2 (hlen2 i₁)).2
            split_ifs <;> omega
        · have hend_not : none ∉ ({p.getVert 0, p.getVert (p.length + 1 - 1)} : Finset _) :=
              fun hend ↦ by
            have hbe := lemma_bodyend legs hpos c hS ha_mem hb_mem ha_min hb_max hend
            by_cases hk3 : k = 3
            · have := hbe.2 hk3 hlen2; omega
            · have := hbe.1 (by omega); omega
          obtain ⟨c', i₀, i₁, a', b', _, _, ha', hb', ha_min', hb_max', hb2, _⟩ :=
            exists_satisfiesB2_of_none_mem hk legs hpos c hS ha_mem hb_mem ha_min hb_max
              (by omega) hnone hend_not
          have hle3 :=
            (lemma_B2 hk legs hpos c' (by omega) ha' hb' ha_min' hb_max' hb2 (hlen2 i₀)).1
          omega
      · obtain ⟨i, _, hm_k4, hm_k3⟩ := lemma_oneleg legs hpos c hS ha_mem hb_mem ha_min hb_max hnone
        have := hmono (fin_le_sub_one i)
        by_cases hk3 : k = 3
        · subst hk3
          have := hm_k3 rfl fun i' _ ↦ hlen2 i'
          have : legs i / 2 ≤ legs ⟨3 - 1, by omega⟩ / 2 :=
            Nat.div_le_div_right ‹legs i ≤ legs ⟨3 - 1, by omega⟩›
          simp only [↓reduceIte]; omega
        · have := hm_k4 (by omega)
          simp only [hk3, ↓reduceIte]; omega
    · have := hlen2 ⟨k - 1, by omega⟩; split_ifs <;> omega
  · obtain ⟨hlow4, hlow3⟩ := corollary_spiderlower hk legs hmono hpos (hlen2 ⟨k - 1, by omega⟩)
    by_cases hk3 : k = 3
    · simp only [hk3, ↓reduceIte] at hlow3 ⊢; exact hlow3 trivial hl1
    · simp only [hk3, ↓reduceIte]; exact hlow4 (by omega)

end SpidersNoLengthOne

section SpiderThreeLegsOneUnit

/-- **Theorem 5.10 (`thm:spider3short`)**: If `k = 3`, `1 = ℓ_1 ≤ ℓ_2 ≤ ℓ_3`, then
`ldc(SP(w; 1, ℓ_2, ℓ_3)) = ℓ_3 + 2`. -/
theorem theorem_spider3short (legs : Fin 3 → ℕ)
    (hmono : Monotone legs) (hl1 : legs 0 = 1) :
    listDistanceConsistency (spiderGraph legs) = legs 2 + 2 := by
  have hpos : ∀ i : Fin 3, 1 ≤ legs i := fun i ↦ by have := hmono (Fin.zero_le i); omega
  apply le_antisymm
  · refine spider_ldc_le_of_path_bound legs (legs 2 + 2) (by omega) ?_
    intro c hS a b ha_mem hb_mem ha_min hb_max
    set hT := isTree_spiderGraph legs; set p := hT.uniquePath a b
    have hplen_eq : p.length = ((isTree_spiderGraph legs).uniquePath a b).length := rfl
    by_cases hm3 : p.length + 1 ≤ 3
    · have := hpos 2; omega
    · by_cases hnone : none ∈ p.support
      · by_cases hend : none ∈ ({p.getVert 0, p.getVert (p.length + 1 - 1)} : Finset _)
        · simp only [Finset.mem_insert, Finset.mem_singleton] at hend
          rcases lemma_bodypos_part1 legs (hT.uniquePath_isPath a b) with
            ⟨h1, _⟩ | ⟨⟨h2, _⟩ | ⟨h3, _⟩, _⟩
          · exact absurd hnone h1.1
          · rcases h2.2 with ⟨_, _, hlen0⟩ |
              ⟨i, r, _, hr_le, _, ⟨_, _, hlen_r, _⟩ | ⟨_, _, hlen_r, _⟩⟩
            · change p.length = 0 at hlen0; omega
            · have : legs i ≤ legs 2 := hmono (fin_le_sub_one i)
              change p.length = r at hlen_r; omega
            · have : legs i ≤ legs 2 := hmono (fin_le_sub_one i)
              change p.length = r at hlen_r; omega
          · obtain ⟨_, _, i₁, r₀, r₁, hr₀1, _, hr₁1, _, _, _, _, hlen, hpr₀, _, _⟩ := h3
            have hP := hT.uniquePath_isPath a b
            rcases hend with h0' | hm1'
            · have := hP.getVert_injOn (by change r₀ ≤ p.length; omega) (by simp)
                (hpr₀.trans h0'); omega
            · rw [show p.length + 1 - 1 = p.length by omega] at hm1'
              have := hP.getVert_injOn (by change r₀ ≤ p.length; omega)
                (Set.mem_ofPred.mpr (le_rfl : p.length ≤ p.length)) (hpr₀.trans hm1')
              change p.length = r₀ + r₁ at hlen; omega
        · obtain ⟨_, _, i₁, _, _, _, _, _, _, _, _, hb2, _⟩ :=
            exists_satisfiesB2_of_none_mem (by decide) legs hpos c hS ha_mem hb_mem ha_min hb_max
              (by omega) hnone hend
          have := (satisfiesB2_bounds hb2).2.2.2.1
          have : legs i₁ ≤ legs 2 := hmono (fin_le_sub_one i₁); omega
      · rcases lemma_bodypos_part1 legs (hT.uniquePath_isPath a b) with
          ⟨⟨_, i₁, α, β, hα1, hα2, hβ1, hβ2, _, _, hlen_p, _⟩, _⟩ | ⟨⟨h2, _⟩ | ⟨h3, _⟩, _⟩
        · change p.length = ((α : ℤ) - (β : ℤ)).natAbs at hlen_p
          have : legs i₁ ≤ legs 2 := hmono (fin_le_sub_one i₁)
          have : 1 ≤ α := hα1; have : 1 ≤ β := hβ1
          rcases le_total α β with hab | hab
          · have : ((α : ℤ) - (β : ℤ)).natAbs = β - α := by omega
            omega
          · have : ((α : ℤ) - (β : ℤ)).natAbs = α - β := by omega
            omega
        · exact absurd h2.1 hnone
        · exact absurd h3.1 hnone
  · exact le_listDistanceConsistency_of_card _
      (leafPriority_consistent_k3 legs hpos hl1 (by decide))

end SpiderThreeLegsOneUnit

section SpiderFourOrMoreLegsOneUnit

/-- **Proposition 5.11 (`prop:spiderk4`)**: Let `G = SP(w; 1, ℓ_2, ..., ℓ_k)` with `k ≥ 4`,
`1 = ℓ_1 ≤ ℓ_2 ≤ ... ≤ ℓ_k`, and `ℓ_k ≥ 2`.
1. `⌈ℓ_k / 2⌉ + 1 ≤ ldc(G) ≤ ⌈ℓ_k / 2⌉ + 2`.
2. If `ldc(G) = ⌈ℓ_k / 2⌉ + 2` and `ℓ_k ≥ 3`, then up to reversing `c`, every optimal labeling
   satisfies `SatisfiesB2 legs a b i₀ i₁` with `legs i₀ = 1` and `m ≥ 4`, and `S_c(G)` consists of
   the leaf `v_{i_0, 1}` together with `⌈ℓ_k / 2⌉ + 1` vertices of leg `i_1`. -/
theorem proposition_spiderk4 {k : ℕ} (hk4 : 4 ≤ k) (legs : Fin k → ℕ)
    (hmono : Monotone legs) (hl1 : legs ⟨0, by omega⟩ = 1)
    (hlk : 2 ≤ legs ⟨k - 1, by omega⟩) :
    ((legs ⟨k - 1, by omega⟩ + 1) / 2 + 1 ≤ listDistanceConsistency (spiderGraph legs) ∧
      listDistanceConsistency (spiderGraph legs) ≤ (legs ⟨k - 1, by omega⟩ + 1) / 2 + 2) ∧
    (listDistanceConsistency (spiderGraph legs) = (legs ⟨k - 1, by omega⟩ + 1) / 2 + 2 →
      3 ≤ legs ⟨k - 1, by omega⟩ →
      ∀ c : VertexLabeling (Option (Σ i : Fin k, Fin (legs i))),
        IsOptimalLabeling (spiderGraph legs) c →
        ∃ (c' : VertexLabeling (Option (Σ i : Fin k, Fin (legs i))))
          (i₀ i₁ : Fin k) (a b : Option (Σ i : Fin k, Fin (legs i))),
          (c' = c ∨ c' = reverseLabeling c) ∧
          IsOptimalLabeling (spiderGraph legs) c' ∧
          a ∈ consistentSet (spiderGraph legs) c' ∧
          b ∈ consistentSet (spiderGraph legs) c' ∧
          (∀ x ∈ consistentSet (spiderGraph legs) c', oneBasedLabel c' a ≤ oneBasedLabel c' x) ∧
          (∀ x ∈ consistentSet (spiderGraph legs) c', oneBasedLabel c' x ≤ oneBasedLabel c' b) ∧
          SatisfiesB2 legs a b i₀ i₁ ∧
          legs i₀ = 1 ∧
          4 ≤ ((isTree_spiderGraph legs).uniquePath a b).length + 1 ∧
          a = spiderLegVertex legs i₀ 1 le_rfl (by have := hmono (fin_zero_le i₀); omega) ∧
          (∀ x ∈ consistentSet (spiderGraph legs) c' \ {a},
            ∃ (j : ℕ) (hj1 : 1 ≤ j) (hj2 : j ≤ legs i₁),
              x = spiderLegVertex legs i₁ j hj1 hj2) ∧
          (consistentSet (spiderGraph legs) c' \ {a}).card =
            (legs ⟨k - 1, by omega⟩ + 1) / 2 + 1) := by
  have hpos : ∀ i : Fin k, 1 ≤ legs i := fun i ↦ by have := hmono (fin_zero_le i); omega
  refine ⟨⟨(corollary_spiderlower (by omega) legs hmono hpos hlk).1 hk4, ?_⟩,
    fun hldc hlk3 c hopt ↦ ?_⟩
  · refine listDistanceConsistency_le_of_forall fun c ↦ ?_
    by_cases hS : 2 ≤ (consistentSet (spiderGraph legs) c).card
    · obtain ⟨a, b, ha_mem, hb_mem, ha_min, hb_max⟩ :=
        exists_min_max_consistent (spiderGraph legs) c hS
      set hT := isTree_spiderGraph legs; set p := hT.uniquePath a b
      have hplen_eq : p.length = ((isTree_spiderGraph legs).uniquePath a b).length := rfl
      have hcard_le := card_consistentSet_le_path_vertices legs c hS ha_mem hb_mem ha_min hb_max
      by_cases hnone : none ∈ p.support
      · by_cases hm_le : p.length + 1 ≤ (legs ⟨k - 1, by omega⟩ + 1) / 2 + 2
        · omega
        · obtain ⟨c', i₀, i₁, a', b', _, _, ha', hb', ha_min', hb_max', hb2, hm'⟩ :=
            exists_satisfiesB2_of_none_mem (by omega) legs hpos c hS ha_mem hb_mem ha_min hb_max
              (by omega) hnone (none_not_mem_endpoints_of_bodyend hk4 legs hpos c hS ha_mem hb_mem
                ha_min hb_max (by omega))
          have hle :=
            (lemma_B2short hk4 legs hpos c' (by omega) ha' hb' ha_min' hb_max' hb2 (by omega)).2.2
          rw [hm'] at hle; have := hmono (fin_le_sub_one i₁); omega
      · obtain ⟨i, _, hm_k4, _⟩ := lemma_oneleg legs hpos c hS ha_mem hb_mem ha_min hb_max hnone
        have := hm_k4 hk4; have := hmono (fin_le_sub_one i); omega
    · omega
  · have hS_card : (consistentSet (spiderGraph legs) c).card =
        (legs ⟨k - 1, by omega⟩ + 1) / 2 + 2 := by rw [hopt, hldc]
    obtain ⟨a, b, ha_mem, hb_mem, ha_min, hb_max⟩ :=
      exists_min_max_consistent (spiderGraph legs) c (by omega)
    set hT := isTree_spiderGraph legs; set p := hT.uniquePath a b
    have hplen_eq : p.length = ((isTree_spiderGraph legs).uniquePath a b).length := rfl
    have hcard_le :=
      card_consistentSet_le_path_vertices legs c (by omega) ha_mem hb_mem ha_min hb_max
    have hm_ge4 : 4 ≤ p.length + 1 := by omega
    have hnone : none ∈ p.support := by
      by_contra hnone_not
      obtain ⟨i, _, hm_k4, _⟩ :=
        lemma_oneleg legs hpos c (by omega) ha_mem hb_mem ha_min hb_max hnone_not
      have := hm_k4 hk4
      have : (legs i + 1) / 2 ≤ (legs ⟨k - 1, by omega⟩ + 1) / 2 :=
        Nat.div_le_div_right (by have := hmono (fin_le_sub_one i); omega)
      omega
    obtain ⟨c', i₀, i₁, a', b', hc'_eq, hS'_eq, ha'_mem, hb'_mem, ha'_min, hb'_max, hb2, _⟩ :=
      exists_satisfiesB2_of_none_mem (by omega) legs hpos c (by omega) ha_mem hb_mem ha_min hb_max
        hm_ge4 hnone (none_not_mem_endpoints_of_bodyend hk4 legs hpos c (by omega) ha_mem hb_mem
          ha_min hb_max (by omega))
    refine ⟨c', i₀, i₁, a', b', hc'_eq, hS'_eq.trans hopt, ha'_mem, hb'_mem, ha'_min, hb'_max, hb2,
      legs_eq_one_of_satisfiesB2 (by omega) legs hpos c' (by omega) ha'_mem hb'_mem ha'_min hb'_max
        hb2 (by omega), by omega,
      by rw [← (hT.uniquePath a' b').getVert_zero, hb2.2.2.1.2],
      consistentSet_sdiff_subset_leg hk4 legs hpos c' (by omega) ha'_mem hb'_mem
        ha'_min hb'_max hb2 (by omega), ?_⟩
    rw [Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr ha'_mem),
      Finset.card_singleton, hS'_eq, hS_card]; omega

/-- Exceptional parameter condition `(5.4)` (`eq:exclist`, `spiders.tex:663-673`) for a spider
`SP(w; 1, ℓ_2, ..., ℓ_k)` with `k ≥ 4`, `1 = ℓ_1 ≤ ℓ_2 ≤ ... ≤ ℓ_k`, and `ℓ_k ≥ 2`. -/
@[expose] def IsExceptionalSpider {k : ℕ} (legs : Fin k → ℕ) : Prop :=
  if hk4 : 4 ≤ k then
    have h1 : 1 < k := Nat.lt_of_lt_of_le (by decide : 1 < 4) hk4
    have h3 : 3 < k := Nat.lt_of_lt_of_le (by decide : 3 < 4) hk4
    have hlast : k - 1 < k :=
      Nat.sub_lt (Nat.lt_of_lt_of_le (by decide : 0 < 4) hk4) (by decide)
    (k = 4 ∧ (legs ⟨1, h1⟩ ≤ 2 ∨ (legs ⟨1, h1⟩ = 3 ∧ legs ⟨3, h3⟩ ≤ 4))) ∨
    (∃ hk5 : k = 5, legs ⟨2, hk5 ▸ (by decide : 2 < 5)⟩ = 1 ∨
      legs ⟨4, hk5 ▸ (by decide : 4 < 5)⟩ = 2) ∨
    (6 ≤ k ∧ legs ⟨1, h1⟩ = 1 ∧ legs ⟨k - 1, hlast⟩ = 2)
  else False

/-- Definitional unfolding of `IsExceptionalSpider`. -/
theorem isExceptionalSpider_def {k : ℕ} (legs : Fin k → ℕ) :
    IsExceptionalSpider legs =
      if hk4 : 4 ≤ k then
        have h1 : 1 < k := Nat.lt_of_lt_of_le (by decide : 1 < 4) hk4
        have h3 : 3 < k := Nat.lt_of_lt_of_le (by decide : 3 < 4) hk4
        have hlast : k - 1 < k :=
          Nat.sub_lt (Nat.lt_of_lt_of_le (by decide : 0 < 4) hk4) (by decide)
        (k = 4 ∧ (legs ⟨1, h1⟩ ≤ 2 ∨ (legs ⟨1, h1⟩ = 3 ∧ legs ⟨3, h3⟩ ≤ 4))) ∨
        (∃ hk5 : k = 5, legs ⟨2, hk5 ▸ (by decide : 2 < 5)⟩ = 1 ∨
          legs ⟨4, hk5 ▸ (by decide : 4 < 5)⟩ = 2) ∨
        (6 ≤ k ∧ legs ⟨1, h1⟩ = 1 ∧ legs ⟨k - 1, hlast⟩ = 2)
      else False := rfl

/-- Decidability of `IsExceptionalSpider`. -/
instance instDecidableIsExceptionalSpider {k : ℕ} (legs : Fin k → ℕ) :
    Decidable (IsExceptionalSpider legs) :=
  decidable_of_iff
    (if hk4 : 4 ≤ k then
      have h1 : 1 < k := Nat.lt_of_lt_of_le (by decide : 1 < 4) hk4
      have h3 : 3 < k := Nat.lt_of_lt_of_le (by decide : 3 < 4) hk4
      have hlast : k - 1 < k :=
        Nat.sub_lt (Nat.lt_of_lt_of_le (by decide : 0 < 4) hk4) (by decide)
      (k = 4 ∧ (legs ⟨1, h1⟩ ≤ 2 ∨ (legs ⟨1, h1⟩ = 3 ∧ legs ⟨3, h3⟩ ≤ 4))) ∨
      (if hk5 : k = 5 then
        legs ⟨2, hk5 ▸ (by decide : 2 < 5)⟩ = 1 ∨ legs ⟨4, hk5 ▸ (by decide : 4 < 5)⟩ = 2
      else False) ∨
      (6 ≤ k ∧ legs ⟨1, h1⟩ = 1 ∧ legs ⟨k - 1, hlast⟩ = 2)
    else False)
    (by rw [isExceptionalSpider_def]; split_ifs with hk4 hk5 <;> simp_all)

/-- **Theorem 5.12 (`thm:spiderexc`)**: Let `G = SP(w; 1, ℓ_2, ..., ℓ_k)` with `k ≥ 4`,
`1 = ℓ_1 ≤ ℓ_2 ≤ ... ≤ ℓ_k`, and `ℓ_k ≥ 2`. If `IsExceptionalSpider legs` holds, then
`ldc(G) = ⌈ℓ_k / 2⌉ + 2`. -/
theorem theorem_spiderexc {k : ℕ} (hk4 : 4 ≤ k) (legs : Fin k → ℕ)
    (hmono : Monotone legs) (hl1 : legs ⟨0, by omega⟩ = 1)
    (hlk : 2 ≤ legs ⟨k - 1, by omega⟩) (hexc : IsExceptionalSpider legs) :
    listDistanceConsistency (spiderGraph legs) = (legs ⟨k - 1, by omega⟩ + 1) / 2 + 2 := by
  have hpos : ∀ i : Fin k, 1 ≤ legs i := fun i ↦ by have := hmono (fin_zero_le i); omega
  apply le_antisymm
  · exact (proposition_spiderk4 hk4 legs hmono hl1 hlk).1.2
  · simp only [isExceptionalSpider_def, hk4, ↓reduceDIte] at hexc
    rcases hexc with ⟨hk, hk4_cond⟩ | ⟨hk, hk5_cond⟩ | ⟨hk6, hl2_1, hlk_2⟩
    · subst hk; change (legs 3 + 1) / 2 + 2 ≤ listDistanceConsistency (spiderGraph legs)
      change legs 1 ≤ 2 ∨ (legs 1 = 3 ∧ legs 3 ≤ 4) at hk4_cond
      have h12 : legs 1 ≤ legs 2 := hmono (by decide)
      have h23 : legs 2 ≤ legs 3 := hmono (by decide)
      rcases hk4_cond with hl2_le2 | ⟨hl2_3, hl4_le4⟩
      · exact le_listDistanceConsistency_of_card _
          (card_spider_leafPriority_lower (by decide) legs (by decide : (3 : Fin 4) ≠ 0)
            hl1 (hpos 3) fun t ht1 _ ↦ by
              rw [twoLegsExcludedBallCount_def,
                show ((Finset.univ : Finset (Fin 4)).erase 0).erase 3 = {1, 2} by decide,
                Finset.sum_pair (by decide)]; omega)
      · rw [← show (legs 1 + 1) / 2 + 2 = (legs 3 + 1) / 2 + 2 by omega]
        exact le_listDistanceConsistency_of_card _
          (card_spider_leafPriority_lower (by decide) legs (by decide : (1 : Fin 4) ≠ 0)
            hl1 (hpos 1) fun t ht1 _ ↦ by
              rw [twoLegsExcludedBallCount_def,
                show ((Finset.univ : Finset (Fin 4)).erase 0).erase 1 = {2, 3} by decide,
                Finset.sum_pair (by decide)]; omega)
    · subst hk; change (legs 4 + 1) / 2 + 2 ≤ listDistanceConsistency (spiderGraph legs)
      change legs 2 = 1 ∨ legs 4 = 2 at hk5_cond
      have h12 : legs 1 ≤ legs 2 := hmono (by decide)
      have h23 : legs 2 ≤ legs 3 := hmono (by decide)
      have h34 : legs 3 ≤ legs 4 := hmono (by decide)
      exact le_listDistanceConsistency_of_card _
        (card_spider_leafPriority_lower (by decide) legs (by decide : (4 : Fin 5) ≠ 0)
          hl1 (hpos 4) fun t ht1 _ ↦ by
            rw [twoLegsExcludedBallCount_def,
              show ((Finset.univ : Finset (Fin 5)).erase 0).erase 4 = {1, 2, 3} by decide,
              Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
            have := hpos 1; rcases hk5_cond with hl3_1 | hl5_2 <;> omega)
    · have hne : (⟨1, by omega⟩ : Fin k) ≠ ⟨0, by omega⟩ := fun h ↦ by
        have := congrArg Fin.val h; dsimp only at this; omega
      rw [← show (legs ⟨1, by omega⟩ + 1) / 2 + 2 = (legs ⟨k - 1, by omega⟩ + 1) / 2 + 2 by omega]
      exact le_listDistanceConsistency_of_card _
        (card_spider_leafPriority_lower (by omega) legs hne hl1 (hpos ⟨1, by omega⟩)
          fun _ _ _ ↦ by omega)

/-- **Proposition 5.13 (`prop:excnecessary`)**: Let `G = SP(w; 1, ℓ_2, ..., ℓ_k)` with `k ≥ 4`,
`1 = ℓ_1 ≤ ℓ_2 ≤ ... ≤ ℓ_k`, `ℓ_k ≥ 2`, and suppose `ldc(G) = ⌈ℓ_k / 2⌉ + 2`. For any optimal
labeling `c` in configuration `(5.3)` (`SatisfiesB2 legs a b i₀ i₁`) with `legs i₀ = 1` and
`S_c(G) \ {a}` contained in leg `i₁`, we have `M_t ≤ t + 2` for all `1 ≤ t ≤ m - 3`, and in
particular `k ≤ 5` whenever `m ≥ 4`. -/
theorem proposition_excnecessary {k : ℕ} (hk4 : 4 ≤ k) (legs : Fin k → ℕ)
    (hmono : Monotone legs) (hl1 : legs ⟨0, by omega⟩ = 1)
    (c : VertexLabeling (Option (Σ i : Fin k, Fin (legs i))))
    (hS : 2 ≤ (consistentSet (spiderGraph legs) c).card)
    {a b : Option (Σ i : Fin k, Fin (legs i))}
    (ha_mem : a ∈ consistentSet (spiderGraph legs) c)
    (hb_mem : b ∈ consistentSet (spiderGraph legs) c)
    (ha_min : ∀ x ∈ consistentSet (spiderGraph legs) c, oneBasedLabel c a ≤ oneBasedLabel c x)
    (hb_max : ∀ x ∈ consistentSet (spiderGraph legs) c, oneBasedLabel c x ≤ oneBasedLabel c b)
    {i₀ i₁ : Fin k} (hb2 : SatisfiesB2 legs a b i₀ i₁) (_hi0 : legs i₀ = 1)
    (_hsub_leg : ∀ x ∈ consistentSet (spiderGraph legs) c \ {a},
      ∃ (j : ℕ) (hj1 : 1 ≤ j) (hj2 : j ≤ legs i₁), x = spiderLegVertex legs i₁ j hj1 hj2) :
    let m := ((isTree_spiderGraph legs).uniquePath a b).length + 1
    (∀ t : ℕ, 1 ≤ t → t ≤ m - 3 → twoLegsExcludedBallCount legs i₀ i₁ t ≤ t + 2) ∧
      (4 ≤ m → k ≤ 5) := by
  dsimp only
  have hpos : ∀ i : Fin k, 1 ≤ legs i := fun i ↦ by have := hmono (fin_zero_le i); omega
  set hT := isTree_spiderGraph legs; set p := hT.uniquePath a b; set m := p.length + 1
  have hplen_eq : p.length = ((isTree_spiderGraph legs).uniquePath a b).length := rfl
  set s := oneBasedLabel c a; have hs_eq : s = oneBasedLabel c a := rfl
  obtain ⟨hne, _, _, _, _, _, _⟩ := satisfiesB2_bounds hb2
  have ha_eq : a = spiderLegVertex legs i₀ 1 le_rfl (by omega) := by
    rw [← p.getVert_zero, hb2.2.2.1.2]
  obtain ⟨_, ⟨hpi_p, hcb_p, _⟩, hpart3⟩ := theorem_path hT c hS ha_mem hb_mem ha_min hb_max
  have hMt : ∀ t : ℕ, 1 ≤ t → t ≤ m - 3 → twoLegsExcludedBallCount legs i₀ i₁ t ≤ t + 2 := by
    intro t ht1 htm; let r := t + 1
    obtain ⟨hr_leg, hpr⟩ := hb2.2.2.2.2 (r + 1) (by omega) (by omega)
    let v_far := spiderLegVertex legs i₁ r (by omega) (by omega)
    have hpr' : p.getVert (r + 1) = v_far := hpr.trans
      (spiderLegVertex_eq_of_eq legs i₁ (by omega) hr_leg (by omega) (by omega) (by omega))
    have h1 := Finset.card_le_card (show (excludedLegBall legs i₀ i₁ t).image (oneBasedLabel c) ⊆
        Finset.Icc (s - r - 1) (s - 1) from fun lbl hlbl ↦ by
      obtain ⟨x, hxX, rfl⟩ := Finset.mem_image.mp hlbl
      obtain ⟨hx_ball, hx_not_p⟩ := excludedLegBall_ball_and_not_support legs hb2 t hxX
      have hcons := (lemma_ball hT.connected c a).mp (mem_consistentSet.mp ha_mem) r _ v_far
        hx_ball (by rw [hT.connected.mem_closedBallFinset_iff, ha_eq,
          dist_spiderGraph_leg_diff legs hne]; omega)
      have hvf : oneBasedLabel c v_far = oneBasedLabel c a + (r + 1) :=
        (congrArg (oneBasedLabel c) hpr'.symm).trans (hpi_p (r + 1) (by omega))
      rw [labelDist_eq_max_sub, labelDist_of_le c (by rw [hvf]; omega), hvf] at hcons
      have hout := hpart3 _ hx_not_p; rw [hcb_p] at hout; rw [Finset.mem_Icc]
      rcases hout with hlt | hgt <;> omega)
    rw [Finset.card_image_of_injective _ (oneBasedLabel_injective c), Nat.card_Icc,
      card_excludedLegBall] at h1; omega
  refine ⟨hMt, fun hm4 ↦ ?_⟩
  have h1 := hMt 1 le_rfl (by omega); rw [twoLegsExcludedBallCount_def] at h1
  rw [Finset.sum_congr rfl (fun i _ ↦ by have := hpos i; omega :
      ∀ i ∈ (Finset.univ.erase i₀).erase i₁, min (legs i) 1 = 1),
    Finset.sum_const, card_univ_erase_erase hne.symm, smul_eq_mul, mul_one] at h1; omega

/-- **Lemma 5.14 (`lem:excrange`)**: Let `G = SP(w; 1, ℓ_2, ..., ℓ_k)` with `k ≥ 4`,
`1 = ℓ_1 ≤ ℓ_2 ≤ ... ≤ ℓ_k`, `ℓ_k ≥ 3`, and suppose `ldc(G) = ⌈ℓ_k / 2⌉ + 2`. For an optimal
labeling `c` in configuration `(5.3)` (`SatisfiesB2 legs a b i₀ i₁`), we have:
1. `⌈ℓ_{i_1} / 2⌉ = ⌈ℓ_k / 2⌉` and `m ∈ {ℓ_{i_1} + 1, ℓ_{i_1} + 2}`;
2. `M_t ≤ t + 2` for every `t` with `1 ≤ t ≤ ℓ_{i_1} - 1`. -/
theorem lemma_excrange {k : ℕ} (hk4 : 4 ≤ k) (legs : Fin k → ℕ)
    (hmono : Monotone legs) (hl1 : legs ⟨0, by omega⟩ = 1)
    (hlk3 : 3 ≤ legs ⟨k - 1, by omega⟩)
    (hldc : listDistanceConsistency (spiderGraph legs) = (legs ⟨k - 1, by omega⟩ + 1) / 2 + 2)
    (c : VertexLabeling (Option (Σ i : Fin k, Fin (legs i))))
    (hopt : IsOptimalLabeling (spiderGraph legs) c)
    {a b : Option (Σ i : Fin k, Fin (legs i))}
    (ha_mem : a ∈ consistentSet (spiderGraph legs) c)
    (hb_mem : b ∈ consistentSet (spiderGraph legs) c)
    (ha_min : ∀ x ∈ consistentSet (spiderGraph legs) c, oneBasedLabel c a ≤ oneBasedLabel c x)
    (hb_max : ∀ x ∈ consistentSet (spiderGraph legs) c, oneBasedLabel c x ≤ oneBasedLabel c b)
    {i₀ i₁ : Fin k} (hb2 : SatisfiesB2 legs a b i₀ i₁) :
    let m := ((isTree_spiderGraph legs).uniquePath a b).length + 1
    (legs i₁ + 1) / 2 = (legs ⟨k - 1, by omega⟩ + 1) / 2 ∧
      (m = legs i₁ + 1 ∨ m = legs i₁ + 2) ∧
      (∀ t : ℕ, 1 ≤ t → t ≤ legs i₁ - 1 → twoLegsExcludedBallCount legs i₀ i₁ t ≤ t + 2) := by
  dsimp only
  have hpos : ∀ i : Fin k, 1 ≤ legs i := fun i ↦ by have := hmono (fin_zero_le i); omega
  set hT := isTree_spiderGraph legs; set p := hT.uniquePath a b; set m := p.length + 1
  have hplen_eq : p.length = ((isTree_spiderGraph legs).uniquePath a b).length := rfl
  set s := oneBasedLabel c a; have hs_eq : s = oneBasedLabel c a := rfl
  have hS_card : (consistentSet (spiderGraph legs) c).card =
      (legs ⟨k - 1, by omega⟩ + 1) / 2 + 2 := by rw [hopt, hldc]
  obtain ⟨hne, hm3, _, hm2_i₁, _, _, _⟩ := satisfiesB2_bounds hb2
  have hm4 : 4 ≤ m := by
    have := card_consistentSet_le_path_vertices legs c (by omega) ha_mem hb_mem ha_min hb_max; omega
  have hi₀_one : legs i₀ = 1 :=
    legs_eq_one_of_satisfiesB2 (by omega) legs hpos c (by omega) ha_mem hb_mem ha_min hb_max hb2 hm4
  have ha_eq : a = spiderLegVertex legs i₀ 1 le_rfl (by omega) := by
    rw [← p.getVert_zero, hb2.2.2.1.2]
  have := (lemma_B2short hk4 legs hpos c (by omega) ha_mem hb_mem ha_min hb_max hb2 hm4).2.2
  have := hmono (fin_le_sub_one i₁)
  have hm_cases : m = legs i₁ + 1 ∨ m = legs i₁ + 2 := by omega
  refine ⟨by omega, hm_cases, ?_⟩
  have hnec := (proposition_excnecessary hk4 legs hmono hl1 c (by omega) ha_mem hb_mem ha_min hb_max
    hb2 hi₀_one (consistentSet_sdiff_subset_leg hk4 legs hpos c (by omega) ha_mem hb_mem
      ha_min hb_max hb2 hm4)).1
  rcases hm_cases with hm_eq1 | hm_eq2
  · intro t ht1 htle
    by_cases htle2 : t ≤ m - 3
    · exact hnec t ht1 htle2
    · rw [show t = m - 2 by omega]
      obtain ⟨_, ⟨hpi_p, hcb_p, _⟩, hpart3⟩ :=
        theorem_path hT c (by omega) ha_mem hb_mem ha_min hb_max
      have hb_eq : b = spiderLegVertex legs i₁ (m - 2) (by omega) (by omega) := by
        obtain ⟨hr_leg, hpr⟩ := hb2.2.2.2.2 (m - 1) (by omega) (by omega)
        exact p.getVert_length.symm.trans ((congrArg p.getVert (by omega)).trans (hpr.trans
          (spiderLegVertex_eq_of_eq legs i₁ (by omega) hr_leg (by omega) (by omega) (by omega))))
      let z := spiderLegVertex legs i₁ (m - 1) (by omega) (by omega)
      have hz_not_p : z ∉ p.support := fun hmem ↦ by
        rcases (satisfiesB2_bounds hb2).2.2.2.2.2.2 z hmem with
          hnone | ⟨_, heq⟩ | ⟨_, _, _, _, heq⟩
        · exact spiderLegVertex_ne_none legs i₁ (m - 1) _ _ hnone
        · exact hne.symm (spiderLegVertex_inj heq).1
        · have := (spiderLegVertex_inj heq).2; omega
      have hz_ball_b : z ∈ (spiderGraph legs).closedBallFinset b 1 := by
        rw [hT.connected.mem_closedBallFinset_iff, hb_eq, dist_spiderGraph_leg_same]; omega
      have hz_mem_b := (corollary_ballgrowth hT c (by omega) ha_mem hb_mem ha_min hb_max
        le_rfl (by omega)).2.2.1 hz_ball_b
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hz_mem_b
      have hz_lbl : oneBasedLabel c z = s + m ∨ oneBasedLabel c z = s + m + 1 := by
        rcases hz_mem_b with himg | ⟨hlo, hhi⟩
        · obtain ⟨idx, hidx_rng, hidx_eq⟩ := Finset.mem_image.mp himg
          rw [Finset.mem_range] at hidx_rng
          rcases (by omega : idx = 0 ∨ idx = 1) with rfl | rfl
          · rw [show m - 1 - 0 = p.length by omega, p.getVert_length] at hidx_eq
            exact absurd (hidx_eq ▸ p.end_mem_support) hz_not_p
          · exact absurd (hidx_eq ▸ p.getVert_mem_support (m - 1 - 1)) hz_not_p
        · rw [hcb_p] at hlo hhi; omega
      obtain ⟨y, hy_not_ball, hy_eq⟩ : ∃ y, y ∉ (spiderGraph legs).closedBallFinset a (m - 1) ∧
          oneBasedLabel c y = s + m := by
        rcases hz_lbl with hzs | hzs1
        · exact ⟨z, by rw [hT.connected.mem_closedBallFinset_iff, ha_eq,
            dist_spiderGraph_leg_diff legs hne]; omega, hzs⟩
        · obtain ⟨y, hy_eq⟩ := exists_oneBasedLabel_eq c (k := s + m) (by omega)
            (by have := (oneBasedLabel_bounds c z).2; omega)
          have hy_not_p : y ∉ p.support := fun hmem ↦ by
            obtain ⟨r, hr_eq, _⟩ := Walk.mem_support_iff_exists_getVert.mp hmem
            have := hpi_p r (by omega); rw [hr_eq, hy_eq] at this; omega
          refine ⟨y, ?_, hy_eq⟩
          rw [hT.connected.mem_closedBallFinset_iff]; intro hdist
          rcases eq_or_ne y none with rfl | hy_ne
          · exact hy_not_p (hb2.2.2.2.1 ▸ p.getVert_mem_support 1)
          · obtain ⟨iy, jy, hjy1, hjy2, rfl⟩ := exists_spiderLegVertex_of_ne_none legs hy_ne
            by_cases hiy0 : iy = i₀
            · exact hy_not_p (((spiderLegVertex_congr_idx legs hjy1 hjy2 le_rfl (by omega)
                hiy0 (by rw [hiy0] at hjy2; omega)).trans ha_eq.symm) ▸ p.start_mem_support)
            · by_cases hiy1 : iy = i₁
              · have hjy_lt : jy < m - 1 := by
                  by_contra hge
                  have heq : spiderLegVertex legs iy jy hjy1 hjy2 = z :=
                    spiderLegVertex_congr_idx legs hjy1 hjy2 (by omega) (by omega)
                      hiy1 (by rw [hiy1] at hjy2; omega)
                  rw [heq, hzs1] at hy_eq; omega
                obtain ⟨hr_leg, hpr⟩ := hb2.2.2.2.2 (jy + 1) (by omega) (by omega)
                exact hy_not_p ((hpr.trans (spiderLegVertex_congr_idx legs (by omega) hr_leg
                  hjy1 hjy2 hiy1.symm (by omega))) ▸ p.getVert_mem_support (jy + 1))
              · rw [ha_eq, dist_spiderGraph_leg_diff legs (Ne.symm hiy0)] at hdist
                have hcons_b := (lemma_ball hT.connected c b).mp (mem_consistentSet.mp hb_mem) 1
                  z (spiderLegVertex legs iy jy hjy1 hjy2) hz_ball_b (fun hmem ↦ by
                    rw [hT.connected.mem_closedBallFinset_iff, hb_eq,
                      dist_spiderGraph_leg_diff legs (Ne.symm hiy1)] at hmem; omega)
                rw [labelDist_of_le c (by rw [hcb_p, hzs1]; omega),
                  labelDist_of_le c (by rw [hcb_p, hy_eq, ← hs_eq]; omega),
                  hcb_p, hzs1, hy_eq] at hcons_b
                omega
      have h1 := Finset.card_le_card (show (excludedLegBall legs i₀ i₁ (m - 2)).image
          (oneBasedLabel c) ⊆ Finset.Icc (s - m) (s - 1) from fun lbl hlbl ↦ by
        obtain ⟨x, hxX, rfl⟩ := Finset.mem_image.mp hlbl
        obtain ⟨hx_ball, hx_not_p⟩ := excludedLegBall_ball_and_not_support legs hb2 (m - 2) hxX
        rw [show m - 2 + 1 = m - 1 by omega] at hx_ball
        have hcons := (lemma_ball hT.connected c a).mp (mem_consistentSet.mp ha_mem) (m - 1) _ y
          hx_ball hy_not_ball
        rw [labelDist_eq_max_sub, labelDist_of_le c (by omega), hy_eq] at hcons
        have hout := hpart3 _ hx_not_p; rw [hcb_p] at hout; rw [Finset.mem_Icc]
        rcases hout with hlt | hgt
        · omega
        · exact absurd (oneBasedLabel_injective c
            ((show oneBasedLabel c x = s + m by omega).trans hy_eq.symm))
            (fun h ↦ hy_not_ball (h ▸ hx_ball)))
      rw [Finset.card_image_of_injective _ (oneBasedLabel_injective c), Nat.card_Icc,
        card_excludedLegBall] at h1; omega
  · intro t ht1 htle; exact hnec t ht1 (by omega)

private theorem no_spider_ldc_upper_k6_lk2 {k : ℕ} (hk6 : 6 ≤ k) (legs : Fin k → ℕ)
    (hmono : Monotone legs) (hl1 : legs ⟨0, by omega⟩ = 1)
    (hl2_ge2 : 2 ≤ legs ⟨1, by omega⟩) (hlk_eq2 : legs ⟨k - 1, by omega⟩ = 2)
    (hldc : listDistanceConsistency (spiderGraph legs) = 3) : False := by
  have hpos : ∀ i : Fin k, 1 ≤ legs i := fun i ↦ by have := hmono (fin_zero_le i); omega
  obtain ⟨c, hopt⟩ := exists_optimalLabeling (spiderGraph legs)
  have hS_eq3 : (consistentSet (spiderGraph legs) c).card = 3 := by rw [hopt, hldc]
  obtain ⟨a, b, ha_mem, hb_mem, ha_min, hb_max⟩ :=
    exists_min_max_consistent (spiderGraph legs) c (by omega)
  have hm_ge3 : 3 ≤ ((isTree_spiderGraph legs).uniquePath a b).length + 1 := by
    have := card_consistentSet_le_path_vertices legs c (by omega) ha_mem hb_mem ha_min hb_max
    rw [hS_eq3] at this; omega
  have hnone : none ∈ ((isTree_spiderGraph legs).uniquePath a b).support := by
    by_contra hnone_not
    obtain ⟨i, _, hm_k4, _⟩ :=
      lemma_oneleg legs hpos c (by omega) ha_mem hb_mem ha_min hb_max hnone_not
    have := hm_k4 (by omega); have := hmono (fin_le_sub_one i); omega
  have hend_not := none_not_mem_endpoints_of_bodyend (by omega) legs hpos c (by omega) ha_mem hb_mem
    ha_min hb_max (by omega)
  have hex_b2 := if hm3_eq : ((isTree_spiderGraph legs).uniquePath a b).length + 1 = 3 then by
    obtain ⟨r, hr_eq, _⟩ := Walk.mem_support_iff_exists_getVert.mp hnone
    simp only [Finset.mem_insert, Finset.mem_singleton] at hend_not; push Not at hend_not
    have hr1 : r = 1 := by
      have : r ≠ 0 := fun h0 ↦ hend_not.1 (by rw [← h0, hr_eq])
      have : r ≠ ((isTree_spiderGraph legs).uniquePath a b).length + 1 - 1 :=
        fun hm1 ↦ hend_not.2 (by rw [← hm1, hr_eq])
      omega
    obtain ⟨i₀, i₁, hb2⟩ :=
      exists_satisfiesB2_of_getVert_one_eq_none legs hm_ge3 (by rw [← hr1, hr_eq])
    exact ⟨c, i₀, i₁, a, b, Or.inl rfl, rfl, ha_mem, hb_mem, ha_min, hb_max, hb2, rfl⟩
  else
    exists_satisfiesB2_of_none_mem (by omega) legs hpos c (by omega) ha_mem hb_mem
      ha_min hb_max (by omega) hnone hend_not
  obtain ⟨c', i₀, i₁, a', b', _, hS'_eq, ha'_mem, hb'_mem, ha'_min, hb'_max, hb2, _⟩ := hex_b2
  have hS'_eq3 : (consistentSet (spiderGraph legs) c').card = 3 := hS'_eq.trans hS_eq3
  have hi₀_one : legs i₀ = 1 := by
    by_contra hne1
    have hi₀_eq2 : legs i₀ = 2 := by have := hpos i₀; have := hmono (fin_le_sub_one i₀); omega
    by_cases hi₁_eq0 : i₁ = ⟨0, by omega⟩
    · set hT := isTree_spiderGraph legs; set p' := hT.uniquePath a' b'
      have hp'len_eq : p'.length = ((isTree_spiderGraph legs).uniquePath a' b').length := rfl
      have hm'3 : p'.length + 1 = 3 := by
        have h3 := (lemma_B2 (by omega) legs hpos c' (by omega) ha'_mem hb'_mem ha'_min hb'_max
          hb2 (by omega)).1
        have h4 : 3 ≤ ((isTree_spiderGraph legs).uniquePath a' b').length + 1 :=
          (satisfiesB2_bounds hb2).2.1
        omega
      obtain ⟨hpart1', ⟨hpi'_p, hcb'_p, _⟩, hpart3'⟩ :=
        theorem_path hT c' (by omega) ha'_mem hb'_mem ha'_min hb'_max
      have hi₁_len : legs i₁ = 1 := hi₁_eq0 ▸ hl1
      have ha'_eq : a' = spiderLegVertex legs i₀ 1 le_rfl (by omega) :=
        p'.getVert_zero.symm.trans hb2.2.2.1.2
      have hb'_eq : b' = spiderLegVertex legs i₁ 1 le_rfl (by omega) := by
        obtain ⟨hr_leg, hpr⟩ := hb2.2.2.2.2 2 le_rfl (by omega)
        exact p'.getVert_length.symm.trans ((congrArg p'.getVert (by omega)).trans
          (hpr.trans (spiderLegVertex_eq_of_eq legs i₁ (by omega) hr_leg le_rfl (by omega) rfl)))
      set v₀₂ := spiderLegVertex legs i₀ 2 (by omega) (by omega)
      have hv₀₂_not_p : v₀₂ ∉ p'.support := fun hmem ↦ by
        rcases (satisfiesB2_bounds hb2).2.2.2.2.2.2 v₀₂ hmem with
          hnone | ⟨_, heq⟩ | ⟨_, _, _, _, heq⟩
        · exact spiderLegVertex_ne_none legs i₀ 2 _ _ hnone
        · have := (spiderLegVertex_inj heq).2; omega
        · exact hb2.1 (spiderLegVertex_inj heq).1
      have ha'_pos : 1 ≤ oneBasedLabel c' a' := (oneBasedLabel_bounds c' a').1
      have hcb'_val : oneBasedLabel c' b' = oneBasedLabel c' a' + 2 := by
        change oneBasedLabel c' b' = oneBasedLabel c' a' + (p'.length + 1) - 1 at hcb'_p; omega
      have hnone_p1 : p'.getVert 1 = none := hb2.2.2.2.1
      have hnone_cons : none ∈ consistentSet (spiderGraph legs) c' := by
        have hsub : consistentSet (spiderGraph legs) c' ⊆ p'.support.toFinset := fun x hx ↦
          List.mem_toFinset.mpr (hpart1' x hx)
        have hcard : p'.support.toFinset.card ≤ 3 :=
          (List.toFinset_card_le _).trans (by rw [Walk.length_support]; omega)
        rw [Finset.eq_of_subset_of_card_le hsub (by omega)]
        exact List.mem_toFinset.mpr (hnone_p1 ▸ Walk.getVert_mem_support p' 1)
      have hnone_lbl : oneBasedLabel c' none = oneBasedLabel c' a' + 1 := by
        have h1 := hpi'_p 1 (by omega); rw [hnone_p1] at h1; omega
      have hcons_a' := (lemma_ball hT.connected c' a').mp (mem_consistentSet.mp ha'_mem) 1
        v₀₂ b' (by rw [hT.connected.mem_closedBallFinset_iff, ha'_eq,
          dist_spiderGraph_leg_same]; decide)
        (by rw [hT.connected.mem_closedBallFinset_iff, ha'_eq, hb'_eq,
          dist_spiderGraph_leg_diff legs hb2.1]; omega)
      have hv₀₂_pos : 1 ≤ oneBasedLabel c' v₀₂ := (oneBasedLabel_bounds c' v₀₂).1
      have hv₀₂_bounds : oneBasedLabel c' a' - 2 ≤ oneBasedLabel c' v₀₂ ∧
          oneBasedLabel c' v₀₂ ≤ oneBasedLabel c' a' - 1 := by
        have hout := hpart3' v₀₂ hv₀₂_not_p; rw [hcb'_val] at hout
        have hdist_ab : labelDist c' a' b' = 2 := by
          rw [labelDist_of_le c' (by omega), hcb'_val]; omega
        have hcons_a'' : (oneBasedLabel c' a' - oneBasedLabel c' v₀₂) +
            (oneBasedLabel c' v₀₂ - oneBasedLabel c' a') ≤ 2 :=
          (labelDist_eq_max_sub c' a' v₀₂).symm.trans_le (hcons_a'.trans_eq hdist_ab)
        generalize ha_lbl : oneBasedLabel c' a' = la at ha'_pos hv₀₂_pos hout hcons_a'' ⊢
        generalize hv_lbl : oneBasedLabel c' v₀₂ = lv at hv₀₂_pos hout hcons_a'' ⊢
        rcases hout with hlt | hgt <;> omega
      let baseSet : Finset ℕ := {oneBasedLabel c' a' - 2, oneBasedLabel c' a' - 1,
        oneBasedLabel c' a' + 3, oneBasedLabel c' a' + 4}
      let S_cod : Finset ℕ := baseSet.erase (oneBasedLabel c' v₀₂)
      let f : {i'' : Fin k // i'' ∈ (Finset.univ.erase i₀).erase i₁} → S_cod :=
        fun i'' ↦ ⟨oneBasedLabel c' (spiderLegVertex legs i''.1 1 le_rfl (hpos i''.1)), by
          obtain ⟨hi1, hi0'⟩ := Finset.mem_erase.mp i''.2
          set x'' := spiderLegVertex legs i''.1 1 le_rfl (hpos i''.1)
          have hcons_w := (lemma_ball hT.connected c' none).mp (mem_consistentSet.mp hnone_cons) 1
            x'' v₀₂
            (by rw [hT.connected.mem_closedBallFinset_iff, dist_spiderGraph_none_leg])
            (by rw [hT.connected.mem_closedBallFinset_iff, dist_spiderGraph_none_leg]; omega)
          have hx_not_p' : x'' ∉ p'.support := fun hmem ↦ by
            rcases (satisfiesB2_bounds hb2).2.2.2.2.2.2 _ hmem with
              hnone | ⟨_, heq⟩ | ⟨_, _, _, _, heq⟩
            · exact spiderLegVertex_ne_none legs i''.1 1 _ _ hnone
            · exact (Finset.mem_erase.mp hi0').1 (spiderLegVertex_inj heq).1
            · exact hi1 (spiderLegVertex_inj heq).1
          have hout := hpart3' x'' hx_not_p'; rw [hcb'_val] at hout
          have hdist_wv : labelDist c' none v₀₂ ≤ 3 := by
            rw [labelDist_of_ge c' (by omega), hnone_lbl]; omega
          have hcons_w'' : (oneBasedLabel c' none - oneBasedLabel c' x'') +
              (oneBasedLabel c' x'' - oneBasedLabel c' none) ≤ 3 :=
            (labelDist_eq_max_sub c' none x'').symm.trans_le (hcons_w.trans hdist_wv)
          rw [hnone_lbl] at hcons_w''
          have hx''_pos : 1 ≤ oneBasedLabel c' x'' := (oneBasedLabel_bounds c' x'').1
          have hx''_ne : oneBasedLabel c' x'' ≠ oneBasedLabel c' v₀₂ := fun h ↦
            (Finset.mem_erase.mp hi0').1 (spiderLegVertex_inj (oneBasedLabel_injective c' h)).1
          rw [Finset.mem_erase]; refine ⟨hx''_ne, ?_⟩
          simp only [baseSet, Finset.mem_insert, Finset.mem_singleton]
          generalize ha_lbl : oneBasedLabel c' a' = la at ha'_pos hx''_pos hout hcons_w'' ⊢
          generalize hx_lbl : oneBasedLabel c' x'' = lx at hx''_pos hout hcons_w'' ⊢
          rcases hout with hlt | hgt <;> omega⟩
      have hcard_dom_le := Fintype.card_le_of_injective f fun _ _ hxy ↦
        Subtype.ext (spiderLegVertex_inj (oneBasedLabel_injective c' (congrArg Subtype.val hxy))).1
      rw [Fintype.card_coe, Fintype.card_coe, card_univ_erase_erase hb2.1.symm] at hcard_dom_le
      have hv_in_base : oneBasedLabel c' v₀₂ ∈ baseSet := by
        simp only [baseSet, Finset.mem_insert, Finset.mem_singleton]; omega
      have hbase_card : baseSet.card ≤ 4 := (Finset.card_insert_le _ _).trans
        (Nat.succ_le_succ ((Finset.card_insert_le _ _).trans
          (Nat.succ_le_succ (Finset.card_insert_le _ _))))
      have hcod_card : S_cod.card ≤ 3 := by
        dsimp only [S_cod]; have := Finset.card_erase_of_mem hv_in_base; omega
      omega
    · have hi₁_eq2 : legs i₁ = 2 := by
        have := hmono (fin_le_sub_one i₁); have := hpos i₁
        have := hmono (show (⟨1, by omega⟩ : Fin k) ≤ i₁ by
          simp only [Fin.le_def]; have := Fin.val_ne_of_ne hi₁_eq0; dsimp only at this ⊢; omega)
        omega
      have h2 := ((lemma_B2 (by omega) legs hpos c' (by omega) ha'_mem hb'_mem ha'_min hb'_max
        hb2 (by omega)).2 (by omega)).2; omega
  have hi₀_eq0 : i₀ = ⟨0, by omega⟩ := by
    by_contra hne0
    have := hmono (show (⟨1, by omega⟩ : Fin k) ≤ i₀ by
      simp only [Fin.le_def]; have := Fin.val_ne_of_ne hne0; dsimp only at this ⊢; omega); omega
  have hi₁_eq2 : legs i₁ = 2 := by
    have := hmono (fin_le_sub_one i₁); have := hpos i₁
    have hne_i₁0 : i₁ ≠ ⟨0, by omega⟩ := hi₀_eq0 ▸ hb2.1.symm
    have := hmono (show (⟨1, by omega⟩ : Fin k) ≤ i₁ by
      simp only [Fin.le_def]; have := Fin.val_ne_of_ne hne_i₁0; dsimp only at this ⊢; omega); omega
  have h5 := (satisfiesB2_bounds hb2).2.2.2.1; have h6 := hb2.2.1
  rcases (by omega : ((isTree_spiderGraph legs).uniquePath a' b').length + 1 = 3 ∨
      ((isTree_spiderGraph legs).uniquePath a' b').length + 1 = 4) with hm'3 | hm'4
  · set hT := isTree_spiderGraph legs; set p' := hT.uniquePath a' b'
    have hp'len_eq : p'.length = ((isTree_spiderGraph legs).uniquePath a' b').length := rfl
    obtain ⟨_, ⟨hpi'_p, hcb'_p, _⟩, hpart3'⟩ :=
      theorem_path hT c' (by omega) ha'_mem hb'_mem ha'_min hb'_max
    have hw_lbl : oneBasedLabel c' none = oneBasedLabel c' a' + 1 := by
      rw [← hb2.2.2.2.1, hpi'_p 1 (by omega)]
    have hb'_eq : b' = spiderLegVertex legs i₁ 1 le_rfl (by omega) := by
      obtain ⟨hr_leg, hpr⟩ := hb2.2.2.2.2 2 le_rfl (by omega)
      exact p'.getVert_length.symm.trans ((congrArg p'.getVert (by omega)).trans
        (hpr.trans (spiderLegVertex_eq_of_eq legs i₁ (by omega) hr_leg le_rfl (by omega) rfl)))
    let v₁₂ := spiderLegVertex legs i₁ 2 (by omega) (by omega)
    have hv₁₂_not_p : v₁₂ ∉ p'.support := fun hmem ↦ by
      rcases (satisfiesB2_bounds hb2).2.2.2.2.2.2 v₁₂ hmem with
        hnone | ⟨_, heq⟩ | ⟨_, _, _, _, heq⟩
      · exact spiderLegVertex_ne_none legs i₁ 2 _ _ hnone
      · exact hb2.1.symm (spiderLegVertex_inj heq).1
      · have := (spiderLegVertex_inj heq).2; omega
    have hv₁₂_ball_b' : v₁₂ ∈ (spiderGraph legs).closedBallFinset b' 1 := by
      rw [hT.connected.mem_closedBallFinset_iff, hb'_eq, dist_spiderGraph_leg_same]; omega
    have hv₁₂_mem := (corollary_ballgrowth hT c' (by omega) ha'_mem hb'_mem ha'_min hb'_max
      le_rfl (by omega)).2.2.1 hv₁₂_ball_b'
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hv₁₂_mem
    have hv₁₂_lbl : oneBasedLabel c' v₁₂ = oneBasedLabel c' a' + 3 ∨
        oneBasedLabel c' v₁₂ = oneBasedLabel c' a' + 4 := by
      rcases hv₁₂_mem with himg | ⟨hlo, hhi⟩
      · obtain ⟨idx, hidx_rng, hidx_eq⟩ := Finset.mem_image.mp himg
        rw [Finset.mem_range] at hidx_rng
        rcases (by omega : idx = 0 ∨ idx = 1) with rfl | rfl
        · rw [show p'.length + 1 - 1 - 0 = p'.length by omega, p'.getVert_length] at hidx_eq
          exact absurd (hidx_eq ▸ p'.end_mem_support) hv₁₂_not_p
        · exact absurd (hidx_eq ▸ p'.getVert_mem_support (p'.length + 1 - 1 - 1)) hv₁₂_not_p
      · rw [hcb'_p] at hlo hhi; omega
    have hw_mem : none ∈ consistentSet (spiderGraph legs) c' := by
      by_contra hnone_not
      have hsub3 : consistentSet (spiderGraph legs) c' ⊆ {a', b'} := fun x hx ↦ by
        have hx_supp := (theorem_path hT c' (by omega) ha'_mem hb'_mem ha'_min hb'_max).1 x hx
        rcases (satisfiesB2_bounds hb2).2.2.2.2.2.2 x hx_supp with rfl | ⟨_, heq⟩ |
          ⟨j', _, _, _, heq⟩
        · exact absurd hx hnone_not
        · exact Finset.mem_insert.mpr
            (Or.inl (heq.trans (hb2.2.2.1.2.symm.trans p'.getVert_zero)))
        · have hj'_eq : j' = 1 := by omega
          subst hj'_eq; simp [hb'_eq, heq]
      have hle_two := (Finset.card_le_card hsub3).trans (Finset.card_insert_le a' {b'})
      rw [Finset.card_singleton] at hle_two; omega
    let S_cod : Finset ℕ := ({oneBasedLabel c' a' - 2, oneBasedLabel c' a' - 1,
      oneBasedLabel c' a' + 3, oneBasedLabel c' a' + 4} : Finset ℕ) \ {oneBasedLabel c' v₁₂}
    let f : {i'' : Fin k // i'' ∈ (Finset.univ.erase i₀).erase i₁} → S_cod :=
      fun i'' ↦ ⟨oneBasedLabel c' (spiderLegVertex legs i''.1 1 le_rfl (hpos i''.1)), by
        obtain ⟨hi1, hi0'⟩ := Finset.mem_erase.mp i''.2
        have hcons_w := (lemma_ball hT.connected c' none).mp (mem_consistentSet.mp hw_mem) 1
          _ v₁₂ (by rw [hT.connected.mem_closedBallFinset_iff,
            dist_spiderGraph_none_leg legs i''.1 1 le_rfl (hpos i''.1)])
          (by rw [hT.connected.mem_closedBallFinset_iff, dist_spiderGraph_none_leg]; decide)
        have hx_not_p' : spiderLegVertex legs i''.1 1 le_rfl (hpos i''.1) ∉ p'.support :=
            fun hmem ↦ by
          rcases (satisfiesB2_bounds hb2).2.2.2.2.2.2 _ hmem with
            hnone | ⟨_, heq⟩ | ⟨_, _, _, _, heq⟩
          · exact spiderLegVertex_ne_none legs i''.1 1 _ _ hnone
          · exact (Finset.mem_erase.mp hi0').1 (spiderLegVertex_inj heq).1
          · exact hi1 (spiderLegVertex_inj heq).1
        have hout := hpart3' _ hx_not_p'; rw [hcb'_p] at hout
        rw [labelDist_eq_max_sub, labelDist_eq_max_sub, hw_lbl] at hcons_w
        simp only [S_cod, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
        refine ⟨?_, fun h ↦ hi1 (spiderLegVertex_inj (oneBasedLabel_injective c' h)).1⟩
        let y := oneBasedLabel c' (spiderLegVertex legs i''.1 1 le_rfl (hpos i''.1))
        change y = oneBasedLabel c' a' - 2 ∨ y = oneBasedLabel c' a' - 1 ∨
          y = oneBasedLabel c' a' + 3 ∨ y = oneBasedLabel c' a' + 4
        rcases hv₁₂_lbl with hv | hv <;> rcases hout with hlt | hgt <;> omega⟩
    have hcard_dom_le := Fintype.card_le_of_injective f fun _ _ hxy ↦
      Subtype.ext (spiderLegVertex_inj (oneBasedLabel_injective c' (congrArg Subtype.val hxy))).1
    rw [Fintype.card_coe, Fintype.card_coe, card_univ_erase_erase hb2.1.symm] at hcard_dom_le
    have hcod_card : S_cod.card ≤ 3 := by
      dsimp only [S_cod]
      rw [Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr (by
          rcases hv₁₂_lbl with h | h <;> simp [h])), Finset.card_singleton]
      have : ({oneBasedLabel c' a' - 2, oneBasedLabel c' a' - 1,
          oneBasedLabel c' a' + 3, oneBasedLabel c' a' + 4} : Finset ℕ).card ≤ 4 :=
        (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ((Finset.card_insert_le _ _).trans
          (Nat.succ_le_succ ((Finset.card_insert_le _ _).trans (by simp)))))
      omega
    omega
  · have := (proposition_excnecessary (by omega) legs hmono hl1 c' (by omega)
      ha'_mem hb'_mem ha'_min hb'_max hb2 hi₀_one
      (consistentSet_sdiff_subset_leg (by omega) legs hpos c' (by omega)
        ha'_mem hb'_mem ha'_min hb'_max hb2 (by omega))).2 (by omega)
    omega

/-- **Theorem 5.15 (`thm:spiderfull`)**: Let `G = SP(w; 1, ℓ_2, ..., ℓ_k)` with `k ≥ 4`,
`1 = ℓ_1 ≤ ℓ_2 ≤ ... ≤ ℓ_k`, and `ℓ_k ≥ 2`. Then `ldc(G) = ⌈ℓ_k / 2⌉ + 2` if
`IsExceptionalSpider legs` holds, and `ldc(G) = ⌈ℓ_k / 2⌉ + 1` otherwise. -/
theorem theorem_spiderfull {k : ℕ} (hk4 : 4 ≤ k) (legs : Fin k → ℕ)
    (hmono : Monotone legs) (hl1 : legs ⟨0, by omega⟩ = 1)
    (hlk : 2 ≤ legs ⟨k - 1, by omega⟩) :
    listDistanceConsistency (spiderGraph legs) =
      if IsExceptionalSpider legs then (legs ⟨k - 1, by omega⟩ + 1) / 2 + 2
      else (legs ⟨k - 1, by omega⟩ + 1) / 2 + 1 := by
  have hpos : ∀ i : Fin k, 1 ≤ legs i := fun i ↦ by have := hmono (fin_zero_le i); omega
  split_ifs with hexc
  · exact theorem_spiderexc hk4 legs hmono hl1 hlk hexc
  · obtain ⟨⟨_, hhigh⟩, hprop2⟩ := proposition_spiderk4 hk4 legs hmono hl1 hlk
    by_contra hne_low
    have hldc : listDistanceConsistency (spiderGraph legs) =
        (legs ⟨k - 1, by omega⟩ + 1) / 2 + 2 := by omega
    apply hexc
    by_cases hlk3 : 3 ≤ legs ⟨k - 1, by omega⟩
    · obtain ⟨c, hopt⟩ := exists_optimalLabeling (spiderGraph legs)
      obtain ⟨c', i₀, i₁, a, b, _, hopt', ha_mem, hb_mem, ha_min, hb_max, hb2, hi₀_one,
          hm4, _, hsub_leg, _⟩ := hprop2 hldc hlk3 c hopt
      obtain ⟨hceil_eq, _, hMt⟩ :=
        lemma_excrange hk4 legs hmono hl1 hlk3 hldc c' hopt' ha_mem hb_mem ha_min hb_max hb2
      have hk_le5 : k ≤ 5 := (proposition_excnecessary hk4 legs hmono hl1 c'
        (by rw [hopt', hldc]; omega) ha_mem hb_mem ha_min hb_max hb2 hi₀_one hsub_leg).2 hm4
      rcases (by omega : k = 4 ∨ k = 5) with hk4_eq | hk5_eq
      · subst hk4_eq; simp only [isExceptionalSpider_def, le_rfl, ↓reduceDIte]
        left; refine ⟨trivial, ?_⟩
        change legs 1 ≤ 2 ∨ (legs 1 = 3 ∧ legs 3 ≤ 4)
        have hd3 : (⟨4 - 1, by omega⟩ : Fin 4) = 3 := rfl
        rw [hd3] at hceil_eq
        have hlast3 : legs ⟨4 - 1, by omega⟩ = legs 3 := rfl
        by_cases hl2_le2 : legs 1 ≤ 2
        · exact Or.inl hl2_le2
        · right; have h12 : legs 1 ≤ legs 2 := hmono (by decide)
          have h23 : legs 2 ≤ legs 3 := hmono (by decide)
          have hi0_eq : i₀ = 0 := by
            by_contra hne0; have := hmono (fin4_one_le_of_ne_zero hne0); omega
          have hi1_ne0 : i₁ ≠ 0 := hi0_eq ▸ hb2.1.symm
          have h1_le_i1 : legs 1 ≤ legs i₁ := hmono (fin4_one_le_of_ne_zero hi1_ne0)
          have hli₁_le3 : legs i₁ ≤ 3 := by
            by_contra hgt3
            have h3 := hMt 3 (by omega) (by omega); rw [twoLegsExcludedBallCount_def] at h3
            have hsum : ∑ j ∈ (Finset.univ.erase i₀).erase i₁, 3 ≤
                ∑ j ∈ (Finset.univ.erase i₀).erase i₁, min (legs j) 3 := by
              refine Finset.sum_le_sum fun j hj ↦ ?_
              have hj0 : j ≠ 0 := hi0_eq ▸ (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
              have := hmono (fin4_one_le_of_ne_zero hj0); omega
            rw [Finset.sum_const, card_univ_erase_erase hb2.1.symm, smul_eq_mul] at hsum; omega
          have hle3 : legs i₁ ≤ legs 3 := hmono (Fin.le_last i₁); omega
      · subst hk5_eq; simp only [isExceptionalSpider_def, show 4 ≤ 5 by decide, ↓reduceDIte]
        right; left; refine ⟨trivial, ?_⟩
        change legs 2 = 1 ∨ legs 4 = 2
        have hd4 : (⟨5 - 1, by omega⟩ : Fin 5) = 4 := rfl
        rw [hd4] at hceil_eq
        have hlast4 : legs ⟨5 - 1, by omega⟩ = legs 4 := rfl
        by_cases hl5_eq2 : legs 4 = 2
        · exact Or.inr hl5_eq2
        · left; have h12 : legs 1 ≤ legs 2 := hmono (by decide)
          have h23 : legs 2 ≤ legs 3 := hmono (by decide)
          have h34 : legs 3 ≤ legs 4 := hmono (by decide)
          have hle4 : legs i₁ ≤ legs 4 := hmono (Fin.le_last i₁); by_contra hl3_ne1
          have hl2_ge2 : 2 ≤ legs 2 := by have := hpos 2; omega
          have hl0 : legs 0 = 1 := hl1
          have h1_pos : 1 ≤ legs 1 := hpos 1
          have hi0_01 : i₀ = 0 ∨ i₀ = 1 := by
            have : legs ⟨2, by decide⟩ = legs 2 := rfl; have : legs ⟨3, by decide⟩ = legs 3 := rfl
            have : legs ⟨4, by decide⟩ = legs 4 := rfl
            fin_cases i₀ <;> dsimp only at * <;> first | exact Or.inl rfl | exact Or.inr rfl | omega
          have hli1_ge3 : 3 ≤ legs i₁ := by
            have : (legs i₁ + 1) / 2 = (legs 4 + 1) / 2 := hceil_eq; omega
          have h2 := hMt 2 (by omega) (by omega); rw [twoLegsExcludedBallCount_def] at h2
          set S := ((Finset.univ : Finset (Fin 5)).erase i₀).erase i₁
          let U01 : Finset (Fin 5) := {0, 1}
          have hScard : S.card = 3 := card_univ_erase_erase hb2.1.symm
          have hi0_notS : i₀ ∉ S := fun h ↦ (Finset.mem_erase.mp (Finset.mem_erase.mp h).2).1 rfl
          have hsub01 : S ∩ U01 ⊆ U01.erase i₀ := fun x hx ↦ Finset.mem_erase.mpr
            ⟨fun h ↦ hi0_notS (h ▸ (Finset.mem_inter.mp hx).1), (Finset.mem_inter.mp hx).2⟩
          have hinter_le : (S ∩ U01).card ≤ 1 :=
            (Finset.card_le_card hsub01).trans (by rcases hi0_01 with rfl | rfl <;> decide)
          have hsplit : (∑ j ∈ S \ U01, min (legs j) 2) + (∑ j ∈ S ∩ U01, min (legs j) 2) =
              ∑ j ∈ S, min (legs j) 2 :=
            (Finset.sum_union (Finset.disjoint_sdiff_inter S U01)).symm.trans
              (by rw [Finset.sdiff_union_inter])
          have hsum_sdiff : ∑ _j ∈ S \ U01, 2 ≤ ∑ j ∈ S \ U01, min (legs j) 2 :=
            Finset.sum_le_sum fun j hj ↦ by
              have hj' := (Finset.mem_sdiff.mp hj).2; fin_cases j <;> simp_all [U01]; omega
          have hsum_inter : ∑ _j ∈ S ∩ U01, 1 ≤ ∑ j ∈ S ∩ U01, min (legs j) 2 :=
            Finset.sum_le_sum fun j _ ↦ by have := hpos j; omega
          rw [Finset.sum_const, smul_eq_mul] at hsum_sdiff hsum_inter
          have hcard_sdiff := Finset.card_sdiff_add_card_inter S U01; omega
    · have hlk_eq2 : legs ⟨k - 1, by omega⟩ = 2 := by omega
      simp only [isExceptionalSpider_def, hk4, ↓reduceDIte]
      rcases (by omega : k = 4 ∨ k = 5 ∨ 6 ≤ k) with hk4_eq | hk5_eq | hk6
      · left; exact ⟨hk4_eq, Or.inl (by have := hmono (show ⟨1, by omega⟩ ≤ (⟨k - 1, by omega⟩ :
          Fin k) by simp [Fin.le_def]; omega); omega)⟩
      · subst hk5_eq; right; left; exact ⟨rfl, Or.inr hlk_eq2⟩
      · right; right; refine ⟨hk6, ?_, hlk_eq2⟩; by_contra hl2_ne1
        exact no_spider_ldc_upper_k6_lk2 hk6 legs hmono hl1
          (by have := hpos ⟨1, by omega⟩; omega) hlk_eq2 (by rw [hldc, hlk_eq2])

end SpiderFourOrMoreLegsOneUnit

section SpiderSummary

/-- **Theorem 5.16 (`thm:spidersummary`)**: Complete determination of `ldc(SP(w; ℓ_1, ..., ℓ_k))`
for every spider with `k ≥ 3` legs satisfying `1 ≤ ℓ_1 ≤ ... ≤ ℓ_k`. -/
theorem theorem_spidersummary {k : ℕ} (hk : 3 ≤ k) (legs : Fin k → ℕ)
    (hmono : Monotone legs) (hpos : ∀ i : Fin k, 1 ≤ legs i) :
    listDistanceConsistency (spiderGraph legs) =
      if legs ⟨k - 1, by omega⟩ = 1 then 3
      else if k = 3 ∧ legs ⟨0, by omega⟩ = 1 then legs ⟨k - 1, by omega⟩ + 2
      else if k = 3 ∧ 2 ≤ legs ⟨0, by omega⟩ then legs ⟨k - 1, by omega⟩ / 2 + 2
      else if 4 ≤ k ∧ legs ⟨0, by omega⟩ = 1 ∧ IsExceptionalSpider legs then
        (legs ⟨k - 1, by omega⟩ + 1) / 2 + 2
      else (legs ⟨k - 1, by omega⟩ + 1) / 2 + 1 := by
  by_cases hlk1 : legs ⟨k - 1, by omega⟩ = 1
  · simp only [hlk1, ↓reduceIte]
    have hall1 : ∀ i : Fin k, legs i = 1 := fun i ↦ by
      have := hpos i; have := hmono (fin_le_sub_one i); omega
    apply le_antisymm
    · refine spider_ldc_le_of_path_bound legs 3 (by decide) fun _ _ {a b} _ _ _ _ ↦ ?_
      rw [(isTree_spiderGraph legs).uniquePath_length_eq_dist]
      rcases a with none | ⟨ia, ja⟩ <;> rcases b with none | ⟨ib, jb⟩
      · simp
      · rw [dist_spiderGraph_none_some]; have := hall1 ib; omega
      · rw [dist_spiderGraph_some_none]; have := hall1 ia; omega
      · rw [dist_spiderGraph_some_some]; have := ja.isLt; have := jb.isLt
        have := hall1 ia; have := hall1 ib; split_ifs <;> omega
    · have := hpos ⟨0, by omega⟩; have := hpos ⟨1, by omega⟩
      have hadj : ∀ idx : Fin k, (spiderGraph legs).Adj none
          (some ⟨idx, ⟨0, by have := hpos idx; omega⟩⟩) := fun _ ↦ by change (0 : ℕ) = 0; rfl
      have hleaf : ∀ idx : Fin k, IsLeaf (spiderGraph legs)
          (some ⟨idx, ⟨0, by have := hpos idx; omega⟩⟩) := fun idx ↦
        ⟨none, (hadj idx).symm, fun u hu ↦ by
          rcases u with none | p
          · rfl
          · simp only [spiderGraph_adj_some_some] at hu; have := p.2.isLt; have := hall1 p.1; omega⟩
      exact lemma_twoleaves (isTree_spiderGraph legs)
        (fun h ↦ by have := congrArg (fun x ↦ (Sigma.fst x).val) (Option.some.inj h); simp at this)
        (hadj ⟨0, by omega⟩) (hadj ⟨1, by omega⟩) (hleaf ⟨0, by omega⟩) (hleaf ⟨1, by omega⟩)
  · simp only [hlk1, ↓reduceIte]
    have hlk2 : 2 ≤ legs ⟨k - 1, by omega⟩ := by have := hpos ⟨k - 1, by omega⟩; omega
    have := hpos ⟨0, by omega⟩; by_cases hk3 : k = 3
    · subst hk3; by_cases hl0_1 : legs ⟨0, by omega⟩ = 1
      · simp only [hl0_1, and_self, ↓reduceIte]; exact theorem_spider3short legs hmono hl0_1
      · simp only [hl0_1, and_false,
          show 3 = 3 ∧ 2 ≤ legs ⟨0, by omega⟩ from ⟨rfl, by omega⟩, ↓reduceIte]
        have hlong := theorem_spiderlong (by decide) legs hmono (by omega)
        simp only [↓reduceIte] at hlong; exact hlong
    · simp only [hk3, false_and, ↓reduceIte]; by_cases hl0_1 : legs ⟨0, by omega⟩ = 1
      · have hfull := theorem_spiderfull (by omega) legs hmono hl0_1 hlk2
        by_cases hexc : IsExceptionalSpider legs
        · simp only [show 4 ≤ k ∧ legs ⟨0, by omega⟩ = 1 ∧ IsExceptionalSpider legs from
            ⟨by omega, hl0_1, hexc⟩, ↓reduceIte] at hfull ⊢; exact hfull
        · simp only [hexc, and_false, ↓reduceIte] at hfull ⊢; exact hfull
      · simp only [hl0_1, false_and, and_false, ↓reduceIte]
        have hlong := theorem_spiderlong hk legs hmono (by omega)
        simp only [hk3, ↓reduceIte] at hlong; exact hlong
end SpiderSummary
end Papers.arxiv_2609_03803
