module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jasine Babu, Pratik Ghosal, Cipriyano
   Simoes, "Eternal Vertex Cover Problem on Halin Graphs", arXiv:2607.23155,
   https://arxiv.org/abs/2607.23155. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_23155.CaterpillarMoves

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Improved 4/3 Bound for Caterpillar Halin Graphs (Section 5, Part 3)

This module completes Section 5 of Babu–Ghosal–Simoes (`arXiv:2607.23155`), proving:
* **Claim `clm:caterpillarproof`** (`algo2_isEternalVertexCoverClass`),
* **Lemma `lem:size_of_c1`** (`algo2_card_le_four_thirds`),
* **Theorem `thm:main_caterpillar_bound`** (`caterpillarHalin_evc_le_four_thirds_mvc`,
  `rho_caterpillarHalin_le_four_thirds`), and
* the non-vacuity witness `caterpillarHalin_nonvacuity_witness`.
-/

public section

namespace Papers.arxiv_2607_23155

open SimpleGraph

/-! ### 3. Claim `clm:caterpillarproof`, Lemma `lem:size_of_c1`, and
Theorem `thm:main_caterpillar_bound` -/

section MainCaterpillarTheorem

variable {V : Type*}

/-- Combine a full-spine bijection and a full-cycle bijection into a `CanDefend` witness. -/
private lemma canDefend_of_full_spine_cycle {H : HalinGraph V} (sp : CaterpillarSpine H)
    {A B : Set V}
    (ms : Fin sp.len → Fin sp.len)
    (hms_inj : Set.InjOn ms { i | sp.vert i ∈ A })
    (hms_img : ms '' { i | sp.vert i ∈ A } = { i | sp.vert i ∈ B })
    (hms_mv : ∀ i, sp.vert i ∈ A → sp.vert (ms i) = sp.vert i ∨
      H.graph.Adj (sp.vert i) (sp.vert (ms i)))
    (mc : ZMod H.cycleLen → ZMod H.cycleLen)
    (hmc_inj : Set.InjOn mc { t | H.cycle t ∈ A })
    (hmc_img : mc '' { t | H.cycle t ∈ A } = { t | H.cycle t ∈ B })
    (hmc_mv : ∀ t, H.cycle t ∈ A → H.cycle (mc t) = H.cycle t ∨
      H.graph.Adj (H.cycle t) (H.cycle (mc t)))
    {u v : V}
    (hdef : (∃ i : Fin sp.len, u = sp.vert i ∧ v = sp.vert (ms i) ∧ sp.vert i ∈ A) ∨
            (∃ t : ZMod H.cycleLen, u = H.cycle t ∧ v = H.cycle (mc t) ∧ H.cycle t ∈ A)) :
    CanDefend H.graph A B u v := by
  classical
  let f : V → V := fun w ↦
    if hw : IsTreeInternal H.tree w then
      sp.vert (ms ((sp.isTreeInternal_iff_mem_range w).mp hw).choose)
    else
      H.cycle (mc ((H.isTreeLeaf_iff_mem_range w).mp
        ((H.isTreeLeaf_or_isTreeInternal w).resolve_right hw)).choose)
  have hf_vert : ∀ i : Fin sp.len, f (sp.vert i) = sp.vert (ms i) := fun i ↦ by
    have hv : IsTreeInternal H.tree (sp.vert i) := sp.isTreeInternal_vert i
    dsimp only [f]; simp only [hv, ↓reduceDIte]
    have hch : ((sp.isTreeInternal_iff_mem_range (sp.vert i)).mp hv).choose = i :=
      sp.vert_injective ((sp.isTreeInternal_iff_mem_range (sp.vert i)).mp hv).choose_spec
    rw [hch]
  have hf_cycle : ∀ t : ZMod H.cycleLen, f (H.cycle t) = H.cycle (mc t) := fun t ↦ by
    have hv : ¬ IsTreeInternal H.tree (H.cycle t) :=
      fun hi ↦ not_isTreeInternal_of_isTreeLeaf (H.isTreeLeaf_cycle t) hi
    dsimp only [f]; simp only [hv, ↓reduceDIte]
    have hch : ((H.isTreeLeaf_iff_mem_range (H.cycle t)).mp
        ((H.isTreeLeaf_or_isTreeInternal (H.cycle t)).resolve_right hv)).choose = t :=
      H.cycle_injective ((H.isTreeLeaf_iff_mem_range (H.cycle t)).mp
        ((H.isTreeLeaf_or_isTreeInternal (H.cycle t)).resolve_right hv)).choose_spec
    rw [hch]
  rw [canDefend_iff]
  refine ⟨f, ?_, ?_, ?_, ?_⟩
  · intro a ha b hb hab
    rcases H.isTreeLeaf_or_isTreeInternal a with hla | hia <;>
    rcases H.isTreeLeaf_or_isTreeInternal b with hlb | hib
    · obtain ⟨ta, rfl⟩ := (H.isTreeLeaf_iff_mem_range a).mp hla
      obtain ⟨tb, rfl⟩ := (H.isTreeLeaf_iff_mem_range b).mp hlb
      rw [hf_cycle, hf_cycle] at hab
      exact congrArg H.cycle (hmc_inj ha hb (H.cycle_injective hab))
    · obtain ⟨ta, rfl⟩ := (H.isTreeLeaf_iff_mem_range a).mp hla
      obtain ⟨ib, rfl⟩ := (sp.isTreeInternal_iff_mem_range b).mp hib
      rw [hf_cycle, hf_vert] at hab
      exact absurd hab.symm (sp.vert_ne_cycle _ _)
    · obtain ⟨ia, rfl⟩ := (sp.isTreeInternal_iff_mem_range a).mp hia
      obtain ⟨tb, rfl⟩ := (H.isTreeLeaf_iff_mem_range b).mp hlb
      rw [hf_vert, hf_cycle] at hab
      exact absurd hab (sp.vert_ne_cycle _ _)
    · obtain ⟨ia, rfl⟩ := (sp.isTreeInternal_iff_mem_range a).mp hia
      obtain ⟨ib, rfl⟩ := (sp.isTreeInternal_iff_mem_range b).mp hib
      rw [hf_vert, hf_vert] at hab
      exact congrArg sp.vert (hms_inj ha hb (sp.vert_injective hab))
  · ext w
    constructor
    · rintro ⟨a, ha, rfl⟩
      rcases H.isTreeLeaf_or_isTreeInternal a with hla | hia
      · obtain ⟨ta, rfl⟩ := (H.isTreeLeaf_iff_mem_range a).mp hla
        rw [hf_cycle]
        have h : mc ta ∈ mc '' { t | H.cycle t ∈ A } := ⟨ta, ha, rfl⟩
        rw [hmc_img] at h; exact h
      · obtain ⟨ia, rfl⟩ := (sp.isTreeInternal_iff_mem_range a).mp hia
        rw [hf_vert]
        have h : ms ia ∈ ms '' { i | sp.vert i ∈ A } := ⟨ia, ha, rfl⟩
        rw [hms_img] at h; exact h
    · intro hw
      rcases H.isTreeLeaf_or_isTreeInternal w with hlw | hiw
      · obtain ⟨t, rfl⟩ := (H.isTreeLeaf_iff_mem_range w).mp hlw
        have h : t ∈ mc '' { t | H.cycle t ∈ A } := by rw [hmc_img]; exact hw
        rcases h with ⟨ta, hta, rfl⟩
        exact ⟨H.cycle ta, hta, hf_cycle ta⟩
      · obtain ⟨i, rfl⟩ := (sp.isTreeInternal_iff_mem_range w).mp hiw
        have h : i ∈ ms '' { i | sp.vert i ∈ A } := by rw [hms_img]; exact hw
        rcases h with ⟨ia, hia, rfl⟩
        exact ⟨sp.vert ia, hia, hf_vert ia⟩
  · intro w hw
    rcases H.isTreeLeaf_or_isTreeInternal w with hlw | hiw
    · obtain ⟨t, rfl⟩ := (H.isTreeLeaf_iff_mem_range w).mp hlw
      rw [hf_cycle]; exact hmc_mv t hw
    · obtain ⟨i, rfl⟩ := (sp.isTreeInternal_iff_mem_range w).mp hiw
      rw [hf_vert]; exact hms_mv i hw
  · left
    rcases hdef with ⟨i, rfl, rfl, hiA⟩ | ⟨t, rfl, rfl, htA⟩
    · exact ⟨hiA, hf_vert i⟩
    · exact ⟨htA, hf_cycle t⟩

/-- Combine a split-spine bijection (`i_exit` exits to `ci_enter`, `j_enter` receives `cj_exit`)
with a split-cycle bijection into a `CanDefend` witness. -/
private lemma canDefend_of_split_spine_cycle {H : HalinGraph V} (sp : CaterpillarSpine H)
    {A B : Set V}
    (i_exit j_enter : Fin sp.len) (ci_enter cj_exit : ZMod H.cycleLen)
    (hi_in : sp.vert i_exit ∈ A) (hj_in : sp.vert j_enter ∈ B)
    (hci_in : H.cycle ci_enter ∈ B) (hcj_in : H.cycle cj_exit ∈ A)
    (hadj_exit : H.graph.Adj (sp.vert i_exit) (H.cycle ci_enter))
    (hadj_enter : H.graph.Adj (H.cycle cj_exit) (sp.vert j_enter))
    (ms : Fin sp.len → Fin sp.len)
    (hms_inj : Set.InjOn ms { t | sp.vert t ∈ A ∧ t ≠ i_exit })
    (hms_img : ms '' { t | sp.vert t ∈ A ∧ t ≠ i_exit } = { t | sp.vert t ∈ B ∧ t ≠ j_enter })
    (hms_mv : ∀ t, sp.vert t ∈ A → t ≠ i_exit →
      sp.vert (ms t) = sp.vert t ∨ H.graph.Adj (sp.vert t) (sp.vert (ms t)))
    (mc : ZMod H.cycleLen → ZMod H.cycleLen)
    (hmc_inj : Set.InjOn mc { t | H.cycle t ∈ A ∧ t ≠ cj_exit })
    (hmc_img : mc '' { t | H.cycle t ∈ A ∧ t ≠ cj_exit } = { t | H.cycle t ∈ B ∧ t ≠ ci_enter })
    (hmc_mv : ∀ t, H.cycle t ∈ A → t ≠ cj_exit →
      H.cycle (mc t) = H.cycle t ∨ H.graph.Adj (H.cycle t) (H.cycle (mc t)))
    {u v : V}
    (hdef : (u = sp.vert i_exit ∧ v = H.cycle ci_enter) ∨
            (u = H.cycle cj_exit ∧ v = sp.vert j_enter) ∨
            (∃ k : Fin sp.len, u = sp.vert k ∧ v = sp.vert (ms k) ∧
              sp.vert k ∈ A ∧ k ≠ i_exit)) :
    CanDefend H.graph A B u v := by
  classical
  let f : V → V := fun w ↦
    if hw : IsTreeInternal H.tree w then
      let k := ((sp.isTreeInternal_iff_mem_range w).mp hw).choose
      if k = i_exit then H.cycle ci_enter else sp.vert (ms k)
    else
      let t := ((H.isTreeLeaf_iff_mem_range w).mp
        ((H.isTreeLeaf_or_isTreeInternal w).resolve_right hw)).choose
      if t = cj_exit then sp.vert j_enter else H.cycle (mc t)
  have hf_vert_exit : f (sp.vert i_exit) = H.cycle ci_enter := by
    have hv : IsTreeInternal H.tree (sp.vert i_exit) := sp.isTreeInternal_vert i_exit
    dsimp only [f]; simp only [hv, ↓reduceDIte]
    have hch : ((sp.isTreeInternal_iff_mem_range (sp.vert i_exit)).mp hv).choose = i_exit :=
      sp.vert_injective ((sp.isTreeInternal_iff_mem_range (sp.vert i_exit)).mp hv).choose_spec
    simp [hch]
  have hf_vert_ne : ∀ k : Fin sp.len, k ≠ i_exit → f (sp.vert k) = sp.vert (ms k) := fun k hne ↦ by
    have hv : IsTreeInternal H.tree (sp.vert k) := sp.isTreeInternal_vert k
    dsimp only [f]; simp only [hv, ↓reduceDIte]
    have hch : ((sp.isTreeInternal_iff_mem_range (sp.vert k)).mp hv).choose = k :=
      sp.vert_injective ((sp.isTreeInternal_iff_mem_range (sp.vert k)).mp hv).choose_spec
    simp [hch, hne]
  have hf_cyc_exit : f (H.cycle cj_exit) = sp.vert j_enter := by
    have hv : ¬ IsTreeInternal H.tree (H.cycle cj_exit) :=
      fun hi ↦ not_isTreeInternal_of_isTreeLeaf (H.isTreeLeaf_cycle cj_exit) hi
    dsimp only [f]; simp only [hv, ↓reduceDIte]
    have hch : ((H.isTreeLeaf_iff_mem_range (H.cycle cj_exit)).mp
        ((H.isTreeLeaf_or_isTreeInternal (H.cycle cj_exit)).resolve_right hv)).choose = cj_exit :=
      H.cycle_injective ((H.isTreeLeaf_iff_mem_range (H.cycle cj_exit)).mp
        ((H.isTreeLeaf_or_isTreeInternal (H.cycle cj_exit)).resolve_right hv)).choose_spec
    simp [hch]
  have hf_cyc_ne : ∀ t : ZMod H.cycleLen, t ≠ cj_exit → f (H.cycle t) = H.cycle (mc t) :=
    fun t hne ↦ by
      have hv : ¬ IsTreeInternal H.tree (H.cycle t) :=
        fun hi ↦ not_isTreeInternal_of_isTreeLeaf (H.isTreeLeaf_cycle t) hi
      dsimp only [f]; simp only [hv, ↓reduceDIte]
      have hch : ((H.isTreeLeaf_iff_mem_range (H.cycle t)).mp
          ((H.isTreeLeaf_or_isTreeInternal (H.cycle t)).resolve_right hv)).choose = t :=
        H.cycle_injective ((H.isTreeLeaf_iff_mem_range (H.cycle t)).mp
          ((H.isTreeLeaf_or_isTreeInternal (H.cycle t)).resolve_right hv)).choose_spec
      simp [hch, hne]
  have hms_ne_j : ∀ k : Fin sp.len, sp.vert k ∈ A → k ≠ i_exit → ms k ≠ j_enter := fun k hk hne ↦ by
    have h : ms k ∈ ms '' { t | sp.vert t ∈ A ∧ t ≠ i_exit } := ⟨k, ⟨hk, hne⟩, rfl⟩
    rw [hms_img] at h; exact h.2
  have hmc_ne_ci : ∀ t : ZMod H.cycleLen, H.cycle t ∈ A → t ≠ cj_exit → mc t ≠ ci_enter :=
    fun t ht hne ↦ by
      have h : mc t ∈ mc '' { t | H.cycle t ∈ A ∧ t ≠ cj_exit } := ⟨t, ⟨ht, hne⟩, rfl⟩
      rw [hmc_img] at h; exact h.2
  rw [canDefend_iff]
  refine ⟨f, ?_, ?_, ?_, ?_⟩
  · intro a ha b hb hab
    rcases H.isTreeLeaf_or_isTreeInternal a with hla | hia <;>
    rcases H.isTreeLeaf_or_isTreeInternal b with hlb | hib
    · obtain ⟨ta, rfl⟩ := (H.isTreeLeaf_iff_mem_range a).mp hla
      obtain ⟨tb, rfl⟩ := (H.isTreeLeaf_iff_mem_range b).mp hlb
      by_cases hae : ta = cj_exit <;> by_cases hbe : tb = cj_exit
      · rw [hae, hbe]
      · rw [hae, hf_cyc_exit, hf_cyc_ne tb hbe] at hab
        exact absurd hab (sp.vert_ne_cycle _ _)
      · rw [hbe, hf_cyc_ne ta hae, hf_cyc_exit] at hab
        exact absurd hab.symm (sp.vert_ne_cycle _ _)
      · rw [hf_cyc_ne ta hae, hf_cyc_ne tb hbe] at hab
        exact congrArg H.cycle (hmc_inj ⟨ha, hae⟩ ⟨hb, hbe⟩ (H.cycle_injective hab))
    · obtain ⟨ta, rfl⟩ := (H.isTreeLeaf_iff_mem_range a).mp hla
      obtain ⟨ib, rfl⟩ := (sp.isTreeInternal_iff_mem_range b).mp hib
      by_cases hae : ta = cj_exit <;> by_cases hbe : ib = i_exit
      · rw [hae, hbe, hf_cyc_exit, hf_vert_exit] at hab
        exact absurd hab (sp.vert_ne_cycle _ _)
      · rw [hae, hf_cyc_exit, hf_vert_ne ib hbe] at hab
        exact absurd (sp.vert_injective hab).symm (hms_ne_j ib hb hbe)
      · rw [hbe, hf_cyc_ne ta hae, hf_vert_exit] at hab
        exact absurd (H.cycle_injective hab) (hmc_ne_ci ta ha hae)
      · rw [hf_cyc_ne ta hae, hf_vert_ne ib hbe] at hab
        exact absurd hab.symm (sp.vert_ne_cycle _ _)
    · obtain ⟨ia, rfl⟩ := (sp.isTreeInternal_iff_mem_range a).mp hia
      obtain ⟨tb, rfl⟩ := (H.isTreeLeaf_iff_mem_range b).mp hlb
      by_cases hae : ia = i_exit <;> by_cases hbe : tb = cj_exit
      · rw [hae, hbe, hf_vert_exit, hf_cyc_exit] at hab
        exact absurd hab.symm (sp.vert_ne_cycle _ _)
      · rw [hae, hf_vert_exit, hf_cyc_ne tb hbe] at hab
        exact absurd (H.cycle_injective hab).symm (hmc_ne_ci tb hb hbe)
      · rw [hbe, hf_vert_ne ia hae, hf_cyc_exit] at hab
        exact absurd (sp.vert_injective hab) (hms_ne_j ia ha hae)
      · rw [hf_vert_ne ia hae, hf_cyc_ne tb hbe] at hab
        exact absurd hab (sp.vert_ne_cycle _ _)
    · obtain ⟨ia, rfl⟩ := (sp.isTreeInternal_iff_mem_range a).mp hia
      obtain ⟨ib, rfl⟩ := (sp.isTreeInternal_iff_mem_range b).mp hib
      by_cases hae : ia = i_exit <;> by_cases hbe : ib = i_exit
      · rw [hae, hbe]
      · rw [hae, hf_vert_exit, hf_vert_ne ib hbe] at hab
        exact absurd hab.symm (sp.vert_ne_cycle _ _)
      · rw [hbe, hf_vert_ne ia hae, hf_vert_exit] at hab
        exact absurd hab (sp.vert_ne_cycle _ _)
      · rw [hf_vert_ne ia hae, hf_vert_ne ib hbe] at hab
        exact congrArg sp.vert (hms_inj ⟨ha, hae⟩ ⟨hb, hbe⟩ (sp.vert_injective hab))
  · ext w
    constructor
    · rintro ⟨a, ha, rfl⟩
      rcases H.isTreeLeaf_or_isTreeInternal a with hla | hia
      · obtain ⟨ta, rfl⟩ := (H.isTreeLeaf_iff_mem_range a).mp hla
        by_cases hae : ta = cj_exit
        · rw [hae, hf_cyc_exit]; exact hj_in
        · rw [hf_cyc_ne ta hae]
          have h : mc ta ∈ mc '' { t | H.cycle t ∈ A ∧ t ≠ cj_exit } := ⟨ta, ⟨ha, hae⟩, rfl⟩
          rw [hmc_img] at h; exact h.1
      · obtain ⟨ia, rfl⟩ := (sp.isTreeInternal_iff_mem_range a).mp hia
        by_cases hae : ia = i_exit
        · rw [hae, hf_vert_exit]; exact hci_in
        · rw [hf_vert_ne ia hae]
          have h : ms ia ∈ ms '' { t | sp.vert t ∈ A ∧ t ≠ i_exit } := ⟨ia, ⟨ha, hae⟩, rfl⟩
          rw [hms_img] at h; exact h.1
    · intro hw
      rcases H.isTreeLeaf_or_isTreeInternal w with hlw | hiw
      · obtain ⟨t, rfl⟩ := (H.isTreeLeaf_iff_mem_range w).mp hlw
        by_cases ht : t = ci_enter
        · subst ht; exact ⟨sp.vert i_exit, hi_in, hf_vert_exit⟩
        · have h : t ∈ mc '' { t | H.cycle t ∈ A ∧ t ≠ cj_exit } := by
            rw [hmc_img]; exact ⟨hw, ht⟩
          rcases h with ⟨ta, ⟨hta, hne⟩, rfl⟩
          exact ⟨H.cycle ta, hta, hf_cyc_ne ta hne⟩
      · obtain ⟨k, rfl⟩ := (sp.isTreeInternal_iff_mem_range w).mp hiw
        by_cases hk : k = j_enter
        · subst hk; exact ⟨H.cycle cj_exit, hcj_in, hf_cyc_exit⟩
        · have h : k ∈ ms '' { t | sp.vert t ∈ A ∧ t ≠ i_exit } := by
            rw [hms_img]; exact ⟨hw, hk⟩
          rcases h with ⟨ka, ⟨hka, hne⟩, rfl⟩
          exact ⟨sp.vert ka, hka, hf_vert_ne ka hne⟩
  · intro w hw
    rcases H.isTreeLeaf_or_isTreeInternal w with hlw | hiw
    · obtain ⟨t, rfl⟩ := (H.isTreeLeaf_iff_mem_range w).mp hlw
      by_cases ht : t = cj_exit
      · rw [ht, hf_cyc_exit]; exact Or.inr hadj_enter
      · rw [hf_cyc_ne t ht]; exact hmc_mv t hw ht
    · obtain ⟨k, rfl⟩ := (sp.isTreeInternal_iff_mem_range w).mp hiw
      by_cases hk : k = i_exit
      · rw [hk, hf_vert_exit]; exact Or.inr hadj_exit
      · rw [hf_vert_ne k hk]; exact hms_mv k hw hk
  · left
    rcases hdef with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨k, rfl, rfl, hkA, hne⟩
    · exact ⟨hi_in, hf_vert_exit⟩
    · exact ⟨hcj_in, hf_cyc_exit⟩
    · exact ⟨hkA, hf_vert_ne k hne⟩

/-- **Claim `clm:caterpillarproof`** (`main.tex:946-948, 1715-1739`):
For any non-wheel caterpillar Halin graph `H` with spine `sp` and minimum vertex cover `S`
containing no three consecutive cycle vertices, the repaired Algorithm 2 class `{C₁, C₂}` is
an eternal vertex cover class of `H.graph`. -/
theorem algo2_isEternalVertexCoverClass [Finite V] {H : HalinGraph V} (sp : CaterpillarSpine H)
    {S : Set V} (hS : H.graph.IsVertexCover S)
    (hno3 : ∀ i : ZMod H.cycleLen, ¬ (H.cycle i ∈ S ∧ H.cycle (i + 1) ∈ S ∧ H.cycle (i + 2) ∈ S)) :
    IsEternalVertexCoverClass H.graph (algo2Class sp S) := by
  obtain ⟨hvc1, hvc2, hcard⟩ := algo2_isVertexCover_and_same_size sp hS
  have hshift : ∀ t : ZMod H.cycleLen,
      H.cycle (t + 1) ∈ algo2C2 sp S ↔ H.cycle t ∈ algo2C1 sp S := cycle_mem_algo2C2_iff sp S
  obtain ⟨hfs1_inj, hfs1_img, hfs1_mv⟩ := fullspinemove_C1_to_C2 sp hS
  obtain ⟨hfs2_inj, hfs2_img, hfs2_mv⟩ := fullspinemove_C2_to_C1 sp hS
  have hdef1 : ∀ u v, H.graph.Adj u v → (u ∉ algo2C1 sp S ∨ v ∉ algo2C1 sp S) →
      CanDefend H.graph (algo2C1 sp S) (algo2C2 sp S) u v := by
    have haux : ∀ u v, H.graph.Adj u v → v ∉ algo2C1 sp S →
        CanDefend H.graph (algo2C1 sp S) (algo2C2 sp S) u v := by
      intro u v hadj hv_not
      have hu_in : u ∈ algo2C1 sp S := (hvc1 hadj).resolve_right hv_not
      rcases H.isTreeLeaf_or_isTreeInternal u with hlu | hiu <;>
      rcases H.isTreeLeaf_or_isTreeInternal v with hlv | hiv
      · -- Case 1 (`C₁ → C₂`): both endpoints on `C`.
        obtain ⟨tu, rfl⟩ := (H.isTreeLeaf_iff_mem_range u).mp hlu
        obtain ⟨tv, rfl⟩ := (H.isTreeLeaf_iff_mem_range v).mp hlv
        rcases (H.graph_adj_cycle_iff tu (H.cycle tv)).mp hadj with hcn | hpred | hsucc
        · exfalso
          exact not_isTreeInternal_of_isTreeLeaf (H.isTreeLeaf_cycle tv)
            (hcn ▸ H.isTreeInternal_cycleNeighbor tu)
        · have htv : tv = tu - 1 := H.cycle_injective hpred
          subst htv
          obtain ⟨hmc_inj, hmc_img⟩ := fullcyclemove_restrictedClockwise H hvc1 hshift
          refine canDefend_of_full_spine_cycle sp (holeChildExchange sp (algo2C1 sp S))
            hfs1_inj hfs1_img hfs1_mv (restrictedClockwiseShift H (algo2C1 sp S) Set.univ)
            hmc_inj hmc_img (fun t _ ↦ ?_) (Or.inr ⟨tu, rfl, ?_, hu_in⟩)
          · rw [restrictedClockwiseShift_univ]
            by_cases hp : H.cycle (t - 1) ∈ algo2C1 sp S
            · simp [hp]
            · simp only [hp, ↓reduceIte]; right
              have h := (H.graph_adj_cycle_succ (t - 1)).symm; simpa using h
          · rw [restrictedClockwiseShift_univ]; simp [hv_not]
        · have htv : tv = tu + 1 := H.cycle_injective hsucc
          subst htv
          obtain ⟨hmc_inj, hmc_img⟩ := fullcyclemove_anticlockwise H hshift
          exact canDefend_of_full_spine_cycle sp (holeChildExchange sp (algo2C1 sp S))
            hfs1_inj hfs1_img hfs1_mv (anticlockwiseShift Set.univ) hmc_inj hmc_img
            (fun t _ ↦ Or.inr (by rw [anticlockwiseShift_univ]; exact H.graph_adj_cycle_succ t))
            (Or.inr ⟨tu, rfl, by rw [anticlockwiseShift_univ], hu_in⟩)
      · -- Case 2b (`C₁ → C₂`): `u = c_j ∈ C₁`, `v = a ∈ P(T) \ C₁`.
        obtain ⟨cj, rfl⟩ := (H.isTreeLeaf_iff_mem_range u).mp hlu
        obtain ⟨j, rfl⟩ := (sp.isTreeInternal_iff_mem_range v).mp hiv
        obtain ⟨hj_lt, ci, hci_adj, hci_not⟩ := algo2_unocc_cycle_neighbor_C1 sp hv_not
        let i : Fin sp.len := ⟨j.val + 1, hj_lt⟩
        have hi_in : sp.vert i ∈ algo2C1 sp S :=
          (hvc1 (sp.graph_adj_succ j hj_lt)).resolve_left hv_not
        have hne_c : ci ≠ cj := fun h ↦ hci_not (h ▸ hu_in)
        obtain ⟨hms_inj, hms_img, hms_mv, hj2⟩ :=
          splitspinemove_C1_to_C2 sp hS (j := j) (i := i) (by dsimp [i]; omega)
            (Or.inl ⟨hv_not, by dsimp [i]; omega⟩) hi_in
        obtain ⟨hmc_inj, hmc_img, hmc_mv, hci2⟩ :=
          splitcyclemove_C1_to_C2 H hvc1 hshift hne_c hci_not hu_in
        exact canDefend_of_split_spine_cycle sp i j ci cj hi_in hj2 hci2 hu_in
          (H.graph_adj_of_tree hci_adj) hadj
          (splitSpineMove12 sp (algo2C1 sp S) j i) hms_inj hms_img hms_mv
          (splitCycleMove12 H (algo2C1 sp S) ci cj) hmc_inj hmc_img hmc_mv
          (Or.inr (Or.inl ⟨rfl, rfl⟩))
      · -- Case 2a (`C₁ → C₂`): `u = a ∈ P(T) ∩ C₁`, `v = c_i ∈ V(C) \ C₁`.
        obtain ⟨i, rfl⟩ := (sp.isTreeInternal_iff_mem_range u).mp hiu
        obtain ⟨ci, rfl⟩ := (H.isTreeLeaf_iff_mem_range v).mp hlv
        obtain ⟨cj, hcj_adj, hcj_in⟩ :=
          H.fanCenter_exists_cycle_neighbor_in_vc sp.isFanCenter_root hvc1
        have hne_c : ci ≠ cj := fun h ↦ hv_not (h ▸ hcj_in)
        obtain ⟨hms_inj, hms_img, hms_mv, hr2⟩ :=
          splitspinemove_C1_to_C2 sp hS (j := sp.rootIdx) (i := i)
            (by rw [sp.val_rootIdx]; omega)
            (Or.inr rfl) hu_in
        obtain ⟨hmc_inj, hmc_img, hmc_mv, hci2⟩ :=
          splitcyclemove_C1_to_C2 H hvc1 hshift hne_c hv_not hcj_in
        exact canDefend_of_split_spine_cycle sp i sp.rootIdx ci cj hu_in hr2 hci2 hcj_in
          hadj (H.graph_adj_of_tree hcj_adj.symm)
          (splitSpineMove12 sp (algo2C1 sp S) sp.rootIdx i) hms_inj hms_img hms_mv
          (splitCycleMove12 H (algo2C1 sp S) ci cj) hmc_inj hmc_img hmc_mv
          (Or.inl ⟨rfl, rfl⟩)
      · -- Case 3 (`C₁ → C₂`): both endpoints on `P(T)`.
        obtain ⟨iu, rfl⟩ := (sp.isTreeInternal_iff_mem_range u).mp hiu
        obtain ⟨iv, rfl⟩ := (sp.isTreeInternal_iff_mem_range v).mp hiv
        have hadj_t : H.tree.Adj (sp.vert iu) (sp.vert iv) := by
          rcases H.graph_adj.mp hadj with ht | hc
          · exact ht
          · exfalso
            rcases cycleAdj_iff.mp hc with ⟨t, ⟨h1, _⟩ | ⟨h1, _⟩⟩
            · exact sp.vert_ne_cycle iu t h1
            · exact sp.vert_ne_cycle iu (t + 1) h1
        rcases (sp.tree_adj_vert_iff iu iv).mp hadj_t with hchild | hpar
        · -- `iv = iu + 1` (`v = a` is child of `u = b`, `v ∉ C₁`): split spine & cycle move.
          obtain ⟨hv_lt, ci, hci_adj, hci_not⟩ := algo2_unocc_cycle_neighbor_C1 sp hv_not
          let ic : Fin sp.len := ⟨iv.val + 1, hv_lt⟩
          have hic_in : sp.vert ic ∈ algo2C1 sp S :=
            (hvc1 (sp.graph_adj_succ iv hv_lt)).resolve_left hv_not
          obtain ⟨cj, hcj_adj, hcj_in⟩ :=
            H.fanCenter_exists_cycle_neighbor_in_vc sp.isFanCenter_root hvc1
          have hne_c : ci ≠ cj := fun h ↦ hci_not (h ▸ hcj_in)
          obtain ⟨hms_inj, hms_img, hms_mv, hr2⟩ :=
            splitspinemove_C1_to_C2 sp hS (j := sp.rootIdx) (i := ic)
              (by rw [sp.val_rootIdx]; dsimp only [ic]; omega)
              (Or.inr rfl) hic_in
          obtain ⟨hmc_inj, hmc_img, hmc_mv, hci2⟩ :=
            splitcyclemove_C1_to_C2 H hvc1 hshift hne_c hci_not hcj_in
          have hms_iu : splitSpineMove12 sp (algo2C1 sp S) sp.rootIdx ic iu = iv := by
            rw [splitSpineMove12_of_mem sp (algo2C1 sp S)
              ⟨by rw [sp.val_rootIdx]; omega, by dsimp [ic]; omega⟩]
            exact Fin.ext hchild
          refine canDefend_of_split_spine_cycle sp ic sp.rootIdx ci cj hic_in hr2 hci2 hcj_in
            (H.graph_adj_of_tree hci_adj) (H.graph_adj_of_tree hcj_adj.symm)
            (splitSpineMove12 sp (algo2C1 sp S) sp.rootIdx ic) hms_inj hms_img hms_mv
            (splitCycleMove12 H (algo2C1 sp S) ci cj) hmc_inj hmc_img hmc_mv
            (Or.inr (Or.inr ⟨iu, rfl, by rw [hms_iu], hu_in,
              fun h ↦ by have := congrArg Fin.val h; dsimp [ic] at this; omega⟩))
        · -- `iu = iv + 1` (`v = b` is parent of `u = a`, `v ∉ C₁`): full spine + full cycle move.
          obtain ⟨hmc_inj, hmc_img⟩ := fullcyclemove_anticlockwise H hshift
          have hms_iu : holeChildExchange sp (algo2C1 sp S) iu = iv := by
            have heq : (⟨iu.val - 1, by omega⟩ : Fin sp.len) = iv := Fin.ext (by dsimp only; omega)
            rw [holeChildExchange_of_pos_notMem sp (algo2C1 sp S) (by omega) (by rwa [heq]), heq]
          exact canDefend_of_full_spine_cycle sp (holeChildExchange sp (algo2C1 sp S))
            hfs1_inj hfs1_img hfs1_mv (anticlockwiseShift Set.univ) hmc_inj hmc_img
            (fun t _ ↦ Or.inr (by rw [anticlockwiseShift_univ]; exact H.graph_adj_cycle_succ t))
            (Or.inl ⟨iu, rfl, by rw [hms_iu], hu_in⟩)
    intro u v hadj hunocc
    rcases hunocc with hu | hv
    · exact (haux v u hadj.symm hu).symm
    · exact haux u v hadj hv
  have hdef2 : ∀ u v, H.graph.Adj u v → (u ∉ algo2C2 sp S ∨ v ∉ algo2C2 sp S) →
      CanDefend H.graph (algo2C2 sp S) (algo2C1 sp S) u v := by
    have haux : ∀ u v, H.graph.Adj u v → v ∉ algo2C2 sp S →
        CanDefend H.graph (algo2C2 sp S) (algo2C1 sp S) u v := by
      intro u v hadj hv_not
      have hu_in : u ∈ algo2C2 sp S := (hvc2 hadj).resolve_right hv_not
      rcases H.isTreeLeaf_or_isTreeInternal u with hlu | hiu <;>
      rcases H.isTreeLeaf_or_isTreeInternal v with hlv | hiv
      · -- Case 1 (`C₂ → C₁`): both endpoints on `C`.
        obtain ⟨tu, rfl⟩ := (H.isTreeLeaf_iff_mem_range u).mp hlu
        obtain ⟨tv, rfl⟩ := (H.isTreeLeaf_iff_mem_range v).mp hlv
        rcases (H.graph_adj_cycle_iff tu (H.cycle tv)).mp hadj with hcn | hpred | hsucc
        · exfalso
          exact not_isTreeInternal_of_isTreeLeaf (H.isTreeLeaf_cycle tv)
            (hcn ▸ H.isTreeInternal_cycleNeighbor tu)
        · have htv : tv = tu - 1 := H.cycle_injective hpred
          subst htv
          obtain ⟨hmc_inj, hmc_img⟩ := fullcyclemove_clockwise H hshift
          exact canDefend_of_full_spine_cycle sp (holeParentExchange sp (algo2C2 sp S))
            hfs2_inj hfs2_img hfs2_mv (clockwiseShift Set.univ) hmc_inj hmc_img
            (fun t _ ↦ Or.inr (by
              rw [clockwiseShift_univ]
              have h := (H.graph_adj_cycle_succ (t - 1)).symm; simpa using h))
            (Or.inr ⟨tu, rfl, by rw [clockwiseShift_univ], hu_in⟩)
        · have htv : tv = tu + 1 := H.cycle_injective hsucc
          subst htv
          obtain ⟨hmc_inj, hmc_img⟩ := fullcyclemove_restrictedAnticlockwise H hvc2 hshift
          refine canDefend_of_full_spine_cycle sp (holeParentExchange sp (algo2C2 sp S))
            hfs2_inj hfs2_img hfs2_mv (restrictedAnticlockwiseShift H (algo2C2 sp S) Set.univ)
            hmc_inj hmc_img (fun t _ ↦ ?_) (Or.inr ⟨tu, rfl, ?_, hu_in⟩)
          · rw [restrictedAnticlockwiseShift_univ]
            by_cases hs : H.cycle (t + 1) ∈ algo2C2 sp S
            · simp [hs]
            · simp only [hs, ↓reduceIte]; exact Or.inr (H.graph_adj_cycle_succ t)
          · rw [restrictedAnticlockwiseShift_univ]; simp [hv_not]
      · -- Case 2b (`C₂ → C₁`): `u = c_j ∈ C₂`, `v = a ∈ P(T) \ C₂`.
        obtain ⟨cj, rfl⟩ := (H.isTreeLeaf_iff_mem_range u).mp hlu
        obtain ⟨i, rfl⟩ := (sp.isTreeInternal_iff_mem_range v).mp hiv
        obtain ⟨j, ci, hji, hj_in, hci_adj, hci_not⟩ :=
          algo2_unocc_cycle_neighbor_C2 sp hS hno3 hv_not
        have hne_c : ci ≠ cj := fun h ↦ hci_not (h ▸ hu_in)
        obtain ⟨hms_inj, hms_img, hms_mv, hi1⟩ :=
          splitspinemove_C2_to_C1 sp hS (j := j) (i := i) (le_of_lt hji)
            (Or.inl ⟨hv_not, hji⟩) hj_in
        obtain ⟨hmc_inj, hmc_img, hmc_mv, hci1⟩ :=
          splitcyclemove_C2_to_C1 H hvc2 hshift hne_c hci_not hu_in
        exact canDefend_of_split_spine_cycle sp j i ci cj hj_in hi1 hci1 hu_in
          (H.graph_adj_of_tree hci_adj) hadj
          (splitSpineMove21 sp (algo2C2 sp S) j i) hms_inj hms_img hms_mv
          (splitCycleMove21 H (algo2C2 sp S) ci cj) hmc_inj hmc_img hmc_mv
          (Or.inr (Or.inl ⟨rfl, rfl⟩))
      · -- Case 2a (`C₂ → C₁`): `u = a ∈ P(T) ∩ C₂`, `v = c_i ∈ V(C) \ C₂`.
        obtain ⟨j, rfl⟩ := (sp.isTreeInternal_iff_mem_range u).mp hiu
        obtain ⟨ci, rfl⟩ := (H.isTreeLeaf_iff_mem_range v).mp hlv
        obtain ⟨cj, hcj_adj, hcj_in⟩ :=
          H.fanCenter_exists_cycle_neighbor_in_vc sp.isFanCenter_far hvc2
        have hne_c : ci ≠ cj := fun h ↦ hv_not (h ▸ hcj_in)
        obtain ⟨hms_inj, hms_img, hms_mv, hf1⟩ :=
          splitspinemove_C2_to_C1 sp hS (j := j) (i := sp.farIdx)
            (by rw [sp.val_farIdx]; omega)
            (Or.inr rfl) hu_in
        obtain ⟨hmc_inj, hmc_img, hmc_mv, hci1⟩ :=
          splitcyclemove_C2_to_C1 H hvc2 hshift hne_c hv_not hcj_in
        exact canDefend_of_split_spine_cycle sp j sp.farIdx ci cj hu_in hf1 hci1 hcj_in
          hadj (H.graph_adj_of_tree hcj_adj.symm)
          (splitSpineMove21 sp (algo2C2 sp S) j sp.farIdx) hms_inj hms_img hms_mv
          (splitCycleMove21 H (algo2C2 sp S) ci cj) hmc_inj hmc_img hmc_mv
          (Or.inl ⟨rfl, rfl⟩)
      · -- Case 3 (`C₂ → C₁`): both endpoints on `P(T)`.
        obtain ⟨iu, rfl⟩ := (sp.isTreeInternal_iff_mem_range u).mp hiu
        obtain ⟨iv, rfl⟩ := (sp.isTreeInternal_iff_mem_range v).mp hiv
        have hadj_t : H.tree.Adj (sp.vert iu) (sp.vert iv) := by
          rcases H.graph_adj.mp hadj with ht | hc
          · exact ht
          · exfalso
            rcases cycleAdj_iff.mp hc with ⟨t, ⟨h1, _⟩ | ⟨h1, _⟩⟩
            · exact sp.vert_ne_cycle iu t h1
            · exact sp.vert_ne_cycle iu (t + 1) h1
        rcases (sp.tree_adj_vert_iff iu iv).mp hadj_t with hchild | hpar
        · -- `iv = iu + 1` (`v = b` is child of `u = a`, `v ∉ C₂`): full spine + full cycle move.
          obtain ⟨hmc_inj, hmc_img⟩ := fullcyclemove_clockwise H hshift
          have hms_iu : holeParentExchange sp (algo2C2 sp S) iu = iv := by
            have heq : (⟨iu.val + 1, by omega⟩ : Fin sp.len) = iv := Fin.ext hchild
            rw [holeParentExchange_of_lt_notMem sp (algo2C2 sp S) (by omega) (by rwa [heq]), heq]
          exact canDefend_of_full_spine_cycle sp (holeParentExchange sp (algo2C2 sp S))
            hfs2_inj hfs2_img hfs2_mv (clockwiseShift Set.univ) hmc_inj hmc_img
            (fun t _ ↦ Or.inr (by
              rw [clockwiseShift_univ]
              have h := (H.graph_adj_cycle_succ (t - 1)).symm; simpa using h))
            (Or.inl ⟨iu, rfl, by rw [hms_iu], hu_in⟩)
        · -- `iu = iv + 1` (`v = a` is parent of `u = b`, `v ∉ C₂`): split spine & cycle move.
          obtain ⟨j, ci, hjv, hj_in, hci_adj, hci_not⟩ :=
            algo2_unocc_cycle_neighbor_C2 sp hS hno3 hv_not
          obtain ⟨cj, hcj_adj, hcj_in⟩ :=
            H.fanCenter_exists_cycle_neighbor_in_vc sp.isFanCenter_far hvc2
          have hne_c : ci ≠ cj := fun h ↦ hci_not (h ▸ hcj_in)
          obtain ⟨hms_inj, hms_img, hms_mv, hf1⟩ :=
            splitspinemove_C2_to_C1 sp hS (j := j) (i := sp.farIdx)
              (by rw [sp.val_farIdx]; omega)
              (Or.inr rfl) hj_in
          obtain ⟨hmc_inj, hmc_img, hmc_mv, hci1⟩ :=
            splitcyclemove_C2_to_C1 H hvc2 hshift hne_c hci_not hcj_in
          have hms_iu : splitSpineMove21 sp (algo2C2 sp S) j sp.farIdx iu = iv := by
            rw [splitSpineMove21_of_mem sp (algo2C2 sp S)
              ⟨by omega, by rw [sp.val_farIdx]; omega⟩]
            exact Fin.ext (by dsimp only; omega)
          refine canDefend_of_split_spine_cycle sp j sp.farIdx ci cj hj_in hf1 hci1 hcj_in
            (H.graph_adj_of_tree hci_adj) (H.graph_adj_of_tree hcj_adj.symm)
            (splitSpineMove21 sp (algo2C2 sp S) j sp.farIdx) hms_inj hms_img hms_mv
            (splitCycleMove21 H (algo2C2 sp S) ci cj) hmc_inj hmc_img hmc_mv
            (Or.inr (Or.inr ⟨iu, rfl, by rw [hms_iu], hu_in,
              fun h ↦ by have := congrArg Fin.val h; omega⟩))
    intro u v hadj hunocc
    rcases hunocc with hu | hv
    · exact (haux v u hadj.symm hu).symm
    · exact haux u v hadj hv
  rw [algo2Class_eq]
  exact isEternalVertexCoverClass_pair hvc1 hvc2 hcard hdef1 hdef2

/-- **Lemma `lem:size_of_c1`** (`main.tex:1741-1760`, for repaired Algorithm 2):
Every vertex of `C₁ \ S` can be mapped to three distinct vertices of `C₁ ∩ S` with pairwise
disjoint triples, yielding `3 * |C₁| ≤ 4 * |S|`. -/
theorem algo2_card_le_four_thirds [Fintype V] {H : HalinGraph V} (sp : CaterpillarSpine H)
    {S : Finset V} (hS : H.graph.IsVertexCover (S : Set V)) :
    let _ := Classical.decPred (· ∈ algo2C1 sp (S : Set V))
    3 * (Finset.univ.filter (· ∈ algo2C1 sp (S : Set V))).card ≤ 4 * S.card := by
  classical
  have hSsub : S ⊆ Finset.univ.filter (· ∈ algo2C1 sp (S : Set V)) := fun v hv ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ v, subset_algo2C1 sp (S : Set V) hv⟩
  let D : Finset V := (Finset.univ.filter (· ∈ algo2C1 sp (S : Set V))) \ S
  have hcard_split : (Finset.univ.filter (· ∈ algo2C1 sp (S : Set V))).card = D.card + S.card := by
    have h := Finset.card_sdiff_add_card_eq_card hSsub
    simpa [D] using h.symm
  -- Reserve two distinct leaves of `r` (both in `S` if `r ∉ S`, else pick any leaf of `r` in `S`).
  obtain ⟨tr1, tr2, htr_ne, htr1_adj, htr2_adj⟩ := sp.exists_two_leaves_of_root
  obtain ⟨tr_vc, htr_vc_adj, htr_vc_in⟩ :=
    H.fanCenter_exists_cycle_neighbor_in_vc sp.isFanCenter_root hS
  let tr_for_f : ZMod H.cycleLen := if sp.root ∈ (S : Set V) then tr_vc else tr2
  have htr_for_f_adj : H.tree.Adj sp.root (H.cycle tr_for_f) := by
    dsimp only [tr_for_f]; split_ifs
    · exact htr_vc_adj
    · exact htr2_adj
  have htr_for_f_in : H.cycle tr_for_f ∈ S := by
    dsimp only [tr_for_f]; split_ifs with hrS
    · exact htr_vc_in
    · exact (hS (H.graph_adj_of_tree htr2_adj)).resolve_left hrS
  -- Construct a triple `M v : Finset V` for each `v ∈ D`.
  have htriple : ∀ v ∈ D, ∃ T : Finset V,
      T ⊆ S ∧ T.card = 3 ∧
      (∀ w ∈ T,
        (v = sp.far → ∃ t : ZMod H.cycleLen, w = H.cycle t ∧
          (H.tree.Adj sp.far (H.cycle t) ∨ t = tr_for_f)) ∧
        (∀ i : Fin sp.len, v = sp.vert i → v ≠ sp.far →
          ∃ hi : i.val + 1 < sp.len,
            w = sp.vert ⟨i.val + 1, hi⟩ ∨
            (∃ t : ZMod H.cycleLen, w = H.cycle t ∧ H.tree.Adj (sp.vert i) (H.cycle t) ∧
              (v = sp.root → t = tr1)) ∨
            (∃ t : ZMod H.cycleLen, w = H.cycle t ∧
              H.tree.Adj (sp.vert ⟨i.val + 1, hi⟩) (H.cycle t)))) := by
    intro v hvD
    have hvC1 : v ∈ algo2C1 sp (S : Set V) :=
      (Finset.mem_filter.mp (Finset.mem_sdiff.mp hvD).1).2
    have hvNotS : v ∉ S := (Finset.mem_sdiff.mp hvD).2
    have hvP1 : v ∈ algo2P1 sp (S : Set V) := by
      rcases (mem_algo2C1_iff sp (S : Set V)).mp hvC1 with hp | ⟨_, hS'⟩
      · exact hp
      · exact absurd hS' hvNotS
    rcases (mem_algo2P1_iff sp (S : Set V)).mp hvP1 with ⟨_, hS'⟩ | hvF | rfl
    · exact absurd hS' hvNotS
    · rcases (mem_algo2F_iff sp (S : Set V)).mp hvF with ⟨i, hi, rfl, _, hne_far, hcase⟩
      let c := sp.vert ⟨i.val + 1, hi⟩
      have hc_in : c ∈ S := (hS (sp.graph_adj_succ i hi)).resolve_left hvNotS
      have hne_c : ∀ t : ZMod H.cycleLen, c ≠ H.cycle t := sp.vert_ne_cycle ⟨i.val + 1, hi⟩
      rcases hcase with ⟨hne_r, t₁, t₂, ht12, ha1, ha2⟩ | ⟨tc, htc_adj, htc_in⟩
      · have h1_in : H.cycle t₁ ∈ S := (hS (H.graph_adj_of_tree ha1)).resolve_left hvNotS
        have h2_in : H.cycle t₂ ∈ S := (hS (H.graph_adj_of_tree ha2)).resolve_left hvNotS
        refine ⟨{c, H.cycle t₁, H.cycle t₂}, ?_, ?_, ?_⟩
        · intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
          rcases hw with rfl | rfl | rfl <;> assumption
        · rw [Finset.card_insert_of_notMem, Finset.card_pair]
          · exact fun h ↦ ht12 (H.cycle_injective h)
          · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
            exact ⟨hne_c t₁, hne_c t₂⟩
        · intro w hw
          refine ⟨fun h ↦ absurd h hne_far, fun j hj _ ↦ ?_⟩
          have hji : j = i := sp.vert_injective hj.symm
          subst hji
          refine ⟨hi, ?_⟩
          simp only [Finset.mem_insert, Finset.mem_singleton] at hw
          rcases hw with rfl | rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr (Or.inl ⟨t₁, rfl, ha1, fun h ↦ absurd h hne_r⟩)
          · exact Or.inr (Or.inl ⟨t₂, rfl, ha2, fun h ↦ absurd h hne_r⟩)
      · by_cases hr : sp.vert i = sp.root
        · have hi0 : i = sp.rootIdx := sp.vert_injective hr
          subst hi0
          have h1_in : H.cycle tr1 ∈ S :=
            (hS (H.graph_adj_of_tree htr1_adj)).resolve_left hvNotS
          have htr1_ne_tc : H.cycle tr1 ≠ H.cycle tc := by
            intro heq
            have huniq := (H.isTreeLeaf_cycle tr1).unique htr1_adj.symm (heq ▸ htc_adj.symm)
            have hidx := congrArg Fin.val (sp.vert_injective huniq)
            dsimp only at hidx; omega
          refine ⟨{c, H.cycle tr1, H.cycle tc}, ?_, ?_, ?_⟩
          · intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
            rcases hw with rfl | rfl | rfl <;> assumption
          · rw [Finset.card_insert_of_notMem, Finset.card_pair htr1_ne_tc]
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
            exact ⟨hne_c tr1, hne_c tc⟩
          · intro w hw
            refine ⟨fun h ↦ absurd h hne_far, fun j hj _ ↦ ?_⟩
            have hji : j = sp.rootIdx := sp.vert_injective hj.symm
            subst hji
            refine ⟨hi, ?_⟩
            simp only [Finset.mem_insert, Finset.mem_singleton] at hw
            rcases hw with rfl | rfl | rfl
            · exact Or.inl rfl
            · exact Or.inr (Or.inl ⟨tr1, rfl, htr1_adj, fun _ ↦ rfl⟩)
            · exact Or.inr (Or.inr ⟨tc, rfl, htc_adj⟩)
        · obtain ⟨t₁, ha1⟩ := sp.exists_leaf_of_vert i
          have h1_in : H.cycle t₁ ∈ S := (hS (H.graph_adj_of_tree ha1)).resolve_left hvNotS
          have ht1_ne_tc : H.cycle t₁ ≠ H.cycle tc := by
            intro heq
            have huniq := (H.isTreeLeaf_cycle t₁).unique ha1.symm (heq ▸ htc_adj.symm)
            have hidx := congrArg Fin.val (sp.vert_injective huniq)
            dsimp only at hidx; omega
          refine ⟨{c, H.cycle t₁, H.cycle tc}, ?_, ?_, ?_⟩
          · intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
            rcases hw with rfl | rfl | rfl <;> assumption
          · rw [Finset.card_insert_of_notMem, Finset.card_pair ht1_ne_tc]
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
            exact ⟨hne_c t₁, hne_c tc⟩
          · intro w hw
            refine ⟨fun h ↦ absurd h hne_far, fun j hj _ ↦ ?_⟩
            have hji : j = i := sp.vert_injective hj.symm
            subst hji
            refine ⟨hi, ?_⟩
            simp only [Finset.mem_insert, Finset.mem_singleton] at hw
            rcases hw with rfl | rfl | rfl
            · exact Or.inl rfl
            · exact Or.inr (Or.inl ⟨t₁, rfl, ha1, fun h ↦ absurd h hr⟩)
            · exact Or.inr (Or.inr ⟨tc, rfl, htc_adj⟩)
    · -- `v = sp.far` (`sp.far ∉ S`): map to two leaves of `f` plus `H.cycle tr_for_f`.
      obtain ⟨tf1, tf2, htf12, haf1, haf2⟩ := sp.exists_two_leaves_of_far
      have hf1_in : H.cycle tf1 ∈ S := (hS (H.graph_adj_of_tree haf1)).resolve_left hvNotS
      have hf2_in : H.cycle tf2 ∈ S := (hS (H.graph_adj_of_tree haf2)).resolve_left hvNotS
      have hne_f_r : ∀ tf : ZMod H.cycleLen, H.tree.Adj sp.far (H.cycle tf) →
          H.cycle tf ≠ H.cycle tr_for_f := fun tf htf heq ↦
        sp.root_ne_far ((H.isTreeLeaf_cycle tf).unique (heq ▸ htr_for_f_adj.symm) htf.symm)
      refine ⟨{H.cycle tf1, H.cycle tf2, H.cycle tr_for_f}, ?_, ?_, ?_⟩
      · intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl | rfl <;> assumption
      · rw [Finset.card_insert_of_notMem, Finset.card_pair (hne_f_r tf2 haf2)]
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨fun h ↦ htf12 (H.cycle_injective h), hne_f_r tf1 haf1⟩
      · intro w hw
        refine ⟨fun _ ↦ ?_, fun _ _ hne ↦ absurd rfl hne⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl | rfl
        · exact ⟨tf1, rfl, Or.inl haf1⟩
        · exact ⟨tf2, rfl, Or.inl haf2⟩
        · exact ⟨tr_for_f, rfl, Or.inr rfl⟩
  let M : V → Finset V := fun v ↦ if hv : v ∈ D then (htriple v hv).choose else ∅
  have hM_sub : ∀ v ∈ D, M v ⊆ S := fun v hv ↦ by
    dsimp only [M]; simp only [hv, ↓reduceDIte]; exact (htriple v hv).choose_spec.1
  have hM_card : ∀ v ∈ D, (M v).card = 3 := fun v hv ↦ by
    dsimp only [M]; simp only [hv, ↓reduceDIte]; exact (htriple v hv).choose_spec.2.1
  have hM_prop : ∀ v ∈ D, ∀ w ∈ M v,
      (v = sp.far → ∃ t : ZMod H.cycleLen, w = H.cycle t ∧
        (H.tree.Adj sp.far (H.cycle t) ∨ t = tr_for_f)) ∧
      (∀ i : Fin sp.len, v = sp.vert i → v ≠ sp.far →
        ∃ hi : i.val + 1 < sp.len,
          w = sp.vert ⟨i.val + 1, hi⟩ ∨
          (∃ t : ZMod H.cycleLen, w = H.cycle t ∧ H.tree.Adj (sp.vert i) (H.cycle t) ∧
            (v = sp.root → t = tr1)) ∨
          (∃ t : ZMod H.cycleLen, w = H.cycle t ∧
            H.tree.Adj (sp.vert ⟨i.val + 1, hi⟩) (H.cycle t))) := fun v hv w hw ↦ by
    dsimp only [M] at hw; simp only [hv, ↓reduceDIte] at hw
    exact (htriple v hv).choose_spec.2.2 w hw
  have hD_int : ∀ v ∈ D, ∃ i : Fin sp.len, v = sp.vert i := fun v hv ↦ by
    have hvC1 := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hv).1).2
    have hvNotS := (Finset.mem_sdiff.mp hv).2
    rcases (mem_algo2C1_iff sp (S : Set V)).mp hvC1 with hp | ⟨_, hS'⟩
    · rcases (mem_algo2P1_iff sp (S : Set V)).mp hp with ⟨hi, _⟩ | hvF | rfl
      · exact (sp.isTreeInternal_iff_mem_range v).mp hi |>.imp fun i hi ↦ hi.symm
      · rcases (mem_algo2F_iff sp (S : Set V)).mp hvF with ⟨i, _, rfl, _⟩
        exact ⟨i, rfl⟩
      · exact ⟨sp.farIdx, rfl⟩
    · exact absurd hS' hvNotS
  have hdisj : Set.PairwiseDisjoint (D : Set V) M := by
    intro u hu v hv huv
    change Disjoint (M u) (M v)
    rw [Finset.disjoint_left]
    intro w hwu hwv
    have huNotS : u ∉ S := (Finset.mem_sdiff.mp hu).2
    have hvNotS : v ∉ S := (Finset.mem_sdiff.mp hv).2
    have hdisj_far : ∀ x ∈ D, x ≠ sp.far → sp.far ∈ D → w ∈ M sp.far → w ∈ M x → False := by
      intro x hx hxne hfarD hwf hwx
      have hfarNotS : sp.far ∉ S := (Finset.mem_sdiff.mp hfarD).2
      have hxNotS : x ∉ S := (Finset.mem_sdiff.mp hx).2
      obtain ⟨t, rfl, hf_or⟩ := (hM_prop sp.far hfarD w hwf).1 rfl
      obtain ⟨ix, rfl⟩ := hD_int x hx
      obtain ⟨hix, hwx_or⟩ := (hM_prop (sp.vert ix) hx (H.cycle t) hwx).2 ix rfl hxne
      rcases hwx_or with hvc | ⟨t', ht', hx_adj, hxr⟩ | ⟨t', ht', hcx_adj⟩
      · exact sp.vert_ne_cycle _ _ hvc.symm
      · have hteq : t' = t := H.cycle_injective ht'.symm
        subst t'
        rcases hf_or with hfar_adj | rfl
        · exact hxne ((H.isTreeLeaf_cycle t).unique hx_adj.symm hfar_adj.symm)
        · have hx_eq_r : sp.vert ix = sp.root :=
            (H.isTreeLeaf_cycle tr_for_f).unique hx_adj.symm htr_for_f_adj.symm
          have htr1_eq := hxr hx_eq_r
          have hr_notS : sp.root ∉ (S : Set V) := hx_eq_r ▸ hxNotS
          dsimp only [tr_for_f] at htr1_eq
          simp only [hr_notS, ↓reduceIte] at htr1_eq
          exact htr_ne htr1_eq.symm
      · have hteq : t' = t := H.cycle_injective ht'.symm
        subst t'
        have hcx_in : sp.vert ⟨ix.val + 1, hix⟩ ∈ S :=
          (hS (sp.graph_adj_succ ix hix)).resolve_left hxNotS
        rcases hf_or with hfar_adj | rfl
        · have hceq : sp.vert ⟨ix.val + 1, hix⟩ = sp.far :=
            (H.isTreeLeaf_cycle t).unique hcx_adj.symm hfar_adj.symm
          exact hfarNotS (hceq ▸ hcx_in)
        · have hceq : sp.vert ⟨ix.val + 1, hix⟩ = sp.root :=
            (H.isTreeLeaf_cycle tr_for_f).unique hcx_adj.symm htr_for_f_adj.symm
          have := congrArg Fin.val (sp.vert_injective hceq)
          dsimp only at this; rw [sp.val_rootIdx] at this; omega
    by_cases huf : u = sp.far
    · subst huf; exact hdisj_far v hv huv.symm hu hwu hwv
    · by_cases hvf : v = sp.far
      · subst hvf; exact hdisj_far u hu huv hv hwv hwu
      · obtain ⟨iu, rfl⟩ := hD_int u hu
        obtain ⟨iv, rfl⟩ := hD_int v hv
        have hiunev : iu.val ≠ iv.val := fun h ↦ huv (congrArg sp.vert (Fin.ext h))
        obtain ⟨hiu, hwu_or⟩ := (hM_prop (sp.vert iu) hu w hwu).2 iu rfl huf
        obtain ⟨hiv, hwv_or⟩ := (hM_prop (sp.vert iv) hv w hwv).2 iv rfl hvf
        have hcu_in : sp.vert ⟨iu.val + 1, hiu⟩ ∈ S :=
          (hS (sp.graph_adj_succ iu hiu)).resolve_left huNotS
        have hcv_in : sp.vert ⟨iv.val + 1, hiv⟩ ∈ S :=
          (hS (sp.graph_adj_succ iv hiv)).resolve_left hvNotS
        rcases hwu_or with rfl | ⟨tu, rfl, hau, _⟩ | ⟨tu, rfl, hcu⟩ <;>
        rcases hwv_or with hvw | ⟨tv, htv, hav, _⟩ | ⟨tv, htv, hcv⟩
        · have h := congrArg Fin.val (sp.vert_injective hvw); dsimp only at h; omega
        · exact sp.vert_ne_cycle _ _ htv
        · exact sp.vert_ne_cycle _ _ htv
        · exact sp.vert_ne_cycle _ _ hvw.symm
        · have heq := H.cycle_injective htv; subst heq
          exact huv ((H.isTreeLeaf_cycle tu).unique hau.symm hav.symm)
        · have heq := H.cycle_injective htv; subst heq
          have h := (H.isTreeLeaf_cycle tu).unique hau.symm hcv.symm
          exact huNotS (h ▸ hcv_in)
        · exact sp.vert_ne_cycle _ _ hvw.symm
        · have heq := H.cycle_injective htv; subst heq
          have h := (H.isTreeLeaf_cycle tu).unique hcu.symm hav.symm
          exact hvNotS (h ▸ hcu_in)
        · have heq := H.cycle_injective htv; subst heq
          have huniq := (H.isTreeLeaf_cycle tu).unique hcu.symm hcv.symm
          have h := congrArg Fin.val (sp.vert_injective huniq)
          dsimp only at h; omega
  have hbi_sub : D.biUnion M ⊆ S := by
    intro w hw
    rcases Finset.mem_biUnion.mp hw with ⟨v, hv, hvw⟩
    exact hM_sub v hv hvw
  have h3D : 3 * D.card ≤ S.card := by
    calc 3 * D.card
        = ∑ _v ∈ D, 3 := by simp [Finset.sum_const, mul_comm]
      _ = ∑ v ∈ D, (M v).card := Finset.sum_congr rfl fun v hv ↦ (hM_card v hv).symm
      _ = (D.biUnion M).card := (Finset.card_biUnion hdisj).symm
      _ ≤ S.card := Finset.card_le_card hbi_sub
  omega

/-- **Theorem `thm:main_caterpillar_bound`** (`main.tex:1765-1767`):
For every caterpillar Halin graph `G`, `evc(G) ≤ (4/3) * mvc(G)`, i.e., `3 * evcNat G ≤ 4 * mvc G`,
achieved by a two-configuration eternal vertex cover class. -/
theorem caterpillarHalin_evc_le_four_thirds_mvc [Finite V] {G : SimpleGraph V}
    (hG : IsCaterpillarHalin G) :
    3 * evcNat G ≤ 4 * mvc G := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  rcases isCaterpillarHalin_iff.mp hG with ⟨H, rfl, hcat⟩
  by_cases hwheel : H.internalFinset.card ≤ 1
  · have h1 : H.internalFinset.card = 1 := le_antisymm hwheel H.one_le_card_internalFinset
    have heq : evcNat H.graph = mvc H.graph := (evcNat_eq_mvc_of_wheel H h1).2
    omega
  · have h2 : 2 ≤ H.internalFinset.card := by omega
    obtain ⟨sp⟩ := exists_caterpillarSpine H hcat h2
    obtain ⟨S, hSvc, hScard, hno3⟩ := H.exists_minVertexCover_no_three_consec
    have hcls := algo2_isEternalVertexCoverClass sp hSvc hno3
    have h34 := algo2_card_le_four_thirds sp hSvc
    dsimp only at h34
    let C1F : Finset V := Finset.univ.filter (· ∈ algo2C1 sp (S : Set V))
    have hC1_coe : (C1F : Set V) = algo2C1 sp (S : Set V) := by ext v; simp [C1F]
    have h34' : 3 * C1F.card ≤ 4 * S.card := by convert h34
    have hC1_encard : (algo2C1 sp (S : Set V)).encard = C1F.card := by
      rw [← hC1_coe, Set.encard_coe_eq_coe_finsetCard]
    have hcard_eq : (algo2C1 sp (S : Set V)).encard = (algo2C2 sp (S : Set V)).encard :=
      (algo2_isVertexCover_and_same_size sp hSvc).2.2
    have hofsize : IsEternalVertexCoverClassOfSize H.graph C1F.card (algo2Class sp (S : Set V)) :=
      isEternalVertexCoverClassOfSize_iff.mpr ⟨hcls, by
        intro C hC
        rcases (mem_algo2Class_iff sp (S : Set V)).mp hC with rfl | rfl
        · exact hC1_encard
        · rw [← hcard_eq, hC1_encard]⟩
    have hevc_le : evcNat H.graph ≤ C1F.card := by
      have h := evc_le_of_class hofsize
      rw [← coe_evcNat] at h
      exact Nat.cast_le.mp h
    omega

/-- Asymptotic corollary of **Theorem `thm:main_caterpillar_bound`**:
`ρ(ℋ_caterpillar) ≤ 4 / 3`. -/
theorem rho_caterpillarHalin_le_four_thirds : rho CaterpillarHalinFamily ≤ 4 / 3 := by
  refine rho_le_of_forall_ratio_le (by norm_num) ?_
  intro q hq _
  induction q using Quotient.ind with
  | _ G =>
    have hcat : IsCaterpillarHalin G.2 := (mem_caterpillarHalinFamily_mk G).mp hq
    rw [UnlabeledGraph.evc_mk, UnlabeledGraph.mvc_mk]
    have h34 : 3 * evcNat G.2 ≤ 4 * mvc G.2 := caterpillarHalin_evc_le_four_thirds_mvc hcat
    rcases isCaterpillarHalin_iff.mp hcat with ⟨H, hHG, _⟩
    have hpos : (0 : ℝ) < (mvc G.2 : ℝ) := by
      rw [← hHG]; have := H.two_le_mvc; positivity
    rw [div_le_iff₀ hpos]
    have hcast : (3 : ℝ) * (evcNat G.2 : ℝ) ≤ (4 : ℝ) * (mvc G.2 : ℝ) := by exact_mod_cast h34
    linarith

/-- Joint-hypothesis non-vacuity witness for the caterpillar Halin eternal vertex cover theorems
using the 7-vertex non-wheel caterpillar Halin graph `counterexHalin` (`mvc = 4`, repaired
Algorithm 2 yields an eternal vertex cover class of size `5`, satisfying `3 * 5 ≤ 4 * 4`). -/
theorem caterpillarHalin_nonvacuity_witness :
    IsCaterpillarHalin counterexHalin.graph ∧
    2 ≤ counterexHalin.internalFinset.card ∧
    mvc counterexHalin.graph = 4 ∧
    IsEternalVertexCoverClass counterexHalin.graph (algo2Class counterexSpine counterexMVC) ∧
    3 * evcNat counterexHalin.graph ≤ 4 * mvc counterexHalin.graph := by
  obtain ⟨hvc, _, hmvc, hno3, _, h2⟩ := counterexMVC_spec
  exact ⟨isCaterpillarHalin_counterex, h2, hmvc,
    algo2_isEternalVertexCoverClass counterexSpine hvc hno3,
    caterpillarHalin_evc_le_four_thirds_mvc isCaterpillarHalin_counterex⟩

end MainCaterpillarTheorem

end Papers.arxiv_2607_23155
