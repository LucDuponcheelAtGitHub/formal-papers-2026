module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wenqian Zhang, "Some lemmas on spectral
   radius of graphs: including an application", arXiv:2601.00621 (v3),
   https://arxiv.org/abs/2601.00621. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Papers.arxiv_2601_00621.Defs

import Papers.arxiv_2601_00621.PlanarBridgeSurgery
import Papers.arxiv_2601_00621.PlanarJoinForest

/-!
# Claim 5 Planar Rerouting and $K_2$-Linear-Forest Cycle Characterization

This module establishes the Claim 5 surgical rerouting lemma (`claim5Graph_isCycleFreePlanar`) and
the Section 4 Observation characterizing when $K_2 \vee \bigcup_{i=1}^t P_{n_i}$ is $C_\ell$-free,
for Section 4 of Wenqian Zhang's *Some lemmas on spectral radius of graphs: including an
application* (`arXiv:2601.00621v3`).

## Main declarations

- `Papers.«arxiv-2601.00621».claim5Graph`,
  `Papers.«arxiv-2601.00621».claim5Graph_adj`,
  `Papers.«arxiv-2601.00621».claim5Graph_isCycleFreePlanar`: surgical graph $G_2$ from Claim 5 of
  Lemma `\label{spanning}` and preservation of `IsCycleFreePlanar ℓ`.
- `Papers.«arxiv-2601.00621».joinK2_disjointPaths_cycleGraph_free_iff`,
  `Papers.«arxiv-2601.00621».joinK2_disjointPaths_cycleGraph_free_iff_sub`: Section 4 Observation
  $(C_\ell)\text{-free}(K_2 \vee \bigcup_{i=1}^t P_{n_i}) \iff n_1 + n_2 + 3 \le \ell$.
- `Papers.«arxiv-2601.00621».cycleGraph_adj_step_succ`,
  `Papers.«arxiv-2601.00621».buildTwoPathCycleCopy`: cyclic adjacency step helper and explicit
  two-path $C_\ell$ copy construction reused in Claim 6.

## Source correspondence

Corresponds to Section 4 of `Lemmas_on_spectral_radius.tex`
(`arXiv:2601.00621v3`):
- Lines 572–575 (`\label{spanning}`): Claim 5 surgical graph $G_2$ is planar and $C_\ell$-free.
- Lines 618–620: Section 4 Observation characterizing $C_\ell$-freeness of
  $K_2 \vee \bigcup_{i=1}^t P_{n_i}$.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2601_00621

open SimpleGraph Finset

/-! ### 1. Claim 5 Surgical Rerouting ($G_2$) -/

section Claim5Surgery

/-- Surgical graph $G_2$ from Claim 5 of Lemma `\label{spanning}`: deleting all edges incident to
vertices outside `{u', u''} ∪ R`, deleting all edges between `u₃ ∈ R` and `R`, and connecting
every vertex outside `{u', u''} ∪ R` to both `u'` and `u''`. -/
def claim5Graph {V : Type*} (G : SimpleGraph V) (u' u'' u₃ : V) : SimpleGraph V where
  Adj a b :=
    let R : Set V := {v : V | G.Adj u' v ∧ G.Adj u'' v}
    let S : Set V := ({u', u''} ∪ R)ᶜ
    a ≠ b ∧
      ((a ∈ S ∧ (b = u' ∨ b = u'')) ∨
        (b ∈ S ∧ (a = u' ∨ a = u'')) ∨
        (a ∉ S ∧ b ∉ S ∧ G.Adj a b ∧ ¬ (a = u₃ ∧ b ∈ R) ∧ ¬ (b = u₃ ∧ a ∈ R)))
  symm := ⟨by
    intro a b h
    refine ⟨h.1.symm, ?_⟩
    rcases h.2 with h1 | h2 | ⟨ha, hb, hadj, h3, h4⟩
    · exact Or.inr (Or.inl h1)
    · exact Or.inl h2
    · exact Or.inr (Or.inr ⟨hb, ha, hadj.symm, h4, h3⟩)⟩
  loopless := ⟨by
    intro _ h
    exact h.1 rfl⟩

/-- Adjacency characterization for `claim5Graph`. -/
@[simp]
theorem claim5Graph_adj {V : Type*} {G : SimpleGraph V} {u' u'' u₃ a b : V} :
    (claim5Graph G u' u'' u₃).Adj a b ↔
      let R : Set V := {v : V | G.Adj u' v ∧ G.Adj u'' v}
      let S : Set V := ({u', u''} ∪ R)ᶜ
      a ≠ b ∧
        ((a ∈ S ∧ (b = u' ∨ b = u'')) ∨
          (b ∈ S ∧ (a = u' ∨ a = u'')) ∨
          (a ∉ S ∧ b ∉ S ∧ G.Adj a b ∧ ¬ (a = u₃ ∧ b ∈ R) ∧ ¬ (b = u₃ ∧ a ∈ R))) := by
  rfl

private lemma cycleGraph_neighbors_not_subset_pair {ℓ : ℕ} (hℓ : 5 ≤ ℓ)
    {i j : Fin ℓ} (hij : i ≠ j) {V : Type*} {f : Fin ℓ → V} (hf : Function.Injective f)
    {u' u'' : V}
    (hi : ∀ k : Fin ℓ, (cycleGraph ℓ).Adj i k → f k = u' ∨ f k = u'')
    (hj : ∀ k : Fin ℓ, (cycleGraph ℓ).Adj j k → f k = u' ∨ f k = u'') : False := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, ℓ = m + 3 := ⟨ℓ - 3, by omega⟩
  have h1v : (1 : Fin (m + 3)).val = 1 := by
    rw [Fin.val_one', Nat.mod_eq_of_lt (by omega)]
  have hne_pm : ∀ x : Fin (m + 3), x - 1 ≠ x + 1 := fun x h ↦ by
    have h2 : (1 + 1 : Fin (m + 3)) = 0 := by
      have hsub := sub_eq_iff_eq_add.mp h
      simpa [add_assoc] using congrArg (· - x) hsub.symm
    have hval := congrArg Fin.val h2
    rw [Fin.val_add, h1v, Nat.mod_eq_of_lt (by omega : 1 + 1 < m + 3), Fin.val_zero] at hval
    omega
  have hipm := hne_pm i
  have himg : ∀ x : Fin (m + 3), (∀ k, (cycleGraph (m + 3)).Adj x k → f k = u' ∨ f k = u'') →
      ({f (x - 1), f (x + 1)} : Set V) = {u', u''} := fun x hx ↦ by
    have h1 := hx (x - 1) (by simp [cycleGraph_adj])
    have h2 := hx (x + 1) (by simp [cycleGraph_adj])
    have hne := hf.ne (hne_pm x)
    ext z; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
    · exact absurd (h1.trans h2.symm) hne
    · rw [h1, h2]
    · rw [h1, h2]; exact or_comm
    · exact absurd (h1.trans h2.symm) hne
  have hpair : ({i - 1, i + 1} : Set (Fin (m + 3))) = {j - 1, j + 1} :=
    hf.image_injective (by simpa using (himg i hi).trans (himg j hj).symm)
  have hm_mem : i - 1 ∈ ({j - 1, j + 1} : Set (Fin (m + 3))) := hpair ▸ Set.mem_insert _ _
  have hp_mem : i + 1 ∈ ({j - 1, j + 1} : Set (Fin (m + 3))) := hpair ▸ Set.mem_insert_of_mem _ rfl
  have h2_eq : ∀ {a b : Fin (m + 3)}, a - 1 = b - 1 → a = b := fun h ↦ by
    simpa using congrArg (· + (1 : Fin (m + 3))) h
  have h4_eq : ∀ {a b : Fin (m + 3)}, a - 1 = b + 1 → a + 1 = b - 1 → False := by
    intro a b h1 h2
    have ha : a = b + (1 + 1) := by
      simpa [add_assoc] using congrArg (· + (1 : Fin (m + 3))) h1
    have hb : a + (1 + 1) = b := by
      simpa [add_assoc] using congrArg (· + (1 : Fin (m + 3))) h2
    have h4 : (1 + 1 + (1 + 1) : Fin (m + 3)) = 0 := by
      have heq : b + ((1 + 1) + (1 + 1) : Fin (m + 3)) = b := by
        rw [← add_assoc, ← ha, hb]
      simpa using congrArg (· - b) heq
    have h2v : (1 + 1 : Fin (m + 3)).val = 2 := by
      rw [Fin.val_add, h1v, Nat.mod_eq_of_lt (by omega)]
    have hval := congrArg Fin.val h4
    rw [Fin.val_add, h2v, Nat.mod_eq_of_lt (by omega : 2 + 2 < m + 3), Fin.val_zero] at hval
    omega
  rcases hm_mem with hm1 | hm2 <;> rcases hp_mem with hp1 | hp2
  · exact hipm (hm1.trans hp1.symm)
  · exact hij (h2_eq hm1)
  · exact h4_eq hm2 hp1
  · exact hipm (hm2.trans hp2.symm)

private lemma claim5Graph_induce_compl_adj {V : Type*} {G : SimpleGraph V} {u' u'' u₃ : V}
    {x y : ↥({u', u''}ᶜ : Set V)} (hadj : ((claim5Graph G u' u'' u₃).induce ({u', u''}ᶜ)).Adj x y) :
    x.1 ∈ ({v : V | G.Adj u' v ∧ G.Adj u'' v} \ {u₃}) ∧
      y.1 ∈ ({v : V | G.Adj u' v ∧ G.Adj u'' v} \ {u₃}) ∧ G.Adj x.1 y.1 := by
  rcases x with ⟨a, ha⟩; rcases y with ⟨b, hb⟩
  simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at ha hb
  rw [induce_adj, claim5Graph_adj] at hadj
  rcases hadj with ⟨_, ⟨_, hb'⟩ | ⟨_, ha'⟩ | ⟨haS, hbS, hGadj, hnu1, hnu2⟩⟩
  · rcases hb' with h | h
    · exact absurd h hb.1
    · exact absurd h hb.2
  · rcases ha' with h | h
    · exact absurd h ha.1
    · exact absurd h ha.2
  · have haR : a ∈ {v : V | G.Adj u' v ∧ G.Adj u'' v} := by
      by_contra hnotR; exact haS (by simp [ha.1, ha.2, hnotR])
    have hbR : b ∈ {v : V | G.Adj u' v ∧ G.Adj u'' v} := by
      by_contra hnotR; exact hbS (by simp [hb.1, hb.2, hnotR])
    exact ⟨⟨haR, fun h ↦ hnu1 ⟨h, hbR⟩⟩, ⟨hbR, fun h ↦ hnu2 ⟨h, haR⟩⟩, hGadj⟩

private lemma claim5Graph_isTopologicallyPlanar {V : Type*} [Finite V] {G : SimpleGraph V}
    {u' u'' u₃ : V} (hu : u' ≠ u'') (hu₃ : G.Adj u' u₃ ∧ G.Adj u'' u₃)
    (hG : G.IsTopologicallyPlanar) :
    (claim5Graph G u' u'' u₃).IsTopologicallyPlanar := by
  classical
  have : Fintype V := Fintype.ofFinite V
  let G₂ := claim5Graph G u' u'' u₃
  let R₀ := {v : V | G.Adj u' v ∧ G.Adj u'' v} \ {u₃}
  have hacyc_R3 := isAcyclic_induce_common_sdiff_singleton hG hu hu₃
  have hdeg_R3 := degree_induce_common_le_two hG hu (fun _ hv ↦ hv.1) (S₀ := R₀)
  refine isTopologicallyPlanar_of_le_joinK2_acyclic G₂ hu ?_ ?_
  · rw [isAcyclic_iff_free_cycleGraph]
    intro m hm ⟨f⟩
    obtain ⟨m', rfl⟩ : ∃ m' : ℕ, m = m' + 3 := ⟨m - 3, by omega⟩
    have hfmem : ∀ i : Fin (m' + 3), (f i).1 ∈ R₀ := fun i ↦
      (claim5Graph_induce_compl_adj (f.toHom.map_adj
        (show (cycleGraph (m' + 3)).Adj i (i + 1) by simp [cycleGraph_adj]))).1
    let g : Copy (cycleGraph (m' + 3)) (G.induce R₀) :=
      { toHom :=
          { toFun := fun i ↦ ⟨(f i).1, hfmem i⟩
            map_rel' := fun hadj ↦ (claim5Graph_induce_compl_adj (f.toHom.map_adj hadj)).2.2 }
        injective' := fun i j hij ↦
          f.injective (Subtype.ext (congrArg (fun z : R₀ ↦ z.1) hij)) }
    exact (isAcyclic_iff_free_cycleGraph.mp hacyc_R3 (m' + 3) hm) ⟨g⟩
  · intro x
    by_cases hx : x.1 ∈ R₀
    · let fMap : ↥((G₂.induce ({u', u''}ᶜ)).neighborFinset x) ↪ R₀ :=
        ⟨fun y ↦ ⟨y.1.1, (claim5Graph_induce_compl_adj
            (((G₂.induce ({u', u''}ᶜ)).mem_neighborFinset x y.1).mp y.2)).2.1⟩,
          fun y₁ y₂ h ↦ Subtype.ext (Subtype.ext (Subtype.mk.inj h))⟩
      have hsub : ((G₂.induce ({u', u''}ᶜ)).neighborFinset x).attach.map fMap ⊆
          (G.induce R₀).neighborFinset ⟨x.1, hx⟩ := by
        intro z hz; rcases Finset.mem_map.mp hz with ⟨⟨y, hy⟩, _, rfl⟩
        exact ((G.induce R₀).mem_neighborFinset ⟨x.1, hx⟩ _).mpr
          (claim5Graph_induce_compl_adj
            (((G₂.induce ({u', u''}ᶜ)).mem_neighborFinset x y).mp hy)).2.2
      have hle := Finset.card_le_card hsub
      rw [Finset.card_map, Finset.card_attach] at hle
      refine hle.trans (le_of_eq_of_le ?_ (hdeg_R3 ⟨x.1, hx⟩))
      congr 1; ext y; rw [SimpleGraph.mem_neighborFinset, SimpleGraph.mem_neighborFinset]
    · have hempty : (G₂.induce ({u', u''}ᶜ)).neighborFinset x = ∅ := by
        ext y; simp only [Finset.notMem_empty, iff_false]; intro hy
        exact hx (claim5Graph_induce_compl_adj (((G₂.induce _).mem_neighborFinset x y).mp hy)).1
      simp [SimpleGraph.degree, hempty]

/-- For `5 ≤ ℓ` and `u₃ ∈ R = N_G(u') ∩ N_G(u'')`, the surgical graph `claim5Graph G u' u'' u₃`
satisfies `IsCycleFreePlanar ℓ` (Claim 5 of Lemma `\label{spanning}`). -/
theorem claim5Graph_isCycleFreePlanar {V : Type*} [Finite V] {G : SimpleGraph V}
    {u' u'' u₃ : V} {ℓ : ℕ} (hℓ : 5 ≤ ℓ) (hu : u' ≠ u'')
    (hu₃ : G.Adj u' u₃ ∧ G.Adj u'' u₃) (hG : IsCycleFreePlanar ℓ G) :
    IsCycleFreePlanar ℓ (claim5Graph G u' u'' u₃) := by
  classical
  obtain ⟨hG_pl, hG_fr⟩ := isCycleFreePlanar_iff.mp hG
  refine isCycleFreePlanar_iff.mpr ⟨claim5Graph_isTopologicallyPlanar hu hu₃ hG_pl, ?_⟩
  rintro ⟨f⟩
  let R : Set V := {v : V | G.Adj u' v ∧ G.Adj u'' v}
  let S : Set V := ({u', u''} ∪ R)ᶜ
  let Su₃ : Set V := S ∪ {u₃}
  have hSu₃_nbhd : ∀ {i k : Fin ℓ}, f i ∈ Su₃ → (cycleGraph ℓ).Adj i k →
      f k = u' ∨ f k = u'' := by
    intro i k hfi hadj
    have hG₂_adj : (claim5Graph G u' u'' u₃).Adj (f i) (f k) := f.toHom.map_adj hadj
    rw [claim5Graph_adj] at hG₂_adj
    rcases hfi with hS | h_u3
    · rcases hG₂_adj.2 with ⟨_, hk⟩ | ⟨_, ha⟩ | ⟨hiS, _⟩
      · exact hk
      · rcases ha with h | h <;> exact absurd hS (by simp [S, h])
      · exact absurd hS hiS
    · have hfi_eq : f i = u₃ := h_u3
      rcases hG₂_adj.2 with ⟨hiS, _⟩ | ⟨_, hk⟩ | ⟨_, hbS, _, hnu1, _⟩
      · exact absurd (Or.inr hu₃) (hfi_eq ▸ hiS)
      · rcases hk with hk | hk
        · exact absurd (hfi_eq.symm.trans hk) hu₃.1.ne.symm
        · exact absurd (hfi_eq.symm.trans hk) hu₃.2.ne.symm
      · by_contra hnot; push Not at hnot
        exact hnu1 ⟨hfi_eq, by by_contra hnotR; exact hbS (by simp [hnot.1, hnot.2, hnotR])⟩
  have hsub_single : (Finset.univ.filter fun i : Fin ℓ ↦ f i ∈ Su₃).card ≤ 1 := by
    by_contra hgt
    have hcard1 : 1 < (Finset.univ.filter fun i : Fin ℓ ↦ f i ∈ Su₃).card := by omega
    obtain ⟨i, hi, j, hj, hij⟩ := Finset.one_lt_card.mp hcard1
    rw [Finset.mem_filter] at hi hj
    exact cycleGraph_neighbors_not_subset_pair hℓ hij f.injective
      (fun k hk ↦ hSu₃_nbhd hi.2 hk) (fun k hk ↦ hSu₃_nbhd hj.2 hk)
  let gFun : Fin ℓ → V := fun i ↦ if f i ∈ Su₃ then u₃ else f i
  have hg_inj : Function.Injective gFun := by
    intro i j hij; dsimp only [gFun] at hij
    by_cases hi : f i ∈ Su₃ <;> by_cases hj : f j ∈ Su₃ <;> split_ifs at hij
    · by_contra hne
      have hsub : ({i, j} : Finset (Fin ℓ)) ⊆ Finset.univ.filter (fun k ↦ f k ∈ Su₃) := by
        intro k hk; simp only [Finset.mem_insert, Finset.mem_singleton] at hk
        rcases hk with rfl | rfl <;> simp [hi, hj]
      have h2 := (Finset.card_pair hne).symm.trans_le (Finset.card_le_card hsub); omega
    · exact absurd (Or.inr hij.symm) hj
    · exact absurd (Or.inr hij) hi
    · exact f.injective hij
  have hg_adj : ∀ {i j : Fin ℓ}, (cycleGraph ℓ).Adj i j → G.Adj (gFun i) (gFun j) := by
    intro i j hadj; dsimp only [gFun]
    by_cases hi : f i ∈ Su₃ <;> by_cases hj : f j ∈ Su₃ <;> split_ifs
    · exact absurd (hg_inj (by dsimp only [gFun]; split_ifs; rfl)) hadj.ne
    · rcases hSu₃_nbhd hi hadj with h1 | h2
      · rw [h1]; exact hu₃.1.symm
      · rw [h2]; exact hu₃.2.symm
    · rcases hSu₃_nbhd hj hadj.symm with h1 | h2
      · rw [h1]; exact hu₃.1
      · rw [h2]; exact hu₃.2
    · have hG₂_adj := f.toHom.map_adj hadj; rw [claim5Graph_adj] at hG₂_adj
      rcases hG₂_adj.2 with ⟨hiS, _⟩ | ⟨hjS, _⟩ | ⟨_, _, hGadj, _, _⟩
      · exact absurd (Or.inl hiS) hi
      · exact absurd (Or.inl hjS) hj
      · exact hGadj
  exact hG_fr ⟨{ toHom := { toFun := gFun, map_rel' := hg_adj }, injective' := hg_inj }⟩

end Claim5Surgery

/-! ### 2. Section 4 Observation: $C_\ell$-Freeness of $K_2 \vee \bigcup_{i=1}^t P_{n_i}$ -/

section CycleObservation

/-- Step characterization for adjacency in `cycleGraph ℓ` (`3 ≤ ℓ`). -/
theorem cycleGraph_adj_step_succ {ℓ : ℕ} (hℓ : 3 ≤ ℓ) {x y : Fin ℓ}
    (hadj : (cycleGraph ℓ).Adj x y) :
    (y.val = x.val + 1 ∨ (x.val = ℓ - 1 ∧ y.val = 0)) ∨
      (x.val = y.val + 1 ∨ (y.val = ℓ - 1 ∧ x.val = 0)) := by
  have hx := x.isLt; have hy := y.isLt
  have hsub : ∀ {a b : Fin ℓ}, (a - b).val = 1 →
      a.val = b.val + 1 ∨ (b.val = ℓ - 1 ∧ a.val = 0) := fun {a b} hab ↦ by
    rcases lt_or_ge a b with hlt | hle
    · rw [Fin.coe_sub_iff_lt.mpr hlt] at hab
      right; have := a.isLt; have := b.isLt; omega
    · rw [Fin.sub_val_of_le hle] at hab
      left; omega
  rcases cycleGraph_adj'.mp hadj with h1 | h2
  · exact Or.inr (hsub h1)
  · exact Or.inl (hsub h2)

private def twoPathCycleFun {t ℓ : ℕ} {n : Fin t → ℕ} (i₀ i₁ : Fin t) (a b : ℕ)
    (ha : a ≤ n i₀) (hb : b ≤ n i₁) (hℓ_eq : a + b + 2 = ℓ) (r : ℕ) :
    Fin 2 ⊕ (Σ i : Fin t, Fin (n i)) :=
  if hr0 : r = 0 then Sum.inl 0
  else if hr1 : r ≤ a then Sum.inr ⟨i₀, ⟨r - 1, by have := hr0; omega⟩⟩
  else if hr2 : r = a + 1 then Sum.inl 1
  else if hr3 : r < ℓ then Sum.inr ⟨i₁, ⟨r - (a + 2), by have := hr1; have := hr2; omega⟩⟩
  else Sum.inl 0

private lemma twoPathCycleFun_zero {t ℓ : ℕ} {n : Fin t → ℕ} {i₀ i₁ : Fin t} {a b : ℕ}
    {ha : a ≤ n i₀} {hb : b ≤ n i₁} {hℓ_eq : a + b + 2 = ℓ} :
    twoPathCycleFun i₀ i₁ a b ha hb hℓ_eq 0 = Sum.inl 0 := by
  simp [twoPathCycleFun]

private lemma twoPathCycleFun_first {t ℓ : ℕ} {n : Fin t → ℕ} {i₀ i₁ : Fin t} {a b : ℕ}
    {ha : a ≤ n i₀} {hb : b ≤ n i₁} {hℓ_eq : a + b + 2 = ℓ}
    {r : ℕ} (hr1 : 1 ≤ r) (hra : r ≤ a) :
    twoPathCycleFun i₀ i₁ a b ha hb hℓ_eq r = Sum.inr ⟨i₀, ⟨r - 1, by omega⟩⟩ := by
  dsimp [twoPathCycleFun]; split_ifs <;> first | omega | rfl

private lemma twoPathCycleFun_mid {t ℓ : ℕ} {n : Fin t → ℕ} {i₀ i₁ : Fin t} {a b : ℕ}
    {ha : a ≤ n i₀} {hb : b ≤ n i₁} {hℓ_eq : a + b + 2 = ℓ} :
    twoPathCycleFun i₀ i₁ a b ha hb hℓ_eq (a + 1) = Sum.inl 1 := by
  dsimp [twoPathCycleFun]; split_ifs <;> first | omega | rfl

private lemma twoPathCycleFun_second {t ℓ : ℕ} {n : Fin t → ℕ} {i₀ i₁ : Fin t} {a b : ℕ}
    {ha : a ≤ n i₀} {hb : b ≤ n i₁} {hℓ_eq : a + b + 2 = ℓ}
    {r : ℕ} (hra2 : a + 2 ≤ r) (hrl : r < ℓ) :
    twoPathCycleFun i₀ i₁ a b ha hb hℓ_eq r = Sum.inr ⟨i₁, ⟨r - (a + 2), by omega⟩⟩ := by
  dsimp [twoPathCycleFun]; split_ifs <;> first | omega | rfl

private lemma twoPathCycleFun_cases {t ℓ : ℕ} {n : Fin t → ℕ} {i₀ i₁ : Fin t} {a b : ℕ}
    {ha : a ≤ n i₀} {hb : b ≤ n i₁} {hℓ_eq : a + b + 2 = ℓ} {r : ℕ} (hr : r < ℓ) :
    (r = 0 ∧ twoPathCycleFun i₀ i₁ a b ha hb hℓ_eq r = Sum.inl 0) ∨
    (∃ (hr1 : 1 ≤ r) (hra : r ≤ a),
      twoPathCycleFun i₀ i₁ a b ha hb hℓ_eq r = Sum.inr ⟨i₀, ⟨r - 1, by omega⟩⟩) ∨
    (r = a + 1 ∧ twoPathCycleFun i₀ i₁ a b ha hb hℓ_eq r = Sum.inl 1) ∨
    (∃ (hra2 : a + 2 ≤ r), r < ℓ ∧
      twoPathCycleFun i₀ i₁ a b ha hb hℓ_eq r = Sum.inr ⟨i₁, ⟨r - (a + 2), by omega⟩⟩) := by
  by_cases h0 : r = 0
  · exact Or.inl ⟨h0, h0 ▸ twoPathCycleFun_zero⟩
  · by_cases h1 : r ≤ a
    · exact Or.inr (Or.inl ⟨by omega, h1, twoPathCycleFun_first (by omega) h1⟩)
    · by_cases h2 : r = a + 1
      · exact Or.inr (Or.inr (Or.inl ⟨h2, h2 ▸ twoPathCycleFun_mid⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨by omega, hr, twoPathCycleFun_second (by omega) hr⟩))

private lemma twoPathCycleFun_inj {t ℓ : ℕ} {n : Fin t → ℕ} {i₀ i₁ : Fin t} (hi : i₀ ≠ i₁)
    {a b : ℕ} {ha : a ≤ n i₀} {hb : b ≤ n i₁} {hℓ_eq : a + b + 2 = ℓ}
    {x y : Fin ℓ}
    (hxy : twoPathCycleFun i₀ i₁ a b ha hb hℓ_eq x.val =
      twoPathCycleFun i₀ i₁ a b ha hb hℓ_eq y.val) : x = y := by
  rcases twoPathCycleFun_cases x.isLt with
    ⟨hx0, hfx⟩ | ⟨_, hxa, hfx⟩ | ⟨hx1, hfx⟩ | ⟨hxa2, hxl, hfx⟩ <;>
  rcases twoPathCycleFun_cases y.isLt with
    ⟨hy0, hfy⟩ | ⟨_, hya, hfy⟩ | ⟨hy1, hfy⟩ | ⟨hya2, hyl, hfy⟩ <;>
  rw [hfx, hfy] at hxy
  all_goals try cases hxy
  · exact Fin.ext (hx0.trans hy0.symm)
  · have := Fin.mk.inj (eq_of_heq (Sigma.mk.inj_iff.mp (Sum.inr.inj hxy)).2)
    exact Fin.ext (by omega)
  · exact absurd (Sigma.mk.inj_iff.mp (Sum.inr.inj hxy)).1 hi
  · exact Fin.ext (hx1.trans hy1.symm)
  · exact absurd (Sigma.mk.inj_iff.mp (Sum.inr.inj hxy)).1.symm hi
  · have := Fin.mk.inj (eq_of_heq (Sigma.mk.inj_iff.mp (Sum.inr.inj hxy)).2)
    exact Fin.ext (by omega)

private lemma twoPathCycleFun_step {t ℓ : ℕ} {n : Fin t → ℕ} {i₀ i₁ : Fin t}
    {a b : ℕ} (ha1 : 1 ≤ a) {ha : a ≤ n i₀} (hb1 : 1 ≤ b) {hb : b ≤ n i₁}
    {hℓ_eq : a + b + 2 = ℓ} {r : ℕ} (hr : r + 1 < ℓ) :
    (joinK2 (disjointPaths n)).Adj
      (twoPathCycleFun i₀ i₁ a b ha hb hℓ_eq r)
      (twoPathCycleFun i₀ i₁ a b ha hb hℓ_eq (r + 1)) := by
  by_cases hr0 : r = 0
  · rw [hr0, twoPathCycleFun_zero, twoPathCycleFun_first le_rfl ha1]
    exact joinK2_adj_inl_inr _ _ _
  · by_cases hra : r < a
    · rw [twoPathCycleFun_first (by omega) hra.le,
        twoPathCycleFun_first (by omega) hra, joinK2_adj_inr, disjointPaths_adj_mk_same,
        pathGraph_adj]
      dsimp only; omega
    · by_cases hra_eq : r = a
      · rw [hra_eq, twoPathCycleFun_first ha1 le_rfl, twoPathCycleFun_mid]
        exact joinK2_adj_inr_inl _ _ _
      · by_cases hra1 : r = a + 1
        · rw [hra1, twoPathCycleFun_mid, twoPathCycleFun_second le_rfl (by omega)]
          exact joinK2_adj_inl_inr _ _ _
        · rw [twoPathCycleFun_second (by omega) (by omega),
            twoPathCycleFun_second (by omega) hr, joinK2_adj_inr, disjointPaths_adj_mk_same,
            pathGraph_adj]
          dsimp only; omega

private lemma twoPathCycleFun_wrap {t ℓ : ℕ} {n : Fin t → ℕ} {i₀ i₁ : Fin t}
    {a b : ℕ} {ha : a ≤ n i₀} (hb1 : 1 ≤ b) {hb : b ≤ n i₁} {hℓ_eq : a + b + 2 = ℓ} :
    (joinK2 (disjointPaths n)).Adj
      (twoPathCycleFun i₀ i₁ a b ha hb hℓ_eq (ℓ - 1))
      (twoPathCycleFun i₀ i₁ a b ha hb hℓ_eq 0) := by
  rw [twoPathCycleFun_zero, twoPathCycleFun_second (by omega) (by omega)]
  exact joinK2_adj_inr_inl _ _ _

/-- Explicit embedding of `cycleGraph ℓ` into `joinK2 (disjointPaths n)` routing `a` vertices along
path `i₀` and `b` vertices along path `i₁` (`a + b + 2 = ℓ`). -/
def buildTwoPathCycleCopy {t ℓ : ℕ} {n : Fin t → ℕ}
    (i₀ i₁ : Fin t) (hi : i₀ ≠ i₁) (a b : ℕ) (ha1 : 1 ≤ a) (ha : a ≤ n i₀)
    (hb1 : 1 ≤ b) (hb : b ≤ n i₁) (hℓ_eq : a + b + 2 = ℓ) :
    Copy (cycleGraph ℓ) (joinK2 (disjointPaths n)) where
  toHom :=
    { toFun := fun x ↦ twoPathCycleFun i₀ i₁ a b ha hb hℓ_eq x.val
      map_rel' := fun {x y} hadj ↦ by
        rcases cycleGraph_adj_step_succ (by omega : 3 ≤ ℓ) hadj with
          (hy | ⟨hx, hy⟩) | (hx | ⟨hy, hx⟩)
        · rw [hy]; exact twoPathCycleFun_step ha1 hb1 (by omega)
        · rw [hx, hy]; exact twoPathCycleFun_wrap hb1
        · rw [hx]; exact (twoPathCycleFun_step ha1 hb1 (by omega)).symm
        · rw [hy, hx]; exact (twoPathCycleFun_wrap hb1).symm }
  injective' := fun _ _ h ↦
    twoPathCycleFun_inj hi (b := b) (ha := ha) (hb := hb) (hℓ_eq := hℓ_eq) h

/-- No edge of `cycleGraph ℓ` is mapped by `buildTwoPathCycleCopy` onto `s(Sum.inl 0, Sum.inl 1)`
since the two dominating vertices are separated by `a ≥ 1` path steps on one side and `b ≥ 1`
path steps on the other. -/
theorem buildTwoPathCycleCopy_ne_top_edge {t ℓ : ℕ} {n : Fin t → ℕ}
    {i₀ i₁ : Fin t} (hi : i₀ ≠ i₁) {a b : ℕ} (ha1 : 1 ≤ a) (ha : a ≤ n i₀)
    (hb1 : 1 ≤ b) (hb : b ≤ n i₁) (hℓ_eq : a + b + 2 = ℓ) {x y : Fin ℓ}
    (hadj : (cycleGraph ℓ).Adj x y) :
    s(buildTwoPathCycleCopy i₀ i₁ hi a b ha1 ha hb1 hb hℓ_eq x,
      buildTwoPathCycleCopy i₀ i₁ hi a b ha1 ha hb1 hb hℓ_eq y) ≠ s(Sum.inl 0, Sum.inl 1) := by
  have hval : ∀ z : Fin ℓ,
      buildTwoPathCycleCopy i₀ i₁ hi a b ha1 ha hb1 hb hℓ_eq z =
        twoPathCycleFun i₀ i₁ a b ha hb hℓ_eq z.val := fun _ ↦ by
    dsimp only [buildTwoPathCycleCopy]; rfl
  have h0 : ∀ z : Fin ℓ,
      buildTwoPathCycleCopy i₀ i₁ hi a b ha1 ha hb1 hb hℓ_eq z = Sum.inl 0 → z.val = 0 := by
    intro z hz; rw [hval] at hz
    rcases twoPathCycleFun_cases z.isLt with
      ⟨hz0, _⟩ | ⟨_, _, hfx⟩ | ⟨_, hfx⟩ | ⟨_, _, hfx⟩
    · exact hz0
    all_goals rw [hfx] at hz; cases hz
  have h1 : ∀ z : Fin ℓ,
      buildTwoPathCycleCopy i₀ i₁ hi a b ha1 ha hb1 hb hℓ_eq z = Sum.inl 1 → z.val = a + 1 := by
    intro z hz; rw [hval] at hz
    rcases twoPathCycleFun_cases z.isLt with
      ⟨_, hfx⟩ | ⟨_, _, hfx⟩ | ⟨hz1, _⟩ | ⟨_, _, hfx⟩
    · rw [hfx] at hz; cases hz
    · rw [hfx] at hz; cases hz
    · exact hz1
    · rw [hfx] at hz; cases hz
  have hnot_adj : ∀ {u v : Fin ℓ}, u.val = 0 → v.val = a + 1 → ¬ (cycleGraph ℓ).Adj u v :=
    fun {u v} hu0 hva1 huv ↦ by
      rcases cycleGraph_adj_step_succ (by omega : 3 ≤ ℓ) huv with
        (h | ⟨h1', h2'⟩) | (h | ⟨h1', h2'⟩) <;> omega
  intro hbad
  rcases Sym2.eq_iff.mp hbad with ⟨hx0, hy1⟩ | ⟨hx1, hy0⟩
  · exact hnot_adj (h0 x hx0) (h1 y hy1) hadj
  · exact hnot_adj (h0 y hy0) (h1 x hx1) hadj.symm

/-- **Section 4 Observation** (`Lemmas_on_spectral_radius.tex`, lines 618–620): for `t ≥ 2`, an
antitone positive tuple `n : Fin t → ℕ`, and `ℓ ≥ 3`, the complete join
`joinK2 (disjointPaths n)` is $C_\ell$-free if and only if `n 0 + n 1 + 3 ≤ ℓ`. -/
theorem joinK2_disjointPaths_cycleGraph_free_iff {t ℓ : ℕ} (ht : 2 ≤ t) {n : Fin t → ℕ}
    (hanti : Antitone n) (hpos : ∀ i : Fin t, 1 ≤ n i) (hℓ : 3 ≤ ℓ) :
    (cycleGraph ℓ).Free (joinK2 (disjointPaths n)) ↔
      n ⟨0, by omega⟩ + n ⟨1, by omega⟩ + 3 ≤ ℓ := by
  classical
  have : NeZero t := ⟨by omega⟩
  let i₀ : Fin t := ⟨0, by omega⟩
  let i₁ : Fin t := ⟨1, by omega⟩
  have hi01 : i₀ ≠ i₁ := by simp [i₀, i₁]
  have hn0 : n i₀ = n ⟨0, by omega⟩ := rfl
  have hn1 : n i₁ = n ⟨1, by omega⟩ := rfl
  constructor
  · intro hfree; by_contra hgt
    rw [← hn0, ← hn1] at hgt
    by_cases hℓ3 : ℓ = 3
    · subst hℓ3
      refine hfree ⟨{
        toHom :=
          { toFun := ![Sum.inl 0, Sum.inl 1, Sum.inr ⟨i₀, ⟨0, hpos i₀⟩⟩]
            map_rel' := fun {a b} hab ↦ by
              fin_cases a <;> fin_cases b
              all_goals first | exact absurd rfl hab.ne | simp },
        injective' := fun a b hab ↦ by fin_cases a <;> fin_cases b <;> simp at hab ⊢ }⟩
    · let a := min (n i₀) (ℓ - 3); let b := ℓ - 2 - a
      have ha1 : 1 ≤ a := by have := hpos i₀; omega
      have hb1 : 1 ≤ b := by omega
      have hb_le : b ≤ n i₁ := by
        rcases min_choice (n i₀) (ℓ - 3) with ha_eq | ha_eq <;> have := hpos i₁ <;> omega
      exact hfree ⟨buildTwoPathCycleCopy i₀ i₁ hi01 a b ha1 (Nat.min_le_left _ _)
        hb1 hb_le (by omega)⟩
  · intro hbound ⟨f⟩
    rw [← hn0, ← hn1] at hbound
    let LeftSet : Finset (Fin ℓ) := Finset.univ.filter fun x ↦ ∃ a : Fin 2, f x = Sum.inl a
    let CompSet : Fin t → Finset (Fin ℓ) := fun i ↦
      Finset.univ.filter fun x ↦ ∃ k : Fin (n i), f x = Sum.inr ⟨i, k⟩
    have hLeft_le : LeftSet.card ≤ 2 := by
      let φ : LeftSet → Fin 2 := fun x ↦ Classical.choose (Finset.mem_filter.mp x.2).2
      have hφ_inj : Function.Injective φ := fun x₁ x₂ h ↦ by
        have h1 := Classical.choose_spec (Finset.mem_filter.mp x₁.2).2
        have h2 := Classical.choose_spec (Finset.mem_filter.mp x₂.2).2
        have heq : φ x₁ = φ x₂ := h
        dsimp only [φ] at heq
        exact Subtype.ext (f.injective (h1.trans (by rw [heq]; exact h2.symm)))
      simpa using Fintype.card_le_of_injective φ hφ_inj
    have hComp_le : ∀ i : Fin t, (CompSet i).card ≤ n i := fun i ↦ by
      let φ : CompSet i → Fin (n i) := fun x ↦ Classical.choose (Finset.mem_filter.mp x.2).2
      have hφ_inj : Function.Injective φ := fun x₁ x₂ h ↦ by
        have h1 := Classical.choose_spec (Finset.mem_filter.mp x₁.2).2
        have h2 := Classical.choose_spec (Finset.mem_filter.mp x₂.2).2
        have heq : φ x₁ = φ x₂ := h
        dsimp only [φ] at heq
        exact Subtype.ext (f.injective (h1.trans (by rw [heq]; exact h2.symm)))
      simpa using Fintype.card_le_of_injective φ hφ_inj
    let Active : Finset (Fin t) := Finset.univ.filter fun i ↦ (CompSet i).Nonempty
    obtain ⟨m, rfl⟩ : ∃ m : ℕ, ℓ = m + 3 := ⟨ℓ - 3, by omega⟩
    have hComp_disj : ∀ {i j : Fin t}, i ≠ j → Disjoint (CompSet i) (CompSet j) := by
      intro i j hij; refine Finset.disjoint_left.mpr fun x hxi hxj ↦ ?_
      rcases (Finset.mem_filter.mp hxi).2 with ⟨_, hfi⟩
      rcases (Finset.mem_filter.mp hxj).2 with ⟨_, hfj⟩
      exact hij (Sigma.mk.inj_iff.mp (Sum.inr.inj (hfi.symm.trans hfj))).1
    have hnot_univ : ∀ i : Fin t, CompSet i ≠ Finset.univ := fun i huniv ↦ by
      have hcard := hComp_le i; rw [huniv, Finset.card_univ, Fintype.card_fin] at hcard
      have hni : n i ≤ n i₀ := hanti (Fin.zero_le i)
      have hn1_pos : 1 ≤ n i₁ := hpos i₁
      omega
    have hexit : ∀ i ∈ Active, ∃ u ∈ LeftSet, u - 1 ∈ CompSet i := by
      intro i hi
      obtain ⟨x₀, hx₀⟩ := (Finset.mem_filter.mp hi).2
      obtain ⟨y₀, hy₀⟩ : ∃ y : Fin (m + 3), y ∉ CompSet i := by
        by_contra hall; push Not at hall; exact hnot_univ i (Finset.eq_univ_iff_forall.mpr hall)
      by_contra hno
      push Not at hno
      have hnext : ∀ w ∈ CompSet i, w + 1 ∈ CompSet i := fun w hw ↦ by
        have hadj_j := f.toHom.map_adj
          (show (cycleGraph (m + 3)).Adj w (w + 1) by simp [cycleGraph_adj])
        rcases (Finset.mem_filter.mp hw).2 with ⟨_, hfw⟩
        change (joinK2 (disjointPaths n)).Adj (f w) (f (w + 1)) at hadj_j
        rw [hfw] at hadj_j
        rcases hfw1 : f (w + 1) with a | ⟨j, ky⟩
        · exact absurd (by simpa using hw)
            (hno (w + 1) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, a, hfw1⟩))
        · rw [hfw1, joinK2_adj_inr, disjointPaths_adj] at hadj_j
          obtain ⟨hij_eq, _⟩ := hadj_j; dsimp only at hij_eq; subst hij_eq
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ky, hfw1⟩
      have h1v : (1 : Fin (m + 3)).val = 1 := by
        rw [Fin.val_one', Nat.mod_eq_of_lt (by omega)]
      have hreach : ∀ k : ℕ, (hk : k < m + 3) → x₀ + ⟨k, hk⟩ ∈ CompSet i := fun k ↦ by
        induction k with
        | zero => intro _; convert hx₀ using 1; exact Fin.ext (by simp)
        | succ k ih =>
          intro hk
          have hstep : x₀ + ⟨k + 1, hk⟩ = (x₀ + ⟨k, by omega⟩) + 1 := by
            rw [add_assoc]; congr 1
            exact Fin.ext (by rw [Fin.val_add, h1v, Nat.mod_eq_of_lt hk])
          rw [hstep]
          exact hnext _ (ih (by omega))
      have hfinal : x₀ + (y₀ - x₀) ∈ CompSet i := hreach (y₀ - x₀).val (y₀ - x₀).isLt
      rw [add_sub_cancel] at hfinal
      exact hy₀ hfinal
    have hActive_le : Active.card ≤ 2 := by
      choose uExit huLeft huPrev using fun (i : Active) ↦ hexit i.1 i.2
      have hinj : Function.Injective uExit := fun a b hab ↦ by
        by_contra hne
        exact Finset.disjoint_left.mp (hComp_disj (Subtype.coe_ne_coe.mpr hne))
          (huPrev a) (hab ▸ huPrev b)
      have hle := Finset.card_le_card (show Active.attach.map ⟨uExit, hinj⟩ ⊆ LeftSet from
        fun z hz ↦ by rcases Finset.mem_map.mp hz with ⟨a, _, rfl⟩; exact huLeft a)
      rw [Finset.card_map, Finset.card_attach] at hle
      exact hle.trans hLeft_le
    have hpart : m + 3 ≤ LeftSet.card + ∑ i ∈ Active, (CompSet i).card := by
      have huniv : (Finset.univ : Finset (Fin (m + 3))) ⊆ LeftSet ∪ Active.biUnion CompSet := by
        intro x _; rw [Finset.mem_union, Finset.mem_biUnion]
        rcases hfx : f x with a | ⟨i, k⟩
        · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, a, hfx⟩)
        · have hxC : x ∈ CompSet i := Finset.mem_filter.mpr ⟨Finset.mem_univ _, k, hfx⟩
          exact Or.inr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨x, hxC⟩⟩, hxC⟩
      have hle1 := Finset.card_le_card huniv
      rw [Finset.card_univ, Fintype.card_fin] at hle1
      exact hle1.trans
        ((Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_biUnion_le _))
    have hsum_active : ∑ i ∈ Active, (CompSet i).card ≤ n i₀ + n i₁ := by
      rcases (by omega : Active.card = 0 ∨ Active.card = 1 ∨ Active.card = 2) with h0 | h1 | h2
      · rw [Finset.card_eq_zero.mp h0]; simp
      · obtain ⟨a, ha⟩ := Finset.card_eq_one.mp h1
        rw [ha, Finset.sum_singleton]
        exact (hComp_le a).trans ((hanti (Fin.zero_le a)).trans (Nat.le_add_right _ _))
      · obtain ⟨a, b, hab, hab_eq⟩ := Finset.card_eq_two.mp h2
        rw [hab_eq, Finset.sum_pair hab]
        have hi₁_lt : ∀ {u v : Fin t}, u < v → i₁ ≤ v := fun {u v} huv ↦
          Fin.le_iff_val_le_val.mpr (Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (Nat.zero_le _) huv))
        rcases lt_trichotomy a b with hlt | rfl | hgt
        · exact Nat.add_le_add ((hComp_le a).trans (hanti (Fin.zero_le a)))
            ((hComp_le b).trans (hanti (hi₁_lt hlt)))
        · exact absurd rfl hab
        · rw [add_comm (n i₀) (n i₁)]
          exact Nat.add_le_add ((hComp_le a).trans (hanti (hi₁_lt hgt)))
            ((hComp_le b).trans (hanti (Fin.zero_le b)))
    omega

/-- Subtracted-bound form `n 0 + n 1 ≤ ℓ - 3` of `joinK2_disjointPaths_cycleGraph_free_iff`. -/
theorem joinK2_disjointPaths_cycleGraph_free_iff_sub {t ℓ : ℕ} (ht : 2 ≤ t) {n : Fin t → ℕ}
    (hanti : Antitone n) (hpos : ∀ i : Fin t, 1 ≤ n i) (hℓ : 3 ≤ ℓ) :
    (cycleGraph ℓ).Free (joinK2 (disjointPaths n)) ↔
      n ⟨0, by omega⟩ + n ⟨1, by omega⟩ ≤ ℓ - 3 := by
  rw [joinK2_disjointPaths_cycleGraph_free_iff ht hanti hpos hℓ]; omega

end CycleObservation

end Papers.arxiv_2601_00621
