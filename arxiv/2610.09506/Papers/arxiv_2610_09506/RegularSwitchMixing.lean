module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sawyer Jack Robertson, "Mixing Times of
   Switch Chains via High-Dimensional Expansion", arXiv:2610.09506 (v1),
   https://arxiv.org/abs/2610.09506v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_09506.ClassicalSwitchMixing

/-!
# Hakimi–Havel Irreducibility, the Cooper–Dyer–Greenhill Conjecture, and Non-Vacuity Witnesses

This module proves unconditional two-switch connectivity and irreducibility of
`classicalSwitchChain d` for all graphical degree sequences with at least two realizations via the
Hakimi–Havel algorithm, establishes the Cooper–Dyer–Greenhill $O_d(n \log n)$ mixing conjecture
for all $d$-regular graphs ($d \ge 3$) across all vertex counts $n$, and constructs explicit
infinite families of $1$-regular and $3$-regular graphs jointly instantiating the hypotheses of the
main theorems of `v4.tex` (`arXiv:2610.09506v1`).

## Main declarations

- `Papers.arxiv_2610_09506.SwitchReachable`,
  `Papers.arxiv_2610_09506.switchReachable_of_isRealizationEdgeSet`,
  `Papers.arxiv_2610_09506.isIrreducible_classicalSwitchChain`.
- `Papers.arxiv_2610_09506.cooper_dyer_greenhill`.
- `Papers.arxiv_2610_09506.joint_nonvacuity_switch_chains`,
  `Papers.arxiv_2610_09506.cubic_nonvacuity_switch_chains`.

## Source correspondence

- `v4.tex` (`arXiv:2610.09506v1`):
  - Section 1:
    Hakimi–Havel irreducibility of $\mathbf{S}$ (`isIrreducible_classicalSwitchChain`),
    `\label{conj:cdg}` (`cooper_dyer_greenhill`).

## Formalization Notes

None.
-/

public section

open scoped BigOperators Matrix ENNReal
open Finset ProbabilityTheory

namespace Papers.arxiv_2610_09506

/-! ### 1. Hakimi–Havel Two-Switch Connectivity and Unconditional Irreducibility -/

section HakimiHavel

/-- Reflexive-transitive reachability between realizations of $\mathbf{d}$ via single two-edge
switches $|\tau \cap \tau'| = m - 2$. -/
inductive SwitchReachable {V : Type*} [Fintype V] [DecidableEq V] (d : V → ℕ) :
    Finset (Sym2 V) → Finset (Sym2 V) → Prop
  | refl {F : Finset (Sym2 V)} :
      IsRealizationEdgeSet d F → SwitchReachable d F F
  | step {F₁ F₂ F₃ : Finset (Sym2 V)} :
      IsRealizationEdgeSet d F₁ → IsRealizationEdgeSet d F₂ →
      F₁ ≠ F₂ → (F₁ ∩ F₂).card = edgeCount d - 2 →
      SwitchReachable d F₂ F₃ → SwitchReachable d F₁ F₃

theorem SwitchReachable.trans {V : Type*} [Fintype V] [DecidableEq V] {d : V → ℕ}
    {F₁ F₂ F₃ : Finset (Sym2 V)}
    (h12 : SwitchReachable d F₁ F₂) (h23 : SwitchReachable d F₂ F₃) :
    SwitchReachable d F₁ F₃ := by
  induction h12 with
  | refl _ => exact h23
  | step hA hB hne hcard _ ih => exact SwitchReachable.step hA hB hne hcard (ih h23)

theorem SwitchReachable.symm {V : Type*} [Fintype V] [DecidableEq V] {d : V → ℕ}
    {F₁ F₂ : Finset (Sym2 V)} (h : SwitchReachable d F₁ F₂) :
    SwitchReachable d F₂ F₁ := by
  induction h with
  | refl hF => exact SwitchReachable.refl hF
  | step hA hB hne hcard _ ih =>
    refine ih.trans (SwitchReachable.step hB hA hne.symm ?_ (SwitchReachable.refl hA))
    rwa [inter_comm]

theorem SwitchReachable.right_realization {V : Type*} [Fintype V] [DecidableEq V] {d : V → ℕ}
    {F₁ F₂ : Finset (Sym2 V)} (h : SwitchReachable d F₁ F₂) :
    IsRealizationEdgeSet d F₂ := by
  induction h with
  | refl hF => exact hF
  | step _ _ _ _ _ ih => exact ih

private def nbrsSet {V : Type*} [Fintype V] [DecidableEq V]
    (u : V) (F : Finset (Sym2 V)) : Finset V :=
  univ.filter (fun w ↦ s(u, w) ∈ F)

private lemma nbrsSet_props {V : Type*} [Fintype V] [DecidableEq V]
    {d : V → ℕ} {F : Finset (Sym2 V)} (hF : IsRealizationEdgeSet d F) (u : V) :
    nbrsSet u F ⊆ univ.erase u ∧ (nbrsSet u F).card = d u := by
  obtain ⟨hloop, hdeg⟩ := isRealizationEdgeSet_def d F ▸ hF
  refine ⟨fun w hw ↦ mem_erase.mpr ⟨fun h ↦ ?_, mem_univ w⟩, ?_⟩
  · subst w
    exact (isLooplessEdgeSet_def F ▸ hloop) s(u, u) (mem_filter.mp hw).2
      (Sym2.mk_isDiag_iff.mpr rfl)
  · rw [← hdeg u, edgeSetDeg_def]
    refine card_bij (fun (w : V) _ ↦ s(u, w))
      (fun w hw ↦ mem_filter.mpr ⟨(mem_filter.mp hw).2, Sym2.mem_mk_left u w⟩)
      (fun w₁ _ w₂ _ heq ↦ by rcases Sym2.eq_iff.mp heq with ⟨_, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl)
      (fun e he ↦ by
        obtain ⟨heF, hue⟩ := mem_filter.mp he
        obtain ⟨w, rfl⟩ := Sym2.mem_iff_exists.mp hue
        exact ⟨w, mem_filter.mpr ⟨mem_univ w, heF⟩, rfl⟩)

private lemma sym2_ne_of_not_mem {V : Type*} {v a b c : V}
    (ha : v ≠ a) (hb : v ≠ b) : s(v, c) ≠ s(a, b) := by
  intro heq
  rcases Sym2.eq_iff.mp heq with ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact ha rfl
  · exact hb rfl

/-- Executing a valid four-vertex switch replacing `{u, y}` and `{x, z}` by `{u, x}` and `{y, z}`
produces a realization $F'$ satisfying $|F \cap F'| = m - 2$ and updating $N_{F'}(u)$ from $y$ to
$x$. -/
private lemma four_vertex_switch_step {V : Type*} [Fintype V] [DecidableEq V]
    {d : V → ℕ} {F : Finset (Sym2 V)} (hF : IsRealizationEdgeSet d F)
    {u y x z : V} (hux : u ≠ x) (huz : u ≠ z) (hyx : y ≠ x) (hyz : y ≠ z)
    (huy : s(u, y) ∈ F) (hxz : s(x, z) ∈ F) (hnux : s(u, x) ∉ F) (hnyz : s(y, z) ∉ F) :
    let F' := insert s(u, x) (insert s(y, z) ((F.erase s(u, y)).erase s(x, z)))
    IsRealizationEdgeSet d F' ∧ F ≠ F' ∧ (F ∩ F').card = edgeCount d - 2 ∧
      nbrsSet u F' = insert x ((nbrsSet u F).erase y) := by
  intro F'
  obtain ⟨hloop, hdeg⟩ := isRealizationEdgeSet_def d F ▸ hF
  have huy_ne : u ≠ y := by
    have hnd := (isLooplessEdgeSet_def F ▸ hloop) s(u, y) huy
    rwa [Sym2.mk_isDiag_iff] at hnd
  have hxz_ne : x ≠ z := by
    have hnd := (isLooplessEdgeSet_def F ▸ hloop) s(x, z) hxz
    rwa [Sym2.mk_isDiag_iff] at hnd
  let E₀ := (F.erase s(u, y)).erase s(x, z)
  have hxz_ne_uy : s(x, z) ≠ s(u, y) := sym2_ne_of_not_mem hux.symm hyx.symm
  have hxz_er : s(x, z) ∈ F.erase s(u, y) := mem_erase.mpr ⟨hxz_ne_uy, hxz⟩
  have hloop' : IsLooplessEdgeSet F' := by
    rw [isLooplessEdgeSet_def]
    intro e he
    rcases mem_insert.mp he with rfl | he1
    · rwa [Sym2.mk_isDiag_iff]
    · rcases mem_insert.mp he1 with rfl | he2
      · rwa [Sym2.mk_isDiag_iff]
      · exact (isLooplessEdgeSet_def F ▸ hloop) e (mem_erase.mp (mem_erase.mp he2).2).2
  have hdeg_step : ∀ (v a b : V), v ∉ ({a, b} : Finset V) →
      ∀ e, v ∈ e → e ≠ s(a, b) := fun v a b hv e hve heq ↦ by
    subst heq
    rcases Sym2.mem_iff.mp hve with rfl | rfl
    · exact hv (mem_insert_self v {b})
    · exact hv (mem_insert_of_mem (mem_singleton_self v))
  have hinc_eq : ∀ v : V, (F'.filter (fun e ↦ v ∈ e)).card = (F.filter (fun e ↦ v ∈ e)).card := by
    intro v
    have hmemF' : ∀ e : Sym2 V, e ∈ F' ↔
        e = s(u, x) ∨ e = s(y, z) ∨ (e ∈ F ∧ e ≠ s(x, z) ∧ e ≠ s(u, y)) := fun e ↦ by
      simp only [F', mem_insert, mem_erase]
      tauto
    by_cases hvu : v = u
    · subst hvu
      have hset : F'.filter (fun e ↦ v ∈ e) =
          insert s(v, x) ((F.filter (fun e ↦ v ∈ e)).erase s(v, y)) := by
        ext e; simp only [mem_filter, hmemF', mem_insert, mem_erase]
        refine ⟨fun ⟨hor, hve⟩ ↦ ?_, fun hor ↦ ?_⟩
        · rcases hor with rfl | rfl | ⟨heF, _, h2⟩
          · exact Or.inl rfl
          · exfalso; rcases Sym2.mem_iff.mp hve with rfl | rfl; exacts [huy_ne rfl, huz rfl]
          · exact Or.inr ⟨h2, heF, hve⟩
        · rcases hor with rfl | ⟨hne, heF, hve⟩
          · exact ⟨Or.inl rfl, Sym2.mem_mk_left v x⟩
          · refine ⟨Or.inr (Or.inr ⟨heF, ?_, hne⟩), hve⟩
            exact hdeg_step v x z (by simp [hux, huz]) e hve
      have hin : s(v, y) ∈ F.filter (fun e ↦ v ∈ e) :=
        mem_filter.mpr ⟨huy, Sym2.mem_mk_left v y⟩
      have hnot : s(v, x) ∉ (F.filter (fun e ↦ v ∈ e)).erase s(v, y) := fun hm ↦
        hnux (mem_filter.mp (mem_erase.mp hm).2).1
      rw [hset, card_insert_of_notMem hnot, card_erase_add_one hin]
    by_cases hvy : v = y
    · subst hvy
      have hset : F'.filter (fun e ↦ v ∈ e) =
          insert s(v, z) ((F.filter (fun e ↦ v ∈ e)).erase s(u, v)) := by
        ext e; simp only [mem_filter, hmemF', mem_insert, mem_erase]
        refine ⟨fun ⟨hor, hve⟩ ↦ ?_, fun hor ↦ ?_⟩
        · rcases hor with rfl | rfl | ⟨heF, _, h2⟩
          · exfalso; rcases Sym2.mem_iff.mp hve with rfl | rfl; exacts [hvu rfl, hyx rfl]
          · exact Or.inl rfl
          · exact Or.inr ⟨h2, heF, hve⟩
        · rcases hor with rfl | ⟨hne, heF, hve⟩
          · exact ⟨Or.inr (Or.inl rfl), Sym2.mem_mk_left v z⟩
          · refine ⟨Or.inr (Or.inr ⟨heF, ?_, hne⟩), hve⟩
            exact hdeg_step v x z (by simp [hyx, hyz]) e hve
      have hin : s(u, v) ∈ F.filter (fun e ↦ v ∈ e) :=
        mem_filter.mpr ⟨huy, Sym2.mem_mk_right u v⟩
      have hnot : s(v, z) ∉ (F.filter (fun e ↦ v ∈ e)).erase s(u, v) := fun hm ↦
        hnyz (mem_filter.mp (mem_erase.mp hm).2).1
      rw [hset, card_insert_of_notMem hnot, card_erase_add_one hin]
    by_cases hvx : v = x
    · subst hvx
      have hset : F'.filter (fun e ↦ v ∈ e) =
          insert s(u, v) ((F.filter (fun e ↦ v ∈ e)).erase s(v, z)) := by
        ext e; simp only [mem_filter, hmemF', mem_insert, mem_erase]
        refine ⟨fun ⟨hor, hve⟩ ↦ ?_, fun hor ↦ ?_⟩
        · rcases hor with rfl | rfl | ⟨heF, h1, _⟩
          · exact Or.inl rfl
          · exfalso; rcases Sym2.mem_iff.mp hve with rfl | rfl; exacts [hvy rfl, hxz_ne rfl]
          · exact Or.inr ⟨h1, heF, hve⟩
        · rcases hor with rfl | ⟨hne, heF, hve⟩
          · exact ⟨Or.inl rfl, Sym2.mem_mk_right u v⟩
          · refine ⟨Or.inr (Or.inr ⟨heF, hne, ?_⟩), hve⟩
            exact hdeg_step v u y (by simp [hvu, hvy]) e hve
      have hin : s(v, z) ∈ F.filter (fun e ↦ v ∈ e) :=
        mem_filter.mpr ⟨hxz, Sym2.mem_mk_left v z⟩
      have hnot : s(u, v) ∉ (F.filter (fun e ↦ v ∈ e)).erase s(v, z) := fun hm ↦
        hnux (mem_filter.mp (mem_erase.mp hm).2).1
      rw [hset, card_insert_of_notMem hnot, card_erase_add_one hin]
    by_cases hvz : v = z
    · subst hvz
      have hset : F'.filter (fun e ↦ v ∈ e) =
          insert s(y, v) ((F.filter (fun e ↦ v ∈ e)).erase s(x, v)) := by
        ext e; simp only [mem_filter, hmemF', mem_insert, mem_erase]
        refine ⟨fun ⟨hor, hve⟩ ↦ ?_, fun hor ↦ ?_⟩
        · rcases hor with rfl | rfl | ⟨heF, h1, _⟩
          · exfalso; rcases Sym2.mem_iff.mp hve with rfl | rfl; exacts [hvu rfl, hvx rfl]
          · exact Or.inl rfl
          · exact Or.inr ⟨h1, heF, hve⟩
        · rcases hor with rfl | ⟨hne, heF, hve⟩
          · exact ⟨Or.inr (Or.inl rfl), Sym2.mem_mk_right y v⟩
          · refine ⟨Or.inr (Or.inr ⟨heF, hne, ?_⟩), hve⟩
            exact hdeg_step v u y (by simp [hvu, hvy]) e hve
      have hin : s(x, v) ∈ F.filter (fun e ↦ v ∈ e) :=
        mem_filter.mpr ⟨hxz, Sym2.mem_mk_right x v⟩
      have hnot : s(y, v) ∉ (F.filter (fun e ↦ v ∈ e)).erase s(x, v) := fun hm ↦
        hnyz (mem_filter.mp (mem_erase.mp hm).2).1
      rw [hset, card_insert_of_notMem hnot, card_erase_add_one hin]
    · congr 1
      ext e; simp only [mem_filter, hmemF']
      refine ⟨fun ⟨hor, hve⟩ ↦ ?_, fun ⟨heF, hve⟩ ↦ ?_⟩
      · rcases hor with rfl | rfl | ⟨heF, _, _⟩
        · exfalso; rcases Sym2.mem_iff.mp hve with rfl | rfl; exacts [hvu rfl, hvx rfl]
        · exfalso; rcases Sym2.mem_iff.mp hve with rfl | rfl; exacts [hvy rfl, hvz rfl]
        · exact ⟨heF, hve⟩
      · exact ⟨Or.inr (Or.inr ⟨heF,
          hdeg_step v x z (by simp [hvx, hvz]) e hve,
          hdeg_step v u y (by simp [hvu, hvy]) e hve⟩), hve⟩
  have hreal' : IsRealizationEdgeSet d F' := by
    rw [isRealizationEdgeSet_def]
    exact ⟨hloop', fun v ↦ by rw [edgeSetDeg_def, hinc_eq v, ← edgeSetDeg_def, hdeg v]⟩
  have hneF : F ≠ F' := fun heq ↦ hnux (heq.symm ▸ mem_insert_self _ _)
  have hinter : F ∩ F' = E₀ := by
    ext e; simp only [F', E₀, mem_inter, mem_insert, mem_erase]
    refine ⟨fun ⟨heF, hor⟩ ↦ ?_, fun ⟨h1, h2, heF⟩ ↦ ⟨heF, Or.inr (Or.inr ⟨h1, h2, heF⟩)⟩⟩
    rcases hor with rfl | rfl | hE
    · exact absurd heF hnux
    · exact absurd heF hnyz
    · exact hE
  have hFc : F.card = edgeCount d := card_of_isRealizationEdgeSet hF
  have hcard_i : (F ∩ F').card = edgeCount d - 2 := by
    rw [hinter]
    have hc1 := card_erase_of_mem huy
    have hc2 := card_erase_of_mem hxz_er
    dsimp [E₀]; omega
  have hnbrs : nbrsSet u F' = insert x ((nbrsSet u F).erase y) := by
    ext w
    simp only [nbrsSet, F', mem_filter, mem_univ, true_and, mem_insert, mem_erase]
    have h1 : s(u, w) ≠ s(y, z) := sym2_ne_of_not_mem huy_ne huz
    have h2 : s(u, w) ≠ s(x, z) := sym2_ne_of_not_mem hux huz
    have h_ux : s(u, w) = s(u, x) ↔ w = x := by
      rw [Sym2.eq_iff]
      refine ⟨fun h ↦ h.elim (fun h' ↦ h'.2) (fun h' ↦ absurd h'.1 hux), ?_⟩
      rintro rfl; exact Or.inl ⟨rfl, rfl⟩
    have h_uy : s(u, w) = s(u, y) ↔ w = y := by
      rw [Sym2.eq_iff]
      refine ⟨fun h ↦ h.elim (fun h' ↦ h'.2) (fun h' ↦ absurd h'.1 huy_ne), ?_⟩
      rintro rfl; exact Or.inl ⟨rfl, rfl⟩
    tauto
  exact ⟨hreal', hneF, hcard_i, hnbrs⟩

private lemma switchReachable_align_nbrs {V : Type*} [Fintype V] [DecidableEq V]
    {d : V → ℕ} {u : V} {S : Finset V}
    (hS_mem : S ∈ powersetCard (d u) (univ.erase u))
    (hS_max : ∀ x ∈ S, ∀ y ∈ (univ.erase u) \ S, d y ≤ d x)
    {F : Finset (Sym2 V)} (hF : IsRealizationEdgeSet d F) :
    ∃ Fstar : Finset (Sym2 V), SwitchReachable d F Fstar ∧ nbrsSet u Fstar = S := by
  suffices ∀ (r : ℕ) (G : Finset (Sym2 V)),
      IsRealizationEdgeSet d G → d u - (nbrsSet u G ∩ S).card ≤ r →
      ∃ Fstar : Finset (Sym2 V), SwitchReachable d G Fstar ∧ nbrsSet u Fstar = S from
    this (d u) F hF (Nat.sub_le _ _)
  obtain ⟨hS_sub, hS_card⟩ := mem_powersetCard.mp hS_mem
  intro r
  induction r with
  | zero =>
    intro G hG hle0
    obtain ⟨_, hGc⟩ := nbrsSet_props hG u
    have hsub : nbrsSet u G ∩ S = nbrsSet u G :=
      eq_of_subset_of_card_le inter_subset_left (by omega)
    have hsub2 : nbrsSet u G ∩ S = S :=
      eq_of_subset_of_card_le inter_subset_right (by omega)
    exact ⟨G, SwitchReachable.refl hG, hsub.symm.trans hsub2⟩
  | succ r ih =>
    intro G hG hle
    by_cases heqS : nbrsSet u G = S
    · exact ⟨G, SwitchReachable.refl hG, heqS⟩
    · obtain ⟨hG_sub, hGc⟩ := nbrsSet_props hG u
      have hS_not_sub : ¬ (S ⊆ nbrsSet u G) := fun hs ↦
        heqS (eq_of_subset_of_card_le hs (by omega)).symm
      have hG_not_sub : ¬ (nbrsSet u G ⊆ S) := fun hs ↦
        heqS (eq_of_subset_of_card_le hs (by omega))
      obtain ⟨x, hxS, hx_notG⟩ := not_subset.mp hS_not_sub
      obtain ⟨y, hyG, hy_notS⟩ := not_subset.mp hG_not_sub
      have hxu : x ≠ u := (mem_erase.mp (hS_sub hxS)).1
      have hyu : y ≠ u := (mem_erase.mp (hG_sub hyG)).1
      have hyx : y ≠ x := fun h ↦ hx_notG (h ▸ hyG)
      have hdy_le_dx : d y ≤ d x := hS_max x hxS y (mem_sdiff.mpr ⟨hG_sub hyG, hy_notS⟩)
      have hnux : s(u, x) ∉ G := fun hm ↦ hx_notG (mem_filter.mpr ⟨mem_univ x, hm⟩)
      have huy : s(u, y) ∈ G := (mem_filter.mp hyG).2
      obtain ⟨hNx_sub, hNx_c⟩ := nbrsSet_props hG x
      obtain ⟨hNy_sub, hNy_c⟩ := nbrsSet_props hG y
      have hu_not_Nx : u ∉ nbrsSet x G := fun hm ↦
        hnux (by have h := (mem_filter.mp hm).2; rwa [Sym2.eq_swap] at h)
      have hu_in_Ny : u ∈ nbrsSet y G :=
        mem_filter.mpr ⟨mem_univ u, by rwa [Sym2.eq_swap]⟩
      let Mx := (nbrsSet x G).erase y
      let My := ((nbrsSet y G).erase u).erase x
      have hcard_lt : My.card < Mx.card := by
        by_cases hxyG : s(x, y) ∈ G
        · have hy_in_Nx : y ∈ nbrsSet x G := mem_filter.mpr ⟨mem_univ y, hxyG⟩
          have hx_in_Ny : x ∈ (nbrsSet y G).erase u :=
            mem_erase.mpr ⟨hxu, mem_filter.mpr ⟨mem_univ x, by rwa [Sym2.eq_swap]⟩⟩
          have hcMx : Mx.card + 1 = d x := by
            rw [← hNx_c]; exact card_erase_add_one hy_in_Nx
          have hcMy1 : ((nbrsSet y G).erase u).card + 1 = d y := by
            rw [← hNy_c]; exact card_erase_add_one hu_in_Ny
          have hcMy2 : My.card + 1 = ((nbrsSet y G).erase u).card :=
            card_erase_add_one hx_in_Ny
          omega
        · have hy_not_Nx : y ∉ nbrsSet x G := fun hm ↦ hxyG (mem_filter.mp hm).2
          have hx_not_Ny : x ∉ (nbrsSet y G).erase u := fun hm ↦
            hxyG (by have h := (mem_filter.mp (mem_erase.mp hm).2).2; rwa [Sym2.eq_swap] at h)
          have hcMx : Mx.card = d x := by
            dsimp [Mx]; rw [erase_eq_of_notMem hy_not_Nx, hNx_c]
          have hcMy1 : ((nbrsSet y G).erase u).card + 1 = d y := by
            rw [← hNy_c]; exact card_erase_add_one hu_in_Ny
          have hcMy2 : My.card = ((nbrsSet y G).erase u).card := by
            dsimp [My]; exact congrArg Finset.card (erase_eq_of_notMem hx_not_Ny)
          omega
      have hnot_sub_M : ¬ (Mx ⊆ My) := fun hs ↦ not_le_of_gt hcard_lt (card_le_card hs)
      obtain ⟨z, hzMx, hz_notMy⟩ := not_subset.mp hnot_sub_M
      obtain ⟨hzy, hzNx⟩ := mem_erase.mp hzMx
      have hzx : z ≠ x := (mem_erase.mp (hNx_sub hzNx)).1
      have hzu : z ≠ u := fun h ↦ hu_not_Nx (h ▸ hzNx)
      have hxz : s(x, z) ∈ G := (mem_filter.mp hzNx).2
      have hnyz : s(y, z) ∉ G := fun hm ↦
        hz_notMy (mem_erase.mpr ⟨hzx, mem_erase.mpr ⟨hzu, mem_filter.mpr ⟨mem_univ z, hm⟩⟩⟩)
      let G' := insert s(u, x) (insert s(y, z) ((G.erase s(u, y)).erase s(x, z)))
      obtain ⟨hG', hneG', hcardG', hnbrsG'⟩ :=
        four_vertex_switch_step hG hxu.symm hzu.symm hyx hzy.symm huy hxz hnux hnyz
      have hinter_inc : (nbrsSet u G' ∩ S).card = (nbrsSet u G ∩ S).card + 1 := by
        rw [hnbrsG']
        have her_eq : (nbrsSet u G).erase y ∩ S = nbrsSet u G ∩ S := by
          ext w; simp only [mem_inter, mem_erase]
          exact ⟨fun ⟨⟨_, hwG⟩, hwS⟩ ↦ ⟨hwG, hwS⟩,
            fun ⟨hwG, hwS⟩ ↦ ⟨⟨fun h ↦ hy_notS (h ▸ hwS), hwG⟩, hwS⟩⟩
        have hins_eq : insert x ((nbrsSet u G).erase y) ∩ S =
            insert x ((nbrsSet u G).erase y ∩ S) := by
          ext w; simp only [mem_inter, mem_insert]
          exact ⟨fun ⟨hor, hwS⟩ ↦ hor.elim Or.inl (fun h ↦ Or.inr ⟨h, hwS⟩),
            fun hor ↦ hor.elim (fun h ↦ ⟨Or.inl h, h ▸ hxS⟩) (fun ⟨h1, h2⟩ ↦ ⟨Or.inr h1, h2⟩)⟩
        have hx_not_in : x ∉ nbrsSet u G ∩ S := fun hm ↦ hx_notG (mem_inter.mp hm).1
        rw [hins_eq, her_eq, card_insert_of_notMem hx_not_in]
      have hlt_inter : (nbrsSet u G ∩ S).card < d u := by
        by_contra hge
        have heq1 : nbrsSet u G ∩ S = S :=
          eq_of_subset_of_card_le inter_subset_right (by omega)
        exact hx_notG (mem_inter.mp (heq1 ▸ hxS)).1
      obtain ⟨Fstar, hreach, hFstar⟩ := ih G' hG' (by omega)
      exact ⟨Fstar, SwitchReachable.step hG hG' hneG' hcardG' hreach, hFstar⟩

private def liftSubEdge {V : Type*} (u : V) : Sym2 {v : V // v ≠ u} ↪ Sym2 V where
  toFun := Sym2.map Subtype.val
  inj' := Sym2.map.injective Subtype.val_injective

private def starEdgeSet {V : Type*} [DecidableEq V] (u : V) (S : Finset V) : Finset (Sym2 V) :=
  S.image (fun w ↦ s(u, w))

private lemma lift_star_props {V : Type*} [Fintype V] [DecidableEq V]
    (u : V) {S : Finset V} (hS_sub : S ⊆ univ.erase u)
    (E : Finset (Sym2 {v : V // v ≠ u})) :
    Disjoint (E.map (liftSubEdge u)) (starEdgeSet u S) ∧
      (starEdgeSet u S).card = S.card ∧
      IsLooplessEdgeSet (starEdgeSet u S) ∧
      (IsLooplessEdgeSet E ↔ IsLooplessEdgeSet (E.map (liftSubEdge u))) ∧
      (edgeSetDeg (E.map (liftSubEdge u) ∪ starEdgeSet u S) u = S.card) ∧
      ∀ v : {v : V // v ≠ u},
        edgeSetDeg (E.map (liftSubEdge u) ∪ starEdgeSet u S) v.1 =
          edgeSetDeg E v + (if v.1 ∈ S then 1 else 0) := by
  have hu_not_map : ∀ e ∈ E.map (liftSubEdge u), u ∉ e := by
    intro e he hm
    obtain ⟨e₀, _, rfl⟩ := mem_map.mp he
    induction e₀ using Sym2.ind with
    | _ a b =>
      change u ∈ s(a.1, b.1) at hm
      rcases Sym2.mem_iff.mp hm with h | h
      · exact a.2 h.symm
      · exact b.2 h.symm
  have hdisj : Disjoint (E.map (liftSubEdge u)) (starEdgeSet u S) := by
    refine disjoint_left.mpr fun e he1 he2 ↦ ?_
    obtain ⟨w, _, rfl⟩ := mem_image.mp he2
    exact hu_not_map _ he1 (Sym2.mem_mk_left u w)
  have hstar_c : (starEdgeSet u S).card = S.card :=
    card_image_of_injOn fun w₁ _ w₂ _ heq ↦ by
      rcases Sym2.eq_iff.mp heq with ⟨_, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
  have hstar_loop : IsLooplessEdgeSet (starEdgeSet u S) := by
    rw [isLooplessEdgeSet_def]
    intro e he
    obtain ⟨w, hwS, rfl⟩ := mem_image.mp he
    rw [Sym2.mk_isDiag_iff]
    exact (mem_erase.mp (hS_sub hwS)).1.symm
  have hmap_loop : IsLooplessEdgeSet E ↔ IsLooplessEdgeSet (E.map (liftSubEdge u)) := by
    simp only [isLooplessEdgeSet_def, mem_map, forall_exists_index, and_imp]
    refine ⟨?_, fun h e₀ he₀ ↦ ?_⟩
    · rintro h e e₀ he₀ rfl
      induction e₀ using Sym2.ind with
      | _ a b =>
        have hnd := h s(a, b) he₀
        rw [Sym2.mk_isDiag_iff] at hnd
        change ¬ (s(a.1, b.1)).IsDiag
        rw [Sym2.mk_isDiag_iff]
        exact fun heq ↦ hnd (Subtype.ext heq)
    · induction e₀ using Sym2.ind with
      | _ a b =>
        have hnd := h (liftSubEdge u s(a, b)) s(a, b) he₀ rfl
        change ¬ (s(a.1, b.1)).IsDiag at hnd
        rw [Sym2.mk_isDiag_iff] at hnd ⊢
        exact fun heq ↦ hnd (congrArg Subtype.val heq)
  have hdeg_u : edgeSetDeg (E.map (liftSubEdge u) ∪ starEdgeSet u S) u = S.card := by
    rw [edgeSetDeg_union_of_disjoint hdisj]
    have h0 : edgeSetDeg (E.map (liftSubEdge u)) u = 0 := by
      rw [edgeSetDeg_def, card_eq_zero, filter_eq_empty_iff]
      exact hu_not_map
    have hs : edgeSetDeg (starEdgeSet u S) u = S.card := by
      rw [edgeSetDeg_def, filter_true_of_mem]
      · exact hstar_c
      · intro e he; obtain ⟨w, _, rfl⟩ := mem_image.mp he; exact Sym2.mem_mk_left u w
    omega
  refine ⟨hdisj, hstar_c, hstar_loop, hmap_loop, hdeg_u, fun v ↦ ?_⟩
  rw [edgeSetDeg_union_of_disjoint hdisj]
  have hdeg_map : edgeSetDeg (E.map (liftSubEdge u)) v.1 = edgeSetDeg E v := by
    rw [edgeSetDeg_def, edgeSetDeg_def]
    refine card_bij (fun e _ ↦ liftSubEdge u e)
      (fun e he ↦ by
        obtain ⟨heE, hve⟩ := mem_filter.mp he
        refine mem_filter.mpr ⟨mem_map_of_mem _ heE, ?_⟩
        induction e using Sym2.ind with
        | _ a b =>
          change v.1 ∈ s(a.1, b.1)
          rcases Sym2.mem_iff.mp hve with rfl | rfl
          · exact Sym2.mem_mk_left _ _
          · exact Sym2.mem_mk_right _ _)
      (fun _ _ _ _ h ↦ (liftSubEdge u).injective h)
      (fun e he ↦ by
        obtain ⟨heM, hve⟩ := mem_filter.mp he
        obtain ⟨e₀, he₀, rfl⟩ := mem_map.mp heM
        refine ⟨e₀, mem_filter.mpr ⟨he₀, ?_⟩, rfl⟩
        induction e₀ using Sym2.ind with
        | _ a b =>
          change v.1 ∈ s(a.1, b.1) at hve
          rcases Sym2.mem_iff.mp hve with h1 | h2
          · exact Subtype.ext h1 ▸ Sym2.mem_mk_left a b
          · exact Subtype.ext h2 ▸ Sym2.mem_mk_right a b)
      |> Eq.symm
  have hdeg_star : edgeSetDeg (starEdgeSet u S) v.1 = if v.1 ∈ S then 1 else 0 := by
    rw [edgeSetDeg_def]
    by_cases hvS : v.1 ∈ S
    · rw [ite_eq_left hvS]
      have hset : (starEdgeSet u S).filter (fun e ↦ v.1 ∈ e) = {s(u, v.1)} := by
        ext e; simp only [starEdgeSet, mem_filter, mem_image, mem_singleton]
        refine ⟨?_, ?_⟩
        · rintro ⟨⟨w, _, rfl⟩, hve⟩
          rcases Sym2.mem_iff.mp hve with h1 | rfl
          · exact absurd h1 v.2
          · rfl
        · rintro rfl
          exact ⟨⟨v.1, hvS, rfl⟩, Sym2.mem_mk_right u v.1⟩
      rw [hset, card_singleton]
    · rw [ite_eq_right hvS, card_eq_zero, filter_eq_empty_iff]
      intro e he hve
      obtain ⟨w, hwS, rfl⟩ := mem_image.mp he
      rcases Sym2.mem_iff.mp hve with h1 | rfl
      · exact v.2 h1
      · exact hvS hwS
  rw [hdeg_map, hdeg_star]

private lemma lift_switchReachable {W : Type*} [Fintype W] [DecidableEq W]
    {dW : W → ℕ} {u : W} {S : Finset W}
    (hS_sub : S ⊆ univ.erase u) (hS_card : S.card = dW u)
    (hS_deg_pos : ∀ w ∈ S, 1 ≤ dW w)
    (hm_rel : edgeCount dW =
      edgeCount (fun v : {v : W // v ≠ u} ↦ dW v.1 - if v.1 ∈ S then 1 else 0) + dW u)
    {A B : Finset (Sym2 {v : W // v ≠ u})}
    (hrAB : SwitchReachable (fun v : {v : W // v ≠ u} ↦ dW v.1 - if v.1 ∈ S then 1 else 0) A B) :
    SwitchReachable dW (A.map (liftSubEdge u) ∪ starEdgeSet u S)
      (B.map (liftSubEdge u) ∪ starEdgeSet u S) := by
  let d' : {v : W // v ≠ u} → ℕ := fun v ↦ dW v.1 - if v.1 ∈ S then 1 else 0
  have hlift_real : ∀ E : Finset (Sym2 {v : W // v ≠ u}), IsRealizationEdgeSet d' E →
      IsRealizationEdgeSet dW (E.map (liftSubEdge u) ∪ starEdgeSet u S) := by
    intro E hE
    obtain ⟨hlE, hdE⟩ := isRealizationEdgeSet_def d' E ▸ hE
    obtain ⟨_, _, hstar_l, hmap_l, hdeg_u, hdeg_v⟩ := lift_star_props u hS_sub E
    rw [isRealizationEdgeSet_def]
    refine ⟨?_, fun w ↦ ?_⟩
    · rw [isLooplessEdgeSet_def]
      intro e he
      rcases mem_union.mp he with he1 | he2
      · exact (isLooplessEdgeSet_def _ ▸ hmap_l.mp hlE) e he1
      · exact (isLooplessEdgeSet_def _ ▸ hstar_l) e he2
    · by_cases hwu : w = u
      · subst hwu; rw [hdeg_u, hS_card]
      · have hv := hdeg_v ⟨w, hwu⟩
        have hd_v := hdE ⟨w, hwu⟩
        rw [hv, hd_v]
        dsimp [d']
        by_cases hwS : w ∈ S
        · rw [ite_eq_left hwS]
          have h1 := hS_deg_pos w hwS
          omega
        · rw [ite_eq_right hwS]; omega
  induction hrAB with
  | refl hA => exact SwitchReachable.refl (hlift_real _ hA)
  | @step A₁ A₂ A₃ hA₁ hA₂ hneA hcardA _ ih_l =>
    refine SwitchReachable.step (hlift_real A₁ hA₁) (hlift_real A₂ hA₂) ?_ ?_ ih_l
    · intro heqU
      obtain ⟨hdisj1, _, _, _, _, _⟩ := lift_star_props u hS_sub A₁
      obtain ⟨hdisj2, _, _, _, _, _⟩ := lift_star_props u hS_sub A₂
      have hmap_eq : A₁.map (liftSubEdge u) = A₂.map (liftSubEdge u) := by
        have h1 := union_sdiff_cancel_right hdisj1
        have h2 := union_sdiff_cancel_right hdisj2
        rw [← h1, heqU, h2]
      exact hneA (map_injective (liftSubEdge u) hmap_eq)
    · obtain ⟨e₁, he₁, e₂, he₂, he_ne, _⟩ :=
        exists_disjoint_edges_of_ne_realizations hA₁ hA₂ hneA
      have hm'_ge2 : 2 ≤ edgeCount d' := by
        rw [← card_of_isRealizationEdgeSet hA₁]
        have hc := card_le_card (s := ({e₁, e₂} : Finset (Sym2 _))) (t := A₁)
          (fun e he ↦ by
            rcases mem_insert.mp he with rfl | hs
            · exact he₁
            · exact mem_singleton.mp hs ▸ he₂)
        rwa [card_pair he_ne] at hc
      have hinter_u :
          (A₁.map (liftSubEdge u) ∪ starEdgeSet u S) ∩
            (A₂.map (liftSubEdge u) ∪ starEdgeSet u S) =
          (A₁ ∩ A₂).map (liftSubEdge u) ∪ starEdgeSet u S := by
        rw [map_inter]
        ext x; simp only [mem_inter, mem_union]; tauto
      obtain ⟨hdisj_i, hstar_c, _, _, _, _⟩ := lift_star_props u hS_sub (A₁ ∩ A₂)
      rw [hinter_u, card_union_of_disjoint hdisj_i, card_map, hcardA, hstar_c, hS_card, hm_rel]
      change (edgeCount d' - 2) + dW u = (edgeCount d' + dW u) - 2
      omega

private def resEdgeSet {W : Type*} [Fintype W] [DecidableEq W]
    (u : W) (G : Finset (Sym2 W)) : Finset (Sym2 {v : W // v ≠ u}) :=
  univ.filter (fun e : Sym2 {v : W // v ≠ u} ↦ liftSubEdge u e ∈ G)

private lemma decomp_at_vertex {W : Type*} [Fintype W] [DecidableEq W]
    {dW : W → ℕ} {u : W} {S : Finset W} (hS_sub : S ⊆ univ.erase u)
    {G : Finset (Sym2 W)} (hG : IsRealizationEdgeSet dW G) (hNG : nbrsSet u G = S) :
    G = (resEdgeSet u G).map (liftSubEdge u) ∪ starEdgeSet u S ∧
      IsRealizationEdgeSet (fun v : {v : W // v ≠ u} ↦ dW v.1 - if v.1 ∈ S then 1 else 0)
        (resEdgeSet u G) := by
  obtain ⟨hlG, hdG⟩ := isRealizationEdgeSet_def dW G ▸ hG
  have hG_eq : G = (resEdgeSet u G).map (liftSubEdge u) ∪ starEdgeSet u S := by
    ext e; simp only [resEdgeSet, starEdgeSet, mem_union, mem_map, mem_filter, mem_univ,
      true_and, mem_image]
    refine ⟨fun heG ↦ ?_, fun hor ↦ ?_⟩
    · by_cases hue : u ∈ e
      · obtain ⟨w, rfl⟩ := Sym2.mem_iff_exists.mp hue
        have hwN : w ∈ nbrsSet u G := mem_filter.mpr ⟨mem_univ w, heG⟩
        rw [hNG] at hwN
        exact Or.inr ⟨w, hwN, rfl⟩
      · induction e using Sym2.ind with
        | _ a b =>
          have hau : a ≠ u := fun h ↦ hue (h ▸ Sym2.mem_mk_left a b)
          have hbu : b ≠ u := fun h ↦ hue (h ▸ Sym2.mem_mk_right a b)
          exact Or.inl ⟨s(⟨a, hau⟩, ⟨b, hbu⟩), heG, rfl⟩
    · rcases hor with ⟨e₀, he₀G, rfl⟩ | ⟨w, hwS, rfl⟩
      · exact he₀G
      · have hwN : w ∈ nbrsSet u G := by rwa [hNG]
        exact (mem_filter.mp hwN).2
  obtain ⟨_, _, _, hmap_l, _, hdeg_v⟩ := lift_star_props u hS_sub (resEdgeSet u G)
  have hsub_map : (resEdgeSet u G).map (liftSubEdge u) ⊆ G := fun e he ↦ by
    rw [hG_eq]; exact mem_union_left _ he
  refine ⟨hG_eq, ?_⟩
  rw [isRealizationEdgeSet_def]
  refine ⟨hmap_l.mpr (isLooplessEdgeSet_subset hlG hsub_map), fun v ↦ ?_⟩
  have hdv := hdG v.1
  rw [hG_eq, hdeg_v v] at hdv
  omega

/-- Every two realizations of a graphical degree sequence $\mathbf{d}$ are connected by a finite
sequence of single two-edge switches. -/
theorem switchReachable_of_isRealizationEdgeSet.{u} {V : Type u} [Fintype V] [DecidableEq V]
    {d : V → ℕ} {F₁ F₂ : Finset (Sym2 V)}
    (h1 : IsRealizationEdgeSet d F₁) (h2 : IsRealizationEdgeSet d F₂) :
    SwitchReachable d F₁ F₂ := by
  suffices ∀ (n : ℕ) {W : Type u} [Fintype W] [DecidableEq W],
      Fintype.card W = n → ∀ {dW : W → ℕ} {G₁ G₂ : Finset (Sym2 W)},
      IsRealizationEdgeSet dW G₁ → IsRealizationEdgeSet dW G₂ →
      SwitchReachable dW G₁ G₂ from
    this (Fintype.card V) rfl h1 h2
  intro n
  induction n with
  | zero =>
    intro W _ _ hcard0 dW G₁ G₂ hG₁ _
    have h_emptyW : IsEmpty W := Fintype.card_eq_zero_iff.mp hcard0
    have h1_empty : G₁ = ∅ := eq_empty_of_isEmpty G₁
    have h2_empty : G₂ = ∅ := eq_empty_of_isEmpty G₂
    rw [h1_empty, h2_empty]
    exact SwitchReachable.refl (h1_empty ▸ hG₁)
  | succ n ih =>
    intro W _ _ hcard_succ dW G₁ G₂ hG₁ hG₂
    have hW_ne : (univ : Finset W).Nonempty := card_pos.mp (by rw [card_univ]; omega)
    obtain ⟨u, _⟩ := hW_ne
    let P := powersetCard (dW u) (univ.erase u)
    have hP_ne : P.Nonempty :=
      ⟨nbrsSet u G₁, mem_powersetCard.mpr ⟨(nbrsSet_props hG₁ u).1, (nbrsSet_props hG₁ u).2⟩⟩
    obtain ⟨S, hS_mem, hS_max_sum⟩ := exists_max_image P (fun T ↦ ∑ w ∈ T, dW w) hP_ne
    obtain ⟨hS_sub, hS_card⟩ := mem_powersetCard.mp hS_mem
    have hS_max : ∀ x ∈ S, ∀ y ∈ (univ.erase u) \ S, dW y ≤ dW x := by
      intro x hxS y hy_diff
      obtain ⟨hy_er, hy_notS⟩ := mem_sdiff.mp hy_diff
      let S' := insert y (S.erase x)
      have hy_not_er : y ∉ S.erase x := fun hm ↦ hy_notS (mem_erase.mp hm).2
      have hS'_mem : S' ∈ P := by
        refine mem_powersetCard.mpr ⟨fun w hw ↦ ?_, ?_⟩
        · rcases mem_insert.mp hw with rfl | h'
          · exact hy_er
          · exact hS_sub (mem_erase.mp h').2
        · have hc := card_erase_add_one hxS
          rw [card_insert_of_notMem hy_not_er]; omega
      have hle_sum := hS_max_sum S' hS'_mem
      have hsum_er := sum_erase_add S dW hxS
      have hsum_ins : ∑ w ∈ S', dW w = dW y + ∑ w ∈ S.erase x, dW w :=
        sum_insert hy_not_er
      omega
    obtain ⟨G₁s, hr1, hN1⟩ := switchReachable_align_nbrs hS_mem hS_max hG₁
    obtain ⟨G₂s, hr2, hN2⟩ := switchReachable_align_nbrs hS_mem hS_max hG₂
    have hr1_real : IsRealizationEdgeSet dW G₁s := hr1.right_realization
    have hr2_real : IsRealizationEdgeSet dW G₂s := hr2.right_realization
    have hcard_W' : Fintype.card {v : W // v ≠ u} = n := by
      have hc := Fintype.card_subtype_compl (fun v : W ↦ v = u)
      have hc1 : Fintype.card {v : W // v = u} = 1 := Fintype.card_unique
      change Fintype.card {v : W // v ≠ u} = Fintype.card W - Fintype.card {v : W // v = u} at hc
      omega
    obtain ⟨hG₁_eq, hE₁⟩ := decomp_at_vertex hS_sub hr1_real hN1
    obtain ⟨hG₂_eq, hE₂⟩ := decomp_at_vertex hS_sub hr2_real hN2
    have hm_rel : edgeCount dW =
        edgeCount (fun v : {v : W // v ≠ u} ↦ dW v.1 - if v.1 ∈ S then 1 else 0) + dW u := by
      have hc1 := card_of_isRealizationEdgeSet hr1_real
      have hcE := card_of_isRealizationEdgeSet hE₁
      obtain ⟨hdisj, hstar_c, _, _, _, _⟩ := lift_star_props u hS_sub (resEdgeSet u G₁s)
      rw [← hc1, hG₁_eq, card_union_of_disjoint hdisj, card_map, hcE, hstar_c, hS_card]
    have hS_deg_pos : ∀ w ∈ S, 1 ≤ dW w := fun w hwS ↦ by
      have hwN : w ∈ nbrsSet u G₁s := by rwa [hN1]
      have hinG : s(u, w) ∈ G₁s := (mem_filter.mp hwN).2
      have hdeg_w : edgeSetDeg G₁s w = dW w := by
        have hr' := hr1_real; rw [isRealizationEdgeSet_def] at hr'; exact hr'.2 w
      rw [← hdeg_w, edgeSetDeg_def]
      exact card_pos.mpr ⟨s(u, w), mem_filter.mpr ⟨hinG, Sym2.mem_mk_right u w⟩⟩
    have hmid : SwitchReachable dW G₁s G₂s := by
      rw [hG₁_eq, hG₂_eq]
      exact lift_switchReachable hS_sub hS_card hS_deg_pos hm_rel (ih hcard_W' hE₁ hE₂)
    exact hr1.trans (hmid.trans hr2.symm)

/-- For every graphical degree sequence $\mathbf{d}$ with at least two realizations, the classical
switch chain $\mathbf{S}$ is irreducible. -/
theorem isIrreducible_classicalSwitchChain {V : Type*} [Fintype V] [DecidableEq V]
    {d : V → ℕ} (hd2 : HasTwoRealizations d) :
    (classicalSwitchChain d).IsIrreducible := by
  have hd : SimpleGraph.IsGraphical d := (hasTwoRealizations_def d ▸ hd2).1
  obtain ⟨ha1, _⟩ := one_le_disjointEdgePairCount_of_hasTwoRealizations hd2
  obtain ⟨hS_stoch, _, _⟩ := classicalSwitchChain_markov_props hd
  rw [Matrix.isIrreducible_iff_exists_pow_pos hS_stoch.nonneg]
  intro τ τ'
  have h1 := (mem_switchComplex_level_top_iff hd τ.1).mp τ.2
  have h2 := (mem_switchComplex_level_top_iff hd τ'.1).mp τ'.2
  have hreach := switchReachable_of_isRealizationEdgeSet h1 h2
  suffices ∀ {F₁ F₂ : Finset (Sym2 V)} (hr : SwitchReachable d F₁ F₂)
      (hL₁ : F₁ ∈ (switchComplex d).level (edgeCount d))
      (hL₂ : F₂ ∈ (switchComplex d).level (edgeCount d)),
      ∃ k > 0, 0 < (classicalSwitchChain d ^ k) ⟨F₁, hL₁⟩ ⟨F₂, hL₂⟩ from
    this hreach τ.2 τ'.2
  intro F₁ F₂ hr
  induction hr with
  | refl _ =>
    intro hL₁ hL₂
    have heq : (⟨_, hL₁⟩ : (switchComplex d).Level (edgeCount d)) = ⟨_, hL₂⟩ := rfl
    refine ⟨1, Nat.zero_lt_one, ?_⟩
    rw [pow_one, heq]
    linarith [two_thirds_le_classicalSwitchChain_diag hd ⟨_, hL₂⟩]
  | @step A B C _ hB hneAB hcardAB _ ih =>
    intro hLA hLC
    have hLB : B ∈ (switchComplex d).level (edgeCount d) :=
      (mem_switchComplex_level_top_iff hd B).mpr hB
    obtain ⟨k, hk_pos, hpow_pos⟩ := ih hLB hLC
    refine ⟨k + 1, by omega, ?_⟩
    rw [pow_succ', Matrix.mul_apply]
    let xA : (switchComplex d).Level (edgeCount d) := ⟨A, hLA⟩
    let xB : (switchComplex d).Level (edgeCount d) := ⟨B, hLB⟩
    let xC : (switchComplex d).Level (edgeCount d) := ⟨C, hLC⟩
    have hne_lvl : xA ≠ xB := fun h ↦ hneAB (congrArg Subtype.val h)
    have hstep_pos : 0 < classicalSwitchChain d xA xB := by
      rw [classicalSwitchChain_of_ne ha1 hne_lvl, ite_eq_left hcardAB]
      have ha_pos : 0 < (disjointEdgePairCount d : ℝ) := Nat.cast_pos.mpr ha1
      positivity
    have hsingle := single_le_sum
      (f := fun z ↦ classicalSwitchChain d xA z * (classicalSwitchChain d ^ k) z xC)
      (fun z _ ↦ mul_nonneg (hS_stoch.nonneg xA z) ((hS_stoch.pow k).nonneg z xC))
      (mem_univ xB)
    exact lt_of_lt_of_le (mul_pos hstep_pos hpow_pos) hsingle

end HakimiHavel

/-! ### 2. Vertex-Bijection Invariance and the Cooper–Dyer–Greenhill Conjecture -/

section CooperDyerGreenhill

private def sym2Equiv {U₁ U₂ : Type*} (e : U₁ ≃ U₂) : Sym2 U₁ ≃ Sym2 U₂ where
  toFun := Sym2.map e
  invFun := Sym2.map e.symm
  left_inv x := by induction x using Sym2.ind with | _ a b => simp
  right_inv y := by induction y using Sym2.ind with | _ a b => simp

private lemma map_isRealizationEdgeSet {U₁ U₂ : Type*}
    [DecidableEq U₁] [DecidableEq U₂]
    (e : U₁ ≃ U₂) {dU : U₂ → ℕ} {F : Finset (Sym2 U₁)}
    (hF : IsRealizationEdgeSet (dU ∘ e) F) :
    IsRealizationEdgeSet dU (F.map (sym2Equiv e).toEmbedding) := by
  obtain ⟨hl, hdF⟩ := isRealizationEdgeSet_def (dU ∘ e) F ▸ hF
  rw [isRealizationEdgeSet_def]
  refine ⟨?_, fun u₂ ↦ ?_⟩
  · rw [isLooplessEdgeSet_def]
    intro x hx
    obtain ⟨y, hy, rfl⟩ := mem_map.mp hx
    induction y using Sym2.ind with
    | _ a b =>
      have hnd := (isLooplessEdgeSet_def F ▸ hl) s(a, b) hy
      rw [Sym2.mk_isDiag_iff] at hnd
      change ¬ (s(e a, e b)).IsDiag
      rw [Sym2.mk_isDiag_iff]
      exact fun heq ↦ hnd (e.injective heq)
  · rw [← show (dU ∘ e) (e.symm u₂) = dU u₂ by simp, ← hdF (e.symm u₂),
      edgeSetDeg_def, edgeSetDeg_def]
    refine card_bij (fun x _ ↦ (sym2Equiv e).toEmbedding x)
      (fun x hx ↦ by
        obtain ⟨hxF, hmem⟩ := mem_filter.mp hx
        refine mem_filter.mpr ⟨mem_map_of_mem _ hxF, ?_⟩
        induction x using Sym2.ind with
        | _ a b =>
          change u₂ ∈ s(e a, e b)
          rcases Sym2.mem_iff.mp hmem with h1 | h2
          · have ha : e a = u₂ := by rw [← h1, e.apply_symm_apply]
            exact ha ▸ Sym2.mem_mk_left _ _
          · have hb : e b = u₂ := by rw [← h2, e.apply_symm_apply]
            exact hb ▸ Sym2.mem_mk_right _ _)
      (fun _ _ _ _ h ↦ (sym2Equiv e).injective h)
      (fun y hy ↦ by
        obtain ⟨hyM, hmem⟩ := mem_filter.mp hy
        obtain ⟨x, hxF, rfl⟩ := mem_map.mp hyM
        refine ⟨x, mem_filter.mpr ⟨hxF, ?_⟩, rfl⟩
        induction x using Sym2.ind with
        | _ a b =>
          change u₂ ∈ s(e a, e b) at hmem
          rcases Sym2.mem_iff.mp hmem with rfl | rfl
          · rw [e.symm_apply_apply]; exact Sym2.mem_mk_left a b
          · rw [e.symm_apply_apply]; exact Sym2.mem_mk_right a b)
      |> Eq.symm

private noncomputable def levelEquivOfVertexEquiv {V W : Type*}
    [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    (eV : V ≃ W) {d : W → ℕ} (hd : SimpleGraph.IsGraphical d) :
    (switchComplex (d ∘ eV)).Level (edgeCount (d ∘ eV)) ≃
      (switchComplex d).Level (edgeCount d) := by
  have hd' : SimpleGraph.IsGraphical (d ∘ eV) := by
    obtain ⟨G, hG⟩ := (isGraphical_iff_exists_realizationEdgeSet d).mp hd
    have hcomp : (d ∘ eV) ∘ eV.symm = d := funext fun w ↦ by simp
    have hG' : IsRealizationEdgeSet ((d ∘ eV) ∘ eV.symm) G := by rwa [hcomp]
    exact (isGraphical_iff_exists_realizationEdgeSet (d ∘ eV)).mpr
      ⟨G.map (sym2Equiv eV.symm).toEmbedding, map_isRealizationEdgeSet eV.symm hG'⟩
  refine
    { toFun := fun τ ↦ ⟨τ.1.map (sym2Equiv eV).toEmbedding,
        (mem_switchComplex_level_top_iff hd _).mpr
          (map_isRealizationEdgeSet eV ((mem_switchComplex_level_top_iff hd' τ.1).mp τ.2))⟩
      invFun := fun η ↦ ⟨η.1.map (sym2Equiv eV.symm).toEmbedding,
        (mem_switchComplex_level_top_iff hd' _).mpr (by
          have hcomp : (d ∘ eV) ∘ eV.symm = d := funext fun w ↦ by simp
          have hη : IsRealizationEdgeSet ((d ∘ eV) ∘ eV.symm) η.1 := by
            rw [hcomp]; exact (mem_switchComplex_level_top_iff hd η.1).mp η.2
          exact map_isRealizationEdgeSet eV.symm hη)⟩
      left_inv := fun τ ↦ Subtype.ext <| by
        ext x; simp only [mem_map]
        refine ⟨?_, fun hx ↦ ⟨_, ⟨x, hx, rfl⟩, ?_⟩⟩
        · rintro ⟨y, ⟨z, hz, rfl⟩, rfl⟩
          have hzx : (sym2Equiv eV.symm).toEmbedding ((sym2Equiv eV).toEmbedding z) = z := by
            induction z using Sym2.ind with | _ a b => simp [sym2Equiv]
          rwa [hzx]
        · induction x using Sym2.ind with | _ a b => simp [sym2Equiv]
      right_inv := fun η ↦ Subtype.ext <| by
        ext y; simp only [mem_map]
        refine ⟨?_, fun hy ↦ ⟨_, ⟨y, hy, rfl⟩, ?_⟩⟩
        · rintro ⟨x, ⟨z, hz, rfl⟩, rfl⟩
          have hzy : (sym2Equiv eV).toEmbedding ((sym2Equiv eV.symm).toEmbedding z) = z := by
            induction z using Sym2.ind with | _ a b => simp [sym2Equiv]
          rwa [hzy]
        · induction y using Sym2.ind with | _ a b => simp [sym2Equiv] }

private theorem tvMixingTimeQuarter_congr_equiv {V W : Type*}
    [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    (eV : V ≃ W) {d : W → ℕ} (hd2 : HasTwoRealizations d) :
    HasTwoRealizations (d ∘ eV) ∧
      tvMixingTimeQuarter (classicalSwitchChain (d ∘ eV))
        ((switchComplex (d ∘ eV)).faceProb (edgeCount (d ∘ eV)) (edgeCount (d ∘ eV))) =
      tvMixingTimeQuarter (classicalSwitchChain d)
        ((switchComplex d).faceProb (edgeCount d) (edgeCount d)) := by
  have hd : SimpleGraph.IsGraphical d := (hasTwoRealizations_def d ▸ hd2).1
  have hcard2 : 2 ≤ ((switchComplex d).level (edgeCount d)).card :=
    (hasTwoRealizations_def d ▸ hd2).2
  let eL := levelEquivOfVertexEquiv eV hd
  have hcard_eq : ((switchComplex (d ∘ eV)).level (edgeCount (d ∘ eV))).card =
      ((switchComplex d).level (edgeCount d)).card := by
    rw [← Fintype.card_coe, ← Fintype.card_coe]
    exact Fintype.card_congr eL
  have hd' : SimpleGraph.IsGraphical (d ∘ eV) := by
    obtain ⟨G, hG⟩ := (isGraphical_iff_exists_realizationEdgeSet d).mp hd
    have hcomp : (d ∘ eV) ∘ eV.symm = d := funext fun w ↦ by simp
    have hG' : IsRealizationEdgeSet ((d ∘ eV) ∘ eV.symm) G := by rwa [hcomp]
    exact (isGraphical_iff_exists_realizationEdgeSet (d ∘ eV)).mpr
      ⟨G.map (sym2Equiv eV.symm).toEmbedding, map_isRealizationEdgeSet eV.symm hG'⟩
  have hd2' : HasTwoRealizations (d ∘ eV) := by
    rw [hasTwoRealizations_def]; exact ⟨hd', by omega⟩
  refine ⟨hd2', ?_⟩
  have hm_eq : edgeCount (d ∘ eV) = edgeCount d := by
    rw [edgeCount_def, edgeCount_def]
    exact congrArg (· / 2) (Fintype.sum_equiv eV (fun v ↦ (d ∘ eV) v) d (fun _ ↦ rfl))
  have ha_eq : disjointEdgePairCount (d ∘ eV) = disjointEdgePairCount d := by
    rw [disjointEdgePairCount_def, disjointEdgePairCount_def, hm_eq]
    exact congrArg (Nat.choose (edgeCount d) 2 - ·)
      (Fintype.sum_equiv eV (fun v ↦ Nat.choose ((d ∘ eV) v) 2)
        (fun w ↦ Nat.choose (d w) 2) (fun _ ↦ rfl))
  have ha1 := (one_le_disjointEdgePairCount_of_hasTwoRealizations hd2).1
  have ha1' : 1 ≤ disjointEdgePairCount (d ∘ eV) := ha_eq ▸ ha1
  have heL_val : ∀ x : (switchComplex (d ∘ eV)).Level (edgeCount (d ∘ eV)),
      (eL x).1 = x.1.map (sym2Equiv eV).toEmbedding := fun _ ↦ rfl
  have hoff_S : ∀ x y : (switchComplex (d ∘ eV)).Level (edgeCount (d ∘ eV)), x ≠ y →
      classicalSwitchChain (d ∘ eV) x y = classicalSwitchChain d (eL x) (eL y) := by
    intro x y hne
    have hne_e : eL x ≠ eL y := fun h ↦ hne (eL.injective h)
    rw [classicalSwitchChain_of_ne ha1' hne, classicalSwitchChain_of_ne ha1 hne_e, ha_eq]
    have hcard_i : ((eL x).1 ∩ (eL y).1).card = (x.1 ∩ y.1).card := by
      rw [heL_val x, heL_val y, ← map_inter, card_map]
    rw [hcard_i]
    congr 1
    exact congrArg ((x.1 ∩ y.1).card = · - 2) hm_eq
  obtain ⟨hS1_stoch, _, _⟩ := classicalSwitchChain_markov_props hd'
  obtain ⟨hS2_stoch, _, _⟩ := classicalSwitchChain_markov_props hd
  have hS_congr : ∀ x y,
      classicalSwitchChain (d ∘ eV) x y = classicalSwitchChain d (eL x) (eL y) := by
    intro x y
    by_cases hxy : x = y
    · subst hxy
      have hr1 := hS1_stoch.row_sum x
      have hr2 := hS2_stoch.row_sum (eL x)
      rw [← add_sum_erase _ _ (mem_univ x)] at hr1
      rw [← add_sum_erase _ _ (mem_univ (eL x))] at hr2
      have her_eq : ∑ y ∈ univ.erase x, classicalSwitchChain (d ∘ eV) x y =
          ∑ z ∈ univ.erase (eL x), classicalSwitchChain d (eL x) z := by
        refine sum_bij (fun y _ ↦ eL y)
          (fun y hy ↦ mem_erase.mpr ⟨fun h ↦ (mem_erase.mp hy).1 (eL.injective h), mem_univ _⟩)
          (fun _ _ _ _ h ↦ eL.injective h)
          (fun z hz ↦ ⟨eL.symm z, mem_erase.mpr
            ⟨fun h ↦ (mem_erase.mp hz).1 (by rw [← h, eL.apply_symm_apply]), mem_univ _⟩,
            eL.apply_symm_apply z⟩)
          (fun y hy ↦ hoff_S x y (Ne.symm (mem_erase.mp hy).1))
      linarith
    · exact hoff_S x y hxy
  have hpow_congr : ∀ (s : ℕ) x y,
      (classicalSwitchChain (d ∘ eV) ^ s) x y =
        (classicalSwitchChain d ^ s) (eL x) (eL y) := by
    intro s; induction s with
    | zero =>
      intro x y; simp only [pow_zero, Matrix.one_apply]
      by_cases h : x = y
      · subst h; simp
      · have he : eL x ≠ eL y := fun h' ↦ h (eL.injective h')
        simp [h, he]
    | succ s ih =>
      intro x y
      rw [pow_succ, pow_succ, Matrix.mul_apply, Matrix.mul_apply]
      exact Fintype.sum_equiv eL _ _ fun z ↦ by rw [ih x z, hS_congr z y]
  have hπ_congr : ∀ x,
      (switchComplex (d ∘ eV)).faceProb (edgeCount (d ∘ eV)) (edgeCount (d ∘ eV)) x =
        (switchComplex d).faceProb (edgeCount d) (edgeCount d) (eL x) := fun x ↦ by
    rw [SimplicialComplex.faceProb_top, SimplicialComplex.faceProb_top, hcard_eq]
  have htv_eq : ∀ s : ℕ,
      (∀ x, tvDistVec ((classicalSwitchChain (d ∘ eV) ^ s) x)
        ((switchComplex (d ∘ eV)).faceProb (edgeCount (d ∘ eV)) (edgeCount (d ∘ eV))) ≤ 1 / 4) ↔
      (∀ z, tvDistVec ((classicalSwitchChain d ^ s) z)
        ((switchComplex d).faceProb (edgeCount d) (edgeCount d)) ≤ 1 / 4) := fun s ↦ by
    have hpt : ∀ x,
        tvDistVec ((classicalSwitchChain (d ∘ eV) ^ s) x)
          ((switchComplex (d ∘ eV)).faceProb (edgeCount (d ∘ eV)) (edgeCount (d ∘ eV))) =
        tvDistVec ((classicalSwitchChain d ^ s) (eL x))
          ((switchComplex d).faceProb (edgeCount d) (edgeCount d)) := fun x ↦ by
      rw [tvDistVec_apply, tvDistVec_apply]
      congr 1
      exact Fintype.sum_equiv eL _ _ fun y ↦ by rw [hpow_congr s x y, hπ_congr y]
    exact ⟨fun h z ↦ by simpa [hpt (eL.symm z)] using h (eL.symm z),
      fun h x ↦ (hpt x).symm ▸ h (eL x)⟩
  rw [tvMixingTimeQuarter_def, tvMixingTimeQuarter_def, tvMixingTime_def, tvMixingTime_def]
  congr 2; ext s; exact htv_eq s

private theorem tvMixingTimeQuarter_le_zero_step_salez {V : Type*} [Fintype V] [DecidableEq V]
    {d : V → ℕ} (hd2 : HasTwoRealizations d) :
    let m := edgeCount d
    let L := (((switchComplex d).level m).card : ℝ)
    ((tvMixingTimeQuarter (classicalSwitchChain d)
      ((switchComplex d).faceProb m m) : ℕ∞) : EReal) ≤
      ((4 * (Real.log L + 1) / (1 - (classicalSwitchChain d).secondEigenvalue) : ℝ) : EReal) := by
  intro m L
  have hd : SimpleGraph.IsGraphical d := (hasTwoRealizations_def d ▸ hd2).1
  have hcard2 : 2 ≤ ((switchComplex d).level m).card := (hasTwoRealizations_def d ▸ hd2).2
  have hnt : Nontrivial ((switchComplex d).Level m) :=
    nontrivial_switchComplex_top_of_hasTwoRealizations hd2
  have hpure := isPureOfDim_switchComplex hd
  obtain ⟨hS_stoch, hS_rev, hS_psd⟩ := classicalSwitchChain_markov_props hd
  have hS_irr := isIrreducible_classicalSwitchChain hd2
  have hπ_prob := (switchComplex d).isProbDist_faceProb hpure le_rfl
  have hπ_pos := (switchComplex d).faceProb_pos hpure le_rfl
  have hL_ge2 : (2 : ℝ) ≤ L := by
    change ((2 : ℕ) : ℝ) ≤ (((switchComplex d).level m).card : ℝ)
    exact Nat.cast_le.mpr hcard2
  have hL_pos : 0 < L := by linarith
  have hK_nn : 0 ≤ Real.log L := Real.log_nonneg (by linarith)
  have hent0 : ∀ x : (switchComplex d).Level m,
      relEntropy ((classicalSwitchChain d ^ 0) x) ((switchComplex d).faceProb m m) ≤
        ENNReal.ofReal (Real.log L) := fun x ↦ by
    rw [relEntropy_of_ac (fun y _ ↦ hπ_pos y)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [sum_eq_single x]
    · simp only [pow_zero, Matrix.one_apply, ↓reduceIte, one_mul, SimplicialComplex.faceProb_top]
      have hdiv : (1 : ℝ) / (1 / L) = L := one_div_one_div L
      rw [hdiv]
    · intro y _ hne; simp [pow_zero, Ne.symm hne]
    · intro habs; exact absurd (mem_univ x) habs
  have hsalez := salez_entropy_gap hS_stoch hS_irr hS_rev hπ_prob hS_psd hK_nn hent0
  simpa [tvMixingTimeQuarter_def] using hsalez

private theorem add_two_le_card_of_hasTwoRealizations_regular {V : Type*}
    [Fintype V] [DecidableEq V] {r : ℕ}
    (hd2 : HasTwoRealizations (fun _ : V ↦ r)) :
    r + 2 ≤ Fintype.card V := by
  let d : V → ℕ := fun _ ↦ r
  have hd : SimpleGraph.IsGraphical d := (hasTwoRealizations_def d ▸ hd2).1
  have hnt : Nontrivial ((switchComplex d).Level (edgeCount d)) :=
    nontrivial_switchComplex_top_of_hasTwoRealizations hd2
  obtain ⟨τ, τ', hne⟩ := exists_pair_ne ((switchComplex d).Level (edgeCount d))
  have hreal1 := (mem_switchComplex_level_top_iff hd τ.1).mp τ.2
  have hreal2 := (mem_switchComplex_level_top_iff hd τ'.1).mp τ'.2
  have hV_ne : (univ : Finset V).Nonempty := by
    by_contra hempty
    have h0 : Fintype.card V = 0 := by
      rw [← card_univ, not_nonempty_iff_eq_empty.mp hempty, card_empty]
    have h_emptyV : IsEmpty V := Fintype.card_eq_zero_iff.mp h0
    exact hne (Subtype.ext ((eq_empty_of_isEmpty τ.1).trans (eq_empty_of_isEmpty τ'.1).symm))
  obtain ⟨v₀, _⟩ := hV_ne
  obtain ⟨hsub0, hcard0⟩ := nbrsSet_props hreal1 v₀
  have hle_er : r ≤ (univ.erase v₀).card := by
    have hc := card_le_card hsub0
    rwa [hcard0] at hc
  have hcard_er : (univ.erase v₀).card + 1 = Fintype.card V := by
    rw [← card_univ]; exact card_erase_add_one (mem_univ v₀)
  have hr1_le : r + 1 ≤ Fintype.card V := by omega
  by_contra hlt
  have hn_eq : Fintype.card V = r + 1 := by omega
  have hfull : ∀ (F : Finset (Sym2 V)), IsRealizationEdgeSet d F →
      F = univ.filter (fun e : Sym2 V ↦ ¬ e.IsDiag) := by
    intro F hF
    obtain ⟨hlF, _⟩ := isRealizationEdgeSet_def d F ▸ hF
    ext e; simp only [mem_filter, mem_univ, true_and]
    refine ⟨fun heF ↦ (isLooplessEdgeSet_def F ▸ hlF) e heF, fun hnd ↦ ?_⟩
    induction e using Sym2.ind with
    | _ a b =>
      have hab : a ≠ b := by rwa [Sym2.mk_isDiag_iff] at hnd
      obtain ⟨hsub_a, hcard_a⟩ := nbrsSet_props hF a
      have her_a : (univ.erase a).card = r := by
        have hc := card_erase_add_one (mem_univ a); rw [card_univ] at hc; omega
      have heq_a : nbrsSet a F = univ.erase a :=
        eq_of_subset_of_card_le hsub_a (by rw [her_a, hcard_a])
      have hb_mem : b ∈ nbrsSet a F := heq_a.symm ▸ mem_erase.mpr ⟨hab.symm, mem_univ b⟩
      exact (mem_filter.mp hb_mem).2
  exact hne (Subtype.ext ((hfull τ.1 hreal1).trans (hfull τ'.1 hreal2).symm))

/-- Resolution of the Cooper–Dyer–Greenhill conjecture: for every integer $r \ge 3$, there exists
a constant $C > 0$, depending only on $r$, such that on every finite vertex set $V$ whose labelled
$r$-regular degree sequence admits at least two realizations, the classical switch chain
$\mathbf{S}$ satisfies
$$t_{\mathrm{mix}}(\mathbf{S}) \le C |V| \log |V|.$$ -/
theorem cooper_dyer_greenhill.{u} (r : ℕ) (hr : 3 ≤ r) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {V : Type u} [Fintype V] [DecidableEq V],
        HasTwoRealizations (fun _ : V ↦ r) →
        ((tvMixingTimeQuarter (classicalSwitchChain (fun _ : V ↦ r))
          ((switchComplex (fun _ : V ↦ r)).faceProb
            (edgeCount (fun _ : V ↦ r)) (edgeCount (fun _ : V ↦ r))) : ℕ∞) : EReal) ≤
          ((C * (Fintype.card V : ℝ) * Real.log (Fintype.card V : ℝ) : ℝ) : EReal) := by
  classical
  obtain ⟨C₁, hC₁_pos, hmix⟩ := intro_mixing.{u}
  let N₀ : ℕ := Nat.floor (2 * C₁ * (r : ℝ) ^ 7) + 1
  let smallVal : ℕ → ℝ := fun n ↦
    if HasTwoRealizations (fun _ : Fin n ↦ r) then
      4 * (Real.log (((switchComplex (fun _ : Fin n ↦ r)).level
          (edgeCount (fun _ : Fin n ↦ r))).card : ℝ) + 1) /
        (1 - (classicalSwitchChain (fun _ : Fin n ↦ r)).secondEigenvalue)
    else 0
  have hsmall_nn : ∀ n : ℕ, 0 ≤ smallVal n := fun n ↦ by
    dsimp only [smallVal]
    let dn : Fin n → ℕ := fun _ ↦ r
    by_cases h : HasTwoRealizations dn
    · simp only [dn] at h ⊢
      simp only [h, ↓reduceIte]
      have hd : SimpleGraph.IsGraphical dn := (hasTwoRealizations_def dn ▸ h).1
      have hcard2 : 2 ≤ ((switchComplex dn).level (edgeCount dn)).card :=
        (hasTwoRealizations_def dn ▸ h).2
      have hnt : Nontrivial ((switchComplex dn).Level (edgeCount dn)) :=
        nontrivial_switchComplex_top_of_hasTwoRealizations h
      have hpure := isPureOfDim_switchComplex hd
      obtain ⟨hS_stoch, hS_rev, _⟩ := classicalSwitchChain_markov_props hd
      have hS_irr := isIrreducible_classicalSwitchChain h
      have hπ_prob := (switchComplex dn).isProbDist_faceProb hpure le_rfl
      have hlt1 := secondEigenvalue_lt_one_of_isIrreducible hS_stoch hS_irr hS_rev hπ_prob
      have hcard_ge1 : (1 : ℝ) ≤ (((switchComplex dn).level (edgeCount dn)).card : ℝ) := by
        exact_mod_cast (by omega : 1 ≤ ((switchComplex dn).level (edgeCount dn)).card)
      have hlog_nn : 0 ≤ Real.log (((switchComplex dn).level (edgeCount dn)).card : ℝ) :=
        Real.log_nonneg hcard_ge1
      exact div_nonneg (by linarith) (by linarith)
    · simp only [dn] at h ⊢
      simp [h]
  let M₀ : ℝ := ∑ n ∈ range N₀, smallVal n
  have hM₀_nn : 0 ≤ M₀ := sum_nonneg fun n _ ↦ hsmall_nn n
  let C : ℝ := max (C₁ * (r : ℝ) ^ 3) (M₀ + 1)
  have hC_pos : 0 < C := lt_of_lt_of_le (by positivity) (le_max_right _ _)
  refine ⟨C, hC_pos, ?_⟩
  intro V _ _ hd2
  let n := Fintype.card V
  have hr2_le_n : r + 2 ≤ n := add_two_le_card_of_hasTwoRealizations_regular hd2
  have hn5 : 5 ≤ n := by omega
  have hn_pos : 0 < (n : ℝ) := by positivity
  have hlog2_ge : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have hexp_le : Real.exp (1 / 2 : ℝ) ≤ 2 := by
      have h1 := Real.add_one_le_exp (- (1 / 2 : ℝ))
      have hprod : Real.exp (- (1 / 2 : ℝ)) * Real.exp (1 / 2 : ℝ) = 1 := by
        rw [← Real.exp_add]; norm_num
      linarith [mul_le_mul_of_nonneg_right h1 (Real.exp_pos (1 / 2 : ℝ)).le]
    have hl := Real.log_le_log (Real.exp_pos _) hexp_le
    rwa [Real.log_exp] at hl
  have hlogn_ge1 : (1 : ℝ) ≤ Real.log (n : ℝ) := by
    have h4_le_n : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 4 ≤ n)
    have hlog4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 * 2 by norm_num, Real.log_mul two_ne_zero two_ne_zero]; ring
    linarith [Real.log_le_log (by norm_num) h4_le_n]
  by_cases hn_lt : n < N₀
  · let eV : V ≃ Fin n := Fintype.equivFin V
    have hd2_fin : HasTwoRealizations (fun _ : Fin n ↦ r) :=
      (tvMixingTimeQuarter_congr_equiv eV.symm hd2).1
    have htv_eq :
        tvMixingTimeQuarter (classicalSwitchChain (fun _ : V ↦ r))
          ((switchComplex (fun _ : V ↦ r)).faceProb
            (edgeCount (fun _ : V ↦ r)) (edgeCount (fun _ : V ↦ r))) =
        tvMixingTimeQuarter (classicalSwitchChain (fun _ : Fin n ↦ r))
          ((switchComplex (fun _ : Fin n ↦ r)).faceProb
            (edgeCount (fun _ : Fin n ↦ r)) (edgeCount (fun _ : Fin n ↦ r))) :=
      (tvMixingTimeQuarter_congr_equiv eV hd2_fin).2
    rw [htv_eq]
    refine (tvMixingTimeQuarter_le_zero_step_salez hd2_fin).trans (EReal.coe_le_coe_iff.mpr ?_)
    have hval_eq :
        4 * (Real.log (((switchComplex (fun _ : Fin n ↦ r)).level
            (edgeCount (fun _ : Fin n ↦ r))).card : ℝ) + 1) /
          (1 - (classicalSwitchChain (fun _ : Fin n ↦ r)).secondEigenvalue) = smallVal n := by
      dsimp only [smallVal]; rw [ite_eq_left hd2_fin]
    have hle_M0 : smallVal n ≤ M₀ :=
      single_le_sum (fun k _ ↦ hsmall_nn k) (mem_range.mpr hn_lt)
    have hM0_le_C : M₀ ≤ C := (by linarith : M₀ ≤ M₀ + 1).trans (le_max_right _ _)
    have h1_le_nlogn : (1 : ℝ) ≤ (n : ℝ) * Real.log (n : ℝ) := by
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
      nlinarith
    calc _ = smallVal n := hval_eq
      _ ≤ M₀ := hle_M0
      _ ≤ C * 1 := by linarith
      _ ≤ C * ((n : ℝ) * Real.log (n : ℝ)) := mul_le_mul_of_nonneg_left h1_le_nlogn hC_pos.le
      _ = C * (n : ℝ) * Real.log (n : ℝ) := by ring
  · have hn_ge : N₀ ≤ n := not_lt.mp hn_lt
    have hn_ge_real : 2 * C₁ * (r : ℝ) ^ 7 ≤ (n : ℝ) := by
      have hlt_fl := Nat.lt_floor_add_one (2 * C₁ * (r : ℝ) ^ 7)
      have hn_r : (N₀ : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_ge
      dsimp [N₀] at hn_r
      push_cast at hn_r
      linarith
    let dV : V → ℕ := fun _ ↦ r
    have hd : SimpleGraph.IsGraphical dV := (hasTwoRealizations_def dV ▸ hd2).1
    have h2m_eq : 2 * edgeCount dV = n * r := by
      rw [two_mul_edgeCount hd]
      simp [dV, n, sum_const, smul_eq_mul]
    have hm_real : (edgeCount dV : ℝ) = (n : ℝ) * (r : ℝ) / 2 := by
      have h2r : (2 : ℝ) * (edgeCount dV : ℝ) = (n : ℝ) * (r : ℝ) := by exact_mod_cast h2m_eq
      linarith
    have hmax_eq : maxDegree dV = r := by
      have hV_ne : (univ : Finset V).Nonempty := card_pos.mp (by rw [card_univ]; omega)
      obtain ⟨v₀, _⟩ := hV_ne
      refine le_antisymm ?_ ?_
      · rw [maxDegree_def]; exact Finset.sup_le fun _ _ ↦ le_rfl
      · exact le_maxDegree dV v₀
    have hm_ge_C1 : C₁ * (maxDegree dV : ℝ) ^ 8 ≤ (edgeCount dV : ℝ) := by
      rw [hmax_eq, hm_real]
      have hr_pos : 0 < (r : ℝ) := by positivity
      have hmul := mul_le_mul_of_nonneg_right hn_ge_real hr_pos.le
      linarith [show 2 * C₁ * (r : ℝ) ^ 7 * (r : ℝ) = 2 * (C₁ * (r : ℝ) ^ 8) by ring]
    have hmix_V := hmix hd2 hm_ge_C1
    refine hmix_V.trans (EReal.coe_le_coe_iff.mpr ?_)
    rw [hmax_eq, hm_real]
    have hr_le_n : (r : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : r ≤ n)
    have hm_le_sq : (n : ℝ) * (r : ℝ) / 2 ≤ (n : ℝ) ^ 2 := by nlinarith
    have hm_pos : 0 < (n : ℝ) * (r : ℝ) / 2 := by positivity
    have hlog_le : Real.log ((n : ℝ) * (r : ℝ) / 2) ≤ 2 * Real.log (n : ℝ) := by
      calc Real.log ((n : ℝ) * (r : ℝ) / 2)
          ≤ Real.log ((n : ℝ) ^ 2) := Real.log_le_log hm_pos hm_le_sq
        _ = 2 * Real.log (n : ℝ) := by rw [Real.log_pow]; norm_num
    have hC1_le_C : C₁ * (r : ℝ) ^ 3 ≤ C := le_max_left _ _
    calc C₁ * (r : ℝ) ^ 2 * ((n : ℝ) * (r : ℝ) / 2) * Real.log ((n : ℝ) * (r : ℝ) / 2)
        ≤ C₁ * (r : ℝ) ^ 2 * ((n : ℝ) * (r : ℝ) / 2) * (2 * Real.log (n : ℝ)) :=
          mul_le_mul_of_nonneg_left hlog_le (by positivity)
      _ = (C₁ * (r : ℝ) ^ 3) * ((n : ℝ) * Real.log (n : ℝ)) := by ring
      _ ≤ C * ((n : ℝ) * Real.log (n : ℝ)) :=
          mul_le_mul_of_nonneg_right hC1_le_C (by positivity)
      _ = C * (n : ℝ) * Real.log (n : ℝ) := by ring

end CooperDyerGreenhill

/-! ### 3. Unconditional Joint Non-Vacuity Witnesses -/

section NonVacuity

private def k33BlockA : Finset (Sym2 (Fin 6)) :=
  {s(0, 3), s(0, 4), s(0, 5), s(1, 3), s(1, 4), s(1, 5), s(2, 3), s(2, 4), s(2, 5)}

private def k33BlockB : Finset (Sym2 (Fin 6)) :=
  {s(0, 2), s(0, 4), s(0, 5), s(1, 2), s(1, 4), s(1, 5), s(3, 2), s(3, 4), s(3, 5)}

private lemma k33Block_props :
    IsRealizationEdgeSet (fun _ : Fin 6 ↦ 3) k33BlockA ∧
      IsRealizationEdgeSet (fun _ : Fin 6 ↦ 3) k33BlockB ∧
      s((0 : Fin 6), 2) ∈ k33BlockB ∧ s((0 : Fin 6), 2) ∉ k33BlockA := by
  simp only [isRealizationEdgeSet_def, isLooplessEdgeSet_def, edgeSetDeg_def,
    k33BlockA, k33BlockB]
  refine ⟨⟨by decide, fun v ↦ by fin_cases v <;> decide⟩,
    ⟨by decide, fun v ↦ by fin_cases v <;> decide⟩, by decide, by decide⟩

private def matchingFourA : Finset (Sym2 (Fin 4)) := {s(0, 1), s(2, 3)}
private def matchingFourB : Finset (Sym2 (Fin 4)) := {s(0, 2), s(1, 3)}

private lemma matchingFour_props :
    IsRealizationEdgeSet (fun _ : Fin 4 ↦ 1) matchingFourA ∧
      IsRealizationEdgeSet (fun _ : Fin 4 ↦ 1) matchingFourB ∧
      s((0 : Fin 4), 2) ∈ matchingFourB ∧ s((0 : Fin 4), 2) ∉ matchingFourA := by
  simp only [isRealizationEdgeSet_def, isLooplessEdgeSet_def, edgeSetDeg_def,
    matchingFourA, matchingFourB]
  refine ⟨⟨by decide, fun v ↦ by fin_cases v <;> decide⟩,
    ⟨by decide, fun v ↦ by fin_cases v <;> decide⟩, by decide, by decide⟩

private def blockEmb {N k : ℕ} (i : Fin N) : Sym2 (Fin k) ↪ Sym2 (Fin N × Fin k) where
  toFun := Sym2.map (fun x ↦ (i, x))
  inj' := Sym2.map.injective fun _ _ h ↦ (Prod.mk.inj h).2

private lemma block_union_hasTwoRealizations {N k : ℕ} (r : ℕ) (hN : 1 ≤ N) (hk : 1 ≤ k)
    {B₁ B₂ : Finset (Sym2 (Fin k))}
    (hB₁ : IsRealizationEdgeSet (fun _ : Fin k ↦ r) B₁)
    (hB₂ : IsRealizationEdgeSet (fun _ : Fin k ↦ r) B₂)
    {e₀ : Sym2 (Fin k)} (he₀_in : e₀ ∈ B₂) (he₀_not : e₀ ∉ B₁) :
    HasTwoRealizations (fun _ : Fin N × Fin k ↦ r) ∧
      maxDegree (fun _ : Fin N × Fin k ↦ r) = r ∧
      2 * edgeCount (fun _ : Fin N × Fin k ↦ r) = N * k * r := by
  let i₀ : Fin N := ⟨0, by omega⟩
  let F₁ : Finset (Sym2 (Fin N × Fin k)) := univ.biUnion (fun i : Fin N ↦ B₁.map (blockEmb i))
  let F₂ : Finset (Sym2 (Fin N × Fin k)) :=
    univ.biUnion (fun i : Fin N ↦ (if i = i₀ then B₂ else B₁).map (blockEmb i))
  have hreal_block : ∀ (blk : Fin N → Finset (Sym2 (Fin k))),
      (∀ i, IsRealizationEdgeSet (fun _ : Fin k ↦ r) (blk i)) →
      IsRealizationEdgeSet (fun _ : Fin N × Fin k ↦ r)
        (univ.biUnion (fun i ↦ (blk i).map (blockEmb i))) := by
    intro blk hblk
    rw [isRealizationEdgeSet_def]
    refine ⟨?_, fun ⟨i, x⟩ ↦ ?_⟩
    · rw [isLooplessEdgeSet_def]
      intro e he
      obtain ⟨i, _, he_i⟩ := mem_biUnion.mp he
      obtain ⟨y, hy, rfl⟩ := mem_map.mp he_i
      obtain ⟨hl_i, _⟩ := isRealizationEdgeSet_def (fun _ : Fin k ↦ r) (blk i) ▸ hblk i
      induction y using Sym2.ind with
      | _ a b =>
        have hnd := (isLooplessEdgeSet_def (blk i) ▸ hl_i) s(a, b) hy
        rw [Sym2.mk_isDiag_iff] at hnd
        change ¬ (s((i, a), (i, b))).IsDiag
        rw [Sym2.mk_isDiag_iff]
        exact fun h ↦ hnd (Prod.mk.inj h).2
    · obtain ⟨_, hd_i⟩ := isRealizationEdgeSet_def (fun _ : Fin k ↦ r) (blk i) ▸ hblk i
      rw [edgeSetDeg_def]
      have hset : (univ.biUnion (fun j ↦ (blk j).map (blockEmb j))).filter
          (fun e ↦ (i, x) ∈ e) = ((blk i).filter (fun y ↦ x ∈ y)).map (blockEmb i) := by
        ext e; simp only [mem_filter, mem_biUnion, mem_univ, true_and, mem_map]
        refine ⟨?_, ?_⟩
        · rintro ⟨⟨j, y, hy, rfl⟩, hmem⟩
          induction y using Sym2.ind with
          | _ a b =>
            change (i, x) ∈ s((j, a), (j, b)) at hmem
            rcases Sym2.mem_iff.mp hmem with h1 | h2
            · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h1
              exact ⟨s(x, b), ⟨hy, Sym2.mem_mk_left x b⟩, rfl⟩
            · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h2
              exact ⟨s(a, x), ⟨hy, Sym2.mem_mk_right a x⟩, rfl⟩
        · rintro ⟨y, ⟨hy, hxy⟩, rfl⟩
          refine ⟨⟨i, y, hy, rfl⟩, ?_⟩
          induction y using Sym2.ind with
          | _ a b =>
            change (i, x) ∈ s((i, a), (i, b))
            rcases Sym2.mem_iff.mp hxy with rfl | rfl
            · exact Sym2.mem_mk_left _ _
            · exact Sym2.mem_mk_right _ _
      rw [hset, card_map, ← edgeSetDeg_def, hd_i x]
  have hF₁ : IsRealizationEdgeSet (fun _ : Fin N × Fin k ↦ r) F₁ :=
    hreal_block _ (fun _ ↦ hB₁)
  have hF₂ : IsRealizationEdgeSet (fun _ : Fin N × Fin k ↦ r) F₂ :=
    hreal_block _ (fun i ↦ by split_ifs; exacts [hB₂, hB₁])
  have hne : F₁ ≠ F₂ := fun heq ↦ by
    have hin2 : blockEmb i₀ e₀ ∈ F₂ :=
      mem_biUnion.mpr ⟨i₀, mem_univ i₀, by simp [he₀_in]⟩
    obtain ⟨j, _, hj⟩ := mem_biUnion.mp (heq.symm ▸ hin2)
    obtain ⟨y, hyB₁, hy_eq⟩ := mem_map.mp hj
    have hij : j = i₀ := by
      induction y using Sym2.ind with
      | _ a b =>
        induction e₀ using Sym2.ind with
        | _ c d₀ =>
          change s((j, a), (j, b)) = s((i₀, c), (i₀, d₀)) at hy_eq
          rcases Sym2.eq_iff.mp hy_eq with ⟨h1, _⟩ | ⟨h1, _⟩ <;> exact (Prod.mk.inj h1).1
    subst hij
    exact he₀_not ((blockEmb i₀).injective hy_eq ▸ hyB₁)
  have hd : SimpleGraph.IsGraphical (fun _ : Fin N × Fin k ↦ r) :=
    (isGraphical_iff_exists_realizationEdgeSet _).mpr ⟨F₁, hF₁⟩
  have hL₁ := (mem_switchComplex_level_top_iff hd F₁).mpr hF₁
  have hL₂ := (mem_switchComplex_level_top_iff hd F₂).mpr hF₂
  have hd2 : HasTwoRealizations (fun _ : Fin N × Fin k ↦ r) := by
    rw [hasTwoRealizations_def]
    refine ⟨hd, ?_⟩
    have hc := card_le_card (s := ({F₁, F₂} : Finset _))
      (fun x hx ↦ by rcases mem_insert.mp hx with rfl | hs; exacts [hL₁, mem_singleton.mp hs ▸ hL₂])
    rwa [card_pair hne] at hc
  have hmax : maxDegree (fun _ : Fin N × Fin k ↦ r) = r := by
    refine le_antisymm ?_ ?_
    · rw [maxDegree_def]; exact Finset.sup_le fun _ _ ↦ le_rfl
    · exact le_maxDegree (fun _ : Fin N × Fin k ↦ r)
        ((⟨0, by omega⟩ : Fin N), (⟨0, by omega⟩ : Fin k))
  have h2m : 2 * edgeCount (fun _ : Fin N × Fin k ↦ r) = N * k * r := by
    rw [two_mul_edgeCount hd]
    simp [sum_const, smul_eq_mul, Fintype.card_prod, Fintype.card_fin, mul_assoc]
  exact ⟨hd2, hmax, h2m⟩

/-- Unconditional $1$-regular non-vacuity witness: for every threshold $C \in \mathbb{R}$, there
exists a finite vertex set $V$ and degree sequence $d : V \to \mathbb{N}$ satisfying
`HasTwoRealizations d`, `maxDegree d = 1`, and $m \ge C \Delta^8$. -/
theorem joint_nonvacuity_switch_chains (C : ℝ) :
    ∃ (N : ℕ), 1 ≤ N ∧
      let d : Fin N × Fin 4 → ℕ := fun _ ↦ 1
      HasTwoRealizations d ∧
        maxDegree d = 1 ∧
        C * (maxDegree d : ℝ) ^ 8 ≤ (edgeCount d : ℝ) := by
  let N : ℕ := Nat.ceil (max C 1) + 1
  have hN1 : 1 ≤ N := by omega
  obtain ⟨hmA, hmB, hinB, hnotA⟩ := matchingFour_props
  obtain ⟨hd2, hmax, h2m⟩ :=
    block_union_hasTwoRealizations 1 hN1 (by omega) hmA hmB hinB hnotA
  refine ⟨N, hN1, hd2, hmax, ?_⟩
  rw [hmax]
  have hm_eq : edgeCount (fun _ : Fin N × Fin 4 ↦ 1) = 2 * N := by omega
  rw [hm_eq]
  have hceil : max C 1 ≤ (Nat.ceil (max C 1) : ℝ) := Nat.le_ceil _
  have hC_le : C ≤ max C 1 := le_max_left _ _
  have hN_r : (Nat.ceil (max C 1) : ℝ) + 1 = (N : ℝ) := by dsimp [N]; push_cast; rfl
  norm_num
  linarith [le_max_right C 1]

/-- Unconditional $3$-regular non-vacuity witness: for every threshold $C \in \mathbb{R}$, there
exists $N \ge 1$ such that the constant $3$-regular degree sequence on `Fin N × Fin 6` ($6 N$
vertices) simultaneously satisfies `3 ≤ 3`, `HasTwoRealizations d`, `maxDegree d = 3`, and
$m \ge C \Delta^8$, jointly instantiating both `cooper_dyer_greenhill` and `intro_mixing`. -/
theorem cubic_nonvacuity_switch_chains (C : ℝ) :
    ∃ (N : ℕ), 1 ≤ N ∧
      let d : Fin N × Fin 6 → ℕ := fun _ ↦ 3
      HasTwoRealizations d ∧
        maxDegree d = 3 ∧
        C * (maxDegree d : ℝ) ^ 8 ≤ (edgeCount d : ℝ) := by
  let N : ℕ := Nat.ceil (max C 1 * (3 : ℝ) ^ 8) + 1
  have hN1 : 1 ≤ N := by omega
  obtain ⟨hkA, hkB, hinB, hnotA⟩ := k33Block_props
  obtain ⟨hd2, hmax, h2m⟩ :=
    block_union_hasTwoRealizations 3 hN1 (by omega) hkA hkB hinB hnotA
  refine ⟨N, hN1, hd2, hmax, ?_⟩
  rw [hmax]
  have hm_eq : edgeCount (fun _ : Fin N × Fin 6 ↦ 3) = 9 * N := by omega
  rw [hm_eq]
  have hceil : max C 1 * (3 : ℝ) ^ 8 ≤ (Nat.ceil (max C 1 * (3 : ℝ) ^ 8) : ℝ) := Nat.le_ceil _
  have hC_le : C * (3 : ℝ) ^ 8 ≤ max C 1 * (3 : ℝ) ^ 8 :=
    mul_le_mul_of_nonneg_right (le_max_left C 1) (by positivity)
  have hN_r : (Nat.ceil (max C 1 * (3 : ℝ) ^ 8) : ℝ) + 1 = (N : ℝ) := by
    dsimp [N]; push_cast; rfl
  have hpos : 0 ≤ (Nat.ceil (max C 1 * (3 : ℝ) ^ 8) : ℝ) := by positivity
  push_cast
  linarith

end NonVacuity

end Papers.arxiv_2610_09506
