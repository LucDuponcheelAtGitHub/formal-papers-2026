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

public import Papers.arxiv_2601_00621.Defs

import Mathlib.Data.Fin.Tuple.Sort
import Papers.arxiv_2601_00621.MultipartiteWalkSeries
import Papers.arxiv_2601_00621.PathShiftLemmas
import Papers.arxiv_2601_00621.PlanarCycleSurgery
import Papers.arxiv_2601_00621.PlanarExtremalCandidates
import Papers.arxiv_2601_00621.PlanarJoinForest
import Papers.arxiv_2601_00621.PlanarSpanning

/-!
# Extremal $C_\ell$-Free Planar Graphs (Theorem 1.4)

This module completes the formalization of Theorem 1.4 (`\label{cycle-planar}`) of Wenqian Zhang's
*Some lemmas on spectral radius of graphs: including an application* (`arXiv:2601.00621v3`) under
standard Lean axioms:

- `Papers.«arxiv-2601.00621».exists_mem_spex_cycleFreePlanarFamily`: for `2 ≤ |V|` and `5 ≤ ℓ`,
  the spectral extremal family `spex (cycleFreePlanarFamily V ℓ)` is nonempty.
- `Papers.«arxiv-2601.00621».mem_spex_cycleFreePlanar_small_iff` and
  `Papers.«arxiv-2601.00621».spex_cycleFreePlanar_eq_small` (Case (i)): for `18 * 10^16 ≤ |V|`,
  `5 ≤ ℓ`, and `3 * ℓ < 2 * |V| + 5`, a graph `G : SimpleGraph V` maximizes the spectral radius in
  $\mathcal{G}_{V,\ell}$ if and only if it is isomorphic to `extremalGraphSmall |V| ℓ`.
- `Papers.«arxiv-2601.00621».mem_spex_cycleFreePlanar_large_iff` and
  `Papers.«arxiv-2601.00621».spex_cycleFreePlanar_eq_large` (Case (ii)): for `18 * 10^16 ≤ |V|`,
  `2 * |V| + 5 ≤ 3 * ℓ`, and `ℓ ≤ |V|`, a graph `G : SimpleGraph V` maximizes the spectral radius
  in $\mathcal{G}_{V,\ell}$ if and only if it is isomorphic to `extremalGraphLarge |V| ℓ`.
- Non-vacuity witness theorems (`exists_mem_spex_cycleFreePlanar_small_witness_zero`,
  `exists_mem_spex_cycleFreePlanar_small_witness_pos`,
  `exists_mem_spex_cycleFreePlanar_large_witness`) verifying joint inhabitation of all theorem
  hypotheses on concrete finite vertex types of order `≥ 1.8 * 10^17`.

## Main declarations

- `Papers.«arxiv-2601.00621».exists_mem_spex_cycleFreePlanarFamily`
- `Papers.«arxiv-2601.00621».mem_spex_cycleFreePlanar_small_iff`
- `Papers.«arxiv-2601.00621».spex_cycleFreePlanar_eq_small`
- `Papers.«arxiv-2601.00621».mem_spex_cycleFreePlanar_large_iff`
- `Papers.«arxiv-2601.00621».spex_cycleFreePlanar_eq_large`
- `Papers.«arxiv-2601.00621».exists_mem_spex_cycleFreePlanar_small_witness_zero`
- `Papers.«arxiv-2601.00621».exists_mem_spex_cycleFreePlanar_small_witness_pos`
- `Papers.«arxiv-2601.00621».exists_mem_spex_cycleFreePlanar_large_witness`

## Source correspondence

Corresponds to Section 1 (lines 138–144) and Section 4 (lines 627–672, `\label{cycle-planar}`) of
`Lemmas_on_spectral_radius.tex` (`arXiv:2601.00621v3`).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2601_00621

open SimpleGraph Finset

/-! ### 1. Transfer Helpers, Pairwise Cycle Criterion, and Path-Shift Wrappers -/

section SurgeryHelpers

private def mapEquivIso {W V : Type*} (H : SimpleGraph W) (e : W ≃ V) :
    H ≃g H.map e.toEmbedding where
  toEquiv := e
  map_rel_iff' := fun {a b} ↦ by
    rw [SimpleGraph.map_adj]
    constructor
    · rintro ⟨a', b', hab', ha', hb'⟩
      rw [e.toEmbedding.injective ha', e.toEmbedding.injective hb'] at hab'
      exact hab'
    · intro hab
      exact ⟨a, b, hab, rfl, rfl⟩

private lemma sigma_fin_mk_eq {ι : Type*} {f : ι → ℕ} {i j : ι} (hij : i = j)
    {a : Fin (f i)} {b : Fin (f j)} (hab : a.val = b.val) :
    (⟨i, a⟩ : Σ k, Fin (f k)) = ⟨j, b⟩ := by
  subst hij
  exact congrArg (Sigma.mk i) (Fin.ext hab)

private lemma sigmaSum_pathGraph_adj_iff {ι : Type*} {f : ι → ℕ} {i j : ι}
    {a : Fin (f i)} {b : Fin (f j)} :
    (SimpleGraph.sigmaSum fun k ↦ pathGraph (f k)).Adj ⟨i, a⟩ ⟨j, b⟩ ↔
      i = j ∧ (a.val + 1 = b.val ∨ b.val + 1 = a.val) := by
  rw [SimpleGraph.sigmaSum_adj]
  constructor
  · rintro ⟨h, hp⟩; dsimp only at h hp; cases h; exact ⟨rfl, pathGraph_adj.mp hp⟩
  · rintro ⟨rfl, hp⟩; exact ⟨rfl, pathGraph_adj.mpr hp⟩

private lemma disjointPaths_adj_iff_eq {t : ℕ} {K : Fin t → ℕ} {i j : Fin t}
    {a : Fin (K i)} {b : Fin (K j)} :
    (disjointPaths K).Adj ⟨i, a⟩ ⟨j, b⟩ ↔
      i = j ∧ (a.val + 1 = b.val ∨ b.val + 1 = a.val) := by
  rw [disjointPaths_adj]
  constructor
  · rintro ⟨h, hp⟩; dsimp only at h hp; cases h; exact ⟨rfl, pathGraph_adj.mp hp⟩
  · rintro ⟨rfl, hp⟩; exact ⟨rfl, pathGraph_adj.mpr hp⟩

private def isoPathGraphCast {a b : ℕ} (h : a = b) : pathGraph a ≃g pathGraph b := by
  subst h; exact Iso.refl

private def isoCopyPathCast {t₁ t₂ m₁ m₂ : ℕ} (ht : t₁ = t₂) (hm : m₁ = m₂) :
    copyPath t₁ m₁ ≃g copyPath t₂ m₂ := by
  subst ht; subst hm; exact Iso.refl

private def isoSmallZeroToDisjointPaths {t : ℕ} (ht : 4 ≤ t) {m : Fin t → ℕ} {c f : ℕ}
    (hm0 : m ⟨0, by omega⟩ = c) (hm_rest : ∀ i : Fin t, 1 ≤ i.val → m i = f) :
    ((pathGraph c ⊕g copyPath (t - 1) f) ⊕g pathGraph 0) ≃g disjointPaths m where
  toFun := fun
    | Sum.inl (Sum.inl x) => ⟨⟨0, by omega⟩, ⟨x.val, lt_of_lt_of_eq x.isLt hm0.symm⟩⟩
    | Sum.inl (Sum.inr ⟨j, y⟩) =>
        ⟨⟨j.val + 1, by have := j.isLt; omega⟩,
          ⟨y.val, lt_of_lt_of_eq y.isLt
            (hm_rest ⟨j.val + 1, by have := j.isLt; omega⟩ (by dsimp; omega)).symm⟩⟩
    | Sum.inr z => Fin.elim0 z
  invFun := fun ⟨i, x⟩ ↦
    if hi : i.val = 0 then
      Sum.inl (Sum.inl ⟨x.val, by
        have hieq : i = ⟨0, by omega⟩ := Fin.ext hi
        simpa [hieq, hm0] using x.isLt⟩)
    else
      Sum.inl (Sum.inr ⟨⟨i.val - 1, by have := i.isLt; omega⟩,
        ⟨x.val, lt_of_lt_of_eq x.isLt (hm_rest i (by omega))⟩⟩)
  left_inv := by
    rintro ((x | ⟨j, y⟩) | z)
    · simp
    · simp
    · exact Fin.elim0 z
  right_inv := by
    rintro ⟨i, x⟩
    have hi_lt := i.isLt
    by_cases hi : i.val = 0
    · dsimp only
      rw [dite_eq_left_of_eq_true (eq_true hi)]
      exact sigma_fin_mk_eq (Fin.ext (by dsimp; omega)) rfl
    · dsimp only
      rw [dite_eq_right_of_eq_false (eq_false hi)]
      exact sigma_fin_mk_eq (Fin.ext (by dsimp; omega)) rfl
  map_rel_iff' := by
    rintro ((x₁ | ⟨j₁, y₁⟩) | z₁) ((x₂ | ⟨j₂, y₂⟩) | z₂)
    · dsimp only; rw [disjointPaths_adj_iff_eq]; simp [pathGraph_adj]
    · dsimp only; rw [disjointPaths_adj_iff_eq]; simp [Fin.ext_iff]
    · exact Fin.elim0 z₂
    · dsimp only; rw [disjointPaths_adj_iff_eq]; simp [Fin.ext_iff]
    · dsimp only; rw [disjointPaths_adj_iff_eq]
      simp only [sum_adj, copyPath_def]
      rw [disjointPaths_adj_iff_eq]
      simp [Fin.ext_iff]
    · exact Fin.elim0 z₂
    · exact Fin.elim0 z₁
    · exact Fin.elim0 z₁
    · exact Fin.elim0 z₁

private def isoSmallPosToDisjointPaths {t : ℕ} (ht : 4 ≤ t) {m : Fin t → ℕ} {c f b : ℕ}
    (hm0 : m ⟨0, by omega⟩ = c)
    (hm_mid : ∀ i : Fin t, 1 ≤ i.val → i.val ≤ t - 2 → m i = f)
    (hm_last : m ⟨t - 1, by omega⟩ = b) :
    ((pathGraph c ⊕g copyPath (t - 2) f) ⊕g pathGraph b) ≃g disjointPaths m where
  toFun := fun
    | Sum.inl (Sum.inl x) => ⟨⟨0, by omega⟩, ⟨x.val, lt_of_lt_of_eq x.isLt hm0.symm⟩⟩
    | Sum.inl (Sum.inr ⟨j, y⟩) =>
        ⟨⟨j.val + 1, by have := j.isLt; omega⟩,
          ⟨y.val, lt_of_lt_of_eq y.isLt (hm_mid ⟨j.val + 1, by have := j.isLt; omega⟩
            (by dsimp; omega) (by have := j.isLt; dsimp; omega)).symm⟩⟩
    | Sum.inr z => ⟨⟨t - 1, by omega⟩, ⟨z.val, lt_of_lt_of_eq z.isLt hm_last.symm⟩⟩
  invFun := fun ⟨i, x⟩ ↦
    if h0 : i.val = 0 then
      Sum.inl (Sum.inl ⟨x.val, by
        have hieq : i = ⟨0, by omega⟩ := Fin.ext h0
        simpa [hieq, hm0] using x.isLt⟩)
    else if hle : i.val ≤ t - 2 then
      Sum.inl (Sum.inr ⟨⟨i.val - 1, by omega⟩,
        ⟨x.val, lt_of_lt_of_eq x.isLt (hm_mid i (by omega) hle)⟩⟩)
    else
      Sum.inr ⟨x.val, by
        have hieq : i = ⟨t - 1, by omega⟩ := Fin.ext (by have := i.isLt; dsimp; omega)
        simpa [hieq, hm_last] using x.isLt⟩
  left_inv := by
    rintro ((x | ⟨j, y⟩) | z)
    · simp
    · simp [show j.val + 1 ≤ t - 2 by have := j.isLt; omega]
    · dsimp only
      rw [dite_eq_right_of_eq_false (eq_false (by omega)),
        dite_eq_right_of_eq_false (eq_false (by omega))]
  right_inv := by
    rintro ⟨i, x⟩
    have hi_lt := i.isLt
    by_cases h0 : i.val = 0
    · dsimp only; rw [dite_eq_left_of_eq_true (eq_true h0)]
      exact sigma_fin_mk_eq (Fin.ext (by dsimp; omega)) rfl
    · by_cases hle : i.val ≤ t - 2
      · dsimp only
        rw [dite_eq_right_of_eq_false (eq_false h0), dite_eq_left_of_eq_true (eq_true hle)]
        exact sigma_fin_mk_eq (Fin.ext (by dsimp; omega)) rfl
      · dsimp only
        rw [dite_eq_right_of_eq_false (eq_false h0), dite_eq_right_of_eq_false (eq_false hle)]
        exact sigma_fin_mk_eq (Fin.ext (by dsimp; omega)) rfl
  map_rel_iff' := by
    rintro ((x₁ | ⟨j₁, y₁⟩) | z₁) ((x₂ | ⟨j₂, y₂⟩) | z₂) <;> dsimp only <;>
      rw [disjointPaths_adj_iff_eq]
    · simp [pathGraph_adj]
    · simp [Fin.ext_iff]
    · simp [Fin.ext_iff]; omega
    · simp [Fin.ext_iff]
    · simp only [sum_adj, copyPath_def]
      rw [disjointPaths_adj_iff_eq]
      simp [Fin.ext_iff]
    · simp [Fin.ext_iff]; have := j₁.isLt; omega
    · simp [Fin.ext_iff]; omega
    · simp [Fin.ext_iff]; have := j₂.isLt; omega
    · simp [pathGraph_adj]

/-- For `2 ≤ |V|` and `5 ≤ ℓ`, `spex (cycleFreePlanarFamily V ℓ)` is nonempty (witnessed by
maximizing `graphSpectralRadius` over the finite set `cycleFreePlanarFamily V ℓ`). -/
theorem exists_mem_spex_cycleFreePlanarFamily {V : Type*} [Fintype V] {ℓ : ℕ}
    (hn : 2 ≤ Fintype.card V) (hℓ : 5 ≤ ℓ) :
    (spex (cycleFreePlanarFamily V ℓ)).Nonempty := by
  classical
  let m := Fintype.card V - 2
  have hcard : Fintype.card (Fin 2 ⊕ Fin m) = Fintype.card V := by simp [m]; omega
  let e : (Fin 2 ⊕ Fin m) ≃ V := Fintype.equivOfCardEq hcard
  let K : SimpleGraph V := (completeBipartiteGraph (Fin 2) (Fin m)).map e.toEmbedding
  have eIso : completeBipartiteGraph (Fin 2) (Fin m) ≃g K := mapEquivIso _ e
  have hK_mem : K ∈ cycleFreePlanarFamily V ℓ :=
    mem_cycleFreePlanarFamily_iff.mpr
      ((Iso.isCycleFreePlanar_iff eIso).mp (isCycleFreePlanar_completeBipartiteGraph_fin2 hℓ))
  have _ : Finite (SimpleGraph V) :=
    Finite.of_injective (fun G : SimpleGraph V ↦ G.Adj) fun _ _ h ↦ SimpleGraph.ext h
  let S : Finset (SimpleGraph V) := (Set.toFinite (cycleFreePlanarFamily V ℓ)).toFinset
  have hKS : K ∈ S := (Set.Finite.mem_toFinset _).mpr hK_mem
  obtain ⟨G, hGS, hGmax⟩ := S.exists_max_image graphSpectralRadius ⟨K, hKS⟩
  refine ⟨G, mem_spex_iff.mpr ⟨(Set.Finite.mem_toFinset _).mp hGS, fun G' hG' ↦ ?_⟩⟩
  exact hGmax G' ((Set.Finite.mem_toFinset _).mpr hG')

private lemma not_lt_graphSpectralRadius_of_mem_spex {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} {ℓ : ℕ}
    (hG : G ∈ spex (cycleFreePlanarFamily V ℓ))
    (hcard : Fintype.card W = Fintype.card V)
    (hH : IsCycleFreePlanar ℓ H)
    (hlt : graphSpectralRadius G < graphSpectralRadius H) : False := by
  let e : W ≃ V := Fintype.equivOfCardEq hcard
  let H' : SimpleGraph V := H.map e.toEmbedding
  have eIso : H ≃g H' := mapEquivIso H e
  have hH'_mem : H' ∈ cycleFreePlanarFamily V ℓ :=
    mem_cycleFreePlanarFamily_iff.mpr ((Iso.isCycleFreePlanar_iff eIso).mp hH)
  have hle : graphSpectralRadius H' ≤ graphSpectralRadius G := (mem_spex_iff.mp hG).2 H' hH'_mem
  have heq : graphSpectralRadius H = graphSpectralRadius H' := Iso.graphSpectralRadius_eq eIso
  linarith

private lemma isCycleFreePlanar_joinK2_disjointPaths_of_pairwise {t ℓ : ℕ} {k : Fin t → ℕ}
    (hℓ : 3 ≤ ℓ) (h2 : ∃ i₀ i₁ : Fin t, i₀ ≠ i₁ ∧ 1 ≤ k i₀ ∧ 1 ≤ k i₁)
    (hpair : ∀ i j : Fin t, i ≠ j → k i + k j + 3 ≤ ℓ) :
    IsCycleFreePlanar ℓ (joinK2 (disjointPaths k)) := by
  classical
  let S : Finset (Fin t) := Finset.univ.filter fun i ↦ 1 ≤ k i
  obtain ⟨i₀, i₁, hi01, hk0, hk1⟩ := h2
  have hi₀ : i₀ ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk0⟩
  have hi₁ : i₁ ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk1⟩
  have hS_card : 2 ≤ S.card := by
    have hsub : ({i₀, i₁} : Finset (Fin t)) ⊆ S := fun x hx ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    simpa [Finset.card_pair hi01] using Finset.card_le_card hsub
  let t' := S.card
  let eS : Fin t' ≃ S := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  let σ : Equiv.Perm (Fin t') := Tuple.sortDesc fun a ↦ k (eS a).1
  let idx : Fin t' → Fin t := fun a ↦ (eS (σ a)).1
  have hidx_inj : Function.Injective idx := fun a b h ↦
    σ.injective (eS.injective (Subtype.ext h))
  let k' : Fin t' → ℕ := fun a ↦ k (idx a)
  have hanti' : Antitone k' := Tuple.antitone_sortDesc fun a ↦ k (eS a).1
  have hpos' : ∀ a : Fin t', 1 ≤ k' a := fun a ↦ (Finset.mem_filter.mp (eS (σ a)).2).2
  have hbound' : k' ⟨0, by omega⟩ + k' ⟨1, by omega⟩ + 3 ≤ ℓ := by
    have hne : idx ⟨0, by omega⟩ ≠ idx ⟨1, by omega⟩ := fun h ↦ by
      have := hidx_inj h
      simp [Fin.ext_iff] at this
    exact hpair _ _ hne
  let eD : disjointPaths k' ≃g disjointPaths k :=
    { toFun := fun p ↦ ⟨idx p.1, p.2⟩
      invFun := fun q ↦
        let hq : q.1 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, q.2.pos⟩
        let a := σ.symm (eS.symm ⟨q.1, hq⟩)
        ⟨a, ⟨q.2.val, by
          have hid : idx a = q.1 := by
            dsimp only [idx, a]
            rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
          dsimp only [k']
          rw [hid]
          exact q.2.isLt⟩⟩
      left_inv := fun ⟨a, x⟩ ↦ by
        have ha : σ.symm (eS.symm ⟨idx a,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.pos⟩⟩) = a := by
          apply hidx_inj
          dsimp only [idx]
          rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
        exact sigma_fin_mk_eq ha rfl
      right_inv := fun ⟨i, y⟩ ↦ by
        have hi : idx (σ.symm (eS.symm ⟨i,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, y.pos⟩⟩)) = i := by
          dsimp only [idx]
          rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
        exact sigma_fin_mk_eq hi rfl
      map_rel_iff' := by
        rintro ⟨a₁, x₁⟩ ⟨a₂, x₂⟩
        change (disjointPaths k).Adj ⟨idx a₁, x₁⟩ ⟨idx a₂, x₂⟩ ↔
          (disjointPaths k').Adj ⟨a₁, x₁⟩ ⟨a₂, x₂⟩
        rw [disjointPaths_adj_iff_eq, disjointPaths_adj_iff_eq, hidx_inj.eq_iff] }
  have hcfp' : IsCycleFreePlanar ℓ (joinK2 (disjointPaths k')) :=
    isCycleFreePlanar_iff.mpr ⟨isTopologicallyPlanar_joinK2_disjointPaths k',
      (joinK2_disjointPaths_cycleGraph_free_iff hS_card hanti' hpos' hℓ).mpr hbound'⟩
  exact (Iso.isCycleFreePlanar_iff (isoJoinK2 eD)).mp hcfp'

private def isoPairExtractToDisjointPaths {t : ℕ} (m k : Fin t → ℕ) {i₀ i₁ : Fin t}
    (h01 : i₀ ≠ i₁) (hagree : ∀ x : Fin t, x ≠ i₀ → x ≠ i₁ → k x = m x) :
    ((pathGraph (k i₀) ⊕g pathGraph (k i₁)) ⊕g
        SimpleGraph.sigmaSum (fun j : {x : Fin t // x ≠ i₀ ∧ x ≠ i₁} ↦ pathGraph (m j.1))) ≃g
      disjointPaths k where
  toFun := fun
    | Sum.inl (Sum.inl v) => ⟨i₀, v⟩
    | Sum.inl (Sum.inr v) => ⟨i₁, v⟩
    | Sum.inr ⟨j, v⟩ => ⟨j.1, ⟨v.val, lt_of_lt_of_eq v.isLt (hagree j.1 j.2.1 j.2.2).symm⟩⟩
  invFun := fun ⟨x, v⟩ ↦
    if h0 : x = i₀ then Sum.inl (Sum.inl ⟨v.val, lt_of_lt_of_eq v.isLt (congrArg k h0)⟩)
    else if h1 : x = i₁ then Sum.inl (Sum.inr ⟨v.val, lt_of_lt_of_eq v.isLt (congrArg k h1)⟩)
    else Sum.inr ⟨⟨x, h0, h1⟩, ⟨v.val, lt_of_lt_of_eq v.isLt (hagree x h0 h1)⟩⟩
  left_inv := by
    rintro ((v | v) | ⟨⟨x, hx0, hx1⟩, v⟩)
    · simp
    · simp [h01.symm]
    · simp [hx0, hx1]
  right_inv := by
    rintro ⟨x, v⟩
    by_cases h0 : x = i₀
    · dsimp only; rw [dite_eq_left_of_eq_true (eq_true h0)]
      exact sigma_fin_mk_eq h0.symm rfl
    · by_cases h1 : x = i₁
      · dsimp only
        rw [dite_eq_right_of_eq_false (eq_false h0), dite_eq_left_of_eq_true (eq_true h1)]
        exact sigma_fin_mk_eq h1.symm rfl
      · dsimp only
        rw [dite_eq_right_of_eq_false (eq_false h0), dite_eq_right_of_eq_false (eq_false h1)]
  map_rel_iff' := by
    rintro ((v₁ | v₁) | ⟨j₁, v₁⟩) ((v₂ | v₂) | ⟨j₂, v₂⟩) <;> dsimp only <;>
      rw [disjointPaths_adj_iff_eq]
    · simp [pathGraph_adj]
    · simp [h01]
    · simp [j₂.2.1.symm]
    · simp [h01.symm]
    · simp [pathGraph_adj]
    · simp [j₂.2.2.symm]
    · simp [j₁.2.1]
    · simp [j₁.2.2]
    · simp only [sum_adj]
      rw [sigmaSum_pathGraph_adj_iff]
      simp [Subtype.ext_iff]

private lemma graphSpectralRadius_joinK2_disjointPaths_inc_lt {t : ℕ} (m : Fin t → ℕ)
    {i₀ i₁ : Fin t} (h01 : i₀ ≠ i₁) (hm1 : 1 ≤ m i₁) (hle : m i₁ ≤ m i₀) :
    let k : Fin t → ℕ :=
      fun x ↦ if x = i₀ then m i₀ + 1 else if x = i₁ then m i₁ - 1 else m x
    graphSpectralRadius (joinK2 (disjointPaths m)) <
      graphSpectralRadius (joinK2 (disjointPaths k)) := by
  intro k
  let T := SimpleGraph.sigmaSum fun j : {x : Fin t // x ≠ i₀ ∧ x ≠ i₁} ↦ pathGraph (m j.1)
  let e₁ : joinK2 ((pathGraph ((m i₀ + 1) - 1) ⊕g pathGraph ((m i₁ - 1) + 1)) ⊕g T) ≃g
      joinK2 (disjointPaths m) := by
    have h0 : (m i₀ + 1) - 1 = m i₀ := Nat.add_sub_cancel _ _
    have h1 : (m i₁ - 1) + 1 = m i₁ := Nat.sub_add_cancel hm1
    exact isoJoinK2 ((Iso.sumCongr (Iso.sumCongr (isoPathGraphCast h0) (isoPathGraphCast h1))
      Iso.refl).trans (isoPairExtractToDisjointPaths m m h01 fun _ _ _ ↦ rfl))
  let e₂ : joinK2 ((pathGraph (m i₀ + 1) ⊕g pathGraph (m i₁ - 1)) ⊕g T) ≃g
      joinK2 (disjointPaths k) := by
    have hk0 : m i₀ + 1 = k i₀ := by simp [k]
    have hk1 : m i₁ - 1 = k i₁ := by simp [k, h01.symm]
    have hagree : ∀ x : Fin t, x ≠ i₀ → x ≠ i₁ → k x = m x := fun x hx0 hx1 ↦ by
      simp [k, hx0, hx1]
    exact isoJoinK2 ((Iso.sumCongr (Iso.sumCongr (isoPathGraphCast hk0) (isoPathGraphCast hk1))
      Iso.refl).trans (isoPairExtractToDisjointPaths m k h01 hagree))
  have hlt := graphSpectralRadius_join_pathShiftOne_lt (completeGraph (Fin 2)) T
    (n₁ := m i₀ + 1) (n₂ := m i₁ - 1) (by omega)
  simp_rw [← joinK2_def] at hlt
  rw [Iso.graphSpectralRadius_eq e₁, Iso.graphSpectralRadius_eq e₂] at hlt
  exact hlt

private def quadPartToFin {t : ℕ} (ht : 4 ≤ t) (m : Fin t → ℕ) {a₀ a₁ a₂ a₃ : ℕ} :
    ((((Fin a₀ ⊕ Fin a₁) ⊕ Fin a₂) ⊕ Fin a₃) ⊕
        (Σ j : {x : Fin t // 4 ≤ x.val}, Fin (m j.1))) → Fin t
  | Sum.inl (Sum.inl (Sum.inl (Sum.inl _))) => ⟨0, by omega⟩
  | Sum.inl (Sum.inl (Sum.inl (Sum.inr _))) => ⟨1, by omega⟩
  | Sum.inl (Sum.inl (Sum.inr _)) => ⟨2, by omega⟩
  | Sum.inl (Sum.inr _) => ⟨3, by omega⟩
  | Sum.inr ⟨j, _⟩ => j.1

private def quadPartVal {t : ℕ} {m : Fin t → ℕ} {a₀ a₁ a₂ a₃ : ℕ} :
    ((((Fin a₀ ⊕ Fin a₁) ⊕ Fin a₂) ⊕ Fin a₃) ⊕
        (Σ j : {x : Fin t // 4 ≤ x.val}, Fin (m j.1))) → ℕ
  | Sum.inl (Sum.inl (Sum.inl (Sum.inl v))) => v.val
  | Sum.inl (Sum.inl (Sum.inl (Sum.inr v))) => v.val
  | Sum.inl (Sum.inl (Sum.inr v)) => v.val
  | Sum.inl (Sum.inr v) => v.val
  | Sum.inr ⟨_, v⟩ => v.val

private lemma quadSum_adj_iff {t : ℕ} (ht : 4 ≤ t) (m : Fin t → ℕ) {a₀ a₁ a₂ a₃ : ℕ}
    (u v : (((Fin a₀ ⊕ Fin a₁) ⊕ Fin a₂) ⊕ Fin a₃) ⊕
      (Σ j : {x : Fin t // 4 ≤ x.val}, Fin (m j.1))) :
    ((((pathGraph a₀ ⊕g pathGraph a₁) ⊕g pathGraph a₂) ⊕g pathGraph a₃) ⊕g
        SimpleGraph.sigmaSum fun j : {x : Fin t // 4 ≤ x.val} ↦ pathGraph (m j.1)).Adj u v ↔
      quadPartToFin ht m u = quadPartToFin ht m v ∧
        (quadPartVal u + 1 = quadPartVal v ∨ quadPartVal v + 1 = quadPartVal u) := by
  rcases u with (((u | u) | u) | u) | ⟨j₁, u⟩ <;>
  rcases v with (((v | v) | v) | v) | ⟨j₂, v⟩ <;>
  simp only [sum_adj, quadPartToFin, quadPartVal, sigmaSum_pathGraph_adj_iff, pathGraph_adj,
    Fin.ext_iff, Subtype.ext_iff, true_and, false_iff, not_and, not_or]
  all_goals omega

private def isoQuadExtractToDisjointPaths {t : ℕ} (ht : 4 ≤ t) (m k : Fin t → ℕ)
    (hagree : ∀ x : Fin t, 4 ≤ x.val → k x = m x) :
    ((((pathGraph (k ⟨0, by omega⟩) ⊕g pathGraph (k ⟨1, by omega⟩)) ⊕g
        pathGraph (k ⟨2, by omega⟩)) ⊕g pathGraph (k ⟨3, by omega⟩)) ⊕g
        SimpleGraph.sigmaSum (fun j : {x : Fin t // 4 ≤ x.val} ↦ pathGraph (m j.1))) ≃g
      disjointPaths k where
  toFun := fun
    | Sum.inl (Sum.inl (Sum.inl (Sum.inl v))) => ⟨⟨0, by omega⟩, v⟩
    | Sum.inl (Sum.inl (Sum.inl (Sum.inr v))) => ⟨⟨1, by omega⟩, v⟩
    | Sum.inl (Sum.inl (Sum.inr v)) => ⟨⟨2, by omega⟩, v⟩
    | Sum.inl (Sum.inr v) => ⟨⟨3, by omega⟩, v⟩
    | Sum.inr ⟨j, v⟩ => ⟨j.1, ⟨v.val, lt_of_lt_of_eq v.isLt (hagree j.1 j.2).symm⟩⟩
  invFun := fun ⟨x, v⟩ ↦
    if h0 : x.val = 0 then
      Sum.inl (Sum.inl (Sum.inl (Sum.inl ⟨v.val, by
        have hx : x = ⟨0, by omega⟩ := Fin.ext h0; rw [← hx]; exact v.isLt⟩)))
    else if h1 : x.val = 1 then
      Sum.inl (Sum.inl (Sum.inl (Sum.inr ⟨v.val, by
        have hx : x = ⟨1, by omega⟩ := Fin.ext h1; rw [← hx]; exact v.isLt⟩)))
    else if h2 : x.val = 2 then
      Sum.inl (Sum.inl (Sum.inr ⟨v.val, by
        have hx : x = ⟨2, by omega⟩ := Fin.ext h2; rw [← hx]; exact v.isLt⟩))
    else if h3 : x.val = 3 then
      Sum.inl (Sum.inr ⟨v.val, by
        have hx : x = ⟨3, by omega⟩ := Fin.ext h3; rw [← hx]; exact v.isLt⟩)
    else
      Sum.inr ⟨⟨x, by omega⟩, ⟨v.val, lt_of_lt_of_eq v.isLt (hagree x (by omega))⟩⟩
  left_inv := by
    rintro ((((v | v) | v) | v) | ⟨⟨x, hx⟩, v⟩)
    · simp
    · simp
    · simp
    · simp
    · dsimp only
      rw [dite_eq_right_of_eq_false (eq_false (by omega)),
        dite_eq_right_of_eq_false (eq_false (by omega)),
        dite_eq_right_of_eq_false (eq_false (by omega)),
        dite_eq_right_of_eq_false (eq_false (by omega))]
  right_inv := by
    rintro ⟨x, v⟩
    by_cases h0 : x.val = 0
    · dsimp only; rw [dite_eq_left_of_eq_true (eq_true h0)]
      exact sigma_fin_mk_eq (Fin.ext (by dsimp; omega)) rfl
    · by_cases h1 : x.val = 1
      · dsimp only
        rw [dite_eq_right_of_eq_false (eq_false h0), dite_eq_left_of_eq_true (eq_true h1)]
        exact sigma_fin_mk_eq (Fin.ext (by dsimp; omega)) rfl
      · by_cases h2 : x.val = 2
        · dsimp only
          rw [dite_eq_right_of_eq_false (eq_false h0), dite_eq_right_of_eq_false (eq_false h1),
            dite_eq_left_of_eq_true (eq_true h2)]
          exact sigma_fin_mk_eq (Fin.ext (by dsimp; omega)) rfl
        · by_cases h3 : x.val = 3
          · dsimp only
            rw [dite_eq_right_of_eq_false (eq_false h0), dite_eq_right_of_eq_false (eq_false h1),
              dite_eq_right_of_eq_false (eq_false h2), dite_eq_left_of_eq_true (eq_true h3)]
            exact sigma_fin_mk_eq (Fin.ext (by dsimp; omega)) rfl
          · dsimp only
            rw [dite_eq_right_of_eq_false (eq_false h0), dite_eq_right_of_eq_false (eq_false h1),
              dite_eq_right_of_eq_false (eq_false h2), dite_eq_right_of_eq_false (eq_false h3)]
  map_rel_iff' := by
    intro u v
    rw [quadSum_adj_iff ht m u v]
    rcases u with (((u | u) | u) | u) | ⟨j₁, u⟩ <;>
    rcases v with (((v | v) | v) | v) | ⟨j₂, v⟩ <;>
    dsimp only <;>
    rw [disjointPaths_adj_iff_eq] <;>
    simp [quadPartToFin, quadPartVal, Fin.ext_iff]

private lemma graphSpectralRadius_joinK2_disjointPaths_shiftTwo_lt {t : ℕ} (ht : 4 ≤ t)
    (m : Fin t → ℕ) (hanti : Antitone m) (hpos : ∀ i : Fin t, 1 ≤ m i)
    (h12 : m ⟨1, by omega⟩ + 2 ≤ m ⟨0, by omega⟩) (hsize : 130 ≤ ∑ i : Fin t, m i) :
    let k : Fin t → ℕ := fun x ↦
      if x.val = 0 then m x - 1
      else if x.val = 1 then m x + 1
      else if x.val = 2 then m x + 1
      else if x.val = 3 then m x - 1
      else m x
    graphSpectralRadius (joinK2 (disjointPaths m)) <
      graphSpectralRadius (joinK2 (disjointPaths k)) := by
  intro k
  let T := SimpleGraph.sigmaSum fun j : {x : Fin t // 4 ≤ x.val} ↦ pathGraph (m j.1)
  let e₁ : joinK2 ((((pathGraph (m ⟨0, by omega⟩) ⊕g pathGraph (m ⟨1, by omega⟩)) ⊕g
        pathGraph (m ⟨2, by omega⟩)) ⊕g pathGraph (m ⟨3, by omega⟩)) ⊕g T) ≃g
      joinK2 (disjointPaths m) :=
    isoJoinK2 (isoQuadExtractToDisjointPaths ht m m fun _ _ ↦ rfl)
  let e₂ : joinK2 ((((pathGraph (m ⟨0, by omega⟩ - 1) ⊕g pathGraph (m ⟨1, by omega⟩ + 1)) ⊕g
        pathGraph (m ⟨2, by omega⟩ + 1)) ⊕g pathGraph (m ⟨3, by omega⟩ - 1)) ⊕g T) ≃g
      joinK2 (disjointPaths k) := by
    have hk0 : m ⟨0, by omega⟩ - 1 = k ⟨0, by omega⟩ := by simp [k]
    have hk1 : m ⟨1, by omega⟩ + 1 = k ⟨1, by omega⟩ := by simp [k]
    have hk2 : m ⟨2, by omega⟩ + 1 = k ⟨2, by omega⟩ := by simp [k]
    have hk3 : m ⟨3, by omega⟩ - 1 = k ⟨3, by omega⟩ := by simp [k]
    have hagree : ∀ x : Fin t, 4 ≤ x.val → k x = m x := fun x hx ↦ by
      simp [k, show x.val ≠ 0 by omega, show x.val ≠ 1 by omega, show x.val ≠ 2 by omega,
        show x.val ≠ 3 by omega]
    exact isoJoinK2 ((Iso.sumCongr (Iso.sumCongr (Iso.sumCongr (Iso.sumCongr
      (isoPathGraphCast hk0) (isoPathGraphCast hk1)) (isoPathGraphCast hk2))
      (isoPathGraphCast hk3)) Iso.refl).trans (isoQuadExtractToDisjointPaths ht m k hagree))
  have hcard_eq : Fintype.card (Σ j : {x : Fin t // 4 ≤ x.val}, Fin (m j.1)) +
      (m ⟨0, by omega⟩ + m ⟨1, by omega⟩ + m ⟨2, by omega⟩ + m ⟨3, by omega⟩) =
      ∑ i : Fin t, m i := by
    have heq := Fintype.card_congr (isoQuadExtractToDisjointPaths ht m m fun _ _ ↦ rfl).toEquiv
    simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_sigma] at heq ⊢
    omega
  have hlt := graphSpectralRadius_join_pathShiftTwo_lt (completeGraph (Fin 2)) T
    (n₁ := m ⟨0, by omega⟩) (n₂ := m ⟨1, by omega⟩) (n₃ := m ⟨2, by omega⟩)
    (n₄ := m ⟨3, by omega⟩) h12 (hanti (by simp [Fin.le_def]))
    (hanti (by simp [Fin.le_def])) (hpos ⟨3, by omega⟩) (by omega)
  simp_rw [← joinK2_def] at hlt
  rw [Iso.graphSpectralRadius_eq e₁, Iso.graphSpectralRadius_eq e₂] at hlt
  exact hlt

end SurgeryHelpers

/-! ### 2. Shared Structural Deductions for Extremal Decompositions -/

section SharedExtremalAnalysis

private lemma spex_disjointPaths_max_two_sum {V : Type*} [Fintype V] {G : SimpleGraph V}
    {ℓ t : ℕ} (ht : 3 ≤ t) (hn : 18 * 10 ^ 16 ≤ Fintype.card V) (hℓ : 5 ≤ ℓ)
    (hG : G ∈ spex (cycleFreePlanarFamily V ℓ)) {m : Fin t → ℕ}
    (eG : G ≃g joinK2 (disjointPaths m)) (hanti : Antitone m) (hpos : ∀ i : Fin t, 1 ≤ m i)
    (hm01 : m ⟨0, by omega⟩ + m ⟨1, by omega⟩ ≤ ℓ - 3)
    (hsum : ∑ i : Fin t, m i = Fintype.card V - 2) :
    m ⟨0, by omega⟩ + m ⟨1, by omega⟩ = ℓ - 3 := by
  by_contra hne
  have hlt_bound : m ⟨0, by omega⟩ + m ⟨1, by omega⟩ ≤ ℓ - 4 := by omega
  let i₀ : Fin t := ⟨0, by omega⟩
  let i₁ : Fin t := ⟨2, by omega⟩
  have h01 : i₀ ≠ i₁ := by simp [i₀, i₁, Fin.ext_iff]
  let k : Fin t → ℕ :=
    fun x ↦ if x = i₀ then m i₀ + 1 else if x = i₁ then m i₁ - 1 else m x
  have hsum_k : ∑ i : Fin t, k i = Fintype.card V - 2 := by
    have h0_mem : i₀ ∈ (Finset.univ : Finset (Fin t)) := Finset.mem_univ _
    have h1_mem : i₁ ∈ (Finset.univ : Finset (Fin t)).erase i₀ :=
      Finset.mem_erase.mpr ⟨h01.symm, Finset.mem_univ _⟩
    have hsplit_m := Finset.add_sum_erase (Finset.univ : Finset (Fin t)) m h0_mem
    have hsplit_m2 := Finset.add_sum_erase _ m h1_mem
    have hsplit_k := Finset.add_sum_erase (Finset.univ : Finset (Fin t)) k h0_mem
    have hsplit_k2 := Finset.add_sum_erase _ k h1_mem
    have hrest : ∑ x ∈ (Finset.univ.erase i₀).erase i₁, k x =
        ∑ x ∈ (Finset.univ.erase i₀).erase i₁, m x := by
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      have hx1 : x ≠ i₁ := (Finset.mem_erase.mp hx).1
      have hx0 : x ≠ i₀ := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
      simp [k, hx0, hx1]
    have hk0 : k i₀ = m i₀ + 1 := by simp [k]
    have hk1 : k i₁ = m i₁ - 1 := by simp [k, h01.symm]
    have hm1 := hpos i₁
    omega
  have hcard_k : Fintype.card (Fin 2 ⊕ (Σ i : Fin t, Fin (k i))) = Fintype.card V := by
    simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_sigma, hsum_k]
    omega
  have hk_two : ∃ a b : Fin t, a ≠ b ∧ 1 ≤ k a ∧ 1 ≤ k b := by
    have h10 : (⟨1, by omega⟩ : Fin t) ≠ i₀ := by simp [i₀, Fin.ext_iff]
    have h11 : (⟨1, by omega⟩ : Fin t) ≠ i₁ := by simp [i₁, Fin.ext_iff]
    refine ⟨i₀, ⟨1, by omega⟩, by simp [i₀, Fin.ext_iff], by simp [k], ?_⟩
    simpa [k, h10, h11] using hpos ⟨1, by omega⟩
  have hk_pair : ∀ i j : Fin t, i ≠ j → k i + k j + 3 ≤ ℓ := by
    intro i j hij
    have hle_side : ∀ x : Fin t, x ≠ i₀ → k x ≤ m ⟨1, by omega⟩ := fun x hx0 ↦ by
      have h1x : (⟨1, by omega⟩ : Fin t) ≤ x := Fin.le_iff_val_le_val.mpr (by
        have : x.val ≠ 0 := fun hv ↦ hx0 (Fin.ext hv)
        dsimp; omega)
      have hmx : m x ≤ m ⟨1, by omega⟩ := hanti h1x
      have hm_i1 : m i₁ ≤ m ⟨1, by omega⟩ :=
        hanti (Fin.le_iff_val_le_val.mpr (by dsimp [i₁]; omega))
      dsimp only [k]
      split_ifs with hx0' hx1'
      · exact absurd hx0' hx0
      · omega
      · exact hmx
    have hi0_bnd : k i₀ = m ⟨0, by omega⟩ + 1 := by simp [k]; rfl
    have h10 : m ⟨1, by omega⟩ ≤ m ⟨0, by omega⟩ :=
      hanti (Fin.le_iff_val_le_val.mpr (by dsimp; omega))
    by_cases hi : i = i₀
    · subst hi; have := hle_side j hij.symm; rw [hi0_bnd]; omega
    · by_cases hj : j = i₀
      · subst hj; have := hle_side i hi; rw [hi0_bnd]; omega
      · have h1 := hle_side i hi; have h2 := hle_side j hj; omega
  have hcfp_k : IsCycleFreePlanar ℓ (joinK2 (disjointPaths k)) :=
    isCycleFreePlanar_joinK2_disjointPaths_of_pairwise (by omega) hk_two hk_pair
  have hlt := graphSpectralRadius_joinK2_disjointPaths_inc_lt m h01 (hpos i₁)
    (hanti (Fin.le_iff_val_le_val.mpr (by dsimp [i₀, i₁]; omega)))
  rw [← Iso.graphSpectralRadius_eq eG] at hlt
  exact not_lt_graphSpectralRadius_of_mem_spex hG hcard_k hcfp_k hlt

private lemma spex_disjointPaths_head_diff_le_one {V : Type*} [Fintype V] {G : SimpleGraph V}
    {ℓ t : ℕ} (ht : 4 ≤ t) (hn : 18 * 10 ^ 16 ≤ Fintype.card V) (hℓ : 5 ≤ ℓ)
    (hG : G ∈ spex (cycleFreePlanarFamily V ℓ)) {m : Fin t → ℕ}
    (eG : G ≃g joinK2 (disjointPaths m)) (hanti : Antitone m) (hpos : ∀ i : Fin t, 1 ≤ m i)
    (hm01 : m ⟨0, by omega⟩ + m ⟨1, by omega⟩ = ℓ - 3)
    (hsum : ∑ i : Fin t, m i = Fintype.card V - 2) :
    m ⟨0, by omega⟩ = (ℓ - 2) / 2 ∧ m ⟨1, by omega⟩ = (ℓ - 3) / 2 := by
  have hdiff : m ⟨0, by omega⟩ ≤ m ⟨1, by omega⟩ + 1 := by
    by_contra hgt
    have h12 : m ⟨1, by omega⟩ + 2 ≤ m ⟨0, by omega⟩ := by omega
    let k : Fin t → ℕ := fun x ↦
      if x.val = 0 then m x - 1
      else if x.val = 1 then m x + 1
      else if x.val = 2 then m x + 1
      else if x.val = 3 then m x - 1
      else m x
    have hsum_k : ∑ i : Fin t, k i = Fintype.card V - 2 := by
      have hsplit : ∑ i : Fin t, (k i + (if i.val = 0 then 1 else if i.val = 3 then 1 else 0)) =
          ∑ i : Fin t, (m i + (if i.val = 1 then 1 else if i.val = 2 then 1 else 0)) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hmi := hpos i
        dsimp only [k]
        split_ifs <;> omega
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at hsplit
      have hs03 : (∑ i : Fin t, if i.val = 0 then 1 else if i.val = 3 then 1 else 0) = 2 := by
        let i0 : Fin t := ⟨0, by omega⟩
        let i3 : Fin t := ⟨3, by omega⟩
        have h03 : i0 ≠ i3 := by simp [i0, i3, Fin.ext_iff]
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i0),
          ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨h03.symm, Finset.mem_univ i3⟩)]
        have hz : ∑ x ∈ (Finset.univ.erase i0).erase i3,
            (if x.val = 0 then 1 else if x.val = 3 then 1 else 0) = 0 :=
          Finset.sum_eq_zero fun x hx ↦ by
            have hx3 : x.val ≠ 3 := fun hv ↦ (Finset.mem_erase.mp hx).1 (Fin.ext hv)
            have hx0 : x.val ≠ 0 := fun hv ↦
              (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1 (Fin.ext hv)
            simp [hx0, hx3]
        simp [i0, i3, hz]
      have hs12 : (∑ i : Fin t, if i.val = 1 then 1 else if i.val = 2 then 1 else 0) = 2 := by
        let i1 : Fin t := ⟨1, by omega⟩
        let i2 : Fin t := ⟨2, by omega⟩
        have h12' : i1 ≠ i2 := by simp [i1, i2, Fin.ext_iff]
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i1),
          ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨h12'.symm, Finset.mem_univ i2⟩)]
        have hz : ∑ x ∈ (Finset.univ.erase i1).erase i2,
            (if x.val = 1 then 1 else if x.val = 2 then 1 else 0) = 0 :=
          Finset.sum_eq_zero fun x hx ↦ by
            have hx2 : x.val ≠ 2 := fun hv ↦ (Finset.mem_erase.mp hx).1 (Fin.ext hv)
            have hx1 : x.val ≠ 1 := fun hv ↦
              (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1 (Fin.ext hv)
            simp [hx1, hx2]
        simp [i1, i2, hz]
      omega
    have hcard_k : Fintype.card (Fin 2 ⊕ (Σ i : Fin t, Fin (k i))) = Fintype.card V := by
      simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_sigma, hsum_k]
      omega
    have hk0 : k ⟨0, by omega⟩ = m ⟨0, by omega⟩ - 1 := by simp [k]
    have hk_two : ∃ a b : Fin t, a ≠ b ∧ 1 ≤ k a ∧ 1 ≤ k b := by
      refine ⟨⟨0, by omega⟩, ⟨1, by omega⟩, by simp [Fin.ext_iff], ?_, ?_⟩
      · rw [hk0]; have := hpos ⟨1, by omega⟩; omega
      · simp [k]
    have hk_pair : ∀ i j : Fin t, i ≠ j → k i + k j + 3 ≤ ℓ := by
      intro i j hij
      have hk_nz : ∀ x : Fin t, x.val ≠ 0 → k x ≤ m ⟨1, by omega⟩ + 1 := fun x hx0 ↦ by
        have h1x : m x ≤ m ⟨1, by omega⟩ :=
          hanti (Fin.le_iff_val_le_val.mpr (by dsimp; omega))
        dsimp only [k]
        split_ifs <;> omega
      have hm_le : m ⟨1, by omega⟩ + 1 ≤ m ⟨0, by omega⟩ - 1 := by omega
      by_cases hi0 : i.val = 0
      · have hi_eq : i = ⟨0, by omega⟩ := Fin.ext hi0
        have hj0 : j.val ≠ 0 := fun hv ↦ hij (hi_eq.trans (Fin.ext hv).symm)
        have := hk_nz j hj0
        rw [hi_eq, hk0]; omega
      · by_cases hj0 : j.val = 0
        · have hj_eq : j = ⟨0, by omega⟩ := Fin.ext hj0
          have := hk_nz i hi0
          rw [hj_eq, hk0]; omega
        · have := hk_nz i hi0; have := hk_nz j hj0; omega
    have hcfp_k : IsCycleFreePlanar ℓ (joinK2 (disjointPaths k)) :=
      isCycleFreePlanar_joinK2_disjointPaths_of_pairwise (by omega) hk_two hk_pair
    have hlt := graphSpectralRadius_joinK2_disjointPaths_shiftTwo_lt ht m hanti hpos h12
      (by omega : 130 ≤ ∑ i : Fin t, m i)
    rw [← Iso.graphSpectralRadius_eq eG] at hlt
    exact not_lt_graphSpectralRadius_of_mem_spex hG hcard_k hcfp_k hlt
  have hm10 : m ⟨1, by omega⟩ ≤ m ⟨0, by omega⟩ :=
    hanti (Fin.le_iff_val_le_val.mpr (by dsimp; omega))
  omega

private lemma spex_disjointPaths_middle_eq {V : Type*} [Fintype V] {G : SimpleGraph V}
    {ℓ t : ℕ} (ht : 4 ≤ t) (hℓ : 5 ≤ ℓ) (hG : G ∈ spex (cycleFreePlanarFamily V ℓ))
    {m : Fin t → ℕ} (eG : G ≃g joinK2 (disjointPaths m)) (hanti : Antitone m)
    (hpos : ∀ i : Fin t, 1 ≤ m i) (hm0 : m ⟨0, by omega⟩ = (ℓ - 2) / 2)
    (hm1 : m ⟨1, by omega⟩ = (ℓ - 3) / 2) (hsum : ∑ i : Fin t, m i = Fintype.card V - 2) :
    ∀ i : Fin t, 1 ≤ i.val → i.val ≤ t - 2 → m i = (ℓ - 3) / 2 := by
  have hcard2 : 2 ≤ Fintype.card V := by
    have hc := Fintype.card_congr eG.toEquiv
    simp only [Fintype.card_sum, Fintype.card_fin] at hc
    omega
  have hpen : m ⟨t - 2, by omega⟩ = (ℓ - 3) / 2 := by
    by_contra hne
    have hle_pen : m ⟨t - 2, by omega⟩ ≤ (ℓ - 3) / 2 := by
      have := hanti (Fin.le_iff_val_le_val.mpr (by dsimp; omega : (⟨1, by omega⟩ : Fin t).val ≤
        (⟨t - 2, by omega⟩ : Fin t).val))
      omega
    have hlt_pen : m ⟨t - 2, by omega⟩ < (ℓ - 3) / 2 := by omega
    let i₀ : Fin t := ⟨t - 2, by omega⟩
    let i₁ : Fin t := ⟨t - 1, by omega⟩
    have h01 : i₀ ≠ i₁ := by simp [i₀, i₁, Fin.ext_iff]; omega
    let k : Fin t → ℕ :=
      fun x ↦ if x = i₀ then m i₀ + 1 else if x = i₁ then m i₁ - 1 else m x
    have hsum_k : ∑ i : Fin t, k i = Fintype.card V - 2 := by
      have h0_mem : i₀ ∈ (Finset.univ : Finset (Fin t)) := Finset.mem_univ _
      have h1_mem : i₁ ∈ (Finset.univ : Finset (Fin t)).erase i₀ :=
        Finset.mem_erase.mpr ⟨h01.symm, Finset.mem_univ _⟩
      have hsplit_m := Finset.add_sum_erase (Finset.univ : Finset (Fin t)) m h0_mem
      have hsplit_m2 := Finset.add_sum_erase _ m h1_mem
      have hsplit_k := Finset.add_sum_erase (Finset.univ : Finset (Fin t)) k h0_mem
      have hsplit_k2 := Finset.add_sum_erase _ k h1_mem
      have hrest : ∑ x ∈ (Finset.univ.erase i₀).erase i₁, k x =
          ∑ x ∈ (Finset.univ.erase i₀).erase i₁, m x := by
        refine Finset.sum_congr rfl fun x hx ↦ ?_
        have hx1 : x ≠ i₁ := (Finset.mem_erase.mp hx).1
        have hx0 : x ≠ i₀ := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
        simp [k, hx0, hx1]
      have hk0 : k i₀ = m i₀ + 1 := by simp [k]
      have hk1 : k i₁ = m i₁ - 1 := by simp [k, h01.symm]
      have hm_last := hpos i₁
      omega
    have hcard_k : Fintype.card (Fin 2 ⊕ (Σ i : Fin t, Fin (k i))) = Fintype.card V := by
      simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_sigma, hsum_k]
      omega
    have hk_two : ∃ a b : Fin t, a ≠ b ∧ 1 ≤ k a ∧ 1 ≤ k b := by
      refine ⟨⟨0, by omega⟩, ⟨1, by omega⟩, by simp [Fin.ext_iff], ?_, ?_⟩
      · have hne0 : (⟨0, by omega⟩ : Fin t) ≠ i₀ := by simp [i₀, Fin.ext_iff]; omega
        have hne1 : (⟨0, by omega⟩ : Fin t) ≠ i₁ := by simp [i₁, Fin.ext_iff]; omega
        simpa [k, hne0, hne1] using hpos ⟨0, by omega⟩
      · have hne0 : (⟨1, by omega⟩ : Fin t) ≠ i₀ := by simp [i₀, Fin.ext_iff]; omega
        have hne1 : (⟨1, by omega⟩ : Fin t) ≠ i₁ := by simp [i₁, Fin.ext_iff]; omega
        simpa [k, hne0, hne1] using hpos ⟨1, by omega⟩
    have hk_pair : ∀ i j : Fin t, i ≠ j → k i + k j + 3 ≤ ℓ := by
      intro i j hij
      have hle_nz : ∀ x : Fin t, x.val ≠ 0 → k x ≤ (ℓ - 3) / 2 := fun x hx0 ↦ by
        have h1x : m x ≤ m ⟨1, by omega⟩ :=
          hanti (Fin.le_iff_val_le_val.mpr (by dsimp; omega))
        have hi0_eq : m i₀ = m ⟨t - 2, by omega⟩ := rfl
        have hm_i1 : m i₁ ≤ m ⟨1, by omega⟩ :=
          hanti (Fin.le_iff_val_le_val.mpr (by dsimp [i₁]; omega))
        dsimp only [k]
        split_ifs <;> omega
      have hk0 : k ⟨0, by omega⟩ = (ℓ - 2) / 2 := by
        have hne0 : (⟨0, by omega⟩ : Fin t) ≠ i₀ := by simp [i₀, Fin.ext_iff]; omega
        have hne1 : (⟨0, by omega⟩ : Fin t) ≠ i₁ := by simp [i₁, Fin.ext_iff]; omega
        simp [k, hne0, hne1, hm0]
      by_cases hi0 : i.val = 0
      · have hi_eq : i = ⟨0, by omega⟩ := Fin.ext hi0
        have hj0 : j.val ≠ 0 := fun hv ↦ hij (hi_eq.trans (Fin.ext hv).symm)
        have := hle_nz j hj0
        rw [hi_eq, hk0]; omega
      · by_cases hj0 : j.val = 0
        · have hj_eq : j = ⟨0, by omega⟩ := Fin.ext hj0
          have := hle_nz i hi0
          rw [hj_eq, hk0]; omega
        · have := hle_nz i hi0; have := hle_nz j hj0; omega
    have hcfp_k : IsCycleFreePlanar ℓ (joinK2 (disjointPaths k)) :=
      isCycleFreePlanar_joinK2_disjointPaths_of_pairwise (by omega) hk_two hk_pair
    have hlt := graphSpectralRadius_joinK2_disjointPaths_inc_lt m h01 (hpos i₁)
      (hanti (Fin.le_iff_val_le_val.mpr (by dsimp [i₀, i₁]; omega : i₀.val ≤ i₁.val)))
    rw [← Iso.graphSpectralRadius_eq eG] at hlt
    exact not_lt_graphSpectralRadius_of_mem_spex hG hcard_k hcfp_k hlt
  intro i hi1 hi2
  have h1 : m i ≤ m ⟨1, by omega⟩ := hanti (Fin.le_iff_val_le_val.mpr hi1)
  have h2 : m ⟨t - 2, by omega⟩ ≤ m i := hanti (Fin.le_iff_val_le_val.mpr hi2)
  omega

end SharedExtremalAnalysis

/-! ### 3. Main Characterization Theorem (`\label{cycle-planar}`) and Non-Vacuity Witnesses -/

section MainTheorem

private lemma mem_spex_cycleFreePlanar_small_fwd {V : Type*} [Fintype V] {G : SimpleGraph V}
    {ℓ : ℕ} (hn : 18 * 10 ^ 16 ≤ Fintype.card V) (hℓ : 5 ≤ ℓ)
    (hcase : 3 * ℓ < 2 * Fintype.card V + 5)
    (hG : G ∈ spex (cycleFreePlanarFamily V ℓ)) :
    Nonempty (G ≃g extremalGraphSmall (Fintype.card V) ℓ) := by
  have hℓn : ℓ ≤ Fintype.card V := by omega
  obtain ⟨t, m, eG, ht3, hanti, hpos, hm01_le, hsum_n2⟩ :=
    exists_iso_joinK2_disjointPaths_of_mem_spex hn hℓ hℓn hG
  have hm01 : m ⟨0, by omega⟩ + m ⟨1, by omega⟩ = ℓ - 3 :=
    spex_disjointPaths_max_two_sum ht3 hn hℓ hG eG hanti hpos hm01_le hsum_n2
  have ht4 : 4 ≤ t := by
    by_contra ht_lt
    have ht_eq : t = 3 := by omega
    subst ht_eq
    rw [Fin.sum_univ_three] at hsum_n2
    have hm10 : m 1 ≤ m 0 := hanti (by decide)
    have hm21 : m 2 ≤ m 1 := hanti (by decide)
    have hm0_eq' : m ⟨0, by omega⟩ = m 0 := rfl
    have hm1_eq' : m ⟨1, by omega⟩ = m 1 := rfl
    omega
  obtain ⟨hm0, hm1⟩ := spex_disjointPaths_head_diff_le_one ht4 hn hℓ hG eG hanti hpos hm01 hsum_n2
  have hmid := spex_disjointPaths_middle_eq ht4 hℓ hG eG hanti hpos hm0 hm1 hsum_n2
  let c := (ℓ - 2) / 2
  let f := (ℓ - 3) / 2
  let last := m ⟨t - 1, by omega⟩
  have hsum_exact : Fintype.card V - 2 = c + (t - 2) * f + last := by
    let i0 : Fin t := ⟨0, by omega⟩
    let ilast : Fin t := ⟨t - 1, by omega⟩
    have h0_last : i0 ≠ ilast := by simp [i0, ilast, Fin.ext_iff]; omega
    have hs := Finset.add_sum_erase (Finset.univ : Finset (Fin t)) m (Finset.mem_univ i0)
    have hs2 := Finset.add_sum_erase _ m
      (Finset.mem_erase.mpr ⟨h0_last.symm, Finset.mem_univ ilast⟩)
    let M : Finset (Fin t) := (Finset.univ.erase i0).erase ilast
    have hM_eq : ∑ i ∈ M, m i = M.card * f := by
      calc ∑ i ∈ M, m i = ∑ _i ∈ M, f := by
            refine Finset.sum_congr rfl fun i hi ↦ ?_
            have hil : i ≠ ilast := (Finset.mem_erase.mp hi).1
            have hi0 : i ≠ i0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
            have hi_lt := i.isLt
            exact hmid i (Nat.pos_of_ne_zero fun h ↦ hi0 (Fin.ext h))
              (by have : i.val ≠ t - 1 := fun h ↦ hil (Fin.ext h); omega)
        _ = M.card * f := by rw [Finset.sum_const, smul_eq_mul]
    have hM_card : M.card = t - 2 := by
      dsimp only [M]
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨h0_last.symm, Finset.mem_univ ilast⟩),
        Finset.card_erase_of_mem (Finset.mem_univ i0), Finset.card_univ, Fintype.card_fin]
      omega
    rw [← hs2, hM_eq, hM_card, hsum_n2] at hs
    have hi0_eq : m i0 = c := hm0
    have hilast_eq : m ilast = last := rfl
    rw [hi0_eq, hilast_eq] at hs
    omega
  have hf_pos : 0 < f := by dsimp [f]; omega
  have hcf : c + f = ℓ - 3 := by dsimp [c, f]; omega
  have hrem_eq : Fintype.card V - ℓ + 1 = (t - 3) * f + last := by
    have ht_mul : (t - 2) * f = f + (t - 3) * f := by
      rw [show t - 2 = 1 + (t - 3) by omega, add_mul, one_mul]
    omega
  have hlast_pos : 1 ≤ last := hpos ⟨t - 1, by omega⟩
  have hlast_le : last ≤ f := by
    have h1last := hanti (Fin.le_iff_val_le_val.mpr (by dsimp; omega : (⟨1, by omega⟩ : Fin t).val ≤
      (⟨t - 1, by omega⟩ : Fin t).val))
    have hlast_eq' : last = m ⟨t - 1, by omega⟩ := rfl
    omega
  by_cases hlast_eq : last = f
  · have hdiv_eq : (Fintype.card V - ℓ + 1) / f = t - 2 := by
      rw [hrem_eq, hlast_eq, show (t - 3) * f + f = (t - 2) * f by
        rw [show t - 2 = (t - 3) + 1 by omega, add_mul, one_mul]]
      exact Nat.mul_div_left (t - 2) hf_pos
    have hmod_eq : (Fintype.card V - ℓ + 1) % f = 0 := by
      rw [hrem_eq, hlast_eq, show (t - 3) * f + f = (t - 2) * f by
        rw [show t - 2 = (t - 3) + 1 by omega, add_mul, one_mul]]
      exact Nat.mul_mod_left (t - 2) f
    have ha_eq : (Fintype.card V - ℓ + 1) / f + 1 = t - 1 := by omega
    have hm_rest : ∀ i : Fin t, 1 ≤ i.val → m i = f := fun i hi ↦ by
      by_cases hle : i.val ≤ t - 2
      · exact hmid i hi hle
      · have : i = ⟨t - 1, by omega⟩ := Fin.ext (by have := i.isLt; dsimp; omega)
        rw [this]; exact hlast_eq
    let ePath : disjointPaths m ≃g ((pathGraph c ⊕g copyPath (t - 1) f) ⊕g pathGraph 0) :=
      (isoSmallZeroToDisjointPaths ht4 hm0 hm_rest).symm
    let eCast : joinK2 ((pathGraph c ⊕g copyPath (t - 1) f) ⊕g pathGraph 0) ≃g
        extremalGraphSmall (Fintype.card V) ℓ := by
      rw [extremalGraphSmall_def]
      exact isoJoinK2 (Iso.sumCongr
        (Iso.sumCongr Iso.refl (isoCopyPathCast ha_eq.symm rfl))
        (isoPathGraphCast hmod_eq.symm))
    exact ⟨eG.trans ((isoJoinK2 ePath).trans eCast)⟩
  · have hlast_lt : last < f := by omega
    have hdiv_eq : (Fintype.card V - ℓ + 1) / f = t - 3 := by
      rw [hrem_eq, add_comm, Nat.add_mul_div_right _ _ hf_pos, Nat.div_eq_of_lt hlast_lt, zero_add]
    have hmod_eq : (Fintype.card V - ℓ + 1) % f = last := by
      rw [hrem_eq, add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlast_lt]
    have ha_eq : (Fintype.card V - ℓ + 1) / f + 1 = t - 2 := by omega
    let ePath : disjointPaths m ≃g ((pathGraph c ⊕g copyPath (t - 2) f) ⊕g pathGraph last) :=
      (isoSmallPosToDisjointPaths ht4 hm0 hmid rfl).symm
    let eCast : joinK2 ((pathGraph c ⊕g copyPath (t - 2) f) ⊕g pathGraph last) ≃g
        extremalGraphSmall (Fintype.card V) ℓ := by
      rw [extremalGraphSmall_def]
      exact isoJoinK2 (Iso.sumCongr
        (Iso.sumCongr Iso.refl (isoCopyPathCast ha_eq.symm rfl))
        (isoPathGraphCast hmod_eq.symm))
    exact ⟨eG.trans ((isoJoinK2 ePath).trans eCast)⟩

/-- **Theorem 1.4, Case (i) (`\label{cycle-planar}`)**: for `|V| ≥ 1.8 × 10^{17}` and
`5 ≤ ℓ < (2 |V| + 5) / 3`, a graph `G : SimpleGraph V` belongs to `spex (cycleFreePlanarFamily V ℓ)`
if and only if `G` is isomorphic to `extremalGraphSmall (Fintype.card V) ℓ`. -/
theorem mem_spex_cycleFreePlanar_small_iff {V : Type*} [Fintype V] {G : SimpleGraph V} {ℓ : ℕ}
    (hn : 18 * 10 ^ 16 ≤ Fintype.card V) (hℓ : 5 ≤ ℓ) (hcase : 3 * ℓ < 2 * Fintype.card V + 5) :
    G ∈ spex (cycleFreePlanarFamily V ℓ) ↔
      Nonempty (G ≃g extremalGraphSmall (Fintype.card V) ℓ) := by
  refine ⟨mem_spex_cycleFreePlanar_small_fwd hn hℓ hcase, ?_⟩
  rintro ⟨e⟩
  have hcfp : G ∈ cycleFreePlanarFamily V ℓ :=
    mem_cycleFreePlanarFamily_iff.mpr
      ((Iso.isCycleFreePlanar_iff e).mpr (isCycleFreePlanar_extremalGraphSmall hℓ hcase))
  obtain ⟨G₀, hG₀⟩ :=
    exists_mem_spex_cycleFreePlanarFamily (le_trans (by decide : 2 ≤ 18 * 10 ^ 16) hn) hℓ
  obtain ⟨e₀⟩ := mem_spex_cycleFreePlanar_small_fwd hn hℓ hcase hG₀
  have hρ : graphSpectralRadius G = graphSpectralRadius G₀ :=
    Iso.graphSpectralRadius_eq (e.trans e₀.symm)
  refine mem_spex_iff.mpr ⟨hcfp, fun G' hG' ↦ ?_⟩
  exact ((mem_spex_iff.mp hG₀).2 G' hG').trans_eq hρ.symm

/-- Set-equality form of Theorem 1.4, Case (i) (`\label{cycle-planar}`):
`spex (cycleFreePlanarFamily V ℓ)` equals the isomorphism class of
`extremalGraphSmall (Fintype.card V) ℓ`. -/
theorem spex_cycleFreePlanar_eq_small (V : Type*) [Fintype V] {ℓ : ℕ}
    (hn : 18 * 10 ^ 16 ≤ Fintype.card V) (hℓ : 5 ≤ ℓ) (hcase : 3 * ℓ < 2 * Fintype.card V + 5) :
    spex (cycleFreePlanarFamily V ℓ) =
      {G : SimpleGraph V | Nonempty (G ≃g extremalGraphSmall (Fintype.card V) ℓ)} :=
  Set.ext fun _ ↦ mem_spex_cycleFreePlanar_small_iff hn hℓ hcase

private lemma mem_spex_cycleFreePlanar_large_fwd {V : Type*} [Fintype V] {G : SimpleGraph V}
    {ℓ : ℕ} (hn : 18 * 10 ^ 16 ≤ Fintype.card V) (hcase : 2 * Fintype.card V + 5 ≤ 3 * ℓ)
    (hℓn : ℓ ≤ Fintype.card V) (hG : G ∈ spex (cycleFreePlanarFamily V ℓ)) :
    Nonempty (G ≃g extremalGraphLarge (Fintype.card V) ℓ) := by
  have hℓ : 5 ≤ ℓ := by omega
  obtain ⟨t, m, eG, ht3, hanti, hpos, hm01_le, hsum_n2⟩ :=
    exists_iso_joinK2_disjointPaths_of_mem_spex hn hℓ hℓn hG
  have hm01 : m ⟨0, by omega⟩ + m ⟨1, by omega⟩ = ℓ - 3 :=
    spex_disjointPaths_max_two_sum ht3 hn hℓ hG eG hanti hpos hm01_le hsum_n2
  have ht_eq : t = 3 := by
    by_contra ht_ne
    have ht4 : 4 ≤ t := by omega
    obtain ⟨hm0, hm1⟩ := spex_disjointPaths_head_diff_le_one ht4 hn hℓ hG eG hanti hpos hm01 hsum_n2
    have hmid := spex_disjointPaths_middle_eq ht4 hℓ hG eG hanti hpos hm0 hm1 hsum_n2
    have hm2 : m ⟨2, by omega⟩ = (ℓ - 3) / 2 :=
      hmid ⟨2, by omega⟩ (by dsimp; omega) (by dsimp; omega)
    have hm3 : 1 ≤ m ⟨3, by omega⟩ := hpos ⟨3, by omega⟩
    have hge : m ⟨0, by omega⟩ + m ⟨1, by omega⟩ + m ⟨2, by omega⟩ + m ⟨3, by omega⟩ ≤
        ∑ i : Fin t, m i := by
      let S4 : Finset (Fin t) := {⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩}
      have h0n : (⟨0, by omega⟩ : Fin t) ∉ ({⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩} :
          Finset (Fin t)) := by simp [Fin.ext_iff]
      have h1n : (⟨1, by omega⟩ : Fin t) ∉ ({⟨2, by omega⟩, ⟨3, by omega⟩} :
          Finset (Fin t)) := by simp [Fin.ext_iff]
      have h2n : (⟨2, by omega⟩ : Fin t) ∉ ({⟨3, by omega⟩} : Finset (Fin t)) := by
        simp [Fin.ext_iff]
      have hsum4 : ∑ i ∈ S4, m i =
          m ⟨0, by omega⟩ + m ⟨1, by omega⟩ + m ⟨2, by omega⟩ + m ⟨3, by omega⟩ := by
        simp only [S4, Finset.sum_insert h0n, Finset.sum_insert h1n, Finset.sum_insert h2n,
          Finset.sum_singleton]
        omega
      rw [← hsum4]
      exact Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
    omega
  subst ht_eq
  have hm0_eq' : m ⟨0, by omega⟩ = m 0 := rfl
  have hm1_eq' : m ⟨1, by omega⟩ = m 1 := rfl
  have hfin3 : ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2 := fun x ↦ by
    rcases x with ⟨v, hv⟩
    rcases (by omega : v = 0 ∨ v = 1 ∨ v = 2) with rfl | rfl | rfl <;> simp
  have hm12 : m 1 = m 2 := by
    by_contra hne
    have hm12_le : m 2 ≤ m 1 := hanti (by decide)
    have hstep : m 2 + 1 ≤ m 1 := by omega
    let k : Fin 3 → ℕ := fun x ↦ if x = 0 then m 0 + 1 else if x = 1 then m 1 - 1 else m x
    have hk0 : k 0 = m 0 + 1 := by simp [k]
    have hk1 : k 1 = m 1 - 1 := by simp [k]
    have hk2 : k 2 = m 2 := by simp [k]
    have hsum_k : ∑ i : Fin 3, k i = Fintype.card V - 2 := by
      rw [Fin.sum_univ_three] at hsum_n2 ⊢
      have hm1_pos : 1 ≤ m 1 := hpos 1
      rw [hk0, hk1, hk2]
      omega
    have hcard_k : Fintype.card (Fin 2 ⊕ (Σ i : Fin 3, Fin (k i))) = Fintype.card V := by
      simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_sigma, hsum_k]
      omega
    have hk_two : ∃ a b : Fin 3, a ≠ b ∧ 1 ≤ k a ∧ 1 ≤ k b :=
      ⟨0, 2, by decide, by rw [hk0]; omega, by rw [hk2]; exact hpos 2⟩
    have hk_pair : ∀ i j : Fin 3, i ≠ j → k i + k j + 3 ≤ ℓ := by
      intro i j hij
      have h10 : m 1 ≤ m 0 := hanti (by decide)
      have hm1_pos : 1 ≤ m 1 := hpos 1
      rcases hfin3 i with rfl | rfl | rfl <;> rcases hfin3 j with rfl | rfl | rfl
      · exact absurd rfl hij
      · rw [hk0, hk1]; omega
      · rw [hk0, hk2]; omega
      · rw [hk1, hk0]; omega
      · exact absurd rfl hij
      · rw [hk1, hk2]; omega
      · rw [hk2, hk0]; omega
      · rw [hk2, hk1]; omega
      · exact absurd rfl hij
    have hcfp_k : IsCycleFreePlanar ℓ (joinK2 (disjointPaths k)) :=
      isCycleFreePlanar_joinK2_disjointPaths_of_pairwise (by omega) hk_two hk_pair
    have hlt := graphSpectralRadius_joinK2_disjointPaths_inc_lt m (show (0 : Fin 3) ≠ 1 by decide)
      (hpos 1) (hanti (by decide))
    have hlt' : graphSpectralRadius G < graphSpectralRadius (joinK2 (disjointPaths k)) := by
      rw [← Iso.graphSpectralRadius_eq eG] at hlt
      exact hlt
    exact not_lt_graphSpectralRadius_of_mem_spex hG hcard_k hcfp_k hlt'
  rw [Fin.sum_univ_three] at hsum_n2
  have hm0_eq : m 0 = 2 * ℓ - Fintype.card V - 4 := by omega
  have hm1_eq : m 1 = Fintype.card V - ℓ + 1 := by omega
  have hm2_eq : m 2 = Fintype.card V - ℓ + 1 := by omega
  let a := 2 * ℓ - Fintype.card V - 4
  let b := Fintype.card V - ℓ + 1
  let ePath : disjointPaths m ≃g (pathGraph a ⊕g copyPath 2 b) :=
    { toFun := fun
        | ⟨0, x⟩ => Sum.inl ⟨x.val, by have := x.isLt; omega⟩
        | ⟨1, x⟩ => Sum.inr ⟨0, ⟨x.val, by have := x.isLt; omega⟩⟩
        | ⟨2, x⟩ => Sum.inr ⟨1, ⟨x.val, by have := x.isLt; omega⟩⟩
      invFun := fun
        | Sum.inl x => ⟨0, ⟨x.val, by have := x.isLt; omega⟩⟩
        | Sum.inr ⟨0, x⟩ => ⟨1, ⟨x.val, by have := x.isLt; omega⟩⟩
        | Sum.inr ⟨1, x⟩ => ⟨2, ⟨x.val, by have := x.isLt; omega⟩⟩
      left_inv := by
        rintro ⟨i, x⟩
        rcases hfin3 i with rfl | rfl | rfl <;> exact sigma_fin_mk_eq rfl rfl
      right_inv := by
        rintro (x | ⟨i, x⟩)
        · rfl
        · rcases i with ⟨v, hv⟩
          rcases (by omega : v = 0 ∨ v = 1) with rfl | rfl <;> rfl
      map_rel_iff' := by
        rintro ⟨i₁, x₁⟩ ⟨i₂, x₂⟩
        rcases hfin3 i₁ with rfl | rfl | rfl <;> rcases hfin3 i₂ with rfl | rfl | rfl <;>
          rw [disjointPaths_adj_iff_eq]
        · simp [pathGraph_adj]
        · simp
        · simp
        · simp
        · simp [copyPath_def, pathGraph_adj]
        · simp [copyPath_def, Fin.ext_iff]
        · simp
        · simp [copyPath_def, Fin.ext_iff]
        · simp [copyPath_def, pathGraph_adj] }
  rw [extremalGraphLarge_def]
  exact ⟨eG.trans (isoJoinK2 ePath)⟩

/-- **Theorem 1.4, Case (ii) (`\label{cycle-planar}`)**: for `|V| ≥ 1.8 × 10^{17}` and
`(2 |V| + 5) / 3 ≤ ℓ ≤ |V|`, a graph `G : SimpleGraph V` belongs to
`spex (cycleFreePlanarFamily V ℓ)` if and only if `G` is isomorphic to
`extremalGraphLarge (Fintype.card V) ℓ`. -/
theorem mem_spex_cycleFreePlanar_large_iff {V : Type*} [Fintype V] {G : SimpleGraph V} {ℓ : ℕ}
    (hn : 18 * 10 ^ 16 ≤ Fintype.card V) (hcase : 2 * Fintype.card V + 5 ≤ 3 * ℓ)
    (hℓn : ℓ ≤ Fintype.card V) :
    G ∈ spex (cycleFreePlanarFamily V ℓ) ↔
      Nonempty (G ≃g extremalGraphLarge (Fintype.card V) ℓ) := by
  have hℓ : 5 ≤ ℓ := by omega
  refine ⟨mem_spex_cycleFreePlanar_large_fwd hn hcase hℓn, ?_⟩
  rintro ⟨e⟩
  have hcfp : G ∈ cycleFreePlanarFamily V ℓ :=
    mem_cycleFreePlanarFamily_iff.mpr
      ((Iso.isCycleFreePlanar_iff e).mpr (isCycleFreePlanar_extremalGraphLarge hℓ hcase hℓn))
  obtain ⟨G₀, hG₀⟩ :=
    exists_mem_spex_cycleFreePlanarFamily (le_trans (by decide : 2 ≤ 18 * 10 ^ 16) hn) hℓ
  obtain ⟨e₀⟩ := mem_spex_cycleFreePlanar_large_fwd hn hcase hℓn hG₀
  have hρ : graphSpectralRadius G = graphSpectralRadius G₀ :=
    Iso.graphSpectralRadius_eq (e.trans e₀.symm)
  refine mem_spex_iff.mpr ⟨hcfp, fun G' hG' ↦ ?_⟩
  exact ((mem_spex_iff.mp hG₀).2 G' hG').trans_eq hρ.symm

/-- Set-equality form of Theorem 1.4, Case (ii) (`\label{cycle-planar}`):
`spex (cycleFreePlanarFamily V ℓ)` equals the isomorphism class of
`extremalGraphLarge (Fintype.card V) ℓ`. -/
theorem spex_cycleFreePlanar_eq_large (V : Type*) [Fintype V] {ℓ : ℕ}
    (hn : 18 * 10 ^ 16 ≤ Fintype.card V) (hcase : 2 * Fintype.card V + 5 ≤ 3 * ℓ)
    (hℓn : ℓ ≤ Fintype.card V) :
    spex (cycleFreePlanarFamily V ℓ) =
      {G : SimpleGraph V | Nonempty (G ≃g extremalGraphLarge (Fintype.card V) ℓ)} :=
  Set.ext fun _ ↦ mem_spex_cycleFreePlanar_large_iff hn hcase hℓn

end MainTheorem

/-! ### 4. Intended-Domain Non-Vacuity Witnesses -/

section NonVacuity

/-- Non-vacuity witness for Case (i) with `b = 0`: on `V = Fin (18 * 10^16)` and `ℓ = 5`,
`spex (cycleFreePlanarFamily V 5)` is inhabited by an explicit graph isomorphic to
`extremalGraphSmall (18 * 10^16) 5`. -/
theorem exists_mem_spex_cycleFreePlanar_small_witness_zero :
    ∃ G : SimpleGraph (Fin (18 * 10 ^ 16)),
      G ∈ spex (cycleFreePlanarFamily (Fin (18 * 10 ^ 16)) 5) ∧
        Nonempty (G ≃g extremalGraphSmall (18 * 10 ^ 16) 5) := by
  let n := 18 * 10 ^ 16
  have hn_card : Fintype.card (Fin n) = n := Fintype.card_fin n
  have hcard := card_extremalGraphSmall_verts (n := n) (ℓ := 5) (by decide) (by omega)
  let e : _ ≃ Fin n := Fintype.equivOfCardEq (hcard.trans hn_card.symm)
  let G : SimpleGraph (Fin n) := (extremalGraphSmall n 5).map e.toEmbedding
  have eIso : G ≃g extremalGraphSmall n 5 := (mapEquivIso (extremalGraphSmall n 5) e).symm
  have hn_le : 18 * 10 ^ 16 ≤ Fintype.card (Fin n) := by rw [hn_card]
  have hcase : 3 * 5 < 2 * Fintype.card (Fin n) + 5 := by rw [hn_card]; omega
  have hiff :=
    mem_spex_cycleFreePlanar_small_iff (V := Fin n) (G := G) (ℓ := 5) hn_le (by decide) hcase
  rw [hn_card] at hiff
  exact ⟨G, hiff.mpr ⟨eIso⟩, ⟨eIso⟩⟩

/-- Non-vacuity witness for Case (i) with `b > 0`: on `V = Fin (18 * 10^16 + 1)` and `ℓ = 7`
(where `(n - ℓ + 1) % 2 = 1`), `spex (cycleFreePlanarFamily V 7)` is inhabited by an explicit
graph isomorphic to `extremalGraphSmall (18 * 10^16 + 1) 7`. -/
theorem exists_mem_spex_cycleFreePlanar_small_witness_pos :
    ∃ G : SimpleGraph (Fin (18 * 10 ^ 16 + 1)),
      G ∈ spex (cycleFreePlanarFamily (Fin (18 * 10 ^ 16 + 1)) 7) ∧
        Nonempty (G ≃g extremalGraphSmall (18 * 10 ^ 16 + 1) 7) := by
  let n := 18 * 10 ^ 16 + 1
  have hn_card : Fintype.card (Fin n) = n := Fintype.card_fin n
  have hcard := card_extremalGraphSmall_verts (n := n) (ℓ := 7) (by decide) (by omega)
  let e : _ ≃ Fin n := Fintype.equivOfCardEq (hcard.trans hn_card.symm)
  let G : SimpleGraph (Fin n) := (extremalGraphSmall n 7).map e.toEmbedding
  have eIso : G ≃g extremalGraphSmall n 7 := (mapEquivIso (extremalGraphSmall n 7) e).symm
  have hn_le : 18 * 10 ^ 16 ≤ Fintype.card (Fin n) := by rw [hn_card]; omega
  have hcase : 3 * 7 < 2 * Fintype.card (Fin n) + 5 := by rw [hn_card]; omega
  have hiff :=
    mem_spex_cycleFreePlanar_small_iff (V := Fin n) (G := G) (ℓ := 7) hn_le (by decide) hcase
  rw [hn_card] at hiff
  exact ⟨G, hiff.mpr ⟨eIso⟩, ⟨eIso⟩⟩

/-- Non-vacuity witness for Case (ii): on `V = Fin (18 * 10^16)` and `ℓ = 18 * 10^16`,
`spex (cycleFreePlanarFamily V ℓ)` is inhabited by an explicit graph isomorphic to
`extremalGraphLarge (18 * 10^16) (18 * 10^16)`. -/
theorem exists_mem_spex_cycleFreePlanar_large_witness :
    ∃ G : SimpleGraph (Fin (18 * 10 ^ 16)),
      G ∈ spex (cycleFreePlanarFamily (Fin (18 * 10 ^ 16)) (18 * 10 ^ 16)) ∧
        Nonempty (G ≃g extremalGraphLarge (18 * 10 ^ 16) (18 * 10 ^ 16)) := by
  let n := 18 * 10 ^ 16
  have hn_card : Fintype.card (Fin n) = n := Fintype.card_fin n
  have hcard := card_extremalGraphLarge_verts (n := n) (ℓ := n) (by omega) le_rfl
  let e : _ ≃ Fin n := Fintype.equivOfCardEq (hcard.trans hn_card.symm)
  let G : SimpleGraph (Fin n) := (extremalGraphLarge n n).map e.toEmbedding
  have eIso : G ≃g extremalGraphLarge n n := (mapEquivIso (extremalGraphLarge n n) e).symm
  have hn_le : 18 * 10 ^ 16 ≤ Fintype.card (Fin n) := by rw [hn_card]
  have hcase : 2 * Fintype.card (Fin n) + 5 ≤ 3 * n := by rw [hn_card]; omega
  have hℓn : n ≤ Fintype.card (Fin n) := by rw [hn_card]
  have hiff :=
    mem_spex_cycleFreePlanar_large_iff (V := Fin n) (G := G) (ℓ := n) hn_le hcase hℓn
  rw [hn_card] at hiff
  exact ⟨G, hiff.mpr ⟨eIso⟩, ⟨eIso⟩⟩

end NonVacuity

end Papers.arxiv_2601_00621
