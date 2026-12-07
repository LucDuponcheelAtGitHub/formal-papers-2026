module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John Byrne, Colby Sherwood, Brian Wilmarth,
   "Clean handshake sequences", arXiv:2610.17602 (v2), https://arxiv.org/abs/2610.17602.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Probability.Combinatorics.BinomialRandomGraph.Defs
public import Papers.arxiv_2610_17602.DeterministicBounds
public import Papers.arxiv_2610_17602.RandomGraph
public import Papers.arxiv_2610_17602.Stability

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Combinatorics.SimpleGraph.Maps
import Mathlib.Data.Finset.Card
import Mathlib.Data.Set.Card
import Mathlib.Order.Filter.AtTopBot.Archimedean
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Asymptotic Glove Number Bounds for `K_{n,n}`, `K_n`, `G_{n, 1/2}`, and `2`-Regular Graphs

This module proves the four remaining main asymptotic theorems and extremal bounds from Byrne,
Sherwood, and Wilmarth (*Clean handshake sequences*, `arXiv:2610.17602v2`), under standard Lean
axioms:

1. `Papers.«arxiv-2610.17602».balanced_complete_bipartite`:
   `3n / 2 - o(n) ≤ gl(K_{n,n}) ≤ ⌊3n / 2⌋`.
2. `Papers.«arxiv-2610.17602».complete_graph`:
   `n - o(n) ≤ gl(K_n) ≤ n - 1`.
3. `Papers.«arxiv-2610.17602».random_graph`:
   with high probability as `n → ∞`, `n - o(n) ≤ gl(G_{n, 1/2}) ≤ n - 1`.
4. `Papers.«arxiv-2610.17602».mgl_two`:
   exact extremal asymptotic glove density `Mgl(2) = 1 / 2` for `2`-regular graphs.

## Main declarations

- `Papers.«arxiv-2610.17602».balanced_complete_bipartite`
- `Papers.«arxiv-2610.17602».complete_graph`
- `Papers.«arxiv-2610.17602».random_graph`
- `Papers.«arxiv-2610.17602».mgl_two`

## Source correspondence

- `revised.tex` (`arXiv:2610.17602v2`, `\label{balanced complete bipartite}`, lines 252–255):
  `balanced_complete_bipartite`.
- `revised.tex` (`\label{complete graph}`, lines 259–262): `complete_graph`.
- `revised.tex` (`\label{random graph}`, lines 268–271): `random_graph`.
- `revised.tex` (Section 4, line 554): `mgl_two`.

## Formalization notes

- None in this module.
-/

public section

namespace Papers.arxiv_2610_17602

open Filter SimpleGraph
open scoped Asymptotics ProbabilityTheory

/-! ### Asymptotics for `K_{n,n}`, `K_n`, and `G_{n, 1/2}` -/

/-- Theorem `\label{balanced complete bipartite}`: for the balanced complete bipartite graph
`K_{n,n}`, `3n / 2 - o(n) ≤ gl(K_{n,n}) ≤ ⌊3n / 2⌋`. -/
theorem balanced_complete_bipartite :
    (∀ n : ℕ, gloveNumber (completeBipartiteGraph (Fin n) (Fin n)) ≤ 3 * n / 2) ∧
      ((fun n : ℕ ↦
          (3 : ℝ) / 2 * (n : ℝ) -
            (gloveNumber (completeBipartiteGraph (Fin n) (Fin n)) : ℝ))
        =o[Filter.atTop] (fun n : ℕ ↦ (n : ℝ))) := by
  refine ⟨gloveNumber_completeBipartiteGraph_le, Asymptotics.isLittleO_iff.mpr fun c hc ↦ ?_⟩
  have hcard : Filter.Tendsto (fun n : ℕ ↦ Nat.card (Fin n ⊕ Fin n))
      Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_mono (fun n ↦ by simp) Filter.tendsto_id
  have ho :=
    (isLittleO_moc_sub_gloveNumber_of_isMocStable isMocStable_completeBipartiteGraph hcard).2
  filter_upwards [Asymptotics.isLittleO_iff.mp ho (half_pos hc)] with n hn
  have hgl_nat : gloveNumber (completeBipartiteGraph (Fin n) (Fin n)) ≤ 3 * n / 2 :=
    gloveNumber_completeBipartiteGraph_le n
  have hgl_real :
      (gloveNumber (completeBipartiteGraph (Fin n) (Fin n)) : ℝ) ≤ (3 : ℝ) / 2 * (n : ℝ) := by
    have h2 : (2 * gloveNumber (completeBipartiteGraph (Fin n) (Fin n)) : ℝ) ≤ (3 * n : ℝ) := by
      exact_mod_cast (by omega : 2 * gloveNumber (completeBipartiteGraph (Fin n) (Fin n)) ≤ 3 * n)
    linarith
  have hmoc_nat : moc (completeBipartiteGraph (Fin n) (Fin n)) = (3 * n + 1) / 2 :=
    moc_completeBipartiteGraph n
  have hmoc_real :
      (3 : ℝ) / 2 * (n : ℝ) ≤ (moc (completeBipartiteGraph (Fin n) (Fin n)) : ℝ) := by
    have h2 : (3 * n : ℝ) ≤ (2 * moc (completeBipartiteGraph (Fin n) (Fin n)) : ℝ) := by
      exact_mod_cast (by omega : 3 * n ≤ 2 * moc (completeBipartiteGraph (Fin n) (Fin n)))
    linarith
  have hsub_nn :
      0 ≤ (3 : ℝ) / 2 * (n : ℝ) -
        (gloveNumber (completeBipartiteGraph (Fin n) (Fin n)) : ℝ) := by
    linarith
  have hmoc_nn :
      0 ≤ (moc (completeBipartiteGraph (Fin n) (Fin n)) : ℝ) -
        (gloveNumber (completeBipartiteGraph (Fin n) (Fin n)) : ℝ) := by
    linarith
  have hVcard : (Nat.card (Fin n ⊕ Fin n) : ℝ) = 2 * (n : ℝ) := by
    simp [two_mul]
  rw [Real.norm_of_nonneg hsub_nn, Real.norm_of_nonneg (Nat.cast_nonneg n)]
  rw [Real.norm_of_nonneg hmoc_nn, Real.norm_of_nonneg (Nat.cast_nonneg _), hVcard] at hn
  linarith

/-- Theorem `\label{complete graph}`: for the complete graph `K_n`,
`n - o(n) ≤ gl(K_n) ≤ n - 1`. -/
theorem complete_graph :
    (∀ n : ℕ, gloveNumber (completeGraph (Fin n)) ≤ n - 1) ∧
      ((fun n : ℕ ↦ (n : ℝ) - (gloveNumber (completeGraph (Fin n)) : ℝ))
        =o[Filter.atTop] (fun n : ℕ ↦ (n : ℝ))) := by
  refine ⟨gloveNumber_completeGraph_le, ?_⟩
  have ho := (generalization isMocStable_completeGraph).2
  refine ho.congr' ?_ Filter.EventuallyEq.rfl
  refine Filter.eventually_atTop.mpr ⟨2, fun n hn ↦ ?_⟩
  dsimp only
  rw [moc_completeGraph (by omega)]

/-- Theorem `\label{random graph}`: with high probability as `n → ∞`,
`n - o(n) ≤ gl(G_{n, 1/2}) ≤ n - 1`. -/
theorem random_graph :
    ∃ r : ℕ → ℝ, (∀ n, 0 ≤ r n) ∧ r =o[Filter.atTop] (fun n : ℕ ↦ (n : ℝ)) ∧
      Filter.Tendsto
        (fun n : ℕ ↦ (G(Fin n, halfProb)).real
          {G : SimpleGraph (Fin n) |
            (n : ℝ) - r n ≤ (gloveNumber G : ℝ) ∧ gloveNumber G ≤ n - 1})
        Filter.atTop (nhds 1) := by
  have hf : ∀ ε : ℝ, 0 < ε →
      Filter.Tendsto
        (fun n : ℕ ↦ (G(Fin n, halfProb)).real
          {G : SimpleGraph (Fin n) | (n : ℝ) - (gloveNumber G : ℝ) ≤ ε * (n : ℝ)})
        Filter.atTop (nhds 1) := by
    intro ε hε
    let C_fn : ℝ → ℝ := fun δ ↦ (((Nat.ceil (2 / δ) + 1) ^ 2 + 5 : ℕ) : ℝ)
    obtain ⟨δ, hδ, M, hM, hstab⟩ :=
      weak_moc_stability_binomialRandom_half (half_pos hε) C_fn
    let C : ℕ := Nat.ceil (2 / δ) + 1
    have hC1 : 1 ≤ C := Nat.le_add_left 1 _
    have hC_pos : (0 : ℝ) < (C : ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hC1
    have h2_le : (2 : ℝ) ≤ δ * (C : ℝ) := by
      have hle : 2 / δ ≤ (C : ℝ) :=
        (Nat.le_ceil (2 / δ)).trans (by dsimp only [C]; push_cast; linarith)
      exact mul_comm (C : ℝ) δ ▸ (div_le_iff₀ hδ).mp hle
    obtain ⟨N₀, hN₀⟩ := exists_nat_ge (M / (ε / 2))
    refine tendsto_binomialRandom_real_mono ?_ hstab
    refine Filter.eventually_atTop.mpr ⟨N₀, fun n hn G hG ↦ ?_⟩
    change ∀ (S : Set (Fin n)) (H : SimpleGraph S),
      (Sᶜ.ncard : ℝ) ≤ δ * (n : ℝ) → H ≤ G.induce S →
      ((((G.induce S).edgeSet \ H.edgeSet).ncard : ℝ)) ≤ C_fn δ * (n : ℝ) →
      (n : ℝ) - (ε / 2) * (n : ℝ) - M ≤ (moc H : ℝ) at hG
    change (n : ℝ) - (gloveNumber G : ℝ) ≤ ε * (n : ℝ)
    obtain ⟨S, H₁, hSc, hH₁, hedge, hmoc⟩ :=
      exists_induced_subgraph_moc_le_gloveNumber G hC1
    have hgl_le_n : gloveNumber G ≤ n := by
      simpa using (gloveNumber_le_moc G).trans (moc_le_card G)
    have hSc_real : (Sᶜ.ncard : ℝ) ≤ δ * (n : ℝ) := by
      have hmul : (Sᶜ.ncard : ℝ) * (C : ℝ) ≤ δ * (n : ℝ) * (C : ℝ) := by
        calc (Sᶜ.ncard : ℝ) * (C : ℝ)
            ≤ 2 * (gloveNumber G : ℝ) := by exact_mod_cast hSc
          _ ≤ 2 * (n : ℝ) := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hgl_le_n) (by norm_num)
          _ ≤ (δ * (C : ℝ)) * (n : ℝ) := mul_le_mul_of_nonneg_right h2_le (Nat.cast_nonneg n)
          _ = δ * (n : ℝ) * (C : ℝ) := by ring
      exact le_of_mul_le_mul_right hmul hC_pos
    have hedge_real :
        ((((G.induce S).edgeSet \ H₁.edgeSet).ncard : ℝ)) ≤ C_fn δ * (n : ℝ) := by
      have hnat : ((G.induce S).edgeSet \ H₁.edgeSet).ncard ≤ (C ^ 2 + 5) * n := by
        simpa using hedge
      have hcast :
          ((((G.induce S).edgeSet \ H₁.edgeSet).ncard : ℝ)) ≤
            ((C ^ 2 + 5 : ℕ) : ℝ) * (n : ℝ) := by
        exact_mod_cast hnat
      simpa [C_fn, C] using hcast
    have hmoc_lb : (n : ℝ) - (ε / 2) * (n : ℝ) - M ≤ (moc H₁ : ℝ) :=
      hG S H₁ hSc_real hH₁ hedge_real
    have hmoc_ub : (moc H₁ : ℝ) ≤ (gloveNumber G : ℝ) := Nat.cast_le.mpr hmoc
    have hM_le : M ≤ (ε / 2) * (n : ℝ) := by
      have hmul := (div_le_iff₀ (half_pos hε)).mp (hN₀.trans (Nat.cast_le.mpr hn))
      linarith
    linarith
  obtain ⟨r, hr_nonneg, hr_o, hr_tendsto⟩ := exists_isLittleO_of_forall_pos_tendsto hf
  refine ⟨r, hr_nonneg, hr_o, tendsto_binomialRandom_real_mono ?_ hr_tendsto⟩
  refine Filter.Eventually.of_forall fun n G hG ↦ ?_
  change (n : ℝ) - (gloveNumber G : ℝ) ≤ r n at hG
  have hle_complete : G ≤ completeGraph (Fin n) := fun u v huv ↦ by
    simpa [completeGraph_eq_top] using huv.ne
  have hgl_ub : gloveNumber G ≤ n - 1 :=
    (gloveNumber_mono hle_complete).trans (gloveNumber_completeGraph_le n)
  exact ⟨by linarith, hgl_ub⟩

/-! ### Exact extremal glove density `Mgl(2) = 1 / 2` -/

section MglTwo

private lemma gloveNumber_le_max_ncard_of_isCrossMatching
    {V : Type*} [Finite V] {G : SimpleGraph V} {X Y : Set V}
    (hdisj : Disjoint X Y) (huniv : X ∪ Y = Set.univ) (hcross : IsCrossMatching G X Y) :
    gloveNumber G ≤ max X.ncard Y.ncard := by
  let m : ℕ := max X.ncard Y.ncard
  let dX : ℕ := m - X.ncard
  let dY : ℕ := m - Y.ncard
  let W := V ⊕ (Fin dX ⊕ Fin dY)
  let G' : SimpleGraph W :=
    { Adj u v := match u, v with
        | .inl u₀, .inl v₀ => G.Adj u₀ v₀
        | _, _ => False
      symm := ⟨fun u v h ↦ match u, v with
        | .inl u₀, .inl v₀ => G.symm.symm u₀ v₀ h
        | .inl _, .inr _ | .inr _, .inl _ | .inr _, .inr _ => h.elim⟩
      loopless := ⟨fun u h ↦ match u with
        | .inl u₀ => G.loopless.irrefl u₀ h
        | .inr _ => h⟩ }
  let emb : G ↪g G' := ⟨Function.Embedding.inl, fun {_ _} ↦ Iff.rfl⟩
  have hgl_le : gloveNumber G ≤ gloveNumber G' := gloveNumber_le_of_embedding emb
  let X' : Set W :=
    (Sum.inl '' X) ∪ (Sum.inr '' Set.range (Sum.inl : Fin dX → Fin dX ⊕ Fin dY))
  let Y' : Set W :=
    (Sum.inl '' Y) ∪ (Sum.inr '' Set.range (Sum.inr : Fin dY → Fin dX ⊕ Fin dY))
  have hdisj' : Disjoint X' Y' := by
    rw [Set.disjoint_left]
    rintro (v | (i | j)) hx hy
    · simp only [X', Set.mem_union, Set.mem_image, Set.mem_range] at hx
      simp only [Y', Set.mem_union, Set.mem_image, Set.mem_range] at hy
      rcases hx with ⟨x, hx, hxeq⟩ | ⟨_, ⟨i, rfl⟩, hxeq⟩
      · cases hxeq
        rcases hy with ⟨y, hy, hyeq⟩ | ⟨_, ⟨j, rfl⟩, hyeq⟩
        · cases hyeq
          exact Set.disjoint_left.mp hdisj hx hy
        · cases hyeq
      · cases hxeq
    · simp only [Y', Set.mem_union, Set.mem_image, Set.mem_range] at hy
      rcases hy with ⟨_, _, h⟩ | ⟨_, ⟨j, rfl⟩, h⟩ <;> cases h
    · simp only [X', Set.mem_union, Set.mem_image, Set.mem_range] at hx
      rcases hx with ⟨_, _, h⟩ | ⟨_, ⟨i, rfl⟩, h⟩ <;> cases h
  have huniv' : X' ∪ Y' = Set.univ := by
    refine Set.eq_univ_of_forall fun u ↦ ?_
    rcases u with v | (i | j)
    · rcases (by rw [huniv]; exact Set.mem_univ v : v ∈ X ∪ Y) with hv | hv
      · exact Set.mem_union_left _ (Set.mem_union_left _ ⟨v, hv, rfl⟩)
      · exact Set.mem_union_right _ (Set.mem_union_left _ ⟨v, hv, rfl⟩)
    · exact Set.mem_union_left _ (Set.mem_union_right _ ⟨.inl i, ⟨i, rfl⟩, rfl⟩)
    · exact Set.mem_union_right _ (Set.mem_union_right _ ⟨.inr j, ⟨j, rfl⟩, rfl⟩)
  have hX'card : X'.ncard = m := by
    have hdX :
        Disjoint (Sum.inl '' X)
          (Sum.inr '' Set.range (Sum.inl : Fin dX → Fin dX ⊕ Fin dY)) := by
      rw [Set.disjoint_left]
      rintro _ ⟨_, _, rfl⟩ ⟨_, _, h⟩
      cases h
    rw [Set.ncard_union_eq hdX (Set.toFinite _) (Set.toFinite _),
      Set.ncard_image_of_injective _ Sum.inl_injective,
      Set.ncard_image_of_injective _ Sum.inr_injective,
      Set.ncard_range_of_injective Sum.inl_injective, Nat.card_fin]
    omega
  have hY'card : Y'.ncard = m := by
    have hdY :
        Disjoint (Sum.inl '' Y)
          (Sum.inr '' Set.range (Sum.inr : Fin dY → Fin dX ⊕ Fin dY)) := by
      rw [Set.disjoint_left]
      rintro _ ⟨_, _, rfl⟩ ⟨_, _, h⟩
      cases h
    rw [Set.ncard_union_eq hdY (Set.toFinite _) (Set.toFinite _),
      Set.ncard_image_of_injective _ Sum.inl_injective,
      Set.ncard_image_of_injective _ Sum.inr_injective,
      Set.ncard_range_of_injective Sum.inr_injective, Nat.card_fin]
    omega
  have hcross' : IsCrossMatching G' X' Y' := by
    rw [isCrossMatching_iff]
    refine ⟨fun x hx y₁ hy₁ y₂ hy₂ h1 h2 ↦ ?_, fun y hy x₁ hx₁ x₂ hx₂ h1 h2 ↦ ?_⟩
    · rcases x with x₀ | x₀
      · rcases y₁ with y₁₀ | y₁₀
        · rcases y₂ with y₂₀ | y₂₀
          · simp only [X', Set.mem_union, Set.mem_image, Set.mem_range] at hx
            simp only [Y', Set.mem_union, Set.mem_image, Set.mem_range] at hy₁ hy₂
            rcases hx with ⟨x', hx', hxeq⟩ | ⟨_, ⟨_, rfl⟩, hxeq⟩ <;> cases hxeq
            rcases hy₁ with ⟨y₁', hy₁', hy₁eq⟩ | ⟨_, ⟨_, rfl⟩, hy₁eq⟩ <;> cases hy₁eq
            rcases hy₂ with ⟨y₂', hy₂', hy₂eq⟩ | ⟨_, ⟨_, rfl⟩, hy₂eq⟩ <;> cases hy₂eq
            exact congrArg Sum.inl
              ((isCrossMatching_iff.mp hcross).1 x₀ hx' y₁₀ hy₁' y₂₀ hy₂' h1 h2)
          · simp only [G'] at h2
        · simp only [G'] at h1
      · simp only [G'] at h1
    · rcases y with y₀ | y₀
      · rcases x₁ with x₁₀ | x₁₀
        · rcases x₂ with x₂₀ | x₂₀
          · simp only [Y', Set.mem_union, Set.mem_image, Set.mem_range] at hy
            simp only [X', Set.mem_union, Set.mem_image, Set.mem_range] at hx₁ hx₂
            rcases hy with ⟨y', hy', hyeq⟩ | ⟨_, ⟨_, rfl⟩, hyeq⟩ <;> cases hyeq
            rcases hx₁ with ⟨x₁', hx₁', hx₁eq⟩ | ⟨_, ⟨_, rfl⟩, hx₁eq⟩ <;> cases hx₁eq
            rcases hx₂ with ⟨x₂', hx₂', hx₂eq⟩ | ⟨_, ⟨_, rfl⟩, hx₂eq⟩ <;> cases hx₂eq
            exact congrArg Sum.inl
              ((isCrossMatching_iff.mp hcross).2 y₀ hy' x₁₀ hx₁' x₂₀ hx₂' h1 h2)
          · simp only [G'] at h2
        · simp only [G'] at h1
      · simp only [G'] at h1
  have hbal : HasBalancedMatchingBipartition G' :=
    hasBalancedMatchingBipartition_iff.mpr
      ⟨X', Y', hdisj', huniv', hX'card.trans hY'card.symm, hcross'⟩
  have hVcard : Nat.card V = X.ncard + Y.ncard := by
    rw [← Set.ncard_univ, ← huniv, Set.ncard_union_eq hdisj (Set.toFinite X) (Set.toFinite Y)]
  have hWcard : Nat.card W = 2 * m := by
    simp [W, hVcard]
    omega
  calc gloveNumber G ≤ gloveNumber G' := hgl_le
    _ ≤ Nat.card W / 2 := hbal.gloveNumber_le_half
    _ = m := by rw [hWcard]; omega

private def IsAdjPath {W : Type*} (H : SimpleGraph W) (p : List W) : Prop :=
  p.Nodup ∧ ∀ i : ℕ, (hi : i + 1 < p.length) → H.Adj p[i] p[i + 1]

private lemma isAdjPath_singleton {W : Type*} (H : SimpleGraph W) (v : W) : IsAdjPath H [v] :=
  ⟨List.nodup_singleton v, fun _ hi ↦ by simp at hi⟩

private lemma isAdjPath_cons {W : Type*} {H : SimpleGraph W} {w : W} {p : List W}
    (hp : IsAdjPath H p) (hw : w ∉ p) (hne : p ≠ []) (hadj : H.Adj w (p.head hne)) :
    IsAdjPath H (w :: p) := by
  refine ⟨List.nodup_cons.mpr ⟨hw, hp.1⟩, fun i hi ↦ ?_⟩
  rcases i with _ | j
  · rwa [List.getElem_cons_zero, List.getElem_cons_succ, ← List.head_eq_getElem hne]
  · simp only [List.length_cons] at hi
    rw [List.getElem_cons_succ, List.getElem_cons_succ]
    exact hp.2 j (by omega)

private lemma isAdjPath_concat {W : Type*} {H : SimpleGraph W} {p : List W} {w : W}
    (hp : IsAdjPath H p) (hw : w ∉ p) (hne : p ≠ []) (hadj : H.Adj (p.getLast hne) w) :
    IsAdjPath H (p ++ [w]) := by
  refine ⟨List.nodup_append.mpr
      ⟨hp.1, List.nodup_singleton w,
        fun a ha b hb ↦ by rintro rfl; exact hw (List.mem_singleton.mp hb ▸ ha)⟩,
    fun i hi ↦ ?_⟩
  simp only [List.length_append, List.length_singleton] at hi
  by_cases hi' : i + 1 < p.length
  · rw [List.getElem_append_left (by omega), List.getElem_append_left hi']
    exact hp.2 i hi'
  · have hpos : 0 < p.length := List.length_pos_of_ne_nil hne
    have hi_eq : i = p.length - 1 := by omega
    rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega)]
    have hzero : i + 1 - p.length = 0 := by omega
    simp only [hzero, List.getElem_singleton]
    rw [List.getLast_eq_getElem hne] at hadj
    simp only [hi_eq]
    exact hadj

private lemma exists_max_isAdjPath {W : Type*} [Finite W] [Nonempty W] (H : SimpleGraph W) :
    ∃ p : List W, IsAdjPath H p ∧ 1 ≤ p.length ∧ ∀ q : List W, IsAdjPath H q →
      q.length ≤ p.length := by
  classical
  have : Fintype W := Fintype.ofFinite W
  let S : Set ℕ := {k : ℕ | ∃ p : List W, IsAdjPath H p ∧ p.length = k}
  obtain ⟨v₀⟩ := ‹Nonempty W›
  have h1 : 1 ∈ S := ⟨[v₀], isAdjPath_singleton H v₀, rfl⟩
  have hbdd : BddAbove S := ⟨Fintype.card W, fun k ⟨p, hp, hk⟩ ↦ hk ▸ hp.1.length_le_card⟩
  obtain ⟨p, hp, hlen⟩ := Nat.sSup_mem ⟨1, h1⟩ hbdd
  exact ⟨p, hp, hlen ▸ le_csSup hbdd h1, fun q hq ↦ hlen ▸ le_csSup hbdd ⟨q, hq, rfl⟩⟩

private lemma false_of_three_adj {W : Type*} [Finite W] {H : SimpleGraph W}
    (hdeg : ∀ v : W, (H.neighborSet v).ncard ≤ 2)
    {u a b c : W} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ha : H.Adj u a) (hb : H.Adj u b) (hc : H.Adj u c) : False := by
  have hsub : ({a, b, c} : Set W) ⊆ H.neighborSet u := fun w hw ↦ by
    rcases hw with rfl | rfl | rfl <;> assumption
  have hcard3 : ({a, b, c} : Set W).ncard = 3 := by
    rw [Set.ncard_insert_of_notMem (by simp [hab, hac]),
      Set.ncard_insert_of_notMem (by simp [hbc]), Set.ncard_singleton]
  have hle : ({a, b, c} : Set W).ncard ≤ (H.neighborSet u).ncard :=
    Set.ncard_le_ncard hsub (Set.toFinite _)
  have hu := hdeg u
  omega

private lemma not_adj_of_mem_maxPath_of_notMem {W : Type*} [Finite W] {H : SimpleGraph W}
    (hdeg : ∀ v : W, (H.neighborSet v).ncard ≤ 2)
    {p : List W} (hp : IsAdjPath H p) (hmax : ∀ q : List W, IsAdjPath H q → q.length ≤ p.length)
    {u w : W} (hu : u ∈ p) (hw : w ∉ p) : ¬ H.Adj u w := by
  intro huw
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hu
  have hne : p ≠ [] := List.ne_nil_of_length_pos (by omega)
  by_cases hi0 : i = 0
  · subst hi0
    have hhead : p[0] = p.head hne := (List.head_eq_getElem hne).symm
    have hlen := hmax (w :: p) (isAdjPath_cons hp hw hne (hhead ▸ huw.symm))
    simp at hlen
  · by_cases hik : i + 1 = p.length
    · have hlast : p[i] = p.getLast hne := by
        rw [List.getLast_eq_getElem hne]
        congr 1
        omega
      have hlen := hmax (p ++ [w]) (isAdjPath_concat hp hw hne (hlast ▸ huw))
      simp at hlen
    · have hi1 : i - 1 < p.length := by omega
      have hi2 : i + 1 < p.length := by omega
      have h12 : p[i - 1] ≠ p[i + 1] := fun heq ↦ by
        have := hp.1.getElem_inj_iff.mp heq
        omega
      have h1w : p[i - 1] ≠ w := fun heq ↦ hw (heq ▸ List.getElem_mem hi1)
      have h2w : p[i + 1] ≠ w := fun heq ↦ hw (heq ▸ List.getElem_mem hi2)
      have hadj1 : H.Adj p[i] p[i - 1] := by
        have h := (hp.2 (i - 1) (by omega)).symm
        have hi_eq : i - 1 + 1 = i := by omega
        simp only [hi_eq] at h
        exact h
      exact false_of_three_adj hdeg h12 h1w h2w hadj1 (hp.2 i hi2) huw

private lemma adj_maxPath_getElem_cases {W : Type*} [Finite W] {H : SimpleGraph W}
    (hdeg : ∀ v : W, (H.neighborSet v).ncard ≤ 2)
    {p : List W} (hp : IsAdjPath H p)
    {i j : ℕ} (hi : i < p.length) (hj : j < p.length) (hij : i < j)
    (hadj : H.Adj p[i] p[j]) :
    j = i + 1 ∨ (i = 0 ∧ j + 1 = p.length) := by
  by_cases hj1 : j = i + 1
  · exact Or.inl hj1
  · by_cases hi0 : i = 0
    · by_cases hjk : j + 1 = p.length
      · exact Or.inr ⟨hi0, hjk⟩
      · exfalso
        have h12 : p[j - 1] ≠ p[j + 1] := fun heq ↦ by
          have := hp.1.getElem_inj_iff.mp heq
          omega
        have h10 : p[j - 1] ≠ p[0] := fun heq ↦ by
          have := hp.1.getElem_inj_iff.mp heq
          omega
        have h20 : p[j + 1] ≠ p[0] := fun heq ↦ by
          have := hp.1.getElem_inj_iff.mp heq
          omega
        have hadj1 : H.Adj p[j] p[j - 1] := by
          have h := (hp.2 (j - 1) (by omega)).symm
          have hj_eq : j - 1 + 1 = j := by omega
          simp only [hj_eq] at h
          exact h
        have hadj0 : H.Adj p[j] p[0] := by
          simpa [hi0] using hadj.symm
        exact false_of_three_adj hdeg h12 h10 h20 hadj1 (hp.2 j (by omega)) hadj0
    · exfalso
      have h12 : p[i - 1] ≠ p[i + 1] := fun heq ↦ by
        have := hp.1.getElem_inj_iff.mp heq
        omega
      have h1j : p[i - 1] ≠ p[j] := fun heq ↦ by
        have := hp.1.getElem_inj_iff.mp heq
        omega
      have h2j : p[i + 1] ≠ p[j] := fun heq ↦ by
        have := hp.1.getElem_inj_iff.mp heq
        omega
      have hadj1 : H.Adj p[i] p[i - 1] := by
        have h := (hp.2 (i - 1) (by omega)).symm
        have hi_eq : i - 1 + 1 = i := by omega
        simp only [hi_eq] at h
        exact h
      exact false_of_three_adj hdeg h12 h1j h2j hadj1 (hp.2 i (by omega)) hadj

private lemma exists_crossMatching_on_maxPath {W : Type*} [Finite W] {H : SimpleGraph W}
    (hdeg : ∀ v : W, (H.neighborSet v).ncard ≤ 2)
    {p : List W} (hp : IsAdjPath H p) (hlen : 1 ≤ p.length) :
    ∃ Ap Bp : Set W, Disjoint Ap Bp ∧ Ap ∪ Bp = {w : W | w ∈ p} ∧
      IsCrossMatching H Ap Bp ∧ Bp.ncard ≤ Ap.ncard ∧ Ap.ncard ≤ Bp.ncard + 3 := by
  by_cases hlt4 : p.length < 4
  · interval_cases hlen_eq : p.length
    · refine ⟨{p[0]}, ∅, Set.disjoint_empty _, ?_, ?_, by simp⟩
      · ext w
        simp only [Set.union_empty, Set.mem_singleton_iff, Set.mem_ofPred_eq, List.mem_iff_getElem]
        refine ⟨fun h ↦ ⟨0, by omega, h.symm⟩, fun ⟨i, hi, h⟩ ↦ ?_⟩
        have : i = 0 := by omega
        subst this
        exact h.symm
      · rw [isCrossMatching_iff]
        simp
    · refine ⟨{p[0]}, {p[1]}, ?_, ?_, ?_, by simp⟩
      · exact Set.disjoint_singleton.mpr fun h ↦ by
          have := hp.1.getElem_inj_iff.mp h
          omega
      · ext w
        simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_ofPred_eq, List.mem_iff_getElem]
        refine ⟨fun h ↦ h.elim (fun h0 ↦ ⟨0, by omega, h0.symm⟩)
            (fun h1 ↦ ⟨1, by omega, h1.symm⟩),
          fun ⟨i, hi, h⟩ ↦ ?_⟩
        obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
        · exact Or.inl h.symm
        · exact Or.inr h.symm
      · rw [isCrossMatching_iff]
        simp
    · have h01 : p[0] ≠ p[1] := fun h ↦ by have := hp.1.getElem_inj_iff.mp h; omega
      have h02 : p[0] ≠ p[2] := fun h ↦ by have := hp.1.getElem_inj_iff.mp h; omega
      have h12 : p[1] ≠ p[2] := fun h ↦ by have := hp.1.getElem_inj_iff.mp h; omega
      refine ⟨{p[0], p[1], p[2]}, ∅, Set.disjoint_empty _, ?_, ?_, ?_⟩
      · ext w
        simp only [Set.union_empty, Set.mem_insert_iff, Set.mem_singleton_iff,
          Set.mem_ofPred_eq, List.mem_iff_getElem]
        refine ⟨fun h ↦ ?_, fun ⟨i, hi, h⟩ ↦ ?_⟩
        · rcases h with h0 | h1 | h2
          · exact ⟨0, by omega, h0.symm⟩
          · exact ⟨1, by omega, h1.symm⟩
          · exact ⟨2, by omega, h2.symm⟩
        · obtain rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 := by omega
          · exact Or.inl h.symm
          · exact Or.inr (Or.inl h.symm)
          · exact Or.inr (Or.inr h.symm)
      · rw [isCrossMatching_iff]
        simp
      · rw [Set.ncard_empty, Set.ncard_insert_of_notMem (by simp [h01, h02]),
          Set.ncard_insert_of_notMem (by simp [h12]), Set.ncard_singleton]
        omega
  · push Not at hlt4
    let k : ℕ := p.length
    let m : ℕ := (k + 1) / 2
    let fA : Fin m → W := fun i ↦ p[i.1]
    let fB : Fin (k - m) → W := fun j ↦ p[m + j.1]
    have hfA_inj : Function.Injective fA := fun i₁ i₂ h ↦ Fin.ext (hp.1.getElem_inj_iff.mp h)
    have hfB_inj : Function.Injective fB := fun j₁ j₂ h ↦ Fin.ext (by
      have := hp.1.getElem_inj_iff.mp h
      omega)
    let Ap : Set W := Set.range fA
    let Bp : Set W := Set.range fB
    have hdisj : Disjoint Ap Bp := by
      rw [Set.disjoint_left]
      rintro _ ⟨i, rfl⟩ ⟨j, h⟩
      have := hp.1.getElem_inj_iff.mp h
      omega
    have hunion : Ap ∪ Bp = {w : W | w ∈ p} := by
      ext w
      simp only [Ap, Bp, Set.mem_union, Set.mem_range, Set.mem_ofPred_eq, List.mem_iff_getElem]
      constructor
      · rintro (⟨i, rfl⟩ | ⟨j, rfl⟩)
        · exact ⟨i.1, by dsimp only [m, k] at i ⊢; have := i.2; omega, rfl⟩
        · exact ⟨m + j.1, by dsimp only [m, k] at j ⊢; have := j.2; omega, rfl⟩
      · rintro ⟨i, hi, rfl⟩
        by_cases him : i < m
        · exact Or.inl ⟨⟨i, him⟩, rfl⟩
        · have hsub_lt : i - m < k - m := by dsimp only [m, k] at him ⊢; omega
          have hadd_eq : m + (i - m) = i := by dsimp only [m, k] at him ⊢; omega
          exact Or.inr ⟨⟨i - m, hsub_lt⟩, by dsimp only [fB]; congr 1⟩
    have hcross_edge : ∀ (i : Fin m) (j : Fin (k - m)), H.Adj (fA i) (fB j) →
        (i.1 = m - 1 ∧ j.1 = 0) ∨ (i.1 = 0 ∧ j.1 = k - m - 1) := by
      intro i j hadj
      have hi_lt : i.1 < p.length := by dsimp only [m, k] at i; have := i.2; omega
      have hmj_lt : m + j.1 < p.length := by dsimp only [m, k] at j ⊢; have := j.2; omega
      have himj : i.1 < m + j.1 := by dsimp only [m, k] at i ⊢; have := i.2; omega
      rcases adj_maxPath_getElem_cases hdeg hp hi_lt hmj_lt himj hadj with
        hsucc | ⟨hi0, hjk⟩
      · exact Or.inl ⟨by omega, by omega⟩
      · exact Or.inr ⟨hi0, by omega⟩
    have hcross : IsCrossMatching H Ap Bp := by
      rw [isCrossMatching_iff]
      refine ⟨?_, ?_⟩
      · rintro _ ⟨i, rfl⟩ _ ⟨j₁, rfl⟩ _ ⟨j₂, rfl⟩ h1 h2
        rcases hcross_edge i j₁ h1 with ⟨hi, hj₁⟩ | ⟨hi, hj₁⟩ <;>
          rcases hcross_edge i j₂ h2 with ⟨hi', hj₂⟩ | ⟨hi', hj₂⟩
        · exact congrArg fB (Fin.ext (by omega))
        · omega
        · omega
        · exact congrArg fB (Fin.ext (by omega))
      · rintro _ ⟨j, rfl⟩ _ ⟨i₁, rfl⟩ _ ⟨i₂, rfl⟩ h1 h2
        rcases hcross_edge i₁ j h1 with ⟨hi₁, hj⟩ | ⟨hi₁, hj⟩ <;>
          rcases hcross_edge i₂ j h2 with ⟨hi₂, hj'⟩ | ⟨hi₂, hj'⟩
        · exact congrArg fA (Fin.ext (by omega))
        · omega
        · omega
        · exact congrArg fA (Fin.ext (by omega))
    refine ⟨Ap, Bp, hdisj, hunion, hcross, ?_⟩
    rw [Set.ncard_range_of_injective hfA_inj, Set.ncard_range_of_injective hfB_inj,
      Nat.card_fin, Nat.card_fin]
    dsimp only [m, k]
    omega

private lemma isCrossMatching_union_of_no_cross_edges {W : Type*} {H : SimpleGraph W}
    {P X₀ Y₀ A B : Set W} (hX₀ : X₀ ⊆ Pᶜ) (hY₀ : Y₀ ⊆ Pᶜ) (hA : A ⊆ P) (hB : B ⊆ P)
    (hno : ∀ u ∈ P, ∀ v ∉ P, ¬ H.Adj u v)
    (hXY : IsCrossMatching H X₀ Y₀) (hAB : IsCrossMatching H A B) :
    IsCrossMatching H (X₀ ∪ A) (Y₀ ∪ B) := by
  rw [isCrossMatching_iff] at hXY hAB ⊢
  refine ⟨fun x hx y₁ hy₁ y₂ hy₂ h1 h2 ↦ ?_, fun y hy x₁ hx₁ x₂ hx₂ h1 h2 ↦ ?_⟩
  · rcases hx with hx | hx
    · have hy₁' : y₁ ∈ Y₀ :=
        hy₁.resolve_right fun hy₁B ↦ hno y₁ (hB hy₁B) x (hX₀ hx) h1.symm
      have hy₂' : y₂ ∈ Y₀ :=
        hy₂.resolve_right fun hy₂B ↦ hno y₂ (hB hy₂B) x (hX₀ hx) h2.symm
      exact hXY.1 x hx y₁ hy₁' y₂ hy₂' h1 h2
    · have hy₁' : y₁ ∈ B :=
        hy₁.resolve_left fun hy₁Y ↦ hno x (hA hx) y₁ (hY₀ hy₁Y) h1
      have hy₂' : y₂ ∈ B :=
        hy₂.resolve_left fun hy₂Y ↦ hno x (hA hx) y₂ (hY₀ hy₂Y) h2
      exact hAB.1 x hx y₁ hy₁' y₂ hy₂' h1 h2
  · rcases hy with hy | hy
    · have hx₁' : x₁ ∈ X₀ :=
        hx₁.resolve_right fun hx₁A ↦ hno x₁ (hA hx₁A) y (hY₀ hy) h1
      have hx₂' : x₂ ∈ X₀ :=
        hx₂.resolve_right fun hx₂A ↦ hno x₂ (hA hx₂A) y (hY₀ hy) h2
      exact hXY.2 y hy x₁ hx₁' x₂ hx₂' h1 h2
    · have hx₁' : x₁ ∈ A :=
        hx₁.resolve_left fun hx₁X ↦ hno y (hB hy) x₁ (hX₀ hx₁X) h1.symm
      have hx₂' : x₂ ∈ A :=
        hx₂.resolve_left fun hx₂X ↦ hno y (hB hy) x₂ (hX₀ hx₂X) h2.symm
      exact hAB.2 y hy x₁ hx₁' x₂ hx₂' h1 h2

private lemma exists_crossMatching_partition_deg_le_two
    {V : Type*} [Finite V] (G : SimpleGraph V)
    (hdeg : ∀ v : V, (G.neighborSet v).ncard ≤ 2) :
    ∃ X Y : Set V, Disjoint X Y ∧ X ∪ Y = Set.univ ∧ IsCrossMatching G X Y ∧
      X.ncard ≤ Y.ncard + 3 ∧ Y.ncard ≤ X.ncard + 3 := by
  suffices h :
      ∀ (m : ℕ) {W : Type _} [Finite W] (H : SimpleGraph W),
        Nat.card W = m → (∀ v : W, (H.neighborSet v).ncard ≤ 2) →
        ∃ X Y : Set W, Disjoint X Y ∧ X ∪ Y = Set.univ ∧ IsCrossMatching H X Y ∧
          X.ncard ≤ Y.ncard + 3 ∧ Y.ncard ≤ X.ncard + 3 from
    h (Nat.card V) G rfl hdeg
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro W _ H hcard hdegW
    classical
    have : Fintype W := Fintype.ofFinite W
    rcases Nat.eq_zero_or_pos m with rfl | hm_pos
    · have hemp : IsEmpty W :=
        Fintype.card_eq_zero_iff.mp (by simpa [Nat.card_eq_fintype_card] using hcard)
      refine ⟨∅, ∅, Set.disjoint_empty _, ?_, ?_, by omega⟩
      · ext w
        exact (hemp.false w).elim
      · rw [isCrossMatching_iff]
        simp
    · have hne : Nonempty W :=
        Fintype.card_pos_iff.mp (by rw [← Nat.card_eq_fintype_card, hcard]; exact hm_pos)
      obtain ⟨p, hp, hlen, hmax⟩ := exists_max_isAdjPath H
      let P : Set W := {w : W | w ∈ p}
      have hno : ∀ u ∈ P, ∀ v ∉ P, ¬ H.Adj u v :=
        fun u hu v hv ↦ not_adj_of_mem_maxPath_of_notMem hdegW hp hmax hu hv
      obtain ⟨Ap, Bp, hdisj_p, hunion_p, hcross_p, hBp_le, hAp_le⟩ :=
        exists_crossMatching_on_maxPath hdegW hp hlen
      let H' : SimpleGraph (Pᶜ : Set W) := H.induce Pᶜ
      have hdeg' : ∀ u : (Pᶜ : Set W), (H'.neighborSet u).ncard ≤ 2 := fun u ↦ by
        let ι : H'.neighborSet u → H.neighborSet u.1 := fun v ↦ ⟨v.1.1, v.2⟩
        have hinj : Function.Injective ι :=
          fun v₁ v₂ h ↦ Subtype.ext (Subtype.ext (congrArg (fun x : H.neighborSet u.1 ↦ x.1) h))
        calc (H'.neighborSet u).ncard
            ≤ (H.neighborSet u.1).ncard := by
              rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
              exact Nat.card_le_card_of_injective ι hinj
          _ ≤ 2 := hdegW u.1
      have hlt_m : Nat.card (Pᶜ : Set W) < m := by
        rw [Nat.card_coe_set_eq]
        have hunion : (P ∪ Pᶜ).ncard = P.ncard + Pᶜ.ncard :=
          Set.ncard_union_eq disjoint_compl_right (Set.toFinite P) (Set.toFinite Pᶜ)
        rw [Set.union_compl_self, Set.ncard_univ, hcard] at hunion
        have hp0 : p[0] ∈ P := List.getElem_mem (by omega)
        have hP_pos : 0 < P.ncard := (Set.ncard_pos (Set.toFinite P)).mpr ⟨p[0], hp0⟩
        omega
      obtain ⟨X₀', Y₀', hdisj₀', hunion₀', hcross₀', hX₀'_le, hY₀'_le⟩ :=
        ih (Nat.card (Pᶜ : Set W)) hlt_m H' rfl hdeg'
      let X₀ : Set W := Subtype.val '' X₀'
      let Y₀ : Set W := Subtype.val '' Y₀'
      have hX₀_sub : X₀ ⊆ Pᶜ := Subtype.coe_image_subset Pᶜ X₀'
      have hY₀_sub : Y₀ ⊆ Pᶜ := Subtype.coe_image_subset Pᶜ Y₀'
      have hAp_sub : Ap ⊆ P := fun _ h ↦ by
        change _ ∈ {w : W | w ∈ p}
        rw [← hunion_p]
        exact Set.mem_union_left _ h
      have hBp_sub : Bp ⊆ P := fun _ h ↦ by
        change _ ∈ {w : W | w ∈ p}
        rw [← hunion_p]
        exact Set.mem_union_right _ h
      have hdisj₀ : Disjoint X₀ Y₀ :=
        Set.disjoint_image_of_injective Subtype.coe_injective hdisj₀'
      have hunion₀ : X₀ ∪ Y₀ = Pᶜ := by
        rw [← Set.image_union, hunion₀', Set.image_univ, Subtype.range_coe]
      have hcross₀ : IsCrossMatching H X₀ Y₀ := by
        rw [isCrossMatching_iff] at hcross₀' ⊢
        refine ⟨?_, ?_⟩
        · rintro _ ⟨x, hx, rfl⟩ _ ⟨y₁, hy₁, rfl⟩ _ ⟨y₂, hy₂, rfl⟩ h1 h2
          exact congrArg Subtype.val (hcross₀'.1 x hx y₁ hy₁ y₂ hy₂ h1 h2)
        · rintro _ ⟨y, hy, rfl⟩ _ ⟨x₁, hx₁, rfl⟩ _ ⟨x₂, hx₂, rfl⟩ h1 h2
          exact congrArg Subtype.val (hcross₀'.2 y hy x₁ hx₁ x₂ hx₂ h1 h2)
      have hX₀c : X₀.ncard = X₀'.ncard :=
        Set.ncard_image_of_injective X₀' Subtype.coe_injective
      have hY₀c : Y₀.ncard = Y₀'.ncard :=
        Set.ncard_image_of_injective Y₀' Subtype.coe_injective
      by_cases hXY₀ : X₀.ncard ≤ Y₀.ncard
      · refine ⟨X₀ ∪ Ap, Y₀ ∪ Bp, ?_, ?_, ?_, ?_⟩
        · exact Set.disjoint_union_left.mpr
            ⟨Set.disjoint_union_right.mpr
              ⟨hdisj₀, Set.disjoint_of_subset hX₀_sub hBp_sub disjoint_compl_left⟩,
             Set.disjoint_union_right.mpr
              ⟨Set.disjoint_of_subset hAp_sub hY₀_sub disjoint_compl_right, hdisj_p⟩⟩
        · calc (X₀ ∪ Ap) ∪ (Y₀ ∪ Bp) = (X₀ ∪ Y₀) ∪ (Ap ∪ Bp) := by
                ext w
                simp only [Set.mem_union]
                tauto
            _ = Pᶜ ∪ P := by rw [hunion₀, hunion_p]
            _ = Set.univ := Set.compl_union_self P
        · exact isCrossMatching_union_of_no_cross_edges
            hX₀_sub hY₀_sub hAp_sub hBp_sub hno hcross₀ hcross_p
        · have hd1 : Disjoint X₀ Ap := Set.disjoint_of_subset hX₀_sub hAp_sub disjoint_compl_left
          have hd2 : Disjoint Y₀ Bp := Set.disjoint_of_subset hY₀_sub hBp_sub disjoint_compl_left
          rw [Set.ncard_union_eq hd1 (Set.toFinite _) (Set.toFinite _),
            Set.ncard_union_eq hd2 (Set.toFinite _) (Set.toFinite _)]
          omega
      · refine ⟨X₀ ∪ Bp, Y₀ ∪ Ap, ?_, ?_, ?_, ?_⟩
        · exact Set.disjoint_union_left.mpr
            ⟨Set.disjoint_union_right.mpr
              ⟨hdisj₀, Set.disjoint_of_subset hX₀_sub hAp_sub disjoint_compl_left⟩,
             Set.disjoint_union_right.mpr
              ⟨Set.disjoint_of_subset hBp_sub hY₀_sub disjoint_compl_right, hdisj_p.symm⟩⟩
        · calc (X₀ ∪ Bp) ∪ (Y₀ ∪ Ap) = (X₀ ∪ Y₀) ∪ (Ap ∪ Bp) := by
                ext w
                simp only [Set.mem_union]
                tauto
            _ = Pᶜ ∪ P := by rw [hunion₀, hunion_p]
            _ = Set.univ := Set.compl_union_self P
        · exact isCrossMatching_union_of_no_cross_edges
            hX₀_sub hY₀_sub hBp_sub hAp_sub hno hcross₀ hcross_p.symm
        · have hd1 : Disjoint X₀ Bp := Set.disjoint_of_subset hX₀_sub hBp_sub disjoint_compl_left
          have hd2 : Disjoint Y₀ Ap := Set.disjoint_of_subset hY₀_sub hAp_sub disjoint_compl_left
          rw [Set.ncard_union_eq hd1 (Set.toFinite _) (Set.toFinite _),
            Set.ncard_union_eq hd2 (Set.toFinite _) (Set.toFinite _)]
          omega

private lemma two_mul_gloveNumber_le_of_deg_le_two
    {V : Type*} [Finite V] (G : SimpleGraph V)
    (hdeg : ∀ v : V, (G.neighborSet v).ncard ≤ 2) :
    2 * gloveNumber G ≤ Nat.card V + 3 := by
  obtain ⟨X, Y, hdisj, huniv, hcross, hX_le, hY_le⟩ :=
    exists_crossMatching_partition_deg_le_two G hdeg
  have hgl := gloveNumber_le_max_ncard_of_isCrossMatching hdisj huniv hcross
  have hV : Nat.card V = X.ncard + Y.ncard := by
    rw [← Set.ncard_univ, ← huniv, Set.ncard_union_eq hdisj (Set.toFinite X) (Set.toFinite Y)]
  omega

private lemma two_mul_mglNat_two_le (n : ℕ) : 2 * mglNat 2 n ≤ n + 3 := by
  rw [mglNat_def]
  by_cases hne :
      {k : ℕ | ∃ (G : SimpleGraph (Fin n)) (_ : G.LocallyFinite),
        G.IsRegularOfDegree 2 ∧ gloveNumber G = k}.Nonempty
  · obtain ⟨G, _, hreg, hgl⟩ := Nat.sSup_mem hne (bddAbove_mglNatSet 2 n)
    have hdeg : ∀ v : Fin n, (G.neighborSet v).ncard ≤ 2 := fun v ↦ by
      rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card, G.card_neighborSet_eq_degree, hreg v]
    have h2 := two_mul_gloveNumber_le_of_deg_le_two G hdeg
    rw [Nat.card_fin, hgl] at h2
    exact h2
  · rw [Set.not_nonempty_iff_eq_empty.mp hne]
    simp

/-- Exact asymptotic extremal glove density `Mgl(2) = 1 / 2` for `2`-regular graphs. -/
theorem mgl_two : mgl 2 = (1 : ℝ) / 2 := by
  refine le_antisymm ?_ (half_le_mgl (by omega))
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨N, hN⟩ := exists_nat_gt (max 1 (3 / (2 * ε)))
  have hN1 : (1 : ℝ) < (N : ℝ) := (le_max_left 1 (3 / (2 * ε))).trans_lt hN
  have hNε : 3 / (2 * ε) < (N : ℝ) := (le_max_right 1 (3 / (2 * ε))).trans_lt hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := by linarith
  have hterm_le : 3 / (2 * (N : ℝ)) ≤ ε := by
    rw [div_le_iff₀ (by positivity)]
    have h := (div_lt_iff₀ (by positivity : 0 < 2 * ε)).mp hNε
    linarith
  rw [mgl_def]
  refine Filter.limsup_le_of_le (isCoboundedUnder_mglRatio 2) ?_
  rw [Filter.eventually_atTop]
  refine ⟨N, fun n hn ↦ ?_⟩
  have hn_ge : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := hN_pos.trans_le hn_ge
  have h2mul : 2 * (mglNat 2 n : ℝ) ≤ (n : ℝ) + 3 := by
    exact_mod_cast two_mul_mglNat_two_le n
  have hdiv : (mglNat 2 n : ℝ) / (n : ℝ) ≤ 1 / 2 + 3 / (2 * (n : ℝ)) := by
    rw [div_le_iff₀ hn_pos]
    have hne : (n : ℝ) ≠ 0 := ne_of_gt hn_pos
    field_simp [hne]
    linarith
  have hmono : 3 / (2 * (n : ℝ)) ≤ 3 / (2 * (N : ℝ)) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  linarith

end MglTwo

end Papers.arxiv_2610_17602
