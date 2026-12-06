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

public import Papers.arxiv_2609_03803.PathStructure
public import PaperLib.Combinatorics.ErdosHajnal.Closures

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Int.NatAbs
import Mathlib.Tactic.IntervalCases

/-!
# Path Location and Short-Leg Obstructions in Spiders

Formalization of Sections 5.2 and 5.3 of Chang–Chia–Kuo–Lai (`arXiv:2609.03803`) on spider graphs
`SimpleGraph.spiderGraph legs`, proved under standard Lean axioms:

* Leg vertex indexing `spiderLegVertex`, exterior ball count `spiderN` (`N^{(i)}_s`), body degree,
  exact shortest-path distances, and closed-ball cardinalities in `SimpleGraph.spiderGraph legs`.
* `Papers.arxiv_2609_03803.lemma_bodypos` (`lem:bodypos`): three-way classification of simple
  paths in a spider and restriction of the body `none` to `{p_0, p_1, p_{m-2}, p_{m-1}}` when
  `m ≥ 5`.
* `Papers.arxiv_2609_03803.lemma_bodyend` (`lem:bodyend`): upper bounds on `m` when the body lies
  at an endpoint of `P_{ab}`.
* `Papers.arxiv_2609_03803.lemma_oneleg` (`lem:oneleg`): upper bounds on `m` when `P_{ab}` avoids
  the body and lies on a single leg.
* `Papers.arxiv_2609_03803.SatisfiesB2` (`eq:B2`) and `Papers.arxiv_2609_03803.lemma_B2`
  (`lem:B2`): when `P_{ab}` meets the body at `p_1` with `legs i₀ ≥ 2`, we have `m ≤ 3`, and if
  also `legs i₁ ≥ 2`, then `none ∉ S_c(G)` and `|S_c(G)| ≤ 2`.
* `Papers.arxiv_2609_03803.lemma_B2short` (`lem:B2short`): when `SatisfiesB2` holds with `k ≥ 4`
  and `m ≥ 4` (forcing `legs i₀ = 1`), `none ∉ S_c(G)`, consistent vertices `v_{i₁, j}` satisfy
  `2j + 2 > m - 2`, and `|S_c(G)| ≤ ⌈m / 2⌉ + 1 ≤ ⌈legs i₁ / 2⌉ + 2`.

## Source correspondence

* `lem:bodypos` (`spiders.tex:302-326`)
* `lem:bodyend` (`spiders.tex:328-345`)
* `lem:oneleg` (`spiders.tex:347-398`)
* `eq:B2` (`spiders.tex:407-410`), `eq:B2labels` (`spiders.tex:413-416`)
* `lem:B2` (`spiders.tex:425-493`)
* `lem:B2short` (`spiders.tex:501-542`)

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2609_03803

open SimpleGraph

section SpiderBasics

/-- The `j`-th vertex `v_{i, j}` (`1 ≤ j ≤ legs i`) on leg `i` of `spiderGraph legs`, lying at
distance `j` from the body `none`. -/
def spiderLegVertex {ι : Type*} (legs : ι → ℕ) (i : ι) (j : ℕ)
    (hj1 : 1 ≤ j) (hj2 : j ≤ legs i) : Option (Σ i : ι, Fin (legs i)) :=
  some ⟨i, ⟨j - 1, by omega⟩⟩

/-- Definitional unfolding of `spiderLegVertex`. -/
theorem spiderLegVertex_def {ι : Type*} (legs : ι → ℕ) (i : ι) (j : ℕ)
    (hj1 : 1 ≤ j) (hj2 : j ≤ legs i) :
    spiderLegVertex legs i j hj1 hj2 = some ⟨i, ⟨j - 1, by omega⟩⟩ := rfl

/-- `spiderLegVertex` is never equal to the body `none`. -/
@[simp]
theorem spiderLegVertex_ne_none {ι : Type*} (legs : ι → ℕ) (i : ι) (j : ℕ)
    (hj1 : 1 ≤ j) (hj2 : j ≤ legs i) :
    spiderLegVertex legs i j hj1 hj2 ≠ none := by
  simp [spiderLegVertex]

/-- `spiderLegVertex` is injective in `(i, j)`. -/
theorem spiderLegVertex_inj {ι : Type*} {legs : ι → ℕ} {i₁ i₂ : ι} {j₁ j₂ : ℕ}
    {h11 : 1 ≤ j₁} {h12 : j₁ ≤ legs i₁} {h21 : 1 ≤ j₂} {h22 : j₂ ≤ legs i₂}
    (h : spiderLegVertex legs i₁ j₁ h11 h12 = spiderLegVertex legs i₂ j₂ h21 h22) :
    i₁ = i₂ ∧ j₁ = j₂ := by
  simp only [spiderLegVertex, Option.some.injEq, Sigma.mk.inj_iff] at h
  rcases h with ⟨rfl, hfin⟩
  have hval := congrArg Fin.val (eq_of_heq hfin)
  dsimp only at hval
  exact ⟨rfl, by omega⟩

/-- Proof irrelevance of the bounds in `spiderLegVertex`. -/
theorem spiderLegVertex_congr {ι : Type*} (legs : ι → ℕ) (i : ι) (j : ℕ)
    (h11 : 1 ≤ j) (h12 : j ≤ legs i) (h21 : 1 ≤ j) (h22 : j ≤ legs i) :
    spiderLegVertex legs i j h11 h12 = spiderLegVertex legs i j h21 h22 := rfl

private theorem spiderLegVertex_eq_of_eq {ι : Type*} (legs : ι → ℕ) (i : ι) {j₁ j₂ : ℕ}
    (h11 : 1 ≤ j₁) (h12 : j₁ ≤ legs i) (h21 : 1 ≤ j₂) (h22 : j₂ ≤ legs i) (h : j₁ = j₂) :
    spiderLegVertex legs i j₁ h11 h12 = spiderLegVertex legs i j₂ h21 h22 := by
  subst h; rfl

/-- Every non-body vertex of `spiderGraph legs` is of the form
`spiderLegVertex legs i j hj1 hj2`. -/
theorem exists_spiderLegVertex_of_ne_none {ι : Type*} (legs : ι → ℕ)
    {x : Option (Σ i : ι, Fin (legs i))} (hx : x ≠ none) :
    ∃ (i : ι) (j : ℕ) (hj1 : 1 ≤ j) (hj2 : j ≤ legs i),
      x = spiderLegVertex legs i j hj1 hj2 := by
  rcases x with none | ⟨i, ⟨m, hm⟩⟩
  · exact absurd rfl hx
  · refine ⟨i, m + 1, by omega, by omega, ?_⟩
    simp [spiderLegVertex]

/-- Adjacency between the body `none` and a leg vertex `spiderLegVertex legs i j hj1 hj2`. -/
@[simp]
theorem spiderGraph_adj_none_spiderLegVertex {ι : Type*} (legs : ι → ℕ) (i : ι) (j : ℕ)
    (hj1 : 1 ≤ j) (hj2 : j ≤ legs i) :
    (spiderGraph legs).Adj none (spiderLegVertex legs i j hj1 hj2) ↔ j = 1 := by
  simp only [spiderLegVertex, spiderGraph_adj_none_some]
  omega

/-- Adjacency between two leg vertices in `spiderGraph legs`. -/
@[simp]
theorem spiderGraph_adj_spiderLegVertex {ι : Type*} (legs : ι → ℕ)
    (i₁ i₂ : ι) (j₁ j₂ : ℕ)
    (h11 : 1 ≤ j₁) (h12 : j₁ ≤ legs i₁) (h21 : 1 ≤ j₂) (h22 : j₂ ≤ legs i₂) :
    (spiderGraph legs).Adj (spiderLegVertex legs i₁ j₁ h11 h12)
      (spiderLegVertex legs i₂ j₂ h21 h22) ↔
      i₁ = i₂ ∧ (j₁ + 1 = j₂ ∨ j₂ + 1 = j₁) := by
  simp only [spiderLegVertex, spiderGraph_adj_some_some]
  refine and_congr_right fun hi ↦ ?_
  subst hi
  omega

/-- The number `N^{(i)}_s = ∑_{i' ≠ i} min (legs i') s` of vertices outside leg `i` at distance
at most `s` from the body `none`. -/
def spiderN {k : ℕ} (legs : Fin k → ℕ) (i : Fin k) (s : ℕ) : ℕ :=
  ∑ i' ∈ Finset.univ.erase i, min (legs i') s

/-- Definitional unfolding of `spiderN`. -/
theorem spiderN_def {k : ℕ} (legs : Fin k → ℕ) (i : Fin k) (s : ℕ) :
    spiderN legs i s = ∑ i' ∈ Finset.univ.erase i, min (legs i') s := rfl

/-- `spiderN legs i 0 = 0`. -/
@[simp]
theorem spiderN_zero {k : ℕ} (legs : Fin k → ℕ) (i : Fin k) :
    spiderN legs i 0 = 0 := by
  simp [spiderN]

/-- When all legs have positive length, `spiderN legs i 1 = k - 1`. -/
theorem spiderN_one {k : ℕ} (legs : Fin k → ℕ) (hpos : ∀ i' : Fin k, 1 ≤ legs i') (i : Fin k) :
    spiderN legs i 1 = k - 1 := by
  have hterm : ∀ i' ∈ Finset.univ.erase i, min (legs i') 1 = 1 := by
    intro i' _
    have := hpos i'
    omega
  rw [spiderN, Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_erase_of_mem
    (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]

/-- When `k = 3` and both legs other than `i` have length `≥ 2`, `spiderN legs i 2 = 4`. -/
theorem spiderN_two_of_three {k : ℕ} (hk : k = 3) (legs : Fin k → ℕ) (i : Fin k)
    (hlen : ∀ i' : Fin k, i' ≠ i → 2 ≤ legs i') :
    spiderN legs i 2 = 4 := by
  have hterm : ∀ i' ∈ Finset.univ.erase i, min (legs i') 2 = 2 := by
    intro i' hi'
    have := hlen i' (Finset.ne_of_mem_erase hi')
    omega
  rw [spiderN, Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_erase_of_mem
    (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin, hk, smul_eq_mul]

/-- The degree of the body `none` in `spiderGraph legs` equals `k` when every leg has positive
length. -/
theorem degree_spiderGraph_none {k : ℕ} (legs : Fin k → ℕ) (hpos : ∀ i : Fin k, 1 ≤ legs i) :
    (spiderGraph legs).degree none = k := by
  classical
  rw [← card_neighborFinset_eq_degree]
  have hnb : (spiderGraph legs).neighborFinset none =
      Finset.univ.image (fun i : Fin k ↦ spiderLegVertex legs i 1 le_rfl (hpos i)) := by
    ext x
    simp only [mem_neighborFinset, Finset.mem_image, Finset.mem_univ, true_and]
    refine ⟨fun hadj ↦ ?_, ?_⟩
    · have hx : x ≠ none := fun h ↦ by subst h; exact hadj
      obtain ⟨i, j, hj1, hj2, rfl⟩ := exists_spiderLegVertex_of_ne_none legs hx
      rw [spiderGraph_adj_none_spiderLegVertex] at hadj
      subst hadj
      exact ⟨i, rfl⟩
    · rintro ⟨i, rfl⟩
      exact (spiderGraph_adj_none_spiderLegVertex legs i 1 le_rfl (hpos i)).mpr rfl
  rw [hnb, Finset.card_image_of_injective _ (fun i₁ i₂ h ↦ (spiderLegVertex_inj h).1),
    Finset.card_univ, Fintype.card_fin]

private def spiderVertexDepth {ι : Type*} {legs : ι → ℕ} :
    Option (Σ i : ι, Fin (legs i)) → ℕ
  | none => 0
  | some p => p.2.val + 1

private theorem spiderVertexDepth_spiderLegVertex {ι : Type*} (legs : ι → ℕ) (i : ι) (j : ℕ)
    (hj1 : 1 ≤ j) (hj2 : j ≤ legs i) :
    spiderVertexDepth (spiderLegVertex legs i j hj1 hj2) = j := by
  simp only [spiderVertexDepth, spiderLegVertex]
  omega

private theorem spiderVertexDepth_sub_le_walk_length {ι : Type*} {legs : ι → ℕ}
    {u v : Option (Σ i : ι, Fin (legs i))} (p : (spiderGraph legs).Walk u v) :
    Int.natAbs ((spiderVertexDepth u : ℤ) - (spiderVertexDepth v : ℤ)) ≤ p.length := by
  induction p with
  | nil => simp
  | @cons x y z hxy q ih =>
    have hstep : Int.natAbs ((spiderVertexDepth x : ℤ) - (spiderVertexDepth y : ℤ)) ≤ 1 := by
      rcases x with none | px <;> rcases y with none | py
      · exact False.elim hxy
      · change py.2.1 = 0 at hxy
        simp [spiderVertexDepth, hxy]
      · change px.2.1 = 0 at hxy
        simp [spiderVertexDepth, hxy]
      · simp only [spiderGraph_adj_some_some] at hxy
        rcases hxy with ⟨_, h1 | h2⟩ <;> simp [spiderVertexDepth] <;> omega
    have htri := Int.natAbs_add_le ((spiderVertexDepth x : ℤ) - (spiderVertexDepth y : ℤ))
      ((spiderVertexDepth y : ℤ) - (spiderVertexDepth z : ℤ))
    have hsub : ((spiderVertexDepth x : ℤ) - (spiderVertexDepth y : ℤ)) +
        ((spiderVertexDepth y : ℤ) - (spiderVertexDepth z : ℤ)) =
        (spiderVertexDepth x : ℤ) - (spiderVertexDepth z : ℤ) := by ring
    rw [hsub] at htri
    simp only [Walk.length_cons]
    omega

private theorem spiderVertexDepth_add_le_walk_length {ι : Type*} {legs : ι → ℕ}
    {u v : Option (Σ i : ι, Fin (legs i))} (p : (spiderGraph legs).Walk u v) :
    ∀ {i₁ i₂ : ι} (_hne : i₁ ≠ i₂) (j₁ : Fin (legs i₁)) (j₂ : Fin (legs i₂)),
      u = some ⟨i₁, j₁⟩ → v = some ⟨i₂, j₂⟩ → j₁.val + j₂.val + 2 ≤ p.length := by
  induction p with
  | nil =>
    intro i₁ i₂ hne j₁ j₂ hu hv
    rw [hu] at hv
    exact False.elim (hne (congrArg Sigma.fst (Option.some.inj hv)))
  | @cons x y z hxy q ih =>
    intro i₁ i₂ hne j₁ j₂ hx hz
    subst hx hz
    simp only [Walk.length_cons]
    rcases y with none | ⟨iy, jy⟩
    · change j₁.val = 0 at hxy
      have hq := spiderVertexDepth_sub_le_walk_length q
      simp only [spiderVertexDepth, Nat.cast_zero, zero_sub, Int.natAbs_neg,
        Int.natAbs_natCast] at hq
      omega
    · simp only [spiderGraph_adj_some_some] at hxy
      rcases hxy with ⟨rfl, h1 | h2⟩ <;>
        have hq := ih hne jy j₂ rfl rfl <;> omega

private theorem dist_spiderGraph_none_leg_le {ι : Type*} (legs : ι → ℕ) (i : ι) (j : ℕ)
    (hj1 : 1 ≤ j) (hj2 : j ≤ legs i) :
    (spiderGraph legs).dist none (spiderLegVertex legs i j hj1 hj2) ≤ j := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hj1
  induction d with
  | zero =>
    have hadj : (spiderGraph legs).Adj none (spiderLegVertex legs i 1 le_rfl hj2) :=
      (spiderGraph_adj_none_spiderLegVertex legs i 1 le_rfl hj2).mpr rfl
    rw [dist_eq_one_iff_adj.mpr hadj]
  | succ d ih =>
    have hconn := (isTree_spiderGraph legs).connected
    have hadj : (spiderGraph legs).Adj (spiderLegVertex legs i (1 + d) (by omega) (by omega))
        (spiderLegVertex legs i (1 + (d + 1)) (by omega) hj2) :=
      (spiderGraph_adj_spiderLegVertex legs i i (1 + d) (1 + (d + 1))
        (by omega) (by omega) (by omega) hj2).mpr ⟨rfl, Or.inl (by omega)⟩
    calc (spiderGraph legs).dist none (spiderLegVertex legs i (1 + (d + 1)) (by omega) hj2)
        ≤ (spiderGraph legs).dist none (spiderLegVertex legs i (1 + d) (by omega) (by omega)) +
            (spiderGraph legs).dist (spiderLegVertex legs i (1 + d) (by omega) (by omega))
              (spiderLegVertex legs i (1 + (d + 1)) (by omega) hj2) := hconn.dist_triangle
      _ ≤ 1 + (d + 1) := by
          rw [dist_eq_one_iff_adj.mpr hadj]
          have hih : (spiderGraph legs).dist none
              (spiderLegVertex legs i (1 + d) (by omega) (by omega)) ≤ 1 + d :=
            ih (by omega) (by omega)
          omega

/-- Shortest-path distance in `spiderGraph legs` from the body `none` to `spiderLegVertex legs i j`
equals `j`. -/
@[simp]
theorem dist_spiderGraph_none_leg {ι : Type*} (legs : ι → ℕ) (i : ι) (j : ℕ)
    (hj1 : 1 ≤ j) (hj2 : j ≤ legs i) :
    (spiderGraph legs).dist none (spiderLegVertex legs i j hj1 hj2) = j := by
  have hconn := (isTree_spiderGraph legs).connected
  obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist none (spiderLegVertex legs i j hj1 hj2)
  have hlow := spiderVertexDepth_sub_le_walk_length p
  rw [hp, spiderVertexDepth_spiderLegVertex] at hlow
  simp only [spiderVertexDepth, Nat.cast_zero, zero_sub, Int.natAbs_neg, Int.natAbs_natCast] at hlow
  exact le_antisymm (dist_spiderGraph_none_leg_le legs i j hj1 hj2) hlow

/-- Shortest-path distance in `spiderGraph legs` from `spiderLegVertex legs i j` to `none`
equals `j`. -/
@[simp]
theorem dist_spiderGraph_leg_none {ι : Type*} (legs : ι → ℕ) (i : ι) (j : ℕ)
    (hj1 : 1 ≤ j) (hj2 : j ≤ legs i) :
    (spiderGraph legs).dist (spiderLegVertex legs i j hj1 hj2) none = j := by
  rw [SimpleGraph.dist_comm, dist_spiderGraph_none_leg]

private theorem dist_spiderGraph_leg_same_le_of_le {ι : Type*} (legs : ι → ℕ) (i : ι)
    {j₁ j₂ : ℕ} (h11 : 1 ≤ j₁) (h12 : j₁ ≤ legs i) (h21 : 1 ≤ j₂) (h22 : j₂ ≤ legs i)
    (hle : j₁ ≤ j₂) :
    (spiderGraph legs).dist (spiderLegVertex legs i j₁ h11 h12)
      (spiderLegVertex legs i j₂ h21 h22) ≤ j₂ - j₁ := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
  induction d with
  | zero =>
    simp [SimpleGraph.dist_self]
  | succ d ih =>
    have hconn := (isTree_spiderGraph legs).connected
    have hadj : (spiderGraph legs).Adj (spiderLegVertex legs i (j₁ + d) (by omega) (by omega))
        (spiderLegVertex legs i (j₁ + (d + 1)) h21 h22) :=
      (spiderGraph_adj_spiderLegVertex legs i i (j₁ + d) (j₁ + (d + 1))
        (by omega) (by omega) h21 h22).mpr ⟨rfl, Or.inl (by omega)⟩
    calc (spiderGraph legs).dist (spiderLegVertex legs i j₁ h11 h12)
          (spiderLegVertex legs i (j₁ + (d + 1)) h21 h22)
        ≤ (spiderGraph legs).dist (spiderLegVertex legs i j₁ h11 h12)
            (spiderLegVertex legs i (j₁ + d) (by omega) (by omega)) +
          (spiderGraph legs).dist (spiderLegVertex legs i (j₁ + d) (by omega) (by omega))
            (spiderLegVertex legs i (j₁ + (d + 1)) h21 h22) := hconn.dist_triangle
      _ ≤ (j₁ + (d + 1)) - j₁ := by
          rw [dist_eq_one_iff_adj.mpr hadj]
          have := ih (by omega) (by omega)
          omega

/-- Shortest-path distance in `spiderGraph legs` between two vertices on the same leg `i` equals
`|j₁ - j₂|`. -/
@[simp]
theorem dist_spiderGraph_leg_same {ι : Type*} (legs : ι → ℕ) (i : ι) (j₁ j₂ : ℕ)
    (h11 : 1 ≤ j₁) (h12 : j₁ ≤ legs i) (h21 : 1 ≤ j₂) (h22 : j₂ ≤ legs i) :
    (spiderGraph legs).dist (spiderLegVertex legs i j₁ h11 h12)
      (spiderLegVertex legs i j₂ h21 h22) = Int.natAbs ((j₁ : ℤ) - (j₂ : ℤ)) := by
  have hconn := (isTree_spiderGraph legs).connected
  obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist
    (spiderLegVertex legs i j₁ h11 h12) (spiderLegVertex legs i j₂ h21 h22)
  have hlow := spiderVertexDepth_sub_le_walk_length p
  rw [hp, spiderVertexDepth_spiderLegVertex, spiderVertexDepth_spiderLegVertex] at hlow
  refine le_antisymm ?_ hlow
  rcases le_total j₁ j₂ with hle | hge
  · have := dist_spiderGraph_leg_same_le_of_le legs i h11 h12 h21 h22 hle
    omega
  · rw [SimpleGraph.dist_comm]
    have := dist_spiderGraph_leg_same_le_of_le legs i h21 h22 h11 h12 hge
    omega

/-- Shortest-path distance in `spiderGraph legs` between two vertices on distinct legs `i₁ ≠ i₂`
equals `j₁ + j₂`. -/
theorem dist_spiderGraph_leg_diff {ι : Type*} (legs : ι → ℕ) {i₁ i₂ : ι} (hne : i₁ ≠ i₂)
    (j₁ j₂ : ℕ) (h11 : 1 ≤ j₁) (h12 : j₁ ≤ legs i₁) (h21 : 1 ≤ j₂) (h22 : j₂ ≤ legs i₂) :
    (spiderGraph legs).dist (spiderLegVertex legs i₁ j₁ h11 h12)
      (spiderLegVertex legs i₂ j₂ h21 h22) = j₁ + j₂ := by
  have hconn := (isTree_spiderGraph legs).connected
  obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist
    (spiderLegVertex legs i₁ j₁ h11 h12) (spiderLegVertex legs i₂ j₂ h21 h22)
  have hlow := spiderVertexDepth_add_le_walk_length p hne ⟨j₁ - 1, by omega⟩ ⟨j₂ - 1, by omega⟩
    rfl rfl
  rw [hp] at hlow
  dsimp only at hlow
  have hup : (spiderGraph legs).dist (spiderLegVertex legs i₁ j₁ h11 h12)
      (spiderLegVertex legs i₂ j₂ h21 h22) ≤ j₁ + j₂ := by
    calc (spiderGraph legs).dist (spiderLegVertex legs i₁ j₁ h11 h12)
          (spiderLegVertex legs i₂ j₂ h21 h22)
        ≤ (spiderGraph legs).dist (spiderLegVertex legs i₁ j₁ h11 h12) none +
          (spiderGraph legs).dist none (spiderLegVertex legs i₂ j₂ h21 h22) :=
          hconn.dist_triangle
      _ = j₁ + j₂ := by rw [dist_spiderGraph_leg_none, dist_spiderGraph_none_leg]
  omega

/-- Cardinality of the closed ball `N^t[none]` around the body in `spiderGraph legs`:
`1 + ∑ i, min (legs i) t`. -/
theorem card_closedBallFinset_spiderGraph_none {k : ℕ} (legs : Fin k → ℕ) (t : ℕ) :
    ((spiderGraph legs).closedBallFinset none t).card = 1 + ∑ i : Fin k, min (legs i) t := by
  classical
  have hconn := (isTree_spiderGraph legs).connected
  let legBall (i : Fin k) := (Finset.Icc 1 (min (legs i) t)).attach.image
    (fun j ↦ spiderLegVertex legs i j.1 (Finset.mem_Icc.mp j.2).1
      ((Finset.mem_Icc.mp j.2).2.trans (min_le_left _ _)))
  have hdecomp : (spiderGraph legs).closedBallFinset none t =
      insert none (Finset.univ.biUnion legBall) := by
    ext x
    rw [hconn.mem_closedBallFinset_iff, Finset.mem_insert, Finset.mem_biUnion]
    rcases eq_or_ne x none with rfl | hx
    · simp [SimpleGraph.dist_self]
    · obtain ⟨i, j, hj1, hj2, rfl⟩ := exists_spiderLegVertex_of_ne_none legs hx
      rw [dist_spiderGraph_none_leg]
      simp only [spiderLegVertex_ne_none, false_or, Finset.mem_univ, true_and, legBall,
        Finset.mem_image, Finset.mem_attach, Subtype.exists, Finset.mem_Icc]
      refine ⟨fun hjt ↦ ⟨i, j, ⟨hj1, le_min hj2 hjt⟩, rfl⟩, ?_⟩
      rintro ⟨i', j', ⟨h1, h2⟩, heq⟩
      obtain ⟨rfl, rfl⟩ := spiderLegVertex_inj heq
      exact (le_min_iff.mp h2).2
  have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin k))) legBall := by
    intro i₁ _ i₂ _ hne
    simp only [Function.onFun, Finset.disjoint_left, legBall, Finset.mem_image]
    rintro x ⟨j₁, _, rfl⟩ ⟨j₂, _, heq⟩
    exact hne (spiderLegVertex_inj heq).1.symm
  rw [hdecomp, Finset.card_insert_of_notMem (by simp [legBall]), Finset.card_biUnion hdisj,
    Nat.add_comm]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.card_image_of_injective _ (fun j₁ j₂ h ↦ Subtype.ext (spiderLegVertex_inj h).2),
    Finset.card_attach, Nat.card_Icc]
  omega

/-- Cardinality of the closed ball `N^t[v_{i, α}]` for `t ≥ α` (`spiders.tex:369`):
`min (legs i) (α + t) + 1 + spiderN legs i (t - α)`. -/
theorem card_closedBallFinset_spiderGraph_leg_of_le {k : ℕ} (legs : Fin k → ℕ) (i : Fin k)
    {α t : ℕ} (hα1 : 1 ≤ α) (hα2 : α ≤ legs i) (hαt : α ≤ t) :
    ((spiderGraph legs).closedBallFinset (spiderLegVertex legs i α hα1 hα2) t).card =
      min (legs i) (α + t) + 1 + spiderN legs i (t - α) := by
  classical
  have hconn := (isTree_spiderGraph legs).connected
  set q := spiderLegVertex legs i α hα1 hα2
  let S_same := (Finset.Icc 1 (min (legs i) (α + t))).attach.image
    (fun s ↦ spiderLegVertex legs i s.1 (Finset.mem_Icc.mp s.2).1
      ((Finset.mem_Icc.mp s.2).2.trans (min_le_left _ _)))
  let S_other := (Finset.univ.erase i).biUnion fun i' : Fin k ↦
    (Finset.Icc 1 (min (legs i') (t - α))).attach.image
      (fun s ↦ spiderLegVertex legs i' s.1 (Finset.mem_Icc.mp s.2).1
        ((Finset.mem_Icc.mp s.2).2.trans (min_le_left _ _)))
  have hdecomp : (spiderGraph legs).closedBallFinset q t = insert none (S_same ∪ S_other) := by
    ext x
    rw [hconn.mem_closedBallFinset_iff, Finset.mem_insert, Finset.mem_union]
    rcases eq_or_ne x none with rfl | hx
    · simp [q, dist_spiderGraph_leg_none, hαt]
    · obtain ⟨i', s, hs1, hs2, rfl⟩ := exists_spiderLegVertex_of_ne_none legs hx
      simp only [spiderLegVertex_ne_none, false_or]
      by_cases hi' : i' = i
      · subst hi'
        rw [dist_spiderGraph_leg_same]
        have hnot_other : spiderLegVertex legs i' s hs1 hs2 ∉ S_other := by
          simp only [S_other, Finset.mem_biUnion, Finset.mem_erase, Finset.mem_image]
          rintro ⟨i'', ⟨hne, _⟩, y, _, heq⟩
          exact hne (spiderLegVertex_inj heq).1
        simp only [hnot_other, or_false, S_same, Finset.mem_image, Finset.mem_attach,
          Subtype.exists, Finset.mem_Icc]
        refine ⟨fun hdist ↦ ⟨s, ⟨hs1, le_min hs2 (by omega)⟩, trivial, rfl⟩, ?_⟩
        rintro ⟨s', ⟨_, hle⟩, _, heq⟩
        obtain ⟨_, rfl⟩ := spiderLegVertex_inj heq
        have := (le_min_iff.mp hle).2
        omega
      · rw [dist_spiderGraph_leg_diff legs (Ne.symm hi')]
        have hnot_same : spiderLegVertex legs i' s hs1 hs2 ∉ S_same := by
          simp only [S_same, Finset.mem_image]
          rintro ⟨y, _, heq⟩
          exact hi' (spiderLegVertex_inj heq).1.symm
        simp only [hnot_same, false_or, S_other, Finset.mem_biUnion, Finset.mem_erase,
          Finset.mem_univ, and_true, Finset.mem_image, Finset.mem_attach, Subtype.exists,
          Finset.mem_Icc]
        refine ⟨fun hdist ↦ ⟨i', hi', s, ⟨hs1, le_min hs2 (by omega)⟩, trivial, rfl⟩, ?_⟩
        rintro ⟨i'', _, s', ⟨_, hle⟩, _, heq⟩
        obtain ⟨rfl, rfl⟩ := spiderLegVertex_inj heq
        have := (le_min_iff.mp hle).2
        omega
  have hnot_none : none ∉ S_same ∪ S_other := by
    simp [S_same, S_other]
  have hdisj_same_other : Disjoint S_same S_other := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [S_same, Finset.mem_image] at hx1
    simp only [S_other, Finset.mem_biUnion, Finset.mem_erase, Finset.mem_image] at hx2
    obtain ⟨y₁, _, rfl⟩ := hx1
    obtain ⟨i', ⟨hne, _⟩, y₂, _, heq⟩ := hx2
    exact hne (spiderLegVertex_inj heq).1
  have hcard_same : S_same.card = min (legs i) (α + t) := by
    simp only [S_same]
    rw [Finset.card_image_of_injective _ (fun j₁ j₂ h ↦ Subtype.ext (spiderLegVertex_inj h).2),
      Finset.card_attach, Nat.card_Icc]
    omega
  have hcard_other : S_other.card = spiderN legs i (t - α) := by
    simp only [S_other, spiderN]
    have hdisj : Set.PairwiseDisjoint (↑(Finset.univ.erase i : Finset (Fin k)))
        (fun i' : Fin k ↦ (Finset.Icc 1 (min (legs i') (t - α))).attach.image
          (fun s ↦ spiderLegVertex legs i' s.1 (Finset.mem_Icc.mp s.2).1
            ((Finset.mem_Icc.mp s.2).2.trans (min_le_left _ _)))) := by
      intro i₁ _ i₂ _ hne
      simp only [Function.onFun, Finset.disjoint_left]
      intro x hx1 hx2
      obtain ⟨j₁, _, rfl⟩ := Finset.mem_image.mp hx1
      obtain ⟨j₂, _, heq⟩ := Finset.mem_image.mp hx2
      exact hne (spiderLegVertex_inj heq).1.symm
    rw [Finset.card_biUnion hdisj]
    refine Finset.sum_congr rfl fun i' _ ↦ ?_
    rw [Finset.card_image_of_injective _ (fun j₁ j₂ h ↦ Subtype.ext (spiderLegVertex_inj h).2),
      Finset.card_attach, Nat.card_Icc]
    omega
  rw [hdecomp, Finset.card_insert_of_notMem hnot_none,
    Finset.card_union_of_disjoint hdisj_same_other, hcard_same, hcard_other]
  omega

end SpiderBasics

section WherePathCanLie

/-- Kind 1 in Lemma 5.4(a): a path in `spiderGraph legs` that avoids the body `none` and forms a
monotone subpath of a single leg `i` between indices `α` and `β`. -/
def IsLegSubpath {k : ℕ} (legs : Fin k → ℕ)
    {u v : Option (Σ i : Fin k, Fin (legs i))}
    (P : (spiderGraph legs).Walk u v) : Prop :=
  none ∉ P.support ∧
    ∃ (i : Fin k) (α β : ℕ) (hα1 : 1 ≤ α) (hα2 : α ≤ legs i)
      (hβ1 : 1 ≤ β) (hβ2 : β ≤ legs i),
      u = spiderLegVertex legs i α hα1 hα2 ∧
      v = spiderLegVertex legs i β hβ1 hβ2 ∧
      P.length = Int.natAbs ((α : ℤ) - (β : ℤ)) ∧
      ∀ t ≤ P.length, ∃ (hs1 : 1 ≤ if α ≤ β then α + t else α - t)
        (hs2 : (if α ≤ β then α + t else α - t) ≤ legs i),
        P.getVert t = spiderLegVertex legs i (if α ≤ β then α + t else α - t) hs1 hs2

/-- Kind 2 in Lemma 5.4(a): a path in `spiderGraph legs` containing the body `none` together with
an initial segment `v_{i,1}, ..., v_{i,r}` (`0 ≤ r ≤ legs i`) of a single leg `i`. -/
def IsBodyOneLegPath {k : ℕ} (legs : Fin k → ℕ)
    {u v : Option (Σ i : Fin k, Fin (legs i))}
    (P : (spiderGraph legs).Walk u v) : Prop :=
  none ∈ P.support ∧
    ((u = none ∧ v = none ∧ P.length = 0) ∨
      ∃ (i : Fin k) (r : ℕ) (hr1 : 1 ≤ r) (hr2 : r ≤ legs i),
        (∀ x ∈ P.support, x = none ∨
          ∃ (s : ℕ) (hs1 : 1 ≤ s) (hs2 : s ≤ legs i),
            s ≤ r ∧ x = spiderLegVertex legs i s hs1 hs2) ∧
        ((u = none ∧ v = spiderLegVertex legs i r hr1 hr2 ∧ P.length = r ∧
            ∀ t : ℕ, 1 ≤ t → t ≤ r → ∃ (ht1 : 1 ≤ t) (ht2 : t ≤ legs i),
              P.getVert t = spiderLegVertex legs i t ht1 ht2) ∨
          (u = spiderLegVertex legs i r hr1 hr2 ∧ v = none ∧ P.length = r ∧
            ∀ t : ℕ, t < r → ∃ (ht1 : 1 ≤ r - t) (ht2 : r - t ≤ legs i),
              P.getVert t = spiderLegVertex legs i (r - t) ht1 ht2)))

/-- Kind 3 in Lemma 5.4(a): a path in `spiderGraph legs` consisting of an initial segment of length
`r₀ ≥ 1` on a leg `i₀`, followed by `none`, followed by an initial segment of length `r₁ ≥ 1` on a
second leg `i₁ ≠ i₀`. -/
def IsTwoLegThroughBodyPath {k : ℕ} (legs : Fin k → ℕ)
    {u v : Option (Σ i : Fin k, Fin (legs i))}
    (P : (spiderGraph legs).Walk u v) : Prop :=
  none ∈ P.support ∧
    ∃ (i₀ i₁ : Fin k) (r₀ r₁ : ℕ)
      (hr₀1 : 1 ≤ r₀) (hr₀2 : r₀ ≤ legs i₀) (hr₁1 : 1 ≤ r₁) (hr₁2 : r₁ ≤ legs i₁),
      i₀ ≠ i₁ ∧
      u = spiderLegVertex legs i₀ r₀ hr₀1 hr₀2 ∧
      v = spiderLegVertex legs i₁ r₁ hr₁1 hr₁2 ∧
      P.length = r₀ + r₁ ∧
      P.getVert r₀ = none ∧
      (∀ t < r₀, ∃ (ht1 : 1 ≤ r₀ - t) (ht2 : r₀ - t ≤ legs i₀),
        P.getVert t = spiderLegVertex legs i₀ (r₀ - t) ht1 ht2) ∧
      (∀ t : ℕ, 1 ≤ t → t ≤ r₁ → ∃ (ht1 : 1 ≤ t) (ht2 : t ≤ legs i₁),
        P.getVert (r₀ + t) = spiderLegVertex legs i₁ t ht1 ht2)

/-- **Lemma 5.4(a) (`lem:bodypos`)**: Every simple path `P` in `spiderGraph legs` belongs to
exactly one of the three kinds `IsLegSubpath`, `IsBodyOneLegPath`, or `IsTwoLegThroughBodyPath`. -/
theorem lemma_bodypos_part1 {k : ℕ} (legs : Fin k → ℕ)
    {u v : Option (Σ i : Fin k, Fin (legs i))}
    {P : (spiderGraph legs).Walk u v} (hP : P.IsPath) :
    Xor (IsLegSubpath legs P)
      (Xor (IsBodyOneLegPath legs P) (IsTwoLegThroughBodyPath legs P)) := by
  have hex : IsLegSubpath legs P ∨ IsBodyOneLegPath legs P ∨ IsTwoLegThroughBodyPath legs P := by
    induction P with
    | @nil u_nil =>
      rcases eq_or_ne u_nil none with rfl | hu
      · right; left
        exact ⟨by simp, Or.inl ⟨rfl, rfl, rfl⟩⟩
      · obtain ⟨i, α, hα1, hα2, rfl⟩ := exists_spiderLegVertex_of_ne_none legs hu
        left
        refine ⟨by simp [spiderLegVertex], i, α, α, hα1, hα2, hα1, hα2, rfl, rfl, by simp, ?_⟩
        intro t ht
        simp only [Walk.length_nil, Nat.le_zero] at ht
        subst ht
        refine ⟨by simp [hα1], by simp [hα2], ?_⟩
        simp
    | @cons x y z hxy Q ih =>
      have hQ : Q.IsPath := hP.of_cons
      have hx_not_Q : x ∉ Q.support := (Walk.cons_isPath_iff hxy Q).mp hP |>.2
      rcases ih hQ with h1 | h2 | h3
      · -- `Q` is `IsLegSubpath`
        obtain ⟨hnone_Q, i, α, β, hα1, hα2, hβ1, hβ2, rfl, rfl, hlen_Q, hget_Q⟩ := h1
        rcases eq_or_ne x none with rfl | hx
        · -- `x = none`, so `α = 1` and `cons hxy Q` is `IsBodyOneLegPath`
          rw [spiderGraph_adj_none_spiderLegVertex] at hxy
          subst hxy
          right; left
          refine ⟨by simp, Or.inr ⟨i, β, hβ1, hβ2, ?_,
            Or.inl ⟨rfl, rfl, by simp [hlen_Q]; omega, ?_⟩⟩⟩
          · intro w hw
            simp only [Walk.support_cons, List.mem_cons] at hw
            rcases hw with rfl | hw
            · exact Or.inl rfl
            · obtain ⟨t, ht_eq, ht_le⟩ := Walk.mem_support_iff_exists_getVert.mp hw
              obtain ⟨hs1, hs2, hgt⟩ := hget_Q t ht_le
              simp only [hβ1, ↓reduceIte] at hs1 hs2 hgt
              right
              refine ⟨1 + t, hs1, hs2, by omega, ?_⟩
              rw [← ht_eq, hgt]
          · intro t ht1 ht2
            obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le ht1
            obtain ⟨hs1, hs2, hgt⟩ := hget_Q m (by omega)
            simp only [hβ1, ↓reduceIte] at hs1 hs2 hgt
            refine ⟨by omega, by omega, ?_⟩
            have hidx : (Walk.cons hxy Q).getVert (1 + m) = (Walk.cons hxy Q).getVert (m + 1) :=
              congrArg _ (by omega)
            rw [hidx, Walk.getVert_cons_succ, hgt]
        · -- `x = v_{i', s}`, adjacent to `v_{i, α}`
          obtain ⟨i', s, hs1, hs2, rfl⟩ := exists_spiderLegVertex_of_ne_none legs hx
          rw [spiderGraph_adj_spiderLegVertex] at hxy
          obtain ⟨rfl, hadj_s⟩ := hxy
          have hnone_P : none ∉ (Walk.cons hxy Q).support := by
            simp [Walk.support_cons, hnone_Q, ne_comm]
          have hdir_step : (α < β → s < α) ∧ (β < α → α < s) := by
            refine ⟨fun hαβ ↦ ?_, fun hβα ↦ ?_⟩
            · rcases hadj_s with hs_succ | hs_pred
              · omega
              · obtain ⟨a1, a2, hgt1⟩ := hget_Q 1 (by omega)
                have hle_ab : α ≤ β := le_of_lt hαβ
                simp only [hle_ab, ↓reduceIte] at a1 a2 hgt1
                have heq : spiderLegVertex legs i' s hs1 hs2 = Q.getVert 1 :=
                  (spiderLegVertex_eq_of_eq legs i' hs1 hs2 a1 a2 (by omega)).trans hgt1.symm
                exact False.elim (hx_not_Q (heq ▸ Q.getVert_mem_support 1))
            · rcases hadj_s with hs_succ | hs_pred
              · obtain ⟨a1, a2, hgt1⟩ := hget_Q 1 (by omega)
                have hnot_le : ¬ α ≤ β := by omega
                simp only [hnot_le, ↓reduceIte] at a1 a2 hgt1
                have heq : spiderLegVertex legs i' s hs1 hs2 = Q.getVert 1 :=
                  (spiderLegVertex_eq_of_eq legs i' hs1 hs2 a1 a2 (by omega)).trans hgt1.symm
                exact False.elim (hx_not_Q (heq ▸ Q.getVert_mem_support 1))
              · omega
          left
          refine ⟨hnone_P, i', s, β, hs1, hs2, hβ1, hβ2, rfl, rfl, ?_, ?_⟩
          · rcases lt_trichotomy α β with hαβ | rfl | hβα
            · have := hdir_step.1 hαβ; simp only [Walk.length_cons, hlen_Q]; omega
            · simp only [Walk.length_cons, hlen_Q]; omega
            · have := hdir_step.2 hβα; simp only [Walk.length_cons, hlen_Q]; omega
          · intro t ht
            cases t with
            | zero =>
              refine ⟨by split_ifs <;> omega, by split_ifs <;> omega, ?_⟩
              simp only [Walk.getVert_zero]
              exact spiderLegVertex_eq_of_eq legs i' hs1 hs2 _ _ (by split_ifs <;> omega)
            | succ t =>
              simp only [Walk.length_cons] at ht
              obtain ⟨hs1', hs2', hgt⟩ := hget_Q t (by omega)
              rcases lt_trichotomy α β with hαβ | rfl | hβα
              · have hs_lt := hdir_step.1 hαβ
                have hsb : s ≤ β := by omega
                have hab : α ≤ β := le_of_lt hαβ
                simp only [hsb, hab, ↓reduceIte] at hs1' hs2' hgt ⊢
                refine ⟨by omega, by omega, ?_⟩
                rw [Walk.getVert_cons_succ, hgt]
                exact spiderLegVertex_eq_of_eq legs i' hs1' hs2' _ _ (by omega)
              · have ht0 : t = 0 := by omega
                subst ht0
                simp only [le_rfl, ↓reduceIte, add_zero] at hs1' hs2' hgt
                refine ⟨by split_ifs <;> omega, by split_ifs <;> omega, ?_⟩
                rw [Walk.getVert_cons_succ, hgt]
                exact spiderLegVertex_eq_of_eq legs i' hs1' hs2' _ _ (by split_ifs <;> omega)
              · have hs_gt := hdir_step.2 hβα
                have hnot_sb : ¬ s ≤ β := by omega
                have hnot_ab : ¬ α ≤ β := by omega
                simp only [hnot_sb, hnot_ab, ↓reduceIte] at hs1' hs2' hgt ⊢
                refine ⟨by omega, by omega, ?_⟩
                rw [Walk.getVert_cons_succ, hgt]
                exact spiderLegVertex_eq_of_eq legs i' hs1' hs2' _ _ (by omega)
      · -- `Q` is `IsBodyOneLegPath`
        obtain ⟨hnone_Q, hcases_Q⟩ := h2
        have hx_ne_none : x ≠ none := fun h ↦ hx_not_Q (h ▸ hnone_Q)
        obtain ⟨i', s, hs1, hs2, rfl⟩ := exists_spiderLegVertex_of_ne_none legs hx_ne_none
        rcases hcases_Q with ⟨rfl, rfl, hlen_Q⟩ | ⟨i, r, hr1, hr2, hsupp_Q, hdir_Q⟩
        · -- `Q` is trivial `[none]`
          have hxy' : (spiderGraph legs).Adj none (spiderLegVertex legs i' s hs1 hs2) := hxy.symm
          rw [spiderGraph_adj_none_spiderLegVertex] at hxy'
          subst hxy'
          right; left
          refine ⟨by simp, Or.inr ⟨i', 1, le_rfl, hs2, ?_,
            Or.inr ⟨rfl, rfl, by simp [hlen_Q], ?_⟩⟩⟩
          · intro w hw
            simp only [Walk.support_cons, List.mem_cons] at hw
            rcases hw with rfl | hw
            · exact Or.inr ⟨1, le_rfl, hs2, le_rfl, rfl⟩
            · obtain ⟨t, ht_eq, ht_le⟩ := Walk.mem_support_iff_exists_getVert.mp hw
              have ht0 : t = 0 := by omega
              subst ht0
              rw [Walk.getVert_zero] at ht_eq
              exact Or.inl ht_eq.symm
          · intro t ht
            interval_cases t
            exact ⟨le_rfl, hs2, rfl⟩
        · rcases hdir_Q with ⟨rfl, rfl, hlen_Q, hget_Q⟩ | ⟨rfl, rfl, hlen_Q, hget_Q⟩
          · -- `Q` goes from `none` to `v_{i, r}`, so `x = v_{i', 1}` with `i' ≠ i` (Kind 3)
            have hxy' : (spiderGraph legs).Adj none (spiderLegVertex legs i' s hs1 hs2) := hxy.symm
            rw [spiderGraph_adj_none_spiderLegVertex] at hxy'
            subst hxy'
            have hi_ne : i' ≠ i := by
              rintro rfl
              obtain ⟨ht1, ht2, hgt1⟩ := hget_Q 1 le_rfl hr1
              have heq : spiderLegVertex legs i' 1 le_rfl hs2 = Q.getVert 1 := by
                rw [hgt1]
              exact hx_not_Q (heq ▸ Q.getVert_mem_support 1)
            right; right
            refine ⟨by simp, i', i, 1, r, le_rfl, hs2, hr1, hr2, hi_ne, rfl, rfl,
              by simp [hlen_Q]; omega, ?_, ?_, ?_⟩
            · simp
            · intro t ht
              interval_cases t
              exact ⟨le_rfl, hs2, rfl⟩
            · intro t ht1 ht2
              obtain ⟨ht1', ht2', hgt⟩ := hget_Q t ht1 ht2
              refine ⟨ht1', ht2', ?_⟩
              have hidx : 1 + t = t + 1 := by omega
              rw [hidx, Walk.getVert_cons_succ, hgt]
          · -- `Q` goes from `v_{i, r}` to `none`, so `x = v_{i, r + 1}` (Kind 2)
            rw [spiderGraph_adj_spiderLegVertex] at hxy
            obtain ⟨rfl, hadj_s⟩ := hxy
            have hs_eq : s = r + 1 := by
              rcases hadj_s with hs_succ | hs_pred
              · exfalso
                by_cases hr1_eq : r = 1
                · subst hr1_eq
                  omega
                · obtain ⟨ht1, ht2, hgt1⟩ := hget_Q 1 (by omega)
                  have heq : spiderLegVertex legs i' s hs1 hs2 = Q.getVert 1 :=
                    (spiderLegVertex_eq_of_eq legs i' hs1 hs2 ht1 ht2 (by omega)).trans hgt1.symm
                  exact hx_not_Q (heq ▸ Q.getVert_mem_support 1)
              · omega
            subst hs_eq
            right; left
            refine ⟨by simp [hnone_Q], Or.inr ⟨i', r + 1, by omega, hs2, ?_,
              Or.inr ⟨rfl, rfl, by simp [hlen_Q], ?_⟩⟩⟩
            · intro w hw
              simp only [Walk.support_cons, List.mem_cons] at hw
              rcases hw with rfl | hw
              · exact Or.inr ⟨r + 1, by omega, hs2, le_rfl, rfl⟩
              · rcases hsupp_Q w hw with rfl | ⟨s', hs1', hs2', hsr', rfl⟩
                · exact Or.inl rfl
                · exact Or.inr ⟨s', hs1', hs2', by omega, rfl⟩
            · intro t ht
              cases t with
              | zero =>
                refine ⟨by omega, by omega, ?_⟩
                simp only [Walk.getVert_zero]
                exact spiderLegVertex_eq_of_eq legs i' hs1 hs2 _ _ (by omega)
              | succ t =>
                obtain ⟨ht1', ht2', hgt⟩ := hget_Q t (by omega)
                refine ⟨by omega, by omega, ?_⟩
                rw [Walk.getVert_cons_succ, hgt]
                exact spiderLegVertex_eq_of_eq legs i' ht1' ht2' _ _ (by omega)
      · -- `Q` is `IsTwoLegThroughBodyPath`, so `cons hxy Q` is `IsTwoLegThroughBodyPath`
        obtain ⟨hnone_Q, i₀, i₁, r₀, r₁, hr₀1, hr₀2, hr₁1, hr₁2, hi_ne, rfl, rfl, hlen_Q,
          hbody_Q, hleg0_Q, hleg1_Q⟩ := h3
        have hx_ne_none : x ≠ none := fun h ↦ hx_not_Q (h ▸ hnone_Q)
        obtain ⟨i', s, hs1, hs2, rfl⟩ := exists_spiderLegVertex_of_ne_none legs hx_ne_none
        rw [spiderGraph_adj_spiderLegVertex] at hxy
        obtain ⟨rfl, hadj_s⟩ := hxy
        have hs_eq : s = r₀ + 1 := by
          rcases hadj_s with hs_succ | hs_pred
          · exfalso
            by_cases hr₀_eq : r₀ = 1
            · subst hr₀_eq
              omega
            · obtain ⟨ht1, ht2, hgt1⟩ := hleg0_Q 1 (by omega)
              have heq : spiderLegVertex legs i' s hs1 hs2 = Q.getVert 1 :=
                (spiderLegVertex_eq_of_eq legs i' hs1 hs2 ht1 ht2 (by omega)).trans hgt1.symm
              exact hx_not_Q (heq ▸ Q.getVert_mem_support 1)
          · omega
        subst hs_eq
        right; right
        refine ⟨by simp [hnone_Q], i', i₁, r₀ + 1, r₁, by omega, hs2, hr₁1, hr₁2, hi_ne,
          rfl, rfl, by simp [hlen_Q]; omega, ?_, ?_, ?_⟩
        · rw [Walk.getVert_cons_succ, hbody_Q]
        · intro t ht
          cases t with
          | zero =>
            refine ⟨by omega, by omega, ?_⟩
            simp only [Walk.getVert_zero]
            exact spiderLegVertex_eq_of_eq legs i' hs1 hs2 _ _ (by omega)
          | succ t =>
            obtain ⟨ht1', ht2', hgt⟩ := hleg0_Q t (by omega)
            refine ⟨by omega, by omega, ?_⟩
            rw [Walk.getVert_cons_succ, hgt]
            exact spiderLegVertex_eq_of_eq legs i' ht1' ht2' _ _ (by omega)
        · intro t ht1 ht2
          obtain ⟨ht1', ht2', hgt⟩ := hleg1_Q t ht1 ht2
          refine ⟨ht1', ht2', ?_⟩
          have hidx : r₀ + 1 + t = (r₀ + t) + 1 := by omega
          rw [hidx, Walk.getVert_cons_succ, hgt]
  have hexcl_23 : ¬ (IsBodyOneLegPath legs P ∧ IsTwoLegThroughBodyPath legs P) := by
    rintro ⟨⟨_, hcases2⟩, ⟨_, i₀, i₁, r₀, r₁, hr₀1, hr₀2, hr₁1, hr₁2, hi_ne, hu3, hv3, _⟩⟩
    rcases hcases2 with ⟨hu2, _, _⟩ | ⟨i, r, hr1, hr2, hsupp2, _⟩
    · exact spiderLegVertex_ne_none legs i₀ r₀ hr₀1 hr₀2 (hu3.symm.trans hu2)
    · rcases hsupp2 u P.start_mem_support with hu_none | ⟨s₀, _, _, _, hu_leg⟩
      · exact spiderLegVertex_ne_none legs i₀ r₀ hr₀1 hr₀2 (hu3.symm.trans hu_none)
      · rcases hsupp2 v P.end_mem_support with hv_none | ⟨s₁, _, _, _, hv_leg⟩
        · exact spiderLegVertex_ne_none legs i₁ r₁ hr₁1 hr₁2 (hv3.symm.trans hv_none)
        · exact hi_ne ((spiderLegVertex_inj (hu3.symm.trans hu_leg)).1.trans
            (spiderLegVertex_inj (hv3.symm.trans hv_leg)).1.symm)
  rcases hex with h1 | h2 | h3
  · exact Or.inl ⟨h1, by rintro (⟨h2, _⟩ | ⟨h3, _⟩) <;> first | exact h1.1 h2.1 | exact h1.1 h3.1⟩
  · exact Or.inr ⟨Or.inl ⟨h2, fun h3 ↦ hexcl_23 ⟨h2, h3⟩⟩, fun h1 ↦ h1.1 h2.1⟩
  · exact Or.inr ⟨Or.inr ⟨h3, fun h2 ↦ hexcl_23 ⟨h2, h3⟩⟩, fun h1 ↦ h1.1 h3.1⟩

/-- **Lemma 5.4(b) (`lem:bodypos`)**: If `m = (hT.uniquePath a b).length + 1 ≥ 5` and the body
`none` lies on `P_{ab}`, then `none` must be one of the first two or last two vertices
`{p.getVert 0, p.getVert 1, p.getVert (m - 2), p.getVert (m - 1)}`. -/
theorem lemma_bodypos_part2 {k : ℕ} (hk : 3 ≤ k) (legs : Fin k → ℕ)
    (hpos : ∀ i : Fin k, 1 ≤ legs i)
    (c : VertexLabeling (Option (Σ i : Fin k, Fin (legs i))))
    (hS : 2 ≤ (consistentSet (spiderGraph legs) c).card)
    {a b : Option (Σ i : Fin k, Fin (legs i))}
    (ha_mem : a ∈ consistentSet (spiderGraph legs) c)
    (hb_mem : b ∈ consistentSet (spiderGraph legs) c)
    (ha_min : ∀ x ∈ consistentSet (spiderGraph legs) c, oneBasedLabel c a ≤ oneBasedLabel c x)
    (hb_max : ∀ x ∈ consistentSet (spiderGraph legs) c, oneBasedLabel c x ≤ oneBasedLabel c b)
    (hm5 : 5 ≤ ((isTree_spiderGraph legs).uniquePath a b).length + 1)
    (hnone : none ∈ ((isTree_spiderGraph legs).uniquePath a b).support) :
    let p := (isTree_spiderGraph legs).uniquePath a b
    let m := p.length + 1
    none ∈ ({p.getVert 0, p.getVert 1, p.getVert (m - 2), p.getVert (m - 1)} : Finset _) := by
  classical
  dsimp only
  set hT := isTree_spiderGraph legs
  set p := hT.uniquePath a b
  set m := p.length + 1
  obtain ⟨r, hr_eq, hr_le⟩ := Walk.mem_support_iff_exists_getVert.mp hnone
  simp only [Finset.mem_insert, Finset.mem_singleton]
  by_cases hr0 : r = 0
  · exact Or.inl (hr0 ▸ hr_eq.symm)
  by_cases hr1 : r = 1
  · exact Or.inr (Or.inl (hr1 ▸ hr_eq.symm))
  by_cases hrm2 : r = m - 2
  · exact Or.inr (Or.inr (Or.inl (hrm2 ▸ hr_eq.symm)))
  by_cases hrm1 : r = m - 1
  · exact Or.inr (Or.inr (Or.inr (hrm1 ▸ hr_eq.symm)))
  exfalso
  have hr_ge2 : 2 ≤ r := by omega
  have hr_le : r + 2 ≤ p.length + 1 - 1 := by
    dsimp [m] at hrm2 hrm1
    omega
  have hdeg2 := (corollary_branch hT c hS ha_mem hb_mem ha_min hb_max).2.2 r hr_ge2 hr_le
  rw [hr_eq, degree_spiderGraph_none legs hpos] at hdeg2
  omega

/-- **Lemma 5.4 (`lem:bodypos`)**: Combined statement of parts (a) and (b) for
`spiderGraph legs`. -/
theorem lemma_bodypos {k : ℕ} (hk : 3 ≤ k) (legs : Fin k → ℕ)
    (hpos : ∀ i : Fin k, 1 ≤ legs i)
    (c : VertexLabeling (Option (Σ i : Fin k, Fin (legs i))))
    (hS : 2 ≤ (consistentSet (spiderGraph legs) c).card)
    {a b : Option (Σ i : Fin k, Fin (legs i))}
    (ha_mem : a ∈ consistentSet (spiderGraph legs) c)
    (hb_mem : b ∈ consistentSet (spiderGraph legs) c)
    (ha_min : ∀ x ∈ consistentSet (spiderGraph legs) c, oneBasedLabel c a ≤ oneBasedLabel c x)
    (hb_max : ∀ x ∈ consistentSet (spiderGraph legs) c, oneBasedLabel c x ≤ oneBasedLabel c b) :
    (∀ {u v : Option (Σ i : Fin k, Fin (legs i))}
      {P : (spiderGraph legs).Walk u v}, P.IsPath →
      Xor (IsLegSubpath legs P)
        (Xor (IsBodyOneLegPath legs P) (IsTwoLegThroughBodyPath legs P))) ∧
    (5 ≤ ((isTree_spiderGraph legs).uniquePath a b).length + 1 →
      none ∈ ((isTree_spiderGraph legs).uniquePath a b).support →
      let p := (isTree_spiderGraph legs).uniquePath a b
      let m := p.length + 1
      none ∈ ({p.getVert 0, p.getVert 1, p.getVert (m - 2), p.getVert (m - 1)} : Finset _)) :=
  ⟨fun hP ↦ lemma_bodypos_part1 legs hP,
    fun hm5 hnone ↦ lemma_bodypos_part2 hk legs hpos c hS ha_mem hb_mem ha_min hb_max hm5 hnone⟩

/-- **Lemma 5.5 (`lem:bodyend`)**: Assume `none ∈ {p.getVert 0, p.getVert (m - 1)}`
(`w ∈ {p_1, p_m}`). Then:
1. If `k ≥ 4`, then `m ≤ 2`.
2. If `k = 3` and every leg has length at least `2`, then `m ≤ 3`. -/
theorem lemma_bodyend {k : ℕ} (legs : Fin k → ℕ)
    (hpos : ∀ i : Fin k, 1 ≤ legs i)
    (c : VertexLabeling (Option (Σ i : Fin k, Fin (legs i))))
    (hS : 2 ≤ (consistentSet (spiderGraph legs) c).card)
    {a b : Option (Σ i : Fin k, Fin (legs i))}
    (ha_mem : a ∈ consistentSet (spiderGraph legs) c)
    (hb_mem : b ∈ consistentSet (spiderGraph legs) c)
    (ha_min : ∀ x ∈ consistentSet (spiderGraph legs) c, oneBasedLabel c a ≤ oneBasedLabel c x)
    (hb_max : ∀ x ∈ consistentSet (spiderGraph legs) c, oneBasedLabel c x ≤ oneBasedLabel c b)
    (hend : let p := (isTree_spiderGraph legs).uniquePath a b
      let m := p.length + 1
      none ∈ ({p.getVert 0, p.getVert (m - 1)} : Finset _)) :
    let m := ((isTree_spiderGraph legs).uniquePath a b).length + 1
    (4 ≤ k → m ≤ 2) ∧ (k = 3 → (∀ i : Fin k, 2 ≤ legs i) → m ≤ 3) := by
  classical
  dsimp only at hend ⊢
  set hT := isTree_spiderGraph legs
  set p := hT.uniquePath a b
  set m := p.length + 1
  simp only [Finset.mem_insert, Finset.mem_singleton, Walk.getVert_zero] at hend
  have hab_none : a = none ∨ b = none := by
    rcases hend with h0 | hm1
    · exact Or.inl h0.symm
    · have hsub : m - 1 = p.length := by omega
      rw [hsub, Walk.getVert_length] at hm1
      exact Or.inr hm1.symm
  have hball_none : ∀ t : ℕ, 1 ≤ t → t + 2 ≤ m →
      ((spiderGraph legs).closedBallFinset none t).card ≤ 2 * t + 2 := by
    intro t ht1 ht2
    have hbg := corollary_ballgrowth hT c hS ha_mem hb_mem ha_min hb_max ht1 ht2
    rcases hab_none with rfl | rfl
    · exact hbg.2.1
    · exact hbg.2.2.2
  refine ⟨fun hk4 ↦ ?_, fun hk3 hlen2 ↦ ?_⟩
  · by_contra hm3
    have h1 := hball_none 1 le_rfl (by omega)
    rw [card_closedBallFinset_spiderGraph_none] at h1
    have hsum : ∑ i : Fin k, min (legs i) 1 = k := by
      have hterm : ∀ i ∈ (Finset.univ : Finset (Fin k)), min (legs i) 1 = 1 := by
        intro i _
        have := hpos i
        omega
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        smul_eq_mul, mul_one]
    omega
  · by_contra hm4
    have h2 := hball_none 2 (by omega) (by omega)
    rw [card_closedBallFinset_spiderGraph_none] at h2
    have hsum : ∑ i : Fin k, min (legs i) 2 = 2 * k := by
      have hterm : ∀ i ∈ (Finset.univ : Finset (Fin k)), min (legs i) 2 = 2 := by
        intro i _
        have := hlen2 i
        omega
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        smul_eq_mul, mul_comm]
    omega

/-- **Lemma 5.6 (`lem:oneleg`)**: If `none ∉ (hT.uniquePath a b).support`, then `P_{ab}` lies on a
single leg `i` and:
1. If `k ≥ 4`, then `m ≤ (legs i + 1) / 2 + 1` (`⌈ℓ_i / 2⌉ + 1`).
2. If `k = 3` and `legs i' ≥ 2` for every `i' ≠ i`, then `m ≤ legs i / 2 + 2`
   (`⌊ℓ_i / 2⌋ + 2`). -/
theorem lemma_oneleg {k : ℕ} (legs : Fin k → ℕ)
    (hpos : ∀ i : Fin k, 1 ≤ legs i)
    (c : VertexLabeling (Option (Σ i : Fin k, Fin (legs i))))
    (hS : 2 ≤ (consistentSet (spiderGraph legs) c).card)
    {a b : Option (Σ i : Fin k, Fin (legs i))}
    (ha_mem : a ∈ consistentSet (spiderGraph legs) c)
    (hb_mem : b ∈ consistentSet (spiderGraph legs) c)
    (ha_min : ∀ x ∈ consistentSet (spiderGraph legs) c, oneBasedLabel c a ≤ oneBasedLabel c x)
    (hb_max : ∀ x ∈ consistentSet (spiderGraph legs) c, oneBasedLabel c x ≤ oneBasedLabel c b)
    (hnone : none ∉ ((isTree_spiderGraph legs).uniquePath a b).support) :
    let m := ((isTree_spiderGraph legs).uniquePath a b).length + 1
    ∃ i : Fin k,
      (∀ x ∈ ((isTree_spiderGraph legs).uniquePath a b).support,
        ∃ (s : ℕ) (hs1 : 1 ≤ s) (hs2 : s ≤ legs i), x = spiderLegVertex legs i s hs1 hs2) ∧
      (4 ≤ k → m ≤ (legs i + 1) / 2 + 1) ∧
      (k = 3 → (∀ i' : Fin k, i' ≠ i → 2 ≤ legs i') → m ≤ legs i / 2 + 2) := by
  classical
  dsimp only
  set hT := isTree_spiderGraph legs
  set p := hT.uniquePath a b
  set m := p.length + 1
  have hclass := lemma_bodypos_part1 legs (hT.uniquePath_isPath a b)
  have hleg : IsLegSubpath legs p := by
    rcases hclass with ⟨h1, _⟩ | ⟨h2, _⟩
    · exact h1
    · exfalso
      rcases h2 with ⟨h2, _⟩ | ⟨h3, _⟩
      · exact hnone h2.1
      · exact hnone h3.1
  obtain ⟨_, i, α, β, hα1, hα2, hβ1, hβ2, ha_eq, hb_eq, hlen_p, hget_p⟩ := hleg
  have hab_ne : a ≠ b := by
    intro heq
    subst heq
    obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp hS
    have h1 := ha_min x hx
    have h2 := hb_max x hx
    have h3 := ha_min y hy
    have h4 := hb_max y hy
    exact hxy (oneBasedLabel_injective c (by omega))
  have hαβ_ne : α ≠ β := by
    rintro rfl
    exact hab_ne (ha_eq.trans hb_eq.symm)
  set α₀ := min α β
  set β₀ := max α β
  have hα₀1 : 1 ≤ α₀ := le_min hα1 hβ1
  have hβ₀2 : β₀ ≤ legs i := max_le hα2 hβ2
  have hα₀_lt_β₀ : α₀ < β₀ := by
    dsimp [α₀, β₀]; omega
  have hm_eq : m = β₀ - α₀ + 1 := by
    dsimp [m, α₀, β₀]
    rw [hlen_p]
    omega
  set q := spiderLegVertex legs i α₀ hα₀1 (by omega)
  have hq_ab : q = a ∨ q = b := by
    rcases le_total α β with hle | hge
    · left
      have hα₀_eq : α₀ = α := min_eq_left hle
      rw [ha_eq]
      exact spiderLegVertex_eq_of_eq legs i hα₀1 _ hα1 hα2 hα₀_eq
    · right
      have hα₀_eq : α₀ = β := min_eq_right hge
      rw [hb_eq]
      exact spiderLegVertex_eq_of_eq legs i hα₀1 _ hβ1 hβ2 hα₀_eq
  have hball_q : ∀ t : ℕ, 1 ≤ t → t + 2 ≤ m →
      ((spiderGraph legs).closedBallFinset q t).card ≤ 2 * t + 2 := by
    intro t ht1 ht2
    have hbg := corollary_ballgrowth hT c hS ha_mem hb_mem ha_min hb_max ht1 ht2
    rcases hq_ab with hqa | hqb
    · rw [hqa]; exact hbg.2.1
    · rw [hqb]; exact hbg.2.2.2
  refine ⟨i, ?_, fun hk4 ↦ ?_, fun hk3 hlen2 ↦ ?_⟩
  · intro x hx
    obtain ⟨t, ht_eq, ht_le⟩ := Walk.mem_support_iff_exists_getVert.mp hx
    obtain ⟨hs1, hs2, hgt⟩ := hget_p t ht_le
    refine ⟨if α ≤ β then α + t else α - t, hs1, hs2, ?_⟩
    rw [← ht_eq, hgt]
  · have hm_le : m ≤ α₀ + 2 := by
      by_contra hgt
      have h1 := hball_q (α₀ + 1) (by omega) (by omega)
      rw [card_closedBallFinset_spiderGraph_leg_of_le legs i hα₀1 (by omega) (by omega)] at h1
      have hsub : (α₀ + 1) - α₀ = 1 := by omega
      rw [hsub, spiderN_one legs hpos i] at h1
      have hmin : min (legs i) (α₀ + (α₀ + 1)) = 2 * α₀ + 1 := by omega
      omega
    omega
  · have hm_le : m ≤ α₀ + 3 := by
      by_contra hgt
      have h1 := hball_q (α₀ + 2) (by omega) (by omega)
      rw [card_closedBallFinset_spiderGraph_leg_of_le legs i hα₀1 (by omega) (by omega)] at h1
      have hsub : (α₀ + 2) - α₀ = 2 := by omega
      rw [hsub, spiderN_two_of_three hk3 legs i hlen2] at h1
      have hmin : min (legs i) (α₀ + (α₀ + 2)) = 2 * α₀ + 2 := by omega
      omega
    omega

end WherePathCanLie

section PathMeetingBodyNearEnd

/-- Configuration `(5.3)` (`eq:B2`, `spiders.tex:407-410`): `P_{ab}` is a path of the third kind
in Lemma 5.4(a) (`m ≥ 3`) whose initial segment on leg `i₀` has length `1`, so that
`a = p.getVert 0 = v_{i₀, 1}`, `none = p.getVert 1`, and `p.getVert r = v_{i₁, r - 1}` for
`2 ≤ r < m`, where `i₀ ≠ i₁`. -/
def SatisfiesB2 {k : ℕ} (legs : Fin k → ℕ)
    (a b : Option (Σ i : Fin k, Fin (legs i))) (i₀ i₁ : Fin k) : Prop :=
  let p := (isTree_spiderGraph legs).uniquePath a b
  let m := p.length + 1
  i₀ ≠ i₁ ∧ 3 ≤ m ∧
    (∃ (h1 : 1 ≤ legs i₀), p.getVert 0 = spiderLegVertex legs i₀ 1 le_rfl h1) ∧
    p.getVert 1 = none ∧
    (∀ (r : ℕ) (hr2 : 2 ≤ r) (hrm : r < m),
      ∃ (hr_leg : r - 1 ≤ legs i₁),
        p.getVert r = spiderLegVertex legs i₁ (r - 1) (by omega) hr_leg)

/-- Definitional unfolding of `SatisfiesB2`. -/
theorem satisfiesB2_def {k : ℕ} (legs : Fin k → ℕ)
    (a b : Option (Σ i : Fin k, Fin (legs i))) (i₀ i₁ : Fin k) :
    SatisfiesB2 legs a b i₀ i₁ =
      (let p := (isTree_spiderGraph legs).uniquePath a b
       let m := p.length + 1
       i₀ ≠ i₁ ∧ 3 ≤ m ∧
         (∃ (h1 : 1 ≤ legs i₀), p.getVert 0 = spiderLegVertex legs i₀ 1 le_rfl h1) ∧
         p.getVert 1 = none ∧
         (∀ (r : ℕ) (hr2 : 2 ≤ r) (_hrm : r < m),
           ∃ (hr_leg : r - 1 ≤ legs i₁),
             p.getVert r = spiderLegVertex legs i₁ (r - 1) (by omega) hr_leg)) := rfl

private theorem satisfiesB2_bounds {k : ℕ} {legs : Fin k → ℕ}
    {a b : Option (Σ i : Fin k, Fin (legs i))} {i₀ i₁ : Fin k}
    (hb2 : SatisfiesB2 legs a b i₀ i₁) :
    let p := (isTree_spiderGraph legs).uniquePath a b
    let m := p.length + 1
    i₀ ≠ i₁ ∧ 3 ≤ m ∧ 1 ≤ legs i₀ ∧ m - 2 ≤ legs i₁ ∧
      (∀ (h1 : 1 ≤ legs i₀), a = spiderLegVertex legs i₀ 1 le_rfl h1) ∧
      (∀ (hm1 : 1 ≤ m - 2) (hm2 : m - 2 ≤ legs i₁),
        b = spiderLegVertex legs i₁ (m - 2) hm1 hm2) ∧
      (∀ z ∈ p.support,
        z = none ∨
        (∃ (h1 : 1 ≤ legs i₀), z = spiderLegVertex legs i₀ 1 le_rfl h1) ∨
        (∃ (j : ℕ) (hj1 : 1 ≤ j) (hj2 : j ≤ legs i₁),
          j ≤ m - 2 ∧ z = spiderLegVertex legs i₁ j hj1 hj2)) := by
  dsimp only
  obtain ⟨hne, hm3, ⟨h1_i₀, hp0⟩, hp1, hpr⟩ := hb2
  obtain ⟨hm2_i₁, hpm1⟩ := hpr (((isTree_spiderGraph legs).uniquePath a b).length)
    (by omega) (by omega)
  have hsub1 : ((isTree_spiderGraph legs).uniquePath a b).length - 1 =
      ((isTree_spiderGraph legs).uniquePath a b).length + 1 - 2 := by omega
  refine ⟨hne, hm3, h1_i₀, by omega, fun h1 ↦ ?_, fun hm1 hm2 ↦ ?_, fun z hz ↦ ?_⟩
  · rw [← Walk.getVert_zero ((isTree_spiderGraph legs).uniquePath a b), hp0]
  · conv_lhs => rw [← Walk.getVert_length ((isTree_spiderGraph legs).uniquePath a b)]
    rw [hpm1]
    exact spiderLegVertex_eq_of_eq legs i₁ _ hm2_i₁ hm1 hm2 (by omega)
  · obtain ⟨r, hr_eq, hr_le⟩ := Walk.mem_support_iff_exists_getVert.mp hz
    by_cases hr0 : r = 0
    · exact Or.inr (Or.inl ⟨h1_i₀, by rw [← hr_eq, hr0, hp0]⟩)
    by_cases hr1 : r = 1
    · exact Or.inl (by rw [← hr_eq, hr1, hp1])
    · obtain ⟨hr_leg, hpr_eq⟩ := hpr r (by omega) (by omega)
      exact Or.inr (Or.inr ⟨r - 1, by omega, hr_leg, by omega, by rw [← hr_eq, hpr_eq]⟩)

private theorem satisfiesB2_reverse {k : ℕ} {legs : Fin k → ℕ}
    {a b : Option (Σ i : Fin k, Fin (legs i))} {i₀ i₁ : Fin k}
    (hb2 : SatisfiesB2 legs a b i₀ i₁)
    (hm_eq : ((isTree_spiderGraph legs).uniquePath a b).length + 1 = 3) :
    SatisfiesB2 legs b a i₁ i₀ := by
  set hT := isTree_spiderGraph legs
  set p := hT.uniquePath a b
  obtain ⟨hne, _, ⟨h1_i₀, hp0⟩, hp1, hpr⟩ := hb2
  have hplen : p.length = 2 := by omega
  obtain ⟨h1_i₁, hp2⟩ := hpr 2 le_rfl (by omega)
  have hp2' : p.getVert 2 = spiderLegVertex legs i₁ 1 le_rfl (by omega) :=
    hp2.trans (spiderLegVertex_eq_of_eq legs i₁ _ h1_i₁ le_rfl (by omega) (by omega))
  have hprev_eq : hT.uniquePath b a = p.reverse := (hT.uniquePath_reverse a b).symm
  rw [satisfiesB2_def]
  dsimp only
  rw [hprev_eq, Walk.length_reverse]
  refine ⟨hne.symm, by omega, ⟨by omega, ?_⟩, ?_, ?_⟩
  · rw [p.getVert_reverse 0, hplen]; exact hp2'
  · rw [p.getVert_reverse 1, hplen]; exact hp1
  · intro r hr2 hrm
    have hr_eq : r = 2 := by omega
    subst hr_eq
    exact ⟨h1_i₀, by rw [p.getVert_reverse 2, hplen]; exact hp0⟩

private theorem lemma_B2_step1 {k : ℕ} {legs : Fin k → ℕ}
    (c : VertexLabeling (Option (Σ i : Fin k, Fin (legs i))))
    (hS : 2 ≤ (consistentSet (spiderGraph legs) c).card)
    {a b : Option (Σ i : Fin k, Fin (legs i))}
    (ha_mem : a ∈ consistentSet (spiderGraph legs) c)
    (hb_mem : b ∈ consistentSet (spiderGraph legs) c)
    (ha_min : ∀ x ∈ consistentSet (spiderGraph legs) c, oneBasedLabel c a ≤ oneBasedLabel c x)
    (hb_max : ∀ x ∈ consistentSet (spiderGraph legs) c, oneBasedLabel c x ≤ oneBasedLabel c b)
    {i₀ i₁ : Fin k} (hb2 : SatisfiesB2 legs a b i₀ i₁) (hi₀ : 2 ≤ legs i₀) :
    oneBasedLabel c (spiderLegVertex legs i₀ 2 (by omega) hi₀) = oneBasedLabel c a - 1 ∧
      2 ≤ oneBasedLabel c a := by
  classical
  set hT := isTree_spiderGraph legs
  set p := hT.uniquePath a b
  set m := p.length + 1
  set s := oneBasedLabel c a
  obtain ⟨hne, hm3, h1_i₀, hm2_i₁, ha_eq, _, hsupp⟩ := satisfiesB2_bounds hb2
  have hplen : 2 ≤ p.length := by change 3 ≤ p.length + 1 at hm3; omega
  obtain ⟨_, ⟨hpi_eq, hcb_eq, _⟩, hpart3⟩ := theorem_path hT c hS ha_mem hb_mem ha_min hb_max
  have hpi_p : ∀ i < m, oneBasedLabel c (p.getVert i) = s + i := hpi_eq
  set x₀₂ := spiderLegVertex legs i₀ 2 (by omega) hi₀
  have hx₀₂_not_p : x₀₂ ∉ p.support := by
    intro hx
    rcases hsupp x₀₂ hx with hnone | ⟨_, heq⟩ | ⟨j, _, _, _, heq⟩
    · exact spiderLegVertex_ne_none legs i₀ 2 (by omega) hi₀ hnone
    · exact absurd (spiderLegVertex_inj heq).2 (by decide)
    · exact hne (spiderLegVertex_inj heq).1
  have ha_v1 : a = spiderLegVertex legs i₀ 1 le_rfl h1_i₀ := ha_eq h1_i₀
  have hx₀₂_ball : x₀₂ ∈ (spiderGraph legs).closedBallFinset a 1 := by
    rw [hT.connected.mem_closedBallFinset_iff, ha_v1, dist_spiderGraph_leg_same]
    decide
  have hp2_not_ball : p.getVert 2 ∉ (spiderGraph legs).closedBallFinset a 1 := by
    rw [hT.connected.mem_closedBallFinset_iff]
    have hd2 := (dist_getVert_of_length_eq_dist (hT.uniquePath_length_eq_dist a b) hplen).1
    change (spiderGraph legs).dist a (p.getVert 2) = 2 at hd2
    rw [hd2]; decide
  have hcons_a := (lemma_ball hT.connected c a).mp (mem_consistentSet.mp ha_mem) 1
    x₀₂ (p.getVert 2) hx₀₂_ball hp2_not_ball
  have hp2_lbl : oneBasedLabel c (p.getVert 2) = s + 2 :=
    hpi_p 2 (by change 2 < p.length + 1; omega)
  have hld_p2 : labelDist c a (p.getVert 2) = 2 := by
    rw [labelDist_of_le c (by change s ≤ _; omega), hp2_lbl]; omega
  rw [hld_p2] at hcons_a
  have hx₀₂_lt_s : oneBasedLabel c x₀₂ < s := by
    rcases hpart3 x₀₂ hx₀₂_not_p with hlt | hgt
    · exact hlt
    · rw [labelDist_of_le c (by change s ≤ _; omega)] at hcons_a; omega
  rw [labelDist_of_ge c (le_of_lt hx₀₂_lt_s)] at hcons_a
  have hx₀₂_pos : 1 ≤ oneBasedLabel c x₀₂ := (oneBasedLabel_bounds c x₀₂).1
  by_cases hcase : oneBasedLabel c x₀₂ = s - 1
  · exact ⟨hcase, by omega⟩
  · exfalso
    have hx₀₂_eq2 : oneBasedLabel c x₀₂ = s - 2 := by omega
    have hs_le_n : s ≤ Fintype.card (Option (Σ i : Fin k, Fin (legs i))) :=
      (oneBasedLabel_bounds c a).2
    obtain ⟨y, hy_eq⟩ := exists_oneBasedLabel_eq c (k := s - 1) (by omega) (by omega)
    have hy_not_ball : y ∉ (spiderGraph legs).closedBallFinset a 1 := by
      rw [hT.connected.mem_closedBallFinset_iff]
      intro hdist
      rcases eq_or_ne y none with rfl | hy_ne
      · have hnone_lbl : oneBasedLabel c none = s + 1 := by
          rw [← hb2.2.2.2.1, hpi_p 1 (by change 1 < p.length + 1; omega)]
        omega
      · obtain ⟨iy, jy, hjy1, hjy2, rfl⟩ := exists_spiderLegVertex_of_ne_none legs hy_ne
        by_cases hiy : iy = i₀
        · subst hiy
          rw [ha_v1, dist_spiderGraph_leg_same] at hdist
          rcases (by omega : jy = 1 ∨ jy = 2) with rfl | rfl
          · rw [← ha_v1] at hy_eq; change s = s - 1 at hy_eq; omega
          · change oneBasedLabel c x₀₂ = s - 1 at hy_eq; omega
        · rw [ha_v1, dist_spiderGraph_leg_diff legs (Ne.symm hiy)] at hdist; omega
    have hcons_a' := (lemma_ball hT.connected c a).mp (mem_consistentSet.mp ha_mem) 1
      x₀₂ y hx₀₂_ball hy_not_ball
    rw [labelDist_of_ge c (le_of_lt hx₀₂_lt_s),
      labelDist_of_ge c (by change oneBasedLabel c y ≤ s; omega), hy_eq] at hcons_a'
    omega

/-- **Lemma 5.7 (`lem:B2`)**: Assume `SatisfiesB2 legs a b i₀ i₁` and `2 ≤ legs i₀`. Then:
1. `m = (hT.uniquePath a b).length + 1 ≤ 3`.
2. If moreover `2 ≤ legs i₁`, then `none ∉ consistentSet (spiderGraph legs) c` and
   `(consistentSet (spiderGraph legs) c).card ≤ 2`. -/
theorem lemma_B2 {k : ℕ} (hk : 3 ≤ k) (legs : Fin k → ℕ)
    (hpos : ∀ i : Fin k, 1 ≤ legs i)
    (c : VertexLabeling (Option (Σ i : Fin k, Fin (legs i))))
    (hS : 2 ≤ (consistentSet (spiderGraph legs) c).card)
    {a b : Option (Σ i : Fin k, Fin (legs i))}
    (ha_mem : a ∈ consistentSet (spiderGraph legs) c)
    (hb_mem : b ∈ consistentSet (spiderGraph legs) c)
    (ha_min : ∀ x ∈ consistentSet (spiderGraph legs) c, oneBasedLabel c a ≤ oneBasedLabel c x)
    (hb_max : ∀ x ∈ consistentSet (spiderGraph legs) c, oneBasedLabel c x ≤ oneBasedLabel c b)
    {i₀ i₁ : Fin k} (hb2 : SatisfiesB2 legs a b i₀ i₁) (hi₀ : 2 ≤ legs i₀) :
    ((isTree_spiderGraph legs).uniquePath a b).length + 1 ≤ 3 ∧
      (2 ≤ legs i₁ →
        none ∉ consistentSet (spiderGraph legs) c ∧
          (consistentSet (spiderGraph legs) c).card ≤ 2) := by
  classical
  set hT := isTree_spiderGraph legs
  set p := hT.uniquePath a b
  set m := p.length + 1
  set s := oneBasedLabel c a
  obtain ⟨hne, hm3, h1_i₀, hm2_i₁, ha_eq, hb_eq, hsupp⟩ := satisfiesB2_bounds hb2
  have hplen : 2 ≤ p.length := by change 3 ≤ p.length + 1 at hm3; omega
  obtain ⟨hpart1, ⟨hpi_eq, hcb_eq, _⟩, hpart3⟩ :=
    theorem_path hT c hS ha_mem hb_mem ha_min hb_max
  have hpi_p : ∀ i < m, oneBasedLabel c (p.getVert i) = s + i := hpi_eq
  have hcb_p : oneBasedLabel c b = s + m - 1 := hcb_eq
  obtain ⟨hx₀₂_lbl, hs2⟩ := lemma_B2_step1 c hS ha_mem hb_mem ha_min hb_max hb2 hi₀
  set x₀₂ := spiderLegVertex legs i₀ 2 (by omega) hi₀
  have ha_v1 : a = spiderLegVertex legs i₀ 1 le_rfl h1_i₀ := ha_eq h1_i₀
  have hex_third : ∃ i'' : Fin k, i'' ≠ i₀ ∧ i'' ≠ i₁ := by
    have h1 := Finset.le_card_sdiff ({i₀, i₁} : Finset (Fin k)) Finset.univ
    have h2 : ({i₀, i₁} : Finset (Fin k)).card ≤ 2 := Finset.card_insert_le _ _
    rw [Finset.card_univ, Fintype.card_fin] at h1
    obtain ⟨i'', hi''⟩ := Finset.card_pos.mp (by omega : 0 < (Finset.univ \ {i₀, i₁}).card)
    simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton,
      true_and, not_or] at hi''
    exact ⟨i'', hi''.1, hi''.2⟩
  have hm_le3 : m ≤ 3 := by
    by_contra hm4
    have hm4' : 4 ≤ p.length + 1 := by change 4 ≤ m; omega
    obtain ⟨i'', hi''0, hi''1⟩ := hex_third
    set x'' := spiderLegVertex legs i'' 1 le_rfl (hpos i'')
    have hx''_not_p : x'' ∉ p.support := by
      intro hx
      rcases hsupp x'' hx with hnone | ⟨_, heq⟩ | ⟨j, _, _, _, heq⟩
      · exact spiderLegVertex_ne_none legs i'' 1 le_rfl (hpos i'') hnone
      · exact hi''0 (spiderLegVertex_inj heq).1
      · exact hi''1 (spiderLegVertex_inj heq).1
    have hx''_ball2 : x'' ∈ (spiderGraph legs).closedBallFinset a 2 := by
      rw [hT.connected.mem_closedBallFinset_iff, ha_v1, dist_spiderGraph_leg_diff legs hi''0.symm]
    have hbg2 := (corollary_ballgrowth hT c hS ha_mem hb_mem ha_min hb_max
      (by omega : 1 ≤ 2) (by omega : 2 + 2 ≤ p.length + 1)).1 hx''_ball2
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_range, Finset.mem_filter,
      Finset.mem_univ, true_and] at hbg2
    set L := oneBasedLabel c x''
    have hx''_bounds : s - 3 ≤ L ∧ L ≤ s - 1 := by
      rcases hbg2 with ⟨r, hr, hr_eq⟩ | hbnd
      · exact absurd (hr_eq ▸ p.getVert_mem_support (by omega)) hx''_not_p
      · exact hbnd
    have hL_ne : L ≠ s - 1 := fun heq ↦
      hi''0 (spiderLegVertex_inj (oneBasedLabel_injective c (heq.trans hx₀₂_lbl.symm))).1
    have hL_le : L + 2 ≤ s := by omega
    set j := p.length + 1 - 2
    have hb_vj : b = spiderLegVertex legs i₁ j (by omega) hm2_i₁ := hb_eq (by omega) hm2_i₁
    have hx''_ball_b : x'' ∈ (spiderGraph legs).closedBallFinset b (j + 1) := by
      rw [hT.connected.mem_closedBallFinset_iff, hb_vj, dist_spiderGraph_leg_diff legs hi''1.symm]
    have hx₀₂_not_ball_b : x₀₂ ∉ (spiderGraph legs).closedBallFinset b (j + 1) := by
      rw [hT.connected.mem_closedBallFinset_iff, hb_vj, dist_spiderGraph_leg_diff legs hne.symm]
      omega
    have hcons_b := (lemma_ball hT.connected c b).mp (mem_consistentSet.mp hb_mem) (j + 1)
      x'' x₀₂ hx''_ball_b hx₀₂_not_ball_b
    have hb_ge_x'' : oneBasedLabel c x'' ≤ oneBasedLabel c b := by
      rw [hcb_p]; change L ≤ s + m - 1; omega
    have hb_ge_x₀₂ : oneBasedLabel c x₀₂ ≤ oneBasedLabel c b := by
      rw [hcb_p, hx₀₂_lbl]; exact Nat.sub_le_sub_right (Nat.le_add_right s m) 1
    rw [labelDist_of_ge c hb_ge_x'', labelDist_of_ge c hb_ge_x₀₂, hcb_p, hx₀₂_lbl] at hcons_b
    have h1 : s - 1 ≤ s + m - 1 := Nat.sub_le_sub_right (Nat.le_add_right s m) 1
    have h2 : L < s - 1 :=
      Nat.lt_sub_of_add_lt (Nat.lt_of_lt_of_le (Nat.lt_succ_self (L + 1)) hL_le)
    exact Nat.not_le_of_gt (Nat.sub_lt_sub_left (Nat.lt_of_lt_of_le h2 h1) h2) hcons_b
  refine ⟨hm_le3, fun hi₁ ↦ ?_⟩
  have hm_eq3 : m = 3 := by change p.length + 1 = 3; omega
  have hb_v1 : b = spiderLegVertex legs i₁ 1 le_rfl (by omega) :=
    (hb_eq (by omega) hm2_i₁).trans
      (spiderLegVertex_eq_of_eq legs i₁ _ hm2_i₁ le_rfl (by omega) (by omega))
  have hcb_eq3 : oneBasedLabel c b = s + 2 := by rw [hcb_p, hm_eq3]; omega
  have hcw_eq : oneBasedLabel c none = s + 1 := by rw [← hb2.2.2.2.1, hpi_p 1 (by omega)]
  let c' := reverseLabeling c
  have hrev_step1 := (lemma_B2_step1 c' (by simpa [c'] using hS) (by simpa [c'] using hb_mem)
    (by simpa [c'] using ha_mem)
    (fun x hx ↦ by
      rw [consistentSet_reverseLabeling] at hx
      simp only [c', oneBasedLabel_reverseLabeling]; have := hb_max x hx; omega)
    (fun x hx ↦ by
      rw [consistentSet_reverseLabeling] at hx
      simp only [c', oneBasedLabel_reverseLabeling]; have := ha_min x hx; omega)
    (satisfiesB2_reverse hb2 hm_eq3) hi₁).1
  set x₁₂ := spiderLegVertex legs i₁ 2 (by omega) hi₁
  rw [oneBasedLabel_reverseLabeling, oneBasedLabel_reverseLabeling, hcb_eq3] at hrev_step1
  have hx₁₂_bounds := oneBasedLabel_bounds c x₁₂
  have hb_bounds := oneBasedLabel_bounds c b
  have hx₁₂_lbl : oneBasedLabel c x₁₂ = s + 3 := by omega
  have hnone_not_cons : none ∉ consistentSet (spiderGraph legs) c := by
    intro hnone_mem
    obtain ⟨i'', hi''0, hi''1⟩ := hex_third
    set x'' := spiderLegVertex legs i'' 1 le_rfl (hpos i'')
    have hd1 : (spiderGraph legs).dist none x'' = 1 :=
      dist_spiderGraph_none_leg legs i'' 1 le_rfl (hpos i'')
    have hd2 : (spiderGraph legs).dist none x₀₂ = 2 :=
      dist_spiderGraph_none_leg legs i₀ 2 (by omega) hi₀
    have hcons_none := (lemma_ball hT.connected c none).mp (mem_consistentSet.mp hnone_mem) 1
      x'' x₀₂ (by rw [hT.connected.mem_closedBallFinset_iff, hd1])
      (by rw [hT.connected.mem_closedBallFinset_iff, hd2]; decide)
    have hld_x₀₂ : labelDist c none x₀₂ = 2 := by
      rw [labelDist_of_ge c (by omega), hcw_eq, hx₀₂_lbl]; omega
    rw [hld_x₀₂] at hcons_none
    have hx''_cases : oneBasedLabel c x'' = s - 1 ∨ oneBasedLabel c x'' = s ∨
        oneBasedLabel c x'' = s + 1 ∨ oneBasedLabel c x'' = s + 2 ∨
        oneBasedLabel c x'' = s + 3 := by
      by_cases hle : oneBasedLabel c x'' ≤ oneBasedLabel c none
      · rw [labelDist_of_ge c hle, hcw_eq] at hcons_none; omega
      · rw [labelDist_of_le c (by omega), hcw_eq] at hcons_none; omega
    rcases hx''_cases with h1 | h2 | h3 | h4 | h5
    · exact hi''0 (spiderLegVertex_inj (oneBasedLabel_injective c (h1.trans hx₀₂_lbl.symm))).1
    · exact hi''0 (spiderLegVertex_inj ((oneBasedLabel_injective c h2).trans ha_v1)).1
    · exact spiderLegVertex_ne_none legs i'' 1 le_rfl (hpos i'')
        (oneBasedLabel_injective c (h3.trans hcw_eq.symm))
    · exact hi''1 (spiderLegVertex_inj ((oneBasedLabel_injective c (h4.trans hcb_eq3.symm)).trans
        hb_v1)).1
    · exact hi''1 (spiderLegVertex_inj (oneBasedLabel_injective c (h5.trans hx₁₂_lbl.symm))).1
  refine ⟨hnone_not_cons, ?_⟩
  have hsub_ab : consistentSet (spiderGraph legs) c ⊆ ({a, b} : Finset _) := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rcases hsupp x (hpart1 x hx) with rfl | ⟨_, heq⟩ | ⟨j, hj1, _, hj_le, heq⟩
    · exact absurd hx hnone_not_cons
    · left; rw [ha_v1, heq]
    · right
      have hj_eq : j = 1 := by omega
      subst hj_eq; rw [hb_v1, heq]
  exact (Finset.card_le_card hsub_ab).trans (Finset.card_insert_le _ _)

/-- Under `SatisfiesB2 legs a b i₀ i₁`, if `4 ≤ m`, then `legs i₀ = 1` automatically
(`spiders.tex:498-499`). -/
theorem legs_eq_one_of_satisfiesB2 {k : ℕ} (hk : 3 ≤ k) (legs : Fin k → ℕ)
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
    legs i₀ = 1 := by
  have hpos_i₀ := hpos i₀
  by_contra hne1
  have hle3 := (lemma_B2 hk legs hpos c hS ha_mem hb_mem ha_min hb_max hb2 (by omega)).1
  omega

private theorem contradiction_of_two_other_legs {k : ℕ} (hk4 : 4 ≤ k) (legs : Fin k → ℕ)
    (hpos : ∀ i : Fin k, 1 ≤ legs i)
    (c : VertexLabeling (Option (Σ i : Fin k, Fin (legs i))))
    {i₀ i₁ : Fin k} {s m d r : ℕ} (hd1 : 1 ≤ d) (h2dm : 2 * d ≤ m)
    {u v_far : Option (Σ i : Fin k, Fin (legs i))}
    (hu_mem : u ∈ consistentSet (spiderGraph legs) c)
    (hu_lbl : oneBasedLabel c u = s + d - 1)
    (hv_not_ball : v_far ∉ (spiderGraph legs).closedBallFinset u r)
    (hld_v : labelDist c u v_far = d)
    (hout : ∀ i'' : Fin k, i'' ≠ i₀ → i'' ≠ i₁ →
      spiderLegVertex legs i'' 1 le_rfl (hpos i'') ∈ (spiderGraph legs).closedBallFinset u r ∧
        (oneBasedLabel c (spiderLegVertex legs i'' 1 le_rfl (hpos i'')) < s ∨
          s + m - 1 < oneBasedLabel c (spiderLegVertex legs i'' 1 le_rfl (hpos i'')))) :
    False := by
  have hall_s1 : ∀ i'' : Fin k, i'' ≠ i₀ → i'' ≠ i₁ →
      oneBasedLabel c (spiderLegVertex legs i'' 1 le_rfl (hpos i'')) = s - 1 := by
    intro i'' hi0 hi1
    obtain ⟨hx_ball, hx_out⟩ := hout i'' hi0 hi1
    have hcons := (lemma_ball (isTree_spiderGraph legs).connected c u).mp
      (mem_consistentSet.mp hu_mem) r _ v_far hx_ball hv_not_ball
    rw [hld_v] at hcons
    rcases hx_out with hlt | hgt
    · rw [labelDist_of_ge c (by omega), hu_lbl] at hcons; omega
    · rw [labelDist_of_le c (by omega), hu_lbl] at hcons; omega
  have h1 := Finset.le_card_sdiff ({i₀, i₁} : Finset (Fin k)) Finset.univ
  have h2 : ({i₀, i₁} : Finset (Fin k)).card ≤ 2 := Finset.card_insert_le _ _
  rw [Finset.card_univ, Fintype.card_fin] at h1
  obtain ⟨i''₁, hi₁_mem, i''₂, hi₂_mem, hne_i⟩ :=
    Finset.one_lt_card.mp (by omega : 1 < (Finset.univ \ {i₀, i₁}).card)
  simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton,
    true_and, not_or] at hi₁_mem hi₂_mem
  have h_eq1 := hall_s1 i''₁ hi₁_mem.1 hi₁_mem.2
  have h_eq2 := hall_s1 i''₂ hi₂_mem.1 hi₂_mem.2
  exact hne_i (spiderLegVertex_inj (oneBasedLabel_injective c (h_eq1.trans h_eq2.symm))).1

/-- **Lemma 5.8 (`lem:B2short`)**: Assume `SatisfiesB2 legs a b i₀ i₁`, `k ≥ 4`, and
`m = (hT.uniquePath a b).length + 1 ≥ 4` (so `legs i₀ = 1`). Then:
1. `none ∉ consistentSet (spiderGraph legs) c`;
2. every `j` (`1 ≤ j ≤ m - 2`) with `spiderLegVertex legs i₁ j ∈ consistentSet (spiderGraph legs) c`
   satisfies `2 * j + 2 > m - 2`;
3. `(consistentSet (spiderGraph legs) c).card ≤ (m + 1) / 2 + 1 ≤ (legs i₁ + 1) / 2 + 2`. -/
theorem lemma_B2short {k : ℕ} (hk4 : 4 ≤ k) (legs : Fin k → ℕ)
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
    let m := ((isTree_spiderGraph legs).uniquePath a b).length + 1
    none ∉ consistentSet (spiderGraph legs) c ∧
      (∀ (j : ℕ) (hj1 : 1 ≤ j) (hj2 : j ≤ legs i₁),
        j ≤ m - 2 →
        spiderLegVertex legs i₁ j hj1 hj2 ∈ consistentSet (spiderGraph legs) c →
        m - 2 < 2 * j + 2) ∧
      (consistentSet (spiderGraph legs) c).card ≤ (m + 1) / 2 + 1 ∧
      (m + 1) / 2 + 1 ≤ (legs i₁ + 1) / 2 + 2 := by
  classical
  dsimp only
  set p := (isTree_spiderGraph legs).uniquePath a b
  set m := p.length + 1
  set s := oneBasedLabel c a
  have hm4' : 4 ≤ m := hm4
  have hconn := (isTree_spiderGraph legs).connected
  obtain ⟨hne, _, h1_i₀, hm2_i₁, ha_eq, _, hsupp⟩ := satisfiesB2_bounds hb2
  obtain ⟨hpart1, ⟨hpi_eq, hcb_eq, _⟩, hpart3⟩ :=
    theorem_path (isTree_spiderGraph legs) c hS ha_mem hb_mem ha_min hb_max
  have hpi_p : ∀ i < m, oneBasedLabel c (p.getVert i) = s + i := hpi_eq
  have hcb_p : oneBasedLabel c b = s + m - 1 := hcb_eq
  have hcw_eq : oneBasedLabel c none = s + 1 := by rw [← hb2.2.2.2.1, hpi_p 1 (by omega)]
  have hleg_i₁_lbl : ∀ (j : ℕ) (hj1 : 1 ≤ j) (hj2 : j ≤ legs i₁),
      j ≤ m - 2 → oneBasedLabel c (spiderLegVertex legs i₁ j hj1 hj2) = s + j + 1 := by
    intro j hj1 hj2 hjm
    obtain ⟨hr_leg, hpr⟩ := hb2.2.2.2.2 (j + 1) (by omega) (by omega)
    have hv_eq : p.getVert (j + 1) = spiderLegVertex legs i₁ j hj1 hj2 :=
      hpr.trans (spiderLegVertex_eq_of_eq legs i₁ _ hr_leg hj1 hj2 (by omega))
    rw [← hv_eq, hpi_p (j + 1) (by omega)]; omega
  have hother_out : ∀ i'' : Fin k, i'' ≠ i₀ → i'' ≠ i₁ →
      oneBasedLabel c (spiderLegVertex legs i'' 1 le_rfl (hpos i'')) < s ∨
        s + m - 1 < oneBasedLabel c (spiderLegVertex legs i'' 1 le_rfl (hpos i'')) := by
    intro i'' hi0 hi1
    have hnot_p : spiderLegVertex legs i'' 1 le_rfl (hpos i'') ∉ p.support := by
      intro hx
      rcases hsupp _ hx with hnone | ⟨_, heq⟩ | ⟨j, _, _, _, heq⟩
      · exact spiderLegVertex_ne_none legs i'' 1 le_rfl (hpos i'') hnone
      · exact hi0 (spiderLegVertex_inj heq).1
      · exact hi1 (spiderLegVertex_inj heq).1
    have hout := hpart3 _ hnot_p
    rw [hcb_p] at hout; exact hout
  have hnone_not_cons : none ∉ consistentSet (spiderGraph legs) c := by
    intro hnone_mem
    have hp₃_lbl := hleg_i₁_lbl 2 (by omega) (by omega : 2 ≤ legs i₁) (by omega)
    have hp₃_dist := dist_spiderGraph_none_leg legs i₁ 2 (by omega) (by omega : 2 ≤ legs i₁)
    exact contradiction_of_two_other_legs hk4 legs hpos c (s := s) (m := m) (d := 2) (r := 1)
      (by omega) (by omega) hnone_mem (by omega)
      (by rw [hconn.mem_closedBallFinset_iff, hp₃_dist]; decide)
      (by rw [labelDist_of_le c (by omega), hcw_eq, hp₃_lbl]; omega)
      (fun i'' hi0 hi1 ↦ ⟨by rw [hconn.mem_closedBallFinset_iff, dist_spiderGraph_none_leg],
        hother_out i'' hi0 hi1⟩)
  have hpart_ii : ∀ (j : ℕ) (hj1 : 1 ≤ j) (hj2 : j ≤ legs i₁), j ≤ m - 2 →
      spiderLegVertex legs i₁ j hj1 hj2 ∈ consistentSet (spiderGraph legs) c →
      m - 2 < 2 * j + 2 := by
    intro j hj1 hj2 hjm hu_mem
    by_contra hle
    have hu_lbl := hleg_i₁_lbl j hj1 hj2 hjm
    have hv₂_lbl := hleg_i₁_lbl (2 * j + 2) (by omega) (by omega : 2 * j + 2 ≤ legs i₁) (by omega)
    have huv_dist := dist_spiderGraph_leg_same legs i₁ j (2 * j + 2) hj1 hj2
      (by omega) (by omega : 2 * j + 2 ≤ legs i₁)
    exact contradiction_of_two_other_legs hk4 legs hpos c (s := s) (m := m)
      (d := j + 2) (r := j + 1) (by omega) (by omega) hu_mem (by omega)
      (by rw [hconn.mem_closedBallFinset_iff, huv_dist]; omega)
      (by rw [labelDist_of_le c (by omega), hu_lbl, hv₂_lbl]; omega)
      (fun i'' hi0 hi1 ↦ ⟨by rw [hconn.mem_closedBallFinset_iff,
        dist_spiderGraph_leg_diff legs hi1.symm], hother_out i'' hi0 hi1⟩)
  have hcard_bound : (consistentSet (spiderGraph legs) c).card ≤ (m + 1) / 2 + 1 := by
    let tailSet := (Finset.Icc ((m - 2) / 2) (m - 2)).attach.image
      (fun j ↦ spiderLegVertex legs i₁ j.1 (by have := (Finset.mem_Icc.mp j.2).1; omega)
        ((Finset.mem_Icc.mp j.2).2.trans hm2_i₁))
    have hsub : consistentSet (spiderGraph legs) c ⊆ insert a tailSet := by
      intro x hx
      rw [Finset.mem_insert]
      rcases hsupp x (hpart1 x hx) with rfl | ⟨_, heq⟩ | ⟨j, hj1, hj2, hjm, heq⟩
      · exact absurd hx hnone_not_cons
      · left; rw [ha_eq h1_i₀, heq]
      · right
        have hj_gt := hpart_ii j hj1 hj2 hjm (heq ▸ hx)
        simp only [tailSet, Finset.mem_image, Finset.mem_attach, Subtype.exists, Finset.mem_Icc,
          true_and]
        exact ⟨j, ⟨by omega, hjm⟩, heq.symm⟩
    have htail_card : tailSet.card ≤ (m + 1) / 2 := by
      have h1 : tailSet.card ≤ (Finset.Icc ((m - 2) / 2) (m - 2)).attach.card :=
        Finset.card_image_le
      rw [Finset.card_attach, Nat.card_Icc] at h1; omega
    exact (Finset.card_le_card hsub).trans ((Finset.card_insert_le _ _).trans (by omega))
  exact ⟨hnone_not_cons, hpart_ii, hcard_bound, by omega⟩

end PathMeetingBodyNearEnd

end Papers.arxiv_2609_03803
