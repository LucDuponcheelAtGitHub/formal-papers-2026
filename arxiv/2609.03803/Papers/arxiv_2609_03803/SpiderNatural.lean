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

public import Papers.arxiv_2609_03803.Defs
public import PaperLib.Combinatorics.ErdosHajnal.Closures

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Int.NatAbs
import Mathlib.Order.Prod.Lex.Basic
import Mathlib.Tactic.IntervalCases

/-!
# Natural Spider Labelings and Lower Bounds

Formalization of Section 5.1 of Chang–Chia–Kuo–Lai (`arXiv:2609.03803`) on natural vertex
labelings of spider graphs `SimpleGraph.spiderGraph legs`:

* Exact shortest-path distance formulas in `SimpleGraph.spiderGraph legs`.
* Ball-count functions `otherLegsBallCount` (`N^{(i)}_s`) and `twoLegsExcludedBallCount` (`M_t`).
* The natural labeling `naturalLabeling legs i` (`c_i`) relative to leg `i`, and the leaf-priority
  natural labeling `leafPriorityNaturalLabeling legs hne` (`c_{i_1}^{i_0}`) when `legs i₀ = 1`.
* `Papers.arxiv_2609_03803.lemma_natural` (`lem:natural`, `eq:natcond`): exact characterization of
  consistency for vertices on leg `i` under `c_i`.
* `Papers.arxiv_2609_03803.spiderSigma` (`def:sigma`) and
  `Papers.arxiv_2609_03803.lemma_sigma_part1_mem`,
  `Papers.arxiv_2609_03803.lemma_sigma_part1_card`,
  `Papers.arxiv_2609_03803.lemma_sigma_part2`,
  `Papers.arxiv_2609_03803.lemma_sigma_part3` (`lem:sigma`): exact value of `σ_i` and exact
  consistency counts on leg `i` and at the body `w`.
* `Papers.arxiv_2609_03803.lemma_leafconsistent` (`lem:leafconsistent`, `eq:leafcond`): exact
  characterization of consistency for a length-`1` leaf `v_{i_0, 1}` under `c_{i_1}^{i_0}`.
* `Papers.arxiv_2609_03803.corollary_spiderlower` (`cor:spiderlower`): lower bound on
  `listDistanceConsistency (SimpleGraph.spiderGraph legs)`.

## Source correspondence

* `lem:natural` (`spiders.tex:42-51`), `eq:natcond` (`spiders.tex:46-50`)
* `def:sigma` (`spiders.tex:119-124`)
* `lem:sigma` (`spiders.tex:126-159`)
* `lem:leafconsistent` (`spiders.tex:236-244`), `eq:leafcond` (`spiders.tex:240-243`)
* `cor:spiderlower` (`spiders.tex:275-285`)

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2609_03803

open SimpleGraph

section SpiderDistance

/-- Total number of vertices in `spiderGraph legs`: `1 + ∑ i, legs i`. -/
theorem card_spiderVertex {ι : Type*} [Fintype ι] (legs : ι → ℕ) :
    Fintype.card (Option (Σ i : ι, Fin (legs i))) = 1 + ∑ i : ι, legs i := by
  rw [Fintype.card_option, Fintype.card_sigma]
  simp [Nat.add_comm]

private def spiderDepth {ι : Type*} {legs : ι → ℕ} :
    Option (Σ i : ι, Fin (legs i)) → ℕ
  | none => 0
  | some p => p.2.val + 1

private theorem spiderDepth_sub_le_walk_length {ι : Type*} {legs : ι → ℕ}
    {u v : Option (Σ i : ι, Fin (legs i))} (p : (spiderGraph legs).Walk u v) :
    Int.natAbs ((spiderDepth u : ℤ) - (spiderDepth v : ℤ)) ≤ p.length := by
  induction p with
  | nil => simp
  | @cons x y z hxy q ih =>
    have hstep : Int.natAbs ((spiderDepth x : ℤ) - (spiderDepth y : ℤ)) ≤ 1 := by
      rcases x with none | px <;> rcases y with none | py
      · exact False.elim hxy
      · change py.2.1 = 0 at hxy
        simp [spiderDepth, hxy]
      · change px.2.1 = 0 at hxy
        simp [spiderDepth, hxy]
      · simp only [spiderGraph_adj_some_some] at hxy
        rcases hxy with ⟨_, h1 | h2⟩ <;> simp [spiderDepth] <;> omega
    have htri := Int.natAbs_add_le ((spiderDepth x : ℤ) - (spiderDepth y : ℤ))
      ((spiderDepth y : ℤ) - (spiderDepth z : ℤ))
    have hsub : ((spiderDepth x : ℤ) - (spiderDepth y : ℤ)) +
        ((spiderDepth y : ℤ) - (spiderDepth z : ℤ)) =
        (spiderDepth x : ℤ) - (spiderDepth z : ℤ) := by ring
    rw [hsub] at htri
    simp only [Walk.length_cons]
    omega

private theorem spiderDepth_add_le_walk_length {ι : Type*} {legs : ι → ℕ}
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
      have hq := spiderDepth_sub_le_walk_length q
      simp only [spiderDepth, Nat.cast_zero, zero_sub, Int.natAbs_neg, Int.natAbs_natCast] at hq
      omega
    · simp only [spiderGraph_adj_some_some] at hxy
      rcases hxy with ⟨rfl, h1 | h2⟩ <;>
        have hq := ih hne jy j₂ rfl rfl <;> omega

private theorem dist_spiderGraph_none_some_le {ι : Type*} (legs : ι → ℕ)
    (i : ι) (j : Fin (legs i)) :
    (spiderGraph legs).dist none (some ⟨i, j⟩) ≤ j.val + 1 := by
  obtain ⟨m, hm⟩ := j
  induction m with
  | zero =>
    have hadj : (spiderGraph legs).Adj none (some ⟨i, ⟨0, hm⟩⟩) := rfl
    rw [dist_eq_one_iff_adj.mpr hadj]
  | succ m ih =>
    have hadj : (spiderGraph legs).Adj (some ⟨i, ⟨m, by omega⟩⟩) (some ⟨i, ⟨m + 1, hm⟩⟩) :=
      ⟨rfl, Or.inl rfl⟩
    have hconn := (isTree_spiderGraph legs).connected
    have hih := ih (by omega)
    calc (spiderGraph legs).dist none (some ⟨i, ⟨m + 1, hm⟩⟩)
        ≤ (spiderGraph legs).dist none (some ⟨i, ⟨m, by omega⟩⟩) +
            (spiderGraph legs).dist (some ⟨i, ⟨m, by omega⟩⟩) (some ⟨i, ⟨m + 1, hm⟩⟩) :=
          hconn.dist_triangle
      _ ≤ (m + 1) + 1 := by
          rw [dist_eq_one_iff_adj.mpr hadj]
          dsimp only [Fin.val] at hih; omega

private theorem dist_spiderGraph_same_leg_le_of_le {ι : Type*} (legs : ι → ℕ)
    (i : ι) (j₁ j₂ : Fin (legs i)) (hle : j₁.val ≤ j₂.val) :
    (spiderGraph legs).dist (some ⟨i, j₁⟩) (some ⟨i, j₂⟩) ≤ j₂.val - j₁.val := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hle
  induction d generalizing j₂ with
  | zero =>
    have heq : j₁ = j₂ := Fin.ext (by omega)
    subst heq
    simp [SimpleGraph.dist_self]
  | succ d ih =>
    have hj2_pos : 0 < j₂.val := by omega
    let j' : Fin (legs i) := ⟨j₂.val - 1, by omega⟩
    have hadj : (spiderGraph legs).Adj (some ⟨i, j'⟩) (some ⟨i, j₂⟩) :=
      ⟨rfl, Or.inl (by dsimp [j']; omega)⟩
    have hconn := (isTree_spiderGraph legs).connected
    have hih := ih j' (by dsimp [j']; omega) (by dsimp [j']; omega)
    calc (spiderGraph legs).dist (some ⟨i, j₁⟩) (some ⟨i, j₂⟩)
        ≤ (spiderGraph legs).dist (some ⟨i, j₁⟩) (some ⟨i, j'⟩) +
            (spiderGraph legs).dist (some ⟨i, j'⟩) (some ⟨i, j₂⟩) :=
          hconn.dist_triangle
      _ ≤ j₂.val - j₁.val := by
          rw [dist_eq_one_iff_adj.mpr hadj]
          dsimp only [j'] at hih ⊢; omega

private theorem dist_spiderGraph_same_leg_le {ι : Type*} (legs : ι → ℕ)
    (i : ι) (j₁ j₂ : Fin (legs i)) :
    (spiderGraph legs).dist (some ⟨i, j₁⟩) (some ⟨i, j₂⟩) ≤
      Int.natAbs ((j₁.val : ℤ) - (j₂.val : ℤ)) := by
  rcases le_total j₁.val j₂.val with hle | hge
  · have h := dist_spiderGraph_same_leg_le_of_le legs i j₁ j₂ hle
    omega
  · rw [SimpleGraph.dist_comm]
    have h := dist_spiderGraph_same_leg_le_of_le legs i j₂ j₁ hge
    omega

/-- Distance in `spiderGraph legs` from the body `none` to itself is `0`. -/
theorem dist_spiderGraph_none_none {ι : Type*} (legs : ι → ℕ) :
    (spiderGraph legs).dist none none = 0 :=
  SimpleGraph.dist_self

/-- Distance in `spiderGraph legs` from the body `none` to `some ⟨i, j⟩` is `j.val + 1`. -/
@[simp]
theorem dist_spiderGraph_none_some {ι : Type*} (legs : ι → ℕ)
    (i : ι) (j : Fin (legs i)) :
    (spiderGraph legs).dist none (some ⟨i, j⟩) = j.val + 1 := by
  refine le_antisymm (dist_spiderGraph_none_some_le legs i j) ?_
  obtain ⟨p, hp⟩ := (isTree_spiderGraph legs).connected.exists_walk_length_eq_dist
    none (some ⟨i, j⟩)
  have hlow := spiderDepth_sub_le_walk_length p
  simp only [spiderDepth, Nat.cast_zero, zero_sub, Int.natAbs_neg, Int.natAbs_natCast] at hlow
  omega

/-- Distance in `spiderGraph legs` from `some ⟨i, j⟩` to the body `none` is `j.val + 1`. -/
@[simp]
theorem dist_spiderGraph_some_none {ι : Type*} (legs : ι → ℕ)
    (i : ι) (j : Fin (legs i)) :
    (spiderGraph legs).dist (some ⟨i, j⟩) none = j.val + 1 := by
  rw [SimpleGraph.dist_comm, dist_spiderGraph_none_some]

/-- Distance in `spiderGraph legs` between two leg vertices `some ⟨i₁, j₁⟩` and `some ⟨i₂, j₂⟩`:
`|j₁ - j₂|` if `i₁ = i₂`, and `j₁ + j₂ + 2` otherwise. -/
theorem dist_spiderGraph_some_some {ι : Type*} [DecidableEq ι] (legs : ι → ℕ)
    {i₁ i₂ : ι} (j₁ : Fin (legs i₁)) (j₂ : Fin (legs i₂)) :
    (spiderGraph legs).dist (some ⟨i₁, j₁⟩) (some ⟨i₂, j₂⟩) =
      if i₁ = i₂ then Int.natAbs ((j₁.val : ℤ) - (j₂.val : ℤ)) else j₁.val + j₂.val + 2 := by
  split_ifs with heq
  · subst heq
    refine le_antisymm (dist_spiderGraph_same_leg_le legs i₁ j₁ j₂) ?_
    obtain ⟨p, hp⟩ := (isTree_spiderGraph legs).connected.exists_walk_length_eq_dist
      (some ⟨i₁, j₁⟩) (some ⟨i₁, j₂⟩)
    have hlow := spiderDepth_sub_le_walk_length p
    simp only [spiderDepth] at hlow
    omega
  · refine le_antisymm ?_ ?_
    · have hconn := (isTree_spiderGraph legs).connected
      calc (spiderGraph legs).dist (some ⟨i₁, j₁⟩) (some ⟨i₂, j₂⟩)
          ≤ (spiderGraph legs).dist (some ⟨i₁, j₁⟩) none +
              (spiderGraph legs).dist none (some ⟨i₂, j₂⟩) := hconn.dist_triangle
        _ = j₁.val + j₂.val + 2 := by
              rw [dist_spiderGraph_some_none, dist_spiderGraph_none_some]
              omega
    · obtain ⟨p, hp⟩ := (isTree_spiderGraph legs).connected.exists_walk_length_eq_dist
        (some ⟨i₁, j₁⟩) (some ⟨i₂, j₂⟩)
      have hlow := spiderDepth_add_le_walk_length p heq j₁ j₂ rfl rfl
      omega

end SpiderDistance

section BallCounts

/-- Number `N^{(i)}_s = ∑_{i' ≠ i} min(ℓ_{i'}, s)` of vertices outside leg `i` at distance at most
`s` from the body `w = none`. -/
def otherLegsBallCount {k : ℕ} (legs : Fin k → ℕ) (i : Fin k) (s : ℕ) : ℕ :=
  ∑ i' ∈ Finset.univ.erase i, min (legs i') s

/-- Definitional unfolding of `otherLegsBallCount`. -/
theorem otherLegsBallCount_def {k : ℕ} (legs : Fin k → ℕ) (i : Fin k) (s : ℕ) :
    otherLegsBallCount legs i s = ∑ i' ∈ Finset.univ.erase i, min (legs i') s := rfl

/-- `N^{(i)}_0 = 0`. -/
@[simp, grind =]
theorem otherLegsBallCount_zero {k : ℕ} (legs : Fin k → ℕ) (i : Fin k) :
    otherLegsBallCount legs i 0 = 0 := by
  simp [otherLegsBallCount]

/-- `N^{(i)}_1 = k - 1` when every leg has length at least `1`. -/
theorem otherLegsBallCount_one {k : ℕ} (legs : Fin k → ℕ) (hpos : ∀ i' : Fin k, 1 ≤ legs i')
    (i : Fin k) :
    otherLegsBallCount legs i 1 = k - 1 := by
  unfold otherLegsBallCount
  have hsum : ∑ i' ∈ Finset.univ.erase i, min (legs i') 1 =
      ∑ _i' ∈ Finset.univ.erase i, 1 :=
    Finset.sum_congr rfl fun i' _ ↦ Nat.min_eq_right (hpos i')
  rw [hsum, Finset.sum_const, smul_eq_mul, mul_one, Finset.card_erase_of_mem (Finset.mem_univ i),
    Finset.card_univ, Fintype.card_fin]

/-- `N^{(i)}_s` is monotone in `s`. -/
theorem otherLegsBallCount_monotone {k : ℕ} (legs : Fin k → ℕ) (i : Fin k) :
    Monotone (otherLegsBallCount legs i) :=
  fun _ _ hab ↦ Finset.sum_le_sum fun i' _ ↦ min_le_min_left (legs i') hab

/-- `N^{(i)}_s` is bounded above by the total number of vertices outside leg `i`. -/
theorem otherLegsBallCount_le_sum {k : ℕ} (legs : Fin k → ℕ) (i : Fin k) (s : ℕ) :
    otherLegsBallCount legs i s ≤ ∑ i' ∈ Finset.univ.erase i, legs i' :=
  Finset.sum_le_sum fun i' _ ↦ Nat.min_le_left (legs i') s

private theorem le_sum_min_of_lt_sum {α : Type*} (S : Finset α) (f : α → ℕ) (t : ℕ)
    (hlt : ∑ x ∈ S, min (f x) t < ∑ x ∈ S, f x) :
    t ≤ ∑ x ∈ S, min (f x) t := by
  by_contra hnot
  push Not at hnot
  have hle : ∀ x ∈ S, f x ≤ t := by
    intro x hx
    by_contra hgt
    push Not at hgt
    have hterm : min (f x) t ≤ ∑ y ∈ S, min (f y) t :=
      Finset.single_le_sum (f := fun y ↦ min (f y) t) (fun _ _ ↦ Nat.zero_le _) hx
    have hmin : min (f x) t = t := Nat.min_eq_right (Nat.le_of_lt hgt)
    omega
  have heq : ∑ x ∈ S, min (f x) t = ∑ x ∈ S, f x :=
    Finset.sum_congr rfl fun x hx ↦ Nat.min_eq_left (hle x hx)
  omega

/-- If `N^{(i)}_s` is strictly smaller than the total number of vertices outside leg `i`, then
`s ≤ N^{(i)}_s`. -/
theorem le_otherLegsBallCount_of_lt_sum {k : ℕ} (legs : Fin k → ℕ) (i : Fin k) (s : ℕ)
    (hlt : otherLegsBallCount legs i s < ∑ i' ∈ Finset.univ.erase i, legs i') :
    s ≤ otherLegsBallCount legs i s :=
  le_sum_min_of_lt_sum (Finset.univ.erase i) legs s hlt

/-- Number `M_t = ∑_{i ∉ {i₀, i₁}} min(ℓ_i, t)` of vertices outside legs `i₀` and `i₁` at distance
at most `t` from the body `w = none`. -/
def twoLegsExcludedBallCount {k : ℕ} (legs : Fin k → ℕ) (i₀ i₁ : Fin k) (t : ℕ) : ℕ :=
  ∑ i ∈ (Finset.univ.erase i₀).erase i₁, min (legs i) t

/-- Definitional unfolding of `twoLegsExcludedBallCount`. -/
theorem twoLegsExcludedBallCount_def {k : ℕ} (legs : Fin k → ℕ) (i₀ i₁ : Fin k) (t : ℕ) :
    twoLegsExcludedBallCount legs i₀ i₁ t =
      ∑ i ∈ (Finset.univ.erase i₀).erase i₁, min (legs i) t := rfl

/-- `M_0 = 0`. -/
@[simp, grind =]
theorem twoLegsExcludedBallCount_zero {k : ℕ} (legs : Fin k → ℕ) (i₀ i₁ : Fin k) :
    twoLegsExcludedBallCount legs i₀ i₁ 0 = 0 := by
  simp [twoLegsExcludedBallCount]

/-- If `M_t` is strictly smaller than the total number of vertices outside legs `i₀` and `i₁`,
then `t ≤ M_t`. -/
theorem le_twoLegsExcludedBallCount_of_lt_sum {k : ℕ} (legs : Fin k → ℕ)
    (i₀ i₁ : Fin k) (t : ℕ)
    (hlt : twoLegsExcludedBallCount legs i₀ i₁ t <
      ∑ i ∈ (Finset.univ.erase i₀).erase i₁, legs i) :
    t ≤ twoLegsExcludedBallCount legs i₀ i₁ t :=
  le_sum_min_of_lt_sum ((Finset.univ.erase i₀).erase i₁) legs t hlt

end BallCounts

section LabelingBuilders

private theorem ite_true_eq {α : Type*} {P : Prop} [Decidable P] (h : P) (a b : α) :
    (if P then a else b) = a := by
  split_ifs; rfl

private theorem ite_false_eq {α : Type*} {P : Prop} [Decidable P] (h : ¬P) (a b : α) :
    (if P then a else b) = b := by
  split_ifs; rfl

/-- Construct a vertex labeling `V ≃ Fin (Fintype.card V)` sorting vertices in strictly increasing
order of an injective lexicographic key `key : V → ℕ ×ₗ ℕ ×ₗ ℕ`. -/
noncomputable def labelingOfKey {V : Type*} [Fintype V]
    (key : V → ℕ ×ₗ ℕ ×ₗ ℕ) (hkey : Function.Injective key) : VertexLabeling V := by
  classical
  let s : Finset (ℕ ×ₗ ℕ ×ₗ ℕ) := Finset.univ.image key
  have hs_card : s.card = Fintype.card V := by
    rw [Finset.card_image_of_injective _ hkey, Finset.card_univ]
  have hrange : Set.range key = (s : Set (ℕ ×ₗ ℕ ×ₗ ℕ)) := by ext z; simp [s]
  exact (Equiv.ofInjective key hkey).trans
    ((Equiv.subtypeEquivRight fun z ↦ by rw [hrange]; rfl).trans
      (s.orderIsoOfFin hs_card).toEquiv.symm)

private theorem labelingOfKey_lt_iff {V : Type*} [Fintype V]
    (key : V → ℕ ×ₗ ℕ ×ₗ ℕ) (hkey : Function.Injective key) (x y : V) :
    labelingOfKey key hkey x < labelingOfKey key hkey y ↔ key x < key y := by
  classical
  have hs_card : (Finset.univ.image key).card = Fintype.card V := by
    rw [Finset.card_image_of_injective _ hkey, Finset.card_univ]
  simp only [labelingOfKey, Equiv.trans_apply, Equiv.subtypeEquivRight_apply,
    Equiv.ofInjective_apply]
  exact (((Finset.univ.image key).orderIsoOfFin hs_card).symm.lt_iff_lt).trans Subtype.mk_lt_mk

private theorem fin_val_eq_card_lt {n : ℕ} (a : Fin n) :
    a.val = (Finset.univ.filter fun m : Fin n ↦ m < a).card := by
  have hbij : (Finset.univ.filter fun m : Fin n ↦ m < a).image Fin.val = Finset.range a.val := by
    ext k
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range]
    exact ⟨by rintro ⟨m, hm, rfl⟩; exact hm, fun hk ↦ ⟨⟨k, by omega⟩, hk, rfl⟩⟩
  rw [← Finset.card_range a.val, ← hbij, Finset.card_image_of_injective _ Fin.val_injective]

private theorem oneBasedLabel_labelingOfKey {V : Type*} [Fintype V]
    (key : V → ℕ ×ₗ ℕ ×ₗ ℕ) (hkey : Function.Injective key) (x : V) :
    oneBasedLabel (labelingOfKey key hkey) x =
      (Finset.univ.filter fun y : V ↦ key y < key x).card + 1 := by
  classical
  rw [oneBasedLabel_def, fin_val_eq_card_lt]
  congr 1; symm
  refine Finset.card_bij (fun y _ ↦ labelingOfKey key hkey y) ?_ ?_ ?_
  · intro y hy; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
    exact (labelingOfKey_lt_iff key hkey y x).mpr hy
  · intro y₁ _ y₂ _ h; exact (labelingOfKey key hkey).injective h
  · intro m hm; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm
    refine ⟨(labelingOfKey key hkey).symm m, ?_, Equiv.apply_symm_apply _ m⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [← labelingOfKey_lt_iff key hkey, Equiv.apply_symm_apply]; exact hm

private theorem image_oneBasedLabel_of_downward_closed {V : Type*} [Fintype V]
    (key : V → ℕ ×ₗ ℕ ×ₗ ℕ) (hkey : Function.Injective key)
    (A : Finset V) (hdown : ∀ x ∈ A, ∀ y : V, key y < key x → y ∈ A) :
    A.image (oneBasedLabel (labelingOfKey key hkey)) = Finset.Icc 1 A.card := by
  classical
  have hsub : A.image (oneBasedLabel (labelingOfKey key hkey)) ⊆ Finset.Icc 1 A.card := by
    intro k hk; obtain ⟨x, hxA, rfl⟩ := Finset.mem_image.mp hk
    rw [oneBasedLabel_labelingOfKey, Finset.mem_Icc]
    refine ⟨Nat.succ_pos _, ?_⟩
    have hlt_sub : (Finset.univ.filter fun y : V ↦ key y < key x) ⊆ A.erase x := by
      intro y hy; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
      refine Finset.mem_erase.mpr ⟨fun hxy ↦ ?_, hdown x hxA y hy⟩
      subst hxy; exact lt_irrefl _ hy
    have hcard_le := Finset.card_le_card hlt_sub
    rw [Finset.card_erase_of_mem hxA] at hcard_le
    have hpos : 1 ≤ A.card := Finset.card_pos.mpr ⟨x, hxA⟩
    omega
  refine Finset.eq_of_subset_of_card_le hsub ?_
  rw [Finset.card_image_of_injective _ (oneBasedLabel_injective _), Nat.card_Icc]; omega

private theorem injOn_legIdx_of_key_lt {k : ℕ} (legs : Fin k → ℕ)
    (key : Option (Σ i' : Fin k, Fin (legs i')) → ℕ ×ₗ ℕ ×ₗ ℕ) (i : Fin k)
    (z : Option (Σ i' : Fin k, Fin (legs i')))
    (hnone : ¬ key none < key z)
    (hother : ∀ {i' : Fin k} (j' : Fin (legs i')), i' ≠ i → ¬ key (some ⟨i', j'⟩) < key z) :
    Set.InjOn
      (fun y : Option (Σ i' : Fin k, Fin (legs i')) ↦
        match y with | none => 0 | some p => p.2.val)
      (Finset.univ.filter fun y ↦ key y < key z) := by
  intro x hx y hy hxy
  simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hx hy
  rcases x with none | ⟨ix, jx⟩ <;> rcases y with none | ⟨iy, jy⟩
  · exact absurd hx hnone
  · exact absurd hx hnone
  · exact absurd hy hnone
  · by_cases hxi : ix = i <;> by_cases hyi : iy = i
    · subst hxi hyi; dsimp only at hxy
      exact congrArg some (Sigma.ext rfl (heq_of_eq (Fin.ext hxy)))
    · exact absurd hy (hother jy hyi)
    · exact absurd hx (hother jx hxi)
    · exact absurd hx (hother jx hxi)

private theorem oneBasedLabel_leg_of_key_partition {k : ℕ} (legs : Fin k → ℕ)
    (key : Option (Σ i' : Fin k, Fin (legs i')) → ℕ ×ₗ ℕ ×ₗ ℕ)
    (hkey : Function.Injective key) (i : Fin k)
    (hnone_gt : 1 ≤ (ofLex (key none)).1)
    (hleg_eq : ∀ j : Fin (legs i),
      key (some ⟨i, j⟩) = toLex (0, toLex (legs i - 1 - j.val, 0)))
    (hother_gt : ∀ {i' : Fin k} (j' : Fin (legs i')),
      i' ≠ i → 1 ≤ (ofLex (key (some ⟨i', j'⟩))).1)
    (j : Fin (legs i)) :
    oneBasedLabel (labelingOfKey key hkey) (some ⟨i, j⟩) = legs i - j.val := by
  rw [oneBasedLabel_labelingOfKey]
  have hjlt := j.isLt
  have hnone_not : ¬ key none < key (some ⟨i, j⟩) := by
    rw [hleg_eq]; simp only [Prod.Lex.lt_iff, ofLex_toLex]; omega
  have hother_not : ∀ {i' : Fin k} (j' : Fin (legs i')),
      i' ≠ i → ¬ key (some ⟨i', j'⟩) < key (some ⟨i, j⟩) := by
    intro i' j' hi'; have := hother_gt j' hi'; rw [hleg_eq]
    simp only [Prod.Lex.lt_iff, ofLex_toLex]; omega
  have hbij : (Finset.univ.filter fun y : Option (Σ i' : Fin k, Fin (legs i')) ↦
      key y < key (some ⟨i, j⟩)).image
        (fun y ↦ match y with | none => 0 | some p => p.2.val) =
      Finset.Ioo j.val (legs i) := by
    ext m
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Ioo]
    refine ⟨?_, fun ⟨hjm, hmlt⟩ ↦ ⟨some ⟨i, ⟨m, hmlt⟩⟩, ?_, rfl⟩⟩
    · rintro ⟨none | ⟨iy, jy⟩, hy, rfl⟩
      · exact absurd hy hnone_not
      · by_cases hyi : iy = i
        · subst hyi; have := j.isLt; have := jy.isLt; dsimp only; rw [hleg_eq, hleg_eq] at hy
          simp only [Prod.Lex.lt_iff, ofLex_toLex] at hy; omega
        · exact absurd hy (hother_not jy hyi)
    · rw [hleg_eq, hleg_eq]; simp only [Prod.Lex.lt_iff, ofLex_toLex]
      right; refine ⟨trivial, Or.inl ?_⟩; omega
  have hinj := injOn_legIdx_of_key_lt legs key i (some ⟨i, j⟩) hnone_not hother_not
  have hcard : (Finset.univ.filter fun y : Option (Σ i' : Fin k, Fin (legs i')) ↦
      key y < key (some ⟨i, j⟩)).card = legs i - 1 - j.val := by
    rw [← Finset.card_image_of_injOn hinj, hbij, Nat.card_Ioo]; omega
  rw [hcard]; omega

private theorem oneBasedLabel_none_of_key_partition {k : ℕ} (legs : Fin k → ℕ)
    (key : Option (Σ i' : Fin k, Fin (legs i')) → ℕ ×ₗ ℕ ×ₗ ℕ)
    (hkey : Function.Injective key) (i : Fin k)
    (hnone_eq : key none = toLex (1, toLex (0, 0)))
    (hleg_eq : ∀ j : Fin (legs i),
      key (some ⟨i, j⟩) = toLex (0, toLex (legs i - 1 - j.val, 0)))
    (hother_gt : ∀ {i' : Fin k} (j' : Fin (legs i')),
      i' ≠ i → 2 ≤ (ofLex (key (some ⟨i', j'⟩))).1) :
    oneBasedLabel (labelingOfKey key hkey) none = legs i + 1 := by
  rw [oneBasedLabel_labelingOfKey]
  have hnone_not : ¬ key none < key none := lt_irrefl _
  have hother_not : ∀ {i' : Fin k} (j' : Fin (legs i')),
      i' ≠ i → ¬ key (some ⟨i', j'⟩) < key none := by
    intro i' j' hi'; have := hother_gt j' hi'; rw [hnone_eq]
    simp only [Prod.Lex.lt_iff, ofLex_toLex]; omega
  have hbij : (Finset.univ.filter fun y : Option (Σ i' : Fin k, Fin (legs i')) ↦
      key y < key none).image
        (fun y ↦ match y with | none => 0 | some p => p.2.val) =
      Finset.range (legs i) := by
    ext m
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range]
    refine ⟨?_, fun hmlt ↦ ⟨some ⟨i, ⟨m, hmlt⟩⟩, ?_, rfl⟩⟩
    · rintro ⟨none | ⟨iy, jy⟩, hy, rfl⟩
      · exact absurd hy hnone_not
      · by_cases hyi : iy = i
        · subst hyi; exact jy.isLt
        · exact absurd hy (hother_not jy hyi)
    · rw [hleg_eq, hnone_eq]; simp [Prod.Lex.lt_iff]
  have hinj := injOn_legIdx_of_key_lt legs key i none hnone_not hother_not
  rw [← Finset.card_range (legs i), ← hbij, Finset.card_image_of_injOn hinj]

private theorem card_biUnion_leg_lt {k : ℕ} (legs : Fin k → ℕ) (S : Finset (Fin k)) (t : ℕ) :
    (S.biUnion fun i' ↦
      (Finset.univ.filter fun j : Fin (legs i') ↦ j.val < t).image
        fun j : Fin (legs i') ↦ (some ⟨i', j⟩ : Option (Σ i : Fin k, Fin (legs i)))).card =
      ∑ i' ∈ S, min (legs i') t := by
  classical
  rw [Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun i' _ ↦ ?_
    rw [Finset.card_image_of_injective]
    · have hbij : (Finset.univ.filter fun j : Fin (legs i') ↦ j.val < t).image Fin.val =
          Finset.range (min (legs i') t) := by
        ext m
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_range, Nat.lt_min]
        exact ⟨by rintro ⟨j, hj, rfl⟩; exact ⟨j.isLt, hj⟩,
          fun ⟨h1, h2⟩ ↦ ⟨⟨m, h1⟩, h2, rfl⟩⟩
      rw [← Finset.card_range (min (legs i') t), ← hbij,
        Finset.card_image_of_injective _ Fin.val_injective]
    · intro a b hab
      exact eq_of_heq (Sigma.mk.inj_iff.mp (Option.some.inj hab)).2
  · intro i₁ _ i₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro y hy1 hy2
    simp only [Finset.mem_image] at hy1 hy2
    obtain ⟨j₁, _, rfl⟩ := hy1
    obtain ⟨j₂, _, h2⟩ := hy2
    exact hne (congrArg Sigma.fst (Option.some.inj h2)).symm

private theorem image_leg_drop_Ico {k : ℕ} (legs : Fin k → ℕ)
    (c : VertexLabeling (Option (Σ i' : Fin k, Fin (legs i'))))
    (i : Fin k) (hleg : ∀ j : Fin (legs i), oneBasedLabel c (some ⟨i, j⟩) = legs i - j.val)
    (bound : ℕ) (hbound : bound ≤ legs i + 1) :
    (((Finset.univ.filter fun m : Fin (legs i) ↦
        legs i + 1 - max 1 bound ≤ m.val).image
        fun m : Fin (legs i) ↦ (some ⟨i, m⟩ : Option (Σ i' : Fin k, Fin (legs i')))).image
        (oneBasedLabel c)) =
      Finset.Ico 1 (max 1 bound) := by
  ext lbl
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Ico]
  constructor
  · rintro ⟨_, ⟨m, hm, rfl⟩, rfl⟩
    rw [hleg]
    have hmlt := m.isLt
    omega
  · rintro ⟨h1, hlt⟩
    refine ⟨some ⟨i, ⟨legs i - lbl, by omega⟩⟩,
      ⟨⟨legs i - lbl, by omega⟩, by dsimp only; omega, rfl⟩, ?_⟩
    rw [hleg]
    dsimp only
    omega

private theorem image_prefix_sdiff_Ico {V : Type*} [Fintype V] [DecidableEq V]
    (c : VertexLabeling V) (P D : Finset V) (total bound : ℕ)
    (hP : P.image (oneBasedLabel c) = Finset.Icc 1 total)
    (hD : D.image (oneBasedLabel c) = Finset.Ico 1 (max 1 bound))
    (hle : max 1 bound ≤ total + 1) :
    (P \ D).image (oneBasedLabel c) = Finset.Icc (max 1 bound) total := by
  have hdisj : Disjoint (Finset.Ico 1 (max 1 bound)) (Finset.Icc (max 1 bound) total) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [Finset.mem_Ico, Finset.mem_Icc] at hx1 hx2
    omega
  have hunion : Finset.Ico 1 (max 1 bound) ∪ Finset.Icc (max 1 bound) total =
      Finset.Icc 1 total := by
    ext x
    simp only [Finset.mem_union, Finset.mem_Ico, Finset.mem_Icc]
    omega
  rw [Finset.image_sdiff P D (oneBasedLabel_injective c), hP, hD, ← hunion,
    Finset.union_sdiff_cancel_left hdisj]

private theorem isListDistanceConsistent_iff_of_ball_Icc {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hG : G.Connected) (c : VertexLabeling V) (u : V)
    (α β : ℕ → ℕ)
    (hball : ∀ r : ℕ, (G.closedBallFinset u r).image (oneBasedLabel c) = Finset.Icc (α r) (β r))
    (hbounds : ∀ r : ℕ, 1 ≤ α r ∧ α r ≤ oneBasedLabel c u ∧
      oneBasedLabel c u ≤ β r ∧ β r ≤ Fintype.card V) :
    IsListDistanceConsistent G c u ↔
      ∀ r : ℕ,
        (2 ≤ α r → β r - oneBasedLabel c u ≤ oneBasedLabel c u - α r + 1) ∧
        (β r ≤ Fintype.card V - 1 →
          oneBasedLabel c u - α r ≤ β r + 1 - oneBasedLabel c u) := by
  rw [lemma_ball hG c u]
  refine ⟨fun h r ↦ ?_, fun h r x y hx hy ↦ ?_⟩
  · obtain ⟨hα1, hαu, huβ, hβn⟩ := hbounds r
    refine ⟨fun hα2 ↦ ?_, fun hβn1 ↦ ?_⟩
    · obtain ⟨xmax, hxmax_ball, hxmax_lbl⟩ := Finset.mem_image.mp
        (by rw [hball r]; exact Finset.mem_Icc.mpr ⟨hαu.trans huβ, le_rfl⟩)
      obtain ⟨y, hy_lbl⟩ := exists_oneBasedLabel_eq c (k := α r - 1) (by omega) (by omega)
      have hy_not : y ∉ G.closedBallFinset u r := by
        intro hy_in
        have hmem : oneBasedLabel c y ∈ Finset.Icc (α r) (β r) := by
          rw [← hball r]
          exact Finset.mem_image_of_mem _ hy_in
        rw [hy_lbl, Finset.mem_Icc] at hmem
        omega
      have hld := h r xmax y hxmax_ball hy_not
      rw [labelDist_of_le c (by omega), labelDist_of_ge c (by omega), hxmax_lbl, hy_lbl] at hld
      omega
    · obtain ⟨xmin, hxmin_ball, hxmin_lbl⟩ := Finset.mem_image.mp
        (by rw [hball r]; exact Finset.mem_Icc.mpr ⟨le_rfl, hαu.trans huβ⟩)
      obtain ⟨y, hy_lbl⟩ := exists_oneBasedLabel_eq c (k := β r + 1) (by omega) (by omega)
      have hy_not : y ∉ G.closedBallFinset u r := by
        intro hy_in
        have hmem : oneBasedLabel c y ∈ Finset.Icc (α r) (β r) := by
          rw [← hball r]
          exact Finset.mem_image_of_mem _ hy_in
        rw [hy_lbl, Finset.mem_Icc] at hmem
        omega
      have hld := h r xmin y hxmin_ball hy_not
      rw [labelDist_of_ge c (by omega), labelDist_of_le c (by omega), hxmin_lbl, hy_lbl] at hld
      omega
  · obtain ⟨hα1, hαu, huβ, hβn⟩ := hbounds r
    obtain ⟨hA, hB⟩ := h r
    have hx_mem : oneBasedLabel c x ∈ Finset.Icc (α r) (β r) := by
      rw [← hball r]
      exact Finset.mem_image_of_mem _ hx
    rw [Finset.mem_Icc] at hx_mem
    have hy_not_mem : oneBasedLabel c y ∉ Finset.Icc (α r) (β r) := by
      intro hmem
      rw [← hball r, Finset.mem_image] at hmem
      obtain ⟨y', hy'_ball, hy'_eq⟩ := hmem
      exact hy ((oneBasedLabel_injective c hy'_eq) ▸ hy'_ball)
    rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hy_not_mem
    have hx_bound : labelDist c u x ≤
        max (oneBasedLabel c u - α r) (β r - oneBasedLabel c u) := by
      rcases le_total (oneBasedLabel c x) (oneBasedLabel c u) with hle | hge
      · rw [labelDist_of_ge c hle]
        exact le_max_of_le_left (by omega)
      · rw [labelDist_of_le c hge]
        exact le_max_of_le_right (by omega)
    have hy_b := oneBasedLabel_bounds c y
    rcases hy_not_mem with hy_lt | hy_gt
    · have hA' := hA (by omega)
      have hdy : labelDist c u y = oneBasedLabel c u - oneBasedLabel c y :=
        labelDist_of_ge c (by omega)
      rw [hdy]
      exact le_trans hx_bound (max_le (by omega) (le_trans hA' (by omega)))
    · have hB' := hB (by omega)
      have hdy : labelDist c u y = oneBasedLabel c y - oneBasedLabel c u :=
        labelDist_of_le c (by omega)
      rw [hdy]
      exact le_trans hx_bound (max_le (le_trans hB' (by omega)) (by omega))

end LabelingBuilders

section NaturalLabeling

/-- Lexicographic sorting key for `naturalLabeling legs i`. -/
def natKey {k : ℕ} (legs : Fin k → ℕ) (i : Fin k) :
    Option (Σ i' : Fin k, Fin (legs i')) → ℕ ×ₗ ℕ ×ₗ ℕ
  | none => toLex (1, toLex (0, 0))
  | some p =>
      if p.1 = i then toLex (0, toLex (legs i - 1 - p.2.val, 0))
      else toLex (2, toLex (p.2.val, p.1.val))

/-- Injectivity of `natKey legs i`. -/
theorem natKey_injective {k : ℕ} (legs : Fin k → ℕ) (i : Fin k) :
    Function.Injective (natKey legs i) := by
  intro x y hxy
  rcases x with none | ⟨ix, jx⟩ <;> rcases y with none | ⟨iy, jy⟩
  · rfl
  · simp only [natKey] at hxy; split_ifs at hxy <;> simp at hxy
  · simp only [natKey] at hxy; split_ifs at hxy <;> simp at hxy
  · by_cases hxi : ix = i <;> by_cases hyi : iy = i
    · subst hxi hyi
      simp only [natKey, ↓reduceIte, EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq, and_true,
        true_and] at hxy
      have := jx.isLt; have := jy.isLt
      refine congrArg some (Sigma.ext rfl (heq_of_eq (Fin.ext ?_)))
      dsimp only; omega
    · simp [natKey, hxi, hyi] at hxy
    · simp [natKey, hxi, hyi] at hxy
    · simp only [natKey, hxi, hyi, ↓reduceIte, EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq,
        true_and] at hxy
      obtain ⟨hj, hi⟩ := hxy; have hi' : ix = iy := Fin.ext hi; subst hi'
      exact congrArg some (Sigma.ext rfl (heq_of_eq (Fin.ext hj)))

/-- The **natural labeling** `c_i` of `spiderGraph legs` relative to leg `i`:
labels `v_{i, j}` (`1 ≤ j ≤ legs i`) by `legs i - j + 1`, the body `w = none` by `legs i + 1`,
and the remaining vertices in nondecreasing order of distance from `w`. -/
noncomputable def naturalLabeling {k : ℕ} (legs : Fin k → ℕ) (i : Fin k) :
    VertexLabeling (Option (Σ i' : Fin k, Fin (legs i'))) :=
  labelingOfKey (natKey legs i) (natKey_injective legs i)

/-- `c_i(v_{i, j}) = ℓ_i - j + 1` (in 0-based `j' : Fin (legs i)`, `legs i - j'.val`). -/
theorem oneBasedLabel_naturalLabeling_leg {k : ℕ} (legs : Fin k → ℕ)
    (i : Fin k) (j : Fin (legs i)) :
    oneBasedLabel (naturalLabeling legs i) (some ⟨i, j⟩) = legs i - j.val :=
  oneBasedLabel_leg_of_key_partition legs (natKey legs i) (natKey_injective legs i) i
    (by simp [natKey]) (fun m ↦ by simp [natKey])
    (fun {i'} _ hi' ↦ by simp [natKey, hi']) j

/-- `c_i(w) = ℓ_i + 1`. -/
@[simp]
theorem oneBasedLabel_naturalLabeling_none {k : ℕ} (legs : Fin k → ℕ) (i : Fin k) :
    oneBasedLabel (naturalLabeling legs i) none = legs i + 1 :=
  oneBasedLabel_none_of_key_partition legs (natKey legs i) (natKey_injective legs i) i
    rfl (fun m ↦ by simp [natKey]) (fun {i'} _ hi' ↦ by simp [natKey, hi'])

private noncomputable def spiderPrefixSet {k : ℕ} (legs : Fin k → ℕ)
    (S : Finset (Fin k)) (t : ℕ) :
    Finset (Option (Σ i' : Fin k, Fin (legs i'))) := by
  classical
  exact Finset.univ.filter fun y ↦ match y with
    | none => True
    | some p => p.1 ∈ S ∨ p.2.val < t

private theorem card_spiderPrefixSet {k : ℕ} (legs : Fin k → ℕ)
    (S : Finset (Fin k)) (t : ℕ) :
    (spiderPrefixSet legs S t).card =
      1 + (∑ i' ∈ S, legs i') + ∑ i' ∈ Finset.univ \ S, min (legs i') t := by
  classical
  let sNone : Finset (Option (Σ i' : Fin k, Fin (legs i'))) := {none}
  let sLegs : Finset (Option (Σ i' : Fin k, Fin (legs i'))) :=
    S.biUnion fun i' ↦ Finset.univ.image fun j : Fin (legs i') ↦ some ⟨i', j⟩
  let sOther : Finset (Option (Σ i' : Fin k, Fin (legs i'))) :=
    (Finset.univ \ S).biUnion fun i' ↦
      (Finset.univ.filter fun j : Fin (legs i') ↦ j.val < t).image fun j ↦ some ⟨i', j⟩
  have hunion : spiderPrefixSet legs S t = sNone ∪ (sLegs ∪ sOther) := by
    ext y
    simp only [spiderPrefixSet, sNone, sLegs, sOther, Finset.mem_filter, Finset.mem_univ,
      true_and, Finset.mem_union, Finset.mem_singleton, Finset.mem_biUnion, Finset.mem_image,
      Finset.mem_sdiff]
    rcases y with none | ⟨iy, jy⟩
    · simp
    · constructor
      · rintro (hyS | hlt)
        · exact Or.inr (Or.inl ⟨iy, hyS, jy, rfl⟩)
        · by_cases hyS : iy ∈ S
          · exact Or.inr (Or.inl ⟨iy, hyS, jy, rfl⟩)
          · exact Or.inr (Or.inr ⟨iy, hyS, jy, hlt, rfl⟩)
      · rintro (hnone | ⟨i', hi'S, j, hj⟩ | ⟨i', _, j, hlt, hj⟩)
        · simp at hnone
        · left; exact congrArg Sigma.fst (Option.some.inj hj) ▸ hi'S
        · have heq := Option.some.inj hj
          have hi_eq : i' = iy := congrArg Sigma.fst heq; subst hi_eq
          have hj_eq : j = jy := eq_of_heq (Sigma.mk.inj_iff.mp heq).2; subst hj_eq
          exact Or.inr hlt
  have hdisj1 : Disjoint sNone (sLegs ∪ sOther) := by
    rw [Finset.disjoint_left]; intro y hy1 hy2
    simp only [sNone, Finset.mem_singleton] at hy1; subst hy1; simp [sLegs, sOther] at hy2
  have hdisj2 : Disjoint sLegs sOther := by
    rw [Finset.disjoint_left]; intro y hy1 hy2
    simp only [sLegs, sOther, Finset.mem_biUnion, Finset.mem_image, Finset.mem_univ,
      true_and, Finset.mem_sdiff, Finset.mem_filter] at hy1 hy2
    obtain ⟨i₁, hi₁S, j₁, rfl⟩ := hy1; obtain ⟨i₂, hi₂nS, j₂, _, h2⟩ := hy2
    have hi_eq : i₂ = i₁ := congrArg Sigma.fst (Option.some.inj h2)
    exact hi₂nS (hi_eq ▸ hi₁S)
  have hcardLegs : sLegs.card = ∑ i' ∈ S, legs i' := by
    rw [Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun i' _ ↦ ?_
      rw [Finset.card_image_of_injective, Finset.card_univ, Fintype.card_fin]
      exact fun _ _ h ↦ eq_of_heq (Sigma.mk.inj_iff.mp (Option.some.inj h)).2
    · intro i₁ _ i₂ _ hne; change Disjoint _ _; rw [Finset.disjoint_left]; intro y hy1 hy2
      simp only [Finset.mem_image, Finset.mem_univ, true_and] at hy1 hy2
      obtain ⟨j₁, rfl⟩ := hy1; obtain ⟨j₂, h2⟩ := hy2
      exact hne (congrArg Sigma.fst (Option.some.inj h2)).symm
  rw [hunion, Finset.card_union_of_disjoint hdisj1, Finset.card_union_of_disjoint hdisj2,
    Finset.card_singleton, hcardLegs, card_biUnion_leg_lt]; omega

private theorem image_spiderPrefixSet_sdiff_leg {k : ℕ} (legs : Fin k → ℕ)
    (c : VertexLabeling (Option (Σ i' : Fin k, Fin (legs i'))))
    (S : Finset (Fin k)) (t : ℕ) (i : Fin k)
    (hleg : ∀ j : Fin (legs i), oneBasedLabel c (some ⟨i, j⟩) = legs i - j.val)
    (total bound : ℕ)
    (hP : (spiderPrefixSet legs S t).image (oneBasedLabel c) = Finset.Icc 1 total)
    (hbound : bound ≤ legs i + 1) (hle : max 1 bound ≤ total + 1) :
    (spiderPrefixSet legs S t \
      ((Finset.univ.filter fun m : Fin (legs i) ↦
        legs i + 1 - max 1 bound ≤ m.val).image fun m ↦ some ⟨i, m⟩)).image
      (oneBasedLabel c) = Finset.Icc (max 1 bound) total := by
  classical
  exact image_prefix_sdiff_Ico c (spiderPrefixSet legs S t) _ total bound hP
    (image_leg_drop_Ico legs c i hleg bound hbound) hle

private theorem naturalPrefixSet_downward_closed {k : ℕ} (legs : Fin k → ℕ) (i : Fin k) (s : ℕ) :
    ∀ x ∈ spiderPrefixSet legs {i} s, ∀ y, natKey legs i y < natKey legs i x →
      y ∈ spiderPrefixSet legs {i} s := by
  classical
  intro x hx y hyx
  simp only [spiderPrefixSet, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_singleton] at hx ⊢
  rcases y with none | ⟨iy, jy⟩
  · trivial
  · dsimp only
    by_cases hyi : iy = i
    · exact Or.inl hyi
    · right
      rcases x with none | ⟨ix, jx⟩
      · simp [natKey, hyi, Prod.Lex.lt_iff] at hyx
      · dsimp only at hx
        by_cases hxi : ix = i
        · simp [natKey, hyi, hxi, Prod.Lex.lt_iff] at hyx
        · simp only [natKey, hyi, hxi, ↓reduceIte, Prod.Lex.lt_iff, ofLex_toLex] at hyx
          have hxs : jx.val < s := hx.resolve_left hxi
          omega

private theorem image_naturalPrefixSet {k : ℕ} (legs : Fin k → ℕ) (i : Fin k) (s : ℕ) :
    (spiderPrefixSet legs {i} s).image (oneBasedLabel (naturalLabeling legs i)) =
      Finset.Icc 1 (legs i + 1 + otherLegsBallCount legs i s) := by
  rw [naturalLabeling, image_oneBasedLabel_of_downward_closed (natKey legs i)
    (natKey_injective legs i) (spiderPrefixSet legs {i} s)
    (naturalPrefixSet_downward_closed legs i s), card_spiderPrefixSet, Finset.sum_singleton,
    Finset.sdiff_singleton_eq_erase]
  congr 1; unfold otherLegsBallCount; omega

private theorem image_closedBall_natural_leg {k : ℕ} (legs : Fin k → ℕ)
    (i : Fin k) (j : Fin (legs i)) (r : ℕ) :
    ((spiderGraph legs).closedBallFinset (some ⟨i, j⟩) r).image
        (oneBasedLabel (naturalLabeling legs i)) =
      Finset.Icc (max 1 (legs i - j.val - r))
        (if r ≤ j.val then legs i - j.val + r
         else legs i - j.val + (j.val + 1) + otherLegsBallCount legs i (r - (j.val + 1))) := by
  classical
  have hconn := (isTree_spiderGraph legs).connected
  by_cases hr : r ≤ j.val
  · ext lbl
    simp only [Finset.mem_image, hconn.mem_closedBallFinset_iff, Finset.mem_Icc, ite_true_eq hr]
    constructor
    · rintro ⟨none | ⟨iy, jy⟩, hdist, rfl⟩
      · rw [dist_spiderGraph_some_none] at hdist; omega
      · rw [dist_spiderGraph_some_some] at hdist
        split_ifs at hdist with hyi
        · subst hyi; rw [oneBasedLabel_naturalLabeling_leg]; omega
        · omega
    · rintro ⟨h1, h2⟩
      refine ⟨some ⟨i, ⟨legs i - lbl, by omega⟩⟩, ?_, ?_⟩
      · rw [dist_spiderGraph_some_some, ite_true_eq rfl]; dsimp only; omega
      · rw [oneBasedLabel_naturalLabeling_leg]; dsimp only; omega
  · let s := r - (j.val + 1)
    let bound := legs i - j.val - r
    have hball_eq : (spiderGraph legs).closedBallFinset (some ⟨i, j⟩) r =
        spiderPrefixSet legs {i} s \
          ((Finset.univ.filter fun m : Fin (legs i) ↦
            legs i + 1 - max 1 bound ≤ m.val).image fun m ↦ some ⟨i, m⟩) := by
      ext y
      simp only [hconn.mem_closedBallFinset_iff, spiderPrefixSet, Finset.mem_sdiff,
        Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Finset.mem_image]
      rcases y with none | ⟨iy, jy⟩
      · rw [dist_spiderGraph_some_none]; simp only [true_and, not_exists, not_and]
        refine ⟨fun _ m _ hm ↦ by simp at hm, fun _ ↦ by omega⟩
      · rw [dist_spiderGraph_some_some]
        split_ifs with hyi
        · subst hyi; simp only [true_or, true_and]
          refine ⟨fun hdist ↦ ?_, fun hnot ↦ ?_⟩
          · rintro ⟨m, _, hmeq⟩
            have hmj : m = jy := eq_of_heq (Sigma.mk.inj_iff.mp (Option.some.inj hmeq)).2
            subst hmj; omega
          · by_contra hgt; exact hnot ⟨jy, by omega, rfl⟩
        · simp only
          refine ⟨fun hdist ↦ ⟨Or.inr (by omega), ?_⟩, fun ⟨hmem, _⟩ ↦ ?_⟩
          · rintro ⟨m, _, hm⟩; exact hyi (congrArg Sigma.fst (Option.some.inj hm))
          · have hlt : jy.val < s := hmem.resolve_left (Ne.symm hyi); omega
    rw [ite_false_eq hr, hball_eq]
    convert image_spiderPrefixSet_sdiff_leg legs (naturalLabeling legs i) {i} s i
      (oneBasedLabel_naturalLabeling_leg legs i)
      (legs i + 1 + otherLegsBallCount legs i s) bound
      (image_naturalPrefixSet legs i s) (by dsimp [bound]; omega) (by dsimp [bound]; omega)
      using 2; dsimp [bound, s]; omega

/-- **Lemma 5.1 (`lem:natural`, `eq:natcond`)**: On `spiderGraph legs` (`k ≥ 3`), the vertex
`v_{i, j}` (`some ⟨i, j⟩`) is list-distance consistent under the natural labeling `c_i` if and only
if `N^{(i)}_s ≤ s + 1` for every `s` with `1 ≤ s ≤ ℓ_i - 2j - 1` (in 0-based `j`,
`s + 2 * (j.val + 1) + 1 ≤ legs i`). -/
theorem lemma_natural {k : ℕ} (_hk : 3 ≤ k) (legs : Fin k → ℕ)
    (_hpos : ∀ i' : Fin k, 1 ≤ legs i') (i : Fin k) (j : Fin (legs i)) :
    some ⟨i, j⟩ ∈ consistentSet (spiderGraph legs) (naturalLabeling legs i) ↔
      ∀ s : ℕ, 1 ≤ s → s + 2 * (j.val + 1) + 1 ≤ legs i →
        otherLegsBallCount legs i s ≤ s + 1 := by
  rw [mem_consistentSet]
  have hconn := (isTree_spiderGraph legs).connected
  have hjlt := j.isLt
  have hsum_split : ∑ i' : Fin k, legs i' = legs i + ∑ i' ∈ Finset.univ.erase i, legs i' :=
    (Finset.add_sum_erase Finset.univ legs (Finset.mem_univ i)).symm
  let α : ℕ → ℕ := fun r ↦ max 1 (legs i - j.val - r)
  let β : ℕ → ℕ := fun r ↦
    if r ≤ j.val then legs i - j.val + r
    else legs i - j.val + (j.val + 1) + otherLegsBallCount legs i (r - (j.val + 1))
  rw [isListDistanceConsistent_iff_of_ball_Icc hconn (naturalLabeling legs i) (some ⟨i, j⟩) α β
    (image_closedBall_natural_leg legs i j) (fun r ↦ ?_)]
  · rw [oneBasedLabel_naturalLabeling_leg]
    refine ⟨fun h s hs1 hs2 ↦ ?_, fun h r ↦ ?_⟩
    · have hA := (h (j.val + 1 + s)).1; dsimp only [α, β] at hA
      rw [ite_false_eq (by omega)] at hA
      have hA' := hA (le_max_of_le_right (by omega))
      have hsub : j.val + 1 + s - (j.val + 1) = s := by omega
      rw [hsub] at hA'; omega
    · dsimp only [α, β]
      refine ⟨fun hα2 ↦ ?_, fun hβn1 ↦ ?_⟩
      · by_cases hr : r ≤ j.val
        · rw [ite_true_eq hr]; omega
        · rw [ite_false_eq hr]
          have hlt : 2 ≤ legs i - j.val - r := by simp only [le_max_iff] at hα2; omega
          set s := r - (j.val + 1)
          by_cases hs0 : s = 0
          · have hzero : otherLegsBallCount legs i s = 0 := by simp [hs0]
            omega
          · have hnat := h s (by omega) (by omega); omega
      · by_cases hr : r ≤ j.val
        · rw [ite_true_eq hr]; omega
        · rw [ite_false_eq hr] at hβn1 ⊢
          set s := r - (j.val + 1)
          rw [card_spiderVertex] at hβn1
          have hNs_le := otherLegsBallCount_le_sum legs i s
          have hNs_ge := le_otherLegsBallCount_of_lt_sum legs i s (by omega); omega
  · dsimp only [α, β]
    rw [oneBasedLabel_naturalLabeling_leg, card_spiderVertex]
    refine ⟨le_max_left _ _, max_le (by omega) (by omega), ?_, ?_⟩
    · split_ifs <;> omega
    · split_ifs with hr
      · omega
      · have hle := otherLegsBallCount_le_sum legs i (r - (j.val + 1)); omega

end NaturalLabeling

section SigmaAndCorollaries

/-- **Definition 5.2 (`def:sigma`)**: `σ_i = min { s ≥ 1 : N^{(i)}_s ≥ s + 2 }`, with `σ_i = ⊤`
(`∞`) when no such `s` exists. -/
noncomputable def spiderSigma {k : ℕ} (legs : Fin k → ℕ) (i : Fin k) : ℕ∞ :=
  sInf {s : ℕ∞ | ∃ n : ℕ, s = n ∧ 1 ≤ n ∧ n + 2 ≤ otherLegsBallCount legs i n}

/-- Definitional unfolding of `spiderSigma`. -/
theorem spiderSigma_def {k : ℕ} (legs : Fin k → ℕ) (i : Fin k) :
    spiderSigma legs i =
      sInf {s : ℕ∞ | ∃ n : ℕ, s = n ∧ 1 ≤ n ∧ n + 2 ≤ otherLegsBallCount legs i n} := rfl

private theorem otherLegsBallCount_eq_two_sum {k : ℕ} (hk3 : k = 3) (legs : Fin k → ℕ)
    {i i' : Fin k} (hi'ne : i' ≠ i) (s : ℕ) :
    ∃ i'' : Fin k, otherLegsBallCount legs i s = min (legs i') s + min (legs i'') s := by
  have herase_card : (Finset.univ.erase i).card = 2 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]; omega
  have hi'_mem : i' ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hi'ne, Finset.mem_univ _⟩
  have herase2_card : ((Finset.univ.erase i).erase i').card = 1 := by
    rw [Finset.card_erase_of_mem hi'_mem, herase_card]
  obtain ⟨i'', hi''_eq⟩ := Finset.card_eq_one.mp herase2_card
  refine ⟨i'', ?_⟩
  unfold otherLegsBallCount
  rw [← Finset.add_sum_erase (Finset.univ.erase i) (fun j ↦ min (legs j) s) hi'_mem,
    hi''_eq, Finset.sum_singleton]

private theorem two_mul_card_erase_le_otherLegsBallCount_two {k : ℕ} (legs : Fin k → ℕ)
    {i : Fin k} (hall2 : ∀ i' : Fin k, i' ≠ i → 2 ≤ legs i') :
    2 * (Finset.univ.erase i).card ≤ otherLegsBallCount legs i 2 := by
  have hsum : ∑ _i' ∈ Finset.univ.erase i, 2 ≤ otherLegsBallCount legs i 2 := by
    refine Finset.sum_le_sum fun i' hi' ↦ ?_
    have h2 := hall2 i' (Finset.mem_erase.mp hi').1; omega
  rw [Finset.sum_const_nat (fun _ _ ↦ rfl), Nat.mul_comm] at hsum
  exact hsum

/-- Exact value of `σ_i` (`lem:sigma`):
`1` if `k ≥ 4`, `⊤` if `k = 3` and some `i' ≠ i` has `ℓ_{i'} = 1`, and `2` if `k = 3` and both
`i' ≠ i` have `ℓ_{i'} ≥ 2`. -/
theorem spiderSigma_eq {k : ℕ} (hk : 3 ≤ k) (legs : Fin k → ℕ)
    (hpos : ∀ i' : Fin k, 1 ≤ legs i') (i : Fin k) :
    spiderSigma legs i =
      if 4 ≤ k then 1
      else if ∃ i' : Fin k, i' ≠ i ∧ legs i' = 1 then ⊤
      else 2 := by
  by_cases hk4 : 4 ≤ k
  · rw [ite_true_eq hk4, spiderSigma]
    refine le_antisymm ?_ (le_sInf fun s ⟨n, hn, hn1, _⟩ ↦ hn ▸ Nat.cast_le.mpr hn1)
    refine sInf_le ⟨1, rfl, le_rfl, ?_⟩
    rw [otherLegsBallCount_one legs hpos i]; omega
  · rw [ite_false_eq hk4]
    have hk3 : k = 3 := by omega
    by_cases hex1 : ∃ i' : Fin k, i' ≠ i ∧ legs i' = 1
    · rw [ite_true_eq hex1, spiderSigma]
      have hemp : {s : ℕ∞ | ∃ n : ℕ, s = n ∧ 1 ≤ n ∧
          n + 2 ≤ otherLegsBallCount legs i n} = ∅ := by
        ext s; simp only [Set.mem_empty_iff_false, iff_false]
        rintro ⟨n, rfl, hn1, hge⟩
        obtain ⟨i', hi'ne, hi'1⟩ := hex1
        obtain ⟨i'', hsum_eq⟩ := otherLegsBallCount_eq_two_sum hk3 legs hi'ne n
        omega
      rw [hemp, sInf_empty]
    · rw [ite_false_eq hex1, spiderSigma]
      have hall2 : ∀ i' : Fin k, i' ≠ i → 2 ≤ legs i' := fun i' hi'ne ↦ by
        have := hpos i'; have : legs i' ≠ 1 := fun h ↦ hex1 ⟨i', hi'ne, h⟩; omega
      refine le_antisymm ?_ ?_
      · refine sInf_le ⟨2, rfl, by omega, ?_⟩
        have hsum := two_mul_card_erase_le_otherLegsBallCount_two legs hall2
        have herase_card : (Finset.univ.erase i).card = 2 := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
          omega
        omega
      · refine le_sInf ?_
        rintro s ⟨n, rfl, hn1, hge⟩
        have hne1 : n ≠ 1 := fun h1 ↦ by
          rw [h1, otherLegsBallCount_one legs hpos i] at hge; omega
        exact Nat.cast_le.mpr (show 2 ≤ n by omega)

private theorem image_closedBall_natural_none {k : ℕ} (legs : Fin k → ℕ)
    (i : Fin k) (r : ℕ) :
    ((spiderGraph legs).closedBallFinset none r).image
        (oneBasedLabel (naturalLabeling legs i)) =
      Finset.Icc (max 1 (legs i + 1 - r)) (legs i + 1 + otherLegsBallCount legs i r) := by
  classical
  have hconn := (isTree_spiderGraph legs).connected
  let bound := legs i + 1 - r
  have hball_eq : (spiderGraph legs).closedBallFinset none r =
      spiderPrefixSet legs {i} r \
        ((Finset.univ.filter fun m : Fin (legs i) ↦
          legs i + 1 - max 1 bound ≤ m.val).image fun m ↦ some ⟨i, m⟩) := by
    ext y
    simp only [hconn.mem_closedBallFinset_iff, spiderPrefixSet, Finset.mem_sdiff,
      Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Finset.mem_image]
    rcases y with none | ⟨iy, jy⟩
    · rw [dist_spiderGraph_none_none]; simp only [zero_le, true_and, true_iff, not_exists, not_and]
      intro m _ hm; simp at hm
    · rw [dist_spiderGraph_none_some]
      by_cases hyi : iy = i
      · subst hyi; simp only [true_or, true_and]
        refine ⟨fun hdist ↦ ?_, fun hnot ↦ ?_⟩
        · rintro ⟨m, _, hmeq⟩
          have hmj : m = jy := eq_of_heq (Sigma.mk.inj_iff.mp (Option.some.inj hmeq)).2
          subst hmj; omega
        · by_contra hgt; exact hnot ⟨jy, by omega, rfl⟩
      · simp only
        refine ⟨fun hdist ↦ ⟨Or.inr (by omega), ?_⟩, fun ⟨hmem, _⟩ ↦ ?_⟩
        · rintro ⟨m, _, hm⟩; exact hyi (congrArg Sigma.fst (Option.some.inj hm)).symm
        · have hlt : jy.val < r := hmem.resolve_left hyi; omega
  rw [hball_eq]
  exact image_spiderPrefixSet_sdiff_leg legs (naturalLabeling legs i) {i} r i
    (oneBasedLabel_naturalLabeling_leg legs i)
    (legs i + 1 + otherLegsBallCount legs i r) bound
    (image_naturalPrefixSet legs i r) (by dsimp [bound]; omega) (by dsimp [bound]; omega)

/-- **Lemma 5.3(i) (`lem:sigma`)**: Under `c_i`, `v_{i, j}` (`some ⟨i, j⟩`) is consistent if and
only if `(legs i : ℕ∞) ≤ 2 * (j.val + 1) + spiderSigma legs i` (equivalently
`j_tex ≥ ⌈(ℓ_i - σ_i)/2⌉`, holding for all `j` when `σ_i = ⊤`). -/
theorem lemma_sigma_part1_mem {k : ℕ} (hk : 3 ≤ k) (legs : Fin k → ℕ)
    (hpos : ∀ i' : Fin k, 1 ≤ legs i') (i : Fin k) (j : Fin (legs i)) :
    some ⟨i, j⟩ ∈ consistentSet (spiderGraph legs) (naturalLabeling legs i) ↔
      (legs i : ℕ∞) ≤ (2 * (j.val + 1) : ℕ∞) + spiderSigma legs i := by
  rw [lemma_natural hk legs hpos i j, spiderSigma_eq hk legs hpos i]
  split_ifs with hk4 hex1
  · norm_cast
    refine ⟨fun h ↦ ?_, fun h s hs1 hs2 ↦ by omega⟩
    by_contra hlt
    have h1 := h 1 le_rfl (by omega)
    rw [otherLegsBallCount_one legs hpos i] at h1; omega
  · simp only [add_top, le_top, iff_true]
    intro s _ _
    obtain ⟨i', hi'ne, hi'1⟩ := hex1
    obtain ⟨i'', hsum_eq⟩ := otherLegsBallCount_eq_two_sum (by omega) legs hi'ne s
    omega
  · norm_cast
    have hall2 : ∀ i' : Fin k, i' ≠ i → 2 ≤ legs i' := fun i' hi'ne ↦ by
      have := hpos i'; have : legs i' ≠ 1 := fun h ↦ hex1 ⟨i', hi'ne, h⟩; omega
    refine ⟨fun h ↦ ?_, fun h s hs1 hs2 ↦ ?_⟩
    · by_contra hlt
      have h2 := h 2 (by omega) (by omega)
      have hsum := two_mul_card_erase_le_otherLegsBallCount_two legs hall2
      have herase_card : (Finset.univ.erase i).card = 2 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]; omega
      omega
    · have hs1' : s = 1 := by omega
      subst hs1'; rw [otherLegsBallCount_one legs hpos i]; omega

/-- **Lemma 5.3(i) count (`lem:sigma`)**: Number of consistent vertices on leg `i` under `c_i`
equals `min(ℓ_i, ⌊(ℓ_i + σ_i)/2⌋ + 1)` (and `ℓ_i` when `σ_i = ⊤`). -/
theorem lemma_sigma_part1_card {k : ℕ} (hk : 3 ≤ k) (legs : Fin k → ℕ)
    (hpos : ∀ i' : Fin k, 1 ≤ legs i') (i : Fin k) :
    ((consistentSet (spiderGraph legs) (naturalLabeling legs i)).filter
        (fun v ↦ ∃ j : Fin (legs i), v = some ⟨i, j⟩)).card =
      match spiderSigma legs i with
      | ⊤ => legs i
      | (s : ℕ) => min (legs i) ((legs i + s) / 2 + 1) := by
  classical
  have hbij : ((consistentSet (spiderGraph legs) (naturalLabeling legs i)).filter
      (fun v ↦ ∃ j : Fin (legs i), v = some ⟨i, j⟩)).card =
      (Finset.univ.filter fun j : Fin (legs i) ↦
        (legs i : ℕ∞) ≤ (2 * (j.val + 1) : ℕ∞) + spiderSigma legs i).card := by
    refine Finset.card_bij
      (fun v hv ↦ by simp only [Finset.mem_filter] at hv; exact Classical.choose hv.2) ?_ ?_ ?_
    · intro v hv
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
      rw [Classical.choose_spec hv.2] at hv
      exact (lemma_sigma_part1_mem hk legs hpos i _).mp hv.1
    · intro v₁ hv₁ v₂ hv₂ h
      simp only [Finset.mem_filter] at hv₁ hv₂
      rw [Classical.choose_spec hv₁.2, Classical.choose_spec hv₂.2, h]
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      refine ⟨some ⟨i, j⟩, ?_, ?_⟩
      · simp only [Finset.mem_filter]
        exact ⟨(lemma_sigma_part1_mem hk legs hpos i j).mpr hj, ⟨j, rfl⟩⟩
      · have hspec : (some ⟨i, j⟩ : Option (Σ i' : Fin k, Fin (legs i'))) =
            some ⟨i, Classical.choose (⟨j, rfl⟩ : ∃ m : Fin (legs i),
              (some ⟨i, j⟩ : Option (Σ i' : Fin k, Fin (legs i'))) = some ⟨i, m⟩)⟩ :=
          Classical.choose_spec (⟨j, rfl⟩ : ∃ m : Fin (legs i),
            (some ⟨i, j⟩ : Option (Σ i' : Fin k, Fin (legs i'))) = some ⟨i, m⟩)
        exact (eq_of_heq (Sigma.mk.inj_iff.mp (Option.some.inj hspec)).2).symm
  rw [hbij]
  cases hσ : spiderSigma legs i with
  | top =>
    have hall : (Finset.univ.filter fun j : Fin (legs i) ↦
        (legs i : ℕ∞) ≤ (2 * (j.val + 1) : ℕ∞) + ⊤) = Finset.univ := by ext j; simp
    rw [hall, Finset.card_univ, Fintype.card_fin]; rfl
  | coe s =>
    have hfin : (Finset.univ.filter fun j : Fin (legs i) ↦
        (legs i : ℕ∞) ≤ (2 * (j.val + 1) : ℕ∞) + (s : ℕ∞)).image Fin.val =
        Finset.Ico (legs i - min (legs i) ((legs i + s) / 2 + 1)) (legs i) := by
      ext m
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Ico]
      norm_cast
      refine ⟨?_, fun ⟨h1, h2⟩ ↦ ⟨⟨m, h2⟩, by dsimp only; omega, rfl⟩⟩
      rintro ⟨j, hj, rfl⟩; exact ⟨by omega, j.isLt⟩
    rw [← Finset.card_image_of_injective _ Fin.val_injective, hfin, Nat.card_Ico]
    change legs i - (legs i - min (legs i) ((legs i + s) / 2 + 1)) =
      min (legs i) ((legs i + s) / 2 + 1)
    omega

/-- **Lemma 5.3(ii) (`lem:sigma`)**: Under `c_i`, the body `w = none` is consistent if and only if
`ℓ_i ≤ σ_i`. -/
theorem lemma_sigma_part2 {k : ℕ} (hk : 3 ≤ k) (legs : Fin k → ℕ)
    (hpos : ∀ i' : Fin k, 1 ≤ legs i') (i : Fin k) :
    none ∈ consistentSet (spiderGraph legs) (naturalLabeling legs i) ↔
      (legs i : ℕ∞) ≤ spiderSigma legs i := by
  rw [mem_consistentSet]
  have hconn := (isTree_spiderGraph legs).connected
  let α : ℕ → ℕ := fun r ↦ max 1 (legs i + 1 - r)
  let β : ℕ → ℕ := fun r ↦ legs i + 1 + otherLegsBallCount legs i r
  have hsum_split : ∑ i' : Fin k, legs i' = legs i + ∑ i' ∈ Finset.univ.erase i, legs i' :=
    (Finset.add_sum_erase Finset.univ legs (Finset.mem_univ i)).symm
  rw [isListDistanceConsistent_iff_of_ball_Icc hconn (naturalLabeling legs i) none α β
    (image_closedBall_natural_none legs i) (fun r ↦ ?_)]
  · rw [oneBasedLabel_naturalLabeling_none, spiderSigma_eq hk legs hpos i]
    have hnone_iff :
        (∀ r : ℕ,
          (2 ≤ α r → β r - (legs i + 1) ≤ legs i + 1 - α r + 1) ∧
          (β r ≤ Fintype.card (Option (Σ i' : Fin k, Fin (legs i'))) - 1 →
            legs i + 1 - α r ≤ β r + 1 - (legs i + 1))) ↔
        ∀ r : ℕ, 1 ≤ r → r ≤ legs i - 1 → otherLegsBallCount legs i r ≤ r + 1 := by
      refine ⟨fun h r hr1 hr2 ↦ ?_, fun h r ↦ ?_⟩
      · have hA := (h r).1; dsimp only [α, β] at hA
        have hA' := hA (le_max_of_le_right (by omega)); omega
      · dsimp only [α, β]
        refine ⟨fun hα2 ↦ ?_, fun hβn1 ↦ ?_⟩
        · by_cases hr0 : r = 0
          · simp [hr0]
          · have hlt : 2 ≤ legs i + 1 - r := by simp only [le_max_iff] at hα2; omega
            have h1 := h r (by omega) (by omega); omega
        · rw [card_spiderVertex] at hβn1
          have hNr_ge := le_otherLegsBallCount_of_lt_sum legs i r (by omega); omega
    rw [hnone_iff]
    split_ifs with hk4 hex1
    · norm_cast
      refine ⟨fun h ↦ ?_, fun h r hr1 hr2 ↦ by omega⟩
      by_contra hgt; have h1 := h 1 le_rfl (by omega)
      rw [otherLegsBallCount_one legs hpos i] at h1; omega
    · simp only [le_top, iff_true]; intro r _ _
      obtain ⟨i', hi'ne, hi'1⟩ := hex1
      obtain ⟨i'', hsum_eq⟩ := otherLegsBallCount_eq_two_sum (by omega) legs hi'ne r; omega
    · norm_cast
      have hall2 : ∀ i' : Fin k, i' ≠ i → 2 ≤ legs i' := fun i' hi'ne ↦ by
        have := hpos i'; have : legs i' ≠ 1 := fun h ↦ hex1 ⟨i', hi'ne, h⟩; omega
      refine ⟨fun h ↦ ?_, fun h r hr1 hr2 ↦ ?_⟩
      · by_contra hgt; have h2 := h 2 (by omega) (by omega)
        have hsum := two_mul_card_erase_le_otherLegsBallCount_two legs hall2
        have herase_card : (Finset.univ.erase i).card = 2 := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
          omega
        omega
      · have hr1' : r = 1 := by omega
        subst hr1'; rw [otherLegsBallCount_one legs hpos i]; omega
  · dsimp only [α, β]
    rw [oneBasedLabel_naturalLabeling_none, card_spiderVertex]
    have hle := otherLegsBallCount_le_sum legs i r
    exact ⟨le_max_left _ _, max_le (by omega) (by omega), by omega, by omega⟩

/-- **Lemma 5.3(iii) (`lem:sigma`)**: Total number of consistent vertices under `c_i` among the
body `w` and leg `i` is `⌈ℓ_i/2⌉ + 1` if `σ_i = 1`, `⌊ℓ_i/2⌋ + 2` if `σ_i = 2`, and `ℓ_i + 1`
if `σ_i = ⊤`. -/
theorem lemma_sigma_part3 {k : ℕ} (hk : 3 ≤ k) (legs : Fin k → ℕ)
    (hpos : ∀ i' : Fin k, 1 ≤ legs i') (i : Fin k) :
    ((consistentSet (spiderGraph legs) (naturalLabeling legs i)).filter
        (fun v ↦ v = none ∨ ∃ j : Fin (legs i), v = some ⟨i, j⟩)).card =
      if spiderSigma legs i = 1 then (legs i + 1) / 2 + 1
      else if spiderSigma legs i = 2 then legs i / 2 + 2
      else legs i + 1 := by
  classical
  set S := consistentSet (spiderGraph legs) (naturalLabeling legs i)
  have hsplit : (S.filter fun v ↦ v = none ∨ ∃ j : Fin (legs i), v = some ⟨i, j⟩) =
      (S.filter fun v ↦ v = none) ∪
        (S.filter fun v ↦ ∃ j : Fin (legs i), v = some ⟨i, j⟩) := by
    ext v; simp only [Finset.mem_filter, Finset.mem_union]; tauto
  have hdisj : Disjoint (S.filter fun v ↦ v = none)
      (S.filter fun v ↦ ∃ j : Fin (legs i), v = some ⟨i, j⟩) := by
    rw [Finset.disjoint_left]; intro v hv1 hv2
    simp only [Finset.mem_filter] at hv1 hv2
    rcases hv1 with ⟨_, rfl⟩; rcases hv2 with ⟨_, j, hj⟩; simp at hj
  have hnone_eq (h : none ∈ S) : (S.filter fun v ↦ v = none).card = 1 := by
    have heq : (S.filter fun v ↦ v = none) = {none} := by
      ext v; simp only [Finset.mem_filter, Finset.mem_singleton]
      exact ⟨fun ⟨_, h⟩ ↦ h, fun h' ↦ ⟨h' ▸ h, h'⟩⟩
    rw [heq, Finset.card_singleton]
  have hnone_ne (h : none ∉ S) : (S.filter fun v ↦ v = none).card = 0 := by
    have heq : (S.filter fun v ↦ v = none) = ∅ := by
      ext v; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
      intro hv rfl; exact h hv
    rw [heq, Finset.card_empty]
  have hli := hpos i
  have hσ := spiderSigma_eq hk legs hpos i
  rw [hsplit, Finset.card_union_of_disjoint hdisj, lemma_sigma_part1_card hk legs hpos i]
  split_ifs at hσ with hk4 hex1
  · rw [hσ]; simp only [↓reduceIte]
    change (S.filter fun v ↦ v = none).card + min (legs i) ((legs i + 1) / 2 + 1) =
      (legs i + 1) / 2 + 1
    by_cases h1 : legs i ≤ 1
    · rw [hnone_eq ((lemma_sigma_part2 hk legs hpos i).mpr (by rw [hσ]; exact Nat.cast_le.mpr h1))]
      omega
    · rw [hnone_ne (fun h ↦ h1 (by
        have h' := (lemma_sigma_part2 hk legs hpos i).mp h; rw [hσ] at h'
        exact Nat.cast_le.mp h'))]; omega
  · rw [hσ]
    rw [hnone_eq ((lemma_sigma_part2 hk legs hpos i).mpr (by simp [hσ]))]
    change 1 + legs i = if (⊤ : ℕ∞) = 1 then _ else if (⊤ : ℕ∞) = 2 then _ else legs i + 1
    simp; omega
  · rw [hσ]; simp only [show (2 : ℕ∞) ≠ 1 by decide, ↓reduceIte,
      Nat.add_div_right (legs i) (by decide : 0 < 2)]
    by_cases h2 : legs i ≤ 2
    · rw [hnone_eq ((lemma_sigma_part2 hk legs hpos i).mpr (by rw [hσ]; exact Nat.cast_le.mpr h2))]
      omega
    · rw [hnone_ne (fun h ↦ h2 (by
        have h' := (lemma_sigma_part2 hk legs hpos i).mp h; rw [hσ] at h'
        exact Nat.cast_le.mp h'))]; omega

end SigmaAndCorollaries

section LeafPriorityAndLowerBound

/-- Lexicographic sorting key for `leafPriorityNaturalLabeling legs hne`. -/
def leafNatKey {k : ℕ} (legs : Fin k → ℕ) (i₀ i₁ : Fin k) :
    Option (Σ i' : Fin k, Fin (legs i')) → ℕ ×ₗ ℕ ×ₗ ℕ
  | none => toLex (1, toLex (0, 0))
  | some p =>
      if p.1 = i₁ then toLex (0, toLex (legs i₁ - 1 - p.2.val, 0))
      else if p.1 = i₀ then toLex (2, toLex (p.2.val, 0))
      else toLex (3, toLex (p.2.val, p.1.val))

/-- Injectivity of `leafNatKey legs i₀ i₁` when `i₁ ≠ i₀`. -/
theorem leafNatKey_injective {k : ℕ} (legs : Fin k → ℕ)
    {i₀ i₁ : Fin k} (hne : i₁ ≠ i₀) :
    Function.Injective (leafNatKey legs i₀ i₁) := by
  intro x y hxy
  rcases x with none | ⟨ix, jx⟩ <;> rcases y with none | ⟨iy, jy⟩
  · rfl
  · simp only [leafNatKey] at hxy; split_ifs at hxy <;> simp at hxy
  · simp only [leafNatKey] at hxy; split_ifs at hxy <;> simp at hxy
  · by_cases hx1 : ix = i₁ <;> by_cases hy1 : iy = i₁
    · subst hx1 hy1
      simp only [leafNatKey, ↓reduceIte, EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq, and_true,
        true_and] at hxy
      have := jx.isLt; have := jy.isLt
      exact congrArg some (Sigma.ext rfl (heq_of_eq (Fin.ext (by dsimp only; omega))))
    · by_cases hy0 : iy = i₀
      · subst hx1 hy0; simp [leafNatKey, hne.symm] at hxy
      · simp [leafNatKey, hx1, hy1, hy0] at hxy
    · by_cases hx0 : ix = i₀
      · subst hx0 hy1; simp [leafNatKey, hne.symm] at hxy
      · simp [leafNatKey, hx1, hx0, hy1] at hxy
    · by_cases hx0 : ix = i₀ <;> by_cases hy0 : iy = i₀
      · subst hx0 hy0
        simp only [leafNatKey, hne.symm, ↓reduceIte, EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq,
          and_true, true_and] at hxy
        exact congrArg some (Sigma.ext rfl (heq_of_eq (Fin.ext hxy)))
      · subst hx0; simp [leafNatKey, hne.symm, hy1, hy0] at hxy
      · subst hy0; simp [leafNatKey, hne.symm, hx1, hx0] at hxy
      · simp only [leafNatKey, hx1, hx0, hy1, hy0, ↓reduceIte, EmbeddingLike.apply_eq_iff_eq,
          Prod.mk.injEq, true_and] at hxy
        obtain ⟨hj, hi⟩ := hxy; have hi' : ix = iy := Fin.ext hi; subst hi'
        exact congrArg some (Sigma.ext rfl (heq_of_eq (Fin.ext hj)))

/-- The **leaf-priority natural labeling** `c_{i_1}^{i_0}` when `legs i₀ = 1` and `i₁ ≠ i₀`:
labels leg `i₁` backwards by `legs i₁ - j + 1`, the body `w = none` by `legs i₁ + 1`, the unique
vertex `v_{i_0, 1}` on leg `i₀` by `legs i₁ + 2`, and the remaining vertices in nondecreasing order
of distance from `w`. -/
noncomputable def leafPriorityNaturalLabeling {k : ℕ} (legs : Fin k → ℕ)
    {i₀ i₁ : Fin k} (hne : i₁ ≠ i₀) :
    VertexLabeling (Option (Σ i' : Fin k, Fin (legs i'))) :=
  labelingOfKey (leafNatKey legs i₀ i₁) (leafNatKey_injective legs hne)

/-- `c_{i_1}^{i_0}(v_{i_1, j}) = ℓ_{i_1} - j + 1`. -/
theorem oneBasedLabel_leafPriorityNaturalLabeling_leg {k : ℕ} (legs : Fin k → ℕ)
    {i₀ i₁ : Fin k} (hne : i₁ ≠ i₀) (j : Fin (legs i₁)) :
    oneBasedLabel (leafPriorityNaturalLabeling legs hne) (some ⟨i₁, j⟩) =
      legs i₁ - j.val :=
  oneBasedLabel_leg_of_key_partition legs (leafNatKey legs i₀ i₁) (leafNatKey_injective legs hne) i₁
    (by simp [leafNatKey]) (fun m ↦ by simp [leafNatKey])
    (fun {i'} _ hi' ↦ by by_cases hi0 : i' = i₀ <;> simp [leafNatKey, hi', hi0, hne.symm]) j

/-- `c_{i_1}^{i_0}(w) = ℓ_{i_1} + 1`. -/
@[simp]
theorem oneBasedLabel_leafPriorityNaturalLabeling_none {k : ℕ} (legs : Fin k → ℕ)
    {i₀ i₁ : Fin k} (hne : i₁ ≠ i₀) :
    oneBasedLabel (leafPriorityNaturalLabeling legs hne) none = legs i₁ + 1 :=
  oneBasedLabel_none_of_key_partition legs (leafNatKey legs i₀ i₁) (leafNatKey_injective legs hne)
    i₁ rfl (fun m ↦ by simp [leafNatKey])
    (fun {i'} _ hi' ↦ by by_cases hi0 : i' = i₀ <;> simp [leafNatKey, hi', hi0, hne.symm])

/-- `c_{i_1}^{i_0}(v_{i_0, 1}) = ℓ_{i_1} + 2` when `legs i₀ = 1` and `i₁ ≠ i₀`. -/
@[simp]
theorem oneBasedLabel_leafPriorityNaturalLabeling_leaf {k : ℕ} (legs : Fin k → ℕ)
    {i₀ i₁ : Fin k} (hne : i₁ ≠ i₀) (h0 : legs i₀ = 1) :
    oneBasedLabel (leafPriorityNaturalLabeling legs hne) (some ⟨i₀, ⟨0, by omega⟩⟩) =
      legs i₁ + 2 := by
  rw [leafPriorityNaturalLabeling, oneBasedLabel_labelingOfKey]
  have heq : (Finset.univ.filter fun y : Option (Σ i' : Fin k, Fin (legs i')) ↦
      leafNatKey legs i₀ i₁ y <
        leafNatKey legs i₀ i₁ (some ⟨i₀, ⟨0, by omega⟩⟩)) =
      insert none (Finset.univ.image fun j : Fin (legs i₁) ↦ some ⟨i₁, j⟩) := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_image]
    rcases y with none | ⟨iy, jy⟩
    · simp [leafNatKey, hne.symm, Prod.Lex.lt_iff]
    · by_cases hy1 : iy = i₁
      · subst hy1; simp [leafNatKey, hne.symm, Prod.Lex.lt_iff]
      · by_cases hy0 : iy = i₀
        · subst hy0; have hj0 : jy.val = 0 := by have := jy.isLt; omega
          simp only [leafNatKey, hne.symm, ↓reduceIte, hj0, lt_self_iff_false]
          refine ⟨False.elim, ?_⟩
          rintro (h | ⟨j, hj⟩)
          · simp at h
          · exact hne (congrArg Sigma.fst (Option.some.inj hj))
        · simp only [leafNatKey, hne.symm, hy1, hy0, ↓reduceIte, Prod.Lex.lt_iff, ofLex_toLex]
          refine ⟨fun h ↦ by omega, ?_⟩
          rintro (h | ⟨j, hj⟩)
          · simp at h
          · exact False.elim (hy1 (congrArg Sigma.fst (Option.some.inj hj)).symm)
  rw [heq, Finset.card_insert_of_notMem (by simp),
    Finset.card_image_of_injective _ (fun _ _ h ↦
      eq_of_heq (Sigma.mk.inj_iff.mp (Option.some.inj h)).2),
    Finset.card_univ, Fintype.card_fin]

private theorem leafPrefixSet_downward_closed {k : ℕ} (legs : Fin k → ℕ)
    {i₀ i₁ : Fin k} (hne : i₁ ≠ i₀) (t : ℕ) :
    ∀ x ∈ spiderPrefixSet legs {i₁, i₀} t, ∀ y,
      leafNatKey legs i₀ i₁ y < leafNatKey legs i₀ i₁ x →
      y ∈ spiderPrefixSet legs {i₁, i₀} t := by
  classical
  intro x hx y hyx
  simp only [spiderPrefixSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
    Finset.mem_singleton] at hx ⊢
  rcases y with none | ⟨iy, jy⟩
  · trivial
  · dsimp only
    by_cases hy1 : iy = i₁
    · exact Or.inl (Or.inl hy1)
    · by_cases hy0 : iy = i₀
      · exact Or.inl (Or.inr hy0)
      · right
        rcases x with none | ⟨ix, jx⟩
        · simp [leafNatKey, hy1, hy0, Prod.Lex.lt_iff] at hyx
        · dsimp only at hx
          by_cases hx1 : ix = i₁
          · simp [leafNatKey, hy1, hy0, hx1, Prod.Lex.lt_iff] at hyx
          · by_cases hx0 : ix = i₀
            · subst hx0; simp [leafNatKey, hy1, hy0, hne.symm, Prod.Lex.lt_iff] at hyx
            · simp only [leafNatKey, hy1, hy0, hx1, hx0, ↓reduceIte, Prod.Lex.lt_iff,
                ofLex_toLex] at hyx
              have hxt : jx.val < t := by
                rcases hx with (h1 | h0) | ht
                · exact absurd h1 hx1
                · exact absurd h0 hx0
                · exact ht
              omega

private theorem image_leafPrefixSet {k : ℕ} (legs : Fin k → ℕ)
    {i₀ i₁ : Fin k} (hne : i₁ ≠ i₀) (h0 : legs i₀ = 1) (t : ℕ) :
    (spiderPrefixSet legs {i₁, i₀} t).image
        (oneBasedLabel (leafPriorityNaturalLabeling legs hne)) =
      Finset.Icc 1 (legs i₁ + 2 + twoLegsExcludedBallCount legs i₀ i₁ t) := by
  have hsdiff : (Finset.univ : Finset (Fin k)) \ {i₁, i₀} =
      (Finset.univ.erase i₀).erase i₁ := by
    ext i; simp
  rw [leafPriorityNaturalLabeling, image_oneBasedLabel_of_downward_closed (leafNatKey legs i₀ i₁)
    (leafNatKey_injective legs hne) (spiderPrefixSet legs {i₁, i₀} t)
    (leafPrefixSet_downward_closed legs hne t), card_spiderPrefixSet, Finset.sum_pair hne, hsdiff]
  congr 1; unfold twoLegsExcludedBallCount; omega

private theorem image_closedBall_leafPriority {k : ℕ} (legs : Fin k → ℕ)
    {i₀ i₁ : Fin k} (hne : i₁ ≠ i₀) (h0 : legs i₀ = 1) (r : ℕ) :
    ((spiderGraph legs).closedBallFinset (some ⟨i₀, ⟨0, by omega⟩⟩) r).image
        (oneBasedLabel (leafPriorityNaturalLabeling legs hne)) =
      Finset.Icc (max 1 (legs i₁ + 2 - r))
        (legs i₁ + 2 + twoLegsExcludedBallCount legs i₀ i₁ (r - 1)) := by
  classical
  have hconn := (isTree_spiderGraph legs).connected
  by_cases hr0 : r = 0
  · subst hr0; ext lbl
    simp only [Finset.mem_image, hconn.mem_closedBallFinset_iff, nonpos_iff_eq_zero,
      hconn.dist_eq_zero_iff, Finset.mem_Icc]
    constructor
    · rintro ⟨w, hw, rfl⟩; subst hw
      rw [oneBasedLabel_leafPriorityNaturalLabeling_leaf legs hne h0,
        twoLegsExcludedBallCount_zero]; omega
    · rintro ⟨h1, h2⟩; rw [twoLegsExcludedBallCount_zero] at h2
      refine ⟨some ⟨i₀, ⟨0, by omega⟩⟩, rfl, ?_⟩
      rw [oneBasedLabel_leafPriorityNaturalLabeling_leaf legs hne h0]; omega
  · let bound := legs i₁ + 2 - r
    have hball_eq : (spiderGraph legs).closedBallFinset (some ⟨i₀, ⟨0, by omega⟩⟩) r =
        spiderPrefixSet legs {i₁, i₀} (r - 1) \
          ((Finset.univ.filter fun m : Fin (legs i₁) ↦
            legs i₁ + 1 - max 1 bound ≤ m.val).image fun m ↦ some ⟨i₁, m⟩) := by
      ext y
      simp only [hconn.mem_closedBallFinset_iff, spiderPrefixSet, Finset.mem_sdiff,
        Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton,
        Finset.mem_image]
      rcases y with none | ⟨iy, jy⟩
      · rw [dist_spiderGraph_some_none]; simp only [true_and, not_exists, not_and]
        refine ⟨fun _ m _ hm ↦ by simp at hm, fun _ ↦ by omega⟩
      · rw [dist_spiderGraph_some_some]
        split_ifs with hy0
        · subst hy0; have hjylt := jy.isLt; have hj0 : jy.val = 0 := by omega
          simp only [hj0, Int.sub_self, Int.natAbs_zero, Nat.zero_le, Or.inl, Or.inr, true_and,
            true_iff, not_exists, not_and]
          intro m _ hm; exact hne (congrArg Sigma.fst (Option.some.inj hm))
        · by_cases hy1 : iy = i₁
          · subst hy1; simp only [true_or, true_and]
            refine ⟨fun hdist ↦ ?_, fun hnot ↦ ?_⟩
            · rintro ⟨m, _, hmeq⟩
              have hmj : m = jy := eq_of_heq (Sigma.mk.inj_iff.mp (Option.some.inj hmeq)).2
              subst hmj; omega
            · by_contra hgt; exact hnot ⟨jy, by omega, rfl⟩
          · simp only [hy1, false_or]
            refine ⟨fun hdist ↦ ⟨Or.inr (by omega), ?_⟩, fun ⟨hmem, _⟩ ↦ ?_⟩
            · rintro ⟨m, _, hm⟩; exact hy1 (congrArg Sigma.fst (Option.some.inj hm)).symm
            · have hlt : jy.val < r - 1 := hmem.resolve_left (Ne.symm hy0); omega
    rw [hball_eq]
    exact image_spiderPrefixSet_sdiff_leg legs (leafPriorityNaturalLabeling legs hne)
      {i₁, i₀} (r - 1) i₁ (oneBasedLabel_leafPriorityNaturalLabeling_leg legs hne)
      (legs i₁ + 2 + twoLegsExcludedBallCount legs i₀ i₁ (r - 1)) bound
      (image_leafPrefixSet legs hne h0 (r - 1)) (by dsimp [bound]; omega) (by dsimp [bound]; omega)

/-- **Lemma 5.4 (`lem:leafconsistent`, `eq:leafcond`)**: When `legs i₀ = 1` and `i₁ ≠ i₀`, the
length-`1` leaf `v_{i_0, 1}` is list-distance consistent under `c_{i_1}^{i_0}` if and only if
`M_t ≤ t + 2` for every `t` with `1 ≤ t ≤ ℓ_{i_1} - 1`. -/
theorem lemma_leafconsistent {k : ℕ} (_hk : 3 ≤ k) (legs : Fin k → ℕ)
    {i₀ i₁ : Fin k} (hne : i₁ ≠ i₀) (h0 : legs i₀ = 1) :
    some ⟨i₀, ⟨0, by omega⟩⟩ ∈
        consistentSet (spiderGraph legs) (leafPriorityNaturalLabeling legs hne) ↔
      ∀ t : ℕ, 1 ≤ t → t ≤ legs i₁ - 1 → twoLegsExcludedBallCount legs i₀ i₁ t ≤ t + 2 := by
  rw [mem_consistentSet]
  have hconn := (isTree_spiderGraph legs).connected
  let α : ℕ → ℕ := fun r ↦ max 1 (legs i₁ + 2 - r)
  let β : ℕ → ℕ := fun r ↦ legs i₁ + 2 + twoLegsExcludedBallCount legs i₀ i₁ (r - 1)
  have hsum_total : ∑ i' : Fin k, legs i' =
      legs i₀ + legs i₁ + ∑ i' ∈ (Finset.univ.erase i₀).erase i₁, legs i' := by
    have h1 := (Finset.add_sum_erase Finset.univ legs (Finset.mem_univ i₀)).symm
    have h2 := (Finset.add_sum_erase (Finset.univ.erase i₀) legs
      (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩)).symm
    omega
  rw [isListDistanceConsistent_iff_of_ball_Icc hconn (leafPriorityNaturalLabeling legs hne)
    (some ⟨i₀, ⟨0, by omega⟩⟩) α β (image_closedBall_leafPriority legs hne h0) (fun r ↦ ?_)]
  · rw [oneBasedLabel_leafPriorityNaturalLabeling_leaf legs hne h0]
    refine ⟨fun h t ht1 ht2 ↦ ?_, fun h r ↦ ?_⟩
    · have hA := (h (t + 1)).1; dsimp only [α, β] at hA
      have hA' := hA (le_max_of_le_right (by omega))
      have hsub : t + 1 - 1 = t := by omega
      rw [hsub] at hA'
      omega
    · dsimp only [α, β]; refine ⟨fun hα2 ↦ ?_, fun hβn1 ↦ ?_⟩
      · by_cases hr1 : r ≤ 1
        · interval_cases r <;> simp
        · have hlt : 2 ≤ legs i₁ + 2 - r := by simp only [le_max_iff] at hα2; omega
          have ht := h (r - 1) (by omega) (by omega); omega
      · rw [card_spiderVertex] at hβn1
        have hMt_ge := le_twoLegsExcludedBallCount_of_lt_sum legs i₀ i₁ (r - 1) (by omega); omega
  · dsimp only [α, β]
    rw [oneBasedLabel_leafPriorityNaturalLabeling_leaf legs hne h0, card_spiderVertex]
    have hle : twoLegsExcludedBallCount legs i₀ i₁ (r - 1) ≤
        ∑ i' ∈ (Finset.univ.erase i₀).erase i₁, legs i' :=
      Finset.sum_le_sum fun i' _ ↦ Nat.min_le_left (legs i') (r - 1)
    exact ⟨le_max_left _ _, max_le (by omega) (by omega), by omega, by omega⟩

/-- **Corollary 5.5 (`cor:spiderlower`)**: For a spider `G = SP(w; ℓ_1, ..., ℓ_k)` with `k ≥ 3`,
`ℓ_1 ≤ ... ≤ ℓ_k`, `ℓ_i ≥ 1`, and `ℓ_k ≥ 2`, `ldc(G) ≥ ⌈ℓ_k/2⌉ + 1` if `k ≥ 4`, and
`ldc(G) ≥ ⌊ℓ_k/2⌋ + 2` if `k = 3` and `ℓ_1 ≥ 2`. -/
theorem corollary_spiderlower {k : ℕ} (hk : 3 ≤ k) (legs : Fin k → ℕ)
    (hmono : Monotone legs) (hpos : ∀ i : Fin k, 1 ≤ legs i)
    (_hlast : 2 ≤ legs ⟨k - 1, by omega⟩) :
    (4 ≤ k → (legs ⟨k - 1, by omega⟩ + 1) / 2 + 1 ≤ listDistanceConsistency (spiderGraph legs)) ∧
    (k = 3 → 2 ≤ legs ⟨0, by omega⟩ →
      legs ⟨k - 1, by omega⟩ / 2 + 2 ≤ listDistanceConsistency (spiderGraph legs)) := by
  have : NeZero k := ⟨by omega⟩; let ik : Fin k := ⟨k - 1, by omega⟩
  have hcard_le : ((consistentSet (spiderGraph legs) (naturalLabeling legs ik)).filter
      (fun v ↦ v = none ∨ ∃ j : Fin (legs ik), v = some ⟨ik, j⟩)).card ≤
      listDistanceConsistency (spiderGraph legs) :=
    le_listDistanceConsistency_of_card (naturalLabeling legs ik) (Finset.card_filter_le _ _)
  rw [lemma_sigma_part3 hk legs hpos ik] at hcard_le
  refine ⟨fun hk4 ↦ ?_, fun hk3 hl1 ↦ ?_⟩
  · rw [spiderSigma_eq hk legs hpos ik, ite_true_eq hk4, ite_true_eq rfl] at hcard_le
    exact hcard_le
  · have hσ : spiderSigma legs ik = 2 := by
      rw [spiderSigma_eq hk legs hpos ik, ite_false_eq (by omega), ite_false_eq]
      rintro ⟨i', _, hi'1⟩
      have hle := hmono (show (⟨0, by omega⟩ : Fin k) ≤ i' from Fin.zero_le i'); omega
    rw [hσ, ite_false_eq (by decide : (2 : ℕ∞) ≠ 1), ite_true_eq rfl] at hcard_le; exact hcard_le

end LeafPriorityAndLowerBound

end Papers.arxiv_2609_03803
