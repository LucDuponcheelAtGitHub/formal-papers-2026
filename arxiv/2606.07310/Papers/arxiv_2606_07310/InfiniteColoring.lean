module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Felipe Hernández, Luke Hetzel, "On growth
   rates of infinite and finite sumsets", arXiv:2606.07310v1, https://arxiv.org/abs/2606.07310.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Group.Pointwise.Set.Basic
public import PaperLib.Dynamics.LinearDynamics.UpperDensity.Basic

import Papers.arxiv_2606_07310.Defs

/-!
# Infinite Sumset Growth Rate Failure for Two-Colorings

For any nondecreasing function `H : ℕ → ℕ` on `{1, 2, ...}` tending to infinity, there exists a
2-coloring of the nonnegative integers (and equivalently a 2-coloring partition `(A₀, A₁)` of
`Set.Ici 1`) such that whenever `B` and `C` are infinite sets with `B + C` monochromatic,
`max (Dynamics.prefixCardIcc B N) (Dynamics.prefixCardIcc C N) < H N` holds for infinitely many
`N`.

The coloring is constructed as the pointwise limit `infiniteColoring H` of a nested sequence of
finite binary words `coloringWordSeq H`. Starting from `[false, true]`, step `i` appends
`2 * (thresholdIndex H w_i.length + w_i.length) + 1` copies of `!w_i.getLast!`, where
`thresholdIndex H n` is the least `r ≥ 1` with `n < H r`. Both color classes on `Set.Ici 1` are
infinite, and evaluating prefix counts at `N_i = thresholdIndex H w_i.length + w_i.length` along
steps ending in the color of `B + C` forces both `Dynamics.prefixCardIcc B N_i` and
`Dynamics.prefixCardIcc C N_i` to be at most `w_i.length < H N_i`.

## Main declarations

* `Papers.arxiv_2606_07310.thresholdIndex`, `Papers.arxiv_2606_07310.thresholdIndex_def`,
  `Papers.arxiv_2606_07310.one_le_thresholdIndex`, `Papers.arxiv_2606_07310.thresholdIndex_pos`,
  `Papers.arxiv_2606_07310.lt_apply_thresholdIndex_of_exists`,
  `Papers.arxiv_2606_07310.lt_apply_thresholdIndex`, `Papers.arxiv_2606_07310.thresholdIndex_min`,
  `Papers.arxiv_2606_07310.thresholdIndex_le_of_lt`, `Papers.arxiv_2606_07310.thresholdIndex_mono`.
* `Papers.arxiv_2606_07310.coloringWordSeq`, `Papers.arxiv_2606_07310.coloringWordSeq_def`,
  `Papers.arxiv_2606_07310.coloringWordSeq_length_succ`,
  `Papers.arxiv_2606_07310.add_two_le_coloringWordSeq_length`,
  `Papers.arxiv_2606_07310.lt_coloringWordSeq_length_self`,
  `Papers.arxiv_2606_07310.coloringWordSeq_length_strictMono`,
  `Papers.arxiv_2606_07310.tendsto_coloringWordSeq_length_atTop`,
  `Papers.arxiv_2606_07310.coloringWordSeq_prefix`,
  `Papers.arxiv_2606_07310.coloringWordSeq_getLast!_two_mul`,
  `Papers.arxiv_2606_07310.coloringWordSeq_getLast!_two_mul_add_one`,
  `Papers.arxiv_2606_07310.exists_ge_coloringWordSeq_getLast!_eq`.
* `Papers.arxiv_2606_07310.infiniteColoring`, `Papers.arxiv_2606_07310.infiniteColoring_def`,
  `Papers.arxiv_2606_07310.infiniteColoring_prefix_eq`,
  `Papers.arxiv_2606_07310.ofFn_infiniteColoring_eq`,
  `Papers.arxiv_2606_07310.infiniteColoring_eq_not_getLast!`,
  `Papers.arxiv_2606_07310.infinite_colorClass_infiniteColoring`.
* `Papers.arxiv_2606_07310.infiniteColoring_frequently_max_prefixCardIcc_lt`,
  `Papers.arxiv_2606_07310.no_growth_rate_coloring_nat0`,
  `Papers.arxiv_2606_07310.no_growth_rate_coloring`,
  `Papers.arxiv_2606_07310.no_growth_rate_coloring_sqrt`.

## Source correspondence

Corresponds to `main.tex`:
Theorem A Part 1 (`main.tex:258-263`), Theorem 3.1 (Eq. (4), `main.tex:348-354`),
and Remark 3.2 (`main.tex:375-377`).
-/

public section

namespace Papers.arxiv_2606_07310

open Filter Set
open scoped Pointwise

/-! ### Part 1: Threshold index `I(n) = min {r ≥ 1 | n < H r}` -/

section ThresholdIndex

/-- Least positive natural number `r ≥ 1` satisfying `n < H r`, guarded to `1` if no such index
exists. -/
noncomputable def thresholdIndex (H : ℕ → ℕ) (n : ℕ) : ℕ :=
  have := Classical.propDecidable (∃ r ≥ 1, n < H r)
  if h : ∃ r ≥ 1, n < H r then Nat.find h else 1

lemma thresholdIndex_def (H : ℕ → ℕ) (n : ℕ) :
    thresholdIndex H n =
      (have := Classical.propDecidable (∃ r ≥ 1, n < H r)
       if h : ∃ r ≥ 1, n < H r then Nat.find h else 1) := by rfl

/-- Every threshold index is at least `1`. -/
theorem one_le_thresholdIndex (H : ℕ → ℕ) (n : ℕ) : 1 ≤ thresholdIndex H n := by
  rw [thresholdIndex_def]
  dsimp only
  split_ifs with h
  · exact (Nat.find_spec h).1
  · exact le_rfl

@[simp]
lemma thresholdIndex_pos (H : ℕ → ℕ) (n : ℕ) : 0 < thresholdIndex H n :=
  one_le_thresholdIndex H n

/-- When some `r ≥ 1` satisfies `n < H r`, `thresholdIndex H n` attains
`n < H (thresholdIndex H n)`. -/
theorem lt_apply_thresholdIndex_of_exists {H : ℕ → ℕ} {n : ℕ} (h : ∃ r ≥ 1, n < H r) :
    n < H (thresholdIndex H n) := by
  rw [thresholdIndex_def]
  dsimp only
  split_ifs
  exact (Nat.find_spec h).2

/-- If `H` tends to infinity along `Filter.atTop`, then `n < H (thresholdIndex H n)` for all `n`. -/
theorem lt_apply_thresholdIndex {H : ℕ → ℕ}
    (htend : Filter.Tendsto H Filter.atTop Filter.atTop) (n : ℕ) :
    n < H (thresholdIndex H n) := by
  obtain ⟨r, hr1, hrH⟩ :=
    ((Filter.eventually_ge_atTop 1).and (htend.eventually_gt_atTop n)).exists
  exact lt_apply_thresholdIndex_of_exists ⟨r, hr1, hrH⟩

/-- Minimality of `thresholdIndex H n`: every `r` with `1 ≤ r < thresholdIndex H n` satisfies
`H r ≤ n`. -/
theorem thresholdIndex_min {H : ℕ → ℕ} {n r : ℕ} (hr1 : 1 ≤ r) (hr : r < thresholdIndex H n) :
    H r ≤ n := by
  rw [thresholdIndex_def] at hr
  dsimp only at hr
  split_ifs at hr with h
  · have hnot := Nat.find_min h hr
    omega
  · omega

/-- Upper bound criterion for `thresholdIndex`: if `1 ≤ r` and `n < H r`, then
`thresholdIndex H n ≤ r`. -/
theorem thresholdIndex_le_of_lt {H : ℕ → ℕ} {n r : ℕ} (hr1 : 1 ≤ r) (hn : n < H r) :
    thresholdIndex H n ≤ r := by
  by_contra! hlt
  exact absurd hn (not_lt.mpr (thresholdIndex_min hr1 hlt))

/-- Monotonicity of `thresholdIndex H` whenever `H` tends to infinity along `Filter.atTop`. -/
theorem thresholdIndex_mono {H : ℕ → ℕ}
    (htend : Filter.Tendsto H Filter.atTop Filter.atTop) : Monotone (thresholdIndex H) :=
  fun _ n hmn ↦ thresholdIndex_le_of_lt (one_le_thresholdIndex H n)
    (lt_of_le_of_lt hmn (lt_apply_thresholdIndex htend n))

end ThresholdIndex

/-! ### Part 2: Finite word tower `coloringWordSeq` and limit word `infiniteColoring` -/

section ColoringWords

/-- Recursive sequence of finite binary words starting at `[false, true]` and appending
`2 * (thresholdIndex H w.length + w.length) + 1` copies of `!w.getLast!` at each step. -/
noncomputable def coloringWordSeq (H : ℕ → ℕ) : ℕ → List Bool
  | 0 => [false, true]
  | i + 1 =>
    let w := coloringWordSeq H i
    w ++ List.replicate (2 * (thresholdIndex H w.length + w.length) + 1) (!w.getLast!)

lemma coloringWordSeq_def (H : ℕ → ℕ) (i : ℕ) :
    coloringWordSeq H i = match i with
      | 0 => [false, true]
      | j + 1 =>
        let w := coloringWordSeq H j
        w ++ List.replicate (2 * (thresholdIndex H w.length + w.length) + 1) (!w.getLast!) := by
  cases i <;> rfl

@[simp, grind =]
lemma coloringWordSeq_zero (H : ℕ → ℕ) : coloringWordSeq H 0 = [false, true] := by rfl

lemma coloringWordSeq_succ (H : ℕ → ℕ) (i : ℕ) :
    coloringWordSeq H (i + 1) = coloringWordSeq H i ++
      List.replicate
        (2 * (thresholdIndex H (coloringWordSeq H i).length + (coloringWordSeq H i).length) + 1)
        (!(coloringWordSeq H i).getLast!) := by rfl

@[grind =]
lemma coloringWordSeq_length_zero (H : ℕ → ℕ) : (coloringWordSeq H 0).length = 2 := by rfl

/-- Exact length recurrence for `coloringWordSeq H (i + 1)`. -/
theorem coloringWordSeq_length_succ (H : ℕ → ℕ) (i : ℕ) :
    (coloringWordSeq H (i + 1)).length = (coloringWordSeq H i).length +
      (2 * (thresholdIndex H (coloringWordSeq H i).length + (coloringWordSeq H i).length) + 1) := by
  rw [coloringWordSeq_succ, List.length_append, List.length_replicate]

/-- Linear lower bound `i + 2 ≤ (coloringWordSeq H i).length` for every step `i`. -/
theorem add_two_le_coloringWordSeq_length (H : ℕ → ℕ) (i : ℕ) :
    i + 2 ≤ (coloringWordSeq H i).length := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [coloringWordSeq_length_succ]
    omega

/-- Every index `n` lies strictly inside the length of `coloringWordSeq H n`. -/
theorem lt_coloringWordSeq_length_self (H : ℕ → ℕ) (n : ℕ) :
    n < (coloringWordSeq H n).length := by
  have h := add_two_le_coloringWordSeq_length H n
  omega

@[simp]
lemma coloringWordSeq_length_pos (H : ℕ → ℕ) (i : ℕ) : 0 < (coloringWordSeq H i).length := by
  have h := add_two_le_coloringWordSeq_length H i
  omega

@[simp]
lemma coloringWordSeq_ne_nil (H : ℕ → ℕ) (i : ℕ) : coloringWordSeq H i ≠ [] :=
  List.ne_nil_of_length_pos (coloringWordSeq_length_pos H i)

/-- The lengths of `coloringWordSeq H` form a strictly increasing sequence. -/
theorem coloringWordSeq_length_strictMono (H : ℕ → ℕ) :
    StrictMono (fun i ↦ (coloringWordSeq H i).length) :=
  strictMono_nat_of_lt_succ fun i ↦ by
    rw [coloringWordSeq_length_succ]
    omega

/-- The lengths `(coloringWordSeq H i).length` tend to infinity along `Filter.atTop`. -/
theorem tendsto_coloringWordSeq_length_atTop (H : ℕ → ℕ) :
    Filter.Tendsto (fun i ↦ (coloringWordSeq H i).length) Filter.atTop Filter.atTop :=
  (coloringWordSeq_length_strictMono H).tendsto_atTop

/-- Prefix coherence of the word tower: `coloringWordSeq H i` is a prefix of
`coloringWordSeq H j` whenever `i ≤ j`. -/
theorem coloringWordSeq_prefix (H : ℕ → ℕ) {i j : ℕ} (hij : i ≤ j) :
    coloringWordSeq H i <+: coloringWordSeq H j := by
  induction j with
  | zero =>
    obtain rfl : i = 0 := Nat.eq_zero_of_le_zero hij
    exact List.prefix_refl _
  | succ j ih =>
    rcases Nat.of_le_succ hij with hle | rfl
    · exact (ih hle).trans (by rw [coloringWordSeq_succ]; exact List.prefix_append _ _)
    · exact List.prefix_refl _

private lemma getLast!_append_replicate_succ (u : List Bool) (m : ℕ) (b : Bool) :
    (u ++ List.replicate (m + 1) b).getLast! = b := by
  rw [List.replicate_succ', ← List.append_assoc]
  exact List.getLast!_of_getLast? List.getLast?_concat

@[grind =]
lemma coloringWordSeq_getLast!_zero (H : ℕ → ℕ) : (coloringWordSeq H 0).getLast! = true := by rfl

@[grind =]
lemma coloringWordSeq_getLast!_succ (H : ℕ → ℕ) (i : ℕ) :
    (coloringWordSeq H (i + 1)).getLast! = !(coloringWordSeq H i).getLast! := by
  rw [coloringWordSeq_succ]
  exact getLast!_append_replicate_succ _ _ _

/-- Even-indexed words in `coloringWordSeq H` end with `true`. -/
theorem coloringWordSeq_getLast!_two_mul (H : ℕ → ℕ) (m : ℕ) :
    (coloringWordSeq H (2 * m)).getLast! = true := by
  induction m with
  | zero => exact coloringWordSeq_getLast!_zero H
  | succ m ih =>
    rw [show 2 * (m + 1) = 2 * m + 1 + 1 by omega, coloringWordSeq_getLast!_succ,
      coloringWordSeq_getLast!_succ, ih, Bool.not_not]

/-- Odd-indexed words in `coloringWordSeq H` end with `false`. -/
theorem coloringWordSeq_getLast!_two_mul_add_one (H : ℕ → ℕ) (m : ℕ) :
    (coloringWordSeq H (2 * m + 1)).getLast! = false := by
  rw [coloringWordSeq_getLast!_succ, coloringWordSeq_getLast!_two_mul]
  rfl

/-- For every target color `k : Bool` and lower bound `m : ℕ`, there exists `i ≥ m` such that
`coloringWordSeq H i` ends with `k`. -/
theorem exists_ge_coloringWordSeq_getLast!_eq (H : ℕ → ℕ) (k : Bool) (m : ℕ) :
    ∃ i ≥ m, (coloringWordSeq H i).getLast! = k := by
  cases k
  · exact ⟨2 * m + 1, by omega, coloringWordSeq_getLast!_two_mul_add_one H m⟩
  · exact ⟨2 * m, by omega, coloringWordSeq_getLast!_two_mul H m⟩

/-- Infinite limit binary word `W : ℕ → Bool` whose initial prefix of length
`(coloringWordSeq H i).length` equals `coloringWordSeq H i` for every `i`. -/
noncomputable def infiniteColoring (H : ℕ → ℕ) (n : ℕ) : Bool :=
  (coloringWordSeq H n)[n]'(lt_coloringWordSeq_length_self H n)

lemma infiniteColoring_def (H : ℕ → ℕ) (n : ℕ) :
    infiniteColoring H n = (coloringWordSeq H n)[n]'(lt_coloringWordSeq_length_self H n) := by rfl

/-- Prefix agreement of `infiniteColoring H` with `coloringWordSeq H i` at every index
`n < (coloringWordSeq H i).length`. -/
theorem infiniteColoring_prefix_eq (H : ℕ → ℕ) {i n : ℕ}
    (hn : n < (coloringWordSeq H i).length) :
    infiniteColoring H n = (coloringWordSeq H i)[n] := by
  rw [infiniteColoring_def]
  rcases le_total i n with hin | hni
  · obtain ⟨t, ht⟩ := coloringWordSeq_prefix H hin
    simp only [← ht, List.getElem_append_left hn]
  · obtain ⟨t, ht⟩ := coloringWordSeq_prefix H hni
    have hnn := lt_coloringWordSeq_length_self H n
    simp only [← ht, List.getElem_append_left hnn]

@[simp, grind =]
lemma infiniteColoring_zero (H : ℕ → ℕ) : infiniteColoring H 0 = false := by
  rw [infiniteColoring_prefix_eq H (i := 0) (by simp)]
  rfl

@[simp, grind =]
lemma infiniteColoring_one (H : ℕ → ℕ) : infiniteColoring H 1 = true := by
  rw [infiniteColoring_prefix_eq H (i := 0) (by simp)]
  rfl

/-- List-level prefix agreement: sampling `infiniteColoring H` on `0, ..., |w_i| - 1` recovers
`coloringWordSeq H i`. -/
theorem ofFn_infiniteColoring_eq (H : ℕ → ℕ) (i : ℕ) :
    List.ofFn (fun k : Fin (coloringWordSeq H i).length ↦ infiniteColoring H k.1) =
      coloringWordSeq H i := by
  apply List.ext_getElem (by simp)
  intro n h1 h2
  simp only [List.getElem_ofFn]
  exact infiniteColoring_prefix_eq H h2

/-- On the appended interval `[(coloringWordSeq H i).length, (coloringWordSeq H (i + 1)).length)`,
`infiniteColoring H` takes the constant color `!(coloringWordSeq H i).getLast!`. -/
theorem infiniteColoring_eq_not_getLast! (H : ℕ → ℕ) {i n : ℕ}
    (hlo : (coloringWordSeq H i).length ≤ n)
    (hhi : n < (coloringWordSeq H (i + 1)).length) :
    infiniteColoring H n = !(coloringWordSeq H i).getLast! := by
  rw [infiniteColoring_prefix_eq H hhi]
  have hhi' : n < (coloringWordSeq H i ++ List.replicate
      (2 * (thresholdIndex H (coloringWordSeq H i).length + (coloringWordSeq H i).length) + 1)
      (!(coloringWordSeq H i).getLast!)).length := by
    rwa [← coloringWordSeq_succ]
  have hget : (coloringWordSeq H (i + 1))[n]'hhi =
      (coloringWordSeq H i ++ List.replicate
        (2 * (thresholdIndex H (coloringWordSeq H i).length + (coloringWordSeq H i).length) + 1)
        (!(coloringWordSeq H i).getLast!))[n]'hhi' := by
    congr 1
  rw [hget, List.getElem_append_right hlo, List.getElem_replicate]

/-- Both color classes `{n ≥ 1 | infiniteColoring H n = k}` on `Set.Ici 1` are infinite for every
`H : ℕ → ℕ` and `k : Bool`. -/
theorem infinite_colorClass_infiniteColoring (H : ℕ → ℕ) (k : Bool) :
    {n : ℕ | 1 ≤ n ∧ infiniteColoring H n = k}.Infinite := by
  refine Set.infinite_of_forall_exists_gt fun m ↦ ?_
  obtain ⟨i, hi_ge, hlast⟩ := exists_ge_coloringWordSeq_getLast!_eq H (!k) m
  let n := (coloringWordSeq H i).length
  have hn_gt : m < n := by
    have h2 := add_two_le_coloringWordSeq_length H i
    omega
  have hn_lt : n < (coloringWordSeq H (i + 1)).length := by
    rw [coloringWordSeq_length_succ]
    omega
  refine ⟨n, ⟨by omega, ?_⟩, hn_gt⟩
  rw [infiniteColoring_eq_not_getLast! H le_rfl hn_lt, hlast, Bool.not_not]

end ColoringWords

/-! ### Part 3: Failure of growth rates for monochromatic sumsets -/

section NoGrowthRateColoring

private lemma prefixCardIcc_le_length_of_add_color_eq (H : ℕ → ℕ) (i : ℕ) {k : Bool}
    (hlast : (coloringWordSeq H i).getLast! = k) {S : Set ℕ} {s₀ : ℕ}
    (hs₀ : s₀ ≤ (coloringWordSeq H i).length)
    (hsum : ∀ y ∈ S, infiniteColoring H (s₀ + y) = k) :
    Dynamics.prefixCardIcc S
      (thresholdIndex H (coloringWordSeq H i).length + (coloringWordSeq H i).length) ≤
      (coloringWordSeq H i).length := by
  let L := (coloringWordSeq H i).length
  let N := thresholdIndex H L + L
  have hsub : S ∩ Set.Icc 1 N ⊆ Set.Icc 1 L := by
    intro y ⟨hyS, hy1, hyN⟩
    refine ⟨hy1, ?_⟩
    by_contra! hgt
    have hlo : L ≤ s₀ + y := by omega
    have hhi : s₀ + y < (coloringWordSeq H (i + 1)).length := by
      rw [coloringWordSeq_length_succ]
      change s₀ + y < L + (2 * N + 1)
      omega
    have hcol := infiniteColoring_eq_not_getLast! H hlo hhi
    rw [hsum y hyS, hlast] at hcol
    cases k <;> simp at hcol
  calc Dynamics.prefixCardIcc S N
      = (S ∩ Set.Icc 1 N).ncard := Dynamics.prefixCardIcc_def S N
    _ ≤ (Set.Icc 1 L).ncard := Set.ncard_le_ncard hsub (Set.finite_Icc 1 L)
    _ = (Set.univ ∩ Set.Icc 1 L).ncard := by rw [Set.univ_inter]
    _ = Dynamics.prefixCardIcc Set.univ L := (Dynamics.prefixCardIcc_def Set.univ L).symm
    _ = L := Dynamics.prefixCardIcc_univ L

/-- For any function `H : ℕ → ℕ` that is nondecreasing on `{1, 2, ...}` and tends to infinity,
if `B, C ⊆ ℕ` are nonempty and `B + C` is monochromatic under `infiniteColoring H`, then
`max (Dynamics.prefixCardIcc B N) (Dynamics.prefixCardIcc C N) < H N` for infinitely many `N`. -/
theorem infiniteColoring_frequently_max_prefixCardIcc_lt {H : ℕ → ℕ}
    (hmono : ∀ m n, 1 ≤ m → m ≤ n → H m ≤ H n)
    (htend : Filter.Tendsto H Filter.atTop Filter.atTop)
    {B C : Set ℕ} (hB : B.Nonempty) (hC : C.Nonempty)
    (hmono_BC : ∃ k : Bool, ∀ x ∈ B + C, infiniteColoring H x = k) :
    ∃ᶠ N : ℕ in Filter.atTop,
      max (Dynamics.prefixCardIcc B N) (Dynamics.prefixCardIcc C N) < H N := by
  obtain ⟨b₀, hb₀⟩ := hB
  obtain ⟨c₀, hc₀⟩ := hC
  obtain ⟨k, hk⟩ := hmono_BC
  rw [Filter.frequently_atTop]
  intro M
  obtain ⟨i, hi_ge, hlast⟩ := exists_ge_coloringWordSeq_getLast!_eq H k (max M (max b₀ c₀))
  let L := (coloringWordSeq H i).length
  let N := thresholdIndex H L + L
  have hiL : i + 2 ≤ L := add_two_le_coloringWordSeq_length H i
  have hbL : b₀ ≤ L := by
    have : b₀ ≤ max M (max b₀ c₀) := le_trans (le_max_left b₀ c₀) (le_max_right M _)
    omega
  have hcL : c₀ ≤ L := by
    have : c₀ ≤ max M (max b₀ c₀) := le_trans (le_max_right b₀ c₀) (le_max_right M _)
    omega
  have hMN : M ≤ N := by
    have : M ≤ max M (max b₀ c₀) := le_max_left M _
    omega
  have hC_le : Dynamics.prefixCardIcc C N ≤ L :=
    prefixCardIcc_le_length_of_add_color_eq H i hlast hbL fun y hy ↦
      hk (b₀ + y) (Set.add_mem_add hb₀ hy)
  have hB_le : Dynamics.prefixCardIcc B N ≤ L :=
    prefixCardIcc_le_length_of_add_color_eq H i hlast hcL fun y hy ↦ by
      rw [add_comm c₀ y]
      exact hk (y + c₀) (Set.add_mem_add hy hc₀)
  have hHL : L < H (thresholdIndex H L) := lt_apply_thresholdIndex htend L
  have hHN : H (thresholdIndex H L) ≤ H N :=
    hmono (thresholdIndex H L) N (one_le_thresholdIndex H L) (Nat.le_add_right _ _)
  exact ⟨N, hMN, lt_of_le_of_lt (max_le hB_le hC_le) (lt_of_lt_of_le hHL hHN)⟩

/-- **No growth rate for monochromatic infinite sumsets on `ℕ₀`**: for any function `H : ℕ → ℕ`
nondecreasing on `{1, 2, ...}` with `H N → ∞`, there exists a 2-coloring `c : ℕ → Bool` such that
whenever `B, C ⊆ ℕ` are infinite and `B + C` is monochromatic under `c`,
`max (Dynamics.prefixCardIcc B N) (Dynamics.prefixCardIcc C N) < H N` holds for infinitely many
`N`. -/
theorem no_growth_rate_coloring_nat0 {H : ℕ → ℕ}
    (hmono : ∀ m n, 1 ≤ m → m ≤ n → H m ≤ H n)
    (htend : Filter.Tendsto H Filter.atTop Filter.atTop) :
    ∃ c : ℕ → Bool, ∀ B C : Set ℕ, B.Infinite → C.Infinite →
      (∃ k : Bool, ∀ x ∈ B + C, c x = k) →
      ∃ᶠ N : ℕ in Filter.atTop,
        max (Dynamics.prefixCardIcc B N) (Dynamics.prefixCardIcc C N) < H N :=
  ⟨infiniteColoring H, fun _ _ hB hC hBC ↦
    infiniteColoring_frequently_max_prefixCardIcc_lt hmono htend hB.nonempty hC.nonempty hBC⟩

/-- **No growth rate for monochromatic infinite sumsets on `ℕ = Set.Ici 1`**: for any function
`H : ℕ → ℕ` nondecreasing on `{1, 2, ...}` with `H N → ∞`, there exists a disjoint 2-coloring
partition `Set.Ici 1 = A₀ ∪ A₁` such that for all infinite subsets `B, C ⊆ Set.Ici 1` with
`B + C ⊆ A₀` or `B + C ⊆ A₁`,
`max (Dynamics.prefixCardIcc B N) (Dynamics.prefixCardIcc C N) < H N` holds for infinitely many
`N`. -/
theorem no_growth_rate_coloring {H : ℕ → ℕ}
    (hmono : ∀ m n, 1 ≤ m → m ≤ n → H m ≤ H n)
    (htend : Filter.Tendsto H Filter.atTop Filter.atTop) :
    ∃ A₀ A₁ : Set ℕ, A₀ ⊆ Set.Ici 1 ∧ A₁ ⊆ Set.Ici 1 ∧ Disjoint A₀ A₁ ∧
      A₀ ∪ A₁ = Set.Ici 1 ∧
      ∀ B C : Set ℕ, B ⊆ Set.Ici 1 → C ⊆ Set.Ici 1 → B.Infinite → C.Infinite →
        (B + C ⊆ A₀ ∨ B + C ⊆ A₁) →
        ∃ᶠ N : ℕ in Filter.atTop,
          max (Dynamics.prefixCardIcc B N) (Dynamics.prefixCardIcc C N) < H N := by
  let A₀ : Set ℕ := {x : ℕ | 1 ≤ x ∧ infiniteColoring H x = false}
  let A₁ : Set ℕ := {x : ℕ | 1 ≤ x ∧ infiniteColoring H x = true}
  refine ⟨A₀, A₁, fun _ hx ↦ hx.1, fun _ hx ↦ hx.1, ?_, ?_, ?_⟩
  · rw [Set.disjoint_left]
    intro x hx0 hx1
    have h0 : infiniteColoring H x = false := hx0.2
    have h1 : infiniteColoring H x = true := hx1.2
    rw [h0] at h1
    exact Bool.noConfusion h1
  · ext x
    simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_Ici, A₀, A₁]
    refine ⟨fun h ↦ h.elim And.left And.left, fun hx ↦ ?_⟩
    cases infiniteColoring H x
    · exact Or.inl ⟨hx, rfl⟩
    · exact Or.inr ⟨hx, rfl⟩
  · intro B C _ _ hB hC hBC
    refine infiniteColoring_frequently_max_prefixCardIcc_lt hmono htend hB.nonempty hC.nonempty ?_
    rcases hBC with hsub0 | hsub1
    · exact ⟨false, fun x hx ↦ (hsub0 hx).2⟩
    · exact ⟨true, fun x hx ↦ (hsub1 hx).2⟩

/-- Concrete sublinear growth-rate instance: there exists a disjoint 2-coloring partition
`Set.Ici 1 = A₀ ∪ A₁` such that every monochromatic infinite sumset `B + C` with
`B, C ⊆ Set.Ici 1` satisfies
`max (Dynamics.prefixCardIcc B N) (Dynamics.prefixCardIcc C N) < Nat.sqrt N` infinitely often. -/
theorem no_growth_rate_coloring_sqrt :
    ∃ A₀ A₁ : Set ℕ, A₀ ⊆ Set.Ici 1 ∧ A₁ ⊆ Set.Ici 1 ∧ Disjoint A₀ A₁ ∧
      A₀ ∪ A₁ = Set.Ici 1 ∧
      ∀ B C : Set ℕ, B ⊆ Set.Ici 1 → C ⊆ Set.Ici 1 → B.Infinite → C.Infinite →
        (B + C ⊆ A₀ ∨ B + C ⊆ A₁) →
        ∃ᶠ N : ℕ in Filter.atTop,
          max (Dynamics.prefixCardIcc B N) (Dynamics.prefixCardIcc C N) < Nat.sqrt N := by
  refine no_growth_rate_coloring (fun _ _ _ hmn ↦ Nat.sqrt_le_sqrt hmn) ?_
  rw [Filter.tendsto_atTop_atTop]
  intro b
  exact ⟨b * b, fun n hn ↦ by simpa only [Nat.sqrt_eq] using Nat.sqrt_le_sqrt hn⟩

end NoGrowthRateColoring

end Papers.arxiv_2606_07310
