module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Damilola Fasiku, Wentao Tang, "A
   Decomposition-Based Data-Driven Branch-and-Bound Approach for Black-Box Global Optimization",
   arXiv:2610.20539, https://arxiv.org/abs/2610.20539. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_20539.Defs

import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Domain Refinement and Diameter Decay for Two-Level Branch-and-Bound

Formalizes longest-interval bisection on outer coupling boxes, the private-partition resolution
schedule $M_\nu$, uniform private-domain partitioning, and local-domain diameter decay for
`arXiv:2610.20539` under standard Lean axioms.

## Main declarations

* `BoxBounds`, `boxWidth`, `maxBoxWidth`, `bisectCoord`, `longestCoord`, `LongestBisectionStep`,
  `LongestBisectionSeq`, `longest_bisection_diam_tendsto_zero`: longest-interval box bisection
  and exhaustive outer branching.
* `partitionResolution`, `partitionResolution_pos`, `tendsto_partitionResolution_atTop`:
  private-partition resolution schedule $M_\nu$.
* `uniformSubbox`, `iUnion_uniformSubbox_eq`, `uniformSubbox_nonempty`, `diam_uniformSubbox_le`:
  uniform component partitioning.
* `privateSubboxDiamBound`, `maxPrivateSubboxDiam`, `maxLocalDomainDiam`,
  `private_diameter_decay`, `local_domain_diameter_decay`: local-domain diameter decay.

## Source correspondence

* `main.tex` (`arXiv:2610.20539`):
  - Algorithm 2: `partitionResolution`, `bisectCoord`,
    `longestCoord`, `LongestBisectionSeq`.
  - Section 3.2 (Eq. `(9)`):
    `uniformSubbox`, `iUnion_uniformSubbox_eq`.
  - Assumption 2 (Eq. `(58)`): `longest_bisection_diam_tendsto_zero`.
  - Proposition 3 (Eq. `(59)–(60)`):
    `private_diameter_decay`, `local_domain_diameter_decay`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Metric Set Topology
open scoped BigOperators

namespace Papers.arxiv_2610_20539

/-! ### 1. Longest-Interval Box Bisection and Exhaustive Branching -/

section BoxBisection

/-- Lower and upper coordinate bounds `l ≤ u` defining a nonempty closed coordinate box. -/
@[ext]
structure BoxBounds (ι : Type*) where
  /-- Lower coordinate bounds. -/
  l : ι → ℝ
  /-- Upper coordinate bounds. -/
  u : ι → ℝ
  /-- Componentwise ordering `l i ≤ u i` ensuring nonemptiness. -/
  hlu : ∀ i : ι, l i ≤ u i

theorem BoxBounds.nonempty {ι : Type*} (b : BoxBounds ι) : (boxSet b.l b.u).Nonempty :=
  (boxSet_nonempty_iff b.l b.u).mpr b.hlu

/-- Coordinate width `u i - l i` of a box along coordinate `i`. -/
def boxWidth {ι : Type*} (b : BoxBounds ι) (i : ι) : ℝ := b.u i - b.l i

theorem boxWidth_def {ι : Type*} (b : BoxBounds ι) :
    boxWidth b = fun i ↦ b.u i - b.l i := by rfl

@[simp] theorem boxWidth_apply {ι : Type*} (b : BoxBounds ι) (i : ι) :
    boxWidth b i = b.u i - b.l i := by rfl

theorem boxWidth_nonneg {ι : Type*} (b : BoxBounds ι) (i : ι) : 0 ≤ boxWidth b i :=
  sub_nonneg.mpr (b.hlu i)

/-- Maximum coordinate width `max_i (u i - l i)` across all coordinates of a box. -/
def maxBoxWidth {ι : Type*} [Fintype ι] (b : BoxBounds ι) : ℝ :=
  if h : (Finset.univ : Finset ι).Nonempty then Finset.sup' Finset.univ h (boxWidth b) else 0

theorem maxBoxWidth_def {ι : Type*} [Fintype ι] (b : BoxBounds ι) :
    maxBoxWidth b = if h : (Finset.univ : Finset ι).Nonempty then
      Finset.sup' Finset.univ h (boxWidth b) else 0 := by rfl

theorem maxBoxWidth_eq_sup' {ι : Type*} [Fintype ι] [Nonempty ι] (b : BoxBounds ι) :
    maxBoxWidth b = Finset.sup' Finset.univ Finset.univ_nonempty (boxWidth b) := by
  rw [maxBoxWidth_def, dite_eq_left_of_eq_true (eq_true Finset.univ_nonempty)]

theorem maxBoxWidth_nonneg {ι : Type*} [Fintype ι] (b : BoxBounds ι) : 0 ≤ maxBoxWidth b := by
  rw [maxBoxWidth_def]; split_ifs with h
  · obtain ⟨i, hi⟩ := h; exact le_trans (boxWidth_nonneg b i) (Finset.le_sup' (boxWidth b) hi)
  · exact le_rfl

theorem boxWidth_le_maxBoxWidth {ι : Type*} [Fintype ι] (b : BoxBounds ι) (i : ι) :
    boxWidth b i ≤ maxBoxWidth b := by
  rw [maxBoxWidth_def, dite_eq_left_of_eq_true (eq_true ⟨i, Finset.mem_univ i⟩)]
  exact Finset.le_sup' (boxWidth b) (Finset.mem_univ i)

theorem maxBoxWidth_le_iff {ι : Type*} [Fintype ι] [Nonempty ι] (b : BoxBounds ι) {M : ℝ} :
    maxBoxWidth b ≤ M ↔ ∀ i : ι, boxWidth b i ≤ M := by
  rw [maxBoxWidth_eq_sup', Finset.sup'_le_iff]
  exact ⟨fun h i ↦ h i (Finset.mem_univ i), fun h i _ ↦ h i⟩

theorem diam_boxSet_le_maxBoxWidth {ι : Type*} [Fintype ι] (b : BoxBounds ι) :
    Metric.diam (boxSet b.l b.u) ≤ Real.sqrt (Fintype.card ι : ℝ) * maxBoxWidth b := by
  refine diam_boxSet_le.trans ?_
  have hsum : ∑ i : ι, (b.u i - b.l i) ^ 2 ≤ (Fintype.card ι : ℝ) * (maxBoxWidth b) ^ 2 := by
    calc ∑ i : ι, (b.u i - b.l i) ^ 2
        ≤ ∑ _i : ι, (maxBoxWidth b) ^ 2 := Finset.sum_le_sum fun i _ ↦
          pow_le_pow_left₀ (boxWidth_nonneg b i) (boxWidth_le_maxBoxWidth b i) 2
      _ = (Fintype.card ι : ℝ) * (maxBoxWidth b) ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]
  exact (Real.sqrt_le_sqrt hsum).trans_eq (by
    rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq (maxBoxWidth_nonneg b)])

/-- Bisect a box along coordinate `i₀` at the midpoint `(l i₀ + u i₀) / 2`, producing the
left child (`left = true`) or right child (`left = false`). -/
def bisectCoord {ι : Type*} (b : BoxBounds ι) (i₀ : ι) (left : Bool) : BoxBounds ι :=
  let _ := Classical.propDecidable
  { l := fun i ↦ if i = i₀ then (if left then b.l i₀ else (b.l i₀ + b.u i₀) / 2) else b.l i
    u := fun i ↦ if i = i₀ then (if left then (b.l i₀ + b.u i₀) / 2 else b.u i₀) else b.u i
    hlu := fun i ↦ by split_ifs <;> linarith [b.hlu i₀, b.hlu i] }

@[simp] theorem bisectCoord_l_true_self {ι : Type*} (b : BoxBounds ι) (i₀ : ι) :
    (bisectCoord b i₀ true).l i₀ = b.l i₀ := by
  let _ := Classical.propDecidable
  change (if i₀ = i₀ then if true = true then b.l i₀ else _ else b.l i₀) = b.l i₀; simp

@[simp] theorem bisectCoord_u_true_self {ι : Type*} (b : BoxBounds ι) (i₀ : ι) :
    (bisectCoord b i₀ true).u i₀ = (b.l i₀ + b.u i₀) / 2 := by
  let _ := Classical.propDecidable
  change (if i₀ = i₀ then if true = true then (b.l i₀ + b.u i₀) / 2 else _ else b.u i₀) = _; simp

@[simp] theorem bisectCoord_l_false_self {ι : Type*} (b : BoxBounds ι) (i₀ : ι) :
    (bisectCoord b i₀ false).l i₀ = (b.l i₀ + b.u i₀) / 2 := by
  let _ := Classical.propDecidable
  change (if i₀ = i₀ then if false = true then _ else (b.l i₀ + b.u i₀) / 2 else b.l i₀) = _; simp

@[simp] theorem bisectCoord_u_false_self {ι : Type*} (b : BoxBounds ι) (i₀ : ι) :
    (bisectCoord b i₀ false).u i₀ = b.u i₀ := by
  let _ := Classical.propDecidable
  change (if i₀ = i₀ then if false = true then _ else b.u i₀ else b.u i₀) = b.u i₀; simp

@[simp] theorem bisectCoord_l_ne {ι : Type*} (b : BoxBounds ι) {i₀ i : ι}
    (hi : i ≠ i₀) (left : Bool) : (bisectCoord b i₀ left).l i = b.l i := by
  let _ := Classical.propDecidable; change (if i = i₀ then _ else b.l i) = b.l i; simp [hi]

@[simp] theorem bisectCoord_u_ne {ι : Type*} (b : BoxBounds ι) {i₀ i : ι}
    (hi : i ≠ i₀) (left : Bool) : (bisectCoord b i₀ left).u i = b.u i := by
  let _ := Classical.propDecidable; change (if i = i₀ then _ else b.u i) = b.u i; simp [hi]

theorem boxWidth_bisectCoord_self {ι : Type*} (b : BoxBounds ι) (i₀ : ι) (left : Bool) :
    boxWidth (bisectCoord b i₀ left) i₀ = boxWidth b i₀ / 2 := by
  cases left <;> simp [boxWidth_apply] <;> ring

theorem boxWidth_bisectCoord_ne {ι : Type*} (b : BoxBounds ι) {i₀ i : ι}
    (hi : i ≠ i₀) (left : Bool) : boxWidth (bisectCoord b i₀ left) i = boxWidth b i := by
  rw [boxWidth_apply, bisectCoord_l_ne b hi, bisectCoord_u_ne b hi, boxWidth_apply]

theorem boxWidth_bisectCoord_le {ι : Type*} (b : BoxBounds ι) (i₀ : ι) (left : Bool) (i : ι) :
    boxWidth (bisectCoord b i₀ left) i ≤ boxWidth b i := by
  by_cases hi : i = i₀
  · subst hi; rw [boxWidth_bisectCoord_self]; linarith [boxWidth_nonneg b i]
  · rw [boxWidth_bisectCoord_ne b hi]

theorem maxBoxWidth_bisectCoord_le {ι : Type*} [Fintype ι]
    (b : BoxBounds ι) (i₀ : ι) (left : Bool) :
    maxBoxWidth (bisectCoord b i₀ left) ≤ maxBoxWidth b := by
  rw [maxBoxWidth_def, maxBoxWidth_def]; split_ifs with h
  · exact Finset.sup'_le h _ fun i _ ↦ (boxWidth_bisectCoord_le b i₀ left i).trans
      (Finset.le_sup' (boxWidth b) (Finset.mem_univ i))
  · exact le_rfl

/-- Every bisection child box is contained in its parent box. -/
theorem boxSet_subset_bisect {ι : Type*} (b : BoxBounds ι) (i₀ : ι) (left : Bool) :
    boxSet (bisectCoord b i₀ left).l (bisectCoord b i₀ left).u ⊆ boxSet b.l b.u := by
  intro x hx; rw [mem_boxSet] at hx ⊢; intro i; have hxi := hx i
  by_cases hi : i = i₀
  · subst hi; cases left <;> simp only [bisectCoord_l_false_self, bisectCoord_u_false_self,
      bisectCoord_l_true_self, bisectCoord_u_true_self, mem_Icc] at hxi ⊢
    · exact ⟨by linarith [b.hlu i], hxi.2⟩
    · exact ⟨hxi.1, by linarith [b.hlu i]⟩
  · simpa [hi] using hxi

/-- Bisection partitions a box into the union of its left and right children. -/
theorem boxSet_eq_bisect_union {ι : Type*} (b : BoxBounds ι) (i₀ : ι) :
    boxSet b.l b.u =
      boxSet (bisectCoord b i₀ true).l (bisectCoord b i₀ true).u ∪
        boxSet (bisectCoord b i₀ false).l (bisectCoord b i₀ false).u := by
  apply Subset.antisymm _ (union_subset (boxSet_subset_bisect b i₀ true)
    (boxSet_subset_bisect b i₀ false))
  intro x hx; rw [mem_boxSet] at hx
  rcases le_total (x i₀) ((b.l i₀ + b.u i₀) / 2) with hle | hge
  · left; rw [mem_boxSet]; intro i; by_cases hi : i = i₀
    · subst hi; simpa using ⟨(hx i).1, hle⟩
    · simp [hi, hx i]
  · right; rw [mem_boxSet]; intro i; by_cases hi : i = i₀
    · subst hi; simpa using ⟨hge, (hx i).2⟩
    · simp [hi, hx i]

/-- Coordinate index attaining the maximum interval width of `b`. -/
def longestCoord {ι : Type*} [Fintype ι] [Nonempty ι] (b : BoxBounds ι) : ι :=
  Classical.choose (Finset.exists_mem_eq_sup' Finset.univ_nonempty (boxWidth b))

theorem boxWidth_longestCoord {ι : Type*} [Fintype ι] [Nonempty ι] (b : BoxBounds ι) :
    boxWidth b (longestCoord b) = maxBoxWidth b := by
  rw [maxBoxWidth_eq_sup']
  exact (Classical.choose_spec
    (Finset.exists_mem_eq_sup' Finset.univ_nonempty (boxWidth b))).2.symm

theorem boxWidth_le_longestCoord {ι : Type*} [Fintype ι] [Nonempty ι]
    (b : BoxBounds ι) (i : ι) : boxWidth b i ≤ boxWidth b (longestCoord b) := by
  rw [boxWidth_longestCoord]; exact boxWidth_le_maxBoxWidth b i

/-- One step of longest-interval bisection: `b'` is the left or right child obtained by
splitting `b` along `longestCoord b`. -/
def LongestBisectionStep {ι : Type*} [Fintype ι] [Nonempty ι] (b b' : BoxBounds ι) : Prop :=
  ∃ left : Bool, b' = bisectCoord b (longestCoord b) left

theorem longestBisectionStep_def {ι : Type*} [Fintype ι] [Nonempty ι] (b b' : BoxBounds ι) :
    LongestBisectionStep b b' = ∃ left : Bool, b' = bisectCoord b (longestCoord b) left := by rfl

@[simp] theorem longestBisectionStep_iff {ι : Type*} [Fintype ι] [Nonempty ι]
    (b b' : BoxBounds ι) :
    LongestBisectionStep b b' ↔ ∃ left : Bool, b' = bisectCoord b (longestCoord b) left := by rfl

/-- Infinite nested sequence of boxes generated by repeated longest-interval bisection. -/
def LongestBisectionSeq {ι : Type*} [Fintype ι] [Nonempty ι] (b : ℕ → BoxBounds ι) : Prop :=
  ∀ ν : ℕ, LongestBisectionStep (b ν) (b (ν + 1))

theorem longestBisectionSeq_def {ι : Type*} [Fintype ι] [Nonempty ι] (b : ℕ → BoxBounds ι) :
    LongestBisectionSeq b = ∀ ν : ℕ, LongestBisectionStep (b ν) (b (ν + 1)) := by rfl

@[simp] theorem longestBisectionSeq_iff {ι : Type*} [Fintype ι] [Nonempty ι]
    (b : ℕ → BoxBounds ι) :
    LongestBisectionSeq b ↔ ∀ ν : ℕ, LongestBisectionStep (b ν) (b (ν + 1)) := by rfl

theorem LongestBisectionSeq.boxSet_antitone {ι : Type*} [Fintype ι] [Nonempty ι]
    {b : ℕ → BoxBounds ι} (hb : LongestBisectionSeq b) :
    Antitone (fun ν ↦ boxSet (b ν).l (b ν).u) := by
  refine antitone_nat_of_succ_le fun ν ↦ ?_
  obtain ⟨left, hstep⟩ := (longestBisectionSeq_iff b).mp hb ν
  rw [hstep]; exact boxSet_subset_bisect (b ν) (longestCoord (b ν)) left

theorem LongestBisectionSeq.maxBoxWidth_antitone {ι : Type*} [Fintype ι] [Nonempty ι]
    {b : ℕ → BoxBounds ι} (hb : LongestBisectionSeq b) :
    Antitone (fun ν ↦ maxBoxWidth (b ν)) := by
  refine antitone_nat_of_succ_le fun ν ↦ ?_
  obtain ⟨left, hstep⟩ := (longestBisectionSeq_iff b).mp hb ν
  rw [hstep]; exact maxBoxWidth_bisectCoord_le (b ν) (longestCoord (b ν)) left

private def wideCount {ι : Type*} [Fintype ι] (b : BoxBounds ι) (M : ℝ) : ℕ :=
  let _ := Classical.propDecidable
  (Finset.univ.filter fun i : ι ↦ M / 2 < boxWidth b i).card

private theorem wideCount_eq_zero_iff {ι : Type*} [Fintype ι] (b : BoxBounds ι) (M : ℝ) :
    wideCount b M = 0 ↔ ∀ i : ι, boxWidth b i ≤ M / 2 := by
  classical
  simp only [wideCount, Finset.card_eq_zero, Finset.filter_eq_empty_iff, Finset.mem_univ,
    true_implies, not_lt]

private theorem maxBoxWidth_halving_of_longest_step {ι : Type*} [Fintype ι] [Nonempty ι]
    {b : ℕ → BoxBounds ι}
    (hstep : ∀ t : ℕ, ∃ i₀ : ι, ∃ left : Bool,
      boxWidth (b t) i₀ = maxBoxWidth (b t) ∧ b (t + 1) = bisectCoord (b t) i₀ left)
    (ν : ℕ) :
    maxBoxWidth (b (ν + Fintype.card ι)) ≤ (1 / 2 : ℝ) * maxBoxWidth (b ν) := by
  classical
  set M : ℝ := maxBoxWidth (b ν)
  have hanti : Antitone (fun t ↦ maxBoxWidth (b t)) := antitone_nat_of_succ_le fun t ↦ by
    obtain ⟨i₀, left, -, ht⟩ := hstep t; rw [ht]; exact maxBoxWidth_bisectCoord_le (b t) i₀ left
  have hinv : ∀ k : ℕ,
      maxBoxWidth (b (ν + k)) ≤ M / 2 ∨ wideCount (b (ν + k)) M + k ≤ wideCount (b ν) M := by
    intro k; induction k with
    | zero => right; simp
    | succ k ih =>
      rcases ih with hle | hcnt
      · left; exact le_trans (hanti (Nat.le_add_right (ν + k) 1)) hle
      · by_cases hcur : maxBoxWidth (b (ν + k)) ≤ M / 2
        · left; exact le_trans (hanti (Nat.le_add_right (ν + k) 1)) hcur
        · right
          obtain ⟨i₀, left, hi₀, ht⟩ := hstep (ν + k)
          have hssub : Finset.univ.filter (fun i : ι ↦ M / 2 < boxWidth (b (ν + k + 1)) i) ⊂
              Finset.univ.filter (fun i : ι ↦ M / 2 < boxWidth (b (ν + k)) i) := by
            rw [Finset.ssubset_iff_of_subset]
            · refine ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ i₀,
                  hi₀.symm ▸ lt_of_not_ge hcur⟩, ?_⟩
              rw [Finset.mem_filter, not_and, not_lt]; intro _
              have hle_M : maxBoxWidth (b (ν + k)) ≤ M := hanti (Nat.le_add_right ν k)
              rw [ht, boxWidth_bisectCoord_self, hi₀]; linarith
            · intro i hi; rw [Finset.mem_filter] at hi ⊢
              refine ⟨Finset.mem_univ i, lt_of_lt_of_le hi.2 ?_⟩
              rw [ht]; exact boxWidth_bisectCoord_le (b (ν + k)) i₀ left i
          have hcard_lt : wideCount (b (ν + (k + 1))) M < wideCount (b (ν + k)) M := by
            simpa [wideCount, Nat.add_assoc] using Finset.card_lt_card hssub
          omega
  rcases hinv (Fintype.card ι) with hle | hcnt
  · linarith
  · have hcard_le : wideCount (b ν) M ≤ Fintype.card ι := by
      simpa [wideCount] using Finset.card_filter_le (Finset.univ : Finset ι) _
    have hzero : wideCount (b (ν + Fintype.card ι)) M = 0 := by omega
    have hmax_le : maxBoxWidth (b (ν + Fintype.card ι)) ≤ M / 2 :=
      (maxBoxWidth_le_iff _).mpr ((wideCount_eq_zero_iff _ _).mp hzero)
    linarith

/-- After `Fintype.card ι` steps of longest-interval bisection, the maximum coordinate width
is reduced by at least a factor of `1 / 2`. -/
theorem maxBoxWidth_longestBisectionSeq_add_card_le {ι : Type*} [Fintype ι] [Nonempty ι]
    {b : ℕ → BoxBounds ι} (hb : LongestBisectionSeq b) (ν : ℕ) :
    maxBoxWidth (b (ν + Fintype.card ι)) ≤ (1 / 2 : ℝ) * maxBoxWidth (b ν) := by
  refine maxBoxWidth_halving_of_longest_step (fun t ↦ ?_) ν
  obtain ⟨left, ht⟩ := (longestBisectionSeq_iff b).mp hb t
  exact ⟨longestCoord (b t), left, boxWidth_longestCoord (b t), ht⟩

private theorem maxBoxWidth_tendsto_zero_of_longest_step {ι : Type*} [Fintype ι] [Nonempty ι]
    {b : ℕ → BoxBounds ι}
    (hstep : ∀ t : ℕ, ∃ i₀ : ι, ∃ left : Bool,
      boxWidth (b t) i₀ = maxBoxWidth (b t) ∧ b (t + 1) = bisectCoord (b t) i₀ left) :
    Tendsto (fun ν ↦ maxBoxWidth (b ν)) atTop (𝓝 0) := by
  set d : ℕ := Fintype.card ι
  have hanti : Antitone (fun t ↦ maxBoxWidth (b t)) := antitone_nat_of_succ_le fun t ↦ by
    obtain ⟨i₀, left, -, ht⟩ := hstep t; rw [ht]; exact maxBoxWidth_bisectCoord_le (b t) i₀ left
  have hpow : ∀ m : ℕ, maxBoxWidth (b (m * d)) ≤ (1 / 2 : ℝ) ^ m * maxBoxWidth (b 0) := by
    intro m; induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.succ_mul]
      exact (maxBoxWidth_halving_of_longest_step hstep (m * d)).trans
        ((mul_le_mul_of_nonneg_left ih (by norm_num)).trans_eq (by ring))
  have hdiv_tendsto : Tendsto (fun ν : ℕ ↦ ν / d) atTop atTop :=
    tendsto_atTop_atTop.mpr fun N ↦
      ⟨N * d, fun ν hν ↦ (Nat.le_div_iff_mul_le Fintype.card_pos).mpr hν⟩
  have hpow_tendsto :
      Tendsto (fun ν : ℕ ↦ (1 / 2 : ℝ) ^ (ν / d) * maxBoxWidth (b 0)) atTop (𝓝 0) := by
    simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ))
      (by norm_num) (by norm_num)).comp hdiv_tendsto).mul_const (maxBoxWidth (b 0))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hpow_tendsto
    (fun ν ↦ maxBoxWidth_nonneg (b ν))
    fun ν ↦ (hanti (Nat.div_mul_le_self ν d)).trans (hpow (ν / d))

/-- Along any infinite sequence of boxes generated by repeated longest-interval bisection along
any maximizing coordinate, the box diameters converge to zero. -/
theorem longest_bisection_diam_tendsto_zero_of_longest_step
    {ι : Type*} [Fintype ι] [Nonempty ι] {b : ℕ → BoxBounds ι}
    (hstep : ∀ t : ℕ, ∃ i₀ : ι, ∃ left : Bool,
      boxWidth (b t) i₀ = maxBoxWidth (b t) ∧ b (t + 1) = bisectCoord (b t) i₀ left) :
    Tendsto (fun ν ↦ Metric.diam (boxSet (b ν).l (b ν).u)) atTop (𝓝 0) := by
  have hupper : Tendsto (fun ν ↦ Real.sqrt (Fintype.card ι : ℝ) * maxBoxWidth (b ν))
      atTop (𝓝 0) := by
    simpa using (maxBoxWidth_tendsto_zero_of_longest_step hstep).const_mul
      (Real.sqrt (Fintype.card ι : ℝ))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper
    (fun _ ↦ Metric.diam_nonneg) (fun ν ↦ diam_boxSet_le_maxBoxWidth (b ν))

/-- Longest-interval bisection satisfies exhaustive outer branching: the box diameters along
any `LongestBisectionSeq` converge to `0`. -/
theorem longest_bisection_diam_tendsto_zero {ι : Type*} [Fintype ι] [Nonempty ι]
    {b : ℕ → BoxBounds ι} (hb : LongestBisectionSeq b) :
    Tendsto (fun ν ↦ Metric.diam (boxSet (b ν).l (b ν).u)) atTop (𝓝 0) := by
  refine longest_bisection_diam_tendsto_zero_of_longest_step fun t ↦ ?_
  obtain ⟨left, ht⟩ := (longestBisectionSeq_iff b).mp hb t
  exact ⟨longestCoord (b t), left, boxWidth_longestCoord (b t), ht⟩

end BoxBisection

/-! ### 2. Private-Partition Resolution Schedule -/

section PartitionSchedule

/-- Private-variable partition resolution at tree level `ν`:
`M_ν = ⌈M₀ * γ ^ ⌊(ν - 1) / L_M⌋⌉`. -/
def partitionResolution (M₀ : ℕ) (γ : ℝ) (L_M : ℕ) (ν : ℕ) : ℕ :=
  Nat.ceil ((M₀ : ℝ) * γ ^ ((ν - 1) / L_M))

theorem partitionResolution_def (M₀ : ℕ) (γ : ℝ) (L_M : ℕ) :
    partitionResolution M₀ γ L_M = fun ν ↦ Nat.ceil ((M₀ : ℝ) * γ ^ ((ν - 1) / L_M)) := by rfl

@[simp]
theorem partitionResolution_apply (M₀ : ℕ) (γ : ℝ) (L_M ν : ℕ) :
    partitionResolution M₀ γ L_M ν = Nat.ceil ((M₀ : ℝ) * γ ^ ((ν - 1) / L_M)) := by rfl

theorem partitionResolution_one (M₀ : ℕ) (γ : ℝ) (L_M : ℕ) :
    partitionResolution M₀ γ L_M 1 = M₀ := by simp

theorem le_partitionResolution_cast (M₀ : ℕ) (γ : ℝ) (L_M ν : ℕ) :
    (M₀ : ℝ) * γ ^ ((ν - 1) / L_M) ≤ (partitionResolution M₀ γ L_M ν : ℝ) := by
  rw [partitionResolution_apply]; exact Nat.le_ceil _

/-- If `1 ≤ M₀` and `1 < γ`, then `1 ≤ M_ν` at every level `ν`. -/
theorem partitionResolution_pos {M₀ L_M : ℕ} {γ : ℝ}
    (hM₀ : 1 ≤ M₀) (hγ : 1 < γ) (ν : ℕ) :
    1 ≤ partitionResolution M₀ γ L_M ν := by
  rw [partitionResolution_apply, Nat.one_le_ceil_iff]
  have hM₀_real : (0 : ℝ) < (M₀ : ℝ) := by exact_mod_cast (lt_of_lt_of_le zero_lt_one hM₀)
  exact lt_of_lt_of_le hM₀_real
    (le_mul_of_one_le_right (le_of_lt hM₀_real) (one_le_pow₀ (le_of_lt hγ)))

theorem partitionResolution_mono {M₀ L_M : ℕ} {γ : ℝ} (hγ : 1 ≤ γ) :
    Monotone (partitionResolution M₀ γ L_M) := by
  intro ν₁ ν₂ hν; rw [partitionResolution_apply, partitionResolution_apply]
  refine Nat.ceil_mono (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
  exact pow_le_pow_right₀ hγ (Nat.div_le_div_right (Nat.sub_le_sub_right hν 1))

/-- For `1 ≤ M₀`, `1 < γ`, and `1 ≤ L_M`, the private-partition resolution `M_ν` diverges to
infinity as `ν → ∞`. -/
theorem tendsto_partitionResolution_atTop {M₀ L_M : ℕ} {γ : ℝ}
    (hM₀ : 1 ≤ M₀) (hγ : 1 < γ) (hLM : 1 ≤ L_M) :
    Tendsto (partitionResolution M₀ γ L_M) atTop atTop := by
  have hM₀_pos : (0 : ℝ) < (M₀ : ℝ) := by exact_mod_cast (lt_of_lt_of_le zero_lt_one hM₀)
  have hdiv : Tendsto (fun ν : ℕ ↦ (ν - 1) / L_M) atTop atTop :=
    tendsto_atTop_atTop.mpr fun N ↦ ⟨N * L_M + 1, fun ν hν ↦
      (Nat.le_div_iff_mul_le (lt_of_lt_of_le zero_lt_one hLM)).mpr (by omega)⟩
  have hpow : Tendsto (fun ν : ℕ ↦ (M₀ : ℝ) * γ ^ ((ν - 1) / L_M)) atTop atTop :=
    ((tendsto_pow_atTop_atTop_of_one_lt hγ).comp hdiv).const_mul_atTop hM₀_pos
  rw [tendsto_atTop_atTop] at hpow ⊢
  intro N; obtain ⟨ν₀, hν₀⟩ := hpow (N : ℝ)
  exact ⟨ν₀, fun ν hν ↦ by
    exact_mod_cast (hν₀ ν hν).trans (le_partitionResolution_cast M₀ γ L_M ν)⟩

end PartitionSchedule

/-! ### 3. Uniform Component Partitioning and Local Domain Refinement -/

section UniformPartition

/-- Lower and upper bounds `(l', u')` of the `r`-th uniform subbox obtained by dividing each
coordinate interval `[l i, u i]` into `M` equal parts. -/
def uniformSubbox {ι : Type*} (l u : ι → ℝ) (M : ℕ) (r : ι → Fin M) : (ι → ℝ) × (ι → ℝ) :=
  (fun i ↦ l i + (r i : ℝ) * ((u i - l i) / M),
   fun i ↦ l i + ((r i : ℝ) + 1) * ((u i - l i) / M))

theorem uniformSubbox_def {ι : Type*} (l u : ι → ℝ) (M : ℕ) (r : ι → Fin M) :
    uniformSubbox l u M r =
      (fun i ↦ l i + (r i : ℝ) * ((u i - l i) / M),
       fun i ↦ l i + ((r i : ℝ) + 1) * ((u i - l i) / M)) := by rfl

@[simp] theorem uniformSubbox_fst_apply {ι : Type*} (l u : ι → ℝ) (M : ℕ) (r : ι → Fin M)
    (i : ι) : (uniformSubbox l u M r).1 i = l i + (r i : ℝ) * ((u i - l i) / M) := by rfl

@[simp] theorem uniformSubbox_snd_apply {ι : Type*} (l u : ι → ℝ) (M : ℕ) (r : ι → Fin M)
    (i : ι) : (uniformSubbox l u M r).2 i = l i + ((r i : ℝ) + 1) * ((u i - l i) / M) := by rfl

theorem uniformSubbox_le {ι : Type*} (l u : ι → ℝ) (hlu : ∀ i : ι, l i ≤ u i)
    {M : ℕ} (r : ι → Fin M) (i : ι) :
    (uniformSubbox l u M r).1 i ≤ (uniformSubbox l u M r).2 i := by
  simp only [uniformSubbox_fst_apply, uniformSubbox_snd_apply]
  have hstep : 0 ≤ (u i - l i) / M := div_nonneg (sub_nonneg.mpr (hlu i)) (Nat.cast_nonneg M)
  linarith

theorem uniformSubbox_nonempty {ι : Type*} (l u : ι → ℝ) (hlu : ∀ i : ι, l i ≤ u i)
    {M : ℕ} (r : ι → Fin M) :
    (boxSet (uniformSubbox l u M r).1 (uniformSubbox l u M r).2).Nonempty :=
  (boxSet_nonempty_iff _ _).mpr (uniformSubbox_le l u hlu r)

theorem uniformSubbox_subset {ι : Type*} (l u : ι → ℝ) (hlu : ∀ i : ι, l i ≤ u i)
    {M : ℕ} (hM : 1 ≤ M) (r : ι → Fin M) :
    boxSet (uniformSubbox l u M r).1 (uniformSubbox l u M r).2 ⊆ boxSet l u := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (lt_of_lt_of_le zero_lt_one hM)
  intro x hx; rw [mem_boxSet] at hx ⊢; intro i; have hxi := hx i
  simp only [uniformSubbox_fst_apply, uniformSubbox_snd_apply, mem_Icc] at hxi ⊢
  have hstep : 0 ≤ (u i - l i) / M := div_nonneg (sub_nonneg.mpr (hlu i)) (le_of_lt hM_pos)
  have hlow : l i ≤ l i + (r i : ℝ) * ((u i - l i) / M) :=
    le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) hstep)
  have hhigh : l i + ((r i : ℝ) + 1) * ((u i - l i) / M) ≤ u i := by
    have hmul := mul_le_mul_of_nonneg_right (by exact_mod_cast (r i).isLt :
      (r i : ℝ) + 1 ≤ (M : ℝ)) hstep
    rw [mul_div_cancel₀ _ (ne_of_gt hM_pos)] at hmul; linarith
  exact ⟨hlow.trans hxi.1, hxi.2.trans hhigh⟩

/-- Uniform coordinate subdivision partitions `boxSet l u` as the finite union of `M ^ |ι|`
uniform subboxes. -/
theorem iUnion_uniformSubbox_eq {ι : Type*} (l u : ι → ℝ) {M : ℕ} (hM : 1 ≤ M)
    (hlu : ∀ i : ι, l i ≤ u i) :
    (⋃ r : ι → Fin M, boxSet (uniformSubbox l u M r).1 (uniformSubbox l u M r).2) =
      boxSet l u := by
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one hM
  have hM_real : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM_pos
  apply Subset.antisymm (iUnion_subset fun r ↦ uniformSubbox_subset l u hlu hM r)
  intro x hx; rw [mem_boxSet] at hx
  have hex : ∀ i : ι, ∃ k : Fin M, x i ∈ Icc (l i + (k : ℝ) * ((u i - l i) / M))
      (l i + ((k : ℝ) + 1) * ((u i - l i) / M)) := by
    intro i; rcases eq_or_lt_of_le (hlu i) with heq | hlt
    · refine ⟨⟨0, hM_pos⟩, ?_⟩
      have hxi : x i = l i := le_antisymm (by linarith [(hx i).2]) (hx i).1; simp [hxi, heq]
    · set δ : ℝ := (u i - l i) / M
      have hδ : 0 < δ := div_pos (sub_pos.mpr hlt) hM_real
      set t : ℝ := (x i - l i) / δ
      have ht_nonneg : 0 ≤ t := div_nonneg (sub_nonneg.mpr (hx i).1) (le_of_lt hδ)
      have hMδ : (M : ℝ) * δ = u i - l i := mul_div_cancel₀ _ (ne_of_gt hM_real)
      have ht_le : t ≤ (M : ℝ) := by rw [div_le_iff₀ hδ]; linarith [(hx i).2]
      rcases eq_or_lt_of_le ht_le with htop | ht_lt
      · refine ⟨⟨M - 1, Nat.sub_lt hM_pos zero_lt_one⟩, ?_⟩
        have hcast : ((M - 1 : ℕ) : ℝ) = (M : ℝ) - 1 := by simp [Nat.cast_sub hM]
        have htx : x i - l i = (M : ℝ) * δ := by
          calc x i - l i = t * δ := (div_mul_cancel₀ _ (ne_of_gt hδ)).symm
            _ = (M : ℝ) * δ := by rw [htop]
        have h1 := mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le M 1 :
          ((M - 1 : ℕ) : ℝ) ≤ M) (le_of_lt hδ)
        have h2 : l i + (((M - 1 : ℕ) : ℝ) + 1) * δ = u i := by rw [hcast]; linarith
        simp only [mem_Icc]; exact ⟨by linarith, by linarith⟩
      · set n : ℕ := Nat.floor t
        refine ⟨⟨n, (Nat.floor_lt ht_nonneg).mpr (by exact_mod_cast ht_lt)⟩, ?_⟩
        have h1 := mul_le_mul_of_nonneg_right (Nat.floor_le ht_nonneg) (le_of_lt hδ)
        have h2 := mul_le_mul_of_nonneg_right (le_of_lt (Nat.lt_floor_add_one t)) (le_of_lt hδ)
        have htx : t * δ = x i - l i := div_mul_cancel₀ _ (ne_of_gt hδ)
        simp only [mem_Icc]; exact ⟨by linarith, by linarith⟩
  choose r hr using hex; exact mem_iUnion.mpr ⟨r, mem_boxSet.mpr hr⟩

/-- Diameter bound for a uniform subbox: dividing each coordinate into `M` parts shrinks the
Euclidean diameter bound by `1 / M`. -/
theorem diam_uniformSubbox_le {ι : Type*} [Fintype ι] (l u : ι → ℝ) (M : ℕ) (r : ι → Fin M) :
    Metric.diam (boxSet (uniformSubbox l u M r).1 (uniformSubbox l u M r).2) ≤
      Real.sqrt (∑ i : ι, (u i - l i) ^ 2) / M := by
  refine diam_boxSet_le.trans_eq ?_
  have hsum : ∑ i : ι, ((uniformSubbox l u M r).2 i - (uniformSubbox l u M r).1 i) ^ 2 =
      (∑ i : ι, (u i - l i) ^ 2) / (M : ℝ) ^ 2 := by
    calc ∑ i : ι, ((uniformSubbox l u M r).2 i - (uniformSubbox l u M r).1 i) ^ 2
        = ∑ i : ι, ((u i - l i) / (M : ℝ)) ^ 2 := Finset.sum_congr rfl fun i _ ↦ by
            simp only [uniformSubbox_fst_apply, uniformSubbox_snd_apply]; ring_nf
      _ = ∑ i : ι, (u i - l i) ^ 2 / (M : ℝ) ^ 2 := Finset.sum_congr rfl fun _ _ ↦ div_pow _ _ 2
      _ = (∑ i : ι, (u i - l i) ^ 2) / (M : ℝ) ^ 2 := (Finset.sum_div _ _ _).symm
  rw [hsum, Real.sqrt_div (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
    Real.sqrt_sq (Nat.cast_nonneg M)]

theorem diam_boxProd_le_sqrt {ι κ : Type*} [Fintype ι] [Fintype κ]
    {A : Set (EuclideanSpace ℝ ι)} {B : Set (EuclideanSpace ℝ κ)}
    (hA : Bornology.IsBounded A) (hB : Bornology.IsBounded B) :
    Metric.diam (boxProd A B) ≤ Real.sqrt (Metric.diam A ^ 2 + Metric.diam B ^ 2) := by
  refine Metric.diam_le_of_forall_dist_le (Real.sqrt_nonneg _) fun z₁ hz₁ z₂ hz₂ ↦ ?_
  rw [mem_boxProd] at hz₁ hz₂
  have hsq : dist z₁ z₂ ^ 2 ≤ Metric.diam A ^ 2 + Metric.diam B ^ 2 := by
    have hpair := dist_sq_pairSum (fstSum z₁) (fstSum z₂) (sndSum z₁) (sndSum z₂)
    rw [pairSum_fst_snd, pairSum_fst_snd] at hpair; rw [hpair]
    exact add_le_add (pow_le_pow_left₀ dist_nonneg (Metric.dist_le_diam_of_mem hA hz₁.1 hz₂.1) 2)
      (pow_le_pow_left₀ dist_nonneg (Metric.dist_le_diam_of_mem hB hz₁.2 hz₂.2) 2)
  exact (Real.sqrt_sq dist_nonneg).symm.trans_le (Real.sqrt_le_sqrt hsq)

theorem diam_boxProd_le_add {ι κ : Type*} [Fintype ι] [Fintype κ]
    {A : Set (EuclideanSpace ℝ ι)} {B : Set (EuclideanSpace ℝ κ)}
    (hA : Bornology.IsBounded A) (hB : Bornology.IsBounded B) :
    Metric.diam (boxProd A B) ≤ Metric.diam A + Metric.diam B := by
  have hsum : Metric.diam A ^ 2 + Metric.diam B ^ 2 ≤ (Metric.diam A + Metric.diam B) ^ 2 := by
    nlinarith [Metric.diam_nonneg (s := A), Metric.diam_nonneg (s := B)]
  exact (diam_boxProd_le_sqrt hA hB).trans ((Real.sqrt_le_sqrt hsum).trans_eq
    (Real.sqrt_sq (add_nonneg Metric.diam_nonneg Metric.diam_nonneg)))

theorem PartiallySeparableObj.isBounded_blockCouplingBox {ds K : ℕ}
    (P : PartiallySeparableObj ds K) (k : Fin K) (ls us : Fin ds → ℝ) :
    Bornology.IsBounded (P.blockCouplingBox k ls us) := by
  rw [PartiallySeparableObj.blockCouplingBox_def]
  exact isBounded_boxSet (fun l ↦ ls (P.couplingIdx k l)) _

theorem PartiallySeparableObj.diam_blockCouplingBox_le {ds K : ℕ}
    (P : PartiallySeparableObj ds K) (k : Fin K) {ls us : Fin ds → ℝ}
    (hlu : ∀ i : Fin ds, ls i ≤ us i) :
    Metric.diam (P.blockCouplingBox k ls us) ≤ Metric.diam (boxSet ls us) := by
  classical
  refine Metric.diam_le_of_forall_dist_le Metric.diam_nonneg fun s₁ hs₁ s₂ hs₂ ↦ ?_
  let extend : EuclideanSpace ℝ (Fin (P.dsk k)) → EuclideanSpace ℝ (Fin ds) := fun sk ↦
    WithLp.toLp 2 fun m : Fin ds ↦
      if h : ∃ l : Fin (P.dsk k), P.couplingIdx k l = m then sk h.choose else ls m
  have hext_mem : ∀ sk ∈ P.blockCouplingBox k ls us, extend sk ∈ boxSet ls us := by
    intro sk hsk; rw [PartiallySeparableObj.mem_blockCouplingBox] at hsk; rw [mem_boxSet]; intro m
    dsimp [extend]; split_ifs with h
    · simpa [h.choose_spec] using hsk h.choose
    · exact ⟨le_rfl, hlu m⟩
  have hdist : dist s₁ s₂ = dist (extend s₁) (extend s₂) := by
    rw [dist_eq_norm, dist_eq_norm, EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]; congr 1
    simp only [PiLp.sub_apply]
    have hsum_eq : ∑ m : Fin ds, ‖extend s₁ m - extend s₂ m‖ ^ 2 =
        ∑ m ∈ Finset.univ.image (P.couplingIdx k), ‖extend s₁ m - extend s₂ m‖ ^ 2 := by
      refine (Finset.sum_subset (Finset.subset_univ _) fun m _ hm ↦ ?_).symm
      have hno : ¬ ∃ l : Fin (P.dsk k), P.couplingIdx k l = m := by
        rintro ⟨l, rfl⟩; exact hm (Finset.mem_image_of_mem _ (Finset.mem_univ l))
      dsimp [extend]; simp [hno]
    rw [hsum_eq, Finset.sum_image (fun a _ b _ hab ↦ (P.couplingIdx k).injective hab)]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    have hex : ∃ l' : Fin (P.dsk k), P.couplingIdx k l' = P.couplingIdx k l := ⟨l, rfl⟩
    have hl_eq : hex.choose = l := (P.couplingIdx k).injective hex.choose_spec
    dsimp [extend]; simp only [dite_eq_left_of_eq_true (eq_true hex), hl_eq]
  rw [hdist]
  exact Metric.dist_le_diam_of_mem (isBounded_boxSet ls us) (hext_mem s₁ hs₁) (hext_mem s₂ hs₂)

private def maxBlockGrid {K : ℕ} (dk : Fin K → ℕ) (M : ℕ)
    (f : (k : Fin K) → (Fin (dk k) → Fin M) → ℝ) : ℝ :=
  if hK : (Finset.univ : Finset (Fin K)).Nonempty then
    if hM : 0 < M then Finset.sup' Finset.univ hK fun k ↦
      Finset.sup' (Finset.univ : Finset (Fin (dk k) → Fin M))
        ⟨fun _ ↦ ⟨0, hM⟩, Finset.mem_univ _⟩ (f k) else 0 else 0

private theorem maxBlockGrid_nonneg {K : ℕ} (dk : Fin K → ℕ) (M : ℕ)
    (f : (k : Fin K) → (Fin (dk k) → Fin M) → ℝ) (hf : ∀ k r, 0 ≤ f k r) :
    0 ≤ maxBlockGrid dk M f := by
  dsimp [maxBlockGrid]; split_ifs with hK hM
  · obtain ⟨k, hk⟩ := hK
    exact le_trans (hf k _) (Finset.le_sup'_of_le _ hk
      (Finset.le_sup' (f k) (Finset.mem_univ (fun _ ↦ ⟨0, hM⟩))))
  all_goals exact le_rfl

private theorem le_maxBlockGrid {K : ℕ} (dk : Fin K → ℕ) {M : ℕ} (hM : 0 < M)
    (f : (k : Fin K) → (Fin (dk k) → Fin M) → ℝ) (k : Fin K) (r : Fin (dk k) → Fin M) :
    f k r ≤ maxBlockGrid dk M f := by
  dsimp [maxBlockGrid]; split_ifs with hK
  · exact Finset.le_sup'_of_le _ (Finset.mem_univ k) (Finset.le_sup' (f k) (Finset.mem_univ r))
  · exact absurd ⟨k, Finset.mem_univ k⟩ hK

private theorem maxBlockGrid_le {K : ℕ} (dk : Fin K → ℕ) (M : ℕ)
    (f : (k : Fin K) → (Fin (dk k) → Fin M) → ℝ) {B : ℝ} (hB : 0 ≤ B)
    (hf : 0 < M → ∀ k r, f k r ≤ B) : maxBlockGrid dk M f ≤ B := by
  dsimp [maxBlockGrid]; split_ifs with hK hM
  · exact Finset.sup'_le hK _ fun k _ ↦ Finset.sup'_le _ _ fun r _ ↦ hf hM k r
  all_goals exact hB

/-- Uniform upper bound `(max_k diam_bound(X_k)) / M` on the diameters of all private
partitions `X_{k, r}` at resolution `M`. -/
def privateSubboxDiamBound {ds K : ℕ} (P : PartiallySeparableObj ds K)
    (lx ux : (k : Fin K) → Fin (P.dk k) → ℝ) (M : ℕ) : ℝ :=
  (if hK : (Finset.univ : Finset (Fin K)).Nonempty then
    Finset.sup' Finset.univ hK fun k ↦ Real.sqrt (∑ j : Fin (P.dk k), (ux k j - lx k j) ^ 2)
  else 0) / M

theorem privateSubboxDiamBound_def {ds K : ℕ} (P : PartiallySeparableObj ds K)
    (lx ux : (k : Fin K) → Fin (P.dk k) → ℝ) (M : ℕ) :
    privateSubboxDiamBound P lx ux M =
      (if hK : (Finset.univ : Finset (Fin K)).Nonempty then
        Finset.sup' Finset.univ hK fun k ↦ Real.sqrt (∑ j : Fin (P.dk k), (ux k j - lx k j) ^ 2)
      else 0) / M := by rfl

theorem privateSubboxDiamBound_nonneg {ds K : ℕ} (P : PartiallySeparableObj ds K)
    (lx ux : (k : Fin K) → Fin (P.dk k) → ℝ) (M : ℕ) :
    0 ≤ privateSubboxDiamBound P lx ux M := by
  rw [privateSubboxDiamBound_def]; refine div_nonneg ?_ (Nat.cast_nonneg M); split_ifs with hK
  · obtain ⟨k, hk⟩ := hK
    exact le_trans (Real.sqrt_nonneg _) (Finset.le_sup'
      (fun k : Fin K ↦ Real.sqrt (∑ j : Fin (P.dk k), (ux k j - lx k j) ^ 2)) hk)
  · exact le_rfl

/-- Maximum diameter `max_{k, r} diam(X_{k, r})` across all private block partitions at
resolution `M`. -/
def maxPrivateSubboxDiam {ds K : ℕ} (P : PartiallySeparableObj ds K)
    (lx ux : (k : Fin K) → Fin (P.dk k) → ℝ) (M : ℕ) : ℝ :=
  maxBlockGrid P.dk M fun k r ↦
    Metric.diam (boxSet (uniformSubbox (lx k) (ux k) M r).1 (uniformSubbox (lx k) (ux k) M r).2)

theorem maxPrivateSubboxDiam_def {ds K : ℕ} (P : PartiallySeparableObj ds K)
    (lx ux : (k : Fin K) → Fin (P.dk k) → ℝ) (M : ℕ) :
    maxPrivateSubboxDiam P lx ux M =
      if hK : (Finset.univ : Finset (Fin K)).Nonempty then
        if hM : 0 < M then
          Finset.sup' Finset.univ hK fun k ↦
            Finset.sup' (Finset.univ : Finset (Fin (P.dk k) → Fin M))
              ⟨fun _ ↦ ⟨0, hM⟩, Finset.mem_univ _⟩ fun r ↦ Metric.diam
                (boxSet (uniformSubbox (lx k) (ux k) M r).1 (uniformSubbox (lx k) (ux k) M r).2)
        else 0
      else 0 := by rfl

theorem maxPrivateSubboxDiam_nonneg {ds K : ℕ} (P : PartiallySeparableObj ds K)
    (lx ux : (k : Fin K) → Fin (P.dk k) → ℝ) (M : ℕ) :
    0 ≤ maxPrivateSubboxDiam P lx ux M :=
  maxBlockGrid_nonneg P.dk M _ fun _ _ ↦ Metric.diam_nonneg

theorem diam_privateSubbox_le_maxPrivateSubboxDiam {ds K : ℕ} (P : PartiallySeparableObj ds K)
    (lx ux : (k : Fin K) → Fin (P.dk k) → ℝ) {M : ℕ} (hM : 0 < M)
    (k : Fin K) (r : Fin (P.dk k) → Fin M) :
    Metric.diam (boxSet (uniformSubbox (lx k) (ux k) M r).1 (uniformSubbox (lx k) (ux k) M r).2)
      ≤ maxPrivateSubboxDiam P lx ux M :=
  le_maxBlockGrid P.dk hM (fun k r ↦ Metric.diam
    (boxSet (uniformSubbox (lx k) (ux k) M r).1 (uniformSubbox (lx k) (ux k) M r).2)) k r

theorem maxPrivateSubboxDiam_le_bound {ds K : ℕ} (P : PartiallySeparableObj ds K)
    (lx ux : (k : Fin K) → Fin (P.dk k) → ℝ) (M : ℕ) :
    maxPrivateSubboxDiam P lx ux M ≤ privateSubboxDiamBound P lx ux M := by
  refine maxBlockGrid_le P.dk M _ (privateSubboxDiamBound_nonneg P lx ux M) fun _ k r ↦ ?_
  refine (diam_uniformSubbox_le (lx k) (ux k) M r).trans ?_
  rw [privateSubboxDiamBound_def]; refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg M)
  split_ifs with hK
  · exact Finset.le_sup' (fun k : Fin K ↦
      Real.sqrt (∑ j : Fin (P.dk k), (ux k j - lx k j) ^ 2)) (Finset.mem_univ k)
  · exact absurd ⟨k, Finset.mem_univ k⟩ hK

/-- Maximum diameter `max_{k, r} diam(Z_{k, r})` of all local block-partition domains
`Z_{k, r} = S_k × X_{k, r}` at coupling bounds `(ls, us)` and private resolution `M`. -/
def maxLocalDomainDiam {ds K : ℕ} (P : PartiallySeparableObj ds K)
    (ls us : Fin ds → ℝ) (lx ux : (k : Fin K) → Fin (P.dk k) → ℝ) (M : ℕ) : ℝ :=
  maxBlockGrid P.dk M fun k r ↦
    Metric.diam (boxProd (P.blockCouplingBox k ls us)
      (boxSet (uniformSubbox (lx k) (ux k) M r).1 (uniformSubbox (lx k) (ux k) M r).2))

theorem maxLocalDomainDiam_def {ds K : ℕ} (P : PartiallySeparableObj ds K)
    (ls us : Fin ds → ℝ) (lx ux : (k : Fin K) → Fin (P.dk k) → ℝ) (M : ℕ) :
    maxLocalDomainDiam P ls us lx ux M =
      if hK : (Finset.univ : Finset (Fin K)).Nonempty then
        if hM : 0 < M then
          Finset.sup' Finset.univ hK fun k ↦
            Finset.sup' (Finset.univ : Finset (Fin (P.dk k) → Fin M))
              ⟨fun _ ↦ ⟨0, hM⟩, Finset.mem_univ _⟩ fun r ↦ Metric.diam (boxProd
                (P.blockCouplingBox k ls us) (boxSet (uniformSubbox (lx k) (ux k) M r).1
                  (uniformSubbox (lx k) (ux k) M r).2))
        else 0
      else 0 := by rfl

theorem maxLocalDomainDiam_nonneg {ds K : ℕ} (P : PartiallySeparableObj ds K)
    (ls us : Fin ds → ℝ) (lx ux : (k : Fin K) → Fin (P.dk k) → ℝ) (M : ℕ) :
    0 ≤ maxLocalDomainDiam P ls us lx ux M :=
  maxBlockGrid_nonneg P.dk M _ fun _ _ ↦ Metric.diam_nonneg

theorem diam_localDomain_le_maxLocalDomainDiam {ds K : ℕ} (P : PartiallySeparableObj ds K)
    (ls us : Fin ds → ℝ) (lx ux : (k : Fin K) → Fin (P.dk k) → ℝ) {M : ℕ} (hM : 0 < M)
    (k : Fin K) (r : Fin (P.dk k) → Fin M) :
    Metric.diam (boxProd (P.blockCouplingBox k ls us)
      (boxSet (uniformSubbox (lx k) (ux k) M r).1 (uniformSubbox (lx k) (ux k) M r).2)) ≤
      maxLocalDomainDiam P ls us lx ux M :=
  le_maxBlockGrid P.dk hM (fun k r ↦ Metric.diam (boxProd (P.blockCouplingBox k ls us)
    (boxSet (uniformSubbox (lx k) (ux k) M r).1 (uniformSubbox (lx k) (ux k) M r).2))) k r

theorem maxLocalDomainDiam_le_add {ds K : ℕ} (P : PartiallySeparableObj ds K)
    {ls us : Fin ds → ℝ} (hlu : ∀ i : Fin ds, ls i ≤ us i)
    (lx ux : (k : Fin K) → Fin (P.dk k) → ℝ) (M : ℕ) :
    maxLocalDomainDiam P ls us lx ux M ≤
      Metric.diam (boxSet ls us) + maxPrivateSubboxDiam P lx ux M := by
  refine maxBlockGrid_le P.dk M _
    (add_nonneg Metric.diam_nonneg (maxPrivateSubboxDiam_nonneg P lx ux M)) fun hM k r ↦ ?_
  have hprod := diam_boxProd_le_add (P.isBounded_blockCouplingBox k ls us)
    (isBounded_boxSet (uniformSubbox (lx k) (ux k) M r).1 (uniformSubbox (lx k) (ux k) M r).2)
  exact hprod.trans (add_le_add (P.diam_blockCouplingBox_le k hlu)
    (diam_privateSubbox_le_maxPrivateSubboxDiam P lx ux hM k r))

/-- Private-partition diameter decay: along any sequence of tree levels `ν_t → ∞`, the maximum
private-partition diameter `max_{k, r} diam(X_{k, r}^{(ν_t)})` converges to `0`. -/
theorem private_diameter_decay {ds K : ℕ} (P : PartiallySeparableObj ds K)
    (lx ux : (k : Fin K) → Fin (P.dk k) → ℝ)
    {M₀ L_M : ℕ} {γ : ℝ} (hM₀ : 1 ≤ M₀) (hγ : 1 < γ) (hLM : 1 ≤ L_M)
    {ν : ℕ → ℕ} (hν : Tendsto ν atTop atTop) :
    Tendsto (fun t ↦ maxPrivateSubboxDiam P lx ux (partitionResolution M₀ γ L_M (ν t)))
      atTop (𝓝 0) := by
  have hM : Tendsto (fun t ↦ (partitionResolution M₀ γ L_M (ν t) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp ((tendsto_partitionResolution_atTop hM₀ hγ hLM).comp hν)
  have hbound : Tendsto (fun t ↦ privateSubboxDiamBound P lx ux
      (partitionResolution M₀ γ L_M (ν t))) atTop (𝓝 0) := by
    simpa [privateSubboxDiamBound_def] using tendsto_const_nhds.div_atTop hM
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hbound
    (fun _ ↦ maxPrivateSubboxDiam_nonneg P lx ux _)
    (fun _ ↦ maxPrivateSubboxDiam_le_bound P lx ux _)

/-- Local block-partition domain diameter decay: under exhaustive outer branching
(`diam(S^{(q_t)}) → 0`) and the private-partition refinement schedule `M_{ν_t}` with `ν_t → ∞`,
the maximum local block-partition diameter `max_{k, r} diam(Z_{k, r}^{(q_t)})` converges to
`0`. -/
theorem local_domain_diameter_decay {ds K : ℕ} (P : PartiallySeparableObj ds K)
    {ls us : ℕ → Fin ds → ℝ} (hlu : ∀ t : ℕ, ∀ i : Fin ds, ls t i ≤ us t i)
    (lx ux : (k : Fin K) → Fin (P.dk k) → ℝ)
    {M₀ L_M : ℕ} {γ : ℝ} (hM₀ : 1 ≤ M₀) (hγ : 1 < γ) (hLM : 1 ≤ L_M)
    {ν : ℕ → ℕ} (hν : Tendsto ν atTop atTop)
    (hS : Tendsto (fun t ↦ Metric.diam (boxSet (ls t) (us t))) atTop (𝓝 0)) :
    Tendsto (fun t ↦ maxLocalDomainDiam P (ls t) (us t) lx ux
      (partitionResolution M₀ γ L_M (ν t))) atTop (𝓝 0) := by
  have hsum : Tendsto (fun t ↦ Metric.diam (boxSet (ls t) (us t)) +
      maxPrivateSubboxDiam P lx ux (partitionResolution M₀ γ L_M (ν t))) atTop (𝓝 0) := by
    simpa using hS.add (private_diameter_decay P lx ux hM₀ hγ hLM hν)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
    (fun _ ↦ maxLocalDomainDiam_nonneg P _ _ lx ux _)
    (fun t ↦ maxLocalDomainDiam_le_add P (hlu t) lx ux _)

/-- Combined consequence of longest-interval bisection and private-partition refinement: along
any sequence of outer nodes `q_t → ∞` of a `LongestBisectionSeq` with levels `ν_t → ∞`, the
maximum local domain diameter converges to `0`. -/
theorem local_domain_diameter_decay_of_longestBisection {ds K : ℕ} [NeZero ds]
    (P : PartiallySeparableObj ds K) {S : ℕ → BoxBounds (Fin ds)}
    (hS_seq : LongestBisectionSeq S) (lx ux : (k : Fin K) → Fin (P.dk k) → ℝ)
    {M₀ L_M : ℕ} {γ : ℝ} (hM₀ : 1 ≤ M₀) (hγ : 1 < γ) (hLM : 1 ≤ L_M)
    {q ν : ℕ → ℕ} (hq : Tendsto q atTop atTop) (hν : Tendsto ν atTop atTop) :
    Tendsto (fun t ↦ maxLocalDomainDiam P (S (q t)).l (S (q t)).u lx ux
      (partitionResolution M₀ γ L_M (ν t))) atTop (𝓝 0) :=
  local_domain_diameter_decay P (fun t ↦ (S (q t)).hlu) lx ux hM₀ hγ hLM hν
    ((longest_bisection_diam_tendsto_zero hS_seq).comp hq)

end UniformPartition

end Papers.arxiv_2610_20539

end
