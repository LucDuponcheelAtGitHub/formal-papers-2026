module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Jannis Halbey, Daniel Deza, Max Zimmer,
Christophe Roux, Bartolomeo Stellato, and Sebastian Pokutta, "Lower Bounds for Frank-Wolfe on
Strongly Convex Sets", arXiv:2602.04378 (v1), https://arxiv.org/abs/2602.04378. Original paper
copyright (c) 2026 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md.
-/

public import Mathlib.Analysis.Real.Sqrt

import Mathlib.Tactic.Positivity

/-!
# Phase-Space Forward Dynamics for Frank-Wolfe on Euclidean Balls

We formalize the forward planar `(r, s)` residual--contraction phase-space dynamical system
underlying the lower-bound construction for Frank-Wolfe with exact line search on Euclidean balls:

- **Forward dynamics (`forwardUpperBound`, `forwardDomain`, `forwardMap`)**: the phase-space
  domain `M ⊆ ℝ × ℝ` bounded above by the piecewise curve `s̄(r)` (`1 / (1 + r)` on `(0, 1]` and
  `√((2 - r) / 4)` on `(1, 2]`), the nonlinear update map `F(r, s) = (r s, s₊)`, positivity of its
  denominator (`d(s) ≥ r² / (1 + r)² > 0`) and non-negativity of its numerator on `M`, the sharp
  self-map characterization `F(r, s) ∈ M ↔ 0 < s` for `(r, s) ∈ M`, and the boundary counterexample
  at `(1, 0) ∈ M` where `F(1, 0) = (0, 1 / √2) ∉ M`.
- **Jump regime and monotonicity threshold (`monotonicityThresholdInv`)**: the jump-regime bounds
  `1 / (1 + r)² < s` and `s₊ < s` whenever `s₊ < 1 / 2` (and `r < √2 - 1`), the cubic-in-`s`
  characterization of fixed contraction factors `s₊ = s` on `M`, and the explicit inverse threshold
  curve `r₁(s)` parameterizing `s₊ = s` across `s ∈ [1 / 2, 1)`.

## Main declarations

- **Forward domain and map**: `Papers.arxiv_2602_04378.forwardUpperBound`,
  `Papers.arxiv_2602_04378.forwardUpperBound_def`,
  `Papers.arxiv_2602_04378.forwardUpperBound_of_le_one`,
  `Papers.arxiv_2602_04378.forwardUpperBound_of_gt_one`,
  `Papers.arxiv_2602_04378.forwardDomain`, `Papers.arxiv_2602_04378.forwardDomain_def`,
  `Papers.arxiv_2602_04378.mem_forwardDomain_iff`,
  `Papers.arxiv_2602_04378.mem_forwardDomain_iff_forwardUpperBound`,
  `Papers.arxiv_2602_04378.forwardMap`, `Papers.arxiv_2602_04378.forwardMap_def`,
  `Papers.arxiv_2602_04378.forwardMap_fst`, `Papers.arxiv_2602_04378.forwardMap_snd`,
  `Papers.arxiv_2602_04378.fst_pos_of_mem_forwardDomain`,
  `Papers.arxiv_2602_04378.fst_le_two_of_mem_forwardDomain`,
  `Papers.arxiv_2602_04378.snd_nonneg_of_mem_forwardDomain`,
  `Papers.arxiv_2602_04378.snd_le_inv_add_one_of_mem_forwardDomain`,
  `Papers.arxiv_2602_04378.snd_lt_one_of_mem_forwardDomain`.
- **Well-definedness and range of `F`**: `Papers.arxiv_2602_04378.forwardMap_denom_ge`,
  `Papers.arxiv_2602_04378.forwardMap_denom_pos`,
  `Papers.arxiv_2602_04378.forwardMap_num_nonneg`,
  `Papers.arxiv_2602_04378.forwardMap_snd_sq`,
  `Papers.arxiv_2602_04378.forwardMap_fst_le_one`, `Papers.arxiv_2602_04378.forwardMap_snd_le`,
  `Papers.arxiv_2602_04378.forwardMap_mem_of_pos`, `Papers.arxiv_2602_04378.forwardMap_mem_iff`,
  `Papers.arxiv_2602_04378.one_zero_mem_forwardDomain_and_forwardMap_notMem`.
- **Jump characterization and monotonicity threshold**:
  `Papers.arxiv_2602_04378.lt_of_forwardMap_snd_lt_half`,
  `Papers.arxiv_2602_04378.snd_gt_forwardMap_snd_of_lt_half`,
  `Papers.arxiv_2602_04378.monotonicityThresholdInv`,
  `Papers.arxiv_2602_04378.monotonicityThresholdInv_def`,
  `Papers.arxiv_2602_04378.forwardMap_snd_eq_snd_iff`,
  `Papers.arxiv_2602_04378.monotonicityThresholdInv_pos`,
  `Papers.arxiv_2602_04378.monotonicityThresholdInv_le_one`,
  `Papers.arxiv_2602_04378.monotonicityThresholdInv_mem_forwardDomain`,
  `Papers.arxiv_2602_04378.forwardMap_snd_monotonicityThresholdInv`.

## Source correspondence

Anchored to `main.tex` (Section 3) and
`appendix.tex` (Appendix B):
- `\label{def: forward dynamics}`, `\label{eq: def F}`:
  `forwardUpperBound`, `forwardDomain`, `forwardMap`, `mem_forwardDomain_iff`,
  `mem_forwardDomain_iff_forwardUpperBound`, `fst_pos_of_mem_forwardDomain`,
  `fst_le_two_of_mem_forwardDomain`, `snd_nonneg_of_mem_forwardDomain`,
  `snd_le_inv_add_one_of_mem_forwardDomain`, `snd_lt_one_of_mem_forwardDomain`.
- `\label{lem:F well defined}`: `forwardMap_denom_ge`, `forwardMap_denom_pos`,
  `forwardMap_num_nonneg`, `forwardMap_snd_sq`, `forwardMap_fst_le_one`, `forwardMap_snd_le`,
  `forwardMap_mem_of_pos`, `forwardMap_mem_iff`,
  `one_zero_mem_forwardDomain_and_forwardMap_notMem`.
- `\label{prop:jump}` and Appendix B.2 (`Monotonicity threshold`):
  `lt_of_forwardMap_snd_lt_half`, `snd_gt_forwardMap_snd_of_lt_half`,
  `monotonicityThresholdInv`, `forwardMap_snd_eq_snd_iff`,
  `monotonicityThresholdInv_mem_forwardDomain`, `forwardMap_snd_monotonicityThresholdInv`.

## Formalization notes

- In `\label{lem:F well defined}` (`appendix.tex`, lines 163--203 of `arXiv:2602.04378v3`), the
  domain `M` defined in `\label{eq: def M}` permits `s = 0` while requiring `0 < r`, whereas the
  proof step on line 184 claims `r₊ = r s > 0` for arbitrary `(r, s) ∈ M`. At any boundary point
  `(r, 0) ∈ M` (such as `(1, 0)`), `F(r, 0) = (0, 1 / √2) ∉ M` because its first coordinate is
  `0`. This boundary case is recorded in `one_zero_mem_forwardDomain_and_forwardMap_notMem`, and
  the sharp equivalence `F(r, s) ∈ M ↔ 0 < s` for `(r, s) ∈ M` is established in
  `forwardMap_mem_iff` (with `forwardMap_mem_of_pos` giving the `0 < s` sufficiency).
-/

public section

namespace Papers.arxiv_2602_04378

section ForwardDynamics

/-! ### Forward dynamics domain `M` and update map `F` -/

/-- Piecewise upper bound `s̄(r)` on the contraction factor `s` in the forward phase space, equal
to `1 / (1 + r)` for `r ≤ 1` and `√((2 - r) / 4)` for `1 < r`. -/
noncomputable def forwardUpperBound (r : ℝ) : ℝ :=
  if r ≤ 1 then 1 / (1 + r) else Real.sqrt ((2 - r) / 4)

/-- Definitional unfolding of `forwardUpperBound`. -/
theorem forwardUpperBound_def (r : ℝ) :
    forwardUpperBound r = if r ≤ 1 then 1 / (1 + r) else Real.sqrt ((2 - r) / 4) := by
  unfold forwardUpperBound
  rfl

/-- Evaluation of `forwardUpperBound r` in the lower residual regime `r ≤ 1`. -/
@[simp, grind =]
theorem forwardUpperBound_of_le_one {r : ℝ} (hr : r ≤ 1) :
    forwardUpperBound r = 1 / (1 + r) :=
  ite_eq_left hr

/-- Evaluation of `forwardUpperBound r` in the upper residual regime `1 < r`. -/
@[simp, grind =]
theorem forwardUpperBound_of_gt_one {r : ℝ} (hr : 1 < r) :
    forwardUpperBound r = Real.sqrt ((2 - r) / 4) :=
  ite_eq_right (not_le.mpr hr)

/-- Phase-space domain `M ⊆ ℝ × ℝ` of admissible residual--contraction pairs `(r, s)` for the
forward Frank-Wolfe dynamics on the Euclidean unit ball. -/
def forwardDomain : Set (ℝ × ℝ) :=
  {p | (0 < p.1 ∧ p.1 ≤ 1 ∧ 0 ≤ p.2 ∧ p.2 ≤ 1 / (1 + p.1)) ∨
    (1 < p.1 ∧ p.1 ≤ 2 ∧ 0 ≤ p.2 ∧ p.2 ≤ Real.sqrt ((2 - p.1) / 4))}

/-- Definitional unfolding of `forwardDomain`. -/
theorem forwardDomain_def :
    forwardDomain =
      {p | (0 < p.1 ∧ p.1 ≤ 1 ∧ 0 ≤ p.2 ∧ p.2 ≤ 1 / (1 + p.1)) ∨
        (1 < p.1 ∧ p.1 ≤ 2 ∧ 0 ≤ p.2 ∧ p.2 ≤ Real.sqrt ((2 - p.1) / 4))} := by
  unfold forwardDomain
  rfl

@[simp, grind =]
theorem mem_forwardDomain_iff {p : ℝ × ℝ} :
    p ∈ forwardDomain ↔
      (0 < p.1 ∧ p.1 ≤ 1 ∧ 0 ≤ p.2 ∧ p.2 ≤ 1 / (1 + p.1)) ∨
        (1 < p.1 ∧ p.1 ≤ 2 ∧ 0 ≤ p.2 ∧ p.2 ≤ Real.sqrt ((2 - p.1) / 4)) :=
  Iff.rfl

/-- Characterization of membership in `forwardDomain` via the piecewise upper bound
`forwardUpperBound`. -/
theorem mem_forwardDomain_iff_forwardUpperBound {p : ℝ × ℝ} :
    p ∈ forwardDomain ↔ 0 < p.1 ∧ p.1 ≤ 2 ∧ 0 ≤ p.2 ∧ p.2 ≤ forwardUpperBound p.1 := by
  rw [mem_forwardDomain_iff, forwardUpperBound_def]
  constructor
  · rintro (⟨hr0, hr1, hs0, hs1⟩ | ⟨hr1, hr2, hs0, hs1⟩)
    · exact ⟨hr0, by linarith, hs0, by rwa [ite_eq_left hr1]⟩
    · exact ⟨by linarith, hr2, hs0, by rwa [ite_eq_right (not_le.mpr hr1)]⟩
  · rintro ⟨hr0, hr2, hs0, hs⟩
    by_cases hr1 : p.1 ≤ 1
    · rw [ite_eq_left hr1] at hs
      exact Or.inl ⟨hr0, hr1, hs0, hs⟩
    · rw [ite_eq_right hr1] at hs
      exact Or.inr ⟨lt_of_not_ge hr1, hr2, hs0, hs⟩

/-- Forward phase-space update map `F(r, s)` taking `(r, s)` to the next residual `r s` and next
contraction factor `√((1 - (r + 1)² s²) / (2 - 2 s - (2 + r) r s²))`. -/
noncomputable def forwardMap (p : ℝ × ℝ) : ℝ × ℝ :=
  (p.1 * p.2, Real.sqrt ((1 - (p.1 + 1) ^ 2 * p.2 ^ 2) / (2 - 2 * p.2 - (2 + p.1) * p.1 * p.2 ^ 2)))

/-- Definitional unfolding of `forwardMap`. -/
theorem forwardMap_def (p : ℝ × ℝ) :
    forwardMap p =
      (p.1 * p.2,
        Real.sqrt ((1 - (p.1 + 1) ^ 2 * p.2 ^ 2) / (2 - 2 * p.2 - (2 + p.1) * p.1 * p.2 ^ 2))) := by
  unfold forwardMap
  rfl

@[simp, grind =]
theorem forwardMap_fst (p : ℝ × ℝ) : (forwardMap p).1 = p.1 * p.2 := by
  unfold forwardMap
  rfl

@[simp, grind =]
theorem forwardMap_snd (p : ℝ × ℝ) :
    (forwardMap p).2 =
      Real.sqrt ((1 - (p.1 + 1) ^ 2 * p.2 ^ 2) / (2 - 2 * p.2 - (2 + p.1) * p.1 * p.2 ^ 2)) := by
  unfold forwardMap
  rfl

/-- Every point `(r, s) ∈ forwardDomain` has strictly positive residual `0 < r`. -/
theorem fst_pos_of_mem_forwardDomain {p : ℝ × ℝ} (hp : p ∈ forwardDomain) : 0 < p.1 :=
  (mem_forwardDomain_iff_forwardUpperBound.mp hp).1

/-- Every point `(r, s) ∈ forwardDomain` satisfies `r ≤ 2`. -/
theorem fst_le_two_of_mem_forwardDomain {p : ℝ × ℝ} (hp : p ∈ forwardDomain) : p.1 ≤ 2 :=
  (mem_forwardDomain_iff_forwardUpperBound.mp hp).2.1

/-- Every point `(r, s) ∈ forwardDomain` has non-negative contraction factor `0 ≤ s`. -/
theorem snd_nonneg_of_mem_forwardDomain {p : ℝ × ℝ} (hp : p ∈ forwardDomain) : 0 ≤ p.2 :=
  (mem_forwardDomain_iff_forwardUpperBound.mp hp).2.2.1

/-- On `(1, 2]`, the upper branch `√((2 - r) / 4)` lies below `1 / (1 + r)`, so every point
`(r, s) ∈ forwardDomain` satisfies `s ≤ 1 / (1 + r)`. -/
theorem snd_le_inv_add_one_of_mem_forwardDomain {p : ℝ × ℝ} (hp : p ∈ forwardDomain) :
    p.2 ≤ 1 / (1 + p.1) := by
  rcases mem_forwardDomain_iff.mp hp with ⟨_, _, _, hs⟩ | ⟨hr1, hr2, _, hs⟩
  · exact hs
  · refine hs.trans ?_
    have hr_pos : 0 < 1 + p.1 := by linarith
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    rw [div_pow, one_pow, div_le_div_iff₀ (by norm_num) (by positivity)]
    have h_ident :
        1 * 4 - (2 - p.1) * (1 + p.1) ^ 2 = (p.1 - 1) ^ 2 * (p.1 + 2) := by ring
    have h_nonneg : 0 ≤ (p.1 - 1) ^ 2 * (p.1 + 2) :=
      mul_nonneg (sq_nonneg _) (by linarith)
    linarith

/-- Every point `(r, s) ∈ forwardDomain` has contraction factor strictly less than `1`. -/
theorem snd_lt_one_of_mem_forwardDomain {p : ℝ × ℝ} (hp : p ∈ forwardDomain) : p.2 < 1 := by
  have hr : 0 < p.1 := fst_pos_of_mem_forwardDomain hp
  have hs : p.2 ≤ 1 / (1 + p.1) := snd_le_inv_add_one_of_mem_forwardDomain hp
  have hlt : 1 / (1 + p.1) < 1 := by
    rw [div_lt_one (by linarith)]
    linarith
  exact hs.trans_lt hlt

/-! ### Well-definedness and sharp boundary behavior of `F` -/

/-- On `forwardDomain`, the denominator `2 - 2 s - (2 + r) r s²` of `forwardMap` is bounded below
by `r² / (1 + r)²`. -/
theorem forwardMap_denom_ge {p : ℝ × ℝ} (hp : p ∈ forwardDomain) :
    p.1 ^ 2 / (1 + p.1) ^ 2 ≤ 2 - 2 * p.2 - (2 + p.1) * p.1 * p.2 ^ 2 := by
  have hr : 0 < p.1 := fst_pos_of_mem_forwardDomain hp
  have hs0 : 0 ≤ p.2 := snd_nonneg_of_mem_forwardDomain hp
  have hs1 : p.2 ≤ 1 / (1 + p.1) := snd_le_inv_add_one_of_mem_forwardDomain hp
  have hr1 : 0 < 1 + p.1 := by linarith
  have hmul : (1 + p.1) * p.2 ≤ 1 := by
    rwa [le_div_iff₀ hr1, mul_comm] at hs1
  rw [div_le_iff₀ (by positivity)]
  have h_ident :
      (2 - 2 * p.2 - (2 + p.1) * p.1 * p.2 ^ 2) * (1 + p.1) ^ 2 - p.1 ^ 2 =
        (1 - (1 + p.1) * p.2) *
          (2 * (1 + p.1) + (2 + p.1) * p.1 * (1 + (1 + p.1) * p.2)) := by ring
  have h_fac1 : 0 ≤ 1 - (1 + p.1) * p.2 := by linarith
  have h_fac2 : 0 ≤ 2 * (1 + p.1) + (2 + p.1) * p.1 * (1 + (1 + p.1) * p.2) := by positivity
  nlinarith [mul_nonneg h_fac1 h_fac2]

/-- On `forwardDomain`, the denominator `2 - 2 s - (2 + r) r s²` of `forwardMap` is strictly
positive. -/
theorem forwardMap_denom_pos {p : ℝ × ℝ} (hp : p ∈ forwardDomain) :
    0 < 2 - 2 * p.2 - (2 + p.1) * p.1 * p.2 ^ 2 := by
  have hr : 0 < p.1 := fst_pos_of_mem_forwardDomain hp
  have hpos : 0 < p.1 ^ 2 / (1 + p.1) ^ 2 := by positivity
  exact hpos.trans_le (forwardMap_denom_ge hp)

/-- On `forwardDomain`, the numerator `1 - (r + 1)² s²` of `forwardMap` is non-negative. -/
theorem forwardMap_num_nonneg {p : ℝ × ℝ} (hp : p ∈ forwardDomain) :
    0 ≤ 1 - (p.1 + 1) ^ 2 * p.2 ^ 2 := by
  have hr : 0 < p.1 := fst_pos_of_mem_forwardDomain hp
  have hs0 : 0 ≤ p.2 := snd_nonneg_of_mem_forwardDomain hp
  have hs1 : p.2 ≤ 1 / (1 + p.1) := snd_le_inv_add_one_of_mem_forwardDomain hp
  have hr1 : 0 < 1 + p.1 := by linarith
  have hmul : (p.1 + 1) * p.2 ≤ 1 := by
    have h' : p.2 * (1 + p.1) ≤ 1 := (le_div_iff₀ hr1).mp hs1
    linarith
  have hsq : ((p.1 + 1) * p.2) ^ 2 ≤ 1 ^ 2 :=
     pow_le_pow_left₀ (by positivity) hmul 2
  linarith

/-- Squaring identity `(F(r, s))₂² = (1 - (r + 1)² s²) / (2 - 2 s - (2 + r) r s²)` valid throughout
`forwardDomain`. -/
theorem forwardMap_snd_sq {p : ℝ × ℝ} (hp : p ∈ forwardDomain) :
    (forwardMap p).2 ^ 2 =
      (1 - (p.1 + 1) ^ 2 * p.2 ^ 2) / (2 - 2 * p.2 - (2 + p.1) * p.1 * p.2 ^ 2) := by
  rw [forwardMap_snd]
  exact Real.sq_sqrt (div_nonneg (forwardMap_num_nonneg hp) (forwardMap_denom_pos hp).le)

/-- On `forwardDomain`, the updated residual `(F(r, s))₁ = r s` never exceeds `1`. -/
theorem forwardMap_fst_le_one {p : ℝ × ℝ} (hp : p ∈ forwardDomain) : (forwardMap p).1 ≤ 1 := by
  rw [forwardMap_fst]
  rcases mem_forwardDomain_iff.mp hp with ⟨hr0, _, _, hs⟩ | ⟨hr1, hr2, _, hs⟩
  · have hr1_pos : 0 < 1 + p.1 := by linarith
    have hmul : p.2 * (1 + p.1) ≤ 1 := (le_div_iff₀ hr1_pos).mp hs
    nlinarith
  · have hr0 : 0 ≤ p.1 := by linarith
    have h1 : p.1 * p.2 ≤ p.1 * Real.sqrt ((2 - p.1) / 4) :=
      mul_le_mul_of_nonneg_left hs hr0
    refine h1.trans ?_
    have hsq_nonneg : 0 ≤ (2 - p.1) / 4 := by linarith
    have h2 : (p.1 * Real.sqrt ((2 - p.1) / 4)) ^ 2 ≤ 1 ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hsq_nonneg]
      have h_ident :
          1 - p.1 ^ 2 * ((2 - p.1) / 4) = ((p.1 + 1) * (p.1 - 2) ^ 2 + p.1 ^ 2) / 4 := by ring
      have h_pos : 0 ≤ ((p.1 + 1) * (p.1 - 2) ^ 2 + p.1 ^ 2) / 4 :=
        div_nonneg (add_nonneg (mul_nonneg (by linarith) (sq_nonneg _)) (sq_nonneg _))
          (by norm_num)
      linarith
    exact le_of_pow_le_pow_left₀ (by norm_num) (by positivity) h2

/-- On `forwardDomain`, the updated pair `(r₊, s₊) = F(r, s)` satisfies `s₊ ≤ 1 / (1 + r₊)`. -/
theorem forwardMap_snd_le {p : ℝ × ℝ} (hp : p ∈ forwardDomain) :
    (forwardMap p).2 ≤ 1 / (1 + (forwardMap p).1) := by
  have hr : 0 < p.1 := fst_pos_of_mem_forwardDomain hp
  have hs0 : 0 ≤ p.2 := snd_nonneg_of_mem_forwardDomain hp
  have hden : 0 < 2 - 2 * p.2 - (2 + p.1) * p.1 * p.2 ^ 2 := forwardMap_denom_pos hp
  have hr_plus_nonneg : 0 ≤ (forwardMap p).1 := by
    rw [forwardMap_fst]
    positivity
  have h1_pos : 0 < 1 + (forwardMap p).1 := by linarith
  rw [forwardMap_snd, Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  rw [forwardMap_fst, div_pow, one_pow, div_le_div_iff₀ hden (by positivity)]
  have h_ident :
      1 * (2 - 2 * p.2 - (2 + p.1) * p.1 * p.2 ^ 2) -
          (1 - (p.1 + 1) ^ 2 * p.2 ^ 2) * (1 + p.1 * p.2) ^ 2 =
        (1 - (1 + p.1) * p.2 * (1 + p.1 * p.2)) ^ 2 := by ring
  nlinarith [sq_nonneg (1 - (1 + p.1) * p.2 * (1 + p.1 * p.2))]

/-- For `(r, s) ∈ forwardDomain` with strictly positive contraction factor `0 < s`, the forward
update `F(r, s)` stays in `forwardDomain`. -/
theorem forwardMap_mem_of_pos {p : ℝ × ℝ} (hp : p ∈ forwardDomain) (hs : 0 < p.2) :
    forwardMap p ∈ forwardDomain := by
  rw [mem_forwardDomain_iff]
  left
  refine ⟨?_, forwardMap_fst_le_one hp, ?_, forwardMap_snd_le hp⟩
  · rw [forwardMap_fst]
    exact mul_pos (fst_pos_of_mem_forwardDomain hp) hs
  · rw [forwardMap_snd]
    exact Real.sqrt_nonneg _

/-- Sharp range characterization of `forwardMap` on `forwardDomain`: `F(r, s) ∈ forwardDomain` if
and only if `0 < s`. -/
theorem forwardMap_mem_iff {p : ℝ × ℝ} (hp : p ∈ forwardDomain) :
    forwardMap p ∈ forwardDomain ↔ 0 < p.2 := by
  constructor
  · intro hmem
    have hpos : 0 < (forwardMap p).1 := fst_pos_of_mem_forwardDomain hmem
    rw [forwardMap_fst] at hpos
    exact pos_of_mul_pos_right hpos (fst_pos_of_mem_forwardDomain hp).le
  · exact forwardMap_mem_of_pos hp

/-- Boundary counterexample at `(r, s) = (1, 0)`: `(1, 0) ∈ forwardDomain`, whereas
`F(1, 0) = (0, √(1 / 2)) ∉ forwardDomain` because its first coordinate vanishes. -/
theorem one_zero_mem_forwardDomain_and_forwardMap_notMem :
    ((1 : ℝ), (0 : ℝ)) ∈ forwardDomain ∧ forwardMap (1, 0) ∉ forwardDomain := by
  have hmem : ((1 : ℝ), (0 : ℝ)) ∈ forwardDomain := by
    rw [mem_forwardDomain_iff]
    left
    norm_num
  refine ⟨hmem, ?_⟩
  rw [forwardMap_mem_iff hmem]
  norm_num

/-! ### Jump characterization and monotonicity threshold -/

/-- Jump characterization (first part): if `(r, s) ∈ forwardDomain` produces a jump step
`(F(r, s))₂ < 1 / 2`, then the preceding contraction factor satisfies `1 / (1 + r)² < s`. -/
theorem lt_of_forwardMap_snd_lt_half {p : ℝ × ℝ} (hp : p ∈ forwardDomain)
    (hlt : (forwardMap p).2 < 1 / 2) : 1 / (1 + p.1) ^ 2 < p.2 := by
  have hr : 0 < p.1 := fst_pos_of_mem_forwardDomain hp
  have hs0 : 0 ≤ p.2 := snd_nonneg_of_mem_forwardDomain hp
  have hs1 : p.2 < 1 := snd_lt_one_of_mem_forwardDomain hp
  have hden : 0 < 2 - 2 * p.2 - (2 + p.1) * p.1 * p.2 ^ 2 := forwardMap_denom_pos hp
  have hs_plus_nonneg : 0 ≤ (forwardMap p).2 := by
    rw [forwardMap_snd]
    exact Real.sqrt_nonneg _
  have hsq_lt : (forwardMap p).2 ^ 2 < (1 / 2 : ℝ) ^ 2 :=
    pow_lt_pow_left₀ hlt hs_plus_nonneg (by norm_num)
  rw [forwardMap_snd_sq hp] at hsq_lt
  have hmul_lt :
      (1 - (p.1 + 1) ^ 2 * p.2 ^ 2) * 4 < 2 - 2 * p.2 - (2 + p.1) * p.1 * p.2 ^ 2 := by
    have h' : (1 - (p.1 + 1) ^ 2 * p.2 ^ 2) / (2 - 2 * p.2 - (2 + p.1) * p.1 * p.2 ^ 2) < 1 / 4 :=
      by linarith
    rw [div_lt_div_iff₀ hden (by norm_num)] at h'
    linarith
  have hpoly : 0 < p.2 ^ 2 * (3 * p.1 ^ 2 + 6 * p.1 + 4) - 2 * p.2 - 2 := by linarith
  have hgap :
      3 * p.2 * (p.2 * (1 + p.1) ^ 2 - 1) -
          (p.2 ^ 2 * (3 * p.1 ^ 2 + 6 * p.1 + 4) - 2 * p.2 - 2) =
        (1 - p.2) * (2 + p.2) := by ring
  have hprod_pos : 0 < 3 * p.2 * (p.2 * (1 + p.1) ^ 2 - 1) := by
    have h_rhs : 0 < (1 - p.2) * (2 + p.2) := mul_pos (by linarith) (by linarith)
    linarith
  have hs_pos : 0 < p.2 := by
    rcases hs0.eq_or_lt with h0 | hpos
    · rw [← h0] at hprod_pos
      norm_num at hprod_pos
    · exact hpos
  have hinner : 0 < p.2 * (1 + p.1) ^ 2 - 1 :=
    pos_of_mul_pos_right hprod_pos (by positivity)
  rw [div_lt_iff₀ (by positivity)]
  linarith

/-- Jump characterization (second part): if `(r, s) ∈ forwardDomain` satisfies `(F(r, s))₂ < 1 / 2`
and `r < √2 - 1`, then the contraction factor strictly decreases, `(F(r, s))₂ < s`. -/
theorem snd_gt_forwardMap_snd_of_lt_half {p : ℝ × ℝ} (hp : p ∈ forwardDomain)
    (hlt : (forwardMap p).2 < 1 / 2) (hr : p.1 < Real.sqrt 2 - 1) :
    (forwardMap p).2 < p.2 := by
  have hr_pos : 0 < p.1 := fst_pos_of_mem_forwardDomain hp
  have hs_gt : 1 / (1 + p.1) ^ 2 < p.2 := lt_of_forwardMap_snd_lt_half hp hlt
  have h1_lt : 1 + p.1 < Real.sqrt 2 := by linarith
  have hsq_lt : (1 + p.1) ^ 2 < 2 := by
    have h2 : (1 + p.1) ^ 2 < (Real.sqrt 2) ^ 2 :=
      pow_lt_pow_left₀ h1_lt (by positivity) (by norm_num)
    rwa [Real.sq_sqrt (by norm_num)] at h2
  have hhalf_lt : (1 / 2 : ℝ) < 1 / (1 + p.1) ^ 2 := by
    rw [div_lt_div_iff₀ (by norm_num) (by positivity)]
    linarith
  exact hlt.trans (hhalf_lt.trans hs_gt)

/-- Inverse monotonicity threshold `r₁(s) = -1 + √(1 - (2 s² - s - 1) / (s² (s + 1)))` giving the
residual `r > 0` at which the forward update preserves the contraction factor `s ∈ [1 / 2, 1)`. -/
noncomputable def monotonicityThresholdInv (s : ℝ) : ℝ :=
  -1 + Real.sqrt (1 - (2 * s ^ 2 - s - 1) / (s ^ 2 * (s + 1)))

/-- Definitional unfolding of `monotonicityThresholdInv`. -/
theorem monotonicityThresholdInv_def (s : ℝ) :
    monotonicityThresholdInv s =
      -1 + Real.sqrt (1 - (2 * s ^ 2 - s - 1) / (s ^ 2 * (s + 1))) := by
  unfold monotonicityThresholdInv
  rfl

/-- Polynomial characterization of fixed contraction factors on `forwardDomain`: `(F(r, s))₂ = s`
holds if and only if `r (r + 2) s³ + (r² + 2 r + 2) s² - s - 1 = 0`. -/
theorem forwardMap_snd_eq_snd_iff {p : ℝ × ℝ} (hp : p ∈ forwardDomain) :
    (forwardMap p).2 = p.2 ↔
      p.1 * (p.1 + 2) * p.2 ^ 3 + (p.1 ^ 2 + 2 * p.1 + 2) * p.2 ^ 2 - p.2 - 1 = 0 := by
  have hs0 : 0 ≤ p.2 := snd_nonneg_of_mem_forwardDomain hp
  have hs1 : p.2 < 1 := snd_lt_one_of_mem_forwardDomain hp
  have hden : 0 < 2 - 2 * p.2 - (2 + p.1) * p.1 * p.2 ^ 2 := forwardMap_denom_pos hp
  have hs_plus0 : 0 ≤ (forwardMap p).2 := by
    rw [forwardMap_snd]
    exact Real.sqrt_nonneg _
  have hsq_iff : (forwardMap p).2 = p.2 ↔ (forwardMap p).2 ^ 2 = p.2 ^ 2 := by
    constructor
    · intro h
      rw [h]
    · intro h
      nlinarith [sq_nonneg ((forwardMap p).2 - p.2)]
  rw [hsq_iff, forwardMap_snd_sq hp, div_eq_iff hden.ne']
  have h_ident :
      1 - (p.1 + 1) ^ 2 * p.2 ^ 2 - p.2 ^ 2 * (2 - 2 * p.2 - (2 + p.1) * p.1 * p.2 ^ 2) =
        (p.1 * (p.1 + 2) * p.2 ^ 3 + (p.1 ^ 2 + 2 * p.1 + 2) * p.2 ^ 2 - p.2 - 1) *
          (p.2 - 1) := by ring
  constructor
  · intro h
    have hzero :
        (p.1 * (p.1 + 2) * p.2 ^ 3 + (p.1 ^ 2 + 2 * p.1 + 2) * p.2 ^ 2 - p.2 - 1) *
          (p.2 - 1) = 0 := by linarith
    rcases mul_eq_zero.mp hzero with hpoly | hs_eq
    · exact hpoly
    · linarith
  · intro hpoly
    have hzero :
        1 - (p.1 + 1) ^ 2 * p.2 ^ 2 -
          p.2 ^ 2 * (2 - 2 * p.2 - (2 + p.1) * p.1 * p.2 ^ 2) = 0 := by
      rw [h_ident, hpoly, zero_mul]
    linarith

private lemma monotonicityThresholdInv_radicand_eq {s : ℝ} (hs : 0 < s) :
    1 - (2 * s ^ 2 - s - 1) / (s ^ 2 * (s + 1)) =
      (s ^ 3 - s ^ 2 + s + 1) / (s ^ 2 * (s + 1)) := by
  have hden : s ^ 2 * (s + 1) ≠ 0 := by positivity
  field_simp [hden]
  ring

/-- For `s ∈ [1 / 2, 1)`, the inverse monotonicity threshold `r₁(s)` is strictly positive. -/
theorem monotonicityThresholdInv_pos {s : ℝ} (hs_low : 1 / 2 ≤ s) (hs_high : s < 1) :
    0 < monotonicityThresholdInv s := by
  have hs_pos : 0 < s := by linarith
  rw [monotonicityThresholdInv_def, monotonicityThresholdInv_radicand_eq hs_pos]
  have hden_pos : 0 < s ^ 2 * (s + 1) := by positivity
  have h_gt_one : 1 < (s ^ 3 - s ^ 2 + s + 1) / (s ^ 2 * (s + 1)) := by
    rw [one_lt_div hden_pos]
    have h_fact :
        s ^ 3 - s ^ 2 + s + 1 - s ^ 2 * (s + 1) = (1 - s) * (2 * s + 1) := by ring
    have h_prod : 0 < (1 - s) * (2 * s + 1) := mul_pos (by linarith) (by linarith)
    linarith
  have h_sqrt_gt : 1 < Real.sqrt ((s ^ 3 - s ^ 2 + s + 1) / (s ^ 2 * (s + 1))) := by
    simpa only [Real.sqrt_one] using Real.sqrt_lt_sqrt (by norm_num) h_gt_one
  linarith

/-- For `s ≥ 1 / 2`, the inverse monotonicity threshold satisfies `r₁(s) ≤ 1`. -/
theorem monotonicityThresholdInv_le_one {s : ℝ} (hs_low : 1 / 2 ≤ s) :
    monotonicityThresholdInv s ≤ 1 := by
  have hs_pos : 0 < s := by linarith
  rw [monotonicityThresholdInv_def, monotonicityThresholdInv_radicand_eq hs_pos]
  have hden_pos : 0 < s ^ 2 * (s + 1) := by positivity
  have h_le_four : (s ^ 3 - s ^ 2 + s + 1) / (s ^ 2 * (s + 1)) ≤ 4 := by
    rw [div_le_iff₀ hden_pos]
    have h_fact :
        4 * (s ^ 2 * (s + 1)) - (s ^ 3 - s ^ 2 + s + 1) =
          (2 * s - 1) * (12 * s ^ 2 + 26 * s + 9) / 8 + 1 / 8 := by ring
    have h_nonneg1 : 0 ≤ (2 * s - 1) * (12 * s ^ 2 + 26 * s + 9) / 8 :=
      div_nonneg (mul_nonneg (by linarith) (by positivity)) (by norm_num)
    linarith
  have h_sqrt_le : Real.sqrt ((s ^ 3 - s ^ 2 + s + 1) / (s ^ 2 * (s + 1))) ≤ 2 := by
    rw [Real.sqrt_le_iff]
    exact ⟨by norm_num, by linarith⟩
  linarith

/-- Every point `(r₁(s), s)` with `1 / 2 ≤ s` and `s < 1` belongs to `forwardDomain`. -/
theorem monotonicityThresholdInv_mem_forwardDomain {s : ℝ}
    (hs_low : 1 / 2 ≤ s) (hs_high : s < 1) :
    (monotonicityThresholdInv s, s) ∈ forwardDomain := by
  have hs_pos : 0 < s := by linarith
  have hr_pos : 0 < monotonicityThresholdInv s := monotonicityThresholdInv_pos hs_low hs_high
  have hr_le : monotonicityThresholdInv s ≤ 1 := monotonicityThresholdInv_le_one hs_low
  rw [mem_forwardDomain_iff]
  left
  refine ⟨hr_pos, hr_le, hs_pos.le, ?_⟩
  have h1_pos : 0 < 1 + monotonicityThresholdInv s := by linarith
  rw [le_div_iff₀ h1_pos]
  have h1_eq :
      1 + monotonicityThresholdInv s =
        Real.sqrt ((s ^ 3 - s ^ 2 + s + 1) / (s ^ 2 * (s + 1))) := by
    rw [monotonicityThresholdInv_def, monotonicityThresholdInv_radicand_eq hs_pos]
    ring
  rw [h1_eq]
  have hden_pos : 0 < s ^ 2 * (s + 1) := by positivity
  have hrad_nonneg : 0 ≤ (s ^ 3 - s ^ 2 + s + 1) / (s ^ 2 * (s + 1)) := by
    refine div_nonneg ?_ hden_pos.le
    have h_num : s ^ 3 - s ^ 2 + s + 1 = s ^ 2 * (s - 1) + s + 1 := by ring
    nlinarith [sq_nonneg s]
  have hsq_le :
      (s * Real.sqrt ((s ^ 3 - s ^ 2 + s + 1) / (s ^ 2 * (s + 1)))) ^ 2 ≤ 1 ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hrad_nonneg]
    have h_eq :
        s ^ 2 * ((s ^ 3 - s ^ 2 + s + 1) / (s ^ 2 * (s + 1))) =
          (s ^ 3 - s ^ 2 + s + 1) / (s + 1) := by
      field_simp [hs_pos.ne', (by positivity : s + 1 ≠ 0)]
    rw [h_eq, one_pow, div_le_one (by positivity)]
    have h_diff : s + 1 - (s ^ 3 - s ^ 2 + s + 1) = s ^ 2 * (1 - s) := by ring
    nlinarith [sq_nonneg s]
  exact le_of_pow_le_pow_left₀ (by norm_num) (by positivity) hsq_le

/-- Along the curve `(r₁(s), s)` for `s ∈ [1 / 2, 1)`, the forward update leaves the contraction
factor unchanged: `(F(r₁(s), s))₂ = s`. -/
theorem forwardMap_snd_monotonicityThresholdInv {s : ℝ}
    (hs_low : 1 / 2 ≤ s) (hs_high : s < 1) :
    (forwardMap (monotonicityThresholdInv s, s)).2 = s := by
  have hmem : (monotonicityThresholdInv s, s) ∈ forwardDomain :=
    monotonicityThresholdInv_mem_forwardDomain hs_low hs_high
  rw [forwardMap_snd_eq_snd_iff hmem]
  dsimp only
  have hs_pos : 0 < s := by linarith
  have hden_pos : 0 < s ^ 2 * (s + 1) := by positivity
  have h1_eq :
      monotonicityThresholdInv s + 1 =
        Real.sqrt ((s ^ 3 - s ^ 2 + s + 1) / (s ^ 2 * (s + 1))) := by
    rw [monotonicityThresholdInv_def, monotonicityThresholdInv_radicand_eq hs_pos]
    ring
  have hrad_nonneg : 0 ≤ (s ^ 3 - s ^ 2 + s + 1) / (s ^ 2 * (s + 1)) := by
    refine div_nonneg ?_ hden_pos.le
    nlinarith [sq_nonneg s]
  have hsq :
      (monotonicityThresholdInv s + 1) ^ 2 =
        (s ^ 3 - s ^ 2 + s + 1) / (s ^ 2 * (s + 1)) := by
    rw [h1_eq, Real.sq_sqrt hrad_nonneg]
  set r := monotonicityThresholdInv s
  have h_rew :
      r * (r + 2) * s ^ 3 + (r ^ 2 + 2 * r + 2) * s ^ 2 - s - 1 =
        ((r + 1) ^ 2 - 1) * (s ^ 2 * (s + 1)) + 2 * s ^ 2 - s - 1 := by ring
  rw [h_rew, hsq]
  field_simp [hden_pos.ne']
  ring

end ForwardDynamics

end Papers.arxiv_2602_04378

