module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Douglas R. Anderson, "Equilibrium stability
   for a continuous time scale with discrete uniform gaps", arXiv:2606.02635,
   https://arxiv.org/abs/2606.02635. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Topology.LocallyFinite

/-!
# The Periodic Dash-Gap Time Scale `ℙ_{α, β}` and Hilger Jump Operators

This module defines the periodic dash-gap time scale
`ℙ_{α, β} = ⋃_{k ∈ ℕ} [k (α + β), k (α + β) + α]` with continuous interval length `α > 0` and
discrete uniform gap length `β > 0`, establishes its closedness, unboundedness above, local
neighborhood filter structure, and asymptotic index divergence, and formalizes Hilger's forward
jump `σ` and backward jump `ρ` together with their `sInf`/`sSup` characterizations.

## Main declarations

- `Papers.arxiv_2606_02635.timeScale`, `Papers.arxiv_2606_02635.stepIndex`,
  `Papers.arxiv_2606_02635.stepOffset`: the periodic dash-gap time scale `ℙ_{α, β}`, period
  index `⌊t / (α + β)⌋₊`, and intra-period offset `t - ⌊t / (α + β)⌋₊ (α + β)`.
- `Papers.arxiv_2606_02635.mem_timeScale_iff`,
  `Papers.arxiv_2606_02635.nhdsWithin_timeScale_eq_nhdsWithin_Icc`,
  `Papers.arxiv_2606_02635.isClosed_timeScale`,
  `Papers.arxiv_2606_02635.not_bddAbove_timeScale`,
  `Papers.arxiv_2606_02635.atTop_inf_principal_timeScale_neBot`,
  `Papers.arxiv_2606_02635.tendsto_stepIndex_atTop`: membership, local filter structure,
  closedness, unboundedness, and asymptotic index divergence on `ℙ_{α, β}`.
- `Papers.arxiv_2606_02635.forwardJump`, `Papers.arxiv_2606_02635.forwardJump_mem_timeScale`,
  `Papers.arxiv_2606_02635.forwardJump_eq_sInf`: forward jump `σ(t)` and its Hilger infimum
  characterization.
- `Papers.arxiv_2606_02635.backwardJump`, `Papers.arxiv_2606_02635.backwardJump_mem_timeScale`,
  `Papers.arxiv_2606_02635.backwardJump_eq_sSup`: backward jump `ρ(t)` and its Hilger supremum
  characterization.

## Source correspondence

Corresponds to `Equilibrium-DashGap.tex`:
- Section 1 (`ℙ_{α, β}` and forward jump operator `σ`): `timeScale`, `stepIndex`, `stepOffset`,
  `mem_timeScale_iff`, `isClosed_timeScale`, `forwardJump`, `forwardJump_eq_sInf`.
- Section 2, Remark 2.4 & Section 4 (`ρ(s)` in Eq. (4.5)): `backwardJump`,
  `backwardJump_eq_sSup`.

## Formalization Notes

None.
-/

public section

open Filter Topology
open scoped Topology

namespace Papers.arxiv_2606_02635

/-! ### 1. The Periodic Dash-Gap Time Scale `ℙ_{α, β}` -/

/-- The periodic dash-gap time scale `ℙ_{α, β} = ⋃_{k ∈ ℕ} [k (α + β), k (α + β) + α]` consisting
of closed intervals of length `α` separated by open gaps of length `β`. -/
def timeScale (α β : ℝ) : Set ℝ :=
  ⋃ k : ℕ, Set.Icc ((k : ℝ) * (α + β)) ((k : ℝ) * (α + β) + α)

theorem timeScale_def (α β : ℝ) :
    timeScale α β = ⋃ k : ℕ, Set.Icc ((k : ℝ) * (α + β)) ((k : ℝ) * (α + β) + α) := by rfl

/-- The step index `⌊t / (α + β)⌋₊` counting the number of full period blocks preceding `t`. -/
noncomputable def stepIndex (α β t : ℝ) : ℕ :=
  ⌊t / (α + β)⌋₊

theorem stepIndex_def (α β t : ℝ) : stepIndex α β t = ⌊t / (α + β)⌋₊ := by rfl

/-- The offset `t - ⌊t / (α + β)⌋₊ (α + β)` of `t` within its current period block. -/
noncomputable def stepOffset (α β t : ℝ) : ℝ :=
  t - (stepIndex α β t : ℝ) * (α + β)

theorem stepOffset_def (α β t : ℝ) :
    stepOffset α β t = t - (stepIndex α β t : ℝ) * (α + β) := by rfl

@[simp, grind =]
theorem stepIndex_zero (α β : ℝ) : stepIndex α β 0 = 0 := by
  simp [stepIndex]

@[simp, grind =]
theorem stepOffset_zero (α β : ℝ) : stepOffset α β 0 = 0 := by
  simp [stepOffset]

@[simp, grind =]
theorem stepIndex_mul_add_stepOffset (α β t : ℝ) :
    (stepIndex α β t : ℝ) * (α + β) + stepOffset α β t = t := by
  simp [stepOffset]

/-- Zero belongs to `timeScale α β` whenever `0 ≤ α`. -/
theorem zero_mem_timeScale {α β : ℝ} (hα : 0 ≤ α) : (0 : ℝ) ∈ timeScale α β := by
  refine Set.mem_iUnion.mpr ⟨0, ?_⟩
  simp [hα]

/-- Every element of `timeScale α β` is nonnegative when `0 ≤ α` and `0 ≤ β`. -/
theorem nonneg_of_mem_timeScale {α β t : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (ht : t ∈ timeScale α β) : 0 ≤ t := by
  rcases Set.mem_iUnion.mp ht with ⟨k, hk, _⟩
  exact le_trans (mul_nonneg (Nat.cast_nonneg k) (add_nonneg hα hβ)) hk

/-- Points of the form `k (α + β) + j` with `j ∈ [0, α]` lie in `timeScale α β`. -/
theorem mem_timeScale_of_mem_Icc {α β j : ℝ} (k : ℕ) (hj : j ∈ Set.Icc 0 α) :
    (k : ℝ) * (α + β) + j ∈ timeScale α β := by
  refine Set.mem_iUnion.mpr ⟨k, ?_, ?_⟩
  · linarith [hj.1]
  · linarith [hj.2]

/-- Period left endpoints `k (α + β)` belong to `timeScale α β` whenever `0 ≤ α`. -/
theorem mul_period_mem_timeScale {α β : ℝ} (hα : 0 ≤ α) (k : ℕ) :
    (k : ℝ) * (α + β) ∈ timeScale α β := by
  simpa using mem_timeScale_of_mem_Icc (α := α) (β := β) k ⟨le_rfl, hα⟩

/-- Nonnegativity `0 ≤ stepOffset α β t` whenever `0 ≤ t` and `0 < α + β`. -/
theorem stepOffset_nonneg {α β t : ℝ} (hαβ : 0 < α + β) (ht : 0 ≤ t) :
    0 ≤ stepOffset α β t := by
  rw [stepOffset, sub_nonneg]
  have hle : (⌊t / (α + β)⌋₊ : ℝ) ≤ t / (α + β) := Nat.floor_le (div_nonneg ht hαβ.le)
  exact (le_div_iff₀ hαβ).mp hle

/-- Strict upper bound `stepOffset α β t < α + β` whenever `0 < α + β`. -/
theorem stepOffset_lt_add {α β t : ℝ} (hαβ : 0 < α + β) :
    stepOffset α β t < α + β := by
  rw [stepOffset]
  have hlt : t / (α + β) < (⌊t / (α + β)⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one (t / (α + β))
  have hmul : t < ((⌊t / (α + β)⌋₊ : ℝ) + 1) * (α + β) := (div_lt_iff₀ hαβ).mp hlt
  change t - (⌊t / (α + β)⌋₊ : ℝ) * (α + β) < α + β
  linarith

/-- On `k (α + β) + j` with `j ∈ [0, α]`, `stepIndex α β` recovers `k`. -/
theorem stepIndex_add_offset {α β j : ℝ} (hα : 0 < α) (hβ : 0 < β) (k : ℕ)
    (hj : j ∈ Set.Icc 0 α) :
    stepIndex α β ((k : ℝ) * (α + β) + j) = k := by
  have hαβ : 0 < α + β := by linarith
  rw [stepIndex, add_div, mul_div_cancel_right₀ (k : ℝ) hαβ.ne']
  have hj0 : 0 ≤ j / (α + β) := div_nonneg hj.1 hαβ.le
  have hj1 : j / (α + β) < 1 := (div_lt_one hαβ).mpr (by linarith [hj.2])
  rw [Nat.floor_eq_iff (by positivity)]
  exact ⟨by linarith, by linarith⟩

/-- On `k (α + β) + j` with `j ∈ [0, α]`, `stepOffset α β` recovers `j`. -/
theorem stepOffset_add_offset {α β j : ℝ} (hα : 0 < α) (hβ : 0 < β) (k : ℕ)
    (hj : j ∈ Set.Icc 0 α) :
    stepOffset α β ((k : ℝ) * (α + β) + j) = j := by
  rw [stepOffset, stepIndex_add_offset hα hβ k hj]
  ring

@[simp, grind =]
theorem stepIndex_mul_period {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (k : ℕ) :
    stepIndex α β ((k : ℝ) * (α + β)) = k := by
  simpa using stepIndex_add_offset hα hβ k (Set.left_mem_Icc.mpr hα.le)

@[simp, grind =]
theorem stepOffset_mul_period {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (k : ℕ) :
    stepOffset α β ((k : ℝ) * (α + β)) = 0 := by
  simpa using stepOffset_add_offset hα hβ k (Set.left_mem_Icc.mpr hα.le)

/-- Characterization of membership in `timeScale α β` via nonnegativity and `stepOffset ≤ α`. -/
theorem mem_timeScale_iff {α β t : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    t ∈ timeScale α β ↔ 0 ≤ t ∧ stepOffset α β t ≤ α := by
  constructor
  · intro ht
    rcases Set.mem_iUnion.mp ht with ⟨k, hk1, hk2⟩
    set j := t - (k : ℝ) * (α + β)
    have hj : j ∈ Set.Icc 0 α := ⟨by linarith, by linarith⟩
    have ht_eq : t = (k : ℝ) * (α + β) + j := by ring
    rw [ht_eq, stepOffset_add_offset hα hβ k hj]
    exact ⟨nonneg_of_mem_timeScale hα.le hβ.le (ht_eq ▸ ht), hj.2⟩
  · rintro ⟨ht0, hle⟩
    have hαβ : 0 < α + β := by linarith
    have hj : stepOffset α β t ∈ Set.Icc 0 α := ⟨stepOffset_nonneg hαβ ht0, hle⟩
    rw [← stepIndex_mul_add_stepOffset α β t]
    exact mem_timeScale_of_mem_Icc (stepIndex α β t) hj

/-- For `t ∈ timeScale α β`, `stepOffset α β t ∈ [0, α]`. -/
theorem stepOffset_mem_Icc {α β t : ℝ} (hα : 0 < α) (hβ : 0 < β) (ht : t ∈ timeScale α β) :
    stepOffset α β t ∈ Set.Icc 0 α := by
  obtain ⟨ht0, hle⟩ := (mem_timeScale_iff hα hβ).mp ht
  exact ⟨stepOffset_nonneg (by linarith) ht0, hle⟩

/-- Isolating open neighborhood around the `k`-th closed dash interval of `timeScale α β`. -/
theorem timeScale_inter_Ioo_eq_Icc {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (k : ℕ) :
    timeScale α β ∩ Set.Ioo ((k : ℝ) * (α + β) - β) ((k : ℝ) * (α + β) + α + β) =
      Set.Icc ((k : ℝ) * (α + β)) ((k : ℝ) * (α + β) + α) := by
  ext s
  simp only [timeScale, Set.mem_inter_iff, Set.mem_iUnion, Set.mem_Ioo, Set.mem_Icc]
  constructor
  · rintro ⟨⟨m, hm1, hm2⟩, hs1, hs2⟩
    rcases lt_trichotomy m k with hlt | rfl | hgt
    · have hmk : (m : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
      have : (m : ℝ) * (α + β) + α ≤ (k : ℝ) * (α + β) - β := by nlinarith
      linarith
    · exact ⟨hm1, hm2⟩
    · have hkm : (k : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hgt
      have : (k : ℝ) * (α + β) + α + β ≤ (m : ℝ) * (α + β) := by nlinarith
      linarith
  · rintro ⟨hs1, hs2⟩
    exact ⟨⟨k, hs1, hs2⟩, by linarith, by linarith⟩

/-- Within the `k`-th dash `[k (α + β), k (α + β) + α]`, the induced neighborhood filter on
`timeScale α β` coincides with the induced neighborhood filter on that closed interval. -/
theorem nhdsWithin_timeScale_eq_nhdsWithin_Icc {α β t : ℝ} (hα : 0 < α) (hβ : 0 < β) {k : ℕ}
    (ht : t ∈ Set.Icc ((k : ℝ) * (α + β)) ((k : ℝ) * (α + β) + α)) :
    𝓝[timeScale α β] t = 𝓝[Set.Icc ((k : ℝ) * (α + β)) ((k : ℝ) * (α + β) + α)] t := by
  have hmem : Set.Ioo ((k : ℝ) * (α + β) - β) ((k : ℝ) * (α + β) + α + β) ∈ 𝓝 t :=
    Ioo_mem_nhds (by linarith [ht.1]) (by linarith [ht.2])
  rw [← nhdsWithin_inter_of_mem' (nhdsWithin_le_nhds hmem), timeScale_inter_Ioo_eq_Icc hα hβ k]

/-- On the open interior `(k (α + β), k (α + β) + α)`, the neighborhood filter within
`timeScale α β` equals the full neighborhood filter `𝓝 t`. -/
theorem nhdsWithin_timeScale_eq_nhds {α β t : ℝ} (hα : 0 < α) (hβ : 0 < β) {k : ℕ}
    (ht : t ∈ Set.Ioo ((k : ℝ) * (α + β)) ((k : ℝ) * (α + β) + α)) :
    𝓝[timeScale α β] t = 𝓝 t := by
  rw [nhdsWithin_timeScale_eq_nhdsWithin_Icc hα hβ (Set.Ioo_subset_Icc_self ht)]
  exact nhdsWithin_eq_nhds.mpr (Icc_mem_nhds ht.1 ht.2)

/-- The dash-gap set `timeScale α β` is closed in `ℝ`, hence is a genuine Hilger time scale. -/
theorem isClosed_timeScale {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    IsClosed (timeScale α β) := by
  have hαβ : 0 < α + β := by linarith
  have hlf : LocallyFinite (fun k : ℕ ↦ Set.Icc ((k : ℝ) * (α + β)) ((k : ℝ) * (α + β) + α)) := by
    intro x
    refine ⟨Set.Iio ((⌊|x| / (α + β)⌋₊ + 2 : ℕ) * (α + β)), Iio_mem_nhds ?_, ?_⟩
    · have hlt : |x| / (α + β) < (⌊|x| / (α + β)⌋₊ : ℝ) + 1 :=
        Nat.lt_floor_add_one (|x| / (α + β))
      have hmul : |x| < ((⌊|x| / (α + β)⌋₊ : ℝ) + 1) * (α + β) := (div_lt_iff₀ hαβ).mp hlt
      have hxle : x ≤ |x| := le_abs_self x
      push_cast
      linarith
    · refine (Set.finite_Iio (⌊|x| / (α + β)⌋₊ + 2)).subset ?_
      intro k hk
      rcases hk with ⟨y, hyIcc, hyIio⟩
      simp only [Set.mem_Iio] at hyIio ⊢
      by_contra hge
      push Not at hge
      have hk_cast : ((⌊|x| / (α + β)⌋₊ + 2 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast hge
      have : ((⌊|x| / (α + β)⌋₊ + 2 : ℕ) : ℝ) * (α + β) ≤ (k : ℝ) * (α + β) :=
        mul_le_mul_of_nonneg_right hk_cast hαβ.le
      linarith [hyIcc.1]
  exact hlf.isClosed_iUnion (fun _ ↦ isClosed_Icc)

/-- The dash-gap time scale `timeScale α β` is unbounded above for `0 < α` and `0 < β`. -/
theorem not_bddAbove_timeScale {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    ¬ BddAbove (timeScale α β) := by
  rw [not_bddAbove_iff]
  intro M
  have hαβ : 0 < α + β := by linarith
  let k : ℕ := ⌊max M 0 / (α + β)⌋₊ + 1
  refine ⟨(k : ℝ) * (α + β), mul_period_mem_timeScale hα.le k, ?_⟩
  have hlt : max M 0 / (α + β) < (k : ℝ) := by
    simp only [k, Nat.cast_add, Nat.cast_one]
    exact Nat.lt_floor_add_one _
  have hmul : max M 0 < (k : ℝ) * (α + β) := (div_lt_iff₀ hαβ).mp hlt
  exact (le_max_left M 0).trans_lt hmul

/-- The asymptotic filter `atTop ⊓ 𝓟 (timeScale α β)` is nontrivial when `0 < α` and `0 < β`. -/
theorem atTop_inf_principal_timeScale_neBot {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    (Filter.atTop ⊓ Filter.principal (timeScale α β)).NeBot := by
  rw [Filter.inf_principal_neBot_iff]
  intro s hs
  rw [Filter.mem_atTop_sets] at hs
  rcases hs with ⟨M, hM⟩
  obtain ⟨t, htT, hMt⟩ := not_bddAbove_iff.mp (not_bddAbove_timeScale hα hβ) M
  exact ⟨t, hM t hMt.le, htT⟩

/-- Along `t → ∞` in `timeScale α β`, the step index `stepIndex α β t` tends to `∞`. -/
theorem tendsto_stepIndex_atTop {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    Filter.Tendsto (stepIndex α β) (Filter.atTop ⊓ Filter.principal (timeScale α β))
      Filter.atTop := by
  have hαβ : 0 < α + β := by linarith
  refine Filter.tendsto_atTop.mpr (fun N ↦ ?_)
  refine Filter.mem_inf_of_left ?_
  rw [Filter.mem_atTop_sets]
  refine ⟨(N : ℝ) * (α + β), fun t ht ↦ ?_⟩
  have hdiv : (N : ℝ) ≤ t / (α + β) := (le_div_iff₀ hαβ).mpr ht
  exact Nat.le_floor hdiv

/-! ### 2. Forward Jump `σ` and Backward Jump `ρ` -/

/-- Forward jump operator `σ(t)` on `ℙ_{α, β}`, equal to `t` on `[k (α + β), k (α + β) + α)` and
`t + β` at right-scattered endpoints `k (α + β) + α`. -/
noncomputable def forwardJump (α β t : ℝ) : ℝ :=
  if stepOffset α β t < α then t else t + β

theorem forwardJump_def (α β t : ℝ) :
    forwardJump α β t = if stepOffset α β t < α then t else t + β := by rfl

/-- On `[k (α + β), k (α + β) + α)`, `forwardJump α β` fixes points (`t` is right-dense). -/
theorem forwardJump_of_lt {α β j : ℝ} (hα : 0 < α) (hβ : 0 < β) (k : ℕ) (hj : j ∈ Set.Ico 0 α) :
    forwardJump α β ((k : ℝ) * (α + β) + j) = (k : ℝ) * (α + β) + j := by
  have hjIcc : j ∈ Set.Icc 0 α := Set.Ico_subset_Icc_self hj
  rw [forwardJump, stepOffset_add_offset hα hβ k hjIcc, ite_eq_left hj.2]

/-- At the right endpoint `k (α + β) + α`, `forwardJump α β` jumps across the gap to
`(k + 1) (α + β)`. -/
theorem forwardJump_of_right_endpoint {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (k : ℕ) :
    forwardJump α β ((k : ℝ) * (α + β) + α) = ((k + 1 : ℕ) : ℝ) * (α + β) := by
  have hIcc : α ∈ Set.Icc 0 α := ⟨hα.le, le_rfl⟩
  rw [forwardJump, stepOffset_add_offset hα hβ k hIcc, ite_eq_right (lt_irrefl α)]
  push_cast
  ring

/-- `forwardJump α β` maps `timeScale α β` into itself. -/
theorem forwardJump_mem_timeScale {α β t : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (ht : t ∈ timeScale α β) : forwardJump α β t ∈ timeScale α β := by
  have hj := stepOffset_mem_Icc hα hβ ht
  set k := stepIndex α β t
  have ht_eq : t = (k : ℝ) * (α + β) + stepOffset α β t :=
    (stepIndex_mul_add_stepOffset α β t).symm
  rcases lt_or_eq_of_le hj.2 with hlt | heq
  · rw [forwardJump, ite_eq_left hlt]
    exact ht
  · rw [ht_eq, heq, forwardJump_of_right_endpoint hα hβ k]
    exact mul_period_mem_timeScale hα.le (k + 1)

/-- Equivalence with Hilger's infimum definition `σ(t) = inf {s ∈ ℙ_{α, β} | t < s}`. -/
theorem forwardJump_eq_sInf {α β t : ℝ} (hα : 0 < α) (hβ : 0 < β) (ht : t ∈ timeScale α β) :
    forwardJump α β t = sInf {s ∈ timeScale α β | t < s} := by
  have hj := stepOffset_mem_Icc hα hβ ht
  set k := stepIndex α β t
  set j := stepOffset α β t
  have ht_eq : t = (k : ℝ) * (α + β) + j := (stepIndex_mul_add_stepOffset α β t).symm
  rcases lt_or_eq_of_le hj.2 with hlt | heq
  · rw [ht_eq, forwardJump_of_lt hα hβ k ⟨hj.1, hlt⟩, ← ht_eq]
    symm
    refine csInf_eq_of_forall_ge_of_forall_gt_exists_lt ?_ ?_ ?_
    · refine ⟨(k : ℝ) * (α + β) + α, mem_timeScale_of_mem_Icc k ⟨hα.le, le_rfl⟩, ?_⟩
      linarith
    · intro s hs
      exact hs.2.le
    · intro w hw
      let s := min ((t + w) / 2) ((k : ℝ) * (α + β) + α)
      refine ⟨s, ⟨?_, ?_⟩, ?_⟩
      · have hs_ge : (k : ℝ) * (α + β) + j ≤ s := by
          simp only [s, le_min_iff]
          exact ⟨by linarith, by linarith⟩
        have hs_le : s ≤ (k : ℝ) * (α + β) + α := min_le_right _ _
        exact Set.mem_iUnion.mpr ⟨k, by linarith [hj.1], hs_le⟩
      · simp only [s, lt_min_iff]
        exact ⟨by linarith, by linarith⟩
      · exact (min_le_left _ _).trans_lt (by linarith)
  · rw [ht_eq, heq, forwardJump_of_right_endpoint hα hβ k]
    symm
    refine IsLeast.csInf_eq ⟨⟨?_, ?_⟩, ?_⟩
    · exact mul_period_mem_timeScale hα.le (k + 1)
    · push_cast; linarith
    · intro s ⟨hsT, hts⟩
      rcases Set.mem_iUnion.mp hsT with ⟨m, hm1, hm2⟩
      by_contra hlt_s
      push Not at hlt_s
      have hmk : m ≤ k := by
        by_contra hgt
        push Not at hgt
        have hkm : ((k + 1 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast hgt
        have : ((k + 1 : ℕ) : ℝ) * (α + β) ≤ (m : ℝ) * (α + β) :=
          mul_le_mul_of_nonneg_right hkm (by linarith)
        linarith
      have hmk_cast : (m : ℝ) ≤ (k : ℝ) := by exact_mod_cast hmk
      have : (m : ℝ) * (α + β) + α ≤ (k : ℝ) * (α + β) + α := by nlinarith
      linarith

/-- Backward jump operator `ρ(t)` on `ℙ_{α, β}`, equal to `t - β` at positive left-scattered
endpoints `k (α + β)` (`k ≥ 1`) and `t` elsewhere. -/
noncomputable def backwardJump (α β t : ℝ) : ℝ :=
  if 0 < t ∧ stepOffset α β t = 0 then t - β else t

theorem backwardJump_def (α β t : ℝ) :
    backwardJump α β t = if 0 < t ∧ stepOffset α β t = 0 then t - β else t := by rfl

@[simp, grind =]
theorem backwardJump_zero (α β : ℝ) : backwardJump α β 0 = 0 := by
  simp [backwardJump]

/-- On `(k (α + β), k (α + β) + α]`, `backwardJump α β` fixes points (`t` is left-dense). -/
theorem backwardJump_of_pos_offset {α β j : ℝ} (hα : 0 < α) (hβ : 0 < β) (k : ℕ)
    (hj : j ∈ Set.Ioc 0 α) :
    backwardJump α β ((k : ℝ) * (α + β) + j) = (k : ℝ) * (α + β) + j := by
  have hjIcc : j ∈ Set.Icc 0 α := Set.Ioc_subset_Icc_self hj
  rw [backwardJump, stepOffset_add_offset hα hβ k hjIcc,
    ite_eq_right (by intro h; linarith [hj.1])]

/-- At left-scattered endpoints `k (α + β)` with `1 ≤ k`, `backwardJump α β` jumps back across the
gap to `k (α + β) - β`. -/
theorem backwardJump_of_left_endpoint {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) {k : ℕ} (hk : 1 ≤ k) :
    backwardJump α β ((k : ℝ) * (α + β)) = (k : ℝ) * (α + β) - β := by
  have hkpos : 0 < (k : ℝ) * (α + β) := by
    have : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
    positivity
  rw [backwardJump, stepOffset_mul_period hα hβ k, ite_eq_left ⟨hkpos, rfl⟩]

/-- Alternative form `(k - 1) (α + β) + α` of `backwardJump` at `k (α + β)` for `1 ≤ k`. -/
theorem backwardJump_of_left_endpoint_pred {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) {k : ℕ}
    (hk : 1 ≤ k) :
    backwardJump α β ((k : ℝ) * (α + β)) = ((k - 1 : ℕ) : ℝ) * (α + β) + α := by
  rw [backwardJump_of_left_endpoint hα hβ hk, Nat.cast_sub hk]
  push_cast
  ring

/-- `backwardJump α β` maps `timeScale α β` into itself. -/
theorem backwardJump_mem_timeScale {α β t : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (ht : t ∈ timeScale α β) : backwardJump α β t ∈ timeScale α β := by
  by_cases hcond : 0 < t ∧ stepOffset α β t = 0
  · obtain ⟨htpos, hj0⟩ := hcond
    set k := stepIndex α β t
    have ht_eq : t = (k : ℝ) * (α + β) := by
      have := (stepIndex_mul_add_stepOffset α β t).symm
      linarith
    have hk : 1 ≤ k := by
      by_contra hk0
      have hkeq : k = 0 := by omega
      rw [hkeq] at ht_eq
      simp at ht_eq
      linarith
    rw [ht_eq, backwardJump_of_left_endpoint_pred hα hβ hk]
    exact mem_timeScale_of_mem_Icc (k - 1) ⟨hα.le, le_rfl⟩
  · rw [backwardJump, ite_eq_right hcond]
    exact ht

/-- Equivalence with Hilger's supremum definition `ρ(t) = sup {s ∈ ℙ_{α, β} | s < t}` for
`0 < t`. -/
theorem backwardJump_eq_sSup {α β t : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (ht : t ∈ timeScale α β) (htpos : 0 < t) :
    backwardJump α β t = sSup {s ∈ timeScale α β | s < t} := by
  have hj := stepOffset_mem_Icc hα hβ ht
  set k := stepIndex α β t
  set j := stepOffset α β t
  have ht_eq : t = (k : ℝ) * (α + β) + j := (stepIndex_mul_add_stepOffset α β t).symm
  rcases eq_or_lt_of_le hj.1 with heq | hlt
  · have hk : 1 ≤ k := by
      by_contra hk0
      have hkeq : k = 0 := by omega
      rw [hkeq, ← heq] at ht_eq
      simp at ht_eq
      linarith
    have ht_eq' : t = (k : ℝ) * (α + β) := by linarith
    rw [ht_eq', backwardJump_of_left_endpoint_pred hα hβ hk]
    symm
    refine IsGreatest.csSup_eq ⟨⟨?_, ?_⟩, ?_⟩
    · exact mem_timeScale_of_mem_Icc (k - 1) ⟨hα.le, le_rfl⟩
    · rw [Nat.cast_sub hk]; push_cast; linarith
    · intro s ⟨hsT, hst⟩
      rcases Set.mem_iUnion.mp hsT with ⟨m, hm1, hm2⟩
      by_contra hgt_s
      push Not at hgt_s
      have hmk : m ≤ k - 1 := by
        by_contra hge
        push Not at hge
        have hkm : k ≤ m := by omega
        have hkm_cast : (k : ℝ) ≤ (m : ℝ) := by exact_mod_cast hkm
        have : (k : ℝ) * (α + β) ≤ (m : ℝ) * (α + β) :=
          mul_le_mul_of_nonneg_right hkm_cast (by linarith)
        linarith
      have hmk_cast : (m : ℝ) ≤ ((k - 1 : ℕ) : ℝ) := by exact_mod_cast hmk
      have : (m : ℝ) * (α + β) + α ≤ ((k - 1 : ℕ) : ℝ) * (α + β) + α := by nlinarith
      linarith
  · rw [ht_eq, backwardJump_of_pos_offset hα hβ k ⟨hlt, hj.2⟩, ← ht_eq]
    symm
    refine csSup_eq_of_forall_le_of_forall_lt_exists_gt ?_ ?_ ?_
    · refine ⟨(k : ℝ) * (α + β), mul_period_mem_timeScale hα.le k, ?_⟩
      linarith
    · intro s hs
      exact hs.2.le
    · intro w hw
      let s := max ((w + t) / 2) ((k : ℝ) * (α + β))
      refine ⟨s, ⟨?_, ?_⟩, ?_⟩
      · have hs_ge : (k : ℝ) * (α + β) ≤ s := le_max_right _ _
        have hs_le : s ≤ (k : ℝ) * (α + β) + α := by
          simp only [s, max_le_iff]
          exact ⟨by linarith [hj.2], by linarith⟩
        exact Set.mem_iUnion.mpr ⟨k, hs_ge, hs_le⟩
      · simp only [s, max_lt_iff]
        exact ⟨by linarith, by linarith⟩
      · exact lt_of_lt_of_le (by linarith) (le_max_left _ _)

end Papers.arxiv_2606_02635
