module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Debojjal Bagchi, Stephen D. Boyles,
   "Spectral analysis of the logit mapping and implications for stochastic user equilibrium
   algorithms", arXiv:2605.21843 (v2), https://arxiv.org/abs/2605.21843v2. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_21843.MSAConvergence

import PaperLib.NumericalAnalysis.NonlinearEquations.BanachInexactNewton
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.Nth
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-!
# Adaptive Constant Step-Size (`ACS`) Rule and Global Convergence for Logit SUE

Formalizes the Adaptive Constant Step-Size (`ACS`) schedule,
convergence under finitely many step-size resets, and global
convergence of `MSA-ACS` from any feasible initial path flow
in Lean under standard Lean axioms.

## Main declarations

- **Adaptive Constant Step-Size (`ACS`)**: `acsStepUpdate`, `acsIter`, `acsStepSize`,
  `acsReset`, `acsReset_iff_div_lt`, `acsIter_eq_msaIter`, `acsStepSize_of_le`,
  `acsStepSize_of_acsReset`, `acsStepSize_of_not_acsReset`, `acsStepSize_bounds_and_antitone`,
  `isFeasible_acsIter` (in `Papers.arxiv_2605_21843.LogitNetwork`).
- **Finite-reset and global convergence**: `tendsto_gap_zero_of_finite_acsReset`,
  `tendsto_of_eventually_no_acsReset`, `acs_global_convergence`.

## Source correspondence

- `assignment_paper.tex` (`arXiv:2605.21843v2`):
  - `\label{alg:4_stepsize}`: `acsStepUpdate`, `acsIter`, `acsStepSize`, `acsReset`,
    `acsReset_iff_div_lt`, `acsIter_eq_msaIter`, `acsStepSize_bounds_and_antitone`,
    `isFeasible_acsIter`.
  - `\label{lem:finite_resets}`: `tendsto_gap_zero_of_finite_acsReset`,
    `tendsto_of_eventually_no_acsReset`.
  - `\label{thm:global_convergence}`: `acs_global_convergence`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2605_21843.LogitNetwork

open Filter Set
open scoped Topology

variable {L OD P : Type*} [Fintype L] [DecidableEq L] [Fintype OD] [DecidableEq OD]
  [Fintype P] [DecidableEq P]

/-! ### Adaptive Constant Step-Size (`ACS`) Rule and Global Convergence -/

/-- Single-iteration Adaptive Constant Step-Size (`ACS`) update: returns `1 / (k + 1)` during the
initial harmonic phase `k + 1 ≤ I_s` and whenever the relative gap reduction falls below `ε`
(`gOld - gNew < ε * gOld`), and holds the previous step size `sPrev` constant otherwise. -/
noncomputable def acsStepUpdate (I_s : ℕ) (ε : ℝ) (k : ℕ) (gOld gNew sPrev : ℝ) : ℝ :=
  if k + 1 ≤ I_s then 1 / ((k : ℝ) + 1)
  else if gOld - gNew < ε * gOld then 1 / ((k : ℝ) + 1)
  else sPrev

lemma acsStepUpdate_def (I_s : ℕ) (ε : ℝ) (k : ℕ) (gOld gNew sPrev : ℝ) :
    acsStepUpdate I_s ε k gOld gNew sPrev =
      if k + 1 ≤ I_s then 1 / ((k : ℝ) + 1)
      else if gOld - gNew < ε * gOld then 1 / ((k : ℝ) + 1)
      else sPrev := by rfl

private noncomputable def acsPrefix (N : LogitNetwork L OD P) (g : EuclideanSpace ℝ P → ℝ)
    (I_s q : ℕ) (ε : ℝ) (h₀ : EuclideanSpace ℝ P) : ℕ → ℕ → EuclideanSpace ℝ P × ℝ
  | 0, _ => (h₀, acsStepUpdate I_s ε 0 (g h₀) (g h₀) 1)
  | k + 1, m =>
    let prev := acsPrefix N g I_s q ε h₀ k
    let hNext := N.msaStep (prev k).2 (prev k).1
    let hAt : ℕ → EuclideanSpace ℝ P := fun j ↦ if j = k + 1 then hNext else (prev j).1
    let sNext := acsStepUpdate I_s ε (k + 1) (g (hAt (k + 1 - (q - 1)))) (g hNext) (prev k).2
    if m = k + 1 then (hNext, sNext) else prev m

private lemma acsPrefix_zero (N : LogitNetwork L OD P) (g : EuclideanSpace ℝ P → ℝ)
    (I_s q : ℕ) (ε : ℝ) (h₀ : EuclideanSpace ℝ P) (m : ℕ) :
    acsPrefix N g I_s q ε h₀ 0 m = (h₀, acsStepUpdate I_s ε 0 (g h₀) (g h₀) 1) := rfl

private lemma acsPrefix_succ (N : LogitNetwork L OD P) (g : EuclideanSpace ℝ P → ℝ)
    (I_s q : ℕ) (ε : ℝ) (h₀ : EuclideanSpace ℝ P) (k m : ℕ) :
    acsPrefix N g I_s q ε h₀ (k + 1) m =
      let prev := acsPrefix N g I_s q ε h₀ k
      let hNext := N.msaStep (prev k).2 (prev k).1
      let hAt : ℕ → EuclideanSpace ℝ P := fun j ↦ if j = k + 1 then hNext else (prev j).1
      let sNext := acsStepUpdate I_s ε (k + 1) (g (hAt (k + 1 - (q - 1)))) (g hNext) (prev k).2
      if m = k + 1 then (hNext, sNext) else prev m := rfl

private lemma acsPrefix_eq_of_le (N : LogitNetwork L OD P) (g : EuclideanSpace ℝ P → ℝ)
    (I_s q : ℕ) (ε : ℝ) (h₀ : EuclideanSpace ℝ P) {m k : ℕ} (hmk : m ≤ k) :
    acsPrefix N g I_s q ε h₀ k m = acsPrefix N g I_s q ε h₀ m m := by
  induction k with
  | zero => obtain rfl : m = 0 := Nat.eq_zero_of_le_zero hmk; rfl
  | succ k ih =>
    rcases eq_or_lt_of_le hmk with rfl | hlt
    · rfl
    · rw [acsPrefix_succ, ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.ne_of_lt hlt)]
      exact ih (Nat.lt_succ_iff.mp hlt)

/-- Path flow iterate sequence `h_k` generated by `MSA-ACS` with gap function `g`, initial
harmonic phase length `I_s`, FIFO window length `q`, and relative reduction threshold `ε`. -/
noncomputable def acsIter (N : LogitNetwork L OD P) (g : EuclideanSpace ℝ P → ℝ)
    (I_s q : ℕ) (ε : ℝ) (h₀ : EuclideanSpace ℝ P) (k : ℕ) : EuclideanSpace ℝ P :=
  (acsPrefix N g I_s q ε h₀ k k).1

/-- Adaptive step-size sequence `s_k` generated by `ACS` alongside `N.acsIter`. -/
noncomputable def acsStepSize (N : LogitNetwork L OD P) (g : EuclideanSpace ℝ P → ℝ)
    (I_s q : ℕ) (ε : ℝ) (h₀ : EuclideanSpace ℝ P) (k : ℕ) : ℝ :=
  (acsPrefix N g I_s q ε h₀ k k).2

/-- Reset event at 0-based iteration `k` (`k + 1 > I_s`) in `MSA-ACS`: triggers when the gap over
the last `q` iterates fails to decrease by relative fraction `ε`. -/
def acsReset (N : LogitNetwork L OD P) (g : EuclideanSpace ℝ P → ℝ)
    (I_s q : ℕ) (ε : ℝ) (h₀ : EuclideanSpace ℝ P) (k : ℕ) : Prop :=
  I_s < k + 1 ∧
    g (N.acsIter g I_s q ε h₀ (k - (q - 1))) - g (N.acsIter g I_s q ε h₀ k) <
      ε * g (N.acsIter g I_s q ε h₀ (k - (q - 1)))

lemma acsReset_def (N : LogitNetwork L OD P) (g : EuclideanSpace ℝ P → ℝ)
    (I_s q : ℕ) (ε : ℝ) (h₀ : EuclideanSpace ℝ P) (k : ℕ) :
    N.acsReset g I_s q ε h₀ k =
      (I_s < k + 1 ∧
        g (N.acsIter g I_s q ε h₀ (k - (q - 1))) - g (N.acsIter g I_s q ε h₀ k) <
          ε * g (N.acsIter g I_s q ε h₀ (k - (q - 1)))) := by rfl

@[simp, grind =]
lemma acsReset_iff (N : LogitNetwork L OD P) (g : EuclideanSpace ℝ P → ℝ)
    (I_s q : ℕ) (ε : ℝ) (h₀ : EuclideanSpace ℝ P) (k : ℕ) :
    N.acsReset g I_s q ε h₀ k ↔
      I_s < k + 1 ∧
        g (N.acsIter g I_s q ε h₀ (k - (q - 1))) - g (N.acsIter g I_s q ε h₀ k) <
          ε * g (N.acsIter g I_s q ε h₀ (k - (q - 1))) := by rfl

/-- Equivalence of `N.acsReset` with the quotient condition `(gOld - gNew) / gOld < ε` whenever
`0 < gOld`. -/
theorem acsReset_iff_div_lt (N : LogitNetwork L OD P) (g : EuclideanSpace ℝ P → ℝ)
    (I_s q : ℕ) (ε : ℝ) (h₀ : EuclideanSpace ℝ P) (k : ℕ)
    (hg_pos : 0 < g (N.acsIter g I_s q ε h₀ (k - (q - 1)))) :
    N.acsReset g I_s q ε h₀ k ↔
      I_s < k + 1 ∧
        (g (N.acsIter g I_s q ε h₀ (k - (q - 1))) - g (N.acsIter g I_s q ε h₀ k)) /
          g (N.acsIter g I_s q ε h₀ (k - (q - 1))) < ε := by
  rw [acsReset_iff, div_lt_iff₀ hg_pos]

@[simp, grind =]
lemma acsIter_zero (N : LogitNetwork L OD P) (g : EuclideanSpace ℝ P → ℝ)
    (I_s q : ℕ) (ε : ℝ) (h₀ : EuclideanSpace ℝ P) :
    N.acsIter g I_s q ε h₀ 0 = h₀ := by rfl

@[simp, grind =]
lemma acsIter_succ (N : LogitNetwork L OD P) (g : EuclideanSpace ℝ P → ℝ)
    (I_s q : ℕ) (ε : ℝ) (h₀ : EuclideanSpace ℝ P) (k : ℕ) :
    N.acsIter g I_s q ε h₀ (k + 1) =
      N.msaStep (N.acsStepSize g I_s q ε h₀ k) (N.acsIter g I_s q ε h₀ k) := by
  simp [acsIter, acsStepSize, acsPrefix_succ]

/-- `N.acsIter` coincides with `N.msaIter` driven by `N.acsStepSize`. -/
theorem acsIter_eq_msaIter (N : LogitNetwork L OD P) (g : EuclideanSpace ℝ P → ℝ)
    (I_s q : ℕ) (ε : ℝ) (h₀ : EuclideanSpace ℝ P) :
    N.acsIter g I_s q ε h₀ = N.msaIter (N.acsStepSize g I_s q ε h₀) h₀ := by
  ext1 k
  induction k with
  | zero => rw [acsIter_zero, msaIter_zero]
  | succ k ih => rw [acsIter_succ, msaIter_succ, ih]

lemma acsStepSize_zero (N : LogitNetwork L OD P) (g : EuclideanSpace ℝ P → ℝ)
    (I_s q : ℕ) (ε : ℝ) (h₀ : EuclideanSpace ℝ P) :
    N.acsStepSize g I_s q ε h₀ 0 = acsStepUpdate I_s ε 0 (g h₀) (g h₀) 1 := by rfl

lemma acsStepSize_succ (N : LogitNetwork L OD P) (g : EuclideanSpace ℝ P → ℝ)
    (I_s q : ℕ) (ε : ℝ) (h₀ : EuclideanSpace ℝ P) (k : ℕ) :
    N.acsStepSize g I_s q ε h₀ (k + 1) =
      acsStepUpdate I_s ε (k + 1)
        (g (N.acsIter g I_s q ε h₀ (k + 1 - (q - 1))))
        (g (N.acsIter g I_s q ε h₀ (k + 1)))
        (N.acsStepSize g I_s q ε h₀ k) := by
  rw [acsStepSize, acsPrefix_succ]
  simp only [↓reduceIte]
  rw [show (acsPrefix N g I_s q ε h₀ k k).2 = N.acsStepSize g I_s q ε h₀ k from rfl,
    show N.msaStep (N.acsStepSize g I_s q ε h₀ k) (acsPrefix N g I_s q ε h₀ k k).1 =
      N.acsIter g I_s q ε h₀ (k + 1) from (N.acsIter_succ g I_s q ε h₀ k).symm]
  congr 2
  rcases eq_or_lt_of_le (Nat.sub_le (k + 1) (q - 1)) with hj_eq | hj_lt
  · rw [hj_eq, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.ne_of_lt hj_lt),
      acsPrefix_eq_of_le N g I_s q ε h₀ (Nat.lt_succ_iff.mp hj_lt)]
    rfl

/-- During the initial harmonic phase `k + 1 ≤ I_s`, `N.acsStepSize` equals `1 / (k + 1)`. -/
theorem acsStepSize_of_le (N : LogitNetwork L OD P) (g : EuclideanSpace ℝ P → ℝ)
    (I_s q : ℕ) (ε : ℝ) (h₀ : EuclideanSpace ℝ P) {k : ℕ} (hk : k + 1 ≤ I_s) :
    N.acsStepSize g I_s q ε h₀ k = 1 / ((k : ℝ) + 1) := by
  cases k with
  | zero => simp [acsStepSize_zero, acsStepUpdate, hk]
  | succ m => rw [acsStepSize_succ, acsStepUpdate_def, ite_eq_left_iff.mpr fun h ↦ absurd hk h]

/-- Whenever `N.acsReset` triggers at step `k`, `N.acsStepSize` resets to `1 / (k + 1)`. -/
theorem acsStepSize_of_acsReset (N : LogitNetwork L OD P) (g : EuclideanSpace ℝ P → ℝ)
    (I_s q : ℕ) (ε : ℝ) (h₀ : EuclideanSpace ℝ P) {k : ℕ}
    (hres : N.acsReset g I_s q ε h₀ k) :
    N.acsStepSize g I_s q ε h₀ k = 1 / ((k : ℝ) + 1) := by
  rcases hres with ⟨hgt, hlt⟩
  cases k with
  | zero =>
    have hnot : ¬ (0 + 1 ≤ I_s) := not_le_of_gt hgt
    simp only [Nat.zero_sub, acsIter_zero] at hlt
    rw [acsStepSize_zero, acsStepUpdate_def, ite_eq_right_iff.mpr fun h ↦ absurd h hnot,
      ite_eq_left_iff.mpr fun h ↦ absurd hlt h]
  | succ m =>
    have hnot : ¬ (m + 1 + 1 ≤ I_s) := not_le_of_gt hgt
    rw [acsStepSize_succ, acsStepUpdate_def, ite_eq_right_iff.mpr fun h ↦ absurd h hnot,
      ite_eq_left_iff.mpr fun h ↦ absurd hlt h]

/-- After the initial phase (`I_s < k + 2`), if `N.acsReset` does not trigger at `k + 1`, the step
size is held constant: `s (k + 1) = s k`. -/
theorem acsStepSize_of_not_acsReset (N : LogitNetwork L OD P) (g : EuclideanSpace ℝ P → ℝ)
    (I_s q : ℕ) (ε : ℝ) (h₀ : EuclideanSpace ℝ P) {k : ℕ}
    (hgt : I_s < k + 1 + 1) (hno : ¬ N.acsReset g I_s q ε h₀ (k + 1)) :
    N.acsStepSize g I_s q ε h₀ (k + 1) = N.acsStepSize g I_s q ε h₀ k := by
  have hnot_le : ¬ (k + 1 + 1 ≤ I_s) := not_le_of_gt hgt
  have hnot_lt : ¬ (g (N.acsIter g I_s q ε h₀ (k + 1 - (q - 1))) -
      g (N.acsIter g I_s q ε h₀ (k + 1)) <
      ε * g (N.acsIter g I_s q ε h₀ (k + 1 - (q - 1)))) :=
    fun hlt ↦ hno ⟨hgt, hlt⟩
  rw [acsStepSize_succ, acsStepUpdate_def, ite_eq_right_iff.mpr fun h ↦ absurd h hnot_le,
    ite_eq_right_iff.mpr fun h ↦ absurd h hnot_lt]

/-- For `1 ≤ I_s`, `N.acsStepSize` satisfies `1 / (k + 1) ≤ s k ≤ 1` and is antitone. -/
theorem acsStepSize_bounds_and_antitone (N : LogitNetwork L OD P) (g : EuclideanSpace ℝ P → ℝ)
    {I_s : ℕ} (hIs : 1 ≤ I_s) (q : ℕ) (ε : ℝ) (h₀ : EuclideanSpace ℝ P) :
    (∀ k : ℕ, 1 / ((k : ℝ) + 1) ≤ N.acsStepSize g I_s q ε h₀ k ∧
      N.acsStepSize g I_s q ε h₀ k ≤ 1) ∧
      Antitone (N.acsStepSize g I_s q ε h₀) := by
  set s := N.acsStepSize g I_s q ε h₀
  have hstep : ∀ k : ℕ, (1 / ((k : ℝ) + 1) ≤ s k ∧ s k ≤ 1) ∧ (∀ m < k, s k ≤ s m) := by
    intro k
    induction k with
    | zero =>
      have hs0 : s 0 = 1 := by simpa using N.acsStepSize_of_le g I_s q ε h₀ hIs
      exact ⟨⟨by simp [hs0], by simp [hs0]⟩, fun _ hm ↦ absurd hm (Nat.not_lt_zero _)⟩
    | succ k ih =>
      have hrec_le : 1 / (((k + 1 : ℕ) : ℝ) + 1) ≤ 1 / ((k : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) (by push_cast; linarith)
      have hnext : s (k + 1) = 1 / (((k + 1 : ℕ) : ℝ) + 1) ∨ s (k + 1) = s k := by
        by_cases hle : k + 1 + 1 ≤ I_s
        · exact Or.inl (N.acsStepSize_of_le g I_s q ε h₀ hle)
        · by_cases hres : N.acsReset g I_s q ε h₀ (k + 1)
          · exact Or.inl (N.acsStepSize_of_acsReset g I_s q ε h₀ hres)
          · exact Or.inr (N.acsStepSize_of_not_acsReset g I_s q ε h₀ (lt_of_not_ge hle) hres)
      have hsk1_le_sk : s (k + 1) ≤ s k :=
        hnext.elim (fun h1 ↦ h1.le.trans (hrec_le.trans ih.1.1)) (fun h2 ↦ h2.le)
      refine ⟨⟨hnext.elim (fun h1 ↦ h1.ge)
        (fun h2 ↦ (hrec_le.trans ih.1.1).trans h2.symm.le),
        hsk1_le_sk.trans ih.1.2⟩, fun m hm ↦ ?_⟩
      rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hm) with rfl | hlt
      · exact hsk1_le_sk
      · exact hsk1_le_sk.trans (ih.2 m hlt)
  refine ⟨fun k ↦ (hstep k).1, fun a b hab ↦ ?_⟩
  rcases eq_or_lt_of_le hab with rfl | hlt
  · exact le_rfl
  · exact (hstep b).2 a hlt

/-- Every `MSA-ACS` iterate remains in `N.feasibleSet` when `h₀ ∈ N.feasibleSet` and `1 ≤ I_s`. -/
theorem isFeasible_acsIter (N : LogitNetwork L OD P) (g : EuclideanSpace ℝ P → ℝ)
    {I_s : ℕ} (hIs : 1 ≤ I_s) (q : ℕ) (ε : ℝ) {h₀ : EuclideanSpace ℝ P}
    (hh₀ : h₀ ∈ N.feasibleSet) (k : ℕ) :
    N.acsIter g I_s q ε h₀ k ∈ N.feasibleSet := by
  rw [acsIter_eq_msaIter]
  have hb := (N.acsStepSize_bounds_and_antitone g hIs q ε h₀).1
  exact N.isFeasible_msaIter hh₀
    (fun j ↦ ⟨(div_pos one_pos (by positivity)).le.trans (hb j).1, (hb j).2⟩) k

/-- Under finitely many `ACS` resets with `1 < q` and `ε ∈ (0, 1)`, any nonnegative gap sequence
`g (N.acsIter g I_s q ε h₀ k)` converges to `0`. -/
theorem tendsto_gap_zero_of_finite_acsReset (N : LogitNetwork L OD P)
    (g : EuclideanSpace ℝ P → ℝ) {I_s q : ℕ} (hq : 1 < q) {ε : ℝ}
    (hε : ε ∈ Set.Ioo (0 : ℝ) 1) (h₀ : EuclideanSpace ℝ P)
    (hg_nn : ∀ k : ℕ, 0 ≤ g (N.acsIter g I_s q ε h₀ k))
    (hfin : {k : ℕ | N.acsReset g I_s q ε h₀ k}.Finite) :
    Tendsto (fun k ↦ g (N.acsIter g I_s q ε h₀ k)) atTop (𝓝 0) := by
  set h := N.acsIter g I_s q ε h₀
  obtain ⟨B₁, hB₁⟩ := hfin.bddAbove
  let K₁ : ℕ := B₁ + 1
  have hK₁ : ∀ k ≥ K₁, ¬ N.acsReset g I_s q ε h₀ k := fun k hk hres ↦
    not_lt_of_ge (hB₁ hres) (Nat.lt_of_succ_le hk)
  let d : ℕ := q - 1
  have hd_pos : 0 < d := Nat.sub_pos_of_lt hq
  let K₀ : ℕ := max K₁ (max I_s d)
  have hdecay : ∀ k ≥ K₀, g (h k) ≤ (1 - ε) * g (h (k - d)) := fun k hk ↦ by
    have hno := hK₁ k ((le_max_left _ _).trans hk)
    have hk_Is : I_s < k + 1 :=
      Nat.lt_succ_of_le (((le_max_left I_s d).trans (le_max_right _ _)).trans hk)
    have hge : ¬ (g (h (k - d)) - g (h k) < ε * g (h (k - d))) := fun hlt ↦ hno ⟨hk_Is, hlt⟩
    linarith [not_lt.mp hge]
  let M : ℝ := ∑ j ∈ Finset.range (K₀ + d), g (h j)
  have h1ε_nn : 0 ≤ 1 - ε := sub_nonneg.mpr hε.2.le
  have h1ε_lt : 1 - ε < 1 := sub_lt_self 1 hε.1
  have hstep_pow : ∀ (m r : ℕ), r < d → g (h (K₀ + r + m * d)) ≤ (1 - ε) ^ m * M := by
    intro m r hr
    induction m with
    | zero =>
      simpa using Finset.single_le_sum (fun j _ ↦ hg_nn j)
        (Finset.mem_range.mpr (Nat.add_lt_add_left hr K₀))
    | succ m ih =>
      have hk_ge : K₀ ≤ K₀ + r + (m + 1) * d :=
        (Nat.le_add_right K₀ r).trans (Nat.le_add_right _ _)
      have hsub_eq : K₀ + r + (m + 1) * d - d = K₀ + r + m * d := by
        rw [Nat.succ_mul, ← Nat.add_assoc, Nat.add_sub_cancel]
      calc g (h (K₀ + r + (m + 1) * d))
          ≤ (1 - ε) * g (h (K₀ + r + (m + 1) * d - d)) := hdecay _ hk_ge
        _ = (1 - ε) * g (h (K₀ + r + m * d)) := by rw [hsub_eq]
        _ ≤ (1 - ε) * ((1 - ε) ^ m * M) := mul_le_mul_of_nonneg_left ih h1ε_nn
        _ = (1 - ε) ^ (m + 1) * M := by rw [pow_succ', mul_assoc]
  have hdiv_top : Tendsto (fun k : ℕ ↦ (k - K₀) / d) atTop atTop := by
    rw [tendsto_atTop_atTop]
    exact fun B ↦ ⟨K₀ + B * d, fun k hk ↦
      (Nat.mul_div_cancel B hd_pos) ▸ Nat.div_le_div_right (Nat.le_sub_of_add_le' hk)⟩
  have hpow_zero : Tendsto (fun k : ℕ ↦ (1 - ε) ^ ((k - K₀) / d) * M) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one h1ε_nn h1ε_lt).comp hdiv_top |>.mul_const M
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hpow_zero
    (Eventually.of_forall hg_nn) ?_
  filter_upwards [eventually_ge_atTop K₀] with k hk
  have hdm : (k - K₀) % d + (k - K₀) / d * d = k - K₀ := by
    rw [mul_comm]; exact Nat.mod_add_div (k - K₀) d
  have hk_eq : k = K₀ + (k - K₀) % d + (k - K₀) / d * d := by omega
  conv_lhs => rw [hk_eq]
  exact hstep_pow ((k - K₀) / d) ((k - K₀) % d) (Nat.mod_lt _ hd_pos)

/-- **Convergence of `MSA-ACS` under finitely many resets**: if `1 ≤ I_s`, `1 < q`,
`ε ∈ Set.Ioo 0 1`, `h₀ ∈ N.feasibleSet`, and the continuous nonnegative gap function `g` vanishes
on `N.feasibleSet` solely at `hHat`, then finitely many triggers of `N.acsReset` imply
`Tendsto (N.acsIter g I_s q ε h₀) atTop (𝓝 hHat)`. -/
theorem tendsto_of_eventually_no_acsReset (N : LogitNetwork L OD P)
    {hHat : EuclideanSpace ℝ P}
    {g : EuclideanSpace ℝ P → ℝ}
    (hg_nonneg : ∀ h ∈ N.feasibleSet, 0 ≤ g h)
    (hg_zero : ∀ h ∈ N.feasibleSet, g h = 0 ↔ h = hHat)
    (hg_cont : ContinuousOn g N.feasibleSet)
    {I_s q : ℕ} (hIs : 1 ≤ I_s) (hq : 1 < q) {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1)
    {h₀ : EuclideanSpace ℝ P} (hh₀ : h₀ ∈ N.feasibleSet)
    (hfin : {k : ℕ | N.acsReset g I_s q ε h₀ k}.Finite) :
    Tendsto (N.acsIter g I_s q ε h₀) atTop (𝓝 hHat) := by
  set h := N.acsIter g I_s q ε h₀
  have hfeas : ∀ k : ℕ, h k ∈ N.feasibleSet := fun k ↦ N.isFeasible_acsIter g hIs q ε hh₀ k
  have hgap_zero := N.tendsto_gap_zero_of_finite_acsReset g hq hε h₀
    (fun k ↦ hg_nonneg (h k) (hfeas k)) hfin
  refine N.isCompact_feasibleSet.tendsto_nhds_of_unique_mapClusterPt
    (Eventually.of_forall hfeas) fun z hz hclus ↦ ?_
  exact (hg_zero z hz).mp (eq_of_mapClusterPt_continuousOn hfeas hz hg_cont hgap_zero hclus)

/-- **Global convergence of `MSA-ACS`**: for any `1 < I_s`, `1 < q`, `ε ∈ Set.Ioo 0 1`, any initial
feasible path flow `h₀ ∈ N.feasibleSet`, and any continuous nonnegative gap function `g` on
`N.feasibleSet` vanishing solely at the logit SUE `hHat`, the `MSA-ACS` sequence
`N.acsIter g I_s q ε h₀` converges to `hHat`. -/
theorem acs_global_convergence (N : LogitNetwork L OD P) {hHat : EuclideanSpace ℝ P}
    (hhHat : N.IsLogitSUE hHat) {g : EuclideanSpace ℝ P → ℝ}
    (hg_nonneg : ∀ h ∈ N.feasibleSet, 0 ≤ g h)
    (hg_zero : ∀ h ∈ N.feasibleSet, g h = 0 ↔ h = hHat)
    (hg_cont : ContinuousOn g N.feasibleSet)
    {I_s q : ℕ} (hIs : 1 < I_s) (hq : 1 < q) {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1)
    {h₀ : EuclideanSpace ℝ P} (hh₀ : h₀ ∈ N.feasibleSet) :
    Tendsto (N.acsIter g I_s q ε h₀) atTop (𝓝 hHat) := by
  by_cases hOD : Nonempty OD
  · have : Nonempty OD := hOD
    set h := N.acsIter g I_s q ε h₀
    set s := N.acsStepSize g I_s q ε h₀
    have hIs1 : 1 ≤ I_s := hIs.le
    have hfeas : ∀ k : ℕ, h k ∈ N.feasibleSet := fun k ↦ N.isFeasible_acsIter g hIs1 q ε hh₀ k
    obtain ⟨hs_bnd, hs_anti⟩ := N.acsStepSize_bounds_and_antitone g hIs1 q ε h₀
    have hs_icc : ∀ k : ℕ, s k ∈ Set.Icc (0 : ℝ) 1 := fun k ↦
      ⟨(div_pos one_pos (by positivity)).le.trans (hs_bnd k).1, (hs_bnd k).2⟩
    by_cases hfin : {k : ℕ | N.acsReset g I_s q ε h₀ k}.Finite
    · exact N.tendsto_of_eventually_no_acsReset hg_nonneg hg_zero hg_cont hIs1 hq hε hh₀ hfin
    · have hinf : {k : ℕ | N.acsReset g I_s q ε h₀ k}.Infinite := hfin
      have hhHat_feas : hHat ∈ N.feasibleSet := hhHat.mem_feasibleSet
      obtain ⟨c₁, c₂, hc₁, hc₂, hequiv⟩ := N.exists_norm_equiv_msaAdaptedNorm hhHat_feas
      obtain ⟨K_quad, hK_nn, hstep_le⟩ := N.msaAdaptedNorm_msaStep_le hhHat
      have hsg_pos : 0 < N.msaStepBound hHat := N.msaStepBound_pos hHat
      obtain ⟨K_sg, hK_sg⟩ := exists_nat_gt (1 / N.msaStepBound hHat)
      obtain ⟨k_sg, hk_sg_mem, hk_sg_gt⟩ := hinf.exists_gt K_sg
      have hsk_le_sg : ∀ k ≥ k_sg, s k ≤ N.msaStepBound hHat := fun k hk ↦ by
        have h1 : s k_sg = 1 / ((k_sg : ℝ) + 1) :=
          N.acsStepSize_of_acsReset g I_s q ε h₀ hk_sg_mem
        have h2 : 1 / ((k_sg : ℝ) + 1) ≤ N.msaStepBound hHat := by
          rw [one_div_le (by positivity) hsg_pos]
          linarith [Nat.cast_lt (α := ℝ).mpr hk_sg_gt]
        exact (hs_anti hk).trans (h1.trans_le h2)
      rw [Metric.tendsto_atTop]
      intro ε_t hε_t
      let r_inv : ℝ := c₁ / (2 * (K_quad + 1))
      let r_rad : ℝ := min r_inv (c₁ * (ε_t / 2))
      have hr_pos : 0 < r_rad := lt_min (div_pos hc₁ (by positivity)) (mul_pos hc₁ (half_pos hε_t))
      let eSub : ∀ k : ℕ, N.demandZeroSubspace :=
        fun k ↦ ⟨h k - hHat, N.sub_mem_demandZeroSubspace (hfeas k) hhHat_feas⟩
      let eNorm : ℕ → ℝ := fun k ↦ N.msaAdaptedNorm hhHat_feas (eSub k)
      have hinv_step : ∀ k ≥ k_sg, eNorm k ≤ r_rad → eNorm (k + 1) ≤ r_rad := by
        intro k hk her
        have hnorm_k : ‖h k - hHat‖ ≤ 1 / (2 * (K_quad + 1)) := by
          have h1 : c₁ * ‖h k - hHat‖ ≤ r_inv :=
            ((hequiv (eSub k)).1).trans (her.trans (min_le_left _ _))
          exact le_of_mul_le_mul_left (h1.trans_eq (by dsimp [r_inv]; ring)) hc₁
        have hK_le : K_quad * (1 / (2 * (K_quad + 1))) ≤
            (K_quad + 1) * (1 / (2 * (K_quad + 1))) :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        have hK_half : K_quad * ‖h k - hHat‖ ≤ 1 / 2 :=
          (mul_le_mul_of_nonneg_left hnorm_k hK_nn).trans (hK_le.trans_eq (by field_simp))
        have hsk_mem : s k ∈ Set.Icc (0 : ℝ) (N.msaStepBound hHat) :=
          ⟨(hs_icc k).1, hsk_le_sg k hk⟩
        have h1 := hstep_le (hfeas k) hsk_mem
        have hfac : 1 - s k + s k * K_quad * ‖h k - hHat‖ ≤ 1 := by
          have hmul : s k * (K_quad * ‖h k - hHat‖) ≤ s k * (1 / 2) :=
            mul_le_mul_of_nonneg_left hK_half hsk_mem.1
          have hassoc : s k * K_quad * ‖h k - hHat‖ = s k * (K_quad * ‖h k - hHat‖) := mul_assoc ..
          linarith [hsk_mem.1]
        have hfeas_succ : N.msaStep (s k) (h k) ∈ N.feasibleSet :=
          N.isFeasible_msaStep (hfeas k) (hs_icc k)
        have he_succ : eNorm (k + 1) = N.msaAdaptedNorm hhHat_feas
            ⟨N.msaStep (s k) (h k) - hHat,
              N.sub_mem_demandZeroSubspace hfeas_succ hhHat_feas⟩ :=
          congrArg (N.msaAdaptedNorm hhHat_feas) (Subtype.ext (by
            change N.acsIter g I_s q ε h₀ (k + 1) - hHat = N.msaStep (s k) (h k) - hHat
            rw [N.acsIter_succ]))
        rw [he_succ]
        exact h1.trans ((mul_le_of_le_one_left
          (N.msaAdaptedNorm_nonneg hhHat_feas _) hfac).trans her)
      have hex_enter : ∃ k₀ ≥ k_sg, eNorm k₀ ≤ r_rad := by
        by_contra hnever; push Not at hnever
        let η : ℝ := r_rad / c₂
        have hη_pos : 0 < η := div_pos hr_pos hc₂
        have hnorm_gt : ∀ k ≥ k_sg, η ≤ ‖h k - hHat‖ := fun k hk ↦ by
          rw [div_le_iff₀ hc₂, mul_comm]; exact (hnever k hk).le.trans (hequiv (eSub k)).2
        let K_out : Set (EuclideanSpace ℝ P) := N.feasibleSet \ Metric.ball hHat η
        have hK_out_mem : ∀ k ≥ k_sg, h k ∈ K_out := fun k hk ↦
          ⟨hfeas k, fun hb ↦ not_lt_of_ge (hnorm_gt k hk)
            (by simpa only [Metric.mem_ball, dist_eq_norm] using hb)⟩
        obtain ⟨xMin, hxMin_mem, hxMin⟩ :=
          (N.isCompact_feasibleSet.diff Metric.isOpen_ball).exists_isMinOn
            ⟨h k_sg, hK_out_mem k_sg le_rfl⟩ (hg_cont.mono Set.sdiff_subset)
        have hg_min_pos : 0 < g xMin :=
          lt_of_le_of_ne (hg_nonneg xMin hxMin_mem.1) fun h0 ↦
            hxMin_mem.2 ((hg_zero xMin hxMin_mem.1).mp h0.symm ▸ Metric.mem_ball_self hη_pos)
        obtain ⟨xMax, _, hxMax⟩ :=
          N.isCompact_feasibleSet.exists_isMaxOn N.nonempty_feasibleSet hg_cont
        let K₂ : ℕ := max (k_sg + q) I_s
        let p : ℕ → Prop := fun k ↦ K₂ ≤ k ∧ N.acsReset g I_s q ε h₀ k
        have hp_inf : (Set.ofPred p).Infinite := by
          have hsub : ({k : ℕ | N.acsReset g I_s q ε h₀ k} \ Set.Iio K₂) ⊆ Set.ofPred p :=
            fun k hk ↦ ⟨not_lt.mp hk.2, hk.1⟩
          exact (hinf.sdiff (Set.finite_Iio K₂)).mono hsub
        let r_idx : ℕ → ℕ := Nat.nth p
        have hr_mem : ∀ j : ℕ, p (r_idx j) := Nat.nth_mem_of_infinite hp_inf
        have hr_mono : StrictMono r_idx := Nat.nth_strictMono hp_inf
        have hr_no_between : ∀ j k : ℕ, r_idx j < k → k < r_idx (j + 1) →
            ¬ N.acsReset g I_s q ε h₀ k := by
          intro j k h1 h2 hres
          have hk_p : k ∈ Set.ofPred p := ⟨(hr_mem j).1.trans h1.le, hres⟩
          rw [← Nat.range_nth_of_infinite hp_inf] at hk_p
          obtain ⟨m, rfl⟩ := hk_p
          have hjm := hr_mono.lt_iff_lt.mp h1; have hmj := hr_mono.lt_iff_lt.mp h2; omega
        let N_len : ℕ → ℕ := fun j ↦ r_idx (j + 1) - r_idx j
        have hN_pos : ∀ j : ℕ, 1 ≤ N_len j := fun j ↦
          Nat.sub_pos_of_lt (hr_mono (Nat.lt_add_one j))
        have h1ε_nn : 0 ≤ 1 - ε := sub_nonneg.mpr hε.2.le
        have h1ε_lt : 1 - ε < 1 := sub_lt_self 1 hε.1
        have hpow_zero : Tendsto (fun m : ℕ ↦ (1 - ε) ^ m * g xMax) atTop (𝓝 0) := by
          simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one h1ε_nn h1ε_lt).mul_const (g xMax)
        obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp (hpow_zero.eventually (gt_mem_nhds hg_min_pos))
        let d : ℕ := q - 1; have hd_pos : 0 < d := Nat.sub_pos_of_lt hq
        let N_max : ℕ := M₀ * d + 1
        have hN_le : ∀ j : ℕ, N_len j ≤ N_max := by
          intro j; by_contra hgt_max; push Not at hgt_max
          have hstep_m : ∀ t ≤ M₀, g (h (r_idx j + t * d)) ≤ (1 - ε) ^ t * g (h (r_idx j)) := by
            intro t ht
            induction t with
            | zero => simp
            | succ t iht =>
              have hlt1 : r_idx j < r_idx j + (t + 1) * d :=
                Nat.lt_add_of_pos_right (Nat.mul_pos (Nat.succ_pos t) hd_pos)
              have hlt2 : r_idx j + (t + 1) * d < r_idx (j + 1) := by
                have htd : (t + 1) * d ≤ M₀ * d := Nat.mul_le_mul_right d ht
                dsimp [N_len, N_max] at hgt_max; omega
              have hno := hr_no_between j _ hlt1 hlt2
              have hgt_Is : I_s < r_idx j + (t + 1) * d + 1 := by
                have := le_max_right (k_sg + q) I_s; have := (hr_mem j).1; omega
              have hge_gap : ¬ (g (h (r_idx j + (t + 1) * d - d)) -
                  g (h (r_idx j + (t + 1) * d)) < ε * g (h (r_idx j + (t + 1) * d - d))) :=
                fun hlt ↦ hno ⟨hgt_Is, hlt⟩
              have hsub_d : r_idx j + (t + 1) * d - d = r_idx j + t * d := by
                rw [Nat.succ_mul, ← Nat.add_assoc, Nat.add_sub_cancel]
              rw [hsub_d] at hge_gap
              have hdec : g (h (r_idx j + (t + 1) * d)) ≤ (1 - ε) * g (h (r_idx j + t * d)) := by
                linarith [not_lt.mp hge_gap]
              exact (hdec.trans (mul_le_mul_of_nonneg_left (iht (Nat.le_of_succ_le ht)) h1ε_nn))
                |>.trans_eq (by rw [pow_succ', mul_assoc])
          have hrj_ksg : k_sg ≤ r_idx j + M₀ * d := by
            have := le_max_left (k_sg + q) I_s; have := (hr_mem j).1; omega
          have hlo : g xMin ≤ g (h (r_idx j + M₀ * d)) := hxMin (hK_out_mem _ hrj_ksg)
          have hhi : (1 - ε) ^ M₀ * g (h (r_idx j)) ≤ (1 - ε) ^ M₀ * g xMax :=
            mul_le_mul_of_nonneg_left (hxMax (hfeas (r_idx j))) (pow_nonneg h1ε_nn M₀)
          linarith [hstep_m M₀ le_rfl, hM₀ M₀ le_rfl]
        let i_seq : ℕ → ℕ := fun j ↦ r_idx j + 1
        let s_shift : ℕ → ℝ := fun m ↦ if m = 0 then 0 else s (m - 1)
        have hi_step : ∀ j : ℕ, i_seq (j + 1) = i_seq j + N_len j := fun j ↦ by
          dsimp [i_seq, N_len]
          have hlt : r_idx j < r_idx (j + 1) := hr_mono (Nat.lt_add_one j)
          omega
        have hs_const : ∀ j k : ℕ, r_idx j ≤ k → k < r_idx (j + 1) →
            s k = 1 / ((r_idx j : ℝ) + 1) := by
          intro j k hjk1 hjk2
          obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hjk1
          induction t with
          | zero => simpa using N.acsStepSize_of_acsReset g I_s q ε h₀ (hr_mem j).2
          | succ t iht =>
            have hno := hr_no_between j (r_idx j + (t + 1))
              (Nat.lt_add_of_pos_right (Nat.succ_pos t)) hjk2
            have hgt_Is : I_s < r_idx j + t + 1 + 1 := by
              have := le_max_right (k_sg + q) I_s; have := (hr_mem j).1; omega
            have hstep_s := N.acsStepSize_of_not_acsReset g I_s q ε h₀ hgt_Is hno
            change s (r_idx j + t + 1) = s (r_idx j + t) at hstep_s
            rw [← Nat.add_assoc, hstep_s]
            exact iht (Nat.le_add_right _ _) (by omega)
        have hs_shift_phase : ∀ j m : ℕ, i_seq j ≤ m → m < i_seq (j + 1) →
            s_shift m = 1 / (i_seq j : ℝ) := by
          intro j m hm1 hm2
          have hm_ne : m ≠ 0 := by dsimp [i_seq] at hm1; omega
          obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (Nat.one_le_iff_ne_zero.mpr hm_ne)
          have hkeq : 1 + k = k + 1 := Nat.add_comm 1 k
          rw [hkeq] at hm1 hm2 ⊢
          simp only [s_shift, Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
          rw [hs_const j k (by dsimp [i_seq] at hm1; omega) (by dsimp [i_seq] at hm2; omega)]
          dsimp [i_seq]; push_cast; rfl
        obtain ⟨hsq_shift, hns_shift⟩ :=
          NumericalAnalysis.NonlinearEquations.summable_sq_of_bounded_phases
            hi_step hN_pos hN_le hs_shift_phase
        have hsq_s : Summable (fun k : ℕ ↦ s k ^ 2) := by
          have h1 := (summable_nat_add_iff (f := fun m ↦ s_shift m ^ 2) 1).mpr hsq_shift
          simpa only [s_shift, Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel] using h1
        have hns_s : ¬ Summable s := fun hsum ↦ hns_shift <| by
          rw [← summable_nat_add_iff 1]
          simpa only [s_shift, Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel] using hsum
        have htend : Tendsto h atTop (𝓝 hHat) := by
          rw [show h = N.msaIter s h₀ from N.acsIter_eq_msaIter g I_s q ε h₀]
          exact N.tendsto_msaIter_of_not_summable_of_summable_sq hhHat hh₀ hs_icc hns_s hsq_s
        obtain ⟨K_ball, hK_ball⟩ := eventually_atTop.mp
          (htend.eventually (Metric.ball_mem_nhds hHat hη_pos))
        exact (hK_out_mem (max k_sg K_ball) (le_max_left _ _)).2
          (hK_ball (max k_sg K_ball) (le_max_right _ _))
      obtain ⟨k₀, hk₀_ge, hk₀_le⟩ := hex_enter
      refine ⟨k₀, fun k hk ↦ ?_⟩
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
      have hem : ∀ n : ℕ, eNorm (k₀ + n) ≤ r_rad := fun n ↦ by
        induction n with
        | zero => simpa using hk₀_le
        | succ n ihn =>
          rw [Nat.add_succ]
          exact hinv_step (k₀ + n) (hk₀_ge.trans (Nat.le_add_right k₀ n)) ihn
      have hdist_le : c₁ * dist (h (k₀ + m)) hHat ≤ c₁ * (ε_t / 2) := by
        rw [dist_eq_norm]
        exact ((hequiv (eSub (k₀ + m))).1).trans ((hem m).trans (min_le_right _ _))
      linarith [le_of_mul_le_mul_left hdist_le hc₁]
  · have hP_empty : IsEmpty P := ⟨fun i ↦ hOD ⟨N.odOfPath i⟩⟩
    have hsub : ∀ k : ℕ, N.acsIter g I_s q ε h₀ k = hHat := fun _ ↦ Subsingleton.elim _ _
    simp [funext hsub]

end Papers.arxiv_2605_21843.LogitNetwork
