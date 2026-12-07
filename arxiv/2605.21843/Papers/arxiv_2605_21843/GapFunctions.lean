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

public import Papers.arxiv_2605_21843.AdaptiveStepSize

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Gap Functions and Boundary Behavior for Logit SUE

Formalizes the fixed-point residual gap (`residualGap`), average excess cost (`aecGap`), and
relative gap (`rgap`) metrics discussed in Section 5 of Bagchi and Boyles (`arXiv:2605.21843v2`),
proving global `MSA-ACS` convergence under `residualGap`, positive-flow continuity and finite-reset
convergence under `aecGap`, a concrete `Fin 2` zero-flow boundary divergence counterexample for
`aecGap`, and a concrete `Fin 2` positive-flow discontinuity witness for `rgap` under standard
Lean axioms.

## Main declarations

- **Fixed-point residual gap**: `residualGap`, `residualGap_nonneg`, `residualGap_eq_zero_iff`,
  `continuousOn_residualGap`, `acs_global_convergence_residualGap`
  (in `Papers.arxiv_2605_21843.LogitNetwork`).
- **Strictly positive feasible flows & Fisk partial derivatives**: `posFeasibleSet`,
  `logitMap_mem_posFeasibleSet`, `isLogitSUE_mem_posFeasibleSet`, `msaStep_mem_posFeasibleSet`,
  `acsIter_mem_posFeasibleSet`, `fiskPartialDeriv`, `hasDerivWithinAt_fiskObjective_coord`,
  `odMinFiskPartialDeriv`, `aecNumerator`.
- **Average excess cost (`AEC`) & boundary behavior**: `aecGap`, `aecGap_nonneg`,
  `aecGap_eq_zero_of_isLogitSUE`, `aecGap_eq_zero_iff_of_mem_posFeasibleSet`,
  `continuousOn_aecGap_posFeasibleSet`, `tendsto_acsIter_aecGap_of_finite_resets`,
  `aecGap_boundary_divergence_finTwo_witness`.
- **Relative gap (`RGAP`) & discontinuity**: `rgapDenominator`, `rgap`, `rgap_nonneg`,
  `rgap_eq_zero_of_isLogitSUE`, `rgap_eq_zero_iff_of_mem_posFeasibleSet`,
  `rgap_discontinuous_finTwo_witness`.

## Source correspondence

- `assignment_paper.tex` (`arXiv:2605.21843v2`):
  - `\label{sec:bound}`, `\eqref{eq:rgaap}` (lines 555–564): `residualGap`,
    `acs_global_convergence_residualGap`, `fiskPartialDeriv`, `aecGap`,
    `aecGap_eq_zero_iff_of_mem_posFeasibleSet`, `continuousOn_aecGap_posFeasibleSet`,
    `tendsto_acsIter_aecGap_of_finite_resets`, `aecGap_boundary_divergence_finTwo_witness`,
    `rgap`, `rgap_discontinuous_finTwo_witness`.

## Formalization Notes

- **Average excess cost (`AEC`) at zero-flow boundary points**: Section 5 (lines 557–560) states
  that `AEC` is continuous on feasible path flows whenever link cost functions are continuous.
  While `AEC` is continuous, nonnegative, and uniquely zero at equilibrium on strictly positive
  feasible path flows (`posFeasibleSet`), as any path flow in a multi-path positive-demand OD pair
  approaches `0⁺` along `feasibleSet`, `w_i = c_i + (1 / θ) (log h_i + 1) → -∞` drives
  `w_min^{OD} → -∞` and causes `AEC` to diverge to `+∞`
  (`aecGap_boundary_divergence_finTwo_witness`). See `README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_2605_21843.LogitNetwork

open Filter Set
open scoped Topology

variable {L OD P : Type*} [Fintype L] [DecidableEq L] [Fintype OD] [DecidableEq OD]
  [Fintype P] [DecidableEq P]

/-! ### Gap Functions (`residualGap`, `aecGap`, `rgap`) and Boundary Behavior -/

private lemma eq_zero_of_demand_zero_feasible' (N : LogitNetwork L OD P)
    {h : EuclideanSpace ℝ P} (hh : h ∈ N.feasibleSet) {i : P}
    (hd : N.demand (N.odOfPath i) = 0) : h i = 0 := by
  have hfeas := (N.mem_feasibleSet_iff h).mp hh
  have hle : h i ≤ N.demand (N.odOfPath i) := by
    rw [← hfeas.2 (N.odOfPath i), odPathFlowSum_def]
    exact Finset.single_le_sum (fun j _ ↦ hfeas.1 j)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ i, rfl⟩)
  linarith [hfeas.1 i]

/-- Fixed-point residual gap `g_res(h) = ‖L(h) - h‖`. -/
noncomputable def residualGap (N : LogitNetwork L OD P) (h : EuclideanSpace ℝ P) : ℝ :=
  ‖N.residualMap h‖

lemma residualGap_def (N : LogitNetwork L OD P) (h : EuclideanSpace ℝ P) :
    N.residualGap h = ‖N.residualMap h‖ := rfl

/-- Nonnegativity of `N.residualGap`. -/
theorem residualGap_nonneg (N : LogitNetwork L OD P) (h : EuclideanSpace ℝ P) :
    0 ≤ N.residualGap h := norm_nonneg _

/-- On `N.feasibleSet`, `N.residualGap h = 0` if and only if `N.IsLogitSUE h`. -/
theorem residualGap_eq_zero_iff (N : LogitNetwork L OD P) {h : EuclideanSpace ℝ P}
    (hh : h ∈ N.feasibleSet) : N.residualGap h = 0 ↔ N.IsLogitSUE h := by
  rw [residualGap_def, norm_eq_zero, N.isLogitSUE_iff_residualMap_eq_zero hh]

/-- `N.residualGap` is continuous on `N.feasibleSet`. -/
theorem continuousOn_residualGap (N : LogitNetwork L OD P) :
    ContinuousOn N.residualGap N.feasibleSet := N.continuousOn_residualMap.norm

/-- **Global convergence of `MSA-ACS` driven by `N.residualGap`**: from any feasible initial flow
`h₀ ∈ N.feasibleSet`, `N.acsIter N.residualGap I_s q ε h₀` converges to the unique logit SUE
`hHat`. -/
theorem acs_global_convergence_residualGap (N : LogitNetwork L OD P) {hHat : EuclideanSpace ℝ P}
    (hhHat : N.IsLogitSUE hHat) {I_s q : ℕ} (hIs : 1 < I_s) (hq : 1 < q)
    {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1) {h₀ : EuclideanSpace ℝ P} (hh₀ : h₀ ∈ N.feasibleSet) :
    Tendsto (N.acsIter N.residualGap I_s q ε h₀) atTop (𝓝 hHat) :=
  N.acs_global_convergence hhHat (fun h _ ↦ N.residualGap_nonneg h)
    (fun _ hh ↦ (N.residualGap_eq_zero_iff hh).trans
      ⟨fun hs ↦ N.eq_of_isLogitSUE hs hhHat, fun heq ↦ heq ▸ hhHat⟩)
    N.continuousOn_residualGap hIs hq hε hh₀

/-- Feasible path flows that are strictly positive on every path of every positive-demand OD
pair. -/
def posFeasibleSet (N : LogitNetwork L OD P) : Set (EuclideanSpace ℝ P) :=
  {h ∈ N.feasibleSet | ∀ i : P, 0 < N.demand (N.odOfPath i) → 0 < h i}

lemma posFeasibleSet_def (N : LogitNetwork L OD P) :
    N.posFeasibleSet = {h ∈ N.feasibleSet | ∀ i : P, 0 < N.demand (N.odOfPath i) → 0 < h i} := rfl

@[simp, grind =]
lemma mem_posFeasibleSet_iff (N : LogitNetwork L OD P) (h : EuclideanSpace ℝ P) :
    h ∈ N.posFeasibleSet ↔
      h ∈ N.feasibleSet ∧ ∀ i : P, 0 < N.demand (N.odOfPath i) → 0 < h i := Iff.rfl

/-- `N.posFeasibleSet` is contained in `N.feasibleSet`. -/
theorem posFeasibleSet_subset_feasibleSet (N : LogitNetwork L OD P) :
    N.posFeasibleSet ⊆ N.feasibleSet := fun _ hh ↦ hh.1

/-- For any feasible path flow `h`, `N.logitMap h` lies in `N.posFeasibleSet`. -/
theorem logitMap_mem_posFeasibleSet (N : LogitNetwork L OD P) {h : EuclideanSpace ℝ P}
    (hh : h ∈ N.feasibleSet) : N.logitMap h ∈ N.posFeasibleSet :=
  ⟨N.isFeasible_logitMap hh, fun i hd ↦ by
    rw [logitMap_apply, ((N.mem_feasibleSet_iff h).mp hh).2 (N.odOfPath i)]
    exact mul_pos hd (N.logitProb_pos _ i)⟩

/-- Every logit SUE path flow belongs to `N.posFeasibleSet`. -/
theorem isLogitSUE_mem_posFeasibleSet (N : LogitNetwork L OD P) {h : EuclideanSpace ℝ P}
    (hh : N.IsLogitSUE h) : h ∈ N.posFeasibleSet :=
  ⟨hh.mem_feasibleSet, fun i hd ↦ N.isLogitSUE_pos hh i hd⟩

/-- A single MSA step with `s ∈ (0, 1]` maps any feasible path flow into `N.posFeasibleSet`. -/
theorem msaStep_mem_posFeasibleSet (N : LogitNetwork L OD P) {h : EuclideanSpace ℝ P}
    (hh : h ∈ N.feasibleSet) {s : ℝ} (hs : s ∈ Set.Ioc (0 : ℝ) 1) :
    N.msaStep s h ∈ N.posFeasibleSet :=
  ⟨N.isFeasible_msaStep hh ⟨hs.1.le, hs.2⟩, fun i hd ↦ by
    rw [msaStep_apply]
    exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr hs.2) (hh.1 i))
      (mul_pos hs.1 ((N.logitMap_mem_posFeasibleSet hh).2 i hd))⟩

/-- Every positive-index `MSA-ACS` iterate (`1 ≤ k`) lies in `N.posFeasibleSet`. -/
theorem acsIter_mem_posFeasibleSet (N : LogitNetwork L OD P) (g : EuclideanSpace ℝ P → ℝ)
    {I_s : ℕ} (hIs : 1 ≤ I_s) (q : ℕ) (ε : ℝ) {h₀ : EuclideanSpace ℝ P}
    (hh₀ : h₀ ∈ N.feasibleSet) {k : ℕ} (hk : 1 ≤ k) :
    N.acsIter g I_s q ε h₀ k ∈ N.posFeasibleSet := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [Nat.add_comm 1 m, N.acsIter_succ]
  have hb := (N.acsStepSize_bounds_and_antitone g hIs q ε h₀).1 m
  exact N.msaStep_mem_posFeasibleSet (N.isFeasible_acsIter g hIs q ε hh₀ m)
    ⟨lt_of_lt_of_le (div_pos one_pos (by positivity)) hb.1, hb.2⟩

/-- First-order partial derivative `w_i(h) = C_i(h) + (1 / θ) (log h_i + 1)` of Fisk's objective
with respect to path flow `h_i`. -/
noncomputable def fiskPartialDeriv (N : LogitNetwork L OD P) (h : EuclideanSpace ℝ P) (i : P) :
    ℝ :=
  N.pathCost h i + (1 / N.theta) * (Real.log (h i) + 1)

lemma fiskPartialDeriv_def (N : LogitNetwork L OD P) (h : EuclideanSpace ℝ P) (i : P) :
    N.fiskPartialDeriv h i = N.pathCost h i + (1 / N.theta) * (Real.log (h i) + 1) := rfl

/-- At a feasible flow `h` with `0 < h i`, `N.fiskPartialDeriv h i` is the right directional
derivative (on `Set.Ici 0`) of `N.fiskObjective` along `EuclideanSpace.single i 1`. -/
theorem hasDerivWithinAt_fiskObjective_coord (N : LogitNetwork L OD P) {h : EuclideanSpace ℝ P}
    (hh : h ∈ N.feasibleSet) {i : P} (hi : 0 < h i) :
    HasDerivWithinAt (fun t : ℝ ↦ N.fiskObjective (h + t • EuclideanSpace.single i (1 : ℝ)))
      (N.fiskPartialDeriv h i) (Set.Ici (0 : ℝ)) 0 := by
  have hsingle : ∀ j : P, (EuclideanSpace.single i (1 : ℝ) : EuclideanSpace ℝ P) j =
      if j = i then 1 else 0 := fun j ↦ by
    by_cases hji : j = i <;> simp [hji]
  have hlink : ∀ l : L, HasDerivWithinAt
      (fun t : ℝ ↦ ∫ u in (0 : ℝ)..(N.linkFlow (h + t • EuclideanSpace.single i (1 : ℝ)) l),
        N.linkCost l u)
      ((if N.usesLink l i then (1 : ℝ) else 0) * N.linkCost l (N.linkFlow h l))
      (Set.Ici (0 : ℝ)) 0 := by
    intro l
    have hlf : ∀ t : ℝ, N.linkFlow (h + t • EuclideanSpace.single i (1 : ℝ)) l =
        N.linkFlow h l + t * (if N.usesLink l i then (1 : ℝ) else 0) := fun t ↦ by
      simp only [linkFlow_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hsingle,
        mul_add, Finset.sum_add_distrib]
      congr 1
      rw [Finset.sum_eq_single i
        (fun j _ hj ↦ by simp [hj])
        (fun hmem ↦ absurd (Finset.mem_univ i) hmem)]
      simp [mul_comm]
    have ha0 : 0 ≤ N.linkFlow h l := N.linkFlow_nonneg_of_isFeasible hh l
    let τExt : ℝ → ℝ := fun u ↦ N.linkCost l (max u 0)
    have hτ_cont : Continuous τExt :=
      (N.contDiffOn_linkCost l).continuousOn.comp_continuous (continuous_id.max continuous_const)
        fun u ↦ le_max_right u 0
    have hint_at : HasDerivAt (fun x : ℝ ↦ ∫ u in (0 : ℝ)..x, τExt u)
        (τExt (N.linkFlow h l))
        (N.linkFlow h l + (0 : ℝ) * (if N.usesLink l i then (1 : ℝ) else 0)) := by
      simpa only [zero_mul, add_zero] using
        (intervalIntegral.integral_hasDerivAt_right (hτ_cont.intervalIntegrable _ _)
          (hτ_cont.stronglyMeasurableAtFilter _ _) hτ_cont.continuousAt :
          HasDerivAt (fun x : ℝ ↦ ∫ u in (0 : ℝ)..x, τExt u)
            (τExt (N.linkFlow h l)) (N.linkFlow h l))
    have haff : HasDerivAt
        (fun t : ℝ ↦ N.linkFlow h l + t * (if N.usesLink l i then (1 : ℝ) else 0))
        (0 + 1 * (if N.usesLink l i then (1 : ℝ) else 0)) 0 :=
      (hasDerivAt_const (0 : ℝ) (N.linkFlow h l)).add
        ((hasDerivAt_id (0 : ℝ)).mul_const (if N.usesLink l i then (1 : ℝ) else 0))
    have hcomp_ext : HasDerivAt
        (fun t : ℝ ↦ ∫ u in (0 : ℝ)..(N.linkFlow h l +
          t * (if N.usesLink l i then (1 : ℝ) else 0)), τExt u)
        ((if N.usesLink l i then (1 : ℝ) else 0) * N.linkCost l (N.linkFlow h l)) 0 := by
      have hc := hint_at.comp (0 : ℝ) haff
      simpa only [Function.comp_def, τExt, max_eq_left ha0, zero_add, one_mul, mul_comm] using hc
    refine hcomp_ext.hasDerivWithinAt.congr (fun t ht ↦ ?_) ?_
    · have ht_nn : 0 ≤ N.linkFlow h l + t * (if N.usesLink l i then (1 : ℝ) else 0) := by
        have hcoef : 0 ≤ (if N.usesLink l i then (1 : ℝ) else 0) := by split_ifs <;> norm_num
        exact add_nonneg ha0 (mul_nonneg ht hcoef)
      rw [hlf t]
      exact intervalIntegral.integral_congr fun u hu ↦ by
        have hu0 : 0 ≤ u := (Set.uIcc_of_le ht_nn ▸ hu).1
        simp [τExt, max_eq_left hu0]
    · rw [hlf 0, zero_mul, add_zero]
      exact intervalIntegral.integral_congr fun u hu ↦ by
        have hu0 : 0 ≤ u := (Set.uIcc_of_le ha0 ▸ hu).1
        simp [τExt, max_eq_left hu0]
  have hent : HasDerivWithinAt
      (fun t : ℝ ↦ ∑ j : P, (h + t • EuclideanSpace.single i (1 : ℝ)) j *
        Real.log ((h + t • EuclideanSpace.single i (1 : ℝ)) j))
      (Real.log (h i) + 1) (Set.Ici (0 : ℝ)) 0 := by
    have hcoord : ∀ j : P, HasDerivWithinAt
        (fun t : ℝ ↦ (h + t • EuclideanSpace.single i (1 : ℝ)) j *
          Real.log ((h + t • EuclideanSpace.single i (1 : ℝ)) j))
        (if j = i then Real.log (h i) + 1 else 0) (Set.Ici (0 : ℝ)) 0 := by
      intro j
      by_cases hji : j = i
      · subst hji
        have hfun : (fun t : ℝ ↦ (h + t • EuclideanSpace.single j (1 : ℝ)) j *
            Real.log ((h + t • EuclideanSpace.single j (1 : ℝ)) j)) =
            fun t : ℝ ↦ (h j + t) * Real.log (h j + t) := by
          ext t; simp
        rw [ite_eq_left_iff.mpr fun hne ↦ absurd rfl hne, hfun]
        have h2 : HasDerivAt (fun t : ℝ ↦ h j + t) (0 + 1) 0 :=
          (hasDerivAt_const (0 : ℝ) (h j)).add (hasDerivAt_id (0 : ℝ))
        have hlog : HasDerivAt (fun t : ℝ ↦ Real.log (h j + t)) ((0 + 1) / (h j + 0)) 0 :=
          h2.log (by linarith)
        have hmul := (h2.mul hlog).hasDerivWithinAt (s := Set.Ici (0 : ℝ))
        have hderiv_eq : (0 + 1) * Real.log (h j + 0) + (h j + 0) * ((0 + 1) / (h j + 0)) =
            Real.log (h j) + 1 := by
          rw [add_zero, zero_add, one_mul]; field_simp [hi.ne']
        rwa [hderiv_eq] at hmul
      · rw [ite_eq_right_iff.mpr fun heq ↦ absurd heq hji]
        have hfun : (fun t : ℝ ↦ (h + t • EuclideanSpace.single i (1 : ℝ)) j *
            Real.log ((h + t • EuclideanSpace.single i (1 : ℝ)) j)) =
            fun _ : ℝ ↦ h j * Real.log (h j) := by
          ext t; simp [hji]
        rw [hfun]; exact hasDerivWithinAt_const _ _ _
    have hsum := HasDerivWithinAt.fun_sum fun j (_ : j ∈ Finset.univ) ↦ hcoord j
    simpa [Finset.sum_ite_eq'] using hsum
  have hsum_link := HasDerivWithinAt.fun_sum fun l (_ : l ∈ Finset.univ) ↦ hlink l
  have htot := hsum_link.fun_add (hent.const_mul (1 / N.theta))
  simpa only [fiskObjective_def, fiskPartialDeriv_def, pathCost_apply] using htot

/-- Minimum Fisk partial derivative `w_min^{OD}(h) = min_{i : od(i) = r} w_i(h)` on OD pair `r`. -/
noncomputable def odMinFiskPartialDeriv (N : LogitNetwork L OD P) (h : EuclideanSpace ℝ P)
    (r : OD) : ℝ :=
  (Finset.univ.filter fun i : P ↦ N.odOfPath i = r).inf'
    (let ⟨i, hi⟩ := N.odNonempty r; ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩)
    (N.fiskPartialDeriv h)

lemma odMinFiskPartialDeriv_def (N : LogitNetwork L OD P) (h : EuclideanSpace ℝ P) (r : OD) :
    N.odMinFiskPartialDeriv h r =
      (Finset.univ.filter fun i : P ↦ N.odOfPath i = r).inf'
        (let ⟨i, hi⟩ := N.odNonempty r; ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩)
        (N.fiskPartialDeriv h) := rfl

/-- Excess-cost numerator `∑_{r, i ∈ P_r} h_i (w_i(h) - w_min^r(h))` shared by `AEC` and `RGAP`. -/
noncomputable def aecNumerator (N : LogitNetwork L OD P) (h : EuclideanSpace ℝ P) : ℝ :=
  ∑ r : OD, ∑ i : P with N.odOfPath i = r,
    h i * (N.fiskPartialDeriv h i - N.odMinFiskPartialDeriv h r)

lemma aecNumerator_def (N : LogitNetwork L OD P) (h : EuclideanSpace ℝ P) :
    N.aecNumerator h =
      ∑ r : OD, ∑ i : P with N.odOfPath i = r,
        h i * (N.fiskPartialDeriv h i - N.odMinFiskPartialDeriv h r) := rfl

/-- Average excess cost (`AEC`) gap function
`(∑_{r, i ∈ P_r} h_i (w_i - w_min^r)) / (∑_r d_r)`. -/
noncomputable def aecGap (N : LogitNetwork L OD P) (h : EuclideanSpace ℝ P) : ℝ :=
  N.aecNumerator h / ∑ r : OD, N.demand r

lemma aecGap_def (N : LogitNetwork L OD P) (h : EuclideanSpace ℝ P) :
    N.aecGap h = N.aecNumerator h / ∑ r : OD, N.demand r := rfl

private lemma aecNumerator_nonneg (N : LogitNetwork L OD P) {h : EuclideanSpace ℝ P}
    (hh : h ∈ N.feasibleSet) : 0 ≤ N.aecNumerator h :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun i hi ↦
    mul_nonneg (hh.1 i) (sub_nonneg.mpr (Finset.inf'_le (N.fiskPartialDeriv h) hi))

/-- `N.aecGap h` is nonnegative for every feasible flow `h ∈ N.feasibleSet`. -/
theorem aecGap_nonneg (N : LogitNetwork L OD P) {h : EuclideanSpace ℝ P}
    (hh : h ∈ N.feasibleSet) : 0 ≤ N.aecGap h :=
  div_nonneg (N.aecNumerator_nonneg hh) (Finset.sum_nonneg fun r _ ↦ N.demand_nonneg r)

private lemma aecNumerator_eq_zero_iff_of_mem_posFeasibleSet (N : LogitNetwork L OD P)
    {h : EuclideanSpace ℝ P} (hh : h ∈ N.posFeasibleSet) :
    N.aecNumerator h = 0 ↔ N.IsLogitSUE h := by
  have hterm_nn : ∀ r : OD, ∀ i ∈ Finset.univ.filter (fun i : P ↦ N.odOfPath i = r),
      0 ≤ h i * (N.fiskPartialDeriv h i - N.odMinFiskPartialDeriv h r) := fun _ i hi ↦
    mul_nonneg (hh.1.1 i) (sub_nonneg.mpr (Finset.inf'_le (N.fiskPartialDeriv h) hi))
  have hrow_nn : ∀ r : OD, 0 ≤ ∑ i : P with N.odOfPath i = r,
      h i * (N.fiskPartialDeriv h i - N.odMinFiskPartialDeriv h r) := fun r ↦
    Finset.sum_nonneg (hterm_nn r)
  have hiff_const : N.aecNumerator h = 0 ↔
      ∀ r : OD, 0 < N.demand r → ∀ i : P, N.odOfPath i = r →
        N.fiskPartialDeriv h i = N.odMinFiskPartialDeriv h r := by
    rw [aecNumerator_def, Finset.sum_eq_zero_iff_of_nonneg (fun r _ ↦ hrow_nn r)]
    constructor
    · intro hzero r hdr i hir
      have hrow := hzero r (Finset.mem_univ r)
      rw [Finset.sum_eq_zero_iff_of_nonneg (hterm_nn r)] at hrow
      have hmul := hrow i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hir⟩)
      have hhi : 0 < h i := hh.2 i (hir.symm ▸ hdr)
      exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hhi.ne')
    · intro hconst r _
      rcases eq_or_lt_of_le (N.demand_nonneg r) with hdr0 | hdr_pos
      · refine Finset.sum_eq_zero fun i hi ↦ ?_
        have hdr_i : N.demand (N.odOfPath i) = 0 :=
          by rw [(Finset.mem_filter.mp hi).2]; exact hdr0.symm
        have hi0 := N.eq_zero_of_demand_zero_feasible' hh.1 hdr_i
        simp [hi0]
      · refine Finset.sum_eq_zero fun i hi ↦ ?_
        rw [hconst r hdr_pos i (Finset.mem_filter.mp hi).2, sub_self, mul_zero]
  rw [hiff_const]
  constructor
  · intro hconst
    refine ⟨hh.1, ?_⟩
    ext i
    set r := N.odOfPath i
    rcases eq_or_lt_of_le (N.demand_nonneg r) with hdr0 | hdr_pos
    · have hi0 := N.eq_zero_of_demand_zero_feasible' hh.1 hdr0.symm
      rw [logitMap_apply, hh.1.2 r, ← hdr0, zero_mul, hi0]
    · set w₀ := N.odMinFiskPartialDeriv h r
      have hexp_eq : ∀ j : P, N.odOfPath j = r →
          h j = Real.exp (N.theta * w₀ - 1) * Real.exp (-N.theta * N.pathCost h j) := fun j hjr ↦ by
        have hw := hconst r hdr_pos j hjr
        have hlog : Real.log (h j) = (N.theta * w₀ - 1) + (-N.theta * N.pathCost h j) := by
          rw [fiskPartialDeriv_def] at hw
          have hmul := congrArg (N.theta * ·) hw
          field_simp [N.theta_pos.ne'] at hmul; linarith
        rw [← Real.exp_log (hh.2 j (hjr.symm ▸ hdr_pos)), hlog, Real.exp_add]
      have hsum_d : N.demand r = Real.exp (N.theta * w₀ - 1) * N.odExpSum (N.pathCost h) r := by
        rw [← hh.1.2 r, odPathFlowSum_def, odExpSum_def, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j hj ↦ hexp_eq j (Finset.mem_filter.mp hj).2
      rw [logitMap_apply, hh.1.2 r, logitProb_apply]
      change _ = h i
      rw [hexp_eq i rfl, hsum_d]
      dsimp only [r]
      field_simp [(N.odExpSum_pos (N.pathCost h) (N.odOfPath i)).ne']
  · intro hsue r hdr i hir
    have hlog_eq : ∀ j : P, N.odOfPath j = r →
        N.fiskPartialDeriv h j =
          (1 / N.theta) * (Real.log (N.demand r) - Real.log (N.odExpSum (N.pathCost h) r) + 1) := by
      intro j hjr
      have hj_eq : h j = N.demand r * (Real.exp (-N.theta * N.pathCost h j) /
          N.odExpSum (N.pathCost h) r) := by
        have hval := congrArg (fun x : EuclideanSpace ℝ P ↦ x j) hsue.2.symm
        change h j = N.logitMap h j at hval
        rw [logitMap_apply, hsue.1.2 (N.odOfPath j), logitProb_apply, hjr] at hval
        exact hval
      rw [fiskPartialDeriv_def, hj_eq,
        Real.log_mul hdr.ne' (div_pos (Real.exp_pos _) (N.odExpSum_pos _ r)).ne',
        Real.log_div (Real.exp_pos _).ne' (N.odExpSum_pos _ r).ne', Real.log_exp]
      field_simp [N.theta_pos.ne']; ring
    let c₀ := (1 / N.theta) * (Real.log (N.demand r) - Real.log (N.odExpSum (N.pathCost h) r) + 1)
    have hmin_eq : N.odMinFiskPartialDeriv h r = c₀ :=
      le_antisymm
        (by obtain ⟨j₀, hj₀⟩ := N.odNonempty r
            exact (Finset.inf'_le (N.fiskPartialDeriv h)
              (Finset.mem_filter.mpr ⟨Finset.mem_univ j₀, hj₀⟩)).trans_eq (hlog_eq j₀ hj₀))
        (Finset.le_inf' _ _ fun j hj ↦ (hlog_eq j (Finset.mem_filter.mp hj).2).ge)
    rw [hlog_eq i hir, hmin_eq]

/-- At a logit SUE `h`, `N.aecGap h = 0`. -/
theorem aecGap_eq_zero_of_isLogitSUE (N : LogitNetwork L OD P) {h : EuclideanSpace ℝ P}
    (hh : N.IsLogitSUE h) : N.aecGap h = 0 := by
  rw [aecGap_def, (N.aecNumerator_eq_zero_iff_of_mem_posFeasibleSet
    (N.isLogitSUE_mem_posFeasibleSet hh)).mpr hh, zero_div]

/-- On `N.posFeasibleSet` with positive total demand `0 < ∑ r, N.demand r`, `N.aecGap h = 0` if
and only if `N.IsLogitSUE h`. -/
theorem aecGap_eq_zero_iff_of_mem_posFeasibleSet (N : LogitNetwork L OD P)
    (hd : 0 < ∑ r : OD, N.demand r) {h : EuclideanSpace ℝ P} (hh : h ∈ N.posFeasibleSet) :
    N.aecGap h = 0 ↔ N.IsLogitSUE h := by
  rw [aecGap_def, div_eq_zero_iff, or_iff_left hd.ne',
    N.aecNumerator_eq_zero_iff_of_mem_posFeasibleSet hh]

/-- `N.aecGap` is continuous on strictly positive feasible path flows `N.posFeasibleSet`. -/
theorem continuousOn_aecGap_posFeasibleSet (N : LogitNetwork L OD P) :
    ContinuousOn N.aecGap N.posFeasibleSet := by
  have hw_cont : ∀ i : P, 0 < N.demand (N.odOfPath i) →
      ContinuousOn (fun h : EuclideanSpace ℝ P ↦ N.fiskPartialDeriv h i) N.posFeasibleSet := by
    intro i hd
    have hci : ContinuousOn (fun h : EuclideanSpace ℝ P ↦ N.pathCost h i) N.posFeasibleSet :=
      ((PiLp.continuous_apply 2 (fun _ : P ↦ ℝ) i).continuousOn.comp
        N.continuousOn_pathCost (Set.mapsTo_univ _ _)).mono N.posFeasibleSet_subset_feasibleSet
    have hlogi : ContinuousOn (fun h : EuclideanSpace ℝ P ↦ Real.log (h i)) N.posFeasibleSet :=
      (PiLp.continuous_apply 2 (fun _ : P ↦ ℝ) i).continuousOn.log fun h hh ↦ (hh.2 i hd).ne'
    exact hci.add (continuousOn_const.mul (hlogi.add continuousOn_const))
  have hfin_inf : ∀ (S : Finset P) (hS : S.Nonempty),
      (∀ i ∈ S, ContinuousOn (fun h : EuclideanSpace ℝ P ↦ N.fiskPartialDeriv h i)
        N.posFeasibleSet) →
      ContinuousOn (fun h : EuclideanSpace ℝ P ↦ S.inf' hS (N.fiskPartialDeriv h))
        N.posFeasibleSet := by
    intro S
    induction S using Finset.induction_on with
    | empty => intro hS; exact absurd hS Finset.not_nonempty_empty
    | insert a s ha ih =>
      intro hS hS_cont
      by_cases hs : s.Nonempty
      · have h1 := hS_cont a (Finset.mem_insert_self a s)
        have h2 := ih hs fun i hi ↦ hS_cont i (Finset.mem_insert_of_mem hi)
        exact (h1.inf h2).congr fun h _ ↦ Finset.inf'_insert hs (N.fiskPartialDeriv h)
      · obtain rfl : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp hs
        exact (hS_cont a (Finset.mem_singleton_self a)).congr fun h _ ↦
          Finset.inf'_singleton (N.fiskPartialDeriv h)
  have hrow_cont : ∀ r : OD, ContinuousOn (fun h : EuclideanSpace ℝ P ↦
      ∑ i : P with N.odOfPath i = r,
        h i * (N.fiskPartialDeriv h i - N.odMinFiskPartialDeriv h r)) N.posFeasibleSet := by
    intro r
    rcases eq_or_lt_of_le (N.demand_nonneg r) with hdr0 | hdr_pos
    · refine (continuousOn_const :
          ContinuousOn (fun _ : EuclideanSpace ℝ P ↦ (0 : ℝ)) N.posFeasibleSet).congr fun h hh ↦ ?_
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      have hdr_i : N.demand (N.odOfPath i) = 0 :=
        by rw [(Finset.mem_filter.mp hi).2]; exact hdr0.symm
      rw [N.eq_zero_of_demand_zero_feasible' hh.1 hdr_i, zero_mul]
    · have hmin_cont : ContinuousOn (fun h : EuclideanSpace ℝ P ↦ N.odMinFiskPartialDeriv h r)
          N.posFeasibleSet :=
        hfin_inf _ _ fun i hi ↦ hw_cont i ((Finset.mem_filter.mp hi).2.symm ▸ hdr_pos)
      exact continuousOn_finsetSum _ fun i hi ↦
        (PiLp.continuous_apply 2 (fun _ : P ↦ ℝ) i).continuousOn.mul
          ((hw_cont i ((Finset.mem_filter.mp hi).2.symm ▸ hdr_pos)).sub hmin_cont)
  exact (continuousOn_finsetSum Finset.univ fun r _ ↦ hrow_cont r).div_const _

/-- **Finite-reset convergence of `MSA-ACS` under `N.aecGap`**: although `N.aecGap` blows up at
zero-flow boundary points of `N.feasibleSet`, any `MSA-ACS` sequence with `N.aecGap` that resets
only finitely many times still converges to `hHat` from any feasible initial flow `h₀` (since
`N.aecGap (h k) → 0` rules out boundary cluster points). -/
theorem tendsto_acsIter_aecGap_of_finite_resets (N : LogitNetwork L OD P)
    (hd : 0 < ∑ r : OD, N.demand r) {hHat : EuclideanSpace ℝ P} (hhHat : N.IsLogitSUE hHat)
    {I_s q : ℕ} (hIs : 1 ≤ I_s) (hq : 1 < q) {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1)
    {h₀ : EuclideanSpace ℝ P} (hh₀ : h₀ ∈ N.feasibleSet)
    (hfin : {k : ℕ | N.acsReset N.aecGap I_s q ε h₀ k}.Finite) :
    Tendsto (N.acsIter N.aecGap I_s q ε h₀) atTop (𝓝 hHat) := by
  set h := N.acsIter N.aecGap I_s q ε h₀
  have hfeas : ∀ k : ℕ, h k ∈ N.feasibleSet := fun k ↦ N.isFeasible_acsIter _ hIs q ε hh₀ k
  have hpos : ∀ k ≥ 1, h k ∈ N.posFeasibleSet := fun k hk ↦
    N.acsIter_mem_posFeasibleSet _ hIs q ε hh₀ hk
  have hgap_zero := N.tendsto_gap_zero_of_finite_acsReset N.aecGap hq hε h₀
    (fun k ↦ N.aecGap_nonneg (hfeas k)) hfin
  refine N.isCompact_feasibleSet.tendsto_nhds_of_unique_mapClusterPt
    (Eventually.of_forall hfeas) fun z hz hclus ↦ ?_
  obtain ⟨ψ, hψ_mono, hψ_lim⟩ :=
    Filter.subseq_tendsto_of_neBot (f := 𝓝 z) (u := h) hclus
  have hψ_ge1 : ∀ᶠ m : ℕ in atTop, 1 ≤ ψ m :=
    hψ_mono.tendsto_atTop.eventually (eventually_ge_atTop 1)
  have hz_pos : z ∈ N.posFeasibleSet := by
    refine ⟨hz, fun i hdi ↦ ?_⟩
    by_contra hnot_pos
    have hzi0 : z i = 0 := le_antisymm (not_lt.mp hnot_pos) (hz.1 i)
    set r := N.odOfPath i
    have hsum_pos : 0 < ∑ j : P with N.odOfPath j = r, z j := by
      rw [← odPathFlowSum_def, hz.2 r]; exact hdi
    obtain ⟨j, hj_mem, hzj_pos⟩ :
        ∃ j ∈ Finset.univ.filter (fun p : P ↦ N.odOfPath p = r), 0 < z j := by
      by_contra! hall
      linarith [Finset.sum_nonpos hall]
    have hψ_within : Tendsto (fun m ↦ h (ψ m)) atTop (𝓝[N.feasibleSet] z) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hψ_lim
        (Eventually.of_forall fun m ↦ hfeas (ψ m))
    have hci : Tendsto (fun m ↦ N.pathCost (h (ψ m)) i) atTop (𝓝 (N.pathCost z i)) :=
      (PiLp.continuous_apply 2 _ i).continuousAt.tendsto.comp
        ((N.continuousOn_pathCost z hz).tendsto.comp hψ_within)
    have hcj : Tendsto (fun m ↦ N.pathCost (h (ψ m)) j) atTop (𝓝 (N.pathCost z j)) :=
      (PiLp.continuous_apply 2 _ j).continuousAt.tendsto.comp
        ((N.continuousOn_pathCost z hz).tendsto.comp hψ_within)
    have hhi_nhds : Tendsto (fun m ↦ h (ψ m) i) atTop (𝓝 0) := by
      rw [← hzi0]
      exact ((PiLp.continuous_apply 2 (fun _ : P ↦ ℝ) i).tendsto z).comp hψ_lim
    have hhi_lim : Tendsto (fun m ↦ h (ψ m) i) atTop (𝓝[>] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hhi_nhds
        (hψ_ge1.mono fun m hm ↦ (hpos (ψ m) hm).2 i hdi)
    have hhj_lim : Tendsto (fun m ↦ h (ψ m) j) atTop (𝓝 (z j)) :=
      (PiLp.continuous_apply 2 _ j).continuousAt.tendsto.comp hψ_lim
    have hlogi : Tendsto (fun m ↦ Real.log (h (ψ m) i)) atTop atBot :=
      Real.tendsto_log_nhdsGT_zero.comp hhi_lim
    have hlogj : Tendsto (fun m ↦ Real.log (h (ψ m) j)) atTop (𝓝 (Real.log (z j))) :=
      (Real.continuousAt_log hzj_pos.ne').tendsto.comp hhj_lim
    have hdiff_top : Tendsto (fun m ↦ N.fiskPartialDeriv (h (ψ m)) j -
        N.fiskPartialDeriv (h (ψ m)) i) atTop atTop := by
      have heq : (fun m ↦ N.fiskPartialDeriv (h (ψ m)) j - N.fiskPartialDeriv (h (ψ m)) i) =
          fun m ↦ (N.pathCost (h (ψ m)) j - N.pathCost (h (ψ m)) i +
            (1 / N.theta) * Real.log (h (ψ m) j)) + (1 / N.theta) * (-Real.log (h (ψ m) i)) := by
        ext m; simp [fiskPartialDeriv_def]; ring
      rw [heq]
      exact Tendsto.add_atTop (hcj.sub hci |>.add (hlogj.const_mul _))
        (Filter.Tendsto.const_mul_atTop (div_pos one_pos N.theta_pos)
          (Filter.tendsto_neg_atBot_atTop.comp hlogi))
    have hprod_top : Tendsto (fun m ↦ h (ψ m) j * (N.fiskPartialDeriv (h (ψ m)) j -
        N.fiskPartialDeriv (h (ψ m)) i)) atTop atTop :=
      Filter.Tendsto.pos_mul_atTop hzj_pos hhj_lim hdiff_top
    have haec_ge : ∀ m : ℕ, (h (ψ m) j * (N.fiskPartialDeriv (h (ψ m)) j -
        N.fiskPartialDeriv (h (ψ m)) i)) / (∑ r' : OD, N.demand r') ≤ N.aecGap (h (ψ m)) := by
      intro m
      refine div_le_div_of_nonneg_right ?_ hd.le
      have hterm_le :
          h (ψ m) j * (N.fiskPartialDeriv (h (ψ m)) j - N.fiskPartialDeriv (h (ψ m)) i) ≤
            h (ψ m) j * (N.fiskPartialDeriv (h (ψ m)) j - N.odMinFiskPartialDeriv (h (ψ m)) r) :=
        mul_le_mul_of_nonneg_left (sub_le_sub_left
          (Finset.inf'_le (s := Finset.univ.filter fun p : P ↦ N.odOfPath p = r)
            (N.fiskPartialDeriv (h (ψ m)))
            (Finset.mem_filter.mpr ⟨Finset.mem_univ i, rfl⟩)) _) ((hfeas (ψ m)).1 j)
      have hrow_le : h (ψ m) j * (N.fiskPartialDeriv (h (ψ m)) j -
          N.odMinFiskPartialDeriv (h (ψ m)) r) ≤
          ∑ p : P with N.odOfPath p = r,
            h (ψ m) p * (N.fiskPartialDeriv (h (ψ m)) p - N.odMinFiskPartialDeriv (h (ψ m)) r) :=
        Finset.single_le_sum (fun p hp ↦ mul_nonneg ((hfeas (ψ m)).1 p)
          (sub_nonneg.mpr (Finset.inf'_le (N.fiskPartialDeriv (h (ψ m))) hp))) hj_mem
      have htot_le : (∑ p : P with N.odOfPath p = r,
          h (ψ m) p * (N.fiskPartialDeriv (h (ψ m)) p - N.odMinFiskPartialDeriv (h (ψ m)) r)) ≤
          N.aecNumerator (h (ψ m)) := by
        rw [aecNumerator_def]
        exact Finset.single_le_sum
          (f := fun r' : OD ↦ ∑ p : P with N.odOfPath p = r',
            h (ψ m) p * (N.fiskPartialDeriv (h (ψ m)) p - N.odMinFiskPartialDeriv (h (ψ m)) r'))
          (fun r' _ ↦ Finset.sum_nonneg fun p hp ↦ mul_nonneg ((hfeas (ψ m)).1 p)
            (sub_nonneg.mpr (Finset.inf'_le (N.fiskPartialDeriv (h (ψ m))) hp)))
          (Finset.mem_univ r)
      exact (hterm_le.trans hrow_le).trans htot_le
    have haec_top : Tendsto (fun m ↦ N.aecGap (h (ψ m))) atTop atTop :=
      Filter.tendsto_atTop_mono haec_ge (hprod_top.atTop_div_const hd)
    have haec_zero : Tendsto (fun m ↦ N.aecGap (h (ψ m))) atTop (𝓝 0) :=
      hgap_zero.comp hψ_mono.tendsto_atTop
    obtain ⟨M, hM⟩ := eventually_atTop.mp ((haec_top.eventually (eventually_gt_atTop 1)).and
      (haec_zero.eventually (gt_mem_nhds one_pos)))
    linarith [(hM M le_rfl).1, (hM M le_rfl).2]
  have hψ_pos : Tendsto (fun m ↦ h (ψ m)) atTop (𝓝[N.posFeasibleSet] z) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hψ_lim
      (hψ_ge1.mono fun m hm ↦ hpos (ψ m) hm)
  have hval : N.aecGap z = 0 :=
    tendsto_nhds_unique ((N.continuousOn_aecGap_posFeasibleSet z hz_pos).tendsto.comp hψ_pos)
      (hgap_zero.comp hψ_mono.tendsto_atTop)
  exact N.eq_of_isLogitSUE ((N.aecGap_eq_zero_iff_of_mem_posFeasibleSet hd hz_pos).mp hval) hhHat

/-- **Concrete `Fin 2` boundary divergence witness for `AEC`**: on the two-parallel-link network
with constant link cost `1`, unit demand `1`, and `θ = 1`, along the feasible curve
`h(t) = (t, 1 - t)` as `t → 0⁺`, `N.aecGap (h t) → +∞` and hence `N.aecGap` is not continuous
on `N.feasibleSet`. -/
theorem aecGap_boundary_divergence_finTwo_witness :
    ∃ N : LogitNetwork (Fin 2) Unit (Fin 2),
      0 < ∑ r : Unit, N.demand r ∧
      (∃ h : ℝ → EuclideanSpace ℝ (Fin 2),
        (∀ t ∈ Set.Ioo (0 : ℝ) 1, h t ∈ N.posFeasibleSet) ∧
        Tendsto h (𝓝[>] 0) (𝓝 (WithLp.toLp 2 ![0, 1])) ∧
        WithLp.toLp 2 ![0, 1] ∈ N.feasibleSet ∧
        Tendsto (fun t ↦ N.aecGap (h t)) (𝓝[>] 0) atTop) ∧
      ¬ ContinuousOn N.aecGap N.feasibleSet := by
  let N : LogitNetwork (Fin 2) Unit (Fin 2) :=
    { odOfPath := fun _ ↦ ()
      odNonempty := fun _ ↦ ⟨0, rfl⟩
      usesLink := fun l i ↦ decide (l = i)
      demand := fun _ ↦ 1
      demand_nonneg := fun _ ↦ zero_le_one
      theta := 1
      theta_pos := zero_lt_one
      linkCost := fun _ _ ↦ 1
      contDiffOn_linkCost := fun _ ↦ contDiffOn_const
      monotoneOn_linkCost := fun _ ↦ monotoneOn_const }
  let h : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ WithLp.toLp 2 ![t, 1 - t]
  have hh0 : h 0 = WithLp.toLp 2 ![0, 1] := by
    ext i; fin_cases i <;> simp [h]
  have hfeas : ∀ t ∈ Set.Icc (0 : ℝ) 1, h t ∈ N.feasibleSet := fun t ht ↦
    ⟨fun i ↦ by fin_cases i <;> simp [h] <;> linarith [ht.1, ht.2],
     fun _ ↦ by simp [odPathFlowSum_def, N, h, Fin.sum_univ_two]⟩
  have hfeas0 : WithLp.toLp 2 ![0, 1] ∈ N.feasibleSet := hh0 ▸ hfeas 0 ⟨le_rfl, zero_le_one⟩
  have hpos : ∀ t ∈ Set.Ioo (0 : ℝ) 1, h t ∈ N.posFeasibleSet := fun t ht ↦
    ⟨hfeas t ⟨ht.1.le, ht.2.le⟩,
      fun i _ ↦ by fin_cases i <;> simp [h] <;> linarith [ht.1, ht.2]⟩
  have hlim : Tendsto h (𝓝[>] 0) (𝓝 (WithLp.toLp 2 ![0, 1])) := by
    have hcont : Continuous h :=
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).symm.continuous.comp
        (continuous_pi fun i ↦ by
          fin_cases i <;> [exact continuous_id; exact continuous_const.sub continuous_id])
    rw [← hh0]
    exact (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
  have hfilter : Finset.univ.filter (fun i : Fin 2 ↦ N.odOfPath i = ()) = Finset.univ := by
    ext i; simp [N]
  have haec_eq : ∀ t ∈ Set.Ioo (0 : ℝ) (1 / 2),
      N.aecGap (h t) = (1 - t) * (Real.log (1 - t) - Real.log t) := by
    intro t ht
    have ht_lt : t < 1 - t := by linarith [ht.2]
    have hpc : ∀ i : Fin 2, N.pathCost (h t) i = 1 := fun i ↦ by
      fin_cases i <;> simp [pathCost_apply, N]
    have hw0 : N.fiskPartialDeriv (h t) 0 = 1 + (Real.log t + 1) := by
      rw [fiskPartialDeriv_def, hpc 0]; simp [N, h]
    have hw1 : N.fiskPartialDeriv (h t) 1 = 1 + (Real.log (1 - t) + 1) := by
      rw [fiskPartialDeriv_def, hpc 1]; simp [N, h]
    have hmin_eq : N.odMinFiskPartialDeriv (h t) () = N.fiskPartialDeriv (h t) 0 := by
      have hle : N.fiskPartialDeriv (h t) 0 ≤ N.fiskPartialDeriv (h t) 1 := by
        rw [hw0, hw1]; linarith [Real.log_le_log ht.1 ht_lt.le]
      rw [odMinFiskPartialDeriv_def]
      refine le_antisymm
        (Finset.inf'_le (s := Finset.univ.filter fun p : Fin 2 ↦ N.odOfPath p = ())
          (N.fiskPartialDeriv (h t)) (Finset.mem_filter.mpr ⟨Finset.mem_univ 0, rfl⟩))
        (Finset.le_inf' _ _ fun i _ ↦ by
          fin_cases i
          · exact le_rfl
          · exact hle)
    rw [aecGap_def, aecNumerator_def, Fintype.sum_unique, hfilter, Fin.sum_univ_two, hmin_eq,
      sub_self, mul_zero, zero_add]
    have hdem : (∑ _ : Unit, N.demand ()) = 1 := by simp [N]
    have ht1 : (h t) 1 = 1 - t := rfl
    rw [hdem, div_one, hw0, hw1, ht1]
    ring
  have haec_top : Tendsto (fun t : ℝ ↦ N.aecGap (h t)) (𝓝[>] 0) atTop := by
    have hRHS : Tendsto (fun t : ℝ ↦ (1 - t) * (Real.log (1 - t) - Real.log t)) (𝓝[>] 0) atTop := by
      have h1 : Tendsto (fun t : ℝ ↦ 1 - t) (𝓝[>] 0) (𝓝 1) := by
        have h0 : Tendsto (fun t : ℝ ↦ 1 - t) (𝓝 (0 : ℝ)) (𝓝 ((1 : ℝ) - 0)) :=
          tendsto_const_nhds.sub tendsto_id
        rw [sub_zero] at h0
        exact h0.mono_left nhdsWithin_le_nhds
      have hlog1 : Tendsto (fun t : ℝ ↦ Real.log (1 - t)) (𝓝[>] 0) (𝓝 (Real.log 1)) :=
        (Real.continuousAt_log one_ne_zero).tendsto.comp h1
      rw [Real.log_one] at hlog1
      have h2 : Tendsto (fun t : ℝ ↦ Real.log (1 - t) + (-Real.log t)) (𝓝[>] 0) atTop :=
        Tendsto.add_atTop hlog1 (Filter.tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero)
      simpa only [sub_eq_add_neg] using Filter.Tendsto.pos_mul_atTop one_pos h1 h2
    refine hRHS.congr' ?_
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with t ht0 ht1
    exact (haec_eq t ⟨ht0, ht1⟩).symm
  refine ⟨N, by simp [N], ⟨h, hpos, hlim, hfeas0, haec_top⟩, fun hcont ↦ ?_⟩
  have hlim_within : Tendsto h (𝓝[>] 0) (𝓝[N.feasibleSet] (WithLp.toLp 2 ![0, 1])) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hlim
      (by filter_upwards [self_mem_nhdsWithin,
            nhdsWithin_le_nhds (Iio_mem_nhds one_pos)] with t ht0 ht1
          exact hfeas t ⟨ht0.le, ht1.le⟩)
  have hconv := (hcont (WithLp.toLp 2 ![0, 1]) hfeas0).tendsto.comp hlim_within
  have hev := (haec_top.eventually (eventually_gt_atTop (N.aecGap (WithLp.toLp 2 ![0, 1]) + 1))).and
    (hconv.eventually (gt_mem_nhds (lt_add_one (N.aecGap (WithLp.toLp 2 ![0, 1])))))
  obtain ⟨t, ht1, ht2⟩ := hev.exists
  change N.aecGap (h t) < N.aecGap (WithLp.toLp 2 ![0, 1]) + 1 at ht2
  linarith

/-- Denominator `∑_{r, i ∈ P_r} h_i |w_i(h)|` of the relative gap `RGAP`. -/
noncomputable def rgapDenominator (N : LogitNetwork L OD P) (h : EuclideanSpace ℝ P) : ℝ :=
  ∑ r : OD, ∑ i : P with N.odOfPath i = r, h i * |N.fiskPartialDeriv h i|

lemma rgapDenominator_def (N : LogitNetwork L OD P) (h : EuclideanSpace ℝ P) :
    N.rgapDenominator h =
      ∑ r : OD, ∑ i : P with N.odOfPath i = r, h i * |N.fiskPartialDeriv h i| := rfl

/-- Relative gap (`RGAP`) metric `(∑ h_i (w_i - w_min^r)) / (∑ h_i |w_i|)`. -/
noncomputable def rgap (N : LogitNetwork L OD P) (h : EuclideanSpace ℝ P) : ℝ :=
  N.aecNumerator h / N.rgapDenominator h

lemma rgap_def (N : LogitNetwork L OD P) (h : EuclideanSpace ℝ P) :
    N.rgap h = N.aecNumerator h / N.rgapDenominator h := rfl

/-- `N.rgap h` is nonnegative for every feasible path flow `h ∈ N.feasibleSet`. -/
theorem rgap_nonneg (N : LogitNetwork L OD P) {h : EuclideanSpace ℝ P} (hh : h ∈ N.feasibleSet) :
    0 ≤ N.rgap h :=
  div_nonneg (N.aecNumerator_nonneg hh)
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun i _ ↦ mul_nonneg (hh.1 i) (abs_nonneg _))

/-- At a logit SUE `h`, `N.rgap h = 0`. -/
theorem rgap_eq_zero_of_isLogitSUE (N : LogitNetwork L OD P) {h : EuclideanSpace ℝ P}
    (hh : N.IsLogitSUE h) : N.rgap h = 0 := by
  rw [rgap_def, (N.aecNumerator_eq_zero_iff_of_mem_posFeasibleSet
    (N.isLogitSUE_mem_posFeasibleSet hh)).mpr hh, zero_div]

/-- Whenever `N.rgapDenominator h ≠ 0` on `N.posFeasibleSet`, `N.rgap h = 0` iff
`N.IsLogitSUE h`. -/
theorem rgap_eq_zero_iff_of_mem_posFeasibleSet (N : LogitNetwork L OD P)
    {h : EuclideanSpace ℝ P} (hh : h ∈ N.posFeasibleSet) (hden : N.rgapDenominator h ≠ 0) :
    N.rgap h = 0 ↔ N.IsLogitSUE h := by
  rw [rgap_def, div_eq_zero_iff, or_iff_left hden,
    N.aecNumerator_eq_zero_iff_of_mem_posFeasibleSet hh]

/-- **Concrete `Fin 2` discontinuity witness for `RGAP`**: on the two-parallel-link network with
constant link cost `1`, `θ = 1`, and demand `2 e⁻²`, the logit SUE `hHat = (e⁻², e⁻²)` satisfies
`N.rgapDenominator hHat = 0` and `N.rgap hHat = 0`, yet along the strictly positive feasible curve
`h(t) = (e⁻² + t, e⁻² - t)` (`t ∈ (0, e⁻²)`) one has `1 < N.rgap (h t)`; hence `N.rgap` is
discontinuous at `hHat` even within `N.posFeasibleSet`. -/
theorem rgap_discontinuous_finTwo_witness :
    ∃ (N : LogitNetwork (Fin 2) Unit (Fin 2)) (hHat : EuclideanSpace ℝ (Fin 2)),
      N.IsLogitSUE hHat ∧
      N.rgapDenominator hHat = 0 ∧
      N.rgap hHat = 0 ∧
      ¬ ContinuousWithinAt N.rgap N.posFeasibleSet hHat ∧
      ¬ ContinuousOn N.rgap N.feasibleSet := by
  let a : ℝ := Real.exp (-2)
  have ha_pos : 0 < a := Real.exp_pos (-2)
  let N : LogitNetwork (Fin 2) Unit (Fin 2) :=
    { odOfPath := fun _ ↦ ()
      odNonempty := fun _ ↦ ⟨0, rfl⟩
      usesLink := fun l i ↦ decide (l = i)
      demand := fun _ ↦ 2 * a
      demand_nonneg := fun _ ↦ by positivity
      theta := 1
      theta_pos := zero_lt_one
      linkCost := fun _ _ ↦ 1
      contDiffOn_linkCost := fun _ ↦ contDiffOn_const
      monotoneOn_linkCost := fun _ ↦ monotoneOn_const }
  let hHat : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![a, a]
  have hfilter : Finset.univ.filter (fun i : Fin 2 ↦ N.odOfPath i = ()) = Finset.univ := by
    ext i; simp [N]
  have hpc : ∀ (x : EuclideanSpace ℝ (Fin 2)) (i : Fin 2), N.pathCost x i = 1 := fun x i ↦ by
    fin_cases i <;> simp [pathCost_apply, N]
  have hhHat_feas : hHat ∈ N.feasibleSet :=
    ⟨fun i ↦ by fin_cases i <;> simp [hHat, ha_pos.le],
     fun _ ↦ by simp [odPathFlowSum_def, N, hHat, Fin.sum_univ_two]; ring⟩
  have hhHat_val : ∀ i : Fin 2, hHat i = a := fun i ↦ by fin_cases i <;> rfl
  have hhHat_sue : N.IsLogitSUE hHat := by
    refine ⟨hhHat_feas, ?_⟩
    ext i
    rw [logitMap_apply, hhHat_feas.2 (), logitProb_apply, odExpSum_def, hfilter, Fin.sum_univ_two,
      hpc hHat 0, hpc hHat 1, hpc hHat i, hhHat_val i]
    have hexp_ne : Real.exp (-1 : ℝ) ≠ 0 := (Real.exp_pos _).ne'
    dsimp only [N]
    field_simp [hexp_ne]; ring
  have hw_hat : ∀ i : Fin 2, N.fiskPartialDeriv hHat i = 0 := fun i ↦ by
    rw [fiskPartialDeriv_def, hpc hHat i, hhHat_val i]
    simp [N, a]; ring
  have hden0 : N.rgapDenominator hHat = 0 := by
    rw [rgapDenominator_def, Fintype.sum_unique, hfilter, Fin.sum_univ_two, hw_hat 0, hw_hat 1]
    simp
  have hrgap0 : N.rgap hHat = 0 := N.rgap_eq_zero_of_isLogitSUE hhHat_sue
  let γ : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ WithLp.toLp 2 ![a + t, a - t]
  have hγ0 : γ 0 = hHat := by
    ext i; fin_cases i <;> simp [γ, hHat]
  have hγ_pos : ∀ t ∈ Set.Ioo (0 : ℝ) a, γ t ∈ N.posFeasibleSet := fun t ht ↦
    ⟨⟨fun i ↦ by fin_cases i <;> simp [γ] <;> linarith [ht.1, ht.2, ha_pos],
      fun _ ↦ by simp [odPathFlowSum_def, N, γ, Fin.sum_univ_two]; ring⟩,
     fun i _ ↦ by fin_cases i <;> simp [γ] <;> linarith [ht.1, ht.2, ha_pos]⟩
  have hγ_gt_one : ∀ t ∈ Set.Ioo (0 : ℝ) a, 1 < N.rgap (γ t) := by
    intro t ht
    have h0_pos : 0 < a + t := by linarith [ha_pos, ht.1]
    have h1_pos : 0 < a - t := by linarith [ht.2]
    have hw0 : N.fiskPartialDeriv (γ t) 0 = Real.log ((a + t) / a) := by
      rw [fiskPartialDeriv_def, hpc (γ t) 0, Real.log_div h0_pos.ne' ha_pos.ne']
      simp [N, γ, a]; ring
    have hw1 : N.fiskPartialDeriv (γ t) 1 = Real.log ((a - t) / a) := by
      rw [fiskPartialDeriv_def, hpc (γ t) 1, Real.log_div h1_pos.ne' ha_pos.ne']
      simp [N, γ, a]; ring
    have hw0_pos : 0 < N.fiskPartialDeriv (γ t) 0 := by
      rw [hw0]; exact Real.log_pos ((one_lt_div ha_pos).mpr (by linarith [ht.1]))
    have hw1_neg : N.fiskPartialDeriv (γ t) 1 < 0 := by
      rw [hw1]
      exact Real.log_neg (div_pos h1_pos ha_pos) ((div_lt_one ha_pos).mpr (by linarith [ht.1]))
    have hle10 : N.fiskPartialDeriv (γ t) 1 ≤ N.fiskPartialDeriv (γ t) 0 := by
      linarith [hw0_pos, hw1_neg]
    have hmin_eq : N.odMinFiskPartialDeriv (γ t) () = N.fiskPartialDeriv (γ t) 1 := by
      rw [odMinFiskPartialDeriv_def]
      exact le_antisymm
        (Finset.inf'_le (s := Finset.univ.filter fun p : Fin 2 ↦ N.odOfPath p = ())
          (N.fiskPartialDeriv (γ t)) (Finset.mem_filter.mpr ⟨Finset.mem_univ 1, rfl⟩))
        (Finset.le_inf' _ _ fun i _ ↦ by
          fin_cases i
          · exact hle10
          · exact le_rfl)
    have hnum : N.aecNumerator (γ t) = (a + t) * (N.fiskPartialDeriv (γ t) 0 -
        N.fiskPartialDeriv (γ t) 1) := by
      rw [aecNumerator_def, Fintype.sum_unique, hfilter, Fin.sum_univ_two, hmin_eq, sub_self,
        mul_zero, add_zero]
      simp [γ]
    have hden : N.rgapDenominator (γ t) = (a + t) * N.fiskPartialDeriv (γ t) 0 -
        (a - t) * N.fiskPartialDeriv (γ t) 1 := by
      rw [rgapDenominator_def, Fintype.sum_unique, hfilter, Fin.sum_univ_two,
        abs_of_pos hw0_pos, abs_of_neg hw1_neg]
      simp only [γ, Matrix.cons_val_zero, Matrix.cons_val_one]
      ring
    have hden_pos : 0 < N.rgapDenominator (γ t) := by
      rw [hden]; nlinarith [mul_pos h0_pos hw0_pos, mul_neg_of_pos_of_neg h1_pos hw1_neg]
    rw [rgap_def, one_lt_div hden_pos, hnum, hden]
    nlinarith [ht.1, hw1_neg]
  have hγ_lim : Tendsto γ (𝓝[>] 0) (𝓝 hHat) := by
    have hcont : Continuous γ :=
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).symm.continuous.comp
        (continuous_pi fun i ↦ by fin_cases i <;>
          [exact continuous_const.add continuous_id; exact continuous_const.sub continuous_id])
    rw [← hγ0]
    exact (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
  have hnot_pos : ¬ ContinuousWithinAt N.rgap N.posFeasibleSet hHat := by
    intro hcont
    have hlim_within : Tendsto γ (𝓝[>] 0) (𝓝[N.posFeasibleSet] hHat) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hγ_lim
        (by filter_upwards [self_mem_nhdsWithin,
              nhdsWithin_le_nhds (Iio_mem_nhds ha_pos)] with t ht0 ht1
            exact hγ_pos t ⟨ht0, ht1⟩)
    have hconv : Tendsto (fun t ↦ N.rgap (γ t)) (𝓝[>] 0) (𝓝 0) := by
      have hc := hcont.tendsto.comp hlim_within
      rwa [hrgap0] at hc
    have hev : ∀ᶠ t : ℝ in 𝓝[>] 0, N.rgap (γ t) < 1 ∧ 0 < t ∧ t < a := by
      filter_upwards [hconv.eventually (gt_mem_nhds one_pos),
        self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds ha_pos)] with t h1 h2 h3
      exact ⟨h1, h2, h3⟩
    obtain ⟨t, ht_lt, ht0, hta⟩ := hev.exists
    linarith [hγ_gt_one t ⟨ht0, hta⟩]
  exact ⟨N, hHat, hhHat_sue, hden0, hrgap0, hnot_pos, fun hcont ↦
    hnot_pos ((hcont hHat hhHat_feas).mono N.posFeasibleSet_subset_feasibleSet)⟩

end Papers.arxiv_2605_21843.LogitNetwork
