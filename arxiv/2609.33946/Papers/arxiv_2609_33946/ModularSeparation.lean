module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Soumya Ranjan Pathy and Hamed Rahimian,
   "An Intersection Cutting Plane Algorithm for Chance-Constrained Programs with Finite Support",
   arXiv:2609.33946 (v1), https://arxiv.org/abs/2609.33946. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_33946.ModularCut

/-!
# Modular Separation Algorithms, Greedy Cover Optimality, and Counterexample

Formalizes Section 6.2 (Algorithm 2) and Appendix EC.1 (Algorithms 5 and 6) of
Soumya Ranjan Pathy and Hamed Rahimian, *An Intersection Cutting Plane Algorithm for
Chance-Constrained Programs with Finite Support* (`arXiv:2609.33946v1`), covering:

- **Violation depth and greedy cover routines (Algorithms 2, 5, and 6)**:
  `violationDepth`, `violationDepth_eq_sum_one_sub`, `greedyMinimalCoverOfEquiv`,
  `greedyMinimalCover`, `isProbCover_greedyMinimalCoverOfEquiv`,
  `greedyMinimalCoverOfEquiv_eq_chainPrefix`, `sepCutMAExitDist`, `sepCutMACoeff`,
  `sepCutMAIsCutFound`, `sepCutMACoeff_eq_invStepLength`, and `sepCutMA_valid_and_violated`.
- **Discrepancy 5 counterexample and uniform repair**:
  `exists_greedyMinimalCover_nonminimal_and_suboptimal_fin_four` showing that under heterogeneous
  probabilities, Algorithm 5 need not return a minimal probability cover nor minimize
  `violationDepth`, alongside `isMinimalProbCover_and_min_violationDepth_of_uniform` proving both
  properties under uniform probabilities.

## Main declarations (in `namespace Papers.arxiv_2609_33946`)

- `violationDepth`, `violationDepth_eq_sum_one_sub`.
- `greedyMinimalCoverOfEquiv`, `greedyMinimalCover`, `isProbCover_greedyMinimalCoverOfEquiv`,
  `greedyMinimalCoverOfEquiv_eq_chainPrefix`.
- `sepCutMAExitDist`, `sepCutMACoeff`, `sepCutMAIsCutFound`, `sepCutMACoeff_eq_invStepLength`,
  `sepCutMA_valid_and_violated`.
- `exists_greedyMinimalCover_nonminimal_and_suboptimal_fin_four`,
  `isMinimalProbCover_and_min_violationDepth_of_uniform`.

## Formalization Notes

Documents and resolves Discrepancy 5 in `main_R0.tex` (`arXiv:2609.33946v1`): in Section 6.2 (lines
778–781) and Algorithm 5, greedy selection in nonincreasing order of
`βbar ω` until exceeding `ε` can fail minimality and `violationDepth` minimization under
heterogeneous probabilities (`exists_greedyMinimalCover_nonminimal_and_suboptimal_fin_four`), while
both properties hold under uniform probabilities
(`isMinimalProbCover_and_min_violationDepth_of_uniform`).
-/

public section

open scoped BigOperators ENNReal

namespace Papers.arxiv_2609_33946

open Optimization.Combinatorial

/-! ### Section 6.2 & Appendix EC.1: Modular Separation Algorithms and Discrepancy 5 -/

section ModularSeparation

variable {Ω : Type*}

/-- Violation depth `Δ_K = (|K| - 1) - ∑_{ω ∈ K} βbar ω` of cover `K` at point `βbar`. -/
def violationDepth (K : Finset Ω) (βbar : Ω → ℝ) : ℝ :=
  (K.card : ℝ) - 1 - ∑ ω ∈ K, βbar ω

lemma violationDepth_def (K : Finset Ω) (βbar : Ω → ℝ) :
    violationDepth K βbar = (K.card : ℝ) - 1 - ∑ ω ∈ K, βbar ω := by
  rw [violationDepth]

@[simp, grind =]
lemma violationDepth_empty (βbar : Ω → ℝ) : violationDepth (∅ : Finset Ω) βbar = -1 := by
  simp [violationDepth_def]

/-- Algebraic identity `violationDepth K βbar = ∑_{ω ∈ K} (1 - βbar ω) - 1`. -/
theorem violationDepth_eq_sum_one_sub (K : Finset Ω) (βbar : Ω → ℝ) :
    violationDepth K βbar = (∑ ω ∈ K, (1 - βbar ω)) - 1 := by
  rw [violationDepth_def, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
  ring

/-- **Algorithm 5** parameterized by a scenario ordering `ϑ`: adds scenarios in
the prefix order `chainPrefix ϑ k` until `ε < ∑ ω ∈ chainPrefix ϑ k, p ω`. -/
noncomputable def greedyMinimalCoverOfEquiv [Fintype Ω] (p : Ω → ℝ) (ε : ℝ)
    (ϑ : Fin (Fintype.card Ω) ≃ Ω) : Finset Ω := by
  classical
  let S : Finset (Fin (Fintype.card Ω + 1)) :=
    Finset.univ.filter fun k ↦ ε < ∑ ω ∈ chainPrefix ϑ k, p ω
  exact if hS : S.Nonempty then chainPrefix ϑ (S.min' hS) else Finset.univ

lemma greedyMinimalCoverOfEquiv_def [Fintype Ω] (p : Ω → ℝ) (ε : ℝ)
    (ϑ : Fin (Fintype.card Ω) ≃ Ω) :
    greedyMinimalCoverOfEquiv p ε ϑ = by
      classical
      let S : Finset (Fin (Fintype.card Ω + 1)) :=
        Finset.univ.filter fun k ↦ ε < ∑ ω ∈ chainPrefix ϑ k, p ω
      exact if hS : S.Nonempty then chainPrefix ϑ (S.min' hS) else Finset.univ := by
  rw [greedyMinimalCoverOfEquiv]

/-- Canonical **Algorithm 5** using a nonincreasing ordering
`(exists_equiv_antitone βbar).choose` of `βbar`. -/
noncomputable def greedyMinimalCover [Fintype Ω] (p : Ω → ℝ) (ε : ℝ) (βbar : Ω → ℝ) : Finset Ω :=
  greedyMinimalCoverOfEquiv p ε (exists_equiv_antitone βbar).choose

lemma greedyMinimalCover_def [Fintype Ω] (p : Ω → ℝ) (ε : ℝ) (βbar : Ω → ℝ) :
    greedyMinimalCover p ε βbar =
      greedyMinimalCoverOfEquiv p ε (exists_equiv_antitone βbar).choose := by
  rw [greedyMinimalCover]

/-- Whenever `ε < ∑ ω, p ω`, `greedyMinimalCoverOfEquiv p ε ϑ` returns a probability cover
`IsProbCover p ε` given by the minimal cover prefix `chainPrefix ϑ k`. -/
theorem isProbCover_greedyMinimalCoverOfEquiv [Fintype Ω] {p : Ω → ℝ} {ε : ℝ}
    (hsum : ε < ∑ ω, p ω) (ϑ : Fin (Fintype.card Ω) ≃ Ω) :
    IsProbCover p ε (greedyMinimalCoverOfEquiv p ε ϑ) := by
  classical
  rw [greedyMinimalCoverOfEquiv_def]
  dsimp only
  split_ifs with hS'
  · exact isProbCover_iff.mpr (Finset.mem_filter.mp (Finset.min'_mem _ hS')).2
  · exfalso
    exact hS' ⟨Fin.last (Fintype.card Ω), Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, by simpa [chainPrefix_last] using hsum⟩⟩

/-- Explicit prefix characterization of `greedyMinimalCoverOfEquiv p ε ϑ`: if `k₀` is a prefix
satisfying `ε < ∑_{ω ∈ chainPrefix ϑ k₀} p ω` and every earlier prefix `k < k₀` has mass `≤ ε`,
then `greedyMinimalCoverOfEquiv p ε ϑ = chainPrefix ϑ k₀`. -/
theorem greedyMinimalCoverOfEquiv_eq_chainPrefix [Fintype Ω] {p : Ω → ℝ} {ε : ℝ}
    (ϑ : Fin (Fintype.card Ω) ≃ Ω) {k₀ : Fin (Fintype.card Ω + 1)}
    (hk₀ : ε < ∑ ω ∈ chainPrefix ϑ k₀, p ω)
    (hprev : ∀ k < k₀, ∑ ω ∈ chainPrefix ϑ k, p ω ≤ ε) :
    greedyMinimalCoverOfEquiv p ε ϑ = chainPrefix ϑ k₀ := by
  classical
  rw [greedyMinimalCoverOfEquiv_def]
  dsimp only
  split_ifs with hS'
  · have hmin_eq : Finset.min' _ hS' = k₀ := by
      refine le_antisymm (Finset.min'_le _ k₀ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk₀⟩)) ?_
      by_contra hlt
      exact absurd (Finset.mem_filter.mp (Finset.min'_mem _ hS')).2
        (not_lt.mpr (hprev _ (lt_of_not_ge hlt)))
    rw [hmin_eq]
  · exact absurd ⟨k₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk₀⟩⟩ hS'

/-- **Algorithm 6** ray exit distance `η_j^*` along direction `rβ` from
`(K, Δ)`: `⊤` if `- ∑_{ω ∈ K} rβ ω ≤ 0`, else `ENNReal.ofReal (-Δ / (- ∑_{ω ∈ K} rβ ω))`. -/
noncomputable def sepCutMAExitDist (K : Finset Ω) (Δ : ℝ) (rβ : Ω → ℝ) : ℝ≥0∞ :=
  let D : ℝ := -∑ ω ∈ K, rβ ω
  if D ≤ 0 then ⊤ else ENNReal.ofReal (-Δ / D)

lemma sepCutMAExitDist_def (K : Finset Ω) (Δ : ℝ) (rβ : Ω → ℝ) :
    sepCutMAExitDist K Δ rβ =
      let D : ℝ := -∑ ω ∈ K, rβ ω
      if D ≤ 0 then ⊤ else ENNReal.ofReal (-Δ / D) := by
  rw [sepCutMAExitDist]

/-- **Algorithm 6** cut coefficient `ψ_j = (η_j^*)⁻¹.toReal`. -/
noncomputable def sepCutMACoeff (K : Finset Ω) (Δ : ℝ) (rβ : Ω → ℝ) : ℝ :=
  (sepCutMAExitDist K Δ rβ)⁻¹.toReal

lemma sepCutMACoeff_def (K : Finset Ω) (Δ : ℝ) (rβ : Ω → ℝ) :
    sepCutMACoeff K Δ rβ = (sepCutMAExitDist K Δ rβ)⁻¹.toReal := by
  rw [sepCutMACoeff]

/-- Algorithm 2 cut-trigger predicate `violationDepth K βbar < 0`. -/
def sepCutMAIsCutFound (K : Finset Ω) (βbar : Ω → ℝ) : Prop :=
  violationDepth K βbar < 0

lemma sepCutMAIsCutFound_def (K : Finset Ω) (βbar : Ω → ℝ) :
    sepCutMAIsCutFound K βbar = (violationDepth K βbar < 0) := by
  rw [sepCutMAIsCutFound]

@[simp, grind =]
lemma sepCutMAIsCutFound_iff {K : Finset Ω} {βbar : Ω → ℝ} :
    sepCutMAIsCutFound K βbar ↔ violationDepth K βbar < 0 := by
  rw [sepCutMAIsCutFound]

/-- Exact algebraic equivalence between Algorithm 6's `sepCutMACoeff` and Theorem 4.2's
closed-form inverse step length whenever `violationDepth K βbar < 0`. -/
theorem sepCutMACoeff_eq_invStepLength {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] (K : Finset Ω) {xbar : E} {βbar : Ω → ℝ}
    (hcut : sepCutMAIsCutFound K βbar) (rx : E) (rβ : Ω → ℝ) :
    sepCutMACoeff K (violationDepth K βbar) rβ =
      Optimization.LatticeFree.invStepLength (coverProdHalfspace E K) (xbar, βbar) (rx, rβ) := by
  have hlt : (K.card : ℝ) - 1 < ∑ ω ∈ K, βbar ω := by
    rw [sepCutMAIsCutFound_iff, violationDepth_def, sub_lt_zero] at hcut
    exact hcut
  rw [invStepLength_coverProdHalfspace hlt, sepCutMACoeff_def, sepCutMAExitDist_def]
  change (if -∑ ω ∈ K, rβ ω ≤ 0 then (⊤ : ℝ≥0∞)
      else ENNReal.ofReal (-violationDepth K βbar / (-∑ ω ∈ K, rβ ω)))⁻¹.toReal =
    max 0 ((∑ ω ∈ K, rβ ω) / (((K.card : ℝ) - 1) - ∑ ω ∈ K, βbar ω))
  by_cases hD : -∑ ω ∈ K, rβ ω ≤ 0
  · simp only [hD, ↓reduceIte, ENNReal.inv_top, ENNReal.toReal_zero]
    have hr_nn : 0 ≤ ∑ ω ∈ K, rβ ω := neg_nonpos.mp hD
    have hden_neg : ((K.card : ℝ) - 1) - ∑ ω ∈ K, βbar ω < 0 := sub_lt_zero.mpr hlt
    exact (max_eq_left (div_nonpos_of_nonneg_of_nonpos hr_nn hden_neg.le)).symm
  · have hD_pos : 0 < -∑ ω ∈ K, rβ ω := lt_of_not_ge hD
    have hΔ_neg : violationDepth K βbar < 0 := hcut
    have hpos_val : 0 < -violationDepth K βbar / (-∑ ω ∈ K, rβ ω) :=
      div_pos (neg_pos.mpr hΔ_neg) hD_pos
    simp only [hD, ↓reduceIte, ENNReal.toReal_inv, ENNReal.toReal_ofReal hpos_val.le, inv_div]
    rw [violationDepth_def]
    have hfrac : (-∑ ω ∈ K, rβ ω) / -(((K.card : ℝ) - 1) - ∑ ω ∈ K, βbar ω) =
        (∑ ω ∈ K, rβ ω) / (((K.card : ℝ) - 1) - ∑ ω ∈ K, βbar ω) := neg_div_neg_eq _ _
    rw [hfrac]
    exact (max_eq_right (div_nonneg_of_nonpos (neg_pos.mp hD_pos).le (sub_neg.mpr hlt).le)).symm

/-- **Correctness of Algorithms 2 and 6**: whenever `K` is a
probability cover (`IsProbCover p ε K`), `0 ≤ p`, and `violationDepth K βbar < 0`, the cut built
from `sepCutMACoeff K (violationDepth K βbar)` is valid for all `IsDetEquivFeasible` solutions in
the tableau cone `P` and strictly violated at `(xbar, βbar)`. -/
theorem sepCutMA_valid_and_violated [Fintype Ω] {n : Type*} {X : Set (n → ℝ)}
    {P_scen : Ω → Set (n → ℝ)} {p : Ω → ℝ} (hp : ∀ ω, 0 ≤ p ω) {ε : ℝ} {K : Finset Ω}
    (hcov : IsProbCover p ε K) {xbar : n → ℝ} {βbar : Ω → ℝ} (hcut : sepCutMAIsCutFound K βbar)
    {P : Set ((n → ℝ) × (Ω → ℝ))} {J : Type*} [Fintype J] {rx : J → n → ℝ} {rβ : J → Ω → ℝ}
    {φ : J → ((n → ℝ) × (Ω → ℝ)) → ℝ} (hnn : ∀ q ∈ P, ∀ j, 0 ≤ φ j q)
    (hrep : ∀ q ∈ P, q = (xbar, βbar) + ∑ j, φ j q • (rx j, rβ j))
    (hqbar0 : ∀ j, φ j (xbar, βbar) = 0) :
    (∀ q ∈ P, IsDetEquivFeasible X P_scen p ε q.1 q.2 →
        1 ≤ ∑ j, sepCutMACoeff K (violationDepth K βbar) (rβ j) * φ j q) ∧
      ∑ j, sepCutMACoeff K (violationDepth K βbar) (rβ j) * φ j (xbar, βbar) < 1 := by
  have hlt : (K.card : ℝ) - 1 < ∑ ω ∈ K, βbar ω := by
    rw [sepCutMAIsCutFound_iff, violationDepth_def, sub_lt_zero] at hcut
    exact hcut
  have hma := modularIntersectionCut_valid_and_violated (X := X) (P_scen := P_scen) hp hcov hlt
    hnn hrep hqbar0
  have hcoef : ∀ j, sepCutMACoeff K (violationDepth K βbar) (rβ j) =
      max 0 ((∑ ω ∈ K, rβ j ω) / (((K.card : ℝ) - 1) - ∑ ω ∈ K, βbar ω)) := fun j ↦ by
    rw [sepCutMACoeff_eq_invStepLength (E := n → ℝ) (xbar := xbar) K hcut (rx j) (rβ j),
      invStepLength_coverProdHalfspace hlt]
  simpa only [hcoef] using hma

/-- **Discrepancy 5 counterexample**: on `Fin 4` with `p = ![1/10, 3/10, 3/10, 3/10]`, `ε = 1/2`,
and `βbar = ![4/5, 11/20, 11/20, 0]` (satisfying `0 < p ω ≤ ε`, `∑ p = 1`, `0 ≤ βbar ω ≤ 1`, and
`∑ p ω * βbar ω ≤ ε`), every nonincreasing enumeration `ϑ` produces `greedyMinimalCoverOfEquiv p
ε ϑ = {0, 1, 2}`, which is neither minimal (`{1, 2}` is a strict cover subset) nor a minimizer
of `violationDepth` (`violationDepth {0, 1, 2} βbar = 1/10 ≥ 0`, whereas
`violationDepth {1, 2} βbar = -1/10 < 0`). -/
theorem exists_greedyMinimalCover_nonminimal_and_suboptimal_fin_four :
    ∃ (p : Fin 4 → ℝ) (ε : ℝ) (βbar : Fin 4 → ℝ) (K_opt : Finset (Fin 4)),
      (∀ ω, 0 < p ω ∧ p ω ≤ ε) ∧ ∑ ω, p ω = 1 ∧ 0 < ε ∧ ε < 1 ∧
      (∀ ω, 0 ≤ βbar ω ∧ βbar ω ≤ 1) ∧ ∑ ω, p ω * βbar ω ≤ ε ∧
      IsMinimalProbCover p ε K_opt ∧ violationDepth K_opt βbar < 0 ∧
      ∀ (ϑ : Fin (Fintype.card (Fin 4)) ≃ Fin 4), Antitone (βbar ∘ ϑ) →
        let K_g := greedyMinimalCoverOfEquiv p ε ϑ
        IsProbCover p ε K_g ∧ K_opt ⊂ K_g ∧ ¬ IsMinimalProbCover p ε K_g ∧
          violationDepth K_opt βbar < violationDepth K_g βbar ∧ 0 ≤ violationDepth K_g βbar := by
  let p : Fin 4 → ℝ := ![(1 / 10 : ℝ), 3 / 10, 3 / 10, 3 / 10]
  let ε : ℝ := 1 / 2
  let βbar : Fin 4 → ℝ := ![(4 / 5 : ℝ), 11 / 20, 11 / 20, 0]
  let K_opt : Finset (Fin 4) := {1, 2}
  have hp_prob : ∀ ω, 0 < p ω ∧ p ω ≤ ε := fun ω ↦ by fin_cases ω <;> norm_num [p, ε]
  have hp_nn : ∀ ω, 0 ≤ p ω := fun ω ↦ (hp_prob ω).1.le
  have hsum_p : ∑ ω, p ω = 1 := by norm_num [p, Fin.sum_univ_four]
  have hε0 : 0 < ε := by norm_num [ε]
  have hε1 : ε < 1 := by norm_num [ε]
  have hβ_box : ∀ ω, 0 ≤ βbar ω ∧ βbar ω ≤ 1 := fun ω ↦ by fin_cases ω <;> norm_num [βbar]
  have hβ_budget : ∑ ω, p ω * βbar ω ≤ ε := by norm_num [p, βbar, ε, Fin.sum_univ_four]
  have hKopt_min : IsMinimalProbCover p ε K_opt := by
    rw [isMinimalProbCover_iff_forall_erase_le hp_nn]
    refine ⟨?_, fun ω hω ↦ ?_⟩
    · rw [isProbCover_iff]
      have hsum : ∑ ω ∈ K_opt, p ω = 3 / 5 := by
        rw [show K_opt = insert 1 {2} from rfl, Finset.sum_insert (by decide),
          Finset.sum_singleton]
        norm_num [p]
      rw [hsum]
      norm_num [ε]
    · fin_cases ω <;> simp only [K_opt, Finset.mem_insert, Finset.mem_singleton] at hω
      · simp at hω
      · change ∑ ω' ∈ K_opt.erase 1, p ω' ≤ ε
        rw [show K_opt.erase 1 = {2} from by decide, Finset.sum_singleton]
        norm_num [p, ε]
      · change ∑ ω' ∈ K_opt.erase 2, p ω' ≤ ε
        rw [show K_opt.erase 2 = {1} from by decide, Finset.sum_singleton]
        norm_num [p, ε]
      · simp at hω
  have hKopt_depth : violationDepth K_opt βbar = -1 / 10 := by
    rw [violationDepth_def]
    have hcard : K_opt.card = 2 := by decide
    have hsum : ∑ ω ∈ K_opt, βbar ω = 11 / 10 := by
      rw [show K_opt = insert 1 {2} from rfl, Finset.sum_insert (by decide), Finset.sum_singleton]
      norm_num [βbar]
    rw [hcard, hsum]
    norm_num
  refine ⟨p, ε, βbar, K_opt, hp_prob, hsum_p, hε0, hε1, hβ_box, hβ_budget, hKopt_min,
    by rw [hKopt_depth]; norm_num, fun ϑ hϑ ↦ ?_⟩
  have hcard4 : Fintype.card (Fin 4) = 4 := Fintype.card_fin 4
  have hϑ0 : ϑ 0 = 0 := by
    have hge : βbar 0 ≤ βbar (ϑ 0) := by
      have h0le : (0 : Fin (Fintype.card (Fin 4))) ≤ ϑ.symm 0 := Fin.zero_le _
      simpa [Function.comp_apply, ϑ.apply_symm_apply] using hϑ h0le
    by_contra hne
    have hlt : βbar (ϑ 0) < βbar 0 := by
      generalize hw : ϑ 0 = w at hne ⊢
      fin_cases w <;> first | exact absurd rfl hne | norm_num [βbar]
    exact absurd hge (not_le_of_gt hlt)
  have hϑ3 : ϑ ⟨3, by simp⟩ = 3 := by
    have hle : βbar (ϑ ⟨3, by simp⟩) ≤ βbar 3 := by
      have hle3 : ϑ.symm 3 ≤ ⟨3, by simp⟩ :=
        Fin.le_iff_val_le_val.mpr (Nat.le_pred_of_lt (ϑ.symm 3).isLt)
      simpa [Function.comp_apply, ϑ.apply_symm_apply] using hϑ hle3
    by_contra hne
    have hlt : βbar 3 < βbar (ϑ ⟨3, by simp⟩) := by
      generalize hw : ϑ ⟨3, by simp⟩ = w at hne ⊢
      fin_cases w <;> first | exact absurd rfl hne | norm_num [βbar]
    exact absurd hle (not_le_of_gt hlt)
  have hpref0 : chainPrefix ϑ 0 = ∅ := chainPrefix_zero ϑ
  have hpref1 : chainPrefix ϑ 1 = {0} := by
    ext ω
    rw [mem_chainPrefix_iff, Finset.mem_singleton]
    refine ⟨fun hlt ↦ ?_, fun hω ↦ ?_⟩
    · have hlt1 : (ϑ.symm ω).val < 1 := by simpa [hcard4] using hlt
      have h0 : ϑ.symm ω = 0 := Fin.ext (by simp only [Fin.val_zero]; omega)
      rw [← ϑ.apply_symm_apply ω, h0, hϑ0]
    · subst hω; rw [ϑ.symm_apply_eq.mpr hϑ0.symm]; decide
  have hpref3 : chainPrefix ϑ ⟨3, by simp⟩ = ({0, 1, 2} : Finset (Fin 4)) := by
    ext ω
    rw [mem_chainPrefix_iff]
    constructor
    · intro hlt
      have hne3 : ω ≠ 3 := fun h3 ↦ by
        subst h3
        have hsymm : ϑ.symm 3 = ⟨3, by simp⟩ := ϑ.symm_apply_eq.mpr hϑ3.symm
        rw [hsymm] at hlt
        simp at hlt
      fin_cases ω <;> first | exact absurd rfl hne3 | decide
    · intro hω
      have hne3 : ω ≠ 3 := by
        fin_cases ω <;> first | exact absurd hω (by decide) | decide
      have hsymm_ne : ϑ.symm ω ≠ ⟨3, by simp⟩ := fun heq ↦
        hne3 ((ϑ.apply_symm_apply ω).symm.trans (congrArg ϑ heq |>.trans hϑ3))
      have hlt4 : (ϑ.symm ω).val < 4 := by simpa using (ϑ.symm ω).isLt
      have hne_val : (ϑ.symm ω).val ≠ 3 := fun hv ↦
        hsymm_ne (Fin.ext (by simpa using hv))
      change (ϑ.symm ω).val < 3
      omega
  have hpref2_eq : chainPrefix ϑ ⟨2, by simp⟩ = {0, ϑ ⟨1, by simp⟩} := by
    ext ω
    rw [mem_chainPrefix_iff, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro hlt
      have hv : (ϑ.symm ω).val = 0 ∨ (ϑ.symm ω).val = 1 := by
        change (ϑ.symm ω).val < 2 at hlt; omega
      rcases hv with h0 | h1
      · left; have : ϑ.symm ω = 0 := Fin.ext h0; rw [← ϑ.apply_symm_apply ω, this, hϑ0]
      · right; have : ϑ.symm ω = ⟨1, by simp⟩ := Fin.ext h1; rw [← ϑ.apply_symm_apply ω, this]
    · rintro (rfl | rfl)
      · rw [ϑ.symm_apply_eq.mpr hϑ0.symm]; decide
      · rw [Equiv.symm_apply_apply]; decide
  have hϑ1_opt : ϑ ⟨1, by simp⟩ = 1 ∨ ϑ ⟨1, by simp⟩ = 2 := by
    have hne0 : ϑ ⟨1, by simp⟩ ≠ 0 := by
      rw [← hϑ0]; exact ϑ.injective.ne (by simp [Fin.ext_iff])
    have hne3 : ϑ ⟨1, by simp⟩ ≠ 3 := by
      rw [← hϑ3]; exact ϑ.injective.ne (by simp [Fin.ext_iff])
    generalize hw : ϑ ⟨1, by simp⟩ = w at hne0 hne3 ⊢
    fin_cases w <;> first | exact absurd rfl hne0 | exact absurd rfl hne3 | simp
  have hmass0 : ∑ ω ∈ chainPrefix ϑ 0, p ω ≤ ε := by
    rw [hpref0, Finset.sum_empty]; norm_num [ε]
  have hmass1 : ∑ ω ∈ chainPrefix ϑ ⟨1, by simp⟩, p ω ≤ ε := by
    have hp1 : chainPrefix ϑ ⟨1, by simp⟩ = {0} := by
      ext ω
      rw [mem_chainPrefix_iff, Finset.mem_singleton]
      refine ⟨fun hlt ↦ ?_, fun hω ↦ ?_⟩
      · have h0 : ϑ.symm ω = 0 := Fin.ext (by
          simp only [Fin.val_zero]
          change (ϑ.symm ω).val < 1 at hlt
          omega)
        rw [← ϑ.apply_symm_apply ω, h0, hϑ0]
      · subst hω; rw [ϑ.symm_apply_eq.mpr hϑ0.symm]; decide
    rw [hp1, Finset.sum_singleton]; norm_num [p, ε]
  have hmass2 : ∑ ω ∈ chainPrefix ϑ ⟨2, by simp⟩, p ω ≤ ε := by
    rw [hpref2_eq]
    rcases hϑ1_opt with h1 | h2
    · rw [h1, Finset.sum_insert (by decide), Finset.sum_singleton]; norm_num [p, ε]
    · rw [h2, Finset.sum_insert (by decide), Finset.sum_singleton]; norm_num [p, ε]
  have hmass3 : ε < ∑ ω ∈ chainPrefix ϑ ⟨3, by simp⟩, p ω := by
    rw [hpref3]
    have hsum012 : ∑ ω ∈ ({0, 1, 2} : Finset (Fin 4)), p ω = 7 / 10 := by
      rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
      norm_num [p]
    rw [hsum012]
    norm_num [ε]
  have hKg_eq : greedyMinimalCoverOfEquiv p ε ϑ = ({0, 1, 2} : Finset (Fin 4)) := by
    rw [← hpref3]
    refine greedyMinimalCoverOfEquiv_eq_chainPrefix ϑ hmass3 fun k hk ↦ ?_
    have hk_val : k.val < 3 := by simpa using Fin.lt_def.mp hk
    have hcases : k = 0 ∨ k = ⟨1, by simp⟩ ∨ k = ⟨2, by simp⟩ := by
      rcases Nat.lt_trichotomy k.val 1 with h0 | h1 | hgt
      · left; exact Fin.ext (by simp only [Fin.val_zero]; omega)
      · right; left; exact Fin.ext (by simp [h1])
      · right; right; exact Fin.ext (by simp; omega)
    rcases hcases with rfl | rfl | rfl
    · exact hmass0
    · exact hmass1
    · exact hmass2
  dsimp only
  rw [hKg_eq]
  refine ⟨?_, by decide, fun hmin ↦ ?_, ?_, ?_⟩
  · rw [isProbCover_iff, ← hpref3]; exact hmass3
  · exact absurd (isMinimalProbCover_iff.mp hKopt_min).1
      ((isMinimalProbCover_iff.mp hmin).2 K_opt (by decide))
  · have hdepth_g : violationDepth ({0, 1, 2} : Finset (Fin 4)) βbar = 1 / 10 := by
      rw [violationDepth_def]
      have hcard : ({0, 1, 2} : Finset (Fin 4)).card = 3 := by decide
      have hsum : ∑ ω ∈ ({0, 1, 2} : Finset (Fin 4)), βbar ω = 19 / 10 := by
        rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
        norm_num [βbar]
      rw [hcard, hsum]; norm_num
    rw [hKopt_depth, hdepth_g]; norm_num
  · have hdepth_g : violationDepth ({0, 1, 2} : Finset (Fin 4)) βbar = 1 / 10 := by
      rw [violationDepth_def]
      have hcard : ({0, 1, 2} : Finset (Fin 4)).card = 3 := by decide
      have hsum : ∑ ω ∈ ({0, 1, 2} : Finset (Fin 4)), βbar ω = 19 / 10 := by
        rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
        norm_num [βbar]
      rw [hcard, hsum]; norm_num
    rw [hdepth_g]; norm_num

/-- **Repaired optimality of Algorithm 5 under uniform probabilities**:
when all scenarios have equal probability `p ω = c`, `ε < ∑ ω, p ω`, and `βbar ≤ 1`,
`greedyMinimalCoverOfEquiv p ε ϑ` along any nonincreasing ordering `Antitone (βbar ∘ ϑ)` returns a
minimal probability cover (`IsMinimalProbCover p ε K`) that simultaneously achieves minimum
cardinality and minimum `violationDepth K βbar` among all probability covers. -/
theorem isMinimalProbCover_and_min_violationDepth_of_uniform [Fintype Ω]
    {p : Ω → ℝ} {c ε : ℝ} (hp : ∀ ω, p ω = c) (hsum : ε < ∑ ω, p ω)
    {βbar : Ω → ℝ} (hβ1 : ∀ ω, βbar ω ≤ 1) {ϑ : Fin (Fintype.card Ω) ≃ Ω}
    (hϑ : Antitone (βbar ∘ ϑ)) :
    let K := greedyMinimalCoverOfEquiv p ε ϑ
    IsMinimalProbCover p ε K ∧
      ∀ K' : Finset Ω, IsProbCover p ε K' →
        K.card ≤ K'.card ∧ violationDepth K βbar ≤ violationDepth K' βbar := by
  classical
  let S : Finset (Fin (Fintype.card Ω + 1)) :=
    Finset.univ.filter fun k ↦ ε < ∑ ω ∈ chainPrefix ϑ k, p ω
  have hlast : Fin.last (Fintype.card Ω) ∈ S := by
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _, by simpa [chainPrefix_last] using hsum⟩
  have hS : S.Nonempty := ⟨Fin.last (Fintype.card Ω), hlast⟩
  let k₀ : Fin (Fintype.card Ω + 1) := S.min' hS
  have hk₀_cov : IsProbCover p ε (chainPrefix ϑ k₀) :=
    isProbCover_iff.mpr (Finset.mem_filter.mp (Finset.min'_mem S hS)).2
  have hk₀_min : ∀ k < k₀, ∑ ω ∈ chainPrefix ϑ k, p ω ≤ ε := fun k hk ↦ by
    by_contra hlt
    exact absurd (Finset.min'_le S k (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      lt_of_not_ge hlt⟩)) (not_le_of_gt hk)
  have hK_eq : greedyMinimalCoverOfEquiv p ε ϑ = chainPrefix ϑ k₀ :=
    greedyMinimalCoverOfEquiv_eq_chainPrefix ϑ (isProbCover_iff.mp hk₀_cov) hk₀_min
  have hcard_K : (chainPrefix ϑ k₀).card = k₀.val := card_chainPrefix ϑ k₀
  have hcard_le_all : ∀ K' : Finset Ω, IsProbCover p ε K' → k₀.val ≤ K'.card := by
    intro K' hK'
    by_contra hlt
    have hlt' : K'.card < k₀.val := lt_of_not_ge hlt
    let k' : Fin (Fintype.card Ω + 1) := ⟨K'.card, lt_trans hlt' k₀.isLt⟩
    have hcov_k' : ε < ∑ ω ∈ chainPrefix ϑ k', p ω := by
      have hsum1 : ∑ ω ∈ K', p ω = (K'.card : ℝ) * c := by
        simp only [hp, Finset.sum_const, nsmul_eq_mul]
      have hsum2 : ∑ ω ∈ chainPrefix ϑ k', p ω = (k'.val : ℝ) * c := by
        simp only [hp, Finset.sum_const, nsmul_eq_mul, card_chainPrefix ϑ k']
      rw [isProbCover_iff, hsum1] at hK'
      rwa [hsum2]
    exact absurd hcov_k' (not_lt.mpr (hk₀_min k' hlt'))
  have hmin_cov : IsMinimalProbCover p ε (chainPrefix ϑ k₀) := by
    rw [isMinimalProbCover_iff]
    refine ⟨hk₀_cov, fun K'' hK'' hcov'' ↦ ?_⟩
    have hle := hcard_le_all K'' hcov''
    have hlt := Finset.card_lt_card hK''
    omega
  refine ⟨hK_eq ▸ hmin_cov, fun K' hK' ↦ ?_⟩
  rw [hK_eq]
  refine ⟨hcard_K ▸ hcard_le_all K' hK', ?_⟩
  rcases Nat.eq_zero_or_pos k₀.val with hk0 | hk0_pos
  · have hpref0 : chainPrefix ϑ k₀ = ∅ := by
      have hk_zero : k₀ = 0 := Fin.ext hk0
      rw [hk_zero, chainPrefix_zero]
    rw [hpref0, violationDepth_empty, violationDepth_eq_sum_one_sub]
    have hnn : 0 ≤ ∑ ω ∈ K', (1 - βbar ω) :=
      Finset.sum_nonneg fun ω _ ↦ sub_nonneg.mpr (hβ1 ω)
    linarith
  · obtain ⟨K'', hK''_sub, hK''_card⟩ := Finset.exists_subset_card_eq (hcard_le_all K' hK')
    have hk_le_card : k₀.val - 1 < Fintype.card Ω := by
      have := k₀.isLt
      omega
    let idxLast : Fin (Fintype.card Ω) := ⟨k₀.val - 1, hk_le_card⟩
    let t : ℝ := βbar (ϑ idxLast)
    have hge_t : ∀ ω ∈ chainPrefix ϑ k₀, t ≤ βbar ω := fun ω hω ↦ by
      rw [mem_chainPrefix_iff] at hω
      have hle_idx : ϑ.symm ω ≤ idxLast := Fin.le_iff_val_le_val.mpr (by
        change (ϑ.symm ω).val ≤ k₀.val - 1; omega)
      simpa [t, Function.comp_apply, ϑ.apply_symm_apply] using hϑ hle_idx
    have hle_t : ∀ ω ∉ chainPrefix ϑ k₀, βbar ω ≤ t := fun ω hω ↦ by
      rw [mem_chainPrefix_iff] at hω
      have hle_idx : idxLast ≤ ϑ.symm ω := Fin.le_iff_val_le_val.mpr (by
        change k₀.val - 1 ≤ (ϑ.symm ω).val; omega)
      simpa [t, Function.comp_apply, ϑ.apply_symm_apply] using hϑ hle_idx
    have hcard_sdiff : (chainPrefix ϑ k₀ \ K'').card = (K'' \ chainPrefix ϑ k₀).card := by
      have heq1 := Finset.card_sdiff_add_card_inter (chainPrefix ϑ k₀) K''
      have heq2 := Finset.card_sdiff_add_card_inter K'' (chainPrefix ϑ k₀)
      rw [Finset.inter_comm] at heq2
      omega
    have hsum_ge_t : ((chainPrefix ϑ k₀ \ K'').card : ℝ) * t ≤
        ∑ ω ∈ chainPrefix ϑ k₀ \ K'', βbar ω := by
      calc ((chainPrefix ϑ k₀ \ K'').card : ℝ) * t
          = ∑ _ω ∈ chainPrefix ϑ k₀ \ K'', t := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ ω ∈ chainPrefix ϑ k₀ \ K'', βbar ω :=
          Finset.sum_le_sum fun ω hω ↦ hge_t ω (Finset.mem_sdiff.mp hω).1
    have hsum_le_t : ∑ ω ∈ K'' \ chainPrefix ϑ k₀, βbar ω ≤
        ((K'' \ chainPrefix ϑ k₀).card : ℝ) * t := by
      calc ∑ ω ∈ K'' \ chainPrefix ϑ k₀, βbar ω
          ≤ ∑ _ω ∈ K'' \ chainPrefix ϑ k₀, t :=
            Finset.sum_le_sum fun ω hω ↦ hle_t ω (Finset.mem_sdiff.mp hω).2
        _ = ((K'' \ chainPrefix ϑ k₀).card : ℝ) * t := by rw [Finset.sum_const, nsmul_eq_mul]
    have hdiff_sum : ∑ ω ∈ K'', βbar ω ≤ ∑ ω ∈ chainPrefix ϑ k₀, βbar ω := by
      have hsplit (A B : Finset Ω) :
          ∑ ω ∈ A \ B, βbar ω + ∑ ω ∈ A ∩ B, βbar ω = ∑ ω ∈ A, βbar ω := by
        rw [← Finset.sum_union (Finset.disjoint_sdiff_inter A B), Finset.sdiff_union_inter]
      have h1 := hsplit (chainPrefix ϑ k₀) K''
      have h2 := hsplit K'' (chainPrefix ϑ k₀)
      rw [Finset.inter_comm] at h2
      have hct : ((chainPrefix ϑ k₀ \ K'').card : ℝ) * t =
          ((K'' \ chainPrefix ϑ k₀).card : ℝ) * t := by rw [hcard_sdiff]
      linarith [h1, h2, hsum_ge_t, hsum_le_t, hct]
    have hdepth_K'' : violationDepth (chainPrefix ϑ k₀) βbar ≤ violationDepth K'' βbar := by
      rw [violationDepth_def, violationDepth_def, hcard_K, hK''_card]
      linarith [hdiff_sum]
    have hdepth_K' : violationDepth K'' βbar ≤ violationDepth K' βbar := by
      rw [violationDepth_eq_sum_one_sub, violationDepth_eq_sum_one_sub]
      have hsub_sum := Finset.sum_le_sum_of_subset_of_nonneg hK''_sub fun ω _ _ ↦
        sub_nonneg.mpr (hβ1 ω)
      linarith
    exact hdepth_K''.trans hdepth_K'

end ModularSeparation

end Papers.arxiv_2609_33946
