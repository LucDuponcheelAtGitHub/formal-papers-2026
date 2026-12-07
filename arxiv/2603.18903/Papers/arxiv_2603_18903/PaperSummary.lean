module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Simone Baldassarri, Maike C. de Jongh,
   "Optimal strategies for controlled growth in metastable Kawasaki dynamics", arXiv:2603.18903,
   https://arxiv.org/abs/2603.18903. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import «Papers».arxiv_2603_18903.IsingKawasaki
public import «Papers».arxiv_2603_18903.IsingRobustness
public import «Papers».arxiv_2603_18903.AuxiliaryMDP
public import «Papers».arxiv_2603_18903.FirstRewardOptimality
public import «Papers».arxiv_2603_18903.SecondRewardCounterexamples
public import «Papers».arxiv_2603_18903.SecondRewardOptimality

import Mathlib.Tactic.NormNum

/-!
# Literal Refutation of Lemma 2.1 and Standing-Hypothesis Non-Vacuity

Collects the formal refutations of Lemma 2.1 (`Final_2.0__October_2025_.tex`, line 396) under all
standing Ising Kawasaki hypotheses (both boundary-unrestricted and interior-restricted), existence
of optimal stationary policies for `auxMDP2`, and a joint non-vacuity witness instantiating every
standing hypothesis of `arXiv:2603.18903v1`.

## Main declarations

- `Papers.arxiv_2603_18903.not_robust_rectangle_literal`: Formal negation of the literal
  open-boundary rectangular-cluster equivalence of Lemma 2.1.
- `Papers.arxiv_2603_18903.not_robust_interior_rectangle_literal`: Formal negation of the
  interior-restricted rectangular-cluster equivalence of Lemma 2.1 for `5 ≤ L`.
- `Papers.arxiv_2603_18903.exists_optimal_auxMDP2`: Existence of an optimal stationary
  deterministic policy for `auxMDP2`.
- `Papers.arxiv_2603_18903.standing_hypotheses_nonvacuity`: Joint inhabitance of all §2.1–2.3
  standing hypotheses together with a robust interior `2 × 2` cluster and optimal policies for
  both `auxMDP1` and `auxMDP2`.
-/

public section

namespace Papers.arxiv_2603_18903

open Optimization
open scoped Papers.arxiv_2603_18903 Papers.arxiv_2603_18903.AuxAction

/-- Formal refutation of the literal statement of Lemma 2.1 (`Final_2.0__October_2025_.tex`,
lines 396–398) under all standing hypotheses `3 ≤ L`, `0 < U`, `(3 / 2) * U < Δ`, and `Δ < 2 * U`:
there exists a single rectangular cluster with minimal side length strictly greater than `1` that
is not robust (e.g. a boundary-touching `2 × 2` cluster, as well as `fullConfig L`). -/
theorem not_robust_rectangle_literal {L : ℕ} (hL : 3 ≤ L) {U Δ : ℝ} (hU : 0 < U)
    (hΔ_low : (3 / 2) * U < Δ) (hΔ_high : Δ < 2 * U) :
    ¬ (∀ η : Config L, IsRobust U Δ η ↔ IsSingleRectCluster L η ∧ 1 < circumscribingMinSide L η) :=
  by
  intro h
  obtain ⟨η, hrect, hside, hnot⟩ :=
    not_lemma_robust_rectangle_boundary_counterexample hL hU hΔ_low hΔ_high
  exact hnot ((h η).mpr ⟨hrect, hside⟩)

/-- Formal refutation of the interior-restricted version of Lemma 2.1
(`Final_2.0__October_2025_.tex`, lines 396–398) under `5 ≤ L`, `0 < U`, `(3 / 2) * U < Δ`, and
`Δ < 2 * U`: the interior `2 × 4` rectangle `{1, 2} × {1, 2, 3, 4} ⊆ Λ₀` has minimal side
length `2 > 1` yet fails `IsRobust U Δ η` (`V_η ≤ Δ < 2U`). -/
theorem not_robust_interior_rectangle_literal {L : ℕ} (hL : 5 ≤ L) {U Δ : ℝ} (hU : 0 < U)
    (hΔ_low : (3 / 2) * U < Δ) (hΔ_high : Δ < 2 * U) :
    ¬ (∀ η : Config L,
      IsRobust U Δ η ↔ IsInteriorRectCluster L η ∧ 1 < circumscribingMinSide L η) := by
  intro h
  obtain ⟨η, hintRect, hside, hnot⟩ :=
    not_interior_two_by_four_robust hL hU hΔ_low hΔ_high
  exact hnot ((h η).mpr ⟨hintRect, hside⟩)

/-- There exists an optimal stationary deterministic policy for `auxMDP2 L U lam`. -/
theorem exists_optimal_auxMDP2 {L : ℕ} (hL : 5 ≤ L) {U lam : ℝ} (hlam0 : 0 < lam)
    (hlam1 : lam < 1) :
    ∃ dStar : AuxState L → AuxAction,
      (auxMDP2 L U lam hL hlam0.le hlam1).IsOptimal dStar := by
  classical
  let M := auxMDP2 L U lam hL hlam0.le hlam1
  let vStar := optValue2 L U lam hL hlam0 hlam1
  have hex : ∀ s : AuxState L, ∃ a, a ∈ M.optimalActions vStar s :=
    fun s ↦ M.optimalActions_nonempty vStar s
  choose dStar hdStar using hex
  have hpol : M.IsPolicy dStar := (M.isPolicy_iff dStar).mpr fun s ↦
    (M.mem_optimalActions_iff vStar s (dStar s)).mp (hdStar s) |>.1
  exact ⟨dStar,
    (M.isOptimal_iff_of_bellmanOptOp_eq (bellmanOptOp_optValue2_eq hL hlam0 hlam1) hpol).mpr
    hdStar⟩

/-- Joint standing-hypothesis non-vacuity witness for `arXiv:2603.18903v1`: exhibits concrete
parameters `L = 5`, `U = 1`, `Δ = 7 / 4`, `β = 1`, `λ = 1 / 2` satisfying all §2.1–2.3 standing
hypotheses, together with a robust interior `2 × 2` cluster `η` (`IsRobust U Δ η`), a non-robust
`fullConfig L`, an optimal policy `d₁*` for `auxMDP1`, and an optimal policy `d₂*` for `auxMDP2`. -/
theorem standing_hypotheses_nonvacuity :
    ∃ (L : ℕ) (U Δ β lam : ℝ)
      (hL : 5 ≤ L) (hlam0 : 0 ≤ lam) (hlam1 : lam < 1)
      (η : Config L) (d₁ d₂ : AuxState L → AuxAction),
      0 < U ∧ (3 / 2) * U < Δ ∧ Δ < 2 * U ∧ 0 < β ∧ 0 < lam ∧
      IsInteriorRectCluster L η ∧
      IsRobust U Δ η ∧
      ¬ IsRobust U Δ (fullConfig L) ∧
      (∑ ζ : Config L, gibbsMeasure U Δ β ζ = 1) ∧
      (auxMDP1 L lam hL hlam0 hlam1).IsOptimal d₁ ∧
      (auxMDP2 L U lam hL hlam0 hlam1).IsOptimal d₂ := by
  let L : ℕ := 5
  let U : ℝ := 1
  let Δ : ℝ := 7 / 4
  let β : ℝ := 1
  let lam : ℝ := 1 / 2
  have hL : 5 ≤ L := by decide
  have hU : 0 < U := by norm_num [U]
  have hΔ_low : (3 / 2) * U < Δ := by norm_num [U, Δ]
  have hΔ_high : Δ < 2 * U := by norm_num [U, Δ]
  have hβ : 0 < β := by norm_num [β]
  have hlam0 : 0 < lam := by norm_num [lam]
  have hlam1 : lam < 1 := by norm_num [lam]
  let η : Config L := fun z ↦ decide (1 ≤ z.1.val ∧ z.1.val ≤ 2 ∧ 1 ≤ z.2.val ∧ z.2.val ≤ 2)
  have hrect : ∀ z : Box L, η z = true ↔
      (1 ≤ z.1.val ∧ z.1.val ≤ 2 ∧ 1 ≤ z.2.val ∧ z.2.val ≤ 2) := fun z ↦ by simp [η]
  have hintRect : IsInteriorRectCluster L η :=
    (isInteriorRectCluster_iff L η).mpr
      ⟨1, 2, 1, 2, by decide, by decide, by decide, by decide, by decide, by decide, hrect⟩
  have hrob : IsRobust U Δ η :=
    isRobust_of_interior_two_by_two hU hΔ_low hΔ_high (by omega) (by omega) (by omega) (by omega)
      hrect
  have hnrob : ¬ IsRobust U Δ (fullConfig L) :=
    not_isRobust_fullConfig hU (by norm_num [Δ]) L
  obtain ⟨d₁, hd₁⟩ := exists_optimal_auxMDP1 hL hlam0 hlam1
  obtain ⟨d₂, hd₂⟩ := exists_optimal_auxMDP2 hL hlam0 hlam1
  exact ⟨L, U, Δ, β, lam, hL, hlam0.le, hlam1, η, d₁, d₂,
    hU, hΔ_low, hΔ_high, hβ, hlam0, hintRect, hrob, hnrob, sum_gibbsMeasure_eq_one U Δ β L,
    hd₁, hd₂⟩

end Papers.arxiv_2603_18903
