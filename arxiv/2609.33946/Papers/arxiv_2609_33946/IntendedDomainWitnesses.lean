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

public import Papers.arxiv_2609_33946.RecourseCut

/-!
# Joint Intended-Domain Witnesses for Chance-Constrained Intersection Cuts

Explicit non-degenerate finite-dimensional joint inhabitation witnesses for the three main
intersection-cut theorems formalized from Soumya Ranjan Pathy and Hamed Rahimian, *An Intersection
Cutting Plane Algorithm for Chance-Constrained Programs with Finite Support* (`arXiv:2609.33946v1`):

- `exists_nondegenerate_submodularCut_witness_fin_three`: joint non-degenerate witness for
  `submodularIntersectionCut_valid_and_violated` on `Fin 3` with heterogeneous requirements,
  non-uniform scenario probabilities, nontrivial tableau rays, and feasible solution.
- `exists_nondegenerate_modularCut_witness_fin_three`: joint non-degenerate witness for
  `modularIntersectionCut_valid_and_violated` on `Fin 3` with non-uniform scenario probabilities
  and minimal probability cover `{0, 1}`.
- `exists_nondegenerate_recourseShiftedCut_witness_fin_two`: joint non-degenerate witness for
  `recourseShiftedSubmodularIntersectionCut_valid_and_violated` on `Fin 2` with strictly distinct
  recourse optimal values `u^0(α) = -1 < 0 = u^1(α)` and nontrivial cone `C`.

## Main declarations (in `namespace Papers.arxiv_2609_33946`)

- `exists_nondegenerate_submodularCut_witness_fin_three`,
  `exists_nondegenerate_modularCut_witness_fin_three`,
  `exists_nondegenerate_recourseShiftedCut_witness_fin_two`.
-/

public section

open scoped BigOperators Matrix

namespace Papers.arxiv_2609_33946

open Optimization.Combinatorial

/-! ### Non-Degenerate Joint Intended-Domain Witnesses -/

section JointDomainWitnesses

private lemma cone_coords_fin_two {E : Type*} [AddCommGroup E] [Module ℝ E]
    (xbar : E) (rx : Fin 2 → E) (φ : Fin 2 → E → ℝ)
    (hφ : ∀ (s : Fin 2 → ℝ) (j : Fin 2), φ j (xbar + ∑ k, s k • rx k) = s j) :
    let P : Set E := {q | ∃ s : Fin 2 → ℝ, (∀ j, 0 ≤ s j) ∧ q = xbar + ∑ j, s j • rx j}
    (∀ q ∈ P, ∀ j, 0 ≤ φ j q) ∧
      (∀ q ∈ P, q = xbar + ∑ j, φ j q • rx j) ∧
      (∀ j, φ j xbar = 0) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro q ⟨s, hs, rfl⟩ j
    rw [hφ s j]
    exact hs j
  · rintro q ⟨s, -, rfl⟩
    simp only [hφ]
  · intro j
    have h0 := hφ (fun _ ↦ 0) j
    simpa only [zero_smul, Finset.sum_const_zero, add_zero] using h0

/-- Joint non-degenerate intended-domain witness for `submodularIntersectionCut_valid_and_violated`
(`Fin 3` scenarios with strictly heterogeneous requirement vector `h = ![2, 1, 0]`, non-uniform
probabilities `p = ![1/4, 1/4, 1/2]`, `ε = 1/2`, polyhedron `X = ℝ_+^1`, fractional apex
`(0, ![1/2, 1/2, 0])`, and two nontrivial rays containing feasible binary-indicator solution
`(![2], ![0, 0, 1])` where the intersection cut attains `1 ≤ 2 > 0`). -/
theorem exists_nondegenerate_submodularCut_witness_fin_three :
    ∃ (X : Set (Fin 1 → ℝ)) (A : Matrix (Fin 1) (Fin 1) ℝ) (b : Fin 3 → Fin 1 → ℝ)
      (p : Fin 3 → ℝ) (ε : ℝ) (π : Fin 3 → ℝ) (xbar : Fin 1 → ℝ) (βbar : Fin 3 → ℝ)
      (P : Set ((Fin 1 → ℝ) × (Fin 3 → ℝ))) (rx : Fin 2 → Fin 1 → ℝ)
      (rβ : Fin 2 → Fin 3 → ℝ) (φ : Fin 2 → ((Fin 1 → ℝ) × (Fin 3 → ℝ)) → ℝ)
      (x_feas : Fin 1 → ℝ) (β_feas : Fin 3 → ℝ),
      (∀ ω, 0 < p ω ∧ p ω ≤ ε) ∧ ∑ ω, p ω = 1 ∧ 0 < ε ∧ ε < 1 ∧
      (∀ ω, 0 ≤ b ω 0) ∧ (b 0 0 ≠ b 1 0) ∧ (p 0 ≠ p 2) ∧
      π ∈ epmSet (fun ω ↦ b ω 0) ∧
      (A *ᵥ xbar) 0 < π ⬝ᵥ (fun ω ↦ 1 - βbar ω) ∧
      (∀ q ∈ P, ∀ j, 0 ≤ φ j q) ∧
      (∀ q ∈ P, q = (xbar, βbar) + ∑ j, φ j q • (rx j, rβ j)) ∧
      (∀ j, φ j (xbar, βbar) = 0) ∧
      (x_feas, β_feas) ∈ P ∧
      IsDetEquivFeasible X (fun ω ↦ nonRecourseScenarioSet A (b ω)) p ε x_feas β_feas ∧
      (∀ q ∈ P, IsDetEquivFeasible X (fun ω ↦ nonRecourseScenarioSet A (b ω)) p ε q.1 q.2 →
          1 ≤ ∑ j, max 0 ((A 0 ⬝ᵥ rx j + π ⬝ᵥ rβ j) /
            ((π ⬝ᵥ fun ω ↦ 1 - βbar ω) - A 0 ⬝ᵥ xbar)) * φ j q) ∧
        ∑ j, max 0 ((A 0 ⬝ᵥ rx j + π ⬝ᵥ rβ j) /
          ((π ⬝ᵥ fun ω ↦ 1 - βbar ω) - A 0 ⬝ᵥ xbar)) * φ j (xbar, βbar) < 1 := by
  classical
  let X : Set (Fin 1 → ℝ) := {x | 0 ≤ x 0}
  let A : Matrix (Fin 1) (Fin 1) ℝ := 1
  let b : Fin 3 → Fin 1 → ℝ := ![fun _ ↦ 2, fun _ ↦ 1, fun _ ↦ 0]
  let p : Fin 3 → ℝ := ![(1 / 4 : ℝ), 1 / 4, 1 / 2]
  let ε : ℝ := 1 / 2
  let ϑ₀ : Fin (Fintype.card (Fin 3)) ≃ Fin 3 := finCongr (Fintype.card_fin 3)
  let h : Fin 3 → ℝ := fun ω ↦ b ω 0
  let π : Fin 3 → ℝ := greedyVec (submodularReqFn h) ϑ₀
  let xbar : Fin 1 → ℝ := 0
  let βbar : Fin 3 → ℝ := ![(1 / 2 : ℝ), 1 / 2, 0]
  let rx : Fin 2 → Fin 1 → ℝ := fun _ _ ↦ 1
  let rβ : Fin 2 → Fin 3 → ℝ :=
    ![fun ω ↦ ![(-1 / 2 : ℝ), 0, 1] ω, fun ω ↦ ![(0 : ℝ), -1 / 2, 0] ω]
  let φ : Fin 2 → ((Fin 1 → ℝ) × (Fin 3 → ℝ)) → ℝ :=
    ![fun q ↦ -2 * (q.2 0 - 1 / 2), fun q ↦ -2 * (q.2 1 - 1 / 2)]
  let P : Set ((Fin 1 → ℝ) × (Fin 3 → ℝ)) :=
    {q | ∃ s : Fin 2 → ℝ, (∀ j, 0 ≤ s j) ∧ q = (xbar, βbar) + ∑ j, s j • (rx j, rβ j)}
  let x_feas : Fin 1 → ℝ := fun _ ↦ 2
  let β_feas : Fin 3 → ℝ := ![0, 0, 1]
  have hh_nn : ∀ ω, 0 ≤ h ω := fun ω ↦ by fin_cases ω <;> norm_num [h, b]
  have hsum_p : ∑ ω, p ω = 1 := by norm_num [p, Fin.sum_univ_three]
  have hε1 : ε < 1 := by norm_num [ε]
  have hπ_epm : π ∈ epmSet h := by
    rw [epmSet_eq_extendedPolymatroid]
    exact greedyVec_mem_extendedPolymatroid (submodularReqFn_empty h)
      (isSubmodular_submodularReqFn hh_nn) ϑ₀
  have hcard3 : Fintype.card (Fin 3) = 3 := Fintype.card_fin 3
  have hp0 : chainPrefix ϑ₀ 0 = ∅ := chainPrefix_zero ϑ₀
  have hp1 : chainPrefix ϑ₀ ⟨1, by simp [hcard3]⟩ = {0} := by
    ext k
    rw [mem_chainPrefix_iff, Finset.mem_singleton]
    refine ⟨fun hk ↦ ?_, fun hk ↦ ?_⟩
    · have hk1 : (ϑ₀.symm k).val < 1 := hk
      have h0v : (ϑ₀.symm k).val = 0 := by omega
      have h0e : ϑ₀.symm k = ⟨0, by simp [hcard3]⟩ := Fin.ext h0v
      have h0k := congrArg ϑ₀ h0e
      rw [ϑ₀.apply_symm_apply] at h0k
      exact h0k
    · subst hk; simp [ϑ₀]
  have hp2 : chainPrefix ϑ₀ ⟨2, by simp [hcard3]⟩ = {0, 1} := by
    ext k
    rw [mem_chainPrefix_iff, Finset.mem_insert, Finset.mem_singleton]
    refine ⟨fun hk ↦ ?_, fun hk ↦ ?_⟩
    · have hk2 : (ϑ₀.symm k).val < 2 := hk
      fin_cases k
      · left; rfl
      · right; rfl
      · change (2 : ℕ) < 2 at hk2; omega
    · rcases hk with rfl | rfl <;> simp [ϑ₀]
  have hp3 : chainPrefix ϑ₀ ⟨3, by simp [hcard3]⟩ = Finset.univ := by
    have hsuc : (⟨3, by simp [hcard3]⟩ : Fin (Fintype.card (Fin 3) + 1)) =
        Fin.last (Fintype.card (Fin 3)) := Fin.ext (by simp [hcard3])
    rw [hsuc, chainPrefix_last]
  have h01 : submodularReqFn h {0, 1} = 2 := by
    rw [submodularReqFn_of_nonempty h (by decide),
      Finset.sup'_insert (H := Finset.singleton_nonempty 1), Finset.sup'_singleton]
    norm_num [h, b]
  have huniv : submodularReqFn h Finset.univ = 2 := by
    rw [submodularReqFn_of_nonempty h Finset.univ_nonempty]
    refine le_antisymm (Finset.sup'_le _ _ fun k _ ↦ by fin_cases k <;> norm_num [h, b]) ?_
    have hle : h 0 ≤ Finset.univ.sup' Finset.univ_nonempty h :=
      Finset.le_sup' h (Finset.mem_univ (0 : Fin 3))
    norm_num [h, b] at hle ⊢
    exact hle
  have hπ_eval : π = ![(2 : ℝ), 0, 0] := by
    ext ω
    fin_cases ω
    · change greedyVec (submodularReqFn h) ϑ₀ (ϑ₀ ⟨0, by simp [hcard3]⟩) = 2
      rw [greedyVec_sigma]
      change submodularReqFn h (chainPrefix ϑ₀ ⟨1, by simp [hcard3]⟩) -
        submodularReqFn h (chainPrefix ϑ₀ 0) = 2
      rw [hp1, hp0, submodularReqFn_singleton, submodularReqFn_empty, sub_zero]
      norm_num [h, b]
    · change greedyVec (submodularReqFn h) ϑ₀ (ϑ₀ ⟨1, by simp [hcard3]⟩) = 0
      rw [greedyVec_sigma]
      change submodularReqFn h (chainPrefix ϑ₀ ⟨2, by simp [hcard3]⟩) -
        submodularReqFn h (chainPrefix ϑ₀ ⟨1, by simp [hcard3]⟩) = 0
      rw [hp2, hp1, h01, submodularReqFn_singleton]
      norm_num [h, b]
    · change greedyVec (submodularReqFn h) ϑ₀ (ϑ₀ ⟨2, by simp [hcard3]⟩) = 0
      rw [greedyVec_sigma]
      change submodularReqFn h (chainPrefix ϑ₀ ⟨3, by simp [hcard3]⟩) -
        submodularReqFn h (chainPrefix ϑ₀ ⟨2, by simp [hcard3]⟩) = 0
      rw [hp3, hp2, huniv, h01, sub_self]
  have hlt : (A *ᵥ xbar) 0 < π ⬝ᵥ (fun ω ↦ 1 - βbar ω) := by
    rw [hπ_eval]
    norm_num [A, xbar, βbar, dotProduct, Fin.sum_univ_three]
  obtain ⟨hnn, hrep, hqbar0⟩ := cone_coords_fin_two (xbar, βbar) (fun j ↦ (rx j, rβ j)) φ
    fun s j ↦ by fin_cases j <;> · dsimp only [φ, βbar, rβ]; norm_num [Fin.sum_univ_two]; ring
  have hfeas_P : (x_feas, β_feas) ∈ P := by
    refine ⟨![1, 1], fun j ↦ by fin_cases j <;> norm_num, ?_⟩
    ext k
    · fin_cases k
      norm_num [x_feas, xbar, rx, Prod.fst_sum, Fin.sum_univ_two]
    · fin_cases k <;> norm_num [β_feas, βbar, rβ, Prod.snd_sum, Fin.sum_univ_two]
  have hfeas_det :
      IsDetEquivFeasible X (fun ω ↦ nonRecourseScenarioSet A (b ω)) p ε x_feas β_feas := by
    simp only [isDetEquivFeasible_iff, mem_nonRecourseScenarioSet_iff]
    refine ⟨by norm_num [X, x_feas], fun ω ↦ by fin_cases ω <;> simp [β_feas], fun ω h0 k ↦ ?_,
      by norm_num [p, β_feas, ε, Fin.sum_univ_three]⟩
    fin_cases k
    fin_cases ω
    · norm_num [A, x_feas, b]
    · norm_num [A, x_feas, b]
    · norm_num [β_feas] at h0
  have hcut := submodularIntersectionCut_valid_and_violated (X := X) (0 : Fin 1) hh_nn hsum_p hε1
    hπ_epm hlt hnn hrep hqbar0
  exact ⟨X, A, b, p, ε, π, xbar, βbar, P, rx, rβ, φ, x_feas, β_feas,
    fun ω ↦ by fin_cases ω <;> norm_num [p, ε], hsum_p, by norm_num [ε], hε1, hh_nn,
    by norm_num [b], by norm_num [p], hπ_epm, hlt, hnn, hrep, hqbar0, hfeas_P, hfeas_det,
    hcut.1, hcut.2⟩

/-- Joint non-degenerate intended-domain witness for `modularIntersectionCut_valid_and_violated`
(`Fin 3` scenarios with non-uniform probabilities `p = ![1/4, 3/8, 3/8]`, minimal cover
`K = {0, 1}`, heterogeneous constraints, fractional point `(![0], ![4/5, 4/5, 0])` strictly
violating `∑_{ω ∈ K} βbar ω = 8/5 > 1 = |K| - 1`, and two nontrivial rays containing
`(![2], ![0, 1, 0])`). -/
theorem exists_nondegenerate_modularCut_witness_fin_three :
    ∃ (X : Set (Fin 1 → ℝ)) (P_scen : Fin 3 → Set (Fin 1 → ℝ)) (p : Fin 3 → ℝ) (ε : ℝ)
      (K : Finset (Fin 3)) (xbar : Fin 1 → ℝ) (βbar : Fin 3 → ℝ)
      (P : Set ((Fin 1 → ℝ) × (Fin 3 → ℝ))) (rx : Fin 2 → Fin 1 → ℝ)
      (rβ : Fin 2 → Fin 3 → ℝ) (φ : Fin 2 → ((Fin 1 → ℝ) × (Fin 3 → ℝ)) → ℝ)
      (x_feas : Fin 1 → ℝ) (β_feas : Fin 3 → ℝ),
      (∀ ω, 0 < p ω ∧ p ω ≤ ε) ∧ ∑ ω, p ω = 1 ∧ 0 < ε ∧ ε < 1 ∧ (p 0 ≠ p 1) ∧
      IsMinimalProbCover p ε K ∧ ((K.card : ℝ) - 1 < ∑ ω ∈ K, βbar ω) ∧
      (∀ q ∈ P, ∀ j, 0 ≤ φ j q) ∧
      (∀ q ∈ P, q = (xbar, βbar) + ∑ j, φ j q • (rx j, rβ j)) ∧
      (∀ j, φ j (xbar, βbar) = 0) ∧
      (x_feas, β_feas) ∈ P ∧
      IsDetEquivFeasible X P_scen p ε x_feas β_feas ∧
      (∀ q ∈ P, IsDetEquivFeasible X P_scen p ε q.1 q.2 →
          1 ≤ ∑ j, max 0 ((∑ ω ∈ K, rβ j ω) / (((K.card : ℝ) - 1) - ∑ ω ∈ K, βbar ω)) *
            φ j q) ∧
        ∑ j, max 0 ((∑ ω ∈ K, rβ j ω) / (((K.card : ℝ) - 1) - ∑ ω ∈ K, βbar ω)) *
          φ j (xbar, βbar) < 1 := by
  let X : Set (Fin 1 → ℝ) := {x | 0 ≤ x 0}
  let A : Matrix (Fin 1) (Fin 1) ℝ := 1
  let b : Fin 3 → Fin 1 → ℝ := ![fun _ ↦ 2, fun _ ↦ 1, fun _ ↦ 0]
  let P_scen : Fin 3 → Set (Fin 1 → ℝ) := fun ω ↦ nonRecourseScenarioSet A (b ω)
  let p : Fin 3 → ℝ := ![(1 / 4 : ℝ), 3 / 8, 3 / 8]
  let ε : ℝ := 1 / 2
  let K : Finset (Fin 3) := {0, 1}
  let xbar : Fin 1 → ℝ := 0
  let βbar : Fin 3 → ℝ := ![(4 / 5 : ℝ), 4 / 5, 0]
  let rx : Fin 2 → Fin 1 → ℝ := fun _ _ ↦ 2
  let rβ : Fin 2 → Fin 3 → ℝ :=
    ![fun ω ↦ ![(-4 / 5 : ℝ), 1 / 5, 0] ω, fun ω ↦ ![(0 : ℝ), -4 / 5, 0] ω]
  let φ : Fin 2 → ((Fin 1 → ℝ) × (Fin 3 → ℝ)) → ℝ :=
    ![fun q ↦ (-5 / 4) * (q.2 0 - 4 / 5),
      fun q ↦ (-5 / 4) * ((q.2 1 - 4 / 5) + (1 / 4) * (q.2 0 - 4 / 5))]
  let P : Set ((Fin 1 → ℝ) × (Fin 3 → ℝ)) :=
    {q | ∃ s : Fin 2 → ℝ, (∀ j, 0 ≤ s j) ∧ q = (xbar, βbar) + ∑ j, s j • (rx j, rβ j)}
  let x_feas : Fin 1 → ℝ := fun _ ↦ 2
  let β_feas : Fin 3 → ℝ := ![0, 1, 0]
  have hp_prob : ∀ ω, 0 < p ω ∧ p ω ≤ ε := fun ω ↦ by fin_cases ω <;> norm_num [p, ε]
  have hp_nn : ∀ ω, 0 ≤ p ω := fun ω ↦ (hp_prob ω).1.le
  have hmin : IsMinimalProbCover p ε K := by
    rw [isMinimalProbCover_iff_forall_erase_le hp_nn]
    refine ⟨?_, fun ω hω ↦ ?_⟩
    · rw [isProbCover_iff]
      have hsum : ∑ ω ∈ K, p ω = 5 / 8 := by
        rw [show K = insert 0 {1} from rfl, Finset.sum_insert (by decide), Finset.sum_singleton]
        norm_num [p]
      rw [hsum]; norm_num [ε]
    · fin_cases ω <;> simp only [K, Finset.mem_insert, Finset.mem_singleton] at hω
      · change ∑ ω' ∈ K.erase 0, p ω' ≤ ε
        rw [show K.erase 0 = {1} from by decide, Finset.sum_singleton]
        norm_num [p, ε]
      · change ∑ ω' ∈ K.erase 1, p ω' ≤ ε
        rw [show K.erase 1 = {0} from by decide, Finset.sum_singleton]
        norm_num [p, ε]
      · simp at hω
  have hlt : (K.card : ℝ) - 1 < ∑ ω ∈ K, βbar ω := by
    have hcard : K.card = 2 := by decide
    have hsum : ∑ ω ∈ K, βbar ω = 8 / 5 := by
      rw [show K = insert 0 {1} from rfl, Finset.sum_insert (by decide), Finset.sum_singleton]
      norm_num [βbar]
    rw [hcard, hsum]; norm_num
  obtain ⟨hnn, hrep, hqbar0⟩ := cone_coords_fin_two (xbar, βbar) (fun j ↦ (rx j, rβ j)) φ
    fun s j ↦ by fin_cases j <;> · dsimp only [φ, βbar, rβ]; norm_num [Fin.sum_univ_two]; ring
  have hfeas_P : (x_feas, β_feas) ∈ P := by
    refine ⟨![1, 0], fun j ↦ by fin_cases j <;> norm_num, ?_⟩
    ext k
    · fin_cases k
      norm_num [x_feas, xbar, rx, Prod.fst_sum, Fin.sum_univ_two]
    · fin_cases k <;> norm_num [β_feas, βbar, rβ, Prod.snd_sum, Fin.sum_univ_two]
  have hfeas_det : IsDetEquivFeasible X P_scen p ε x_feas β_feas := by
    simp only [isDetEquivFeasible_iff, P_scen, mem_nonRecourseScenarioSet_iff]
    refine ⟨by norm_num [X, x_feas], fun ω ↦ by fin_cases ω <;> simp [β_feas], fun ω h0 k ↦ ?_,
      by norm_num [p, β_feas, ε, Fin.sum_univ_three]⟩
    fin_cases k
    fin_cases ω
    · norm_num [P_scen, A, x_feas, b]
    · norm_num [β_feas] at h0
    · norm_num [P_scen, A, x_feas, b]
  have hcut := modularIntersectionCut_valid_and_violated (X := X) (P_scen := P_scen) hp_nn
    (isMinimalProbCover_iff.mp hmin).1 hlt hnn hrep hqbar0
  exact ⟨X, P_scen, p, ε, K, xbar, βbar, P, rx, rβ, φ, x_feas, β_feas, hp_prob,
    by norm_num [p, Fin.sum_univ_three], by norm_num [ε], by norm_num [ε], by norm_num [p],
    hmin, hlt, hnn, hrep, hqbar0, hfeas_P, hfeas_det, hcut.1, hcut.2⟩

/-- Joint non-degenerate intended-domain witness for
`recourseShiftedSubmodularIntersectionCut_valid_and_violated` (`Fin 2` scenarios with strictly
distinct recourse optimal values `u^0(α) = -1 < 0 = u^1(α)`, `Xbar = ℝ_+^2`, deterministic
`(T, W)`, `p = ![1/2, 1/2]` at `ε = 1/2`, nontrivial cone `C`, and feasible recourse solution
`(![3/2, 1], ![1, 0])`). -/
theorem exists_nondegenerate_recourseShiftedCut_witness_fin_two :
    ∃ (Xbar : Set (Fin 2 → ℝ)) (T : Fin 2 → Matrix (Fin 1) (Fin 2) ℝ)
      (W : Fin 2 → Matrix (Fin 1) (Fin 1) ℝ) (rhs : Fin 2 → Fin 1 → ℝ)
      (C : PointedCone ℝ (Fin 2 → ℝ)) (p : Fin 2 → ℝ) (ε : ℝ) (α : Fin 2 → ℝ)
      (π : Fin 2 → ℝ) (xbar : Fin 2 → ℝ) (βbar : Fin 2 → ℝ)
      (P : Set ((Fin 2 → ℝ) × (Fin 2 → ℝ))) (rx : Fin 2 → Fin 2 → ℝ)
      (rβ : Fin 2 → Fin 2 → ℝ) (φ : Fin 2 → ((Fin 2 → ℝ) × (Fin 2 → ℝ)) → ℝ)
      (x_feas : Fin 2 → ℝ) (β_feas : Fin 2 → ℝ),
      TauCeti.IsConvexPolyhedron Xbar ∧
      (∀ ω, (recourseScenarioSet (T ω) (W ω) (rhs ω) ∩ Xbar).Nonempty) ∧
      (∀ ω, (Set.recessionCone ℝ (recourseScenarioSet (T ω) (W ω) (rhs ω) ∩ Xbar) :
        Set (Fin 2 → ℝ)) ⊆ C) ∧
      ∑ ω, p ω = 1 ∧ 0 < ε ∧ ε < 1 ∧ α ∈ dualCone (C : Set (Fin 2 → ℝ)) ∧
      recourseVal (T 0) (W 0) (rhs 0) Xbar α ≠ recourseVal (T 1) (W 1) (rhs 1) Xbar α ∧
      π ∈ epmSet (shiftedRecourseVal T W rhs Xbar α) ∧
      (α ⬝ᵥ xbar - Finset.univ.inf' Finset.univ_nonempty
        (fun ω' ↦ recourseVal (T ω') (W ω') (rhs ω') Xbar α) < π ⬝ᵥ fun ω ↦ 1 - βbar ω) ∧
      (∀ q ∈ P, ∀ j, 0 ≤ φ j q) ∧
      (∀ q ∈ P, q = (xbar, βbar) + ∑ j, φ j q • (rx j, rβ j)) ∧
      (∀ j, φ j (xbar, βbar) = 0) ∧
      (x_feas, β_feas) ∈ P ∧
      (x_feas, β_feas) ∈ recourseChanceSet Xbar (fun ω ↦ recourseScenarioSet (T ω) (W ω) (rhs ω))
        p ε ∧
      let uMin := Finset.univ.inf' Finset.univ_nonempty
        (fun ω' ↦ recourseVal (T ω') (W ω') (rhs ω') Xbar α)
      (∀ q ∈ P ∩ recourseChanceSet Xbar (fun ω ↦ recourseScenarioSet (T ω) (W ω) (rhs ω)) p ε,
          1 ≤ ∑ j, max 0 ((α ⬝ᵥ rx j + π ⬝ᵥ rβ j) /
            ((π ⬝ᵥ fun ω ↦ 1 - βbar ω) - (α ⬝ᵥ xbar - uMin))) * φ j q) ∧
        ∑ j, max 0 ((α ⬝ᵥ rx j + π ⬝ᵥ rβ j) /
          ((π ⬝ᵥ fun ω ↦ 1 - βbar ω) - (α ⬝ᵥ xbar - uMin))) * φ j (xbar, βbar) < 1 := by
  classical
  let Xbar : Set (Fin 2 → ℝ) := {x | ∀ j, 0 ≤ x j}
  let T₀ : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of ![![(1 : ℝ), -1]]
  let W₀ : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of ![![(-1 : ℝ)]]
  let T : Fin 2 → Matrix (Fin 1) (Fin 2) ℝ := fun _ ↦ T₀
  let W : Fin 2 → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ W₀
  let rhs : Fin 2 → Fin 1 → ℝ := ![fun _ ↦ -1, fun _ ↦ 0]
  let C : PointedCone ℝ (Fin 2 → ℝ) :=
    { carrier := {r | 0 ≤ r 0 - r 1}
      zero_mem' := by simp
      add_mem' := fun {u v} hu hv ↦ by
        change 0 ≤ u 0 - u 1 at hu
        change 0 ≤ v 0 - v 1 at hv
        change 0 ≤ (u 0 + v 0) - (u 1 + v 1)
        linarith
      smul_mem' := fun c u hu ↦ by
        change 0 ≤ u 0 - u 1 at hu
        change 0 ≤ (c : ℝ) * u 0 - (c : ℝ) * u 1
        rw [← mul_sub]
        exact mul_nonneg c.2 hu }
  let p : Fin 2 → ℝ := fun _ ↦ 1 / 2
  let ε : ℝ := 1 / 2
  let α : Fin 2 → ℝ := ![(1 : ℝ), -1]
  let π : Fin 2 → ℝ := ![(0 : ℝ), 1]
  let xbar : Fin 2 → ℝ := ![(1 / 2 : ℝ), 1]
  let βbar : Fin 2 → ℝ := ![(3 / 4 : ℝ), 1 / 4]
  let rx : Fin 2 → Fin 2 → ℝ :=
    ![fun i ↦ ![(1 : ℝ), 0] i, fun i ↦ ![(0 : ℝ), -1] i]
  let rβ : Fin 2 → Fin 2 → ℝ :=
    ![fun ω ↦ ![(1 / 4 : ℝ), -1 / 4] ω, fun ω ↦ ![(-1 / 4 : ℝ), 1 / 4] ω]
  let φ : Fin 2 → ((Fin 2 → ℝ) × (Fin 2 → ℝ)) → ℝ :=
    ![fun q ↦ q.1 0 - 1 / 2, fun q ↦ 1 - q.1 1]
  let P : Set ((Fin 2 → ℝ) × (Fin 2 → ℝ)) :=
    {q | ∃ s : Fin 2 → ℝ, (∀ j, 0 ≤ s j) ∧ q = (xbar, βbar) + ∑ j, s j • (rx j, rβ j)}
  let x_feas : Fin 2 → ℝ := ![(3 / 2 : ℝ), 1]
  let β_feas : Fin 2 → ℝ := ![1, 0]
  have hpoly : TauCeti.IsConvexPolyhedron Xbar := by
    have heq : Xbar = Optimization.LatticeFree.halfspaceInter
        (fun i : Fin 2 ↦ -Pi.single i (1 : ℝ)) (fun _ ↦ 0) := by
      ext x
      simp only [Xbar, Optimization.LatticeFree.mem_halfspaceInter_iff, neg_dotProduct,
        neg_nonpos, Set.mem_ofPred_eq]
      constructor <;> intro h i
      · rw [single_dotProduct, one_mul]; exact h i
      · have hi := h i; rwa [single_dotProduct, one_mul] at hi
    rw [heq]
    exact Optimization.LatticeFree.isConvexPolyhedron_halfspaceInter _ _
  have hrecSet_eq (ω : Fin 2) :
      recourseScenarioSet (T ω) (W ω) (rhs ω) = {x : Fin 2 → ℝ | rhs ω 0 ≤ x 0 - x 1} := by
    ext x
    rw [mem_recourseScenarioSet_iff]
    constructor
    · rintro ⟨y, hy0, hTW⟩
      have h0 : rhs ω 0 ≤ (T ω *ᵥ x + W ω *ᵥ y) 0 := hTW 0
      have hy00 : 0 ≤ y 0 := hy0 0
      have hTW0 : (T ω *ᵥ x + W ω *ᵥ y) 0 = (x 0 - x 1) - y 0 := by
        simp [T, W, T₀, W₀, dotProduct, Fin.sum_univ_two]
        ring
      rw [hTW0] at h0
      change rhs ω 0 ≤ x 0 - x 1
      linarith
    · intro hx
      refine ⟨0, fun _ ↦ le_rfl, fun i ↦ ?_⟩
      fin_cases i
      have hTW0 : (T ω *ᵥ x + W ω *ᵥ (0 : Fin 1 → ℝ)) 0 = x 0 - x 1 := by
        simp [T, W, T₀, W₀, dotProduct, Fin.sum_univ_two, sub_eq_add_neg]
      change rhs ω 0 ≤ (T ω *ᵥ x + W ω *ᵥ (0 : Fin 1 → ℝ)) 0
      rw [hTW0]
      exact hx
  have hne_inter : ∀ ω, (recourseScenarioSet (T ω) (W ω) (rhs ω) ∩ Xbar).Nonempty := fun ω ↦ by
    rw [hrecSet_eq ω]
    exact ⟨![0, 0], by fin_cases ω <;> norm_num [rhs], fun j ↦ by fin_cases j <;> norm_num⟩
  have hrec_inter : ∀ ω, (Set.recessionCone ℝ (recourseScenarioSet (T ω) (W ω) (rhs ω) ∩ Xbar) :
      Set (Fin 2 → ℝ)) ⊆ C := fun ω r hr ↦ by
    let x₁ : Fin 2 → ℝ := ![0, 0]
    have hx₁ : x₁ ∈ recourseScenarioSet (T ω) (W ω) (rhs ω) ∩ Xbar := by
      rw [hrecSet_eq ω]
      exact ⟨by fin_cases ω <;> norm_num [x₁, rhs], fun j ↦ by fin_cases j <;> norm_num [x₁]⟩
    have h1 := Set.mem_recessionCone.mp hr x₁ hx₁
    change 0 ≤ r 0 - r 1
    by_contra hneg
    have hr_neg : r 0 - r 1 < 0 := lt_of_not_ge hneg
    let t : ℝ := (-2) / (r 0 - r 1)
    have ht := (h1 t (div_nonneg_of_nonpos (by norm_num) hr_neg.le)).1
    rw [hrecSet_eq ω] at ht
    change rhs ω 0 ≤ (x₁ + t • r) 0 - (x₁ + t • r) 1 at ht
    have hstep : (x₁ + t • r) 0 - (x₁ + t • r) 1 = t * (r 0 - r 1) := by
      simp [x₁, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    rw [hstep] at ht
    have hmul : t * (r 0 - r 1) = -2 := by simp [t, div_mul_cancel₀ _ hr_neg.ne]
    rw [hmul] at ht
    fin_cases ω <;> norm_num [rhs] at ht
  have hα_dual : α ∈ dualCone (C : Set (Fin 2 → ℝ)) := mem_dualCone_iff.mpr fun r hr ↦ by
    change 0 ≤ r 0 - r 1 at hr
    have hdot : α ⬝ᵥ r = r 0 - r 1 := by
      simp [α, dotProduct, Fin.sum_univ_two, sub_eq_add_neg]
    rwa [hdot]
  have hu0 : recourseVal (T 0) (W 0) (rhs 0) Xbar α = -1 := by
    have hleast : IsLeast ((α ⬝ᵥ ·) '' (recourseScenarioSet (T 0) (W 0) (rhs 0) ∩ Xbar)) (-1) := by
      refine ⟨⟨![0, 1], ⟨?_, fun j ↦ by fin_cases j <;> norm_num⟩,
        by norm_num [α, dotProduct, Fin.sum_univ_two]⟩, ?_⟩
      · rw [hrecSet_eq 0]; norm_num [rhs]
      · rintro _ ⟨x, ⟨hxP, -⟩, rfl⟩
        rw [hrecSet_eq 0] at hxP
        have hdot : α ⬝ᵥ x = x 0 - x 1 := by
          simp [α, dotProduct, Fin.sum_univ_two, sub_eq_add_neg]
        change rhs 0 0 ≤ x 0 - x 1 at hxP
        have hrhs0 : rhs 0 0 = -1 := rfl
        change (-1 : ℝ) ≤ α ⬝ᵥ x
        rw [hdot]; linarith
    rw [recourseVal_def]
    exact hleast.csInf_eq
  have hu1 : recourseVal (T 1) (W 1) (rhs 1) Xbar α = 0 := by
    have hleast : IsLeast ((α ⬝ᵥ ·) '' (recourseScenarioSet (T 1) (W 1) (rhs 1) ∩ Xbar)) 0 := by
      refine ⟨⟨![0, 0], ⟨?_, fun j ↦ by fin_cases j <;> norm_num⟩,
        by norm_num [α, dotProduct, Fin.sum_univ_two]⟩, ?_⟩
      · rw [hrecSet_eq 1]; norm_num [rhs]
      · rintro _ ⟨x, ⟨hxP, -⟩, rfl⟩
        rw [hrecSet_eq 1] at hxP
        have hdot : α ⬝ᵥ x = x 0 - x 1 := by
          simp [α, dotProduct, Fin.sum_univ_two, sub_eq_add_neg]
        change rhs 1 0 ≤ x 0 - x 1 at hxP
        have hrhs1 : rhs 1 0 = 0 := rfl
        change (0 : ℝ) ≤ α ⬝ᵥ x
        rw [hdot]; linarith
    rw [recourseVal_def]
    exact hleast.csInf_eq
  have hinf : Finset.univ.inf' Finset.univ_nonempty
      (fun ω' ↦ recourseVal (T ω') (W ω') (rhs ω') Xbar α) = -1 := by
    refine le_antisymm ?_ (Finset.le_inf' _ _ fun ω' _ ↦ by
      fin_cases ω'
      · change (-1 : ℝ) ≤ recourseVal (T 0) (W 0) (rhs 0) Xbar α; rw [hu0]
      · change (-1 : ℝ) ≤ recourseVal (T 1) (W 1) (rhs 1) Xbar α; rw [hu1]; norm_num)
    have hle := Finset.inf'_le (fun ω' ↦ recourseVal (T ω') (W ω') (rhs ω') Xbar α)
      (Finset.mem_univ (0 : Fin 2))
    rwa [hu0] at hle
  have hshift_eq : shiftedRecourseVal T W rhs Xbar α = ![0, 1] := by
    ext ω
    rw [shiftedRecourseVal_def, hinf]
    fin_cases ω
    · change recourseVal (T 0) (W 0) (rhs 0) Xbar α - -1 = 0; rw [hu0]; norm_num
    · change recourseVal (T 1) (W 1) (rhs 1) Xbar α - -1 = 1; rw [hu1]; norm_num
  have hπ_epm : π ∈ epmSet (shiftedRecourseVal T W rhs Xbar α) := by
    rw [hshift_eq, epmSet_eq_extendedPolymatroid, mem_extendedPolymatroid_iff]
    intro S
    by_cases h1 : (1 : Fin 2) ∈ S
    · have hle : (1 : ℝ) ≤ submodularReqFn ![0, 1] S := by
        simpa using le_submodularReqFn_of_mem ![0, 1] h1
      have hsum : ∑ ω ∈ S, π ω ≤ 1 := by
        calc ∑ ω ∈ S, π ω ≤ ∑ ω : Fin 2, π ω :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
                fun ω _ _ ↦ by fin_cases ω <;> norm_num [π]
          _ = 1 := by norm_num [π, Fin.sum_univ_two]
      exact hsum.trans hle
    · have hsum : ∑ ω ∈ S, π ω = 0 :=
        Finset.sum_eq_zero fun ω hω ↦ by
          fin_cases ω
          · rfl
          · exact absurd hω h1
      rw [hsum]
      exact submodularReqFn_nonneg (fun ω ↦ by fin_cases ω <;> norm_num) S
  have hlt : α ⬝ᵥ xbar - Finset.univ.inf' Finset.univ_nonempty
      (fun ω' ↦ recourseVal (T ω') (W ω') (rhs ω') Xbar α) < π ⬝ᵥ fun ω ↦ 1 - βbar ω := by
    rw [hinf]
    norm_num [α, xbar, π, βbar, dotProduct, Fin.sum_univ_two]
  obtain ⟨hnn, hrep, hqbar0⟩ := cone_coords_fin_two (xbar, βbar) (fun j ↦ (rx j, rβ j)) φ
    fun s j ↦ by fin_cases j <;> · dsimp only [φ, xbar, rx]; norm_num [Fin.sum_univ_two]
  have hfeas_P : (x_feas, β_feas) ∈ P := by
    refine ⟨![1, 0], fun j ↦ by fin_cases j <;> norm_num, ?_⟩
    ext k
    · fin_cases k <;> norm_num [x_feas, xbar, rx, Prod.fst_sum, Fin.sum_univ_two]
    · fin_cases k <;> norm_num [β_feas, βbar, rβ, Prod.snd_sum, Fin.sum_univ_two]
  have hfeas_G :
      (x_feas, β_feas) ∈ recourseChanceSet Xbar (fun ω ↦ recourseScenarioSet (T ω) (W ω) (rhs ω))
        p ε := by
    rw [mem_recourseChanceSet_iff, isDetEquivFeasible_iff]
    refine ⟨fun j ↦ by fin_cases j <;> norm_num [x_feas], fun ω ↦ by fin_cases ω <;> simp [β_feas],
      fun ω h0 ↦ ?_, by norm_num [p, β_feas, ε, Fin.sum_univ_two]⟩
    fin_cases ω
    · norm_num [β_feas] at h0
    · change x_feas ∈ recourseScenarioSet (T 1) (W 1) (rhs 1)
      rw [hrecSet_eq 1]; norm_num [rhs, x_feas]
  have hcut := recourseShiftedSubmodularIntersectionCut_valid_and_violated (p := p) (ε := ε) hpoly
    hne_inter hrec_inter (by norm_num [p, Fin.sum_univ_two]) (by norm_num [ε]) hα_dual hπ_epm hlt
    hnn hrep hqbar0
  exact ⟨Xbar, T, W, rhs, C, p, ε, α, π, xbar, βbar, P, rx, rβ, φ, x_feas, β_feas,
    hpoly, hne_inter, hrec_inter, by norm_num [p, Fin.sum_univ_two], by norm_num [ε],
    by norm_num [ε], hα_dual, by rw [hu0, hu1]; norm_num, hπ_epm, hlt, hnn, hrep, hqbar0,
    hfeas_P, hfeas_G, hcut.1, hcut.2⟩

end JointDomainWitnesses

end Papers.arxiv_2609_33946
