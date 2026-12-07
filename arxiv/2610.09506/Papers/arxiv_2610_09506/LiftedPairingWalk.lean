module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sawyer Jack Robertson, "Mixing Times of
   Switch Chains via High-Dimensional Expansion", arXiv:2610.09506 (v1),
   https://arxiv.org/abs/2610.09506v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_09506.PairingResampling
public import Papers.arxiv_2610_09506.SpectralGaps

/-!
# Lifted Valid Pairing Walk and Simplicial Fiber Projection

This module constructs the lifted valid pairing walk $\widehat{\mathbf{P}}$ on stub pairings,
bounds the unrestricted resampling mass escaping $\mathcal{Q}$, and proves the iterated fiber
projection identity to $\mathbf{P}_2^s$ from `v4.tex` (`arXiv:2610.09506v1`).

## Main declarations

- `Papers.arxiv_2610_09506.isIrreducible_of_secondEigenvalue_lt_one`.
- `Papers.arxiv_2610_09506.invalid_pairingResample_mass_le`.
- `Papers.arxiv_2610_09506.validSupersetCount`,
  `Papers.arxiv_2610_09506.card_valid_supersets_projPairing`,
  `Papers.arxiv_2610_09506.extLiftedWalk`,
  `Papers.arxiv_2610_09506.liftedTwoEdgeWalk`,
  `Papers.arxiv_2610_09506.projToTop`.
- `Papers.arxiv_2610_09506.sum_extLiftedWalk_fiber`,
  `Papers.arxiv_2610_09506.pow_extLiftedWalk_fiber`.

## Source correspondence

- `v4.tex` (`arXiv:2610.09506v1`):
  - `\label{eq:pairing-projection-recursion}`, `\label{eq:invalid-transitions-bound}`:
    `extLiftedWalk`, `liftedTwoEdgeWalk`, `invalid_pairingResample_mass_le`,
    `sum_extLiftedWalk_fiber`, `pow_extLiftedWalk_fiber`.

## Formalization Notes

None.
-/

public section

open scoped BigOperators Matrix
open Finset ProbabilityTheory

namespace Papers.arxiv_2610_09506

/-! ### 1. Irreducibility from Positive Spectral Gap and Invalid Resampling Mass -/

section IrreducibilityAndInvalidMass

/-- Every reversible stochastic matrix with respect to a strictly positive probability distribution
whose second eigenvalue satisfies $\lambda_2(\mathbf{Q}) < 1$ is irreducible. -/
theorem isIrreducible_of_secondEigenvalue_lt_one {Y : Type*} [Fintype Y] [DecidableEq Y]
    [Nontrivial Y] {Q : Matrix Y Y ℝ} {π : Y → ℝ}
    (hQ : IsStochasticMatrix Q) (hrev : IsReversibleMeasure Q π)
    (hπ_prob : IsProbDist π) (hπ_pos : ∀ y : Y, 0 < π y)
    (hgap : Q.secondEigenvalue < 1) :
    Q.IsIrreducible := by
  classical
  rw [Matrix.isIrreducible_iff_exists_pow_pos hQ.nonneg]
  intro x₀ y
  let R : Set Y := {z : Y | ∃ k > 0, 0 < (Q ^ k) x₀ z}
  have hy₁ : ∃ y₁ : Y, y₁ ∈ R := by
    have hsum : 0 < ∑ z : Y, Q x₀ z := by rw [hQ.row_sum x₀]; norm_num
    obtain ⟨y₁, _, hpos⟩ : ∃ y₁ ∈ univ, 0 < Q x₀ y₁ := by
      by_contra hall; push Not at hall; linarith [sum_nonpos hall]
    exact ⟨y₁, 1, Nat.zero_lt_one, by simpa using hpos⟩
  obtain ⟨y₁, hy₁_mem⟩ := hy₁
  have hclosed : ∀ z w : Y, z ∈ R → w ∉ R → Q z w = 0 := by
    intro z w ⟨k, hk_pos, hkz⟩ hw_not
    by_contra hne0
    have hzw_pos : 0 < Q z w := lt_of_le_of_ne (hQ.nonneg z w) (Ne.symm hne0)
    apply hw_not
    refine ⟨k + 1, by omega, ?_⟩
    rw [pow_succ, Matrix.mul_apply]
    have hsingle : (Q ^ k) x₀ z * Q z w ≤ ∑ u : Y, (Q ^ k) x₀ u * Q u w :=
      single_le_sum (f := fun u : Y ↦ (Q ^ k) x₀ u * Q u w)
        (fun u _ ↦ mul_nonneg ((hQ.pow k).nonneg x₀ u) (hQ.nonneg u w)) (mem_univ z)
    exact lt_of_lt_of_le (mul_pos hkz hzw_pos) hsingle
  have hclosed_symm : ∀ z w : Y, z ∉ R → w ∈ R → Q z w = 0 := by
    intro z w hz_not hw_in
    have hrev_zw := hrev z w
    rw [hclosed w z hw_in hz_not, mul_zero] at hrev_zw
    exact (mul_eq_zero.mp hrev_zw).resolve_left (hπ_pos z).ne'
  let f : Y → ℝ := fun z ↦ if z ∈ R then 1 else 0
  have hE0 : dirichletEnergy π Q f = 0 := by
    rw [dirichletEnergy_def]
    have hs0 : ∑ z : Y, ∑ w : Y, π z * Q z w * (f z - f w) ^ 2 = 0 :=
      sum_eq_zero fun z _ ↦ sum_eq_zero fun w _ ↦ by
        by_cases hz : z ∈ R <;> by_cases hw : w ∈ R
        · simp [f, hz, hw]
        · rw [hclosed z w hz hw]; ring
        · rw [hclosed_symm z w hz hw]; ring
        · simp [f, hz, hw]
    rw [hs0, mul_zero]
  have hpoin := spectralGap_mul_probVar_le_dirichletEnergy hQ hrev hπ_prob hπ_pos f
  rw [hE0] at hpoin
  have hgap_pos : 0 < 1 - Q.secondEigenvalue := sub_pos.mpr hgap
  have hvar_le : probVar π f ≤ 0 := nonpos_of_mul_nonpos_right hpoin hgap_pos
  have hvar0 : probVar π f = 0 := le_antisymm hvar_le (probVar_nonneg hπ_prob.nonneg f)
  rw [probVar_eq_half_sum_sq_sub hπ_prob] at hvar0
  have hsum0 : ∑ a : Y, ∑ b : Y, π a * π b * (f a - f b) ^ 2 = 0 := by linarith
  by_contra hy_not
  have hterm_pos : 0 < π y₁ * π y * (f y₁ - f y) ^ 2 := by
    have hf1 : f y₁ = 1 := ite_eq_left hy₁_mem
    have hf0 : f y = 0 := ite_eq_right hy_not
    rw [hf1, hf0]; ring_nf
    exact mul_pos (hπ_pos y₁) (hπ_pos y)
  have hle1 : π y₁ * π y * (f y₁ - f y) ^ 2 ≤ ∑ b : Y, π y₁ * π b * (f y₁ - f b) ^ 2 :=
    single_le_sum (f := fun b : Y ↦ π y₁ * π b * (f y₁ - f b) ^ 2)
      (fun b _ ↦ mul_nonneg (mul_nonneg (hπ_pos y₁).le (hπ_pos b).le) (sq_nonneg _))
      (mem_univ y)
  have hle2 : (∑ b : Y, π y₁ * π b * (f y₁ - f b) ^ 2) ≤
      ∑ a : Y, ∑ b : Y, π a * π b * (f a - f b) ^ 2 :=
    single_le_sum (f := fun a : Y ↦ ∑ b : Y, π a * π b * (f a - f b) ^ 2)
      (fun a _ ↦ sum_nonneg fun b _ ↦
        mul_nonneg (mul_nonneg (hπ_pos a).le (hπ_pos b).le) (sq_nonneg _))
      (mem_univ y₁)
  linarith

/-- Total transition mass from any valid pairing $X \in \mathcal{Q}$ to invalid pairings
$\mathcal{P} \setminus \mathcal{Q}$ under `pairingResampleKernel`:
$$\sum_{Y \in \mathcal{P} \setminus \mathcal{Q}} \mathbf{K}(X, Y) \le \frac{8 \Delta^2}{m}.$$ -/
theorem invalid_pairingResample_mass_le {V : Type*} [Fintype V] [DecidableEq V]
    {d : V → ℕ} (hd : SimpleGraph.IsGraphical d) (hm : 2 ≤ edgeCount d)
    (X : ValidPairing d ∅) :
    (∑ Y ∈ univ.filter (fun Y : Pairing (Stub d ∅) ↦ ¬ IsValidPairing d ∅ Y),
      pairingResampleKernel (Stub d ∅) X.1 Y) ≤
      8 * (maxDegree d : ℝ) ^ 2 / (edgeCount d : ℝ) := by
  set m := edgeCount d
  have hempty : (∅ : Finset (Sym2 V)) ∈ (switchComplex d).level (m - m) := by simp
  have hS : Fintype.card (Stub d ∅) = 2 * m := card_stub hd le_rfl hempty
  have hΔ : 1 ≤ maxDegree d := one_le_maxDegree_of_edgeCount_pos (by omega)
  let BadY := univ.filter (fun Y : Pairing (Stub d ∅) ↦ X.1.Adj Y ∧ ¬ IsValidPairing d ∅ Y)
  let Badα := univ.filter (fun α : Sym2 (Stub d ∅) ↦
    ¬ α.IsDiag ∧ ¬ IsValidPairing d ∅ (X.1.transposeSym2 α))
  have hsum_eq :
      (∑ Y ∈ univ.filter (fun Y : Pairing (Stub d ∅) ↦ ¬ IsValidPairing d ∅ Y),
        pairingResampleKernel (Stub d ∅) X.1 Y) =
      (BadY.card : ℝ) * (1 / (3 * (Nat.choose m 2 : ℝ))) := by
    have hterm : ∀ Y ∈ univ.filter (fun Y : Pairing (Stub d ∅) ↦ ¬ IsValidPairing d ∅ Y),
        pairingResampleKernel (Stub d ∅) X.1 Y =
          if X.1.Adj Y then 1 / (3 * (Nat.choose m 2 : ℝ)) else 0 := fun Y hY ↦ by
      have hne : X.1 ≠ Y := fun h ↦ (mem_filter.mp hY).2 (h ▸ X.2)
      rw [pairingResampleKernel_eq_cases hm hS X.1 Y, ite_eq_right hne]
    rw [sum_congr rfl hterm, ← sum_filter, sum_const, nsmul_eq_mul]
    refine congrArg (fun c : ℕ ↦ (c : ℝ) * _) (congrArg Finset.card ?_)
    ext Y; simp [BadY, and_comm]
  have h2_card : 2 * BadY.card ≤ Badα.card := by
    let fib : Pairing (Stub d ∅) → Finset (Sym2 (Stub d ∅)) := fun Y ↦
      univ.filter (fun α : Sym2 (Stub d ∅) ↦ ¬ α.IsDiag ∧ X.1.transposeSym2 α = Y)
    have hdisj : (BadY : Set (Pairing (Stub d ∅))).PairwiseDisjoint fib :=
      fun Y₁ _ Y₂ _ hne ↦ disjoint_left.mpr fun α h1 h2 ↦
        hne ((mem_filter.mp h1).2.2.symm.trans (mem_filter.mp h2).2.2)
    have hsub : BadY.biUnion fib ⊆ Badα := by
      intro α hα
      obtain ⟨Y, hY, hαY⟩ := mem_biUnion.mp hα
      obtain ⟨_, hnd, htr⟩ := mem_filter.mp hαY
      exact mem_filter.mpr ⟨mem_univ _, hnd, htr.symm ▸ (mem_filter.mp hY).2.2⟩
    have hfib2 : ∀ Y ∈ BadY, (fib Y).card = 2 := fun Y hY ↦ by
      have hY' := mem_filter.mp hY
      obtain ⟨hne, β, hnd, htr⟩ := (Pairing.adj_iff_exists_sym2 X.1 Y).mp hY'.2.1
      induction β using Sym2.ind with
      | _ v u =>
        rw [Pairing.transposeSym2_mk] at htr
        exact Pairing.card_transpositions_eq_two_of_ne hne htr
    have hbi := card_biUnion hdisj
    rw [sum_congr rfl hfib2, sum_const, smul_eq_mul, mul_comm] at hbi
    exact hbi ▸ card_le_card hsub
  have hBadα_le : Badα.card ≤ 8 * m * maxDegree d ^ 2 :=
    card_invalid_transpositions_le hd le_rfl hΔ hempty X
  have hBadY_le : BadY.card ≤ 4 * m * maxDegree d ^ 2 := by nlinarith
  have hch_m2 : (Nat.choose m 2 : ℝ) = (m : ℝ) * ((m : ℝ) - 1) / 2 := by
    have h2 : 2 * Nat.choose m 2 = m * (m - 1) := by
      have hd2 := Nat.descFactorial_eq_factorial_mul_choose m 2
      simp [Nat.descFactorial_succ] at hd2; linarith
    have h2r : 2 * (Nat.choose m 2 : ℝ) = (m : ℝ) * ((m : ℝ) - 1) := by
      have hc1 : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
      rw [← hc1]; exact_mod_cast h2
    linarith
  have hm_pos : 0 < (m : ℝ) := by positivity
  have hm1_pos : 0 < (m : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    linarith
  have h3m1_ge : (m : ℝ) ≤ 3 * ((m : ℝ) - 1) := by
    have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    linarith
  rw [hsum_eq, hch_m2]
  have hBadY_r : (BadY.card : ℝ) ≤ 4 * (m : ℝ) * (maxDegree d : ℝ) ^ 2 := by
    exact_mod_cast hBadY_le
  calc (BadY.card : ℝ) * (1 / (3 * ((m : ℝ) * ((m : ℝ) - 1) / 2)))
      ≤ (4 * (m : ℝ) * (maxDegree d : ℝ) ^ 2) * (1 / (3 * ((m : ℝ) * ((m : ℝ) - 1) / 2))) :=
        mul_le_mul_of_nonneg_right hBadY_r (by positivity)
    _ = 8 * (maxDegree d : ℝ) ^ 2 / (3 * ((m : ℝ) - 1)) := by
        field_simp [hm_pos.ne', hm1_pos.ne']; ring
    _ ≤ 8 * (maxDegree d : ℝ) ^ 2 / (m : ℝ) :=
        div_le_div_of_nonneg_left (by positivity) hm_pos h3m1_ge

end IrreducibilityAndInvalidMass

/-! ### 2. Lifted Valid Pairing Walk $\widehat{\mathbf{P}}$ and Simplicial Fiber Projection -/

section LiftedWalk
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Top-level facet $\Phi(X) \in \mathcal{R}_{\mathbf{d}}(m)$ associated to $X \in \mathcal{Q}$
at $\sigma = \varnothing$. -/
def projToTop {d : V → ℕ} (hd : SimpleGraph.IsGraphical d) (X : ValidPairing d ∅) :
    (switchComplex d).Level (edgeCount d) :=
  ⟨projPairing X.1, by
    have hempty : (∅ : Finset (Sym2 V)) ∈ (switchComplex d).level (edgeCount d - edgeCount d) := by
      simp
    let p0 := projPairing X.1
    have hp : p0 ∈ ((switchComplex d).link ∅).level (edgeCount d) :=
      projPairing_mem_link_level hd le_rfl hempty X.2
    rwa [SimplicialComplex.link_empty] at hp⟩

@[simp]
lemma projToTop_coe {d : V → ℕ} (hd : SimpleGraph.IsGraphical d) (X : ValidPairing d ∅) :
    (projToTop hd X).1 = projPairing X.1 := by
  unfold projToTop; rfl

/-- Number $g_X(W) \in \{1, 2, 3\}$ of valid pairings completing an $(m - 2)$-subset $U$. -/
noncomputable def validSupersetCount (d : V → ℕ) (U : Finset (Sym2 (Stub d ∅))) : ℕ :=
  (univ.filter (fun Z : Pairing (Stub d ∅) ↦ U ⊆ Z.pairs ∧ IsValidPairing d ∅ Z)).card

lemma validSupersetCount_def (d : V → ℕ) (U : Finset (Sym2 (Stub d ∅))) :
    validSupersetCount d U =
      (univ.filter (fun Z : Pairing (Stub d ∅) ↦ U ⊆ Z.pairs ∧ IsValidPairing d ∅ Z)).card := by
  unfold validSupersetCount; rfl

/-- Extended lifted walk $\widehat{\mathbf{P}}$ on all `Pairing (Stub d ∅)`, matching the valid
resampling walk on $\mathcal{Q}$ and agreeing with `pairingResampleKernel` outside $\mathcal{Q}$. -/
noncomputable def extLiftedWalk (d : V → ℕ) :
    Matrix (Pairing (Stub d ∅)) (Pairing (Stub d ∅)) ℝ :=
  let m := edgeCount d
  Matrix.of fun X Y ↦
    if IsValidPairing d ∅ X then
      if IsValidPairing d ∅ Y then
        (1 / (Nat.choose m 2 : ℝ)) *
          ∑ U ∈ powersetCard (m - 2) X.pairs,
            if U ⊆ Y.pairs then 1 / (validSupersetCount d U : ℝ) else 0
      else 0
    else pairingResampleKernel (Stub d ∅) X Y

lemma extLiftedWalk_apply (d : V → ℕ) (X Y : Pairing (Stub d ∅)) :
    extLiftedWalk d X Y =
      if IsValidPairing d ∅ X then
        if IsValidPairing d ∅ Y then
          (1 / (Nat.choose (edgeCount d) 2 : ℝ)) *
            ∑ U ∈ powersetCard (edgeCount d - 2) X.pairs,
              if U ⊆ Y.pairs then 1 / (validSupersetCount d U : ℝ) else 0
        else 0
      else pairingResampleKernel (Stub d ∅) X Y := by
  unfold extLiftedWalk; rfl

/-- Lifted two-edge walk $\widehat{\mathbf{P}}$ restricted to `ValidPairing d ∅`. -/
noncomputable def liftedTwoEdgeWalk (d : V → ℕ) :
    Matrix (ValidPairing d ∅) (ValidPairing d ∅) ℝ :=
  Matrix.of fun X Y ↦ extLiftedWalk d X.1 Y.1

theorem validSupersetCount_bounds {d : V → ℕ} (hd : SimpleGraph.IsGraphical d)
    (hm : 2 ≤ edgeCount d) (X : ValidPairing d ∅)
    {U : Finset (Sym2 (Stub d ∅))} (hU : U ∈ powersetCard (edgeCount d - 2) X.1.pairs) :
    1 ≤ validSupersetCount d U ∧ validSupersetCount d U ≤ 3 := by
  have hempty : (∅ : Finset (Sym2 V)) ∈ (switchComplex d).level (edgeCount d - edgeCount d) := by
    simp
  have hS : Fintype.card (Stub d ∅) = 2 * edgeCount d := card_stub hd le_rfl hempty
  refine ⟨?_, ?_⟩
  · rw [validSupersetCount_def]
    exact card_pos.mpr ⟨X.1, mem_filter.mpr ⟨mem_univ _, (mem_powersetCard.mp hU).1, X.2⟩⟩
  · rw [validSupersetCount_def]
    calc (univ.filter (fun Z : Pairing (Stub d ∅) ↦ U ⊆ Z.pairs ∧ IsValidPairing d ∅ Z)).card
        ≤ (univ.filter (fun Z : Pairing (Stub d ∅) ↦ U ⊆ Z.pairs)).card :=
          card_le_card fun Z hZ ↦ mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hZ).2.1⟩
      _ = 3 := card_pairings_superset_eq_three hm hS X.1 hU

theorem isStochasticMatrix_extLiftedWalk {d : V → ℕ} (hd : SimpleGraph.IsGraphical d)
    (hm : 2 ≤ edgeCount d) :
    IsStochasticMatrix (extLiftedWalk d) := by
  set m := edgeCount d
  have hempty : (∅ : Finset (Sym2 V)) ∈ (switchComplex d).level (m - m) := by simp
  have hS : Fintype.card (Stub d ∅) = 2 * m := card_stub hd le_rfl hempty
  have hK_stoch := isStochasticMatrix_pairingResampleKernel hm hS
  have hch_pos : 0 < (Nat.choose m 2 : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hm)
  refine ⟨fun X Y ↦ ?_, fun X ↦ ?_⟩
  · rw [extLiftedWalk_apply]
    by_cases hX : IsValidPairing d ∅ X
    · rw [ite_eq_left hX]
      by_cases hY : IsValidPairing d ∅ Y
      · rw [ite_eq_left hY]
        exact mul_nonneg (by positivity)
          (sum_nonneg fun _ _ ↦ by split_ifs <;> positivity)
      · rw [ite_eq_right hY]
    · rw [ite_eq_right hX]; exact hK_stoch.nonneg X Y
  · simp_rw [extLiftedWalk_apply]
    by_cases hX : IsValidPairing d ∅ X
    · simp_rw [ite_eq_left hX]
      have hY_rw : ∀ Y : Pairing (Stub d ∅),
          (if IsValidPairing d ∅ Y then
            (1 / (Nat.choose m 2 : ℝ)) *
              ∑ U ∈ powersetCard (m - 2) X.pairs,
                if U ⊆ Y.pairs then 1 / (validSupersetCount d U : ℝ) else 0
          else 0) =
          (1 / (Nat.choose m 2 : ℝ)) *
            ∑ U ∈ powersetCard (m - 2) X.pairs,
              if U ⊆ Y.pairs ∧ IsValidPairing d ∅ Y then
                1 / (validSupersetCount d U : ℝ)
              else 0 := fun Y ↦ by
        by_cases hY : IsValidPairing d ∅ Y
        · rw [ite_eq_left hY]; congr 1
          exact sum_congr rfl fun U _ ↦ by simp [hY]
        · rw [ite_eq_right hY]
          symm
          rw [sum_eq_zero (fun U _ ↦ by simp [hY]), mul_zero]
      rw [sum_congr rfl fun Y _ ↦ hY_rw Y, ← mul_sum, sum_comm]
      have hU_one : ∀ U ∈ powersetCard (m - 2) X.pairs,
          (∑ Y : Pairing (Stub d ∅),
            if U ⊆ Y.pairs ∧ IsValidPairing d ∅ Y then
              1 / (validSupersetCount d U : ℝ)
            else 0) = 1 := fun U hU ↦ by
        have hpos : 0 < (validSupersetCount d U : ℝ) :=
          Nat.cast_pos.mpr (validSupersetCount_bounds hd hm ⟨X, hX⟩ hU).1
        rw [← sum_filter, sum_const, ← validSupersetCount_def, nsmul_eq_mul,
          mul_one_div_cancel hpos.ne']
      rw [sum_congr rfl hU_one, sum_const, card_powersetCard, card_pairs_eq hS X,
        Nat.choose_symm hm, nsmul_eq_mul, mul_one, one_div_mul_cancel hch_pos.ne']
    · simp_rw [ite_eq_right hX]; exact hK_stoch.row_sum X

/-- Vertex-preserving equivalence between stubs of $X$ uncovered by $U$ and `Stub d ρ₀`. -/
private noncomputable def uncoveredStubEquiv {d : V → ℕ}
    (hd : SimpleGraph.IsGraphical d) (X : ValidPairing d ∅)
    {U : Finset (Sym2 (Stub d ∅))} (hU : U ∈ powersetCard (edgeCount d - 2) X.1.pairs) :
    let ρ₀ := U.image (Sym2.map Sigma.fst)
    {e : {p : Stub d ∅ // s(p, X.1.partner p) ∉ U} ≃ Stub d ρ₀ //
      ρ₀ ∈ (switchComplex d).level (edgeCount d - 2) ∧
      (∀ q : {p : Stub d ∅ // s(p, X.1.partner p) ∉ U}, (e q).1 = q.1.1) ∧
      (∀ r : Stub d ρ₀, (e.symm r).1.1 = r.1)} := by
  classical
  set m := edgeCount d
  intro ρ₀
  obtain ⟨hUX, hUcard⟩ := mem_powersetCard.mp hU
  have hX' := isValidPairing_def d ∅ X.1 ▸ X.2
  have hprojX : projPairing X.1 ∈ (switchComplex d).level m := (projToTop hd X).2
  have hρ₀_sub : ρ₀ ⊆ projPairing X.1 := fun e he ↦ by
    obtain ⟨α, hαU, rfl⟩ := mem_image.mp he
    exact mem_projPairing_of_mem_pairs (hUX hαU)
  have hρ₀_card : ρ₀.card = m - 2 := by
    rw [card_image_of_injOn ((injOn_projPairing X.2).mono hUX), hUcard]
  have hρ₀_lvl : ρ₀ ∈ (switchComplex d).level (m - 2) :=
    ((switchComplex d).mem_level_iff (m - 2) ρ₀).mpr
      ⟨(switchComplex d).down_closed (((switchComplex d).mem_level_iff m _).mp hprojX).1 hρ₀_sub,
        hρ₀_card⟩
  have hrem_card : ∀ v : V,
      Fintype.card {a : Fin (resDeg d ∅ v) //
        s((⟨v, a⟩ : Stub d ∅), X.1.partner ⟨v, a⟩) ∉ U} = resDeg d ρ₀ v := fun v ↦ by
    let Cov := univ.filter (fun a : Fin (resDeg d ∅ v) ↦
      s((⟨v, a⟩ : Stub d ∅), X.1.partner ⟨v, a⟩) ∈ U)
    have hCov_eq : Cov.card = edgeSetDeg ρ₀ v := by
      rw [edgeSetDeg_def]
      refine card_bij (fun a _ ↦ s(v, (X.1.partner ⟨v, a⟩).1))
        (fun a ha ↦ mem_filter.mpr
          ⟨mem_image.mpr ⟨_, (mem_filter.mp ha).2, rfl⟩, Sym2.mem_mk_left _ _⟩)
        (fun a₁ _ a₂ _ heq ↦ by
          rcases hX'.2.2 ⟨v, a₁⟩ ⟨v, a₂⟩ heq with h1 | h2
          · exact ((Sigma.mk.inj_iff.mp h1).2.eq).symm
          · exact absurd (congrArg Sigma.fst h2) (hX'.1 ⟨v, a₁⟩))
        (fun e he ↦ by
          obtain ⟨heρ, hve⟩ := mem_filter.mp he
          obtain ⟨α, hαU, rfl⟩ := mem_image.mp heρ
          induction α using Sym2.ind with
          | _ p q =>
            have hpq : X.1.partner p = q := (X.1.mem_pairs_iff p q).mp (hUX hαU)
            subst hpq
            rcases Sym2.mem_iff.mp hve with rfl | hv2
            · exact ⟨p.2, mem_filter.mpr ⟨mem_univ _, hαU⟩, rfl⟩
            · rcases hqp : X.1.partner p with ⟨w, b⟩
              rw [hqp] at hv2; change v = w at hv2; subst hv2
              have hqp' : X.1.partner ⟨v, b⟩ = p := by rw [← hqp, X.1.partner_partner]
              have hmem_b : s((⟨v, b⟩ : Stub d ∅), X.1.partner ⟨v, b⟩) ∈ U := by
                rw [hqp', Sym2.eq_swap]; rwa [hqp] at hαU
              have heq_b : s(v, (X.1.partner ⟨v, b⟩).1) =
                  Sym2.map Sigma.fst s(p, (⟨v, b⟩ : Stub d ∅)) := by
                rw [hqp', Sym2.map_mk, Sym2.eq_swap]
              exact ⟨b, mem_filter.mpr ⟨mem_univ _, hmem_b⟩, heq_b⟩)
    have hres0 : resDeg d ∅ v = d v := by rw [resDeg_def, edgeSetDeg_def]; simp
    have hsub_c : Fintype.card {a : Fin (resDeg d ∅ v) //
        s((⟨v, a⟩ : Stub d ∅), X.1.partner ⟨v, a⟩) ∈ U} = Cov.card := Fintype.card_subtype _
    rw [Fintype.card_subtype_compl, Fintype.card_fin, hsub_c, hCov_eq, hres0, resDeg_def]
  let ev : ∀ v : V,
      {a : Fin (resDeg d ∅ v) // s((⟨v, a⟩ : Stub d ∅), X.1.partner ⟨v, a⟩) ∉ U} ≃
        Fin (resDeg d ρ₀ v) :=
    fun v ↦ Fintype.equivOfCardEq (by rw [hrem_card v, Fintype.card_fin])
  refine ⟨{ toFun := fun ⟨⟨v, a⟩, hp⟩ ↦ ⟨v, ev v ⟨a, hp⟩⟩
            invFun := fun ⟨v, b⟩ ↦ ⟨⟨v, ((ev v).symm b).1⟩, ((ev v).symm b).2⟩
            left_inv := fun ⟨⟨v, a⟩, hp⟩ ↦ by simp
            right_inv := fun ⟨v, b⟩ ↦ by simp },
    hρ₀_lvl, fun ⟨⟨_, _⟩, _⟩ ↦ rfl, fun ⟨_, _⟩ ↦ rfl⟩

/-- Forward map from valid completions of $U$ to `ValidPairing d (U.image (Sym2.map Sigma.fst))`. -/
private noncomputable def supersetToLinkVP {d : V → ℕ}
    (X : ValidPairing d ∅) {U : Finset (Sym2 (Stub d ∅))} (hUX : U ⊆ X.1.pairs)
    (eStub : {p : Stub d ∅ // s(p, X.1.partner p) ∉ U} ≃ Stub d (U.image (Sym2.map Sigma.fst)))
    (he_fst : ∀ q : {p : Stub d ∅ // s(p, X.1.partner p) ∉ U}, (eStub q).1 = q.1.1)
    (he_symm_fst : ∀ r : Stub d (U.image (Sym2.map Sigma.fst)), (eStub.symm r).1.1 = r.1)
    (Z : {Z : ValidPairing d ∅ // U ⊆ Z.1.pairs}) :
    ValidPairing d (U.image (Sym2.map Sigma.fst)) :=
  let hZ' := isValidPairing_def d ∅ Z.1.1 ▸ Z.1.2
  have hpartner_uncov : ∀ {p : Stub d ∅}, s(p, X.1.partner p) ∉ U →
      s(Z.1.1.partner p, X.1.partner (Z.1.1.partner p)) ∉ U := fun {p} hp hm ↦ by
    have hZeq := (Z.1.1.mem_pairs_iff _ _).mp (Z.2 hm)
    rw [Z.1.1.partner_partner] at hZeq
    have hpX : X.1.partner p = Z.1.1.partner p := by
      conv_lhs => rw [hZeq]
      exact X.1.partner_partner _
    rw [← hZeq, Sym2.eq_swap, ← hpX] at hm
    exact hp hm
  let W : Pairing (Stub d (U.image (Sym2.map Sigma.fst))) :=
    { partner := fun r ↦
        eStub ⟨Z.1.1.partner (eStub.symm r).1, hpartner_uncov (eStub.symm r).2⟩
      involutive := fun r ↦ by
        simp only [Equiv.symm_apply_apply, Pairing.partner_partner]
        exact eStub.apply_symm_apply r
      loopless := fun r h ↦ by
        conv_rhs at h => rw [← eStub.apply_symm_apply r]
        have hinj : Z.1.1.partner (eStub.symm r).1 = (eStub.symm r).1 :=
          congrArg Subtype.val (eStub.injective h)
        exact Z.1.1.loopless _ hinj }
  ⟨W, by
    rw [isValidPairing_def]
    refine ⟨fun r ↦ ?_, fun r ↦ ?_, fun r₁ r₂ heq ↦ ?_⟩
    · change r.1 ≠ (eStub _).1
      rw [he_fst, ← he_symm_fst r]; exact hZ'.1 _
    · change s(r.1, (eStub _).1) ∉ U.image (Sym2.map Sigma.fst)
      rw [he_fst, ← he_symm_fst r]
      intro hm
      obtain ⟨α, hαU, hα_eq⟩ := mem_image.mp hm
      induction α using Sym2.ind with
      | _ p' q' =>
        have hpqX : X.1.partner p' = q' := (X.1.mem_pairs_iff p' q').mp (hUX hαU)
        have hpqZ : Z.1.1.partner p' = q' := (Z.1.1.mem_pairs_iff p' q').mp (Z.2 hαU)
        subst hpqX
        change s(p'.1, (X.1.partner p').1) = _ at hα_eq
        rw [← hpqZ] at hα_eq
        rcases hZ'.2.2 p' (eStub.symm r).1 hα_eq with h1 | h2
        · exact (eStub.symm r).2 (h1 ▸ hαU)
        · rw [hpqZ] at h2
          exact (eStub.symm r).2 (by rw [h2, X.1.partner_partner, Sym2.eq_swap]; exact hαU)
    · change s(r₁.1, (eStub _).1) = s(r₂.1, (eStub _).1) at heq
      rw [he_fst, he_fst, ← he_symm_fst r₁, ← he_symm_fst r₂] at heq
      rcases hZ'.2.2 (eStub.symm r₁).1 (eStub.symm r₂).1 heq with h1 | h2
      · exact Or.inl (eStub.symm.injective (Subtype.ext h1))
      · right
        change r₂ = eStub ⟨Z.1.1.partner (eStub.symm r₁).1, _⟩
        exact eStub.symm.injective (by rw [Equiv.symm_apply_apply]; exact Subtype.ext h2)⟩

/-- Inverse map from `ValidPairing d (U.image (Sym2.map Sigma.fst))` to valid completions of $U$. -/
private noncomputable def supersetFromLinkVP {d : V → ℕ}
    (X : ValidPairing d ∅) {U : Finset (Sym2 (Stub d ∅))} (hUX : U ⊆ X.1.pairs)
    (eStub : {p : Stub d ∅ // s(p, X.1.partner p) ∉ U} ≃ Stub d (U.image (Sym2.map Sigma.fst)))
    (he_fst : ∀ q : {p : Stub d ∅ // s(p, X.1.partner p) ∉ U}, (eStub q).1 = q.1.1)
    (he_symm_fst : ∀ r : Stub d (U.image (Sym2.map Sigma.fst)), (eStub.symm r).1.1 = r.1)
    (W : ValidPairing d (U.image (Sym2.map Sigma.fst))) :
    {Z : ValidPairing d ∅ // U ⊆ Z.1.pairs} := by
  classical
  let ρ₀ := U.image (Sym2.map Sigma.fst)
  have hX' := isValidPairing_def d ∅ X.1 ▸ X.2
  have hW' := isValidPairing_def d ρ₀ W.1 ▸ W.2
  let partZ : Stub d ∅ → Stub d ∅ := fun p ↦
    if hp : s(p, X.1.partner p) ∈ U then X.1.partner p
    else (eStub.symm (W.1.partner (eStub ⟨p, hp⟩))).1
  have hpart_inv : Function.Involutive partZ := fun p ↦ by
    dsimp only [partZ]
    by_cases hp : s(p, X.1.partner p) ∈ U
    · have hp' : s(X.1.partner p, X.1.partner (X.1.partner p)) ∈ U := by
        rwa [X.1.partner_partner, Sym2.eq_swap]
      rw [dite_eq_left hp, dite_eq_left hp', X.1.partner_partner]
    · rw [dite_eq_right hp]
      have hq := (eStub.symm (W.1.partner (eStub ⟨p, hp⟩))).2
      rw [dite_eq_right hq]; simp
  have hpart_loop : ∀ p : Stub d ∅, partZ p ≠ p := fun p ↦ by
    dsimp only [partZ]
    by_cases hp : s(p, X.1.partner p) ∈ U
    · rw [dite_eq_left hp]; exact X.1.loopless p
    · rw [dite_eq_right hp]; intro heq
      exact W.1.loopless (eStub ⟨p, hp⟩) (eStub.symm.injective
        ((Subtype.ext heq).trans (eStub.symm_apply_apply _).symm))
  let Z0 : Pairing (Stub d ∅) := ⟨partZ, hpart_inv, hpart_loop⟩
  have hUZ0 : U ⊆ Z0.pairs := by
    intro α hαU
    induction α using Sym2.ind with
    | _ p q =>
      have hpq : X.1.partner p = q := (X.1.mem_pairs_iff p q).mp (hUX hαU)
      subst hpq; rw [Z0.mem_pairs_iff]
      change partZ p = X.1.partner p; dsimp only [partZ]; rw [dite_eq_left hαU]
  have hValidZ0 : IsValidPairing d ∅ Z0 := by
    rw [isValidPairing_def]
    refine ⟨fun p ↦ ?_, fun _ ↦ notMem_empty _, fun p q heq ↦ ?_⟩
    · change p.1 ≠ (partZ p).1; dsimp only [partZ]
      by_cases hp : s(p, X.1.partner p) ∈ U
      · rw [dite_eq_left hp]; exact hX'.1 p
      · rw [dite_eq_right hp, he_symm_fst]
        have h := hW'.1 (eStub ⟨p, hp⟩); rwa [he_fst] at h
    · change s(p.1, (partZ p).1) = s(q.1, (partZ q).1) at heq
      dsimp only [partZ] at heq
      by_cases hp : s(p, X.1.partner p) ∈ U <;> by_cases hq : s(q, X.1.partner q) ∈ U
      · rw [dite_eq_left hp, dite_eq_left hq] at heq
        rcases hX'.2.2 p q heq with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (by change X.1.partner p = partZ p; dsimp only [partZ]; rw [dite_eq_left hp])
      · rw [dite_eq_left hp, dite_eq_right hq, he_symm_fst] at heq
        have hinρ : s(p.1, (X.1.partner p).1) ∈ ρ₀ := mem_image.mpr ⟨_, hp, rfl⟩
        have hnotρ := hW'.2.1 (eStub ⟨q, hq⟩); rw [he_fst, ← heq] at hnotρ
        exact absurd hinρ hnotρ
      · rw [dite_eq_right hp, dite_eq_left hq, he_symm_fst] at heq
        have hinρ : s(q.1, (X.1.partner q).1) ∈ ρ₀ := mem_image.mpr ⟨_, hq, rfl⟩
        have hnotρ := hW'.2.1 (eStub ⟨p, hp⟩); rw [he_fst, heq] at hnotρ
        exact absurd hinρ hnotρ
      · rw [dite_eq_right hp, dite_eq_right hq, he_symm_fst, he_symm_fst] at heq
        have heqW : s((eStub ⟨p, hp⟩).1, (W.1.partner (eStub ⟨p, hp⟩)).1) =
            s((eStub ⟨q, hq⟩).1, (W.1.partner (eStub ⟨q, hq⟩)).1) := by
          rwa [he_fst, he_fst]
        rcases hW'.2.2 _ _ heqW with h1 | h2
        · exact Or.inl (Subtype.ext_iff.mp (eStub.injective h1))
        · right; change q = partZ p
          dsimp only [partZ]; rw [dite_eq_right hp, ← h2, Equiv.symm_apply_apply]
  exact ⟨⟨Z0, hValidZ0⟩, hUZ0⟩

/-- Equivalence between valid completions of $U \in \binom{X}{m - 2}$ and `ValidPairing d ρ₀`
where $\rho_0 = \Phi(U)$, satisfying $\Phi(Z) = \rho_0 \cup \Phi(W)$. -/
private noncomputable def validPairingSupersetEquiv {d : V → ℕ}
    (hd : SimpleGraph.IsGraphical d) (X : ValidPairing d ∅)
    {U : Finset (Sym2 (Stub d ∅))} (hU : U ∈ powersetCard (edgeCount d - 2) X.1.pairs) :
    let ρ₀ := U.image (Sym2.map Sigma.fst)
    {e : {Z : ValidPairing d ∅ // U ⊆ Z.1.pairs} ≃ ValidPairing d ρ₀ //
      ρ₀ ∈ (switchComplex d).level (edgeCount d - 2) ∧
      ∀ Z : {Z : ValidPairing d ∅ // U ⊆ Z.1.pairs},
        projPairing Z.1.1 = ρ₀ ∪ projPairing (e Z).1} := by
  classical
  intro ρ₀
  obtain ⟨hUX, _⟩ := mem_powersetCard.mp hU
  obtain ⟨eStub, hρ₀_lvl, he_fst, he_symm_fst⟩ := uncoveredStubEquiv hd X hU
  let toVP := supersetToLinkVP X hUX eStub he_fst he_symm_fst
  let fromVP := supersetFromLinkVP X hUX eStub he_fst he_symm_fst
  have hleft : Function.LeftInverse fromVP toVP := by
    rintro ⟨Z, hUZ⟩
    apply Subtype.ext; apply Subtype.ext; apply Pairing.ext; funext p
    dsimp [fromVP, supersetFromLinkVP, toVP, supersetToLinkVP]
    by_cases hp : s(p, X.1.partner p) ∈ U
    · rw [dite_eq_left hp]
      exact ((Z.1.mem_pairs_iff p _).mp (hUZ hp)).symm
    · rw [dite_eq_right hp]; simp
  have hright : Function.RightInverse fromVP toVP := by
    intro W
    apply Subtype.ext; apply Pairing.ext; funext r
    dsimp [toVP, supersetToLinkVP, fromVP, supersetFromLinkVP]
    have hnot : s((eStub.symm r).1, X.1.partner (eStub.symm r).1) ∉ U := (eStub.symm r).2
    apply eStub.symm.injective
    rw [Equiv.symm_apply_apply]
    apply Subtype.ext
    simp [hnot]
  refine ⟨⟨toVP, fromVP, hleft, hright⟩, hρ₀_lvl, fun ⟨Z, hUZ⟩ ↦ ?_⟩
  ext e
  simp only [mem_projPairing_iff, mem_union]
  refine ⟨fun ⟨p, hp_e⟩ ↦ ?_, fun h ↦ ?_⟩
  · by_cases hp : s(p, X.1.partner p) ∈ U
    · left
      have hZX : Z.1.partner p = X.1.partner p := (Z.1.mem_pairs_iff p _).mp (hUZ hp)
      have hin : s(p.1, (X.1.partner p).1) ∈ ρ₀ := mem_image.mpr ⟨_, hp, rfl⟩
      rwa [← hp_e, hZX]
    · right
      refine ⟨eStub ⟨p, hp⟩, ?_⟩
      dsimp [toVP, supersetToLinkVP]
      rw [he_fst, he_fst]; simpa using hp_e
  · rcases h with heρ | ⟨r, hr_e⟩
    · obtain ⟨α, hαU, rfl⟩ := mem_image.mp heρ
      induction α using Sym2.ind with
      | _ p q =>
        have hpqZ : Z.1.partner p = q := (Z.1.mem_pairs_iff p q).mp (hUZ hαU)
        exact ⟨p, by rw [hpqZ]; rfl⟩
    · refine ⟨(eStub.symm r).1, ?_⟩
      rw [he_symm_fst]
      dsimp [toVP, supersetToLinkVP] at hr_e
      rwa [he_fst] at hr_e

/-- The projected edge set $\Phi(U)$ of any $(m - 2)$-subset $U \subseteq X$ is an $(m - 2)$-face of
`switchComplex d`. -/
theorem image_mem_level_sub_two {d : V → ℕ} (hd : SimpleGraph.IsGraphical d)
    (X : ValidPairing d ∅) {U : Finset (Sym2 (Stub d ∅))}
    (hU : U ∈ powersetCard (edgeCount d - 2) X.1.pairs) :
    U.image (Sym2.map Sigma.fst) ∈ (switchComplex d).level (edgeCount d - 2) :=
  (uncoveredStubEquiv hd X hU).2.1

/-- For any $(m - 2)$-subset $U \subseteq X$ with image $\rho_0 = \Phi(U)$, the number of valid
pairings $Y \in \mathcal{Q}$ containing $U$ with $\Phi(Y) = \tau$ equals
$\prod_{v \in V} d^{\mathrm{res}}_{\rho_0}(v)!$ when $\rho_0 \subseteq \tau$, and $0$ otherwise. -/
theorem card_valid_supersets_projPairing {d : V → ℕ} (hd : SimpleGraph.IsGraphical d)
    (hm : 2 ≤ edgeCount d) (X : ValidPairing d ∅) (τ : (switchComplex d).Level (edgeCount d))
    {U : Finset (Sym2 (Stub d ∅))} (hU : U ∈ powersetCard (edgeCount d - 2) X.1.pairs) :
    (univ.filter (fun Y : Pairing (Stub d ∅) ↦
      U ⊆ Y.pairs ∧ IsValidPairing d ∅ Y ∧ projPairing Y = τ.1)).card =
      if U.image (Sym2.map Sigma.fst) ⊆ τ.1 then
        ∏ v : V, Nat.factorial (resDeg d (U.image (Sym2.map Sigma.fst)) v)
      else 0 := by
  revert hm τ hU
  set m := edgeCount d
  intro hm τ hU
  set ρ₀ := U.image (Sym2.map Sigma.fst)
  obtain ⟨eU, hρ_lvl, hproj_eq⟩ := validPairingSupersetEquiv hd X hU
  by_cases hρτ : ρ₀ ⊆ τ.1
  · rw [ite_eq_left hρτ]
    obtain ⟨hτX, hτc⟩ := ((switchComplex d).mem_level_iff m τ.1).mp τ.2
    obtain ⟨hρX, hρc⟩ := ((switchComplex d).mem_level_iff (m - 2) ρ₀).mp hρ_lvl
    have hdiff_mem : τ.1 \ ρ₀ ∈ ((switchComplex d).link ρ₀).level 2 :=
      (SimplicialComplex.mem_link_level_iff hρX 2 _).mpr
        ⟨disjoint_sdiff_self_right, by rwa [union_sdiff_of_subset hρτ],
          by rw [card_sdiff_of_subset hρτ, hτc, hρc]; omega⟩
    rw [← card_validPairing_fiber hd hm hρ_lvl ⟨τ.1 \ ρ₀, hdiff_mem⟩]
    refine card_bij
      (fun Y hY ↦ eU ⟨⟨Y, (mem_filter.mp hY).2.2.1⟩, (mem_filter.mp hY).2.1⟩)
      (fun Y hY ↦ by
        obtain ⟨_, hUY, hVY, hprojY⟩ := mem_filter.mp hY
        refine mem_filter.mpr ⟨mem_univ _, ?_⟩
        let z : {Z : ValidPairing d ∅ // U ⊆ Z.1.pairs} := ⟨⟨Y, hVY⟩, hUY⟩
        have hpz := hproj_eq z
        change projPairing Y = ρ₀ ∪ projPairing (eU z).1 at hpz
        have hdisjW := (SimplicialComplex.mem_link_level_iff hρX 2 _).mp
          (projPairing_mem_link_level hd hm hρ_lvl (eU z).2) |>.1
        change projPairing (eU z).1 = τ.1 \ ρ₀
        rw [← hprojY, hpz, union_sdiff_cancel_left hdisjW])
      (fun _ _ _ _ h ↦ congrArg (fun z ↦ z.1.1) (eU.injective h))
      (fun W hW ↦ by
        have hprojW : projPairing W.1 = τ.1 \ ρ₀ := (mem_filter.mp hW).2
        let z := eU.symm W
        refine ⟨z.1.1, mem_filter.mpr ⟨mem_univ _, z.2, z.1.2, ?_⟩,
          by dsimp [z]; exact eU.apply_symm_apply W⟩
        have hpz := hproj_eq z
        rw [eU.apply_symm_apply, hprojW, union_sdiff_of_subset hρτ] at hpz
        exact hpz)
  · rw [ite_eq_right hρτ]
    rw [card_eq_zero, filter_eq_empty_iff]
    intro Y _ ⟨hUY, hVY, hprojY⟩
    have hpz := hproj_eq ⟨⟨Y, hVY⟩, hUY⟩
    exact hρτ (hprojY ▸ hpz.symm ▸ subset_union_left)

private lemma validSuperset_ratio_eq {d : V → ℕ} (hd : SimpleGraph.IsGraphical d)
    (hm : 2 ≤ edgeCount d) (X : ValidPairing d ∅) (τ : (switchComplex d).Level (edgeCount d))
    {U : Finset (Sym2 (Stub d ∅))} (hU : U ∈ powersetCard (edgeCount d - 2) X.1.pairs) :
    (((univ.filter (fun Y : Pairing (Stub d ∅) ↦
      U ⊆ Y.pairs ∧ IsValidPairing d ∅ Y ∧ projPairing Y = τ.1)).card : ℝ) /
      (validSupersetCount d U : ℝ)) =
    if U.image (Sym2.map Sigma.fst) ⊆ τ.1 then
      1 / ((((switchComplex d).link (U.image (Sym2.map Sigma.fst))).level 2).card : ℝ)
    else 0 := by
  have hnum := card_valid_supersets_projPairing hd hm X τ hU
  revert hm τ hU hnum
  set m := edgeCount d
  intro hm τ hU hnum
  set ρ₀ := U.image (Sym2.map Sigma.fst)
  obtain ⟨eU, hρ_lvl, _⟩ := validPairingSupersetEquiv hd X hU
  set M := ∏ v : V, Nat.factorial (resDeg d ρ₀ v)
  have hM_pos : 0 < (M : ℝ) := Nat.cast_pos.mpr (prod_pos fun v _ ↦ Nat.factorial_pos _)
  have htot_eq : validSupersetCount d U =
      (((switchComplex d).link ρ₀).level 2).card * M := by
    have h1 : validSupersetCount d U = Fintype.card {Z : ValidPairing d ∅ // U ⊆ Z.1.pairs} := by
      rw [validSupersetCount_def]
      refine card_bij (fun Y hY ↦ ⟨⟨Y, (mem_filter.mp hY).2.2⟩, (mem_filter.mp hY).2.1⟩)
        (fun _ _ ↦ mem_univ _)
        (fun _ _ _ _ h ↦ congrArg (fun z ↦ z.1.1) h)
        (fun z _ ↦ ⟨z.1.1, mem_filter.mpr ⟨mem_univ _, z.2, z.1.2⟩, rfl⟩)
    have h2 : Fintype.card (ValidPairing d ρ₀) =
        (((switchComplex d).link ρ₀).level 2).card * M := by
      rw [← card_univ]
      have hpart := card_eq_sum_card_image
        (fun W : ValidPairing d ρ₀ ↦
          (⟨projPairing W.1, projPairing_mem_link_level hd hm hρ_lvl W.2⟩ :
            ((switchComplex d).link ρ₀).Level 2)) univ
      have hall : ∀ η' : ((switchComplex d).link ρ₀).Level 2,
          (univ.filter (fun W : ValidPairing d ρ₀ ↦
            (⟨projPairing W.1, projPairing_mem_link_level hd hm hρ_lvl W.2⟩ :
              ((switchComplex d).link ρ₀).Level 2) = η')).card = M := fun η' ↦ by
        have heq_f : univ.filter (fun W : ValidPairing d ρ₀ ↦
            (⟨projPairing W.1, projPairing_mem_link_level hd hm hρ_lvl W.2⟩ :
              ((switchComplex d).link ρ₀).Level 2) = η') =
            univ.filter (fun W : ValidPairing d ρ₀ ↦ projPairing W.1 = η'.1) := by
          ext W; simp [Subtype.ext_iff]
        rw [heq_f, card_validPairing_fiber hd hm hρ_lvl η']
      have himg_eq : univ.image (fun W : ValidPairing d ρ₀ ↦
          (⟨projPairing W.1, projPairing_mem_link_level hd hm hρ_lvl W.2⟩ :
            ((switchComplex d).link ρ₀).Level 2)) = univ := by
        ext η'; simp only [mem_image, mem_univ, true_and, iff_true]
        have hpos : 0 < (univ.filter
            (fun W : ValidPairing d ρ₀ ↦ projPairing W.1 = η'.1)).card := by
          rw [card_validPairing_fiber hd hm hρ_lvl η']
          exact prod_pos fun v _ ↦ Nat.factorial_pos _
        obtain ⟨W, hW⟩ := card_pos.mp hpos
        exact ⟨W, Subtype.ext (mem_filter.mp hW).2⟩
      rw [hpart, himg_eq, sum_congr rfl fun η' _ ↦ hall η', sum_const, card_univ,
        Fintype.card_coe, smul_eq_mul]
    rw [h1, Fintype.card_congr eU, h2]
  rw [hnum]
  by_cases hρτ : ρ₀ ⊆ τ.1
  · simp only [hρτ, ↓reduceIte]
    obtain ⟨hτX, hτc⟩ := ((switchComplex d).mem_level_iff m τ.1).mp τ.2
    obtain ⟨hρX, hρc⟩ := ((switchComplex d).mem_level_iff (m - 2) ρ₀).mp hρ_lvl
    have hdiff_mem : τ.1 \ ρ₀ ∈ ((switchComplex d).link ρ₀).level 2 :=
      (SimplicialComplex.mem_link_level_iff hρX 2 _).mpr
        ⟨disjoint_sdiff_self_right, by rwa [union_sdiff_of_subset hρτ],
          by rw [card_sdiff_of_subset hρτ, hτc, hρc]; omega⟩
    have hc_pos : 0 < ((((switchComplex d).link ρ₀).level 2).card : ℝ) :=
      Nat.cast_pos.mpr (card_pos.mpr ⟨τ.1 \ ρ₀, hdiff_mem⟩)
    change (M : ℝ) / (validSupersetCount d U : ℝ) = _
    rw [htot_eq, Nat.cast_mul]
    field_simp [hc_pos.ne', hM_pos.ne']
  · simp only [hρτ, ↓reduceIte, Nat.cast_zero, zero_div]

/-- One-step fiber projection identity: for any $X \in \mathcal{Q}$ and $\tau \in
\mathcal{R}_{\mathbf{d}}(m)$,
$$\sum_{Y \in \mathcal{Q} : \Phi(Y) = \tau} \widehat{\mathbf{P}}(X, Y) =
\mathbf{P}_2(\Phi(X), \tau).$$ -/
theorem sum_extLiftedWalk_fiber {d : V → ℕ} (hd : SimpleGraph.IsGraphical d)
    (hm : 2 ≤ edgeCount d) (X : ValidPairing d ∅) (τ : (switchComplex d).Level (edgeCount d)) :
    (∑ Y ∈ univ.filter (fun Y : Pairing (Stub d ∅) ↦
        IsValidPairing d ∅ Y ∧ projPairing Y = τ.1),
      extLiftedWalk d X.1 Y) =
      (switchComplex d).downUpWalk (edgeCount d) 2 (projToTop hd X) τ := by
  revert hm τ
  set m := edgeCount d
  intro hm τ
  have hlhs :
      (∑ Y ∈ univ.filter (fun Y : Pairing (Stub d ∅) ↦
          IsValidPairing d ∅ Y ∧ projPairing Y = τ.1),
        extLiftedWalk d X.1 Y) =
      (1 / (Nat.choose m 2 : ℝ)) *
        ∑ U ∈ powersetCard (m - 2) X.1.pairs,
          (((univ.filter (fun Y : Pairing (Stub d ∅) ↦
            U ⊆ Y.pairs ∧ IsValidPairing d ∅ Y ∧ projPairing Y = τ.1)).card : ℝ) /
            (validSupersetCount d U : ℝ)) := by
    have hterm : ∀ Y ∈ univ.filter (fun Y : Pairing (Stub d ∅) ↦
        IsValidPairing d ∅ Y ∧ projPairing Y = τ.1),
        extLiftedWalk d X.1 Y =
          (1 / (Nat.choose m 2 : ℝ)) *
            ∑ U ∈ powersetCard (m - 2) X.1.pairs,
              if U ⊆ Y.pairs then 1 / (validSupersetCount d U : ℝ) else 0 := fun Y hY ↦ by
      rw [extLiftedWalk_apply, ite_eq_left X.2, ite_eq_left (mem_filter.mp hY).2.1]
    rw [sum_congr rfl hterm, ← mul_sum, sum_comm]
    congr 1
    refine sum_congr rfl fun U _ ↦ ?_
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one_div]
    refine congrArg (fun c : ℕ ↦ (c : ℝ) / _) (congrArg Finset.card ?_)
    ext Y; simp only [mem_filter, mem_univ, true_and]; tauto
  rw [hlhs, sum_congr rfl fun U hU ↦ validSuperset_ratio_eq hd hm X τ hU,
    (switchComplex d).downUpWalk_apply, Nat.choose_symm hm]
  congr 1
  have hrhs_f :
      (∑ ρ : (switchComplex d).Level (m - 2),
        if ρ.1 ⊆ (projToTop hd X).1 ∧ ρ.1 ⊆ τ.1 then
          1 / ((((switchComplex d).link ρ.1).level 2).card : ℝ) else 0) =
      ∑ ρ ∈ univ.filter (fun ρ : (switchComplex d).Level (m - 2) ↦ ρ.1 ⊆ projPairing X.1),
        if ρ.1 ⊆ τ.1 then
          1 / ((((switchComplex d).link ρ.1).level 2).card : ℝ) else 0 := by
    rw [sum_filter]
    refine sum_congr rfl fun ρ _ ↦ ?_
    rw [projToTop_coe]
    by_cases h1 : ρ.1 ⊆ projPairing X.1 <;> by_cases h2 : ρ.1 ⊆ τ.1 <;> simp [h1, h2]
  rw [hrhs_f]
  refine sum_bij
    (fun U hU ↦ ⟨U.image (Sym2.map Sigma.fst), (validPairingSupersetEquiv hd X hU).2.1⟩)
    (fun U hU ↦ mem_filter.mpr ⟨mem_univ _, fun e he ↦ by
      obtain ⟨α, hαU, rfl⟩ := mem_image.mp he
      exact mem_projPairing_of_mem_pairs ((mem_powersetCard.mp hU).1 hαU)⟩)
    (fun U₁ hU₁ U₂ hU₂ heq ↦ by
      have himg : U₁.image (Sym2.map Sigma.fst) = U₂.image (Sym2.map Sigma.fst) :=
        Subtype.ext_iff.mp heq
      ext α; refine ⟨fun h1 ↦ ?_, fun h2 ↦ ?_⟩
      · obtain ⟨β, hβ, hmap⟩ := mem_image.mp (himg ▸ mem_image_of_mem _ h1)
        exact injOn_projPairing X.2 ((mem_powersetCard.mp hU₁).1 h1)
          ((mem_powersetCard.mp hU₂).1 hβ) hmap.symm ▸ hβ
      · obtain ⟨β, hβ, hmap⟩ := mem_image.mp (himg.symm ▸ mem_image_of_mem _ h2)
        exact injOn_projPairing X.2 ((mem_powersetCard.mp hU₂).1 h2)
          ((mem_powersetCard.mp hU₁).1 hβ) hmap.symm ▸ hβ)
    (fun ρ hρ ↦ by
      have hsub : ρ.1 ⊆ projPairing X.1 := (mem_filter.mp hρ).2
      have hρc := ((switchComplex d).mem_level_iff (m - 2) ρ.1).mp ρ.2 |>.2
      let U := X.1.pairs.filter (fun α ↦ Sym2.map Sigma.fst α ∈ ρ.1)
      have himg : U.image (Sym2.map Sigma.fst) = ρ.1 := by
        ext e; simp only [U, mem_image, mem_filter]
        refine ⟨fun ⟨α, ⟨_, heρ⟩, hmap⟩ ↦ hmap ▸ heρ, fun heρ ↦ ?_⟩
        obtain ⟨p, hp_eq⟩ := (mem_projPairing_iff X.1 e).mp (hsub heρ)
        have hp_map : Sym2.map Sigma.fst s(p, X.1.partner p) = e :=
          (Sym2.map_mk Sigma.fst p (X.1.partner p)).trans hp_eq
        exact ⟨s(p, X.1.partner p), ⟨(X.1.mem_pairs_iff p _).mpr rfl, hp_map ▸ heρ⟩, hp_map⟩
      have hU_sub : U ⊆ X.1.pairs := filter_subset _ _
      have hUc : U.card = m - 2 := by
        have hc := card_image_of_injOn ((injOn_projPairing X.2).mono hU_sub)
        rw [himg, hρc] at hc; exact hc.symm
      exact ⟨U, mem_powersetCard.mpr ⟨hU_sub, hUc⟩, Subtype.ext himg⟩)
    (fun _ _ ↦ rfl)

/-- Support preservation and $s$-step fiber projection identity for `extLiftedWalk`:
started at $X \in \mathcal{Q}$, $\widehat{\mathbf{P}}^s(X, \cdot)$ assigns mass $0$ outside
$\mathcal{Q}$ and projects under $\Phi$ to $\mathbf{P}_2^s(\Phi(X), \cdot)$. -/
theorem pow_extLiftedWalk_fiber {d : V → ℕ} (hd : SimpleGraph.IsGraphical d)
    (hm : 2 ≤ edgeCount d) (X : ValidPairing d ∅) (s : ℕ) :
    (∀ Y : Pairing (Stub d ∅), ¬ IsValidPairing d ∅ Y → (extLiftedWalk d ^ s) X.1 Y = 0) ∧
    (∀ τ : (switchComplex d).Level (edgeCount d),
      (∑ Y ∈ univ.filter (fun Y : Pairing (Stub d ∅) ↦
          IsValidPairing d ∅ Y ∧ projPairing Y = τ.1),
        (extLiftedWalk d ^ s) X.1 Y) =
        ((switchComplex d).downUpWalk (edgeCount d) 2 ^ s) (projToTop hd X) τ) := by
  induction s with
  | zero =>
    refine ⟨fun Y hnot ↦ ?_, fun τ ↦ ?_⟩
    · simp only [pow_zero, Matrix.one_apply]
      by_cases h : X.1 = Y
      · subst h; exact absurd X.2 hnot
      · exact ite_eq_right h
    · simp only [pow_zero, Matrix.one_apply]
      by_cases hτ : projToTop hd X = τ
      · rw [ite_eq_left hτ, sum_eq_single X.1]
        · simp
        · intro Y _ hne; exact ite_eq_right (Ne.symm hne)
        · intro habs
          have hxτ : projPairing X.1 = τ.1 :=
            (projToTop_coe hd X).symm.trans (congrArg Subtype.val hτ)
          exact absurd (mem_filter.mpr ⟨mem_univ _, X.2, hxτ⟩) habs
      · rw [ite_eq_right hτ]
        refine sum_eq_zero fun Y hY ↦ ?_
        by_cases heq : X.1 = Y
        · subst heq
          exact absurd (Subtype.ext ((projToTop_coe hd X).trans (mem_filter.mp hY).2.2)) hτ
        · exact ite_eq_right heq
  | succ s ih =>
    obtain ⟨hzero_s, hfib_s⟩ := ih
    refine ⟨fun Y hnot ↦ ?_, fun τ ↦ ?_⟩
    · simp only [pow_succ, Matrix.mul_apply]
      refine sum_eq_zero fun Z _ ↦ ?_
      by_cases hZ : IsValidPairing d ∅ Z
      · have h0 : extLiftedWalk d Z Y = 0 := by
          rw [extLiftedWalk_apply, ite_eq_left hZ, ite_eq_right hnot]
        rw [h0, mul_zero]
      · rw [hzero_s Z hZ, zero_mul]
    · simp only [pow_succ, Matrix.mul_apply]
      rw [sum_comm]
      have hvp_sum :
          (∑ Z : Pairing (Stub d ∅),
            ∑ Y ∈ univ.filter (fun Y : Pairing (Stub d ∅) ↦
                IsValidPairing d ∅ Y ∧ projPairing Y = τ.1),
              (extLiftedWalk d ^ s) X.1 Z * extLiftedWalk d Z Y) =
          ∑ Z : ValidPairing d ∅,
            (extLiftedWalk d ^ s) X.1 Z.1 *
              (switchComplex d).downUpWalk (edgeCount d) 2 (projToTop hd Z) τ := by
        rw [← sum_subset (subset_univ (univ.filter (IsValidPairing d ∅)))]
        · refine sum_bij (fun Z hZ ↦ ⟨Z, (mem_filter.mp hZ).2⟩)
            (fun _ _ ↦ mem_univ _)
            (fun _ _ _ _ h ↦ Subtype.ext_iff.mp h)
            (fun W _ ↦ ⟨W.1, mem_filter.mpr ⟨mem_univ _, W.2⟩, rfl⟩)
            (fun Z hZ ↦ by
              rw [← mul_sum, sum_extLiftedWalk_fiber hd hm ⟨Z, (mem_filter.mp hZ).2⟩ τ])
        · intro Z _ hnotZ
          have hnv : ¬ IsValidPairing d ∅ Z := fun hv ↦ hnotZ (mem_filter.mpr ⟨mem_univ _, hv⟩)
          exact sum_eq_zero fun Y _ ↦ by rw [hzero_s Z hnv, zero_mul]
      rw [hvp_sum, ← sum_fiberwise_of_maps_to (g := projToTop hd) (fun _ _ ↦ mem_univ _)]
      refine sum_congr rfl fun σ _ ↦ ?_
      have hσ_eq :
          (∑ Z ∈ univ.filter (fun Z : ValidPairing d ∅ ↦ projToTop hd Z = σ),
            (extLiftedWalk d ^ s) X.1 Z.1 *
              (switchComplex d).downUpWalk (edgeCount d) 2 (projToTop hd Z) τ) =
          (∑ Y ∈ univ.filter (fun Y : Pairing (Stub d ∅) ↦
              IsValidPairing d ∅ Y ∧ projPairing Y = σ.1),
            (extLiftedWalk d ^ s) X.1 Y) *
            (switchComplex d).downUpWalk (edgeCount d) 2 σ τ := by
        rw [sum_mul]
        refine sum_bij (fun Z _ ↦ Z.1)
          (fun Z hZ ↦ mem_filter.mpr ⟨mem_univ _, Z.2,
            (projToTop_coe hd Z).symm.trans (congrArg Subtype.val (mem_filter.mp hZ).2)⟩)
          (fun _ _ _ _ h ↦ Subtype.ext h)
          (fun Y hY ↦ ⟨⟨Y, (mem_filter.mp hY).2.1⟩, mem_filter.mpr ⟨mem_univ _,
            Subtype.ext ((projToTop_coe hd ⟨Y, (mem_filter.mp hY).2.1⟩).trans
              (mem_filter.mp hY).2.2)⟩, rfl⟩)
          (fun Z hZ ↦ by rw [(mem_filter.mp hZ).2])
      rw [hσ_eq, hfib_s σ]

end LiftedWalk

end Papers.arxiv_2610_09506
