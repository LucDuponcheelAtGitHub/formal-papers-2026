module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jinglong Zhao, "Optimal Control Variates
   for Survey Sampling and Causal Inference", arXiv:2608.15333 (v2),
   https://arxiv.org/abs/2608.15333v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_15333.NetworkInterferenceEstimators

/-!
# Network Interference Plug-In Asymptotics Non-Vacuity Witness

This module constructs an explicit non-degenerate circle-network neighborhood interference sequence
jointly inhabiting `HasKnownExposureMapping`, `HasExposureOutcomes`, `IsNetInterferenceDesign`,
`IsNetRegularBases`, bounded potential outcomes, and all asymptotic hypotheses of Theorem 3
(`tendsto_netPlugInCV_consistency`, `tendsto_netPlugInCV_variance_sub`,
`tendstoInDistribution_netPlugInCV_studentized`) in `arXiv:2608.15333v2` under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2608_15333.exists_netPlugInCV_asymptotics_witness`: joint non-vacuity witness
  for `IsNetRegularBases` and Theorem 3 on circle-network neighborhood interference (`n ≥ 12`).
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators Matrix ProbabilityTheory Topology unitInterval

namespace Papers.arxiv_2608_15333

private lemma circleDist_eq_zero_iff {n : ℕ} (i j : Fin n) : circleDist i j = 0 ↔ j = i := by
  constructor
  · intro hd; ext; simp only [circleDist_def] at hd
    by_cases hcmp : i.1 ≤ j.1
    · have hmod1 : (j.1 + n - i.1) % n = j.1 - i.1 := by
        rw [show j.1 + n - i.1 = (j.1 - i.1) + n by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)]
      by_cases heq : i.1 = j.1
      · exact heq.symm
      · have hmod2 : (i.1 + n - j.1) % n = i.1 + n - j.1 := Nat.mod_eq_of_lt (by omega)
        rw [hmod1, hmod2] at hd; omega
    · have hmod1 : (i.1 + n - j.1) % n = i.1 - j.1 := by
        rw [show i.1 + n - j.1 = (i.1 - j.1) + n by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)]
      have hmod2 : (j.1 + n - i.1) % n = j.1 + n - i.1 := Nat.mod_eq_of_lt (by omega)
      rw [hmod1, hmod2] at hd; omega
  · intro hij; subst hij; exact circleDist_self j

private lemma card_circleDist_eq_one {n : ℕ} (hn : 5 ≤ n) (i : Fin n) :
    (Finset.univ.filter fun j : Fin n ↦ circleDist i j = 1).card = 2 := by
  have h1_eq : (Finset.univ.filter fun j : Fin n ↦ circleDist i j = 1) =
      {circlePrev hn i, circleNext hn i} := by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    have h1 := mem_circleAdj_iff hn i j
    simp only [circleAdj_def, Finset.mem_insert, Finset.mem_singleton] at h1
    have h0 := circleDist_eq_zero_iff i j
    constructor
    · intro hd1
      have hle : circleDist i j ≤ 1 := by omega
      rcases h1.mpr hle with h | rfl | h
      · exact Or.inl h
      · exact absurd (h0.mpr rfl) (by omega)
      · exact Or.inr h
    · intro h
      have hle : circleDist i j ≤ 1 := h1.mp (h.elim Or.inl (fun h2 ↦ Or.inr (Or.inr h2)))
      have hne : j ≠ i := by
        rcases h with rfl | rfl <;> intro heq <;>
          have hv := congrArg Fin.val heq <;> simp only [circlePrev_def, circleNext_def] at hv
        · by_cases hi0 : i.1 = 0
          · rw [hi0, zero_add, Nat.mod_eq_of_lt (by omega)] at hv; omega
          · rw [show i.1 + n - 1 = (i.1 - 1) + n by omega, Nat.add_mod_right,
              Nat.mod_eq_of_lt (by omega)] at hv; omega
        · by_cases hin : i.1 + 1 = n
          · rw [hin, Nat.mod_self] at hv; omega
          · rw [Nat.mod_eq_of_lt (by omega)] at hv; omega
      have h0' : circleDist i j ≠ 0 := fun hd ↦ hne (h0.mp hd)
      omega
  rw [h1_eq]; refine Finset.card_pair fun h ↦ ?_
  have hv := congrArg Fin.val h; simp only [circlePrev_def, circleNext_def] at hv
  by_cases hi0 : i.1 = 0
  · rw [hi0, zero_add, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hv; omega
  · rw [show i.1 + n - 1 = (i.1 - 1) + n by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega)] at hv
    by_cases hin : i.1 + 1 = n
    · rw [hin, Nat.mod_self] at hv; omega
    · rw [Nat.mod_eq_of_lt (by omega)] at hv; omega

private lemma card_circleDist_le_two {n : ℕ} (hn : 5 ≤ n) (i : Fin n) :
    (Finset.univ.filter fun j : Fin n ↦ circleDist i j ≤ 2).card = 5 := by
  let Sle2 : Finset (Fin n) := Finset.univ.filter fun j : Fin n ↦ circleDist i j ≤ 2
  have h10 := card_circleDepNbhd hn (netFirstIdx i)
  let e₁ : Fin n ↪ Fin (2 * n) := ⟨netFirstIdx, fun _ _ h ↦ netFirstIdx_inj.mp h⟩
  let e₂ : Fin n ↪ Fin (2 * n) := ⟨netSecondIdx, fun _ _ h ↦ netSecondIdx_inj.mp h⟩
  have heq : circleDepNbhd hn (netFirstIdx i) = Sle2.map e₁ ∪ Sle2.map e₂ := by
    ext l; rcases fin_two_mul_cases l with ⟨j, rfl⟩ | ⟨j, rfl⟩
    · simp only [Finset.mem_union, Finset.mem_map]
      constructor
      · intro h; refine Or.inl ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, ?_⟩, rfl⟩
        simpa [circleDepNbhd_def] using h
      · rintro (⟨a, ha, h⟩ | ⟨a, _, h⟩)
        · have hja : a = j := netFirstIdx_inj.mp h
          subst hja; simpa [circleDepNbhd_def] using (Finset.mem_filter.mp ha).2
        · exact absurd h.symm (netFirstIdx_ne_netSecondIdx j a)
    · simp only [Finset.mem_union, Finset.mem_map]
      constructor
      · intro h; refine Or.inr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, ?_⟩, rfl⟩
        simpa [circleDepNbhd_def] using h
      · rintro (⟨a, _, h⟩ | ⟨a, ha, h⟩)
        · exact absurd h (netFirstIdx_ne_netSecondIdx a j)
        · have hja : a = j := netSecondIdx_inj.mp h
          subst hja; simpa [circleDepNbhd_def] using (Finset.mem_filter.mp ha).2
  have hdisj : Disjoint (Sle2.map e₁) (Sle2.map e₂) :=
    Finset.disjoint_left.mpr fun _ hx₁ hx₂ ↦ by
      rcases Finset.mem_map.mp hx₁ with ⟨a, _, rfl⟩
      rcases Finset.mem_map.mp hx₂ with ⟨b, _, h⟩
      exact netFirstIdx_ne_netSecondIdx a b h.symm
  change Sle2.card = 5
  rw [heq, Finset.card_union_of_disjoint hdisj, Finset.card_map, Finset.card_map] at h10
  omega

private lemma card_circleDist_eq_two {n : ℕ} (hn : 5 ≤ n) (i : Fin n) :
    (Finset.univ.filter fun j : Fin n ↦ circleDist i j = 2).card = 2 := by
  let S1 : Finset (Fin n) := Finset.univ.filter fun j : Fin n ↦ circleDist i j = 1
  let S2 : Finset (Fin n) := Finset.univ.filter fun j : Fin n ↦ circleDist i j = 2
  let Sle2 : Finset (Fin n) := Finset.univ.filter fun j : Fin n ↦ circleDist i j ≤ 2
  have hcard5 : Sle2.card = 5 := card_circleDist_le_two hn i
  have hpart : Sle2 = insert i (S1 ∪ S2) := by
    ext j; simp only [Sle2, S1, S2, Finset.mem_insert, Finset.mem_union, Finset.mem_filter,
      Finset.mem_univ, true_and]
    have h0 := (circleDist_eq_zero_iff i j).symm
    omega
  have hi_not : i ∉ S1 ∪ S2 := by simp [S1, S2]
  have hdisj12 : Disjoint S1 S2 := by
    rw [Finset.disjoint_left]; intro j hj1 hj2; rw [Finset.mem_filter] at hj1 hj2; omega
  have hcard1 : S1.card = 2 := card_circleDist_eq_one hn i
  rw [hpart, Finset.card_insert_of_notMem hi_not, Finset.card_union_of_disjoint hdisj12,
    hcard1] at hcard5
  change S2.card = 2; omega

private lemma circleNetwork_sum_omega1 {n : ℕ} (hn : 5 ≤ n) (i : Fin n) :
    (∑ j : Fin n,
      (if circleDist i j = 0 then (7 / 64 : ℝ)
       else if circleDist i j = 1 then 3 / 64
       else if circleDist i j = 2 then 1 / 64 else 0)) = 15 / 64 := by
  let S0 : Finset (Fin n) := {i}
  let S1 : Finset (Fin n) := Finset.univ.filter fun j : Fin n ↦ circleDist i j = 1
  let S2 : Finset (Fin n) := Finset.univ.filter fun j : Fin n ↦ circleDist i j = 2
  let f : Fin n → ℝ := fun j ↦
    if circleDist i j = 0 then 7 / 64
    else if circleDist i j = 1 then 3 / 64
    else if circleDist i j = 2 then 1 / 64 else 0
  have hsub : ∑ j : Fin n, f j = ∑ j ∈ S0 ∪ (S1 ∪ S2), f j := by
    refine (Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ ?_).symm
    simp only [S0, S1, S2, Finset.mem_union, Finset.mem_singleton, Finset.mem_filter,
      Finset.mem_univ, true_and, not_or] at hj
    have h0 : circleDist i j ≠ 0 := fun hd ↦ hj.1 ((circleDist_eq_zero_iff i j).mp hd)
    simp [f, h0, hj.2.1, hj.2.2]
  have hd0 : Disjoint S0 (S1 ∪ S2) := by
    rw [Finset.disjoint_singleton_left]; simp [S1, S2]
  have hd12 : Disjoint S1 S2 := by
    rw [Finset.disjoint_left]; intro j hj1 hj2; rw [Finset.mem_filter] at hj1 hj2; omega
  have hs0 : ∑ j ∈ S0, f j = 7 / 64 := by simp [S0, f]
  have hs1 : ∑ j ∈ S1, f j = 6 / 64 := by
    rw [Finset.sum_congr rfl fun j hj ↦ show f j = 3 / 64 from by
        simp [f, (Finset.mem_filter.mp hj).2],
      Finset.sum_const, card_circleDist_eq_one hn i, nsmul_eq_mul]; norm_num
  have hs2 : ∑ j ∈ S2, f j = 2 / 64 := by
    rw [Finset.sum_congr rfl fun j hj ↦ show f j = 1 / 64 from by
        simp [f, (Finset.mem_filter.mp hj).2],
      Finset.sum_const, card_circleDist_eq_two hn i, nsmul_eq_mul]; norm_num
  rw [hsub, Finset.sum_union hd0, Finset.sum_union hd12, hs0, hs1, hs2]; norm_num

private lemma circleNetwork_sum_omega2 {n : ℕ} (hn : 5 ≤ n) (i : Fin n) :
    (∑ j : Fin n, if circleDist i j ≤ 2 then (-1 / 64 : ℝ) else 0) = -5 / 64 := by
  rw [← Finset.sum_filter,
    Finset.sum_congr rfl fun _ _ ↦ (rfl : (-1 / 64 : ℝ) = -1 / 64),
    Finset.sum_const, card_circleDist_le_two hn i, nsmul_eq_mul]; norm_num

private lemma circleNetwork_ones_gram_eigenvalue {n : ℕ} (hn : 5 ≤ n) :
    let πHalf : Fin n → unitInterval := fun _ ↦ ⟨1 / 2, by norm_num⟩
    let P := bernoulliDesignMeasure πHalf
    let a₁ : Fin n → ℝ := fun _ ↦ 1
    let a₀ : Fin n → ℝ := fun _ ↦ 1
    (5 / 32 : ℝ) * (n : ℝ) ≤
      sortedEigenvalue
        ((netBlockBasis a₁ a₀)ᵀ *
          netOmega P bernoulliCoord (circleExposure hn) (circleAllTreated hn)
            (circleAllControl hn) *
          netBlockBasis a₁ a₀) 1 := by
  intro πHalf P a₁ a₀
  let Ω := netOmega P bernoulliCoord (circleExposure hn) (circleAllTreated hn)
    (circleAllControl hn)
  let B := netBlockBasis a₁ a₀
  let M : Matrix (Fin 2) (Fin 2) ℝ := Bᵀ * Ω * B
  obtain ⟨_, _, hblocks, _⟩ := circleNetwork_bernoulliHalf_properties hn
  have hcol : ∀ r : Fin 2, ∀ k : Fin (2 * n),
      (∑ x : Fin (2 * n), B x r * Ω x k) =
        ∑ i : Fin n, Ω (if r = 0 then netFirstIdx i else netSecondIdx i) k := fun r k ↦ by
    rw [sum_fin_two_mul]; fin_cases r <;> simp [B, a₁, a₀]
  have hmentry : ∀ r s : Fin 2, M r s =
      ∑ i : Fin n, ∑ j : Fin n,
        Ω (if r = 0 then netFirstIdx i else netSecondIdx i)
          (if s = 0 then netFirstIdx j else netSecondIdx j) := fun r s ↦ by
    simp only [M, Matrix.mul_apply, Matrix.transpose_apply, hcol r]
    rw [sum_fin_two_mul]; fin_cases s
    · simp only [Fin.zero_eta, ↓reduceIte, B, a₁, netBlockBasis_netFirstIdx_zero, mul_one,
        netBlockBasis_netSecondIdx_zero, mul_zero, Finset.sum_const_zero, add_zero]
      exact Finset.sum_comm
    · simp only [Fin.mk_one, one_ne_zero, ↓reduceIte, B, a₀, netBlockBasis_netFirstIdx_one,
        mul_zero, Finset.sum_const_zero, netBlockBasis_netSecondIdx_one, mul_one, zero_add]
      exact Finset.sum_comm
  have hm00 : M 0 0 = (15 / 64 : ℝ) * (n : ℝ) := by
    rw [hmentry 0 0]; simp only [↓reduceIte]
    have hrow : ∀ i : Fin n, ∑ j : Fin n, Ω (netFirstIdx i) (netFirstIdx j) = 15 / 64 :=
      fun i ↦ by
        dsimp only [Ω, P, πHalf]; rw [Finset.sum_congr rfl fun j _ ↦ (hblocks i j).1]
        exact circleNetwork_sum_omega1 hn i
    simp_rw [hrow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have hm11 : M 1 1 = (15 / 64 : ℝ) * (n : ℝ) := by
    rw [hmentry 1 1]; simp only [one_ne_zero, ↓reduceIte]
    have hrow : ∀ i : Fin n, ∑ j : Fin n, Ω (netSecondIdx i) (netSecondIdx j) = 15 / 64 :=
      fun i ↦ by
        dsimp only [Ω, P, πHalf]; rw [Finset.sum_congr rfl fun j _ ↦ (hblocks i j).2.1]
        exact circleNetwork_sum_omega1 hn i
    simp_rw [hrow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have hm01 : M 0 1 = (-5 / 64 : ℝ) * (n : ℝ) := by
    rw [hmentry 0 1]; simp only [↓reduceIte, one_ne_zero]
    have hrow : ∀ i : Fin n, ∑ j : Fin n, Ω (netFirstIdx i) (netSecondIdx j) = -5 / 64 :=
      fun i ↦ by
        dsimp only [Ω, P, πHalf]; rw [Finset.sum_congr rfl fun j _ ↦ (hblocks i j).2.2.1]
        exact circleNetwork_sum_omega2 hn i
    simp_rw [hrow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have hm10 : M 1 0 = (-5 / 64 : ℝ) * (n : ℝ) := by
    rw [hmentry 1 0]; simp only [one_ne_zero, ↓reduceIte]
    have hrow : ∀ i : Fin n, ∑ j : Fin n, Ω (netSecondIdx i) (netFirstIdx j) = -5 / 64 :=
      fun i ↦ by
        dsimp only [Ω, P, πHalf]; rw [Finset.sum_congr rfl fun j _ ↦ (hblocks i j).2.2.2]
        exact circleNetwork_sum_omega2 hn i
    simp_rw [hrow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have hMsymm : M.IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      (isSymm_netOmega P bernoulliCoord (circleExposure hn) (circleAllTreated hn)
        (circleAllControl hn)).eq, ← Matrix.mul_assoc]
  have hquad : ∀ v : Fin 2 → ℝ,
      ((5 / 32 : ℝ) * (n : ℝ)) * dotProduct v v ≤ dotProduct v (M.mulVec v) := fun v ↦ by
    have hvM : dotProduct v (M.mulVec v) =
        ((n : ℝ) / 64) * (10 * (v 0 ^ 2 + v 1 ^ 2) + 5 * (v 0 - v 1) ^ 2) := by
      simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, hm00, hm01, hm10, hm11]; ring
    have hvv : dotProduct v v = v 0 ^ 2 + v 1 ^ 2 := by
      simp only [dotProduct, Fin.sum_univ_two]; ring
    rw [hvM, hvv]
    nlinarith [mul_nonneg (Nat.cast_nonneg n) (sq_nonneg (v 0 - v 1))]
  have hv := hquad (sortedEigenvector M 1)
  rw [mulVec_sortedEigenvector hMsymm 1, dotProduct_smul, smul_eq_mul,
    dotProduct_sortedEigenvector_self hMsymm 1, mul_one, mul_one] at hv
  exact hv

private lemma circleNetwork_any_row_sum_ge {n : ℕ} (hn5 : 5 ≤ n) (Y₁ : Fin n → ℝ)
    (hY1 : ∀ i : Fin n, |Y₁ i| = 1) (i : Fin n) :
    let πHalf : Fin n → unitInterval := fun _ ↦ ⟨1 / 2, by norm_num⟩
    let Ω := netOmega (bernoulliDesignMeasure πHalf) bernoulliCoord (circleExposure hn5)
      (circleAllTreated hn5) (circleAllControl hn5)
    (-1 / 64 : ℝ) ≤ ∑ j : Fin n, Y₁ i * Ω (netFirstIdx i) (netFirstIdx j) * Y₁ j := by
  intro πHalf Ω
  obtain ⟨_, _, hblocks, _⟩ := circleNetwork_bernoulliHalf_properties hn5
  let g : Fin n → ℝ := fun j ↦ Y₁ i * Ω (netFirstIdx i) (netFirstIdx j) * Y₁ j
  have hg_ge : ∀ j : Fin n, -|Ω (netFirstIdx i) (netFirstIdx j)| ≤ g j := fun j ↦ by
    have habs : |g j| = |Ω (netFirstIdx i) (netFirstIdx j)| := by
      dsimp only [g]; rw [abs_mul, abs_mul, hY1 i, hY1 j, one_mul, mul_one]
    linarith [(abs_le.mp habs.le).1]
  have hdiag : g i = 7 / 64 := by
    dsimp only [g, Ω, πHalf]
    rw [(hblocks i i).1, circleDist_self]
    simp only [↓reduceIte]
    have hsq : Y₁ i * Y₁ i = 1 := by
      have h1 := sq_abs (Y₁ i); rw [hY1 i, one_pow, sq] at h1; exact h1.symm
    linarith
  let S1 : Finset (Fin n) := Finset.univ.filter fun j : Fin n ↦ circleDist i j = 1
  let S2 : Finset (Fin n) := Finset.univ.filter fun j : Fin n ↦ circleDist i j = 2
  have hsum_abs : ∑ j ∈ Finset.univ.erase i, |Ω (netFirstIdx i) (netFirstIdx j)| = 8 / 64 := by
    have hsub : ∑ j ∈ Finset.univ.erase i, |Ω (netFirstIdx i) (netFirstIdx j)| =
        ∑ j ∈ S1 ∪ S2, |Ω (netFirstIdx i) (netFirstIdx j)| := by
      refine (Finset.sum_subset (fun j hj ↦ ?_) fun j hj1 hj2 ↦ ?_).symm
      · rw [Finset.mem_erase]
        simp only [S1, S2, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hj
        exact ⟨fun hij ↦ by subst hij; simp at hj, Finset.mem_univ j⟩
      · rw [Finset.mem_erase] at hj1
        simp only [S1, S2, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
          not_or] at hj2
        have h0 : circleDist i j ≠ 0 := by
          intro hd; apply hj1.1; ext
          simp only [circleDist_def] at hd
          by_cases hcmp : i.1 ≤ j.1
          · have hmod1 : (j.1 + n - i.1) % n = j.1 - i.1 := by
              rw [show j.1 + n - i.1 = (j.1 - i.1) + n by omega, Nat.add_mod_right,
                Nat.mod_eq_of_lt (by omega)]
            by_cases heq : i.1 = j.1
            · exact heq.symm
            · have hmod2 : (i.1 + n - j.1) % n = i.1 + n - j.1 :=
                Nat.mod_eq_of_lt (by omega)
              rw [hmod1, hmod2] at hd; omega
          · have hmod1 : (i.1 + n - j.1) % n = i.1 - j.1 := by
              rw [show i.1 + n - j.1 = (i.1 - j.1) + n by omega, Nat.add_mod_right,
                Nat.mod_eq_of_lt (by omega)]
            have hmod2 : (j.1 + n - i.1) % n = j.1 + n - i.1 :=
              Nat.mod_eq_of_lt (by omega)
            rw [hmod1, hmod2] at hd; omega
        dsimp only [Ω, πHalf]; rw [(hblocks i j).1]; simp [h0, hj2.1, hj2.2]
    have hdisj12 : Disjoint S1 S2 := by
      rw [Finset.disjoint_left]; intro j hj1 hj2; rw [Finset.mem_filter] at hj1 hj2; omega
    have hs1 : ∑ j ∈ S1, |Ω (netFirstIdx i) (netFirstIdx j)| = 6 / 64 := by
      rw [Finset.sum_congr rfl fun j hj ↦ show |Ω (netFirstIdx i) (netFirstIdx j)| = 3 / 64 from by
          dsimp only [Ω, πHalf]; rw [(hblocks i j).1, (Finset.mem_filter.mp hj).2]; norm_num,
        Finset.sum_const, card_circleDist_eq_one hn5 i, nsmul_eq_mul]; norm_num
    have hs2 : ∑ j ∈ S2, |Ω (netFirstIdx i) (netFirstIdx j)| = 2 / 64 := by
      rw [Finset.sum_congr rfl fun j hj ↦ show |Ω (netFirstIdx i) (netFirstIdx j)| = 1 / 64 from by
          dsimp only [Ω, πHalf]; rw [(hblocks i j).1, (Finset.mem_filter.mp hj).2]; norm_num,
        Finset.sum_const, card_circleDist_eq_two hn5 i, nsmul_eq_mul]; norm_num
    rw [hsub, Finset.sum_union hdisj12, hs1, hs2]; norm_num
  rw [← Finset.add_sum_erase Finset.univ g (Finset.mem_univ i), hdiag]
  have hrest : -8 / 64 ≤ ∑ j ∈ Finset.univ.erase i, g j := by
    have hle := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ.erase i) ↦ hg_ge j
    rw [Finset.sum_neg_distrib, hsum_abs] at hle; linarith
  linarith

private lemma circleNetwork_half_split_quad_ge {n : ℕ} (hn : 12 ≤ n) :
    let πHalf : Fin n → unitInterval := fun _ ↦ ⟨1 / 2, by norm_num⟩
    let Ω := netOmega (bernoulliDesignMeasure πHalf) bernoulliCoord
      (circleExposure (by omega : 5 ≤ n))
      (circleAllTreated (by omega : 5 ≤ n)) (circleAllControl (by omega : 5 ≤ n))
    let Y₁ : Fin n → ℝ := fun i ↦ if i.1 < n / 2 then 1 else -1
    ((15 : ℝ) * (n : ℝ) - 128) / 64 ≤
      ∑ i : Fin n, ∑ j : Fin n, Y₁ i * Ω (netFirstIdx i) (netFirstIdx j) * Y₁ j := by
  intro πHalf Ω Y₁
  have hn5 : 5 ≤ n := by omega
  obtain ⟨_, _, hblocks, _⟩ := circleNetwork_bernoulliHalf_properties hn5
  have hY1 : ∀ i : Fin n, |Y₁ i| = 1 := fun i ↦ by dsimp only [Y₁]; split_ifs <;> norm_num
  let G : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦
    (2 ≤ i.1 ∧ i.1 + 2 < n / 2) ∨ (n / 2 + 2 ≤ i.1 ∧ i.1 + 2 < n)
  let B : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦
    ¬((2 ≤ i.1 ∧ i.1 + 2 < n / 2) ∨ (n / 2 + 2 ≤ i.1 ∧ i.1 + 2 < n))
  have hG_row : ∀ i ∈ G,
      ∑ j : Fin n, Y₁ i * Ω (netFirstIdx i) (netFirstIdx j) * Y₁ j = 15 / 64 := fun i hi ↦ by
    simp only [G, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    have hterm : ∀ j : Fin n,
        Y₁ i * Ω (netFirstIdx i) (netFirstIdx j) * Y₁ j =
          (if circleDist i j = 0 then (7 / 64 : ℝ)
           else if circleDist i j = 1 then 3 / 64
           else if circleDist i j = 2 then 1 / 64 else 0) := fun j ↦ by
      dsimp only [Ω, πHalf]; rw [(hblocks i j).1]
      by_cases hd : circleDist i j ≤ 2
      · have hij : i.1 - 2 ≤ j.1 ∧ j.1 ≤ i.1 + 2 := by
          simp only [circleDist_def] at hd
          by_cases hcmp : i.1 ≤ j.1
          · have hmod1 : (j.1 + n - i.1) % n = j.1 - i.1 := by
              rw [show j.1 + n - i.1 = (j.1 - i.1) + n by omega, Nat.add_mod_right,
                Nat.mod_eq_of_lt (by omega)]
            by_cases heq : i.1 = j.1
            · omega
            · have hmod2 : (i.1 + n - j.1) % n = i.1 + n - j.1 :=
                Nat.mod_eq_of_lt (by omega)
              rw [hmod1, hmod2] at hd; omega
          · have hmod1 : (i.1 + n - j.1) % n = i.1 - j.1 := by
              rw [show i.1 + n - j.1 = (i.1 - j.1) + n by omega, Nat.add_mod_right,
                Nat.mod_eq_of_lt (by omega)]
            have hmod2 : (j.1 + n - i.1) % n = j.1 + n - i.1 :=
              Nat.mod_eq_of_lt (by omega)
            rw [hmod1, hmod2] at hd; omega
        have hYeq : Y₁ i * Y₁ j = 1 := by
          dsimp only [Y₁]
          rcases hi with ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩
          · rw [ite_eq_left (by omega), ite_eq_left (by omega)]; norm_num
          · rw [ite_eq_right (by omega), ite_eq_right (by omega)]; norm_num
        dsimp only
        calc Y₁ i * (if circleDist i j = 0 then (7 / 64 : ℝ)
              else if circleDist i j = 1 then 3 / 64
              else if circleDist i j = 2 then 1 / 64 else 0) * Y₁ j
          _ = (Y₁ i * Y₁ j) * (if circleDist i j = 0 then (7 / 64 : ℝ)
              else if circleDist i j = 1 then 3 / 64
              else if circleDist i j = 2 then 1 / 64 else 0) := by ring
          _ = _ := by rw [hYeq, one_mul]
      · have h0 : circleDist i j ≠ 0 := by omega
        have h1 : circleDist i j ≠ 1 := by omega
        have h2 : circleDist i j ≠ 2 := by omega
        simp [h0, h1, h2]
    simp_rw [hterm]; exact circleNetwork_sum_omega1 hn5 i
  have hB_card : B.card ≤ 8 := by
    let S : Finset ℕ := {0, 1, n / 2 - 2, n / 2 - 1, n / 2, n / 2 + 1, n - 2, n - 1}
    have hsub : B.image Fin.val ⊆ S := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨i, hi, rfl⟩
      simp only [B, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      simp only [S, Finset.mem_insert, Finset.mem_singleton]; omega
    calc B.card = (B.image Fin.val).card :=
      (Finset.card_image_of_injective B Fin.val_injective).symm
      _ ≤ S.card := Finset.card_le_card hsub
      _ ≤ 8 := by
          refine (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ?_)
          refine (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ?_)
          refine (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ?_)
          refine (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ?_)
          refine (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ?_)
          refine (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ?_)
          refine (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ?_)
          simp
  have hpart : G.card + B.card = n := by
    have h := (Finset.univ : Finset (Fin n)).card_filter_add_card_filter_not
      (fun i : Fin n ↦ (2 ≤ i.1 ∧ i.1 + 2 < n / 2) ∨ (n / 2 + 2 ≤ i.1 ∧ i.1 + 2 < n))
    simpa [G, B, Finset.card_univ, Fintype.card_fin] using h
  have hsplit : (∑ i : Fin n, ∑ j : Fin n, Y₁ i * Ω (netFirstIdx i) (netFirstIdx j) * Y₁ j) =
      (∑ i ∈ G, ∑ j : Fin n, Y₁ i * Ω (netFirstIdx i) (netFirstIdx j) * Y₁ j) +
      (∑ i ∈ B, ∑ j : Fin n, Y₁ i * Ω (netFirstIdx i) (netFirstIdx j) * Y₁ j) :=
    (Finset.sum_filter_add_sum_filter_not Finset.univ _ _).symm
  rw [hsplit, Finset.sum_congr rfl hG_row, Finset.sum_const, nsmul_eq_mul]
  have hB_ge : (B.card : ℝ) * (-1 / 64 : ℝ) ≤
      ∑ i ∈ B, ∑ j : Fin n, Y₁ i * Ω (netFirstIdx i) (netFirstIdx j) * Y₁ j :=
    (by simp [Finset.sum_const, nsmul_eq_mul] :
      (B.card : ℝ) * (-1 / 64 : ℝ) = ∑ _i ∈ B, (-1 / 64 : ℝ)).trans_le
      (Finset.sum_le_sum fun i _ ↦ circleNetwork_any_row_sum_ge hn5 Y₁ hY1 i)
  have hG_cast : (G.card : ℝ) + (B.card : ℝ) = (n : ℝ) := by exact_mod_cast hpart
  have hB_cast : (B.card : ℝ) ≤ 8 := by exact_mod_cast hB_card
  linarith

private lemma circleNetwork_alt_oracle_var_ge {n : ℕ} (hn : 12 ≤ n) :
    let πHalf : Fin n → unitInterval := fun _ ↦ ⟨1 / 2, by norm_num⟩
    let P := bernoulliDesignMeasure πHalf
    let Y₁ : Fin n → ℝ := fun i ↦ if i.1 < n / 2 then 1 else -1
    let Y₀ : Fin n → ℝ := fun _ ↦ 0
    let Yfull : Fin n → (Fin n → Bool) → ℝ := fun i w ↦
      Y₁ i * ((∑ j : circleAdj (by omega : 5 ≤ n) i,
        if circleExposure (by omega : 5 ≤ n) i w j then (1 : ℝ) else 0) / 3)
    let a₁ : Fin n → ℝ := fun _ ↦ 1
    let a₀ : Fin n → ℝ := fun _ ↦ 1
    (1 : ℝ) ≤ (n : ℝ) *
      variance (netCV P bernoulliCoord Yfull (circleExposure (by omega : 5 ≤ n))
        (circleAllTreated (by omega : 5 ≤ n)) (circleAllControl (by omega : 5 ≤ n)) a₁ a₀
        (netOptGamma P bernoulliCoord (circleExposure (by omega : 5 ≤ n))
          (circleAllTreated (by omega : 5 ≤ n)) (circleAllControl (by omega : 5 ≤ n))
          Y₁ Y₀ a₁ a₀)) P := by
  intro πHalf P Y₁ Y₀ Yfull a₁ a₀
  have hn5 : 5 ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  obtain ⟨hp1, hp0, hblocks, _⟩ := circleNetwork_bernoulliHalf_properties hn5
  have hout : HasExposureOutcomes (circleExposure hn5) Yfull (circleAllTreated hn5)
      (circleAllControl hn5) Y₁ Y₀ := (hasExposureOutcomes_iff _ _ _ _ _ _).mpr ⟨fun i w hw ↦ by
    simp only [Yfull, hw, circleAllTreated_def, ↓reduceIte, Finset.sum_const, Finset.card_univ,
      Fintype.card_coe, card_circleAdj hn5 i, nsmul_eq_mul, mul_one]; ring,
    fun i w hw ↦ by
      simp only [Yfull, hw, circleAllControl_def, Bool.false_eq_true, ↓reduceIte,
        Finset.sum_const_zero, zero_div, mul_zero, Y₀]⟩
  have h1_pos : ∀ i : Fin n, 0 < netProb₁ P bernoulliCoord (circleExposure hn5)
      (circleAllTreated hn5) i := fun i ↦ by rw [hp1 i]; norm_num
  have h0_pos : ∀ i : Fin n, 0 < netProb₀ P bernoulliCoord (circleExposure hn5)
      (circleAllControl hn5) i := fun i ↦ by rw [hp0 i]; norm_num
  rw [variance_netCV_netOptGamma_eq measurable_bernoulliCoord hout h1_pos h0_pos a₁ a₀]
  let B := netBlockBasis a₁ a₀
  let Ω := netOmega P bernoulliCoord (circleExposure hn5) (circleAllTreated hn5)
    (circleAllControl hn5)
  let PiMat := netPiMatrix P bernoulliCoord (circleExposure hn5) (circleAllTreated hn5)
    (circleAllControl hn5)
  let Y := netYVec Y₁ Y₀
  have hPiInv : PiMat⁻¹ = Matrix.diagonal (fun _ : Fin (2 * n) ↦ (8 : ℝ)) := by
    rw [inv_netPiMatrix (fun i ↦ (h1_pos i).ne') (fun i ↦ (h0_pos i).ne')]
    ext k l; by_cases hkl : k = l
    · subst hkl; rcases fin_two_mul_cases k with ⟨i, rfl⟩ | ⟨i, rfl⟩
      · simp only [netPiMatrix_netFirstIdx, Matrix.diagonal_apply_eq]; rw [hp1 i]; norm_num
      · simp only [netPiMatrix_netSecondIdx, Matrix.diagonal_apply_eq]; rw [hp0 i]; norm_num
    · simp [hkl]
  have hY_sec : ∀ i : Fin n, Y (netSecondIdx i) = 0 := fun i ↦ by simp [Y, Y₀]
  have hPiInvY : ∀ k : Fin (2 * n), (PiMat⁻¹.mulVec Y) k = 8 * Y k := fun k ↦ by
    rw [hPiInv, Matrix.mulVec_diagonal]
  have hquad_Y_ge : (15 : ℝ) * (n : ℝ) - 128 ≤
      dotProduct Y ((PiMat⁻¹ * Ω * PiMat⁻¹).mulVec Y) := by
    have hsym : (PiMat⁻¹)ᵀ = PiMat⁻¹ := by simp [hPiInv]
    have hquad_eq : dotProduct Y ((PiMat⁻¹ * Ω * PiMat⁻¹).mulVec Y) =
        64 * ∑ i : Fin n, ∑ j : Fin n, Y₁ i * Ω (netFirstIdx i) (netFirstIdx j) * Y₁ j := by
      have h1 : dotProduct Y ((PiMat⁻¹ * Ω * PiMat⁻¹).mulVec Y) =
          dotProduct (PiMat⁻¹.mulVec Y) (Ω.mulVec (PiMat⁻¹.mulVec Y)) := by
        calc dotProduct Y ((PiMat⁻¹ * Ω * PiMat⁻¹).mulVec Y)
          _ = dotProduct Y (((PiMat⁻¹)ᵀ * (Ω * PiMat⁻¹)).mulVec Y) := by
              rw [hsym, Matrix.mul_assoc]
          _ = dotProduct (PiMat⁻¹.mulVec Y) ((Ω * PiMat⁻¹).mulVec Y) := by
              rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
          _ = dotProduct (PiMat⁻¹.mulVec Y) (Ω.mulVec (PiMat⁻¹.mulVec Y)) := by
              rw [← Matrix.mulVec_mulVec]
      rw [h1, show PiMat⁻¹.mulVec Y = (8 : ℝ) • Y by ext k; exact hPiInvY k]
      simp only [dotProduct, Matrix.mulVec, Pi.smul_apply, smul_eq_mul]
      have hz1 : ∑ i : Fin n, 8 * Y (netSecondIdx i) *
          ∑ x : Fin (2 * n), Ω (netSecondIdx i) x * (8 * Y x) = 0 :=
        Finset.sum_eq_zero fun i _ ↦ by rw [hY_sec i]; ring
      rw [sum_fin_two_mul, hz1, add_zero, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hz2 : ∑ j : Fin n, Ω (netFirstIdx i) (netSecondIdx j) * (8 * Y (netSecondIdx j)) = 0 :=
        Finset.sum_eq_zero fun j _ ↦ by rw [hY_sec j]; ring
      rw [sum_fin_two_mul, hz2, add_zero, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_; simp only [Y, netYVec_netFirstIdx]; ring
    rw [hquad_eq]
    have hsum := circleNetwork_half_split_quad_ge hn
    linarith
  let M : Matrix (Fin 2) (Fin 2) ℝ := Bᵀ * Ω * B
  let u : Fin 2 → ℝ := (Bᵀ * Ω * PiMat⁻¹).mulVec Y
  have hMsymm : M.IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      (isSymm_netOmega P bernoulliCoord (circleExposure hn5) (circleAllTreated hn5)
        (circleAllControl hn5)).eq, ← Matrix.mul_assoc]
  have heig : (5 / 32 : ℝ) * (n : ℝ) ≤ sortedEigenvalue M 1 :=
    circleNetwork_ones_gram_eigenvalue hn5
  have hquad_proj : dotProduct Y ((PiMat⁻¹ * Ω * B * psdPinv M * Bᵀ * Ω * PiMat⁻¹).mulVec Y) ≤
      (32 / (5 * (n : ℝ))) * (u 0 ^ 2 + u 1 ^ 2) := by
    have htr : (Bᵀ * Ω * PiMat⁻¹)ᵀ = PiMat⁻¹ * Ω * B := by
      have hPiSymm : (PiMat⁻¹)ᵀ = PiMat⁻¹ := by simp [hPiInv]
      have hOmSymm : Ωᵀ = Ω := (isSymm_netOmega P bernoulliCoord (circleExposure hn5)
        (circleAllTreated hn5) (circleAllControl hn5)).eq
      rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hPiSymm,
        hOmSymm, Matrix.mul_assoc]
    have hq : dotProduct Y ((PiMat⁻¹ * Ω * B * psdPinv M * Bᵀ * Ω * PiMat⁻¹).mulVec Y) =
        dotProduct u (M⁻¹.mulVec u) := by
      rw [psdPinv_eq_inv_of_posDef (posDef_of_le_sortedEigenvalue_one hMsymm (by positivity) heig)]
      calc dotProduct Y ((PiMat⁻¹ * Ω * B * M⁻¹ * Bᵀ * Ω * PiMat⁻¹).mulVec Y)
        _ = dotProduct Y (((Bᵀ * Ω * PiMat⁻¹)ᵀ * (M⁻¹ * (Bᵀ * Ω * PiMat⁻¹))).mulVec Y) := by
            rw [htr]; simp only [Matrix.mul_assoc]
        _ = dotProduct ((Bᵀ * Ω * PiMat⁻¹).mulVec Y) ((M⁻¹ * (Bᵀ * Ω * PiMat⁻¹)).mulVec Y) := by
            rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
        _ = dotProduct u (M⁻¹.mulVec u) := by rw [← Matrix.mulVec_mulVec Y M⁻¹]
    rw [hq]
    have hle := dotProduct_inv_mulVec_le_of_le_sortedEigenvalue_one hMsymm (by positivity) heig u
    rw [show dotProduct u u = u 0 ^ 2 + u 1 ^ 2 by
      simp only [dotProduct, Fin.sum_univ_two]; ring] at hle
    refine hle.trans_eq ?_; field_simp [hn_pos.ne']
  have hsum_alt : |∑ i : Fin n, Y₁ i| ≤ 1 := by
    let L := Finset.univ.filter fun i : Fin n ↦ i.1 < n / 2
    let R := Finset.univ.filter fun i : Fin n ↦ ¬(i.1 < n / 2)
    have hL : L.card = n / 2 := by
      rw [← Finset.card_range (n / 2)]
      refine Finset.card_nbij (fun i : Fin n ↦ i.1) (fun i hi ↦ ?_)
        (fun _ _ _ _ h ↦ Fin.ext h) (fun k hk ↦ ?_)
      · exact Finset.mem_range.mpr (Finset.mem_filter.mp hi).2
      · have hk' : k < n / 2 := Finset.mem_range.mp hk
        exact ⟨⟨k, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk'⟩, rfl⟩
    have hLR : L.card + R.card = n := by
      have h := (Finset.univ : Finset (Fin n)).card_filter_add_card_filter_not
        (fun i : Fin n ↦ i.1 < n / 2)
      simpa [L, R, Finset.card_univ, Fintype.card_fin] using h
    have hsum_eq : ∑ i : Fin n, Y₁ i = (L.card : ℝ) - (R.card : ℝ) := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin n ↦ i.1 < n / 2)]
      have h1 : ∑ i ∈ L, Y₁ i = (L.card : ℝ) := by
        rw [Finset.sum_congr rfl fun i hi ↦ show Y₁ i = 1 from
            ite_eq_left (Finset.mem_filter.mp hi).2,
          Finset.sum_const, nsmul_eq_mul, mul_one]
      have h2 : ∑ i ∈ R, Y₁ i = -(R.card : ℝ) := by
        rw [Finset.sum_congr rfl fun i hi ↦ show Y₁ i = -1 from
            ite_eq_right (Finset.mem_filter.mp hi).2,
          Finset.sum_const, nsmul_eq_mul]; ring
      change (∑ i ∈ L, Y₁ i) + (∑ i ∈ R, Y₁ i) = _; rw [h1, h2]; ring
    rw [hsum_eq, abs_le]
    have hle1 : L.card ≤ R.card := by omega
    have hle2 : R.card ≤ L.card + 1 := by omega
    have h1r : (L.card : ℝ) ≤ (R.card : ℝ) := by exact_mod_cast hle1
    have h2r : (R.card : ℝ) ≤ (L.card : ℝ) + 1 := by exact_mod_cast hle2
    exact ⟨by linarith, by linarith⟩
  have hu_eq : ∀ r : Fin 2, u r = (if r = 0 then (15 / 8 : ℝ) else -5 / 8) * ∑ i : Fin n, Y₁ i :=
    fun r ↦ by
      dsimp only [u]; rw [← Matrix.mulVec_mulVec, Matrix.mulVec, dotProduct]
      simp only [Matrix.mul_apply, Matrix.transpose_apply]
      simp_rw [hPiInvY]
      have hcol : ∀ k : Fin (2 * n), (∑ x : Fin (2 * n), B x r * Ω x k) =
          ∑ i : Fin n, Ω (if r = 0 then netFirstIdx i else netSecondIdx i) k := fun k ↦ by
        rw [sum_fin_two_mul]; fin_cases r
        · simp only [Fin.zero_eta, ↓reduceIte, B, a₁, netBlockBasis_netFirstIdx_zero, one_mul,
            netBlockBasis_netSecondIdx_zero, zero_mul, Finset.sum_const_zero, add_zero]
        · simp only [Fin.mk_one, one_ne_zero, ↓reduceIte, B, a₀, netBlockBasis_netFirstIdx_one,
            zero_mul, Finset.sum_const_zero, netBlockBasis_netSecondIdx_one, one_mul, zero_add]
      simp_rw [hcol]
      have h2 : ∑ j : Fin n,
          (∑ i : Fin n, Ω (if r = 0 then netFirstIdx i else netSecondIdx i) (netSecondIdx j)) *
            (8 * Y (netSecondIdx j)) = 0 :=
        Finset.sum_eq_zero fun j _ ↦ by rw [hY_sec j]; ring
      rw [sum_fin_two_mul, h2, add_zero]
      simp only [Y, netYVec_netFirstIdx]
      have hrow : ∀ j : Fin n,
          (∑ i : Fin n, Ω (if r = 0 then netFirstIdx i else netSecondIdx i) (netFirstIdx j)) *
            (8 * Y₁ j) = (if r = 0 then (15 / 8 : ℝ) else -5 / 8) * Y₁ j := fun j ↦ by
        fin_cases r
        · simp only [Fin.zero_eta, ↓reduceIte]
          have hs : ∑ i : Fin n, Ω (netFirstIdx i) (netFirstIdx j) = 15 / 64 := by
            dsimp only [Ω, P, πHalf]
            rw [Finset.sum_congr rfl fun i _ ↦ (hblocks i j).1]
            simp_rw [circleDist_comm]
            exact circleNetwork_sum_omega1 hn5 j
          rw [hs]; ring
        · simp only [Fin.mk_one, one_ne_zero, ↓reduceIte]
          have hs : ∑ i : Fin n, Ω (netSecondIdx i) (netFirstIdx j) = -5 / 64 := by
            dsimp only [Ω, P, πHalf]
            rw [Finset.sum_congr rfl fun i _ ↦ (hblocks i j).2.2.2]
            simp_rw [circleDist_comm]
            exact circleNetwork_sum_omega2 hn5 j
          rw [hs]; ring
      simp_rw [hrow, ← Finset.mul_sum]
  have hu0 : |u 0| ≤ 15 / 8 := by
    rw [hu_eq 0]; simp only [↓reduceIte, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 15 / 8)]
    linarith
  have hu1 : |u 1| ≤ 5 / 8 := by
    rw [hu_eq 1]; simp only [one_ne_zero, ↓reduceIte, abs_mul,
      abs_of_neg (by norm_num : (-5 / 8 : ℝ) < 0)]; linarith
  have hu_sq : u 0 ^ 2 + u 1 ^ 2 ≤ 250 / 64 := by
    nlinarith [sq_le_sq' (by linarith [abs_le.mp hu0]) (abs_le.mp hu0).2,
      sq_le_sq' (by linarith [abs_le.mp hu1]) (abs_le.mp hu1).2]
  have hproj_le : dotProduct Y ((PiMat⁻¹ * Ω * B * psdPinv M * Bᵀ * Ω * PiMat⁻¹).mulVec Y) ≤
      25 / (n : ℝ) := by
    refine hquad_proj.trans ((mul_le_mul_of_nonneg_left hu_sq (by positivity)).trans_eq ?_)
    field_simp [hn_pos.ne']; norm_num
  have hdiff_ge : (15 : ℝ) * (n : ℝ) - 128 - 25 / (n : ℝ) ≤
      dotProduct Y ((PiMat⁻¹ * Ω * PiMat⁻¹).mulVec Y) -
        dotProduct Y ((PiMat⁻¹ * Ω * B * psdPinv M * Bᵀ * Ω * PiMat⁻¹).mulVec Y) := by linarith
  have hn12 : (12 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  calc (1 : ℝ) ≤ 15 - 128 / (n : ℝ) - 25 / ((n : ℝ) ^ 2) := by
        have h1 : 128 * (n : ℝ) + 25 ≤ 14 * (n : ℝ) ^ 2 := by nlinarith
        have h2 : (128 * (n : ℝ) + 25) / (n : ℝ) ^ 2 ≤ 14 :=
          (div_le_iff₀ (sq_pos_of_pos hn_pos)).mpr (by linarith)
        have h3 : (128 * (n : ℝ) + 25) / (n : ℝ) ^ 2 = 128 / (n : ℝ) + 25 / (n : ℝ) ^ 2 := by
          field_simp [hn_pos.ne']
        linarith
    _ = (n : ℝ) * ((1 / (n : ℝ) ^ 2) * ((15 : ℝ) * (n : ℝ) - 128 - 25 / (n : ℝ))) := by
        field_simp [hn_pos.ne']
    _ ≤ (n : ℝ) * ((1 / (n : ℝ) ^ 2) *
          (dotProduct Y ((PiMat⁻¹ * Ω * PiMat⁻¹).mulVec Y) -
            dotProduct Y ((PiMat⁻¹ * Ω * B * psdPinv M * Bᵀ * Ω * PiMat⁻¹).mulVec Y))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hdiff_ge (by positivity)) hn_pos.le

private lemma circleNetwork_witness_step {n : ℕ} (hn : 12 ≤ n) :
    let πHalf : Fin n → unitInterval := fun _ ↦ ⟨1 / 2, by norm_num⟩
    let P := bernoulliDesignMeasure πHalf
    let f : (i : Fin n) → (Fin n → Bool) → (Fin n → Bool) := fun i w j ↦
      if j ∈ circleAdj (by omega : 5 ≤ n) i then w j else false
    let d₁ : ∀ _ : Fin n, Fin n → Bool := fun i j ↦ decide (j ∈ circleAdj (by omega : 5 ≤ n) i)
    let d₀ : ∀ _ : Fin n, Fin n → Bool := fun _ _ ↦ false
    let Y₁ : Fin n → ℝ := fun i ↦ if i.1 < n / 2 then 1 else -1
    let Y₀ : Fin n → ℝ := fun _ ↦ 0
    let Yfull : Fin n → (Fin n → Bool) → ℝ := fun i w ↦
      Y₁ i * ((∑ j : circleAdj (by omega : 5 ≤ n) i, if f i w j.1 then (1 : ℝ) else 0) / 3)
    let a₁ : Fin n → ℝ := fun _ ↦ 1
    let a₀ : Fin n → ℝ := fun _ ↦ 1
    HasKnownExposureMapping f Yfull ∧
    HasExposureOutcomes f Yfull d₁ d₀ Y₁ Y₀ ∧
    IsNetInterferenceDesign P bernoulliCoord f d₁ d₀
      (circleDepNbhd (by omega : 5 ≤ n)) (1 / 8) 10 0 0 ∧
    IsNetRegularBases P bernoulliCoord f d₁ d₀ a₁ a₀ 1 (5 / 32) ∧
    (1 : ℝ) ≤ (n : ℝ) *
      variance (netCV P bernoulliCoord Yfull f d₁ d₀ a₁ a₀
        (netOptGamma P bernoulliCoord f d₁ d₀ Y₁ Y₀ a₁ a₀)) P := by
  intro πHalf P f d₁ d₀ Y₁ Y₀ Yfull a₁ a₀
  have hn5 : 5 ≤ n := by omega
  have hd1_eq : ∀ (i : Fin n) (w : Fin n → Bool),
      f i w = d₁ i ↔ circleExposure hn5 i w = circleAllTreated hn5 i := fun i w ↦ by
    constructor
    · intro h; ext ⟨j, hj⟩
      have hj' := congrFun h j
      simpa [f, d₁, hj, circleExposure_def, circleAllTreated_def] using hj'
    · intro h; ext j
      by_cases hj : j ∈ circleAdj hn5 i
      · have hj' := congrFun h ⟨j, hj⟩
        simpa [f, d₁, hj, circleExposure_def, circleAllTreated_def] using hj'
      · simp [f, d₁, hj]
  have hd0_eq : ∀ (i : Fin n) (w : Fin n → Bool),
      f i w = d₀ i ↔ circleExposure hn5 i w = circleAllControl hn5 i := fun i w ↦ by
    constructor
    · intro h; ext ⟨j, hj⟩
      have hj' := congrFun h j
      simpa [f, d₀, hj, circleExposure_def, circleAllControl_def] using hj'
    · intro h; ext j
      by_cases hj : j ∈ circleAdj hn5 i
      · have hj' := congrFun h ⟨j, hj⟩
        simpa [f, d₀, hj, circleExposure_def, circleAllControl_def] using hj'
      · simp [f, d₀, hj]
  have hp1_eq : ∀ i : Fin n, netProb₁ P bernoulliCoord f d₁ i =
      netProb₁ P bernoulliCoord (circleExposure hn5) (circleAllTreated hn5) i := fun i ↦ by
    simp only [netProb₁_def, bernoulliCoord_apply, hd1_eq i]
  have hp0_eq : ∀ i : Fin n, netProb₀ P bernoulliCoord f d₀ i =
      netProb₀ P bernoulliCoord (circleExposure hn5) (circleAllControl hn5) i := fun i ↦ by
    simp only [netProb₀_def, bernoulliCoord_apply, hd0_eq i]
  have hD_eq : netD bernoulliCoord f d₁ d₀ =
      netD bernoulliCoord (circleExposure hn5) (circleAllTreated hn5) (circleAllControl hn5) := by
    ext k ω
    rcases fin_two_mul_cases k with ⟨i, rfl⟩ | ⟨i, rfl⟩
    · simp only [netD_netFirstIdx, boolIndicator_apply, netExpBool_apply, bernoulliCoord_apply,
        hd1_eq i]
    · simp only [netD_netSecondIdx, boolIndicator_apply, netExpBool_apply, bernoulliCoord_apply,
        hd0_eq i]
  have hOm_eq : netOmega P bernoulliCoord f d₁ d₀ =
      netOmega P bernoulliCoord (circleExposure hn5) (circleAllTreated hn5)
        (circleAllControl hn5) := by
    simp [netOmega_def, hD_eq]
  have hPi_eq : netPiMatrix P bernoulliCoord f d₁ d₀ =
      netPiMatrix P bernoulliCoord (circleExposure hn5) (circleAllTreated hn5)
        (circleAllControl hn5) := by
    ext k l; by_cases hkl : k = l
    · subst hkl; rcases fin_two_mul_cases k with ⟨i, rfl⟩ | ⟨i, rfl⟩ <;> simp [hp1_eq, hp0_eq]
    · simp [netPiMatrix_def, hkl]
  have hYf_eq : Yfull = fun i w ↦
      Y₁ i * ((∑ j : circleAdj hn5 i, if circleExposure hn5 i w j then (1 : ℝ) else 0) / 3) := by
    ext i w; simp only [Yfull, f, circleExposure_def, Finset.coe_mem, ↓reduceIte]
  obtain ⟨_, _, _, hcdes⟩ := circleNetwork_bernoulliHalf_properties hn5
  refine ⟨(hasKnownExposureMapping_iff _ _).mpr fun i w w' hw ↦ by simp only [Yfull, hw],
    (hasExposureOutcomes_iff _ _ _ _ _ _).mpr ⟨fun i w hw ↦ ?_, fun i w hw ↦ ?_⟩,
    ?_, ?_, ?_⟩
  · dsimp only [Yfull]; rw [hw]
    simp only [d₁, decide_eq_true_eq, ↓reduceIte, Finset.coe_mem, Finset.sum_const,
      Finset.card_univ, Fintype.card_coe, card_circleAdj hn5 i, nsmul_eq_mul, mul_one]; ring
  · dsimp only [Yfull]; rw [hw]
    simp only [d₀, Bool.false_eq_true, ↓reduceIte, Finset.sum_const_zero, zero_div,
      mul_zero, Y₀]
  · refine ⟨hcdes.π_lo_pos, hcdes.β_nonneg, hcdes.β_lt_one,
      fun i ↦ hp1_eq i ▸ hcdes.positivity₁ i, fun i ↦ hp0_eq i ▸ hcdes.positivity₀ i,
      hcdes.d_bar_pos, hcdes.α_nonneg, hcdes.α_lt_one, hcdes.measurable_W,
      hD_eq ▸ hcdes.dep, hcdes.card_le⟩
  · refine ⟨by norm_num, fun _ ↦ by norm_num [a₁], fun _ ↦ by norm_num [a₀], ?_⟩
    rw [hOm_eq]; exact circleNetwork_ones_gram_eigenvalue hn5
  · have hgam : netOptGamma P bernoulliCoord f d₁ d₀ Y₁ Y₀ a₁ a₀ =
        netOptGamma P bernoulliCoord (circleExposure hn5) (circleAllTreated hn5)
          (circleAllControl hn5) Y₁ Y₀ a₁ a₀ := by
      simp only [netOptGamma_def, hOm_eq, hPi_eq]
    have hcv : netCV P bernoulliCoord Yfull f d₁ d₀ a₁ a₀
          (netOptGamma P bernoulliCoord f d₁ d₀ Y₁ Y₀ a₁ a₀) =
        netCV P bernoulliCoord (fun i w ↦ Y₁ i * ((∑ j : circleAdj hn5 i,
          if circleExposure hn5 i w j then (1 : ℝ) else 0) / 3))
          (circleExposure hn5) (circleAllTreated hn5) (circleAllControl hn5) a₁ a₀
          (netOptGamma P bernoulliCoord (circleExposure hn5) (circleAllTreated hn5)
            (circleAllControl hn5) Y₁ Y₀ a₁ a₀) := by
      ext ω
      simp only [netCV_apply, netHT_apply, netBasisCV₁_apply, netBasisCV₀_apply,
        boolIndicator_apply, netExpBool_apply, bernoulliCoord_apply,
        hd1_eq, hd0_eq, hp1_eq, hp0_eq, hgam, ← hYf_eq]
    rw [hcv]
    exact circleNetwork_alt_oracle_var_ge hn

/-- **Joint non-vacuity witness for network-interference plug-in control variate asymptotics**:
for circle-network neighborhood interference (`circleExposure` on `Fin n`, `n ≥ 5`, neighborhood
size `10`) under symmetric Bernoulli(`1/2`) assignment, all-ones basis vectors `a₁ = a₀ = 1`, and
alternating neighborhood-averaged potential outcomes `Yfull` (`|Y₁ i| ≤ 1`, `|Y₀ i| ≤ 1`), there
exist design and regularity constants (`α = β = 0`, `7 * α + 6 * β < 1`, `c_lo = 1 > 0`)
simultaneously satisfying `HasKnownExposureMapping`, `HasExposureOutcomes`,
`IsNetInterferenceDesign`, `IsNetRegularBases`, coordinatewise measurability of `W`, and all
hypotheses of the three claims of Theorem 3 (`tendsto_netPlugInCV_consistency`,
`tendsto_netPlugInCV_variance_sub`, `tendstoInDistribution_netPlugInCV_studentized`). -/
theorem exists_netPlugInCV_asymptotics_witness :
    ∃ (Ω : ℕ → Type) (_ : ∀ n, MeasurableSpace (Ω n))
      (P : (n : ℕ) → Measure (Ω n)) (_ : ∀ n, IsProbabilityMeasure (P n))
      (Δ : (n : ℕ) → Fin n → Type) (_ : ∀ n i, DecidableEq (Δ n i))
      (W : (n : ℕ) → Fin n → Ω n → Bool) (f : (n : ℕ) → (i : Fin n) → (Fin n → Bool) → Δ n i)
      (d₁ d₀ : (n : ℕ) → ∀ i, Δ n i) (N : (n : ℕ) → Fin (2 * n) → Finset (Fin (2 * n)))
      (Yfull : (n : ℕ) → Fin n → (Fin n → Bool) → ℝ) (Y₁ Y₀ a₁ a₀ : (n : ℕ) → Fin n → ℝ)
      (π_lo d_bar α β a_bar lam_Omega y_bar c_lo : ℝ),
      0 ≤ α ∧ 0 ≤ β ∧
      3 * α + 4 * β < 1 ∧ 4 * α + 4 * β < 1 ∧ 7 * α + 6 * β < 1 ∧
      0 < c_lo ∧
      (∀ n i, Measurable (W n i)) ∧
      (∀ᶠ n in atTop, HasKnownExposureMapping (f n) (Yfull n)) ∧
      (∀ᶠ n in atTop, HasExposureOutcomes (f n) (Yfull n) (d₁ n) (d₀ n) (Y₁ n) (Y₀ n)) ∧
      (∀ᶠ n in atTop,
        IsNetInterferenceDesign (P n) (W n) (f n) (d₁ n) (d₀ n) (N n) π_lo d_bar α β) ∧
      (∀ᶠ n in atTop,
        IsNetRegularBases (P n) (W n) (f n) (d₁ n) (d₀ n) (a₁ n) (a₀ n) a_bar lam_Omega) ∧
      (∀ᶠ n in atTop, ∀ i : Fin n, |Y₁ n i| ≤ y_bar ∧ |Y₀ n i| ≤ y_bar) ∧
      (∀ᶠ n : ℕ in atTop, c_lo ≤ (n : ℝ) *
        variance (netCV (P n) (W n) (Yfull n) (f n) (d₁ n) (d₀ n) (a₁ n) (a₀ n)
          (netOptGamma (P n) (W n) (f n) (d₁ n) (d₀ n) (Y₁ n) (Y₀ n) (a₁ n) (a₀ n)))
          (P n)) := by
  let πHalf : (n : ℕ) → Fin n → unitInterval := fun _ _ ↦ ⟨1 / 2, by norm_num⟩
  let P : (n : ℕ) → Measure (Fin n → Bool) := fun n ↦ bernoulliDesignMeasure (πHalf n)
  let W : (n : ℕ) → Fin n → (Fin n → Bool) → Bool := fun _ ↦ bernoulliCoord
  let f : (n : ℕ) → (i : Fin n) → (Fin n → Bool) → (Fin n → Bool) := fun n i w j ↦
    if h : 5 ≤ n then (if j ∈ circleAdj h i then w j else false) else false
  let d₁ : (n : ℕ) → ∀ _ : Fin n, Fin n → Bool := fun n i j ↦
    if h : 5 ≤ n then decide (j ∈ circleAdj h i) else false
  let d₀ : (n : ℕ) → ∀ _ : Fin n, Fin n → Bool := fun _ _ _ ↦ false
  let N : (n : ℕ) → Fin (2 * n) → Finset (Fin (2 * n)) := fun n k ↦
    if h : 5 ≤ n then circleDepNbhd h k else sutvaDepNbhd k
  let Y₁ : (n : ℕ) → Fin n → ℝ := fun n i ↦ if i.1 < n / 2 then 1 else -1
  let Y₀ : (n : ℕ) → Fin n → ℝ := fun _ _ ↦ 0
  let Yfull : (n : ℕ) → Fin n → (Fin n → Bool) → ℝ := fun n i w ↦
    if h : 5 ≤ n then
      Y₁ n i * ((∑ j : circleAdj h i, if f n i w j.1 then (1 : ℝ) else 0) / 3)
    else 0
  let a₁ : (n : ℕ) → Fin n → ℝ := fun _ _ ↦ 1
  let a₀ : (n : ℕ) → Fin n → ℝ := fun _ _ ↦ 1
  have hwit : ∀ n : ℕ, 12 ≤ n →
      HasKnownExposureMapping (f n) (Yfull n) ∧
      HasExposureOutcomes (f n) (Yfull n) (d₁ n) (d₀ n) (Y₁ n) (Y₀ n) ∧
      IsNetInterferenceDesign (P n) (W n) (f n) (d₁ n) (d₀ n) (N n) (1 / 8) 10 0 0 ∧
      IsNetRegularBases (P n) (W n) (f n) (d₁ n) (d₀ n) (a₁ n) (a₀ n) 1 (5 / 32) ∧
      (1 : ℝ) ≤ (n : ℝ) *
        variance (netCV (P n) (W n) (Yfull n) (f n) (d₁ n) (d₀ n) (a₁ n) (a₀ n)
          (netOptGamma (P n) (W n) (f n) (d₁ n) (d₀ n) (Y₁ n) (Y₀ n) (a₁ n) (a₀ n)))
          (P n) := fun n hn ↦ by
    have hn5 : 5 ≤ n := by omega
    have hf : f n = fun i w j ↦ if j ∈ circleAdj hn5 i then w j else false := by
      ext i w j; simp [f, hn5]
    have hd1 : d₁ n = fun i j ↦ decide (j ∈ circleAdj hn5 i) := by
      ext i j; simp [d₁, hn5]
    have hN : N n = circleDepNbhd hn5 := by ext k; simp [N, hn5]
    have hYf : Yfull n = fun i w ↦ Y₁ n i *
        ((∑ j : circleAdj hn5 i, if f n i w j.1 then (1 : ℝ) else 0) / 3) := by
      ext i w; simp [Yfull, hn5]
    have hstep := circleNetwork_witness_step hn
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [hYf, hf]; exact hstep.1
    · rw [hYf, hf, hd1]; exact hstep.2.1
    · rw [hf, hd1, hN]; exact hstep.2.2.1
    · rw [hf, hd1]; exact hstep.2.2.2.1
    · rw [hYf, hf, hd1]; exact hstep.2.2.2.2
  refine ⟨fun n ↦ Fin n → Bool, fun _ ↦ inferInstance, P, fun _ ↦ inferInstance,
    fun n _ ↦ Fin n → Bool, fun _ _ ↦ inferInstance,
    W, f, d₁, d₀, N, Yfull, Y₁, Y₀, a₁, a₀,
    1 / 8, 10, 0, 0, 1, 5 / 32, 1, 1,
    le_rfl, le_rfl, by norm_num, by norm_num, by norm_num, zero_lt_one,
    fun _ i ↦ measurable_bernoulliCoord i,
    (eventually_ge_atTop 12).mono fun n hn ↦ (hwit n hn).1,
    (eventually_ge_atTop 12).mono fun n hn ↦ (hwit n hn).2.1,
    (eventually_ge_atTop 12).mono fun n hn ↦ (hwit n hn).2.2.1,
    (eventually_ge_atTop 12).mono fun n hn ↦ (hwit n hn).2.2.2.1,
    Eventually.of_forall fun n i ↦
      ⟨by dsimp only [Y₁]; split_ifs <;> norm_num, by dsimp only [Y₀]; norm_num⟩,
    (eventually_ge_atTop 12).mono fun n hn ↦ (hwit n hn).2.2.2.2⟩

end Papers.arxiv_2608_15333
