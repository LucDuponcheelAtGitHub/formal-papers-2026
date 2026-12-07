module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pravesh K. Kothari, Andrew D. Lin, "An
   Approximate Cauchy-Schwarz Inequality and Improved Bounds for Sherali-Adams Refutation of
   Semirandom CSPs", arXiv:2608.18048v1, https://arxiv.org/abs/2608.18048. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_18048.SemirandomPruning
public import Papers.arxiv_2608_18048.TraceMethod

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Existence of Semirandom Kikuchi Spectral Certificates (Lemma 4.8)

This module formalizes Lemma 4.8 of `arXiv:2608.18048v1` under
standard Lean axioms, building on `SemirandomPruning` and the 3-class Kikuchi trace method
`expected_trace_bound_pair` in `TraceMethod`.

## Main declarations

- `exists_semirandom_spectral_certificate_whp`: Lemma 4.8.

## Source correspondence

- `main.tex` (`arXiv:2608.18048v1`), Section 4 & Section 4.3,
  Lemma 4.8 (lines 549–556, 649–671).
-/

public section
noncomputable section

namespace Papers.arxiv_2608_18048

open Finset MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped BigOperators ENNReal NNReal Matrix.Norms.L2Operator

private lemma half_le_log_two_skc : (1 / 2 : ℝ) ≤ Real.log 2 := by
  have h1 : (Real.exp (1 / 2) : ℝ) ≤ 2 := by
    have hsq : Real.exp (1 / 2) ^ 2 = Real.exp 1 := by
      rw [← Real.exp_nat_mul]; norm_num
    have hlt : Real.exp 1 ≤ 4 := by linarith [Real.exp_one_lt_d9]
    nlinarith [Real.exp_pos (1 / 2)]
  have h2 := Real.log_le_log (Real.exp_pos _) h1
  rwa [Real.log_exp] at h2

private lemma two_pow_neg_two_mul_ceil_le_skc {n k : ℕ} (hn2 : 2 ≤ n) (hk1 : 1 ≤ k) :
    ((1 / 2 : ℝ) ^ (2 * ⌈(k : ℝ) * Real.log (n : ℝ)⌉₊)) ≤ (n : ℝ) ^ (-((4 / 3 : ℝ) * (k : ℝ))) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn2)
  have hlog2 : (2 / 3 : ℝ) ≤ Real.log 2 := by
    have h1 : Real.exp (2 / 3) ≤ 2 := by
      have h3 : Real.exp (2 / 3) ^ 3 = Real.exp 2 := by rw [← Real.exp_nat_mul]; norm_num
      have hlt : Real.exp 1 < 2.72 := by linarith [Real.exp_one_lt_d9]
      have h2 : Real.exp 2 < 8 := by
        rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
        nlinarith [Real.exp_pos 1]
      nlinarith [Real.exp_pos (2 / 3), sq_nonneg (Real.exp (2 / 3) - 2)]
    have h2 := Real.log_le_log (Real.exp_pos _) h1
    rwa [Real.log_exp] at h2
  have hceil : (k : ℝ) * Real.log (n : ℝ) ≤ (⌈(k : ℝ) * Real.log (n : ℝ)⌉₊ : ℝ) := Nat.le_ceil _
  have hexp_eq : ((1 / 2 : ℝ) ^ (2 * ⌈(k : ℝ) * Real.log (n : ℝ)⌉₊)) =
      Real.exp (-(2 * (⌈(k : ℝ) * Real.log (n : ℝ)⌉₊ : ℝ) * Real.log 2)) := by
    rw [show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num, inv_pow, ← Real.exp_log (pow_pos (by norm_num) _),
      ← Real.exp_neg, Real.log_pow, Nat.cast_mul, Nat.cast_ofNat]
  rw [hexp_eq, Real.rpow_def_of_pos hn_pos]
  refine Real.exp_le_exp.mpr ?_
  have hmul : (4 / 3 : ℝ) * (k : ℝ) * Real.log (n : ℝ) ≤
      2 * (⌈(k : ℝ) * Real.log (n : ℝ)⌉₊ : ℝ) * Real.log 2 := by
    have h1 : ((k : ℝ) * Real.log (n : ℝ)) * (2 / 3 : ℝ) ≤
        (⌈(k : ℝ) * Real.log (n : ℝ)⌉₊ : ℝ) * Real.log 2 :=
      mul_le_mul hceil hlog2 (by positivity) (by positivity)
    linarith
  linarith

/-- Trace-method norm tail for the normalized pruned Kikuchi matrix `Γ` in Lemma 4.8. -/
private lemma semirandom_kikuchi_norm_tail {Ω : Type*} [MeasurableSpace Ω]
    {P_meas : Measure Ω} {n k : ℕ} [NeZero k] (hk : Odd k) (hk3 : 3 ≤ k) (hn2 : 2 ≤ n)
    {H : Finset (Fin k → Fin n)} (P : RegularPartition H) {b : Ω → (Fin k → Fin n) → ℝ}
    (hSR : IsSemirandomKXOR P_meas H b) {δ : ℝ} (hδ0 : 0 < δ)
    (hH_ne : H.Nonempty)
    (hdeg1 : ∀ (S : Fin ((k - 1) / 2) → Fin n) (i : Fin n),
      ((H.filter fun U ↦ (∃ T, U = joinOddTuple S T i) ∨ (∃ T, U = joinOddTuple T S i)).card : ℝ) ≤
        (n : ℝ) ^ (δ / 2))
    (hdeg2 : ∀ (S₁ T₁ : Fin ((k - 1) / 2) → Fin n),
      ((H.filter fun U ↦ ∃ i : Fin n, U = joinOddTuple S₁ T₁ i).card : ℝ) ≤
        (n : ℝ) ^ (δ / 2))
    (hlog : 8192 * (k : ℝ) ^ 4 * (Real.log (n : ℝ)) ^ 3 ≤ (n : ℝ) ^ (δ / 18))
    (keep : Finset (PairIdx n k))
    (hsupp_ge : ∀ u ∈ keep, 3 * (n : ℝ) ^ δ ≤ (partKikuchiSupportDeg H P keep u : ℝ)) :
    P_meas.real {ω | (1 / 3 : ℝ) * (n : ℝ) ^ (-δ / 8) ≤
      ‖Matrix.diagonal (fun u ↦ if u ∈ keep then
          (Real.sqrt (partKikuchiSupportDeg H P keep u : ℝ))⁻¹ else 0) *
        zeroPadSubmatrix keep (partKikuchiMatrix H P (b ω)) *
        Matrix.diagonal (fun u ↦ if u ∈ keep then
          (Real.sqrt (partKikuchiSupportDeg H P keep u : ℝ))⁻¹ else 0)‖} ≤
      1 / (n : ℝ) := by
  classical
  obtain ⟨hProb, hIndep_b, hLaw_b⟩ := (isSemirandomKXOR_def P_meas H b).mp hSR
  have : IsProbabilityMeasure P_meas := hProb
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn2)
  have hlog_ge_half : (1 / 2 : ℝ) ≤ Real.log (n : ℝ) :=
    half_le_log_two_skc.trans (Real.log_le_log (by norm_num) (by exact_mod_cast hn2))
  obtain ⟨U_def, hU_def⟩ := hH_ne
  let e_def : ↥H := ⟨U_def, hU_def⟩
  let A1 := partKikuchiMatrix H P (allOnesSigns H)
  let M_diag : PairIdx n k → ℝ := fun u ↦ (partKikuchiSupportDeg H P keep u : ℝ)
  let s_diag : PairIdx n k → ℝ := fun u ↦ if u ∈ keep then (Real.sqrt (M_diag u))⁻¹ else 0
  let Γ : Ω → Matrix (PairIdx n k) (PairIdx n k) ℝ := fun ω ↦
    Matrix.diagonal s_diag * zeroPadSubmatrix keep (partKikuchiMatrix H P (b ω)) *
      Matrix.diagonal s_diag
  let r : ℕ := ⌈(k : ℝ) * Real.log (n : ℝ)⌉₊
  let ℓ : ℕ := 2 * r
  have hr_ge1 : 1 ≤ r := Nat.ceil_pos.mpr (by positivity)
  have hℓ_pos : 0 < ℓ := by omega
  let StepA := PairIdx n k × Fin n × Bool
  let next : PairIdx n k → StepA → PairIdx n k := fun _ a ↦ a.1
  let active : PairIdx n k → StepA → Prop := fun u a ↦
    u ∈ keep ∧ a.1 ∈ keep ∧ ¬ (u.1 = u.2 ∧ a.1.1 = a.1.2) ∧
      ∃ j : Fin (P.numParts a.2.1),
        (if a.2.2 then
          joinOddTuple a.1.1 u.1 a.2.1 ∈ P.part a.2.1 j ∧
            joinOddTuple a.1.2 u.2 a.2.1 ∈ P.part a.2.1 j
        else
          joinOddTuple u.1 a.1.1 a.2.1 ∈ P.part a.2.1 j ∧
            joinOddTuple u.2 a.1.2 a.2.1 ∈ P.part a.2.1 j)
  let w : PairIdx n k → StepA → ℝ := fun u a ↦ if active u a then (M_diag u)⁻¹ else 0
  let c₁ : PairIdx n k → StepA → ↥H := fun u a ↦
    if h : active u a then
      let j := Classical.choose h.2.2.2
      have hj : if a.2.2 then
          joinOddTuple a.1.1 u.1 a.2.1 ∈ P.part a.2.1 j ∧
            joinOddTuple a.1.2 u.2 a.2.1 ∈ P.part a.2.1 j
        else
          joinOddTuple u.1 a.1.1 a.2.1 ∈ P.part a.2.1 j ∧
            joinOddTuple u.2 a.1.2 a.2.1 ∈ P.part a.2.1 j :=
        Classical.choose_spec h.2.2.2
      if hdir : a.2.2 then ⟨joinOddTuple a.1.1 u.1 a.2.1,
        P.part_subset a.2.1 j (by simp only [hdir] at hj; exact hj.1)⟩
      else ⟨joinOddTuple u.1 a.1.1 a.2.1,
        P.part_subset a.2.1 j (by simp only [hdir] at hj; exact hj.1)⟩
    else e_def
  let c₂ : PairIdx n k → StepA → ↥H := fun u a ↦
    if h : active u a then
      let j := Classical.choose h.2.2.2
      have hj : if a.2.2 then
          joinOddTuple a.1.1 u.1 a.2.1 ∈ P.part a.2.1 j ∧
            joinOddTuple a.1.2 u.2 a.2.1 ∈ P.part a.2.1 j
        else
          joinOddTuple u.1 a.1.1 a.2.1 ∈ P.part a.2.1 j ∧
            joinOddTuple u.2 a.1.2 a.2.1 ∈ P.part a.2.1 j :=
        Classical.choose_spec h.2.2.2
      if hdir : a.2.2 then ⟨joinOddTuple a.1.2 u.2 a.2.1,
        P.part_subset a.2.1 j (by simp only [hdir] at hj; exact hj.2)⟩
      else ⟨joinOddTuple u.2 a.1.2 a.2.1,
        P.part_subset a.2.1 j (by simp only [hdir] at hj; exact hj.2)⟩
    else e_def
  have hmat_eq : ∀ ω : Ω,
      Matrix.diagonal (fun u ↦ s_diag u ^ 2) *
          zeroPadSubmatrix keep (partKikuchiMatrix H P (b ω)) =
        pairStepMatrix next w c₁ c₂ (fun (U : ↥H) ω' ↦ b ω' U.1) ω := fun ω ↦ by
    ext u v
    simp only [Matrix.diagonal_mul, pairStepMatrix_apply, zeroPadSubmatrix_apply,
      partKikuchiMatrix_apply]
    by_cases huk : u ∈ keep
    · by_cases hvk : v ∈ keep
      · have hs2 : s_diag u ^ 2 = (M_diag u)⁻¹ := by
          simp only [s_diag, huk, ↓reduceIte, inv_pow]
          rw [Real.sq_sqrt (Nat.cast_nonneg _)]
        rw [hs2]; simp only [huk, hvk, and_self, ↓reduceIte]
        by_cases hdiag : u.1 = u.2 ∧ v.1 = v.2
        · simp only [hdiag, and_self, ↓reduceIte, mul_zero]
          symm
          refine Finset.sum_eq_zero fun a ha ↦ ?_
          have hav : a.1 = v := (Finset.mem_filter.mp ha).2
          have hna : ¬ active u a := fun hact ↦ hact.2.2.1 (hav ▸ hdiag)
          simp [w, hna]
        · simp only [hdiag, ↓reduceIte]
          have hsum_v :
              (∑ a : StepA with a.1 = v, w u a * (b ω (c₁ u a).1 * b ω (c₂ u a).1)) =
              ∑ i : Fin n,
                (w u (v, i, false) * (b ω (c₁ u (v, i, false)).1 * b ω (c₂ u (v, i, false)).1) +
                 w u (v, i, true) * (b ω (c₁ u (v, i, true)).1 * b ω (c₂ u (v, i, true)).1)) := by
            rw [show (Finset.univ.filter fun a : StepA ↦ a.1 = v) =
                (Finset.univ : Finset (Fin n × Bool)).image (fun p ↦ (v, p)) from by
              ext ⟨v', i, dir⟩
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
              constructor
              · rintro rfl; exact ⟨(i, dir), rfl⟩
              · rintro ⟨⟨i', dir'⟩, h⟩; exact (Prod.mk.inj h).1.symm,
              Finset.sum_image (fun p₁ _ p₂ _ h ↦ (Prod.mk.inj h).2)]
            rw [Fintype.sum_prod_type]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Fintype.sum_bool, add_comm]
          rw [hsum_v, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.mul_sum]
          simp_rw [mul_add]
          rw [Finset.sum_add_distrib]
          congr 1
          · by_cases hex : ∃ j : Fin (P.numParts i),
                joinOddTuple u.1 v.1 i ∈ P.part i j ∧ joinOddTuple u.2 v.2 i ∈ P.part i j
            · have hact : active u (v, i, false) := ⟨huk, hvk, hdiag, hex⟩
              obtain ⟨j₀, hj₀⟩ := hex
              rw [Finset.sum_eq_single j₀]
              · simp only [w, c₁, c₂, hact, Bool.false_eq_true, ↓reduceDIte, ↓reduceIte,
                  zeroExtendSigns_def, hj₀.1, hj₀.2]
              · intro j _ hne
                have hnot : joinOddTuple u.1 v.1 i ∉ P.part i j :=
                  Finset.disjoint_left.mp (P.pairwiseDisjoint i (Set.mem_univ j₀) (Set.mem_univ j)
                    (Ne.symm hne)) hj₀.1
                simp [zeroExtendSigns_def, hnot]
              · intro hm; exact absurd (Finset.mem_univ j₀) hm
            · have hna : ¬ active u (v, i, false) := fun h ↦ hex h.2.2.2
              rw [Finset.sum_eq_zero fun j _ ↦ by
                by_cases h1 : joinOddTuple u.1 v.1 i ∈ P.part i j
                · have h2 : joinOddTuple u.2 v.2 i ∉ P.part i j := fun h2 ↦ hex ⟨j, h1, h2⟩
                  simp [h1, h2]
                · simp [zeroExtendSigns_def, h1]]
              simp [w, hna]
          · by_cases hex : ∃ j : Fin (P.numParts i),
                joinOddTuple v.1 u.1 i ∈ P.part i j ∧ joinOddTuple v.2 u.2 i ∈ P.part i j
            · have hact : active u (v, i, true) := ⟨huk, hvk, hdiag, hex⟩
              obtain ⟨j₀, hj₀⟩ := hex
              rw [Finset.sum_eq_single j₀]
              · simp only [w, c₁, c₂, hact, ↓reduceDIte, ↓reduceIte, zeroExtendSigns_def,
                  hj₀.1, hj₀.2]
              · intro j _ hne
                have hnot : joinOddTuple v.1 u.1 i ∉ P.part i j :=
                  Finset.disjoint_left.mp (P.pairwiseDisjoint i (Set.mem_univ j₀) (Set.mem_univ j)
                    (Ne.symm hne)) hj₀.1
                simp [zeroExtendSigns_def, hnot]
              · intro hm; exact absurd (Finset.mem_univ j₀) hm
            · have hna : ¬ active u (v, i, true) := fun h ↦ hex h.2.2.2
              rw [Finset.sum_eq_zero fun j _ ↦ by
                by_cases h1 : joinOddTuple v.1 u.1 i ∈ P.part i j
                · have h2 : joinOddTuple v.2 u.2 i ∉ P.part i j := fun h2 ↦ hex ⟨j, h1, h2⟩
                  simp [h1, h2]
                · simp [zeroExtendSigns_def, h1]]
              simp [w, hna]
      · simp only [hvk, and_false, ↓reduceIte, mul_zero]
        symm
        refine Finset.sum_eq_zero fun a ha ↦ ?_
        have hna : ¬ active u a := fun hact ↦ hvk ((Finset.mem_filter.mp ha).2 ▸ hact.2.1)
        simp [w, hna]
    · simp only [s_diag, huk, ↓reduceIte, zero_pow two_ne_zero, zero_mul]
      symm
      refine Finset.sum_eq_zero fun a _ ↦ ?_
      have hna : ¬ active u a := fun hact ↦ huk hact.1
      simp [w, hna]
  have hne_c : ∀ u a, w u a ≠ 0 → c₁ u a ≠ c₂ u a := by
    intro u a hwa heq
    have hact : active u a := by by_contra h; exact hwa (by simp [w, h])
    have hval : (c₁ u a).1 = (c₂ u a).1 := congrArg Subtype.val heq
    simp only [c₁, c₂, hact, ↓reduceDIte] at hval
    split_ifs at hval with hdir
    · have h := congrArg (joinOddTupleEquiv hk).symm hval
      simp only [← joinOddTupleEquiv_apply hk, Equiv.symm_apply_apply, Prod.mk.injEq] at h
      exact hact.2.2.1 ⟨h.2.1, h.1⟩
    · have h := congrArg (joinOddTupleEquiv hk).symm hval
      simp only [← joinOddTupleEquiv_apply hk, Equiv.symm_apply_apply, Prod.mk.injEq] at h
      exact hact.2.2.1 ⟨h.1, h.2.1⟩
  have hB₂ : ∀ u : PairIdx n k, (∑ a : StepA, w u a) ≤ 2 * (n : ℝ) ^ (δ / 2) := by
    intro u
    by_cases huk : u ∈ keep
    · have hM_pos : 0 < M_diag u := lt_of_lt_of_le (by positivity) (hsupp_ge u huk)
      have hsum_w_eq : (∑ a : StepA, w u a) =
          (M_diag u)⁻¹ * rowL1Norm (zeroPadSubmatrix keep A1) u := by
        rw [rowL1Norm_def, Finset.mul_sum, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun v _ ↦ ?_
        rw [zeroPadSubmatrix_apply]
        by_cases hvk : v ∈ keep
        · simp only [huk, hvk, and_self, ↓reduceIte]
          rw [abs_of_nonneg (partKikuchiMatrix_allOnes_nonneg H P u v),
            partKikuchiMatrix_allOnes_eq, partKikuchiMatrix_apply, Fintype.sum_prod_type]
          by_cases hdiag : u.1 = u.2 ∧ v.1 = v.2
          · simp only [hdiag, and_self, ↓reduceIte, mul_zero]
            refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun dir _ ↦ ?_
            have hna : ¬ active u (v, i, dir) := fun h ↦ h.2.2.1 hdiag
            simp [w, hna]
          · simp only [hdiag, ↓reduceIte]
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Fintype.sum_bool, Finset.mul_sum]
            simp_rw [mul_add]
            rw [Finset.sum_add_distrib, add_comm (∑ j : Fin (P.numParts i), _)]
            congr 1
            · by_cases hex : ∃ j : Fin (P.numParts i),
                  joinOddTuple v.1 u.1 i ∈ P.part i j ∧ joinOddTuple v.2 u.2 i ∈ P.part i j
              · have hact : active u (v, i, true) := ⟨huk, hvk, hdiag, hex⟩
                obtain ⟨j₀, hj₀⟩ := hex
                rw [Finset.sum_eq_single j₀]
                · simp [w, hact, hj₀.1, hj₀.2]
                · intro j _ hne
                  have hnot : joinOddTuple v.1 u.1 i ∉ P.part i j :=
                    Finset.disjoint_left.mp (P.pairwiseDisjoint i (Set.mem_univ j₀) (Set.mem_univ j)
                      (Ne.symm hne)) hj₀.1
                  simp [zeroExtendSigns_def, hnot]
                · intro hm; exact absurd (Finset.mem_univ j₀) hm
              · have hna : ¬ active u (v, i, true) := fun h ↦ hex h.2.2.2
                rw [Finset.sum_eq_zero fun j _ ↦ by
                  by_cases h1 : joinOddTuple v.1 u.1 i ∈ P.part i j
                  · simp [h1, show joinOddTuple v.2 u.2 i ∉ P.part i j from
                      fun h2 ↦ hex ⟨j, h1, h2⟩]
                  · simp [zeroExtendSigns_def, h1]]
                simp [w, hna]
            · by_cases hex : ∃ j : Fin (P.numParts i),
                  joinOddTuple u.1 v.1 i ∈ P.part i j ∧ joinOddTuple u.2 v.2 i ∈ P.part i j
              · have hact : active u (v, i, false) := ⟨huk, hvk, hdiag, hex⟩
                obtain ⟨j₀, hj₀⟩ := hex
                rw [Finset.sum_eq_single j₀]
                · simp [w, hact, hj₀.1, hj₀.2]
                · intro j _ hne
                  have hnot : joinOddTuple u.1 v.1 i ∉ P.part i j :=
                    Finset.disjoint_left.mp (P.pairwiseDisjoint i (Set.mem_univ j₀) (Set.mem_univ j)
                      (Ne.symm hne)) hj₀.1
                  simp [zeroExtendSigns_def, hnot]
                · intro hm; exact absurd (Finset.mem_univ j₀) hm
              · have hna : ¬ active u (v, i, false) := fun h ↦ hex h.2.2.2
                rw [Finset.sum_eq_zero fun j _ ↦ by
                  by_cases h1 : joinOddTuple u.1 v.1 i ∈ P.part i j
                  · simp [h1, show joinOddTuple u.2 v.2 i ∉ P.part i j from
                      fun h2 ↦ hex ⟨j, h1, h2⟩]
                  · simp [zeroExtendSigns_def, h1]]
                simp [w, hna]
        · simp only [hvk, and_false, ↓reduceIte, abs_zero, mul_zero]
          rw [Fintype.sum_prod_type]
          refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun dir _ ↦ ?_
          have hna : ¬ active u (v, i, dir) := fun h ↦ hvk h.2.1
          simp [w, hna]
      have hrow_le : rowL1Norm (zeroPadSubmatrix keep A1) u ≤ 2 * (n : ℝ) ^ (δ / 2) * M_diag u := by
        rw [rowL1Norm_def]
        calc (∑ v : PairIdx n k, |zeroPadSubmatrix keep A1 u v|)
            = ∑ v ∈ keep.filter (fun v ↦ zeroPadSubmatrix keep A1 u v ≠ 0),
                |zeroPadSubmatrix keep A1 u v| := by
              symm; refine Finset.sum_subset (Finset.subset_univ _) fun v _ hv ↦ ?_
              by_cases hvk : v ∈ keep
              · have h0 : zeroPadSubmatrix keep A1 u v = 0 := by
                  by_contra hne; exact hv (Finset.mem_filter.mpr ⟨hvk, hne⟩)
                rw [h0, abs_zero]
              · simp [zeroPadSubmatrix_apply, hvk]
          _ ≤ ∑ _v ∈ keep.filter (fun v ↦ zeroPadSubmatrix keep A1 u v ≠ 0),
                (2 * (n : ℝ) ^ (δ / 2)) :=
              Finset.sum_le_sum fun v _ ↦ by
                rw [zeroPadSubmatrix_apply]; split_ifs
                · rw [abs_of_nonneg (partKikuchiMatrix_allOnes_nonneg H P u v)]
                  exact partKikuchi_allOnes_entry_le hk P hdeg2 u v
                · rw [abs_zero]; positivity
          _ = 2 * (n : ℝ) ^ (δ / 2) * M_diag u := by
              dsimp only [M_diag, A1]
              rw [partKikuchiSupportDeg_eq, Finset.sum_const, nsmul_eq_mul, mul_comm]
      rw [hsum_w_eq]
      calc (M_diag u)⁻¹ * rowL1Norm (zeroPadSubmatrix keep A1) u
          ≤ (M_diag u)⁻¹ * (2 * (n : ℝ) ^ (δ / 2) * M_diag u) :=
            mul_le_mul_of_nonneg_left hrow_le (by positivity)
        _ = 2 * (n : ℝ) ^ (δ / 2) := by field_simp [hM_pos.ne']
    · rw [Finset.sum_eq_zero fun a _ ↦ by simp [w, active, huk]]
      positivity
  have hB₁ : ∀ (u : PairIdx n k) (e₀ : ↥H),
      (∑ a : StepA with c₁ u a = e₀ ∨ c₂ u a = e₀, w u a) ≤ 4 * (n : ℝ) ^ (-δ / 2) := by
    intro u e₀
    by_cases huk : u ∈ keep
    · have hM_inv : (M_diag u)⁻¹ ≤ (n : ℝ) ^ (-δ) := by
        have h1 : (n : ℝ) ^ δ ≤ M_diag u := by
          linarith [hsupp_ge u huk, show (0 : ℝ) ≤ (n : ℝ) ^ δ by positivity]
        calc (M_diag u)⁻¹ ≤ ((n : ℝ) ^ δ)⁻¹ := inv_anti₀ (by positivity) h1
          _ = (n : ℝ) ^ (-δ) := (Real.rpow_neg hn_pos.le δ).symm
      rcases hpat : (joinOddTupleEquiv hk).symm e₀.1 with ⟨A, B, i₀⟩
      have he0_eq : e₀.1 = joinOddTuple A B i₀ := by
        rw [← joinOddTupleEquiv_apply hk, ← hpat, Equiv.apply_symm_apply]
      have hinj : ∀ S₁ T₁ i, e₀.1 = joinOddTuple S₁ T₁ i → A = S₁ ∧ B = T₁ ∧ i₀ = i :=
        fun S₁ T₁ i heq ↦ by
          rw [he0_eq] at heq
          have h := congrArg (joinOddTupleEquiv hk).symm heq
          simp only [← joinOddTupleEquiv_apply hk, Equiv.symm_apply_apply, Prod.mk.injEq] at h
          exact ⟨h.1, h.2.1, h.2.2⟩
      let s₁ := (Finset.univ.filter fun T₂ ↦ joinOddTuple u.2 T₂ i₀ ∈ H).image fun T₂ ↦ ((B, T₂),
        i₀, false)
      let s₂ := (Finset.univ.filter fun T₁ ↦ joinOddTuple u.1 T₁ i₀ ∈ H).image fun T₁ ↦ ((T₁, B),
        i₀, false)
      let s₃ := (Finset.univ.filter fun T₂ ↦ joinOddTuple T₂ u.2 i₀ ∈ H).image fun T₂ ↦ ((A, T₂),
        i₀, true)
      let s₄ := (Finset.univ.filter fun T₁ ↦ joinOddTuple T₁ u.1 i₀ ∈ H).image fun T₁ ↦ ((T₁, A),
        i₀, true)
      have hsub : (Finset.univ.filter fun a : StepA ↦ (c₁ u a = e₀ ∨ c₂ u a = e₀) ∧ active u a) ⊆
          s₁ ∪ s₂ ∪ s₃ ∪ s₄ := by
        intro ⟨⟨T₁, T₂⟩, i, dir⟩ ha
        obtain ⟨hor, hact⟩ := (Finset.mem_filter.mp ha).2
        have hval : (c₁ u (⟨T₁, T₂⟩, i, dir)).1 = e₀.1 ∨ (c₂ u (⟨T₁, T₂⟩, i, dir)).1 = e₀.1 := by
          rcases hor with h | h <;>
            [exact Or.inl (congrArg Subtype.val h); exact Or.inr (congrArg Subtype.val h)]
        have hj := Classical.choose_spec hact.2.2.2
        cases dir
        · simp only [c₁, c₂, hact, ↓reduceDIte, Bool.false_eq_true] at hval
          rcases hval with h1 | h2
          · obtain ⟨_, rfl, rfl⟩ := hinj u.1 T₁ i h1.symm
            exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
              (Finset.mem_image.mpr ⟨T₂, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                P.part_subset i₀ _ hj.2⟩, rfl⟩)))
          · obtain ⟨_, rfl, rfl⟩ := hinj u.2 T₂ i h2.symm
            exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
              (Finset.mem_image.mpr ⟨T₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                P.part_subset i₀ _ hj.1⟩, rfl⟩)))
        · simp only [c₁, c₂, hact, ↓reduceDIte] at hval
          rcases hval with h1 | h2
          · obtain ⟨rfl, _, rfl⟩ := hinj T₁ u.1 i h1.symm
            exact Finset.mem_union_left _ (Finset.mem_union_right _
              (Finset.mem_image.mpr ⟨T₂, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                P.part_subset i₀ _ hj.2⟩, rfl⟩))
          · obtain ⟨rfl, _, rfl⟩ := hinj T₂ u.2 i h2.symm
            exact Finset.mem_union_right _
              (Finset.mem_image.mpr ⟨T₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                P.part_subset i₀ _ hj.1⟩, rfl⟩)
      have hdeg_f : ∀ S, ((Finset.univ.filter fun T' ↦ joinOddTuple S T' i₀ ∈ H).card : ℝ) ≤
          (n : ℝ) ^ (δ / 2) := fun S ↦ by
        have hle : (Finset.univ.filter fun T' ↦ joinOddTuple S T' i₀ ∈ H).card ≤
            (H.filter fun U ↦ (∃ T', U = joinOddTuple S T' i₀) ∨
              (∃ T', U = joinOddTuple T' S i₀)).card := by
          refine Finset.card_le_card_of_injOn (fun T' ↦ joinOddTuple S T' i₀)
            (fun T' hT' ↦ Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hT').2, Or.inl ⟨T', rfl⟩⟩)
            (fun T₁ _ T₂ _ heq ↦ by
              have h := congrArg (joinOddTupleEquiv hk).symm heq
              simp only [← joinOddTupleEquiv_apply hk, Equiv.symm_apply_apply, Prod.mk.injEq] at h
              exact h.2.1)
        exact (Nat.cast_le.mpr hle).trans (hdeg1 S i₀)
      have hdeg_r : ∀ S, ((Finset.univ.filter fun T' ↦ joinOddTuple T' S i₀ ∈ H).card : ℝ) ≤
          (n : ℝ) ^ (δ / 2) := fun S ↦ by
        have hle : (Finset.univ.filter fun T' ↦ joinOddTuple T' S i₀ ∈ H).card ≤
            (H.filter fun U ↦ (∃ T', U = joinOddTuple S T' i₀) ∨
              (∃ T', U = joinOddTuple T' S i₀)).card := by
          refine Finset.card_le_card_of_injOn (fun T' ↦ joinOddTuple T' S i₀)
            (fun T' hT' ↦ Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hT').2, Or.inr ⟨T', rfl⟩⟩)
            (fun T₁ _ T₂ _ heq ↦ by
              have h := congrArg (joinOddTupleEquiv hk).symm heq
              simp only [← joinOddTupleEquiv_apply hk, Equiv.symm_apply_apply, Prod.mk.injEq] at h
              exact h.1)
        exact (Nat.cast_le.mpr hle).trans (hdeg1 S i₀)
      have hcard4 : ((s₁ ∪ s₂ ∪ s₃ ∪ s₄).card : ℝ) ≤ 4 * (n : ℝ) ^ (δ / 2) := by
        have hnat : (s₁ ∪ s₂ ∪ s₃ ∪ s₄).card ≤ s₁.card + s₂.card + s₃.card + s₄.card :=
          (Finset.card_union_le _ _).trans (Nat.add_le_add_right
            ((Finset.card_union_le _ _).trans
              (Nat.add_le_add_right (Finset.card_union_le _ _) _)) _)
        have hcast : ((s₁ ∪ s₂ ∪ s₃ ∪ s₄).card : ℝ) ≤
            (s₁.card : ℝ) + (s₂.card : ℝ) + (s₃.card : ℝ) + (s₄.card : ℝ) := by exact_mod_cast hnat
        have h1 : (s₁.card : ℝ) ≤ (n : ℝ) ^ (δ / 2) :=
          (Nat.cast_le.mpr Finset.card_image_le).trans (hdeg_f u.2)
        have h2 : (s₂.card : ℝ) ≤ (n : ℝ) ^ (δ / 2) :=
          (Nat.cast_le.mpr Finset.card_image_le).trans (hdeg_f u.1)
        have h3 : (s₃.card : ℝ) ≤ (n : ℝ) ^ (δ / 2) :=
          (Nat.cast_le.mpr Finset.card_image_le).trans (hdeg_r u.2)
        have h4 : (s₄.card : ℝ) ≤ (n : ℝ) ^ (δ / 2) :=
          (Nat.cast_le.mpr Finset.card_image_le).trans (hdeg_r u.1)
        linarith
      calc (∑ a : StepA with c₁ u a = e₀ ∨ c₂ u a = e₀, w u a)
          = ∑ a : StepA with (c₁ u a = e₀ ∨ c₂ u a = e₀) ∧ active u a, (M_diag u)⁻¹ := by
            rw [show (∑ a : StepA with c₁ u a = e₀ ∨ c₂ u a = e₀, w u a) =
                ∑ a : StepA with (c₁ u a = e₀ ∨ c₂ u a = e₀) ∧ active u a, w u a by
              symm; refine Finset.sum_subset (fun a ha ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                (Finset.mem_filter.mp ha).2.1⟩) fun a ha hnot ↦ ?_
              have hna : ¬ active u a := fun hact ↦ hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                (Finset.mem_filter.mp ha).2, hact⟩)
              simp [w, hna]]
            exact Finset.sum_congr rfl fun a ha ↦ by simp [w, (Finset.mem_filter.mp ha).2.2]
        _ ≤ ∑ _a ∈ s₁ ∪ s₂ ∪ s₃ ∪ s₄, (M_diag u)⁻¹ :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
        _ = ((s₁ ∪ s₂ ∪ s₃ ∪ s₄).card : ℝ) * (M_diag u)⁻¹ := by
          simp [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (4 * (n : ℝ) ^ (δ / 2)) * (n : ℝ) ^ (-δ) :=
            mul_le_mul hcard4 hM_inv (by positivity) (by positivity)
        _ = 4 * (n : ℝ) ^ (-δ / 2) := by
            rw [mul_assoc, ← Real.rpow_add hn_pos]; congr 2; ring
    · rw [Finset.sum_eq_zero fun a _ ↦ by simp [w, active, huk]]; positivity
  have hB₀ : ∀ (u : PairIdx n k) (e₁ e₂ : ↥H),
      (∑ a : StepA with c₁ u a = e₁ ∧ c₂ u a = e₂, w u a) ≤ 2 * (n : ℝ) ^ (-δ) := by
    intro u e₁ e₂
    by_cases huk : u ∈ keep
    · have hM_inv : (M_diag u)⁻¹ ≤ (n : ℝ) ^ (-δ) := by
        have h1 : (n : ℝ) ^ δ ≤ M_diag u := by
          linarith [hsupp_ge u huk, show (0 : ℝ) ≤ (n : ℝ) ^ δ by positivity]
        calc (M_diag u)⁻¹ ≤ ((n : ℝ) ^ δ)⁻¹ := inv_anti₀ (by positivity) h1
          _ = (n : ℝ) ^ (-δ) := (Real.rpow_neg hn_pos.le δ).symm
      rcases hpat1 : (joinOddTupleEquiv hk).symm e₁.1 with ⟨A₁, B₁, i₁⟩
      rcases hpat2 : (joinOddTupleEquiv hk).symm e₂.1 with ⟨A₂, B₂, i₂⟩
      have he1_eq : e₁.1 = joinOddTuple A₁ B₁ i₁ := by
        rw [← joinOddTupleEquiv_apply hk, ← hpat1, Equiv.apply_symm_apply]
      have he2_eq : e₂.1 = joinOddTuple A₂ B₂ i₂ := by
        rw [← joinOddTupleEquiv_apply hk, ← hpat2, Equiv.apply_symm_apply]
      have hsub : (Finset.univ.filter fun a : StepA ↦ (c₁ u a = e₁ ∧ c₂ u a = e₂) ∧ active u a) ⊆
          {((B₁, B₂), i₁, false), ((A₁, A₂), i₁, true)} := by
        intro ⟨⟨T₁, T₂⟩, i, dir⟩ ha
        obtain ⟨⟨h1, h2⟩, hact⟩ := (Finset.mem_filter.mp ha).2
        have hv1 : (c₁ u (⟨T₁, T₂⟩, i, dir)).1 = e₁.1 := congrArg Subtype.val h1
        have hv2 : (c₂ u (⟨T₁, T₂⟩, i, dir)).1 = e₂.1 := congrArg Subtype.val h2
        cases dir
        · simp only [c₁, c₂, hact, ↓reduceDIte, Bool.false_eq_true] at hv1 hv2
          rw [he1_eq] at hv1; rw [he2_eq] at hv2
          have q1 := congrArg (joinOddTupleEquiv hk).symm hv1
          have q2 := congrArg (joinOddTupleEquiv hk).symm hv2
          simp only [← joinOddTupleEquiv_apply hk, Equiv.symm_apply_apply, Prod.mk.injEq] at q1 q2
          rw [q1.2.1, q2.2.1, q1.2.2]; exact Finset.mem_insert_self _ _
        · simp only [c₁, c₂, hact, ↓reduceDIte] at hv1 hv2
          rw [he1_eq] at hv1; rw [he2_eq] at hv2
          have q1 := congrArg (joinOddTupleEquiv hk).symm hv1
          have q2 := congrArg (joinOddTupleEquiv hk).symm hv2
          simp only [← joinOddTupleEquiv_apply hk, Equiv.symm_apply_apply, Prod.mk.injEq] at q1 q2
          rw [q1.1, q2.1, q1.2.2]
          exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      calc (∑ a : StepA with c₁ u a = e₁ ∧ c₂ u a = e₂, w u a)
          = ∑ a : StepA with (c₁ u a = e₁ ∧ c₂ u a = e₂) ∧ active u a, (M_diag u)⁻¹ := by
            rw [show (∑ a : StepA with c₁ u a = e₁ ∧ c₂ u a = e₂, w u a) =
                ∑ a : StepA with (c₁ u a = e₁ ∧ c₂ u a = e₂) ∧ active u a, w u a by
              symm; refine Finset.sum_subset (fun a ha ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                (Finset.mem_filter.mp ha).2.1⟩) fun a ha hnot ↦ ?_
              have hna : ¬ active u a := fun hact ↦ hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                (Finset.mem_filter.mp ha).2, hact⟩)
              simp [w, hna]]
            exact Finset.sum_congr rfl fun a ha ↦ by simp [w, (Finset.mem_filter.mp ha).2.2]
        _ ≤ ∑ _a ∈ ({((B₁, B₂), i₁, false), ((A₁, A₂), i₁, true)} : Finset StepA), (M_diag u)⁻¹ :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
        _ ≤ (2 : ℝ) * (M_diag u)⁻¹ := by
            simp only [Finset.sum_const, nsmul_eq_mul]
            exact mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_le_two) (by positivity)
        _ ≤ 2 * (n : ℝ) ^ (-δ) := mul_le_mul_of_nonneg_left hM_inv (by norm_num)
    · rw [Finset.sum_eq_zero fun a _ ↦ by simp [w, active, huk]]; positivity
  let C0 : ℝ := 16 * (ℓ : ℝ) * (n : ℝ) ^ (-δ / 4)
  have hℓ_le_4klog : (ℓ : ℝ) ≤ 4 * (k : ℝ) * Real.log (n : ℝ) := by
    have h1 : (r : ℝ) < (k : ℝ) * Real.log (n : ℝ) + 1 := Nat.ceil_lt_add_one (by positivity)
    have h2 : (1 : ℝ) ≤ (k : ℝ) * Real.log (n : ℝ) := by
      have hk1 : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk3
      nlinarith
    have hℓr : (ℓ : ℝ) = 2 * (r : ℝ) := by dsimp only [ℓ]; push_cast; ring
    linarith
  have hℓ_le_nd18 : 288 * (ℓ : ℝ) ≤ (n : ℝ) ^ (δ / 18) := by
    have hk4 : (k : ℝ) ≤ (k : ℝ) ^ 4 := by
      have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
      calc (k : ℝ) = (k : ℝ) ^ 1 := (pow_one _).symm
        _ ≤ (k : ℝ) ^ 4 := pow_le_pow_right₀ hk1 (by norm_num)
    have hlog3 : Real.log (n : ℝ) ≤ 4 * (Real.log (n : ℝ)) ^ 3 := by
      have hsq : (1 / 4 : ℝ) ≤ (Real.log (n : ℝ)) ^ 2 := by
        have := pow_le_pow_left₀ (by norm_num) hlog_ge_half 2; linarith
      nlinarith
    have h1 : 288 * (ℓ : ℝ) ≤ 1152 * (k : ℝ) * Real.log (n : ℝ) := by linarith
    have h2 : 1152 * (k : ℝ) * Real.log (n : ℝ) ≤ 4608 * (k : ℝ) ^ 4 * (Real.log (n : ℝ)) ^ 3 := by
      nlinarith [pow_nonneg (Nat.cast_nonneg (α := ℝ) k) 4]
    linarith
  have hpair_cond : (2 * (n : ℝ) ^ (δ / 2)) * (4 * (ℓ : ℝ) ^ 2 * (2 * (n : ℝ) ^ (-δ))) ≤
    C0 ^ 2 := by
    have hpow : (n : ℝ) ^ (δ / 2) * (n : ℝ) ^ (-δ) = (n : ℝ) ^ (-δ / 2) := by
      rw [← Real.rpow_add hn_pos]; congr 1; ring
    have hC2 : C0 ^ 2 = 256 * (ℓ : ℝ) ^ 2 * (n : ℝ) ^ (-δ / 2) := by
      dsimp only [C0]
      rw [mul_pow, mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ (-δ / 4)) 2, ← Real.rpow_mul hn_pos.le]
      have hrew : (-δ / 4) * (2 : ℕ) = -δ / 2 := by push_cast; ring
      rw [hrew]; ring
    rw [hC2]
    have hLHS : (2 * (n : ℝ) ^ (δ / 2)) * (4 * (ℓ : ℝ) ^ 2 * (2 * (n : ℝ) ^ (-δ))) =
        16 * (ℓ : ℝ) ^ 2 * (n : ℝ) ^ (-δ / 2) := by
      rw [← hpow]; ring
    rw [hLHS]; nlinarith [sq_nonneg (ℓ : ℝ), Real.rpow_nonneg hn_pos.le (-δ / 2)]
  have hmid_cond : 2 * (ℓ : ℝ) * (4 * (n : ℝ) ^ (-δ / 2)) ≤ C0 := by
    have hle : (n : ℝ) ^ (-δ / 2) ≤ (n : ℝ) ^ (-δ / 4) :=
      Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ n)) (by linarith)
    dsimp only [C0]
    have h1 := mul_le_mul_of_nonneg_left hle (show (0 : ℝ) ≤ 8 * (ℓ : ℝ) by positivity)
    linarith [h1, show (0 : ℝ) ≤ (ℓ : ℝ) * (n : ℝ) ^ (-δ / 4) by positivity]
  have hzero_cond : 4 * (ℓ : ℝ) ^ 2 * (2 * (n : ℝ) ^ (-δ)) ≤ C0 := by
    have h1 : (ℓ : ℝ) ≤ (n : ℝ) ^ (3 * δ / 4) := by
      have h2 : (n : ℝ) ^ (δ / 18) ≤ (n : ℝ) ^ (3 * δ / 4) :=
        Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ n)) (by linarith)
      linarith
    have hpow : (n : ℝ) ^ (3 * δ / 4) * (n : ℝ) ^ (-δ) = (n : ℝ) ^ (-δ / 4) := by
      rw [← Real.rpow_add hn_pos]; congr 1; ring
    have h2 : (ℓ : ℝ) * (n : ℝ) ^ (-δ) ≤ (n : ℝ) ^ (-δ / 4) := by
      calc (ℓ : ℝ) * (n : ℝ) ^ (-δ) ≤ (n : ℝ) ^ (3 * δ / 4) * (n : ℝ) ^ (-δ) :=
            mul_le_mul_of_nonneg_right h1 (by positivity)
        _ = (n : ℝ) ^ (-δ / 4) := hpow
    dsimp only [C0]
    have h3 := mul_le_mul_of_nonneg_left h2 (show (0 : ℝ) ≤ 8 * (ℓ : ℝ) by positivity)
    linarith [h3, show (0 : ℝ) ≤ (ℓ : ℝ) * (n : ℝ) ^ (-δ / 4) by positivity]
  have htrace_le : ∫ ω, Matrix.trace (Γ ω ^ ℓ) ∂P_meas ≤ (n : ℝ) ^ (k - 1) * (3 * C0) ^ ℓ := by
    have htr_eq : ∀ ω, Matrix.trace (Γ ω ^ ℓ) =
        Matrix.trace (pairStepMatrix next w c₁ c₂ (fun (U : ↥H) ω' ↦ b ω' U.1) ω ^ ℓ) := fun ω ↦ by
      rw [trace_symmDiag_pow_eq_trace_sqDiag_pow s_diag _ (by omega : 1 ≤ ℓ), hmat_eq ω]
    simp_rw [htr_eq]
    have hcard_pair : (Fintype.card (PairIdx n k) : ℝ) = (n : ℝ) ^ (k - 1) := by
      rw [Fintype.card_congr (pairIdxEquivTuple hk), Fintype.card_fun, Fintype.card_fin,
        Fintype.card_fin]
      exact_mod_cast rfl
    rw [← hcard_pair]
    exact expected_trace_bound_pair hIndep_b (fun U : ↥H ↦ hLaw_b U.1 U.2) next w c₁ c₂
      (fun u a ↦ by dsimp only [w]; split_ifs <;> positivity) hne_c
      (by positivity) (by positivity) (by positivity) (by positivity)
      hB₂ hB₁ hB₀ hpair_cond hmid_cond hzero_cond
  let t_thr : ℝ := (1 / 3 : ℝ) * (n : ℝ) ^ (-δ / 8)
  have h3C0_le : 3 * C0 ≤ (1 / 2 : ℝ) * t_thr := by
    have hnd8_ge : 288 * (ℓ : ℝ) ≤ (n : ℝ) ^ (δ / 8) := by
      have h1 : (n : ℝ) ^ (δ / 18) ≤ (n : ℝ) ^ (δ / 8) :=
        Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ n)) (by linarith)
      linarith [hℓ_le_nd18, h1]
    have hpow : (n : ℝ) ^ (δ / 8) * (n : ℝ) ^ (-δ / 4) = (n : ℝ) ^ (-δ / 8) := by
      rw [← Real.rpow_add hn_pos]; congr 1; ring
    dsimp only [C0, t_thr]
    calc 3 * (16 * (ℓ : ℝ) * (n : ℝ) ^ (-δ / 4))
        = (1 / 6 : ℝ) * (288 * (ℓ : ℝ)) * (n : ℝ) ^ (-δ / 4) := by ring
      _ ≤ (1 / 6 : ℝ) * (n : ℝ) ^ (δ / 8) * (n : ℝ) ^ (-δ / 4) := by gcongr
      _ = (1 / 6 : ℝ) * ((n : ℝ) ^ (δ / 8) * (n : ℝ) ^ (-δ / 4)) := by ring
      _ = (1 / 2 : ℝ) * ((1 / 3 : ℝ) * (n : ℝ) ^ (-δ / 8)) := by rw [hpow]; ring
  have hΓ_symm : ∀ ω, (Γ ω).IsSymm := fun ω ↦ by
    ext u v
    have hA_symm := (IsSymm_zeroPadSubmatrix keep (partKikuchiMatrix_isSymm H P (b ω))).apply v u
    simp only [Γ, Matrix.transpose_apply, Matrix.diagonal_mul, Matrix.mul_diagonal]
    rw [hA_symm]; ring
  have hΓ_int : Integrable (fun ω ↦ Matrix.trace (Γ ω ^ ℓ)) P_meas := by
    have hmeas : ∀ u v : PairIdx n k, AEMeasurable (fun ω ↦ Γ ω u v) P_meas := fun u v ↦ by
      simp only [Γ, Matrix.diagonal_mul, Matrix.mul_diagonal, zeroPadSubmatrix_apply,
        partKikuchiMatrix_apply]
      refine (aemeasurable_const.mul ?_).mul aemeasurable_const
      by_cases hk' : u ∈ keep ∧ v ∈ keep
      · simp only [hk', and_self, ↓reduceIte]
        split_ifs
        · exact aemeasurable_const
        · refine Finset.aemeasurable_fun_sum (Finset.univ : Finset (Fin n)) fun i _ ↦
            Finset.aemeasurable_fun_sum (Finset.univ : Finset (Fin (P.numParts i))) fun j _ ↦ ?_
          have hze : ∀ U, AEMeasurable (fun ω ↦ zeroExtendSigns (P.part i j) (b ω) U) P_meas :=
            fun U ↦ by
              by_cases hU : U ∈ P.part i j
              · simpa [zeroExtendSigns_def, hU] using
                  (hLaw_b U (P.part_subset i j hU)).aemeasurable
              · simp only [zeroExtendSigns_def, hU, ↓reduceIte]
                exact aemeasurable_const
          exact ((hze _).mul (hze _)).add ((hze _).mul (hze _))
      · simp only [hk', ↓reduceIte]
        exact aemeasurable_const
    have hbdd : ∀ u v : PairIdx n k, ∀ᵐ ω ∂P_meas, |Γ ω u v| ≤ 2 * (n : ℝ) ^ (δ / 2) := by
      intro u v
      filter_upwards
        [(Filter.eventually_all_finset H).mpr fun U hU ↦ hSR.ae_eq_one_or_neg_one hU] with ω hω
      have hb_abs : ∀ U ∈ H, |b ω U| ≤ 1 := fun U hU ↦ by rcases hω U hU with h | h <;> simp [h]
      simp only [Γ, Matrix.diagonal_mul, Matrix.mul_diagonal, abs_mul]
      have hs_le : ∀ z, |s_diag z| ≤ 1 := fun z ↦ by
        dsimp only [s_diag]; split_ifs with hzk
        · rw [abs_of_nonneg (by positivity)]
          have h1 : (1 : ℝ) ≤ Real.sqrt (M_diag z) := by
            have h3 : (1 : ℝ) ≤ M_diag z := by
              have hnd : (1 : ℝ) ≤ (n : ℝ) ^ δ :=
                Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ n)) hδ0.le
              linarith [hsupp_ge z hzk]
            calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
              _ ≤ Real.sqrt (M_diag z) := Real.sqrt_le_sqrt h3
          exact inv_le_one_of_one_le₀ h1
        · simp
      have hA_le : |zeroPadSubmatrix keep (partKikuchiMatrix H P (b ω)) u v| ≤
        2 * (n : ℝ) ^ (δ / 2) := by
        rw [zeroPadSubmatrix_apply]; split_ifs
        · exact (abs_partKikuchiMatrix_le_allOnes P hb_abs u v).trans
            (partKikuchi_allOnes_entry_le hk P hdeg2 u v)
        · rw [abs_zero]; positivity
      calc |s_diag u| * |zeroPadSubmatrix keep (partKikuchiMatrix H P (b ω)) u v| * |s_diag v|
          ≤ 1 * (2 * (n : ℝ) ^ (δ / 2)) * 1 := by
            gcongr
            · exact hs_le u
            · exact hs_le v
        _ = 2 * (n : ℝ) ^ (δ / 2) := by ring
    exact integrable_trace_pow_of_ae_bound hmeas (by positivity) hbdd ℓ
  have hm := measureReal_norm_ge_le_of_expected_trace hΓ_symm hr_ge1
    (show 0 < t_thr by positivity) hΓ_int htrace_le
  refine hm.trans ?_
  have hdiv_eq : (n : ℝ) ^ (k - 1) * (3 * C0) ^ ℓ / t_thr ^ ℓ =
      (n : ℝ) ^ (k - 1) * (3 * C0 / t_thr) ^ ℓ := by rw [div_pow]; ring
  rw [hdiv_eq]
  have hratio : 3 * C0 / t_thr ≤ 1 / 2 := (div_le_iff₀ (by positivity)).mpr (by linarith)
  have hpow_le : (3 * C0 / t_thr) ^ ℓ ≤ (1 / 2 : ℝ) ^ ℓ :=
    pow_le_pow_left₀ (by positivity) hratio ℓ
  have h2l := two_pow_neg_two_mul_ceil_le_skc hn2 (by omega : 1 ≤ k)
  calc (n : ℝ) ^ (k - 1) * (3 * C0 / t_thr) ^ ℓ
      ≤ (n : ℝ) ^ (k - 1) * (1 / 2 : ℝ) ^ ℓ :=
        mul_le_mul_of_nonneg_left hpow_le (by positivity)
    _ ≤ (n : ℝ) ^ (k - 1) * (n : ℝ) ^ (-((4 / 3 : ℝ) * (k : ℝ))) :=
        mul_le_mul_of_nonneg_left h2l (by positivity)
    _ = (n : ℝ) ^ (((k - 1 : ℕ) : ℝ) - (4 / 3 : ℝ) * (k : ℝ)) := by
        rw [← Real.rpow_natCast (n : ℝ) (k - 1), ← Real.rpow_add hn_pos, sub_eq_add_neg]
    _ ≤ (n : ℝ) ^ (-1 : ℝ) := by
        refine Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ n)) ?_
        have hk_sub : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
        have hk3r : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk3
        rw [hk_sub]; linarith
    _ = 1 / (n : ℝ) := by rw [Real.rpow_neg_one, one_div]

/-- **Lemma 4.8 (sharp $\delta / 4$ form)**: under the
degree-regularity hypotheses on $\mathcal{H}$, $|\mathcal{H}| \ge n^{k/2 + \delta}$,
$\gamma \ge \sqrt{60}\,n^{-\delta/4}$, and $8192 k^4 \log^3 n \le n^{\delta / 18}$, there exists a
deterministic subset `keep` such that `zeroPadSubmatrix keep (partKikuchiMatrix H P (b ω))` is a
$(\gamma, \delta / 4)$-spectral certificate of $\psi$ with respect to $P$ with failure probability
at most $1 / n^2 + n^{k-1} \exp(-n^{\delta/2} / 24) + n^{-1}$. -/
theorem exists_semirandom_spectral_certificate_whp_quarter {Ω : Type*} [MeasurableSpace Ω]
    {P_meas : Measure Ω} {n k : ℕ} [NeZero k] (hk : Odd k) (hk3 : 3 ≤ k) (hn2 : 2 ≤ n)
    {H : Finset (Fin k → Fin n)} (P : RegularPartition H) {b : Ω → (Fin k → Fin n) → ℝ}
    (hSR : IsSemirandomKXOR P_meas H b) {γ δ : ℝ} (hδ0 : 0 < δ)
    (hH : (n : ℝ) ^ ((k : ℝ) / 2 + δ) ≤ (H.card : ℝ))
    (hdeg1 : ∀ (S : Fin ((k - 1) / 2) → Fin n) (i : Fin n),
      ((H.filter fun U ↦ (∃ T, U = joinOddTuple S T i) ∨ (∃ T, U = joinOddTuple T S i)).card : ℝ) ≤
        (n : ℝ) ^ (δ / 2))
    (hdeg2 : ∀ (S₁ T₁ : Fin ((k - 1) / 2) → Fin n),
      ((H.filter fun U ↦ ∃ i : Fin n, U = joinOddTuple S₁ T₁ i).card : ℝ) ≤
        (n : ℝ) ^ (δ / 2))
    (hγ : Real.sqrt 60 * (n : ℝ) ^ (-δ / 4) ≤ γ)
    (hlog : 8192 * (k : ℝ) ^ 4 * (Real.log (n : ℝ)) ^ 3 ≤ (n : ℝ) ^ (δ / 18)) :
    ∃ keep : Finset (PairIdx n k),
      P_meas.real {ω | ¬ IsGammaDeltaSpectralCertificateAt H P (b ω) γ (δ / 4) keep} ≤
        1 / (n : ℝ) ^ 2 + (n : ℝ) ^ (k - 1) * Real.exp (-(n : ℝ) ^ (δ / 2) / 24) +
          1 / (n : ℝ) := by
  classical
  obtain ⟨hProb, _, _⟩ := (isSemirandomKXOR_def P_meas H b).mp hSR
  have : IsProbabilityMeasure P_meas := hProb
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hlog_ge_half : (1 / 2 : ℝ) ≤ Real.log (n : ℝ) :=
    half_le_log_two_skc.trans (Real.log_le_log (by norm_num) (by exact_mod_cast hn2))
  have hnd18_ge : (8192 : ℝ) * (k : ℝ) ^ 4 * (1 / 8 : ℝ) ≤ (n : ℝ) ^ (δ / 18) := by
    have hcub : (1 / 8 : ℝ) ≤ (Real.log (n : ℝ)) ^ 3 := by
      have := pow_le_pow_left₀ (by norm_num) hlog_ge_half 3
      linarith
    have h1 : (8192 : ℝ) * (k : ℝ) ^ 4 * (1 / 8 : ℝ) ≤
        8192 * (k : ℝ) ^ 4 * (Real.log (n : ℝ)) ^ 3 := by
      nlinarith [pow_nonneg (Nat.cast_nonneg (α := ℝ) k) 4]
    exact h1.trans hlog
  have hnd18_ge10 : (1024 : ℝ) ≤ (n : ℝ) ^ (δ / 18) := by
    have hk4 : (1 : ℝ) ≤ (k : ℝ) ^ 4 := by
      have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
      exact one_le_pow₀ this
    linarith [hnd18_ge]
  have hn_half : (10 : ℝ) ≤ (n : ℝ) ^ ((1 / 2 : ℝ) + δ) := by
    have h1 : (n : ℝ) ^ (δ / 18) ≤ (n : ℝ) ^ ((1 / 2 : ℝ) + δ) :=
      Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ n)) (by linarith)
    linarith
  obtain ⟨keep, hsupp_ge, _, hdel_bound, hprune_tail⟩ :=
    exists_semirandom_pruned_submatrix hk hk3 hn2 P hSR hδ0 hn_half hH hdeg1 hdeg2
  have hH_ne : H.Nonempty := by
    refine Finset.card_pos.mp ?_
    have hpos : (0 : ℝ) < (H.card : ℝ) := lt_of_lt_of_le (by positivity) hH
    exact_mod_cast hpos
  let M_diag : PairIdx n k → ℝ := fun u ↦ (partKikuchiSupportDeg H P keep u : ℝ)
  let s_diag : PairIdx n k → ℝ := fun u ↦ if u ∈ keep then (Real.sqrt (M_diag u))⁻¹ else 0
  let Γ : Ω → Matrix (PairIdx n k) (PairIdx n k) ℝ := fun ω ↦
    Matrix.diagonal s_diag * zeroPadSubmatrix keep (partKikuchiMatrix H P (b ω)) *
      Matrix.diagonal s_diag
  let t_thr : ℝ := (1 / 3 : ℝ) * (n : ℝ) ^ (-δ / 8)
  have hmarkov_tail : P_meas.real {ω | t_thr ≤ ‖Γ ω‖} ≤ 1 / (n : ℝ) :=
    semirandom_kikuchi_norm_tail hk hk3 hn2 P hSR hδ0 hH_ne hdeg1 hdeg2 hlog keep hsupp_ge
  refine ⟨keep, ?_⟩
  have hae_signs : P_meas.real {ω | ¬ ∀ U ∈ H, b ω U = 1 ∨ b ω U = -1} = 0 := by
    have h0 : P_meas {ω | ¬ ∀ U ∈ H, b ω U = 1 ∨ b ω U = -1} = 0 :=
      ae_iff.mp ((Filter.eventually_all_finset H).mpr fun U hU ↦ hSR.ae_eq_one_or_neg_one hU)
    rw [measureReal_def, h0, ENNReal.toReal_zero]
  have hsub_cert :
      {ω | ¬ IsGammaDeltaSpectralCertificateAt H P (b ω) γ (δ / 4) keep} ⊆
        {ω | ¬ ∀ U ∈ H, b ω U = 1 ∨ b ω U = -1} ∪
        ({ω | ¬ (
          (∀ u ∈ keep,
            (partKikuchiSupportDeg H P keep u : ℝ) ≤
              3 * ((keep.filter fun v ↦
                zeroPadSubmatrix keep (partKikuchiMatrix H P (b ω)) u v ≠ 0).card : ℝ)) ∧
          (∀ u ∈ keep,
            (n : ℝ) ^ δ ≤
              ((keep.filter fun v ↦
                zeroPadSubmatrix keep (partKikuchiMatrix H P (b ω)) u v ≠ 0).card : ℝ)) ∧
          (∀ u v : PairIdx n k,
            |zeroPadSubmatrix keep (partKikuchiMatrix H P (b ω)) u v| ≤
              4 * (k : ℝ) * (n : ℝ) ^ (δ / 4) * Real.sqrt (Real.log (n : ℝ))))} ∪
        {ω | t_thr ≤ ‖Γ ω‖}) := by
    intro ω hω
    by_cases hsigns : ∀ U ∈ H, b ω U = 1 ∨ b ω U = -1
    · right
      by_cases hprune :
          (∀ u ∈ keep,
            (partKikuchiSupportDeg H P keep u : ℝ) ≤
              3 * ((keep.filter fun v ↦
                zeroPadSubmatrix keep (partKikuchiMatrix H P (b ω)) u v ≠ 0).card : ℝ)) ∧
          (∀ u ∈ keep,
            (n : ℝ) ^ δ ≤
              ((keep.filter fun v ↦
                zeroPadSubmatrix keep (partKikuchiMatrix H P (b ω)) u v ≠ 0).card : ℝ)) ∧
          (∀ u v : PairIdx n k,
            |zeroPadSubmatrix keep (partKikuchiMatrix H P (b ω)) u v| ≤
              4 * (k : ℝ) * (n : ℝ) ^ (δ / 4) * Real.sqrt (Real.log (n : ℝ)))
      · right
        by_contra hnorm_lt
        simp only [Set.mem_ofPred_eq, not_le] at hnorm_lt
        apply hω
        rw [isGammaDeltaSpectralCertificateAt_def]
        refine ⟨?_, ?_⟩
        · have hγ2 : 30 * (n : ℝ) ^ (-δ / 2) ≤ γ ^ 2 / 2 := by
            have hsq : (Real.sqrt 60 * (n : ℝ) ^ (-δ / 4)) ^ 2 ≤ γ ^ 2 :=
              pow_le_pow_left₀ (by positivity) hγ 2
            rw [mul_pow, Real.sq_sqrt (by norm_num),
              ← Real.rpow_natCast ((n : ℝ) ^ (-δ / 4)) 2, ← Real.rpow_mul hn_pos.le] at hsq
            have hrew : (-δ / 4) * (2 : ℕ) = -δ / 2 := by push_cast; ring
            rw [hrew] at hsq; linarith
          refine (hdel_bound ω hsigns).trans (mul_le_mul_of_nonneg_right hγ2 ?_)
          refine Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ ?_
          by_cases hc : (P.part i j).card = 0
          · simp [hc]
          · have h1 : (1 : ℝ) ≤ ((P.part i j).card : ℝ) := by
              exact_mod_cast (by omega : 1 ≤ (P.part i j).card)
            nlinarith
        · have hM_le_3D : ∀ u ∈ keep, M_diag u ≤
              3 * rowL1Norm (zeroPadSubmatrix keep (partKikuchiMatrix H P (b ω))) u := by
            intro u hu
            have hnz_le_row :
                ((keep.filter fun v ↦
                  zeroPadSubmatrix keep (partKikuchiMatrix H P (b ω)) u v ≠ 0).card : ℝ) ≤
                rowL1Norm (zeroPadSubmatrix keep (partKikuchiMatrix H P (b ω))) u := by
              rw [rowL1Norm_def]
              calc ((keep.filter fun v ↦
                      zeroPadSubmatrix keep (partKikuchiMatrix H P (b ω)) u v ≠ 0).card : ℝ)
                  = ∑ _v ∈ keep.filter (fun v ↦
                      zeroPadSubmatrix keep (partKikuchiMatrix H P (b ω)) u v ≠ 0), (1 : ℝ) := by
                    simp [Finset.sum_const, nsmul_eq_mul]
                _ ≤ ∑ v ∈ keep.filter (fun v ↦
                      zeroPadSubmatrix keep (partKikuchiMatrix H P (b ω)) u v ≠ 0),
                      |zeroPadSubmatrix keep (partKikuchiMatrix H P (b ω)) u v| := by
                    refine Finset.sum_le_sum fun v hv ↦ ?_
                    have hnz := (Finset.mem_filter.mp hv).2
                    obtain ⟨z, hz⟩ :=
                      exists_int_zeroPadSubmatrix_partKikuchiMatrix_apply P hsigns keep u v
                    have hz0 : z ≠ 0 := fun h0 ↦ hnz (by rw [hz, h0, Int.cast_zero])
                    rw [hz, ← Int.cast_abs]; exact_mod_cast Int.one_le_abs hz0
                _ ≤ ∑ v : PairIdx n k,
                      |zeroPadSubmatrix keep (partKikuchiMatrix H P (b ω)) u v| :=
                    Finset.sum_le_univ_sum_of_nonneg fun _ ↦ abs_nonneg _
            linarith [hprune.1 u hu]
          have hrad := realMatrixSpectralRadius_normWalkMatrix_zeroPadSubmatrix_le keep
            (partKikuchiMatrix H P (b ω)) (by norm_num : (0 : ℝ) ≤ 3)
            (fun u hu ↦ lt_of_lt_of_le (by positivity) (hsupp_ge u hu)) hM_le_3D
          calc realMatrixSpectralRadius
                (normWalkMatrix (zeroPadSubmatrix keep (partKikuchiMatrix H P (b ω))))
              ≤ 3 * ‖Γ ω‖ := hrad
            _ ≤ 3 * t_thr := mul_le_mul_of_nonneg_left hnorm_lt.le (by norm_num)
            _ = (n : ℝ) ^ (-(δ / 4) / 2) := by dsimp only [t_thr]; ring_nf
      · exact Or.inl hprune
    · exact Or.inl hsigns
  calc P_meas.real {ω | ¬ IsGammaDeltaSpectralCertificateAt H P (b ω) γ (δ / 4) keep}
      ≤ P_meas.real {ω | ¬ ∀ U ∈ H, b ω U = 1 ∨ b ω U = -1} +
          (P_meas.real {ω | ¬ (
            (∀ u ∈ keep,
              (partKikuchiSupportDeg H P keep u : ℝ) ≤
                3 * ((keep.filter fun v ↦
                  zeroPadSubmatrix keep (partKikuchiMatrix H P (b ω)) u v ≠ 0).card : ℝ)) ∧
            (∀ u ∈ keep,
              (n : ℝ) ^ δ ≤
                ((keep.filter fun v ↦
                  zeroPadSubmatrix keep (partKikuchiMatrix H P (b ω)) u v ≠ 0).card : ℝ)) ∧
            (∀ u v : PairIdx n k,
              |zeroPadSubmatrix keep (partKikuchiMatrix H P (b ω)) u v| ≤
                4 * (k : ℝ) * (n : ℝ) ^ (δ / 4) * Real.sqrt (Real.log (n : ℝ))))} +
          P_meas.real {ω | t_thr ≤ ‖Γ ω‖}) :=
        (measureReal_mono hsub_cert).trans ((measureReal_union_le _ _).trans
          (add_le_add le_rfl (measureReal_union_le _ _)))
    _ ≤ 0 + ((1 / (n : ℝ) ^ 2 + (n : ℝ) ^ (k - 1) * Real.exp (-(n : ℝ) ^ (δ / 2) / 24)) +
          1 / (n : ℝ)) := by rw [hae_signs]; gcongr
    _ = 1 / (n : ℝ) ^ 2 + (n : ℝ) ^ (k - 1) * Real.exp (-(n : ℝ) ^ (δ / 2) / 24) + 1 / (n : ℝ) := by
        ring

/-- **Lemma 4.8**: under the degree-regularity hypotheses on
$\mathcal{H}$, $|\mathcal{H}| \ge n^{k/2 + \delta}$, $\gamma \ge \sqrt{60}\,n^{-\delta/4}$, and
$16384 k^4 \log^3 n \le n^{\delta / 18}$, there exists a deterministic subset `keep` such that
`zeroPadSubmatrix keep (partKikuchiMatrix H P (b ω))` is a $(\gamma, \delta / 9)$-spectral
certificate of $\psi$ with respect to $P$ with failure probability at most
$1 / n^2 + n^{k-1} \exp(-n^{\delta/2} / 24) + n^{-1}$. -/
theorem exists_semirandom_spectral_certificate_whp {Ω : Type*} [MeasurableSpace Ω]
    {P_meas : Measure Ω} {n k : ℕ} [NeZero k] (hk : Odd k) (hk3 : 3 ≤ k) (hn2 : 2 ≤ n)
    {H : Finset (Fin k → Fin n)} (P : RegularPartition H) {b : Ω → (Fin k → Fin n) → ℝ}
    (hSR : IsSemirandomKXOR P_meas H b) {γ δ : ℝ} (hδ0 : 0 < δ)
    (hH : (n : ℝ) ^ ((k : ℝ) / 2 + δ) ≤ (H.card : ℝ))
    (hdeg1 : ∀ (S : Fin ((k - 1) / 2) → Fin n) (i : Fin n),
      ((H.filter fun U ↦ (∃ T, U = joinOddTuple S T i) ∨ (∃ T, U = joinOddTuple T S i)).card : ℝ) ≤
        (n : ℝ) ^ (δ / 2))
    (hdeg2 : ∀ (S₁ T₁ : Fin ((k - 1) / 2) → Fin n),
      ((H.filter fun U ↦ ∃ i : Fin n, U = joinOddTuple S₁ T₁ i).card : ℝ) ≤
        (n : ℝ) ^ (δ / 2))
    (hγ : Real.sqrt 60 * (n : ℝ) ^ (-δ / 4) ≤ γ)
    (hlog : 16384 * (k : ℝ) ^ 4 * (Real.log (n : ℝ)) ^ 3 ≤ (n : ℝ) ^ (δ / 18)) :
    ∃ keep : Finset (PairIdx n k),
      P_meas.real {ω | ¬ IsGammaDeltaSpectralCertificateAt H P (b ω) γ (δ / 9) keep} ≤
        1 / (n : ℝ) ^ 2 + (n : ℝ) ^ (k - 1) * Real.exp (-(n : ℝ) ^ (δ / 2) / 24) +
          1 / (n : ℝ) := by
  have hlog' : 8192 * (k : ℝ) ^ 4 * (Real.log (n : ℝ)) ^ 3 ≤ (n : ℝ) ^ (δ / 18) := by
    have hnn : (0 : ℝ) ≤ (k : ℝ) ^ 4 * (Real.log (n : ℝ)) ^ 3 :=
      mul_nonneg (pow_nonneg (Nat.cast_nonneg k) 4)
        (pow_nonneg (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))) 3)
    linarith
  have : IsProbabilityMeasure P_meas := ((isSemirandomKXOR_def P_meas H b).mp hSR).1
  obtain ⟨keep, htail⟩ :=
    exists_semirandom_spectral_certificate_whp_quarter hk hk3 hn2 P hSR hδ0 hH hdeg1 hdeg2 hγ hlog'
  have hsub : {ω | ¬ IsGammaDeltaSpectralCertificateAt H P (b ω) γ (δ / 9) keep} ⊆
      {ω | ¬ IsGammaDeltaSpectralCertificateAt H P (b ω) γ (δ / 4) keep} := by
    intro ω hω hcert
    dsimp only [Set.mem_ofPred_eq] at hω
    rw [isGammaDeltaSpectralCertificateAt_def] at hω hcert
    exact hω ⟨hcert.1, hcert.2.trans
      (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ n)) (by linarith))⟩
  exact ⟨keep, (measureReal_mono hsub).trans htail⟩

end Papers.arxiv_2608_18048
