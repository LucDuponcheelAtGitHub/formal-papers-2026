module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tehila Dahan, Bassel Hamoud, Roie Reshef,
   Martin Jaggi, Kfir Y. Levy, "Local MixVR: Breaking the Communication-Sample Dependence in
   Distributed Learning", arXiv:2606.01128v1, https://arxiv.org/abs/2606.01128. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Martingale.Basic
public import Papers.arxiv_2606_01128.Defs
public import Papers.arxiv_2606_01128.Filtration
import CslibFrontier.Foundations.MeasureTheory.Integral.PiUpdate
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Unique
import TauCeti.MeasureTheory.Function.L2Space
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Stochastic error unrolling and martingale variance decomposition (`arXiv:2606.01128v1`, Lemma E.1)

This module proves the algebraic unrolling of `t • ε_t^(i)`, the Mathlib `Martingale` property
for the partial sums of `ξ_τ^(i) = τ v_τ^(i) - (τ - 1) ṽ_{τ-1}^(i)`, cross-time and
cross-worker orthogonality, and **Lemma E.1 (`lem:unroll-error`, `main.tex:1038-1134`)**.
-/

public section

open MeasureTheory Finset InnerProductSpace Cslib.MachineLearning
open scoped RealInnerProductSpace NNReal Gradient

namespace Papers.arxiv_2606_01128

variable {E Z : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [MeasurableSpace Z]

/-! ### Algebraic unrolling of `t • ε_t^(i)` (`main.tex:1064-1129`) -/

section ErrorUnrollingAlgebra

omit [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
  [SecondCountableTopology E] [MeasurableSpace Z] in
/-- One-step error recursion at a non-synchronization step `t ∉ S` (`main.tex:1095,1105`). -/
theorem smul_epsIter_of_not_isSync {T M K_avg : ℕ} (g : E → Z → E) (gradF : E → E) (K_loc : ℕ)
    (hKavg : 0 < K_avg) (η_fn γ_fn : ℕ → ℝ) (x₀ : E) (S : SampleSpace T M K_avg Z) {t : ℕ}
    (ht1 : 1 ≤ t) (htT : t ≤ T) (hsync : ¬ isSync K_loc t) (i : Fin M) :
    (t : ℝ) • epsIter g gradF K_loc hKavg η_fn betaSched γ_fn x₀ S t i =
      ((t - 1 : ℕ) : ℝ) • epsIter g gradF K_loc hKavg η_fn betaSched γ_fn x₀ S (t - 1) i +
        xiIter g gradF K_loc hKavg η_fn betaSched γ_fn x₀ S t i := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' ht1
  have hnT : n < T := by omega
  have htnz : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have h1sub : ((n + 1 : ℕ) : ℝ) * (1 - betaSched (n + 1)) = (n : ℝ) := by
    rw [betaSched_eq_inv]; push_cast; field_simp; ring
  have hd := dIter_succ_of_not_isSync g K_loc hKavg η_fn betaSched γ_fn x₀ S hnT hsync i
  have hxi : xiIter g gradF K_loc hKavg η_fn betaSched γ_fn x₀ S (n + 1) i =
      ((n + 1 : ℕ) : ℝ) •
          (g (bxIter g K_loc hKavg η_fn betaSched γ_fn x₀ S (n + 1) i) (S ⟨n, hnT⟩ i ⟨0, hKavg⟩) -
            gradF (bxIter g K_loc hKavg η_fn betaSched γ_fn x₀ S (n + 1) i)) -
        (n : ℝ) •
          (g (prevBxIter g K_loc hKavg η_fn betaSched γ_fn x₀ S (n + 1) i)
              (S ⟨n, hnT⟩ i ⟨0, hKavg⟩) -
            gradF (prevBxIter g K_loc hKavg η_fn betaSched γ_fn x₀ S (n + 1) i)) := by
    rw [xiIter_eq_sub, Nat.add_sub_cancel,
      vIter_of_not_isSync _ _ _ _ _ _ _ _ _ (Nat.succ_pos n) htT hsync,
      vTildeIter_of_not_isSync _ _ _ _ _ _ _ _ _ (Nat.succ_pos n) htT hsync,
      evalPoint_of_not_isSync _ _ _ _ _ _ _ _ hsync]
    rfl
  have hprev_eq : (n : ℝ) • gradF (prevBxIter g K_loc hKavg η_fn betaSched γ_fn x₀ S (n + 1) i) =
      (n : ℝ) • gradF (evalPoint g K_loc hKavg η_fn betaSched γ_fn x₀ S n i) := by
    by_cases hn0 : n = 0
    · subst hn0; simp
    · rw [prevBxIter_succ g K_loc hKavg η_fn betaSched γ_fn x₀ S (by omega) (by omega) i]
  rw [Nat.add_sub_cancel, hxi, epsIter_eq_sub, epsIter_eq_sub,
    evalPoint_of_not_isSync _ _ _ _ _ _ _ _ hsync, hd, smul_sub, smul_add, smul_smul, h1sub,
    smul_sub, smul_sub, smul_sub, smul_sub, hprev_eq]
  abel

omit [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
  [SecondCountableTopology E] [MeasurableSpace Z] in
/-- One-step error recursion at a synchronization step `t ∈ S` (`main.tex:1080`). -/
theorem smul_epsIter_of_isSync {T M K_avg : ℕ} (hM : 0 < M) (g : E → Z → E) (gradF : E → E)
    (K_loc : ℕ) (hKavg : 0 < K_avg) (η_fn γ_fn : ℕ → ℝ) (x₀ : E) (S : SampleSpace T M K_avg Z)
    {t : ℕ} (ht1 : 1 ≤ t) (htT : t ≤ T) (hsync : isSync K_loc t) (i : Fin M) :
    (t : ℝ) • epsIter g gradF K_loc hKavg η_fn betaSched γ_fn x₀ S t i =
      (M : ℝ)⁻¹ • ∑ j : Fin M,
          ((t - 1 : ℕ) : ℝ) • epsIter g gradF K_loc hKavg η_fn betaSched γ_fn x₀ S (t - 1) j +
        (M : ℝ)⁻¹ • ∑ j : Fin M,
          xiIter g gradF K_loc hKavg η_fn betaSched γ_fn x₀ S t j := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' ht1
  have hnT : n < T := by omega
  have hMr : (M : ℝ) ≠ 0 := by exact_mod_cast hM.ne'
  have hKavgR : (K_avg : ℝ) ≠ 0 := by exact_mod_cast hKavg.ne'
  have h1sub : ((n + 1 : ℕ) : ℝ) * (1 - betaSched (n + 1)) = (n : ℝ) := by
    rw [betaSched_eq_inv]; push_cast; field_simp; ring
  have hd := dIter_succ_of_isSync g K_loc hKavg η_fn betaSched γ_fn x₀ S hnT hsync i
  have havg_const : ∀ v : E, (M : ℝ)⁻¹ • ∑ _j : Fin M, v = v := fun v => by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ M v,
      smul_smul, inv_mul_cancel₀ hMr, one_smul]
  have hK_const : ∀ v : E, (K_avg : ℝ)⁻¹ • ∑ _k : Fin K_avg, v = v := fun v => by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      ← Nat.cast_smul_eq_nsmul ℝ K_avg v, smul_smul, inv_mul_cancel₀ hKavgR, one_smul]
  have hworker : ∀ j : Fin M,
      ((n + 1 : ℕ) : ℝ) •
          ((K_avg : ℝ)⁻¹ • ∑ k : Fin K_avg,
              g (bxAvg g K_loc hKavg η_fn betaSched γ_fn x₀ S (n + 1)) (S ⟨n, hnT⟩ j k) +
            (1 - betaSched (n + 1)) •
              (dIter g K_loc hKavg η_fn betaSched γ_fn x₀ S n j -
                (K_avg : ℝ)⁻¹ • ∑ k : Fin K_avg,
                  g (prevBxIter g K_loc hKavg η_fn betaSched γ_fn x₀ S (n + 1) j)
                    (S ⟨n, hnT⟩ j k)) -
            gradF (bxAvg g K_loc hKavg η_fn betaSched γ_fn x₀ S (n + 1))) =
        (n : ℝ) • epsIter g gradF K_loc hKavg η_fn betaSched γ_fn x₀ S n j +
          xiIter g gradF K_loc hKavg η_fn betaSched γ_fn x₀ S (n + 1) j := by
    intro j
    have hprev_eq : (n : ℝ) • gradF (prevBxIter g K_loc hKavg η_fn betaSched γ_fn x₀ S (n + 1) j) =
        (n : ℝ) • gradF (evalPoint g K_loc hKavg η_fn betaSched γ_fn x₀ S n j) := by
      by_cases hn0 : n = 0
      · subst hn0; simp
      · rw [prevBxIter_succ g K_loc hKavg η_fn betaSched γ_fn x₀ S (by omega) (by omega) j]
    have hvj : vIter g gradF K_loc hKavg η_fn betaSched γ_fn x₀ S (n + 1) j =
        (K_avg : ℝ)⁻¹ • ∑ k : Fin K_avg,
            g (bxAvg g K_loc hKavg η_fn betaSched γ_fn x₀ S (n + 1)) (S ⟨n, hnT⟩ j k) -
          gradF (bxAvg g K_loc hKavg η_fn betaSched γ_fn x₀ S (n + 1)) := by
      rw [vIter_of_isSync _ _ _ _ _ _ _ _ _ (Nat.succ_pos n) htT hsync,
        evalPoint_of_isSync _ _ _ _ _ _ _ _ hsync, Finset.sum_sub_distrib, smul_sub, hK_const]
      rfl
    have hvtj : vTildeIter g gradF K_loc hKavg η_fn betaSched γ_fn x₀ S (n + 1) j =
        (K_avg : ℝ)⁻¹ • ∑ k : Fin K_avg,
            g (prevBxIter g K_loc hKavg η_fn betaSched γ_fn x₀ S (n + 1) j) (S ⟨n, hnT⟩ j k) -
          gradF (prevBxIter g K_loc hKavg η_fn betaSched γ_fn x₀ S (n + 1) j) := by
      rw [vTildeIter_of_isSync _ _ _ _ _ _ _ _ _ (Nat.succ_pos n) htT hsync,
        Finset.sum_sub_distrib, smul_sub, hK_const]
      rfl
    have hsm : ((n + 1 : ℕ) : ℝ) • (1 - betaSched (n + 1)) •
        (dIter g K_loc hKavg η_fn betaSched γ_fn x₀ S n j -
          (K_avg : ℝ)⁻¹ • ∑ k : Fin K_avg,
            g (prevBxIter g K_loc hKavg η_fn betaSched γ_fn x₀ S (n + 1) j) (S ⟨n, hnT⟩ j k)) =
        (n : ℝ) • (dIter g K_loc hKavg η_fn betaSched γ_fn x₀ S n j -
          (K_avg : ℝ)⁻¹ • ∑ k : Fin K_avg,
            g (prevBxIter g K_loc hKavg η_fn betaSched γ_fn x₀ S (n + 1) j) (S ⟨n, hnT⟩ j k)) := by
      rw [smul_smul, h1sub]
    rw [xiIter_eq_sub, Nat.add_sub_cancel, hvj, hvtj, epsIter_eq_sub, smul_sub, smul_add, hsm,
      smul_sub, smul_sub, smul_sub, smul_sub, hprev_eq]
    abel
  rw [Nat.add_sub_cancel]
  conv_lhs => rw [epsIter_eq_sub, evalPoint_of_isSync _ _ _ _ _ _ _ _ hsync]
  rw [hd]
  conv_lhs =>
    rw [← havg_const (gradF (bxAvg g K_loc hKavg η_fn betaSched γ_fn x₀ S (n + 1)))]
  rw [← smul_sub, ← Finset.sum_sub_distrib, smul_comm ((n + 1 : ℕ) : ℝ) (M : ℝ)⁻¹,
    Finset.smul_sum]
  simp_rw [hworker, Finset.sum_add_distrib, smul_add]

omit [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
  [SecondCountableTopology E] [MeasurableSpace Z] in
/-- **Algebraic error unrolling (`main.tex:1128`)**: for every `0 ≤ t ≤ T` and worker `i`,
letting `t₀ := lastSync K_loc t`,
`t • ε_t^(i) = (1 / M) ∑_j ∑_{τ=1}^{t₀} ξ_τ^(j) + ∑_{τ=t₀+1}^t ξ_τ^(i)`. -/
theorem lemma_unroll_error_algebra {T M K_avg : ℕ} (hM : 0 < M) (g : E → Z → E) (gradF : E → E)
    (K_loc : ℕ) (hKavg : 0 < K_avg) (η_fn γ_fn : ℕ → ℝ) (x₀ : E) (S : SampleSpace T M K_avg Z)
    {t : ℕ} (htT : t ≤ T) (i : Fin M) :
    (t : ℝ) • epsIter g gradF K_loc hKavg η_fn betaSched γ_fn x₀ S t i =
      (M : ℝ)⁻¹ • ∑ j : Fin M, ∑ τ ∈ Finset.Icc 1 (lastSync K_loc t),
          xiIter g gradF K_loc hKavg η_fn betaSched γ_fn x₀ S τ j +
        ∑ τ ∈ Finset.Icc (lastSync K_loc t + 1) t,
          xiIter g gradF K_loc hKavg η_fn betaSched γ_fn x₀ S τ i := by
  have hMr : (M : ℝ) ≠ 0 := by exact_mod_cast hM.ne'
  induction t generalizing i with
  | zero =>
    simp [lastSync_eq, numSyncs_eq_div]
  | succ n ih =>
    have hnT : n ≤ T := by omega
    by_cases hsync : isSync K_loc (n + 1)
    · rw [smul_epsIter_of_isSync hM g gradF K_loc hKavg η_fn γ_fn x₀ S
        (Nat.succ_pos n) htT hsync i, Nat.succ_sub_one]
      simp_rw [ih hnT]
      rw [Finset.sum_add_distrib, smul_add, lastSync_eq_self_of_isSync hsync,
        Finset.Icc_eq_empty_of_lt (by omega : n + 1 < n + 1 + 1), Finset.sum_empty, add_zero]
      have hconst_sum :
          (M : ℝ)⁻¹ • ∑ _j : Fin M, ((M : ℝ)⁻¹ • ∑ k : Fin M,
              ∑ τ ∈ Finset.Icc 1 (lastSync K_loc n),
                xiIter g gradF K_loc hKavg η_fn betaSched γ_fn x₀ S τ k) =
            (M : ℝ)⁻¹ • ∑ k : Fin M, ∑ τ ∈ Finset.Icc 1 (lastSync K_loc n),
              xiIter g gradF K_loc hKavg η_fn betaSched γ_fn x₀ S τ k := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ M,
          smul_smul, inv_mul_cancel₀ hMr, one_smul]
      rw [hconst_sum, add_assoc, ← smul_add, ← Finset.sum_add_distrib, ← smul_add,
        ← Finset.sum_add_distrib]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      have hle : lastSync K_loc n ≤ n := lastSync_le K_loc n
      have hsplit1 :
          ∑ τ ∈ Finset.Icc 1 (lastSync K_loc n),
              xiIter g gradF K_loc hKavg η_fn betaSched γ_fn x₀ S τ j +
            ∑ τ ∈ Finset.Icc (lastSync K_loc n + 1) n,
              xiIter g gradF K_loc hKavg η_fn betaSched γ_fn x₀ S τ j =
          ∑ τ ∈ Finset.Icc 1 n,
            xiIter g gradF K_loc hKavg η_fn betaSched γ_fn x₀ S τ j := by
        rw [← Finset.sum_union]
        · congr 1; ext τ; simp only [Finset.mem_union, Finset.mem_Icc]; omega
        · rw [Finset.disjoint_left]; intro τ h1 h2; simp only [Finset.mem_Icc] at h1 h2; omega
      have hIcc : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
        ext τ; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnotmem : n + 1 ∉ Finset.Icc 1 n := by simp
      rw [hIcc, Finset.sum_insert hnotmem, ← hsplit1]
      abel
    · have hlast_eq : lastSync K_loc (n + 1) = lastSync K_loc n := by
        have hle1 : lastSync K_loc n ≤ lastSync K_loc (n + 1) := lastSync_mono (Nat.le_succ n)
        have hlt : lastSync K_loc (n + 1) < n + 1 := lastSync_pred_lt_of_not_isSync hsync
        have hle2 : lastSync K_loc (n + 1) ≤ lastSync K_loc n := by
          rcases isSync_lastSync K_loc (n + 1) with ⟨q, hq⟩
          have hqle : q ≤ numSyncs K_loc n := by
            have : (K_loc + 1) * q ≤ n := by omega
            exact (Nat.le_div_iff_mul_le (Nat.succ_pos K_loc)).2 (by rwa [Nat.mul_comm])
          calc lastSync K_loc (n + 1) = (K_loc + 1) * q := hq
            _ = q * (K_loc + 1) := Nat.mul_comm _ _
            _ ≤ numSyncs K_loc n * (K_loc + 1) := Nat.mul_le_mul_right _ hqle
        omega
      rw [smul_epsIter_of_not_isSync g gradF K_loc hKavg η_fn γ_fn x₀ S
        (Nat.succ_pos n) htT hsync i, Nat.succ_sub_one, ih hnT, hlast_eq, add_assoc]
      congr 1
      have hle : lastSync K_loc n ≤ n := lastSync_le K_loc n
      have hIcc : Finset.Icc (lastSync K_loc n + 1) (n + 1) =
          insert (n + 1) (Finset.Icc (lastSync K_loc n + 1) n) := by
        ext τ; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnotmem : n + 1 ∉ Finset.Icc (lastSync K_loc n + 1) n := by simp
      rw [hIcc, Finset.sum_insert hnotmem, add_comm]

end ErrorUnrollingAlgebra

/-! ### Zero-mean, orthogonality, Martingale property, and Lemma E.1 (`lem:unroll-error`) -/

section MartingaleAndVariance

omit [CompleteSpace E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] in
/-- Centered minibatch average over `K_avg` i.i.d. draws from `D` has mean `0`. -/
private theorem integral_batch_centered_zero {K_avg : ℕ} {D : Measure Z} [IsProbabilityMeasure D]
    {h : Z → E} (hh_int : Integrable h D) (hmean : ∫ z, h z ∂D = 0) :
    ∫ b : Fin K_avg → Z, ((K_avg : ℝ)⁻¹ • ∑ k : Fin K_avg, h (b k))
        ∂Measure.pi (fun _ : Fin K_avg => D) = 0 := by
  rw [integral_smul, integral_finsetSum]
  · rw [Finset.sum_eq_zero, smul_zero]
    intro k _
    have hmp := measurePreserving_eval (fun _ : Fin K_avg => D) k
    rw [integral_comp_measurePreserving hmp hh_int.aestronglyMeasurable, hmean]
  · intro k _
    exact (measurePreserving_eval (fun _ : Fin K_avg => D) k).integrable_comp_of_integrable hh_int

omit [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] in
/-- For any fixed deterministic evaluation points `(pt₁, pt₂)`, the single-worker increment
`τ v_τ^(i) - (τ - 1) ṽ_{τ-1}^(i)` integrates to `0` over worker `i`'s fresh minibatch. -/
private theorem integral_worker_xi_zero {K_avg : ℕ} {D : Measure Z} [IsProbabilityMeasure D]
    {g : E → Z → E} {gradF : E → E}
    (hg_int : ∀ x, Integrable (fun z => g x z) D)
    (hunbiased : ∀ x, ∫ z, g x z ∂D = gradF x)
    (hKavg : 0 < K_avg) (isSyncFlag : Bool) (τ : ℕ) (pt₁ pt₂ : E) :
    ∫ b : Fin K_avg → Z,
        ((τ : ℝ) • (if isSyncFlag then (K_avg : ℝ)⁻¹ • ∑ k : Fin K_avg, (g pt₁ (b k) - gradF pt₁)
            else g pt₁ (b ⟨0, hKavg⟩) - gradF pt₁) -
          ((τ - 1 : ℕ) : ℝ) •
            (if isSyncFlag then (K_avg : ℝ)⁻¹ • ∑ k : Fin K_avg, (g pt₂ (b k) - gradF pt₂)
            else g pt₂ (b ⟨0, hKavg⟩) - gradF pt₂))
        ∂Measure.pi (fun _ : Fin K_avg => D) = 0 := by
  set ν := Measure.pi (fun _ : Fin K_avg => D)
  have hc_int : ∀ x, Integrable (fun z => g x z - gradF x) D := fun x =>
    (hg_int x).sub (integrable_const _)
  have hc_zero : ∀ x, ∫ z, (g x z - gradF x) ∂D = 0 := fun x => by
    rw [integral_sub (hg_int x) (integrable_const _), hunbiased x, integral_const, probReal_univ,
      one_smul, sub_self]
  cases isSyncFlag
  · simp only [Bool.false_eq_true, ite_false]
    have hmp := measurePreserving_eval (fun _ : Fin K_avg => D) ⟨0, hKavg⟩
    have hi1 : Integrable (fun b : Fin K_avg → Z => (τ : ℝ) • (g pt₁ (b ⟨0, hKavg⟩) - gradF pt₁))
        ν := (hmp.integrable_comp_of_integrable (hc_int pt₁)).smul _
    have hi2 : Integrable (fun b : Fin K_avg → Z =>
        ((τ - 1 : ℕ) : ℝ) • (g pt₂ (b ⟨0, hKavg⟩) - gradF pt₂)) ν :=
      (hmp.integrable_comp_of_integrable (hc_int pt₂)).smul _
    rw [integral_sub hi1 hi2, integral_smul, integral_smul,
      integral_comp_measurePreserving hmp (hc_int pt₁).aestronglyMeasurable,
      integral_comp_measurePreserving hmp (hc_int pt₂).aestronglyMeasurable,
      hc_zero pt₁, hc_zero pt₂, smul_zero, smul_zero, sub_self]
  · simp only [ite_true]
    have hi1 : Integrable (fun b : Fin K_avg → Z =>
        (τ : ℝ) • ((K_avg : ℝ)⁻¹ • ∑ k : Fin K_avg, (g pt₁ (b k) - gradF pt₁))) ν :=
      ((integrable_finsetSum Finset.univ fun k _ =>
        (measurePreserving_eval (fun _ : Fin K_avg => D) k).integrable_comp_of_integrable
          (hc_int pt₁)).smul _).smul _
    have hi2 : Integrable (fun b : Fin K_avg → Z =>
        ((τ - 1 : ℕ) : ℝ) • ((K_avg : ℝ)⁻¹ • ∑ k : Fin K_avg, (g pt₂ (b k) - gradF pt₂))) ν :=
      ((integrable_finsetSum Finset.univ fun k _ =>
        (measurePreserving_eval (fun _ : Fin K_avg => D) k).integrable_comp_of_integrable
          (hc_int pt₂)).smul _).smul _
    rw [integral_sub hi1 hi2, integral_smul (τ : ℝ), integral_smul ((τ - 1 : ℕ) : ℝ),
      integral_batch_centered_zero (hc_int pt₁) (hc_zero pt₁),
      integral_batch_centered_zero (hc_int pt₂) (hc_zero pt₂), smul_zero, smul_zero, sub_self]

/-- Helper: expressing `xiIter` explicitly as a function of the past state and the single worker's
batch `S ⟨τ - 1, _⟩ i`. -/
private noncomputable def xiOfBatch {K_avg : ℕ} (g : E → Z → E) (gradF : E → E) (hKavg : 0 < K_avg)
    (isSyncFlag : Bool) (τ : ℕ) (pt₁ pt₂ : E) (b : Fin K_avg → Z) : E :=
  (τ : ℝ) • (if isSyncFlag then (K_avg : ℝ)⁻¹ • ∑ k : Fin K_avg, (g pt₁ (b k) - gradF pt₁)
      else g pt₁ (b ⟨0, hKavg⟩) - gradF pt₁) -
    ((τ - 1 : ℕ) : ℝ) •
      (if isSyncFlag then (K_avg : ℝ)⁻¹ • ∑ k : Fin K_avg, (g pt₂ (b k) - gradF pt₂)
      else g pt₂ (b ⟨0, hKavg⟩) - gradF pt₂)

omit [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
  [SecondCountableTopology E] [MeasurableSpace Z] in
private theorem xiIter_eq_xiOfBatch {T M K_avg : ℕ} (g : E → Z → E) (gradF : E → E) (K_loc : ℕ)
    (hKavg : 0 < K_avg) (η_fn β_fn γ_fn : ℕ → ℝ) (x₀ : E) (S : SampleSpace T M K_avg Z)
    {τ : ℕ} (hτ1 : 1 ≤ τ) (hτT : τ ≤ T) (i : Fin M) :
    xiIter g gradF K_loc hKavg η_fn β_fn γ_fn x₀ S τ i =
      xiOfBatch g gradF hKavg (decide (isSync K_loc τ)) τ
        (evalPoint g K_loc hKavg η_fn β_fn γ_fn x₀ S τ i)
        (prevBxIter g K_loc hKavg η_fn β_fn γ_fn x₀ S τ i)
        (S ⟨τ - 1, by omega⟩ i) := by
  rw [xiIter_eq_sub]
  unfold xiOfBatch
  by_cases hsync : isSync K_loc τ
  · simp only [vIter_of_isSync _ _ _ _ _ _ _ _ _ hτ1 hτT hsync,
      vTildeIter_of_isSync _ _ _ _ _ _ _ _ _ hτ1 hτT hsync, hsync, decide_true, ite_true]
  · simp only [vIter_of_not_isSync _ _ _ _ _ _ _ _ _ hτ1 hτT hsync,
      vTildeIter_of_not_isSync _ _ _ _ _ _ _ _ _ hτ1 hτT hsync, hsync, decide_false,
      Bool.false_eq_true, ite_false]

omit [InnerProductSpace ℝ E] [CompleteSpace E] in
private theorem memLp_g_at_point_aux {D : Measure Z} [IsProbabilityMeasure D]
    {g : E → Z → E} {L : ℝ≥0} {x₀ : E}
    (hg_meas : Measurable (Function.uncurry g))
    (hLip : ∀ z, LipschitzWith L (fun x => g x z))
    (hg0 : MemLp (fun z => g x₀ z) 2 D) (x : E) :
    MemLp (fun z => g x z) 2 D := by
  have hm : AEStronglyMeasurable (fun z => g x z) D :=
    (hg_meas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
  have hdom : MemLp (fun z => ‖g x₀ z‖ + (L : ℝ) * ‖x - x₀‖) 2 D :=
    hg0.norm.add (memLp_const _)
  refine hdom.mono' hm (Filter.Eventually.of_forall fun z => ?_)
  have hdist : ‖g x z - g x₀ z‖ ≤ (L : ℝ) * ‖x - x₀‖ := by
    simpa [dist_eq_norm] using (hLip z).dist_le_mul x x₀
  calc ‖g x z‖ = ‖g x₀ z + (g x z - g x₀ z)‖ := by abel_nf
    _ ≤ ‖g x₀ z‖ + ‖g x z - g x₀ z‖ := norm_add_le _ _
    _ ≤ ‖g x₀ z‖ + (L : ℝ) * ‖x - x₀‖ := by linarith

/-- **Set-integral vanishing of `ξ_τ^(i)` on any `ℱ_n`-measurable event (`n < τ`)**:
directly yields the Mathlib `Martingale` property for the partial sums of `ξ_τ^(i)`. -/
theorem setIntegral_xiIter_eq_zero {T M K_avg : ℕ} {D : Measure Z} [IsProbabilityMeasure D]
    {g : E → Z → E} {gradF : E → E} {L : ℝ≥0} {x₀ : E}
    (hg_meas : Measurable (Function.uncurry g))
    (hLip : ∀ z, LipschitzWith L (fun x => g x z))
    (hLipF : LipschitzWith L gradF)
    (hg0 : MemLp (fun z => g x₀ z) 2 D)
    (hunbiased : ∀ x, ∫ z, g x z ∂D = gradF x)
    (K_loc : ℕ) (hKavg : 0 < K_avg) (η_fn β_fn γ_fn : ℕ → ℝ)
    {n τ : ℕ} (hnτ : n < τ) (hτT : τ ≤ T) (i : Fin M)
    {s : Set (SampleSpace T M K_avg Z)} (hs : MeasurableSet[coordFiltration T M K_avg Z n] s) :
    ∫ S in s, xiIter g gradF K_loc hKavg η_fn β_fn γ_fn x₀ S τ i
        ∂sampleMeasure T M K_avg D = 0 := by
  set μ := sampleMeasure T M K_avg D
  have hτ1 : 1 ≤ τ := by omega
  have hxi_lp := (memLp_iter_quantities (T := T) (M := M) (K_avg := K_avg) (D := D)
    hg_meas hLip hLipF hg0 K_loc hKavg η_fn β_fn γ_fn τ i).2.2.2.2
  have hxi_int : Integrable (fun S => xiIter g gradF K_loc hKavg η_fn β_fn γ_fn x₀ S τ i) μ :=
    hxi_lp.integrable one_le_two
  have hs_amb : MeasurableSet s := (coordFiltration T M K_avg Z).le n s hs
  rw [← integral_indicator hs_amb]
  set k : Fin T := ⟨τ - 1, by omega⟩
  set Φ : SampleSpace T M K_avg Z → StepSample M K_avg Z → E := fun S step =>
    s.indicator (fun S' => xiOfBatch g gradF hKavg (decide (isSync K_loc τ)) τ
      (evalPoint g K_loc hKavg η_fn β_fn γ_fn x₀ S' τ i)
      (prevBxIter g K_loc hKavg η_fn β_fn γ_fn x₀ S' τ i) (step i)) S
  have hΦ_eq : (fun S => s.indicator (fun S' =>
      xiIter g gradF K_loc hKavg η_fn β_fn γ_fn x₀ S' τ i) S) = fun S => Φ S (S k) := by
    ext S
    by_cases hS : S ∈ s
    · simp only [Φ, Set.indicator_of_mem hS]
      exact xiIter_eq_xiOfBatch g gradF K_loc hKavg η_fn β_fn γ_fn x₀ S hτ1 hτT i
    · simp [Φ, Set.indicator_of_notMem hS]
  have hΦ_indep : ∀ S step, Φ (Function.update S k step) = Φ S := by
    intro S step
    funext step'
    have hnk : n ≤ k.1 := by dsimp [k]; omega
    have hk_le : τ - 1 ≤ k.1 := le_rfl
    have hmem := mem_iff_update_of_measurableSet_coordFiltration hs hnk S step
    by_cases hS : S ∈ s
    · have hS' : Function.update S k step ∈ s := hmem.2 hS
      simp only [Φ, Set.indicator_of_mem hS, Set.indicator_of_mem hS',
        evalPoint_update_of_le _ _ _ _ _ _ _ _ hk_le,
        prevBxIter_update_of_le _ _ _ _ _ _ _ _ hk_le]
    · have hS' : Function.update S k step ∉ s := fun h => hS (hmem.1 h)
      simp only [Φ, Set.indicator_of_notMem hS, Set.indicator_of_notMem hS']
  rw [hΦ_eq]
  have hint : Integrable (fun S => Φ S (S k)) μ := by
    rw [← hΦ_eq]; exact hxi_int.indicator hs_amb
  have hfub := integral_apply_eval_eq_integral_integral
    (fun _ : Fin T => stepMeasure M K_avg D) hΦ_indep hint
  rw [show μ = Measure.pi (fun _ : Fin T => stepMeasure M K_avg D) from rfl, hfub]
  have hinner : ∀ S : SampleSpace T M K_avg Z, ∫ step, Φ S step ∂stepMeasure M K_avg D = 0 := by
    intro S
    by_cases hS : S ∈ s
    · simp only [Φ, Set.indicator_of_mem hS]
      have hmp := measurePreserving_eval (fun _ : Fin M => Measure.pi fun _ : Fin K_avg => D) i
      rw [show stepMeasure M K_avg D = Measure.pi (fun _ : Fin M =>
        Measure.pi fun _ : Fin K_avg => D) from rfl]
      have hg_int : ∀ x, Integrable (fun z => g x z) D := fun x =>
        (memLp_g_at_point_aux hg_meas hLip hg0 x).integrable one_le_two
      have hxb_aesm : AEStronglyMeasurable (xiOfBatch g gradF hKavg (decide (isSync K_loc τ)) τ
          (evalPoint g K_loc hKavg η_fn β_fn γ_fn x₀ S τ i)
          (prevBxIter g K_loc hKavg η_fn β_fn γ_fn x₀ S τ i))
          (Measure.pi fun _ : Fin K_avg => D) := by
        unfold xiOfBatch
        cases decide (isSync K_loc τ)
        · simp only [Bool.false_eq_true, ite_false]
          have hmp0 := measurePreserving_eval (fun _ : Fin K_avg => D) ⟨0, hKavg⟩
          exact (((hmp0.integrable_comp_of_integrable
            ((hg_int _).sub (integrable_const _))).smul _).sub
            ((hmp0.integrable_comp_of_integrable
              ((hg_int _).sub (integrable_const _))).smul _)).aestronglyMeasurable
        · simp only [ite_true]
          exact ((((integrable_finsetSum Finset.univ fun m _ =>
            (measurePreserving_eval (fun _ : Fin K_avg => D) m).integrable_comp_of_integrable
              ((hg_int _).sub (integrable_const _))).smul _).smul _).sub
            (((integrable_finsetSum Finset.univ fun m _ =>
              (measurePreserving_eval (fun _ : Fin K_avg => D) m).integrable_comp_of_integrable
                ((hg_int _).sub (integrable_const _))).smul _).smul _)).aestronglyMeasurable
      rw [integral_comp_measurePreserving hmp hxb_aesm]
      exact integral_worker_xi_zero hg_int hunbiased hKavg (decide (isSync K_loc τ)) τ _ _
    · have h0 : ∀ step : StepSample M K_avg Z, Φ S step = 0 := fun step =>
        Set.indicator_of_notMem hS _
      simp [h0]
  simp [hinner]

/-- Partial sum process `M_n^(i) := ∑_{τ=1}^{min n T} ξ_τ^(i)` for worker `i`. -/
noncomputable def xiPartialSum {T M K_avg : ℕ} (g : E → Z → E) (gradF : E → E) (K_loc : ℕ)
    (hKavg : 0 < K_avg) (η_fn β_fn γ_fn : ℕ → ℝ) (x₀ : E) (i : Fin M) (n : ℕ)
    (S : SampleSpace T M K_avg Z) : E :=
  ∑ τ ∈ Finset.Icc 1 (min n T), xiIter g gradF K_loc hKavg η_fn β_fn γ_fn x₀ S τ i

/-- **Martingale difference property of `{τ v_τ^(i) - (τ - 1) ṽ_{τ-1}^(i)}_τ`
(Lemma E.1, `main.tex:1053`)**: the partial sums `xiPartialSum` form a genuine Mathlib
`MeasureTheory.Martingale` with respect to `coordFiltration`. -/
theorem martingale_xi_partial_sum {T M K_avg : ℕ} {D : Measure Z} [IsProbabilityMeasure D]
    {g : E → Z → E} {gradF : E → E} {L : ℝ≥0} {x₀ : E}
    (hg_meas : Measurable (Function.uncurry g))
    (hLip : ∀ z, LipschitzWith L (fun x => g x z))
    (hLipF : LipschitzWith L gradF)
    (hg0 : MemLp (fun z => g x₀ z) 2 D)
    (hunbiased : ∀ x, ∫ z, g x z ∂D = gradF x)
    (K_loc : ℕ) (hKavg : 0 < K_avg) (η_fn β_fn γ_fn : ℕ → ℝ) (i : Fin M) :
    Martingale (xiPartialSum (T := T) (M := M) (K_avg := K_avg) g gradF K_loc hKavg
      η_fn β_fn γ_fn x₀ i) (coordFiltration T M K_avg Z) (sampleMeasure T M K_avg D) := by
  set μ := sampleMeasure T M K_avg D
  set ℱ := coordFiltration T M K_avg Z
  have hxi_meas : ∀ τ : ℕ, τ ≤ T → Measurable[ℱ τ]
      (fun S : SampleSpace T M K_avg Z => xiIter g gradF K_loc hKavg η_fn β_fn γ_fn x₀ S τ i) := by
    intro τ hτT
    by_cases hτ0 : τ = 0
    · subst hτ0
      have h0 : (fun S : SampleSpace T M K_avg Z =>
          xiIter g gradF K_loc hKavg η_fn β_fn γ_fn x₀ S 0 i) = fun _ => 0 := by
        ext S
        rw [xiIter_eq_sub, vIter_of_out _ _ _ _ _ _ _ _ _ (by simp),
          vTildeIter_of_out _ _ _ _ _ _ _ _ _ (by simp)]
        simp
      rw [h0]; exact measurable_const
    · have hτ1 : 1 ≤ τ := by omega
      have hle : ℱ (τ - 1) ≤ ℱ τ := ℱ.mono (by omega)
      have hm_prev := measurable_coordFiltration_localMixVRRun (T := T) (M := M) (K_avg := K_avg)
        hg_meas K_loc hKavg η_fn β_fn γ_fn x₀ (τ - 1)
      have heval_m : Measurable[ℱ τ] (fun S : SampleSpace T M K_avg Z =>
          evalPoint g K_loc hKavg η_fn β_fn γ_fn x₀ S τ i) := by
        by_cases hsync : isSync K_loc τ
        · simp_rw [evalPoint_of_isSync _ _ _ _ _ _ _ _ hsync, bxAvg_eq_avg, bxIter_eq_run]
          exact ((Finset.measurable_sum Finset.univ fun j _ => hm_prev.2.1 j).const_smul _).mono
            hle le_rfl
        · simp_rw [evalPoint_of_not_isSync _ _ _ _ _ _ _ _ hsync, bxIter_eq_run]
          exact (hm_prev.2.1 i).mono hle le_rfl
      have hprev_m : Measurable[ℱ τ] (fun S : SampleSpace T M K_avg Z =>
          prevBxIter g K_loc hKavg η_fn β_fn γ_fn x₀ S τ i) := (hm_prev.2.2.1 i).mono hle le_rfl
      have hS_m : ∀ k : Fin K_avg, Measurable[ℱ τ]
          (fun S : SampleSpace T M K_avg Z => S ⟨τ - 1, by omega⟩ i k) := fun k =>
        measurable_coordFiltration_sampleEval ⟨τ - 1, by omega⟩ (show τ - 1 < τ by omega) i k
      have hgrad_m : Measurable gradF := hLipF.continuous.measurable
      have hrewrite : (fun S : SampleSpace T M K_avg Z =>
          xiIter g gradF K_loc hKavg η_fn β_fn γ_fn x₀ S τ i) = fun S =>
          xiOfBatch g gradF hKavg (decide (isSync K_loc τ)) τ
            (evalPoint g K_loc hKavg η_fn β_fn γ_fn x₀ S τ i)
            (prevBxIter g K_loc hKavg η_fn β_fn γ_fn x₀ S τ i) (S ⟨τ - 1, by omega⟩ i) := by
        ext S; exact xiIter_eq_xiOfBatch g gradF K_loc hKavg η_fn β_fn γ_fn x₀ S hτ1 hτT i
      rw [hrewrite]
      unfold xiOfBatch
      cases decide (isSync K_loc τ)
      · simp only [Bool.false_eq_true, ite_false]
        exact (((hg_meas.comp (heval_m.prodMk (hS_m ⟨0, hKavg⟩))).sub
          (hgrad_m.comp heval_m)).const_smul _).sub
          (((hg_meas.comp (hprev_m.prodMk (hS_m ⟨0, hKavg⟩))).sub
            (hgrad_m.comp hprev_m)).const_smul _)
      · simp only [ite_true]
        exact (((Finset.measurable_sum Finset.univ fun k _ =>
          (hg_meas.comp (heval_m.prodMk (hS_m k))).sub (hgrad_m.comp heval_m)).const_smul
            _).const_smul _).sub
          (((Finset.measurable_sum Finset.univ fun k _ =>
            (hg_meas.comp (hprev_m.prodMk (hS_m k))).sub (hgrad_m.comp hprev_m)).const_smul
              _).const_smul _)
  have hadap : StronglyAdapted ℱ (xiPartialSum g gradF K_loc hKavg η_fn β_fn γ_fn x₀ i) := by
    intro n
    refine (Finset.measurable_sum (Finset.Icc 1 (min n T)) fun τ hτ => ?_).stronglyMeasurable
    have hτn : τ ≤ n := (Finset.mem_Icc.1 hτ).2.trans (min_le_left _ _)
    have hτT : τ ≤ T := (Finset.mem_Icc.1 hτ).2.trans (min_le_right _ _)
    exact (hxi_meas τ hτT).mono (ℱ.mono hτn) le_rfl
  have hint_all : ∀ n, Integrable
      (xiPartialSum g gradF K_loc hKavg η_fn β_fn γ_fn x₀ i n) μ := fun n =>
    integrable_finsetSum _ fun τ _ =>
      (memLp_iter_quantities (T := T) (M := M) (K_avg := K_avg) (D := D)
        hg_meas hLip hLipF hg0 K_loc hKavg η_fn β_fn γ_fn τ i).2.2.2.2.integrable one_le_two
  refine ⟨hadap, fun m n hmn => ?_⟩
  symm
  refine ae_eq_condExp_of_forall_setIntegral_eq (ℱ.le m) (hint_all n)
    (fun s _ _ => (hint_all m).integrableOn) ?_ (hadap m).aestronglyMeasurable
  intro s hs _
  have hs_amb : MeasurableSet s := ℱ.le m s hs
  have hsub : Finset.Icc 1 (min m T) ⊆ Finset.Icc 1 (min n T) :=
    Finset.Icc_subset_Icc_right (min_le_min_right T hmn)
  have hdiff : ∀ S, xiPartialSum g gradF K_loc hKavg η_fn β_fn γ_fn x₀ i n S -
      xiPartialSum g gradF K_loc hKavg η_fn β_fn γ_fn x₀ i m S =
      ∑ τ ∈ Finset.Icc (min m T + 1) (min n T),
        xiIter g gradF K_loc hKavg η_fn β_fn γ_fn x₀ S τ i := fun S => by
    unfold xiPartialSum
    have hunion : Finset.Icc 1 (min n T) =
        Finset.Icc 1 (min m T) ∪ Finset.Icc (min m T + 1) (min n T) := by
      ext τ; simp only [Finset.mem_Icc, Finset.mem_union]
      have : min m T ≤ min n T := min_le_min_right T hmn
      omega
    have hdisj : Disjoint (Finset.Icc 1 (min m T)) (Finset.Icc (min m T + 1) (min n T)) := by
      rw [Finset.disjoint_left]; intro τ h1 h2; simp only [Finset.mem_Icc] at h1 h2; omega
    rw [hunion, Finset.sum_union hdisj, add_sub_cancel_left]
  have hzero : ∫ S in s,
      (xiPartialSum g gradF K_loc hKavg η_fn β_fn γ_fn x₀ i n S -
        xiPartialSum g gradF K_loc hKavg η_fn β_fn γ_fn x₀ i m S) ∂μ = 0 := by
    simp_rw [hdiff]
    rw [integral_finsetSum]
    · refine Finset.sum_eq_zero fun τ hτ => ?_
      have hτ_lo := (Finset.mem_Icc.1 hτ).1
      have hτ_hi := (Finset.mem_Icc.1 hτ).2
      have hτT : τ ≤ T := hτ_hi.trans (min_le_right _ _)
      have hmτ : m < τ := by
        by_contra h
        have hmT : min m T = T := min_eq_right (by omega)
        omega
      exact setIntegral_xiIter_eq_zero hg_meas hLip hLipF hg0 hunbiased K_loc hKavg
        η_fn β_fn γ_fn hmτ hτT i hs
    · intro τ _
      exact ((memLp_iter_quantities (T := T) (M := M) (K_avg := K_avg) (D := D)
        hg_meas hLip hLipF hg0 K_loc hKavg η_fn β_fn γ_fn τ i).2.2.2.2.integrable
        one_le_two).integrableOn
  rw [integral_sub (hint_all n).integrableOn (hint_all m).integrableOn] at hzero
  exact (sub_eq_zero.1 hzero).symm

/-- Cross-time orthogonality: for `1 ≤ τ₁ < τ₂ ≤ T` and ANY workers `i, j`,
`E⟪ξ_{τ₁}^(i), ξ_{τ₂}^(j)⟫ = 0`. -/
theorem integral_inner_xiIter_eq_zero_of_lt {T M K_avg : ℕ} {D : Measure Z}
    [IsProbabilityMeasure D] {g : E → Z → E} {gradF : E → E} {L : ℝ≥0} {x₀ : E}
    (hg_meas : Measurable (Function.uncurry g))
    (hLip : ∀ z, LipschitzWith L (fun x => g x z))
    (hLipF : LipschitzWith L gradF)
    (hg0 : MemLp (fun z => g x₀ z) 2 D)
    (hunbiased : ∀ x, ∫ z, g x z ∂D = gradF x)
    (K_loc : ℕ) (hKavg : 0 < K_avg) (η_fn β_fn γ_fn : ℕ → ℝ)
    {τ₁ τ₂ : ℕ} (h1 : 1 ≤ τ₁) (hlt : τ₁ < τ₂) (h2 : τ₂ ≤ T) (i j : Fin M) :
    ∫ S, ⟪xiIter g gradF K_loc hKavg η_fn β_fn γ_fn x₀ S τ₁ i,
        xiIter g gradF K_loc hKavg η_fn β_fn γ_fn x₀ S τ₂ j⟫
      ∂sampleMeasure T M K_avg D = 0 := by
  set μ := sampleMeasure T M K_avg D
  have hlp1 := (memLp_iter_quantities (T := T) (M := M) (K_avg := K_avg) (D := D)
    hg_meas hLip hLipF hg0 K_loc hKavg η_fn β_fn γ_fn τ₁ i).2.2.2.2
  have hlp2 := (memLp_iter_quantities (T := T) (M := M) (K_avg := K_avg) (D := D)
    hg_meas hLip hLipF hg0 K_loc hKavg η_fn β_fn γ_fn τ₂ j).2.2.2.2
  have hint : Integrable (fun S => ⟪xiIter g gradF K_loc hKavg η_fn β_fn γ_fn x₀ S τ₁ i,
      xiIter g gradF K_loc hKavg η_fn β_fn γ_fn x₀ S τ₂ j⟫) μ :=
    hlp1.integrable_inner hlp2
  set k : Fin T := ⟨τ₂ - 1, by omega⟩
  set Φ : SampleSpace T M K_avg Z → StepSample M K_avg Z → ℝ := fun S step =>
    ⟪xiIter g gradF K_loc hKavg η_fn β_fn γ_fn x₀ S τ₁ i,
      xiOfBatch g gradF hKavg (decide (isSync K_loc τ₂)) τ₂
        (evalPoint g K_loc hKavg η_fn β_fn γ_fn x₀ S τ₂ j)
        (prevBxIter g K_loc hKavg η_fn β_fn γ_fn x₀ S τ₂ j) (step j)⟫
  have hΦ_eq : (fun S => ⟪xiIter g gradF K_loc hKavg η_fn β_fn γ_fn x₀ S τ₁ i,
      xiIter g gradF K_loc hKavg η_fn β_fn γ_fn x₀ S τ₂ j⟫) = fun S => Φ S (S k) := by
    ext S
    simp only [Φ]
    rw [xiIter_eq_xiOfBatch g gradF K_loc hKavg η_fn β_fn γ_fn x₀ S (by omega) h2 j]
  have hΦ_indep : ∀ S step, Φ (Function.update S k step) = Φ S := by
    intro S step; funext step'
    have hτk : τ₁ ≤ k.1 := by dsimp [k]; omega
    have hk_le : τ₂ - 1 ≤ k.1 := le_rfl
    simp only [Φ,
      xiIter_update_of_lt _ _ _ _ _ _ _ _ _ hτk,
      evalPoint_update_of_le _ _ _ _ _ _ _ _ hk_le,
      prevBxIter_update_of_le _ _ _ _ _ _ _ _ hk_le]
  rw [hΦ_eq]
  have hint' : Integrable (fun S => Φ S (S k)) μ := by rwa [← hΦ_eq]
  rw [show μ = Measure.pi (fun _ : Fin T => stepMeasure M K_avg D) from rfl,
    integral_apply_eval_eq_integral_integral _ hΦ_indep hint']
  have hinner : ∀ S : SampleSpace T M K_avg Z, ∫ step, Φ S step ∂stepMeasure M K_avg D = 0 := by
    intro S
    have hmp := measurePreserving_eval (fun _ : Fin M => Measure.pi fun _ : Fin K_avg => D) j
    rw [show stepMeasure M K_avg D = Measure.pi (fun _ : Fin M =>
      Measure.pi fun _ : Fin K_avg => D) from rfl]
    simp only [Φ]
    have hg_int : ∀ x, Integrable (fun z => g x z) D := fun x =>
      (memLp_g_at_point_aux hg_meas hLip hg0 x).integrable one_le_two
    have hxb_int : Integrable (xiOfBatch g gradF hKavg (decide (isSync K_loc τ₂)) τ₂
        (evalPoint g K_loc hKavg η_fn β_fn γ_fn x₀ S τ₂ j)
        (prevBxIter g K_loc hKavg η_fn β_fn γ_fn x₀ S τ₂ j))
        (Measure.pi fun _ : Fin K_avg => D) := by
      unfold xiOfBatch
      cases decide (isSync K_loc τ₂)
      · simp only [Bool.false_eq_true, ite_false]
        have hmp0 := measurePreserving_eval (fun _ : Fin K_avg => D) ⟨0, hKavg⟩
        exact ((hmp0.integrable_comp_of_integrable ((hg_int _).sub (integrable_const _))).smul
          _).sub ((hmp0.integrable_comp_of_integrable ((hg_int _).sub (integrable_const _))).smul _)
      · simp only [ite_true]
        exact (((integrable_finsetSum Finset.univ fun m _ =>
          (measurePreserving_eval (fun _ : Fin K_avg => D) m).integrable_comp_of_integrable
            ((hg_int _).sub (integrable_const _))).smul _).smul _).sub
          (((integrable_finsetSum Finset.univ fun m _ =>
            (measurePreserving_eval (fun _ : Fin K_avg => D) m).integrable_comp_of_integrable
              ((hg_int _).sub (integrable_const _))).smul _).smul _)
    have hinner_aesm : AEStronglyMeasurable (fun b : Fin K_avg → Z =>
        ⟪xiIter g gradF K_loc hKavg η_fn β_fn γ_fn x₀ S τ₁ i,
          xiOfBatch g gradF hKavg (decide (isSync K_loc τ₂)) τ₂
            (evalPoint g K_loc hKavg η_fn β_fn γ_fn x₀ S τ₂ j)
            (prevBxIter g K_loc hKavg η_fn β_fn γ_fn x₀ S τ₂ j) b⟫)
        (Measure.pi fun _ : Fin K_avg => D) :=
      Continuous.comp_aestronglyMeasurable
        (innerSL ℝ (xiIter g gradF K_loc hKavg η_fn β_fn γ_fn x₀ S τ₁ i)).continuous
        hxb_int.aestronglyMeasurable
    rw [integral_comp_measurePreserving hmp hinner_aesm]
    have hcomm :=
      (innerSL ℝ (xiIter g gradF K_loc hKavg η_fn β_fn γ_fn x₀ S τ₁ i)).integral_comp_comm
        hxb_int
    simp only [innerSL_apply_apply] at hcomm
    rw [hcomm]
    unfold xiOfBatch
    rw [integral_worker_xi_zero hg_int hunbiased hKavg (decide (isSync K_loc τ₂)) τ₂,
      inner_zero_right]
  simp [hinner]

/-- Same-time cross-worker orthogonality: for `1 ≤ τ ≤ T` and `i ≠ j`,
`E⟪ξ_τ^(i), ξ_τ^(j)⟫ = 0`. -/
theorem integral_inner_xiIter_eq_zero_of_ne {T M K_avg : ℕ} {D : Measure Z}
    [IsProbabilityMeasure D] {g : E → Z → E} {gradF : E → E} {L : ℝ≥0} {x₀ : E}
    (hg_meas : Measurable (Function.uncurry g))
    (hLip : ∀ z, LipschitzWith L (fun x => g x z))
    (hLipF : LipschitzWith L gradF)
    (hg0 : MemLp (fun z => g x₀ z) 2 D)
    (hunbiased : ∀ x, ∫ z, g x z ∂D = gradF x)
    (K_loc : ℕ) (hKavg : 0 < K_avg) (η_fn β_fn γ_fn : ℕ → ℝ)
    {τ : ℕ} (h1 : 1 ≤ τ) (h2 : τ ≤ T) {i j : Fin M} (hij : i ≠ j) :
    ∫ S, ⟪xiIter g gradF K_loc hKavg η_fn β_fn γ_fn x₀ S τ i,
        xiIter g gradF K_loc hKavg η_fn β_fn γ_fn x₀ S τ j⟫
      ∂sampleMeasure T M K_avg D = 0 := by
  set μ := sampleMeasure T M K_avg D
  have hlp1 := (memLp_iter_quantities (T := T) (M := M) (K_avg := K_avg) (D := D)
    hg_meas hLip hLipF hg0 K_loc hKavg η_fn β_fn γ_fn τ i).2.2.2.2
  have hlp2 := (memLp_iter_quantities (T := T) (M := M) (K_avg := K_avg) (D := D)
    hg_meas hLip hLipF hg0 K_loc hKavg η_fn β_fn γ_fn τ j).2.2.2.2
  have hint : Integrable (fun S => ⟪xiIter g gradF K_loc hKavg η_fn β_fn γ_fn x₀ S τ i,
      xiIter g gradF K_loc hKavg η_fn β_fn γ_fn x₀ S τ j⟫) μ :=
    hlp1.integrable_inner hlp2
  set k : Fin T := ⟨τ - 1, by omega⟩
  set Φ : SampleSpace T M K_avg Z → StepSample M K_avg Z → ℝ := fun S step =>
    ⟪xiOfBatch g gradF hKavg (decide (isSync K_loc τ)) τ
        (evalPoint g K_loc hKavg η_fn β_fn γ_fn x₀ S τ i)
        (prevBxIter g K_loc hKavg η_fn β_fn γ_fn x₀ S τ i) (step i),
      xiOfBatch g gradF hKavg (decide (isSync K_loc τ)) τ
        (evalPoint g K_loc hKavg η_fn β_fn γ_fn x₀ S τ j)
        (prevBxIter g K_loc hKavg η_fn β_fn γ_fn x₀ S τ j) (step j)⟫
  have hΦ_eq : (fun S => ⟪xiIter g gradF K_loc hKavg η_fn β_fn γ_fn x₀ S τ i,
      xiIter g gradF K_loc hKavg η_fn β_fn γ_fn x₀ S τ j⟫) = fun S => Φ S (S k) := by
    ext S
    simp only [Φ]
    rw [xiIter_eq_xiOfBatch g gradF K_loc hKavg η_fn β_fn γ_fn x₀ S h1 h2 i,
      xiIter_eq_xiOfBatch g gradF K_loc hKavg η_fn β_fn γ_fn x₀ S h1 h2 j]
  have hΦ_indep : ∀ S step, Φ (Function.update S k step) = Φ S := by
    intro S step; funext step'
    have hk_le : τ - 1 ≤ k.1 := le_rfl
    simp only [Φ,
      evalPoint_update_of_le _ _ _ _ _ _ _ _ hk_le,
      prevBxIter_update_of_le _ _ _ _ _ _ _ _ hk_le]
  rw [hΦ_eq]
  have hint' : Integrable (fun S => Φ S (S k)) μ := by rwa [← hΦ_eq]
  rw [show μ = Measure.pi (fun _ : Fin T => stepMeasure M K_avg D) from rfl,
    integral_apply_eval_eq_integral_integral _ hΦ_indep hint']
  have hg_lp : ∀ x, MemLp (fun z => g x z) 2 D := memLp_g_at_point_aux hg_meas hLip hg0
  have hxb_lp : ∀ pt₁ pt₂ : E, MemLp
      (xiOfBatch g gradF hKavg (decide (isSync K_loc τ)) τ pt₁ pt₂) 2
      (Measure.pi fun _ : Fin K_avg => D) := fun pt₁ pt₂ => by
    unfold xiOfBatch
    cases decide (isSync K_loc τ)
    · simp only [Bool.false_eq_true, ite_false]
      have hmp0 := measurePreserving_eval (fun _ : Fin K_avg => D) ⟨0, hKavg⟩
      exact (((hg_lp pt₁).sub (memLp_const _)).comp_measurePreserving hmp0 |>.const_smul _).sub
        (((hg_lp pt₂).sub (memLp_const _)).comp_measurePreserving hmp0 |>.const_smul _)
    · simp only [ite_true]
      exact (((memLp_finsetSum Finset.univ fun m _ =>
        ((hg_lp pt₁).sub (memLp_const _)).comp_measurePreserving
          (measurePreserving_eval (fun _ : Fin K_avg => D) m)).const_smul _).const_smul _).sub
        (((memLp_finsetSum Finset.univ fun m _ =>
          ((hg_lp pt₂).sub (memLp_const _)).comp_measurePreserving
            (measurePreserving_eval (fun _ : Fin K_avg => D) m)).const_smul _).const_smul _)
  have hinner : ∀ S : SampleSpace T M K_avg Z, ∫ step, Φ S step ∂stepMeasure M K_avg D = 0 := by
    intro S
    set Ψ : StepSample M K_avg Z → (Fin K_avg → Z) → ℝ := fun step b =>
      ⟪xiOfBatch g gradF hKavg (decide (isSync K_loc τ)) τ
          (evalPoint g K_loc hKavg η_fn β_fn γ_fn x₀ S τ i)
          (prevBxIter g K_loc hKavg η_fn β_fn γ_fn x₀ S τ i) (step i),
        xiOfBatch g gradF hKavg (decide (isSync K_loc τ)) τ
          (evalPoint g K_loc hKavg η_fn β_fn γ_fn x₀ S τ j)
          (prevBxIter g K_loc hKavg η_fn β_fn γ_fn x₀ S τ j) b⟫
    have hΨ_indep : ∀ step b, Ψ (Function.update step j b) = Ψ step := by
      intro step b; funext b'
      simp only [Ψ, Function.update_of_ne hij]
    have hstep_int : Integrable (fun step => Ψ step (step j)) (stepMeasure M K_avg D) := by
      have h1 : MemLp (fun step : StepSample M K_avg Z =>
          xiOfBatch g gradF hKavg (decide (isSync K_loc τ)) τ
            (evalPoint g K_loc hKavg η_fn β_fn γ_fn x₀ S τ i)
            (prevBxIter g K_loc hKavg η_fn β_fn γ_fn x₀ S τ i) (step i)) 2
          (stepMeasure M K_avg D) :=
        (hxb_lp _ _).comp_measurePreserving
          (measurePreserving_eval (fun _ : Fin M => Measure.pi fun _ : Fin K_avg => D) i)
      have h2 : MemLp (fun step : StepSample M K_avg Z =>
          xiOfBatch g gradF hKavg (decide (isSync K_loc τ)) τ
            (evalPoint g K_loc hKavg η_fn β_fn γ_fn x₀ S τ j)
            (prevBxIter g K_loc hKavg η_fn β_fn γ_fn x₀ S τ j) (step j)) 2
          (stepMeasure M K_avg D) :=
        (hxb_lp _ _).comp_measurePreserving
          (measurePreserving_eval (fun _ : Fin M => Measure.pi fun _ : Fin K_avg => D) j)
      exact h1.integrable_inner h2
    rw [show stepMeasure M K_avg D =
      Measure.pi (fun _ : Fin M => Measure.pi fun _ : Fin K_avg => D) from rfl]
    change ∫ step, Ψ step (step j)
      ∂Measure.pi (fun _ : Fin M => Measure.pi fun _ : Fin K_avg => D) = 0
    rw [integral_apply_eval_eq_integral_integral _ hΨ_indep hstep_int]
    have hzero_b : ∀ step : StepSample M K_avg Z,
        ∫ b, Ψ step b ∂Measure.pi (fun _ : Fin K_avg => D) = 0 := by
      intro step
      have hcomm := (innerSL ℝ (xiOfBatch g gradF hKavg (decide (isSync K_loc τ)) τ
          (evalPoint g K_loc hKavg η_fn β_fn γ_fn x₀ S τ i)
          (prevBxIter g K_loc hKavg η_fn β_fn γ_fn x₀ S τ i) (step i))).integral_comp_comm
        ((hxb_lp (evalPoint g K_loc hKavg η_fn β_fn γ_fn x₀ S τ j)
          (prevBxIter g K_loc hKavg η_fn β_fn γ_fn x₀ S τ j)).integrable one_le_two)
      simp only [innerSL_apply_apply] at hcomm
      change ∫ b, ⟪_, xiOfBatch g gradF hKavg (decide (isSync K_loc τ)) τ _ _ b⟫ ∂_ = 0
      rw [hcomm]
      unfold xiOfBatch
      rw [integral_worker_xi_zero (fun x => (hg_lp x).integrable one_le_two)
        hunbiased hKavg (decide (isSync K_loc τ)) τ, inner_zero_right]
    simp [hzero_b]
  simp [hinner]

/-- **Lemma E.1 (`lem:unroll-error`, `main.tex:1038-1057`)**:
Under `β_t = 1 / t`, for any `1 ≤ t ≤ T` and worker `i`, letting `t₀ := lastSync K_loc t`,
`t² E‖ε_t^(i)‖² = (1 / M²) ∑_j ∑_{τ=1}^{t₀} E‖ξ_τ^(j)‖² + ∑_{τ=t₀+1}^t E‖ξ_τ^(i)‖²`. -/
theorem lemma_unroll_error {T M K_avg : ℕ} (hM : 0 < M) {D : Measure Z} [IsProbabilityMeasure D]
    {g : E → Z → E} {gradF : E → E} {L : ℝ≥0} {x₀ : E}
    (hg_meas : Measurable (Function.uncurry g))
    (hLip : ∀ z, LipschitzWith L (fun x => g x z))
    (hLipF : LipschitzWith L gradF)
    (hg0 : MemLp (fun z => g x₀ z) 2 D)
    (hunbiased : ∀ x, ∫ z, g x z ∂D = gradF x)
    (K_loc : ℕ) (hKavg : 0 < K_avg) (η_fn γ_fn : ℕ → ℝ)
    {t : ℕ} (htT : t ≤ T) (i : Fin M) :
    (t : ℝ) ^ 2 * ∫ S, ‖epsIter g gradF K_loc hKavg η_fn betaSched γ_fn x₀ S t i‖ ^ 2
        ∂sampleMeasure T M K_avg D =
      ((M : ℝ) ^ 2)⁻¹ * ∑ j : Fin M, ∑ τ ∈ Finset.Icc 1 (lastSync K_loc t),
          ∫ S, ‖xiIter g gradF K_loc hKavg η_fn betaSched γ_fn x₀ S τ j‖ ^ 2
            ∂sampleMeasure T M K_avg D +
        ∑ τ ∈ Finset.Icc (lastSync K_loc t + 1) t,
          ∫ S, ‖xiIter g gradF K_loc hKavg η_fn betaSched γ_fn x₀ S τ i‖ ^ 2
            ∂sampleMeasure T M K_avg D := by
  set μ := sampleMeasure T M K_avg D
  set t0 := lastSync K_loc t
  have ht0_le : t0 ≤ t := lastSync_le K_loc t
  -- Write `t • ε_t^(i) = ∑_{τ ∈ Icc 1 t} Y_τ` where `Y_τ = (1/M) ∑_j ξ_τ^(j)` for `τ ≤ t0`
  -- and `Y_τ = ξ_τ^(i)` for `τ > t0`.
  set Y : ℕ → SampleSpace T M K_avg Z → E := fun τ S =>
    if τ ≤ t0 then (M : ℝ)⁻¹ • ∑ j : Fin M, xiIter g gradF K_loc hKavg η_fn betaSched γ_fn x₀ S τ j
    else xiIter g gradF K_loc hKavg η_fn betaSched γ_fn x₀ S τ i
  have hsum_eq : ∀ S,
      (t : ℝ) • epsIter g gradF K_loc hKavg η_fn betaSched γ_fn x₀ S t i =
        ∑ τ ∈ Finset.Icc 1 t, Y τ S := by
    intro S
    rw [lemma_unroll_error_algebra hM g gradF K_loc hKavg η_fn γ_fn x₀ S htT i]
    have hunion : Finset.Icc 1 t = Finset.Icc 1 t0 ∪ Finset.Icc (t0 + 1) t := by
      ext τ; simp only [Finset.mem_Icc, Finset.mem_union]; omega
    have hdisj : Disjoint (Finset.Icc 1 t0) (Finset.Icc (t0 + 1) t) := by
      rw [Finset.disjoint_left]; intro τ h1 h2; simp only [Finset.mem_Icc] at h1 h2; omega
    rw [hunion, Finset.sum_union hdisj]
    congr 1
    · rw [Finset.sum_comm, Finset.smul_sum]
      refine Finset.sum_congr rfl fun τ hτ => ?_
      have hle : τ ≤ t0 := (Finset.mem_Icc.1 hτ).2
      simp [Y, hle]
    · refine Finset.sum_congr rfl fun τ hτ => ?_
      have hgt : ¬ τ ≤ t0 := by have := (Finset.mem_Icc.1 hτ).1; omega
      simp [Y, hgt]
  have hY_lp : ∀ τ, MemLp (Y τ) 2 μ := fun τ => by
    unfold Y
    split_ifs
    · exact (memLp_finsetSum Finset.univ fun j _ =>
        (memLp_iter_quantities (T := T) (M := M) (K_avg := K_avg) (D := D)
          hg_meas hLip hLipF hg0 K_loc hKavg η_fn betaSched γ_fn τ j).2.2.2.2).const_smul _
    · exact (memLp_iter_quantities (T := T) (M := M) (K_avg := K_avg) (D := D)
        hg_meas hLip hLipF hg0 K_loc hKavg η_fn betaSched γ_fn τ i).2.2.2.2
  -- Orthogonality of `Y τ₁` and `Y τ₂` for `τ₁ ≠ τ₂` in `Icc 1 t`
  have hY_ortho : ∀ τ₁ ∈ Finset.Icc 1 t, ∀ τ₂ ∈ Finset.Icc 1 t, τ₁ ≠ τ₂ →
      ∫ S, ⟪Y τ₁ S, Y τ₂ S⟫ ∂μ = 0 := by
    -- Helper for `τ₁ < τ₂`
    have hlt_case : ∀ {a b : ℕ}, 1 ≤ a → a < b → b ≤ T → ∫ S, ⟪Y a S, Y b S⟫ ∂μ = 0 := by
      intro a b ha hab hb
      have hint_pair : ∀ u v : Fin M,
          Integrable (fun S => ⟪xiIter g gradF K_loc hKavg η_fn betaSched γ_fn x₀ S a u,
            xiIter g gradF K_loc hKavg η_fn betaSched γ_fn x₀ S b v⟫) μ := fun u v =>
        (memLp_iter_quantities (T := T) (M := M) (K_avg := K_avg) (D := D)
          hg_meas hLip hLipF hg0 K_loc hKavg η_fn betaSched γ_fn a u).2.2.2.2.integrable_inner
          (memLp_iter_quantities (T := T) (M := M) (K_avg := K_avg) (D := D)
            hg_meas hLip hLipF hg0 K_loc hKavg η_fn betaSched γ_fn b v).2.2.2.2
      unfold Y
      split_ifs
      · simp_rw [real_inner_smul_left, real_inner_smul_right, sum_inner, inner_sum]
        rw [integral_const_mul, integral_const_mul, integral_finsetSum]
        · rw [Finset.sum_eq_zero, mul_zero, mul_zero]
          intro u _
          rw [integral_finsetSum _ fun v _ => hint_pair u v]
          exact Finset.sum_eq_zero fun v _ =>
            integral_inner_xiIter_eq_zero_of_lt hg_meas hLip hLipF hg0 hunbiased K_loc hKavg
              η_fn betaSched γ_fn ha hab hb u v
        · intro u _
          exact integrable_finsetSum _ fun v _ => hint_pair u v
      · simp_rw [real_inner_smul_left, sum_inner]
        rw [integral_const_mul, integral_finsetSum _ fun u _ => hint_pair u i, Finset.sum_eq_zero,
          mul_zero]
        intro u _
        exact integral_inner_xiIter_eq_zero_of_lt hg_meas hLip hLipF hg0 hunbiased K_loc hKavg
          η_fn betaSched γ_fn ha hab hb u i
      · simp_rw [real_inner_smul_right, inner_sum]
        rw [integral_const_mul, integral_finsetSum _ fun v _ => hint_pair i v, Finset.sum_eq_zero,
          mul_zero]
        intro v _
        exact integral_inner_xiIter_eq_zero_of_lt hg_meas hLip hLipF hg0 hunbiased K_loc hKavg
          η_fn betaSched γ_fn ha hab hb i v
      · exact integral_inner_xiIter_eq_zero_of_lt hg_meas hLip hLipF hg0 hunbiased K_loc hKavg
          η_fn betaSched γ_fn ha hab hb i i
    intro τ₁ hτ₁ τ₂ hτ₂ hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hlt_case (Finset.mem_Icc.1 hτ₁).1 hlt ((Finset.mem_Icc.1 hτ₂).2.trans htT)
    · have hcomm : (fun S => ⟪Y τ₁ S, Y τ₂ S⟫) = fun S => ⟪Y τ₂ S, Y τ₁ S⟫ :=
        funext fun S => real_inner_comm _ _
      rw [hcomm]
      exact hlt_case (Finset.mem_Icc.1 hτ₂).1 hgt ((Finset.mem_Icc.1 hτ₁).2.trans htT)
  -- Expand `E‖∑_τ Y_τ‖² = ∑_τ E‖Y_τ‖²`
  have hlhs_eq :
      (t : ℝ) ^ 2 * ∫ S, ‖epsIter g gradF K_loc hKavg η_fn betaSched γ_fn x₀ S t i‖ ^ 2 ∂μ =
        ∫ S, ‖∑ τ ∈ Finset.Icc 1 t, Y τ S‖ ^ 2 ∂μ := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun S => ?_)
    dsimp only
    rw [← hsum_eq S, norm_smul, Real.norm_of_nonneg (Nat.cast_nonneg t), mul_pow]
  have hexp_Y :
      ∫ S, ‖∑ τ ∈ Finset.Icc 1 t, Y τ S‖ ^ 2 ∂μ =
        ∑ τ ∈ Finset.Icc 1 t, ∫ S, ‖Y τ S‖ ^ 2 ∂μ := by
    have hnorm_sum : ∀ S, ‖∑ τ ∈ Finset.Icc 1 t, Y τ S‖ ^ 2 =
        ∑ τ₁ ∈ Finset.Icc 1 t, ∑ τ₂ ∈ Finset.Icc 1 t, ⟪Y τ₁ S, Y τ₂ S⟫ := fun S => by
      rw [← real_inner_self_eq_norm_sq, sum_inner]
      refine Finset.sum_congr rfl fun τ₁ _ => inner_sum _ _ _
    simp_rw [hnorm_sum]
    rw [integral_finsetSum]
    · refine Finset.sum_congr rfl fun τ₁ hτ₁ => ?_
      rw [integral_finsetSum]
      · rw [Finset.sum_eq_single τ₁]
        · simp_rw [real_inner_self_eq_norm_sq]
        · intro τ₂ hτ₂ hne
          exact hY_ortho τ₁ hτ₁ τ₂ hτ₂ (Ne.symm hne)
        · intro habs; exact absurd hτ₁ habs
      · intro τ₂ _; exact (hY_lp τ₁).integrable_inner (hY_lp τ₂)
    · intro τ₁ _
      exact integrable_finsetSum _ fun τ₂ _ => (hY_lp τ₁).integrable_inner (hY_lp τ₂)
  -- Expand `E‖Y_τ‖²` for `τ ≤ t0` using cross-worker orthogonality
  have hY_sync_sq : ∀ τ ∈ Finset.Icc 1 t0,
      ∫ S, ‖Y τ S‖ ^ 2 ∂μ =
        ((M : ℝ) ^ 2)⁻¹ * ∑ j : Fin M,
          ∫ S, ‖xiIter g gradF K_loc hKavg η_fn betaSched γ_fn x₀ S τ j‖ ^ 2 ∂μ := by
    intro τ hτ
    have hτ1 := (Finset.mem_Icc.1 hτ).1
    have hτle := (Finset.mem_Icc.1 hτ).2
    have hτT : τ ≤ T := hτle.trans (ht0_le.trans htT)
    have hnorm : ∀ S, ‖Y τ S‖ ^ 2 = ((M : ℝ) ^ 2)⁻¹ * ∑ u : Fin M, ∑ v : Fin M,
        ⟪xiIter g gradF K_loc hKavg η_fn betaSched γ_fn x₀ S τ u,
          xiIter g gradF K_loc hKavg η_fn betaSched γ_fn x₀ S τ v⟫ := fun S => by
      simp only [Y, hτle, ite_true, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.2 (Nat.cast_nonneg M)),
        mul_pow, inv_pow, ← real_inner_self_eq_norm_sq, sum_inner]
      congr 1
      refine Finset.sum_congr rfl fun u _ => inner_sum _ _ _
    simp_rw [hnorm]
    rw [integral_const_mul, integral_finsetSum]
    · congr 1
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [integral_finsetSum]
      · rw [Finset.sum_eq_single u]
        · simp_rw [real_inner_self_eq_norm_sq]
        · intro v _ hvu
          exact integral_inner_xiIter_eq_zero_of_ne hg_meas hLip hLipF hg0 hunbiased K_loc hKavg
            η_fn betaSched γ_fn hτ1 hτT (Ne.symm hvu)
        · intro h; exact absurd (Finset.mem_univ u) h
      · intro v _
        exact (memLp_iter_quantities (T := T) (M := M) (K_avg := K_avg) (D := D)
          hg_meas hLip hLipF hg0 K_loc hKavg η_fn betaSched γ_fn τ u).2.2.2.2.integrable_inner
          (memLp_iter_quantities (T := T) (M := M) (K_avg := K_avg) (D := D)
            hg_meas hLip hLipF hg0 K_loc hKavg η_fn betaSched γ_fn τ v).2.2.2.2
    · intro u _
      exact integrable_finsetSum _ fun v _ =>
        (memLp_iter_quantities (T := T) (M := M) (K_avg := K_avg) (D := D)
          hg_meas hLip hLipF hg0 K_loc hKavg η_fn betaSched γ_fn τ u).2.2.2.2.integrable_inner
          (memLp_iter_quantities (T := T) (M := M) (K_avg := K_avg) (D := D)
            hg_meas hLip hLipF hg0 K_loc hKavg η_fn betaSched γ_fn τ v).2.2.2.2
  rw [hlhs_eq, hexp_Y]
  have hunion : Finset.Icc 1 t = Finset.Icc 1 t0 ∪ Finset.Icc (t0 + 1) t := by
    ext τ; simp only [Finset.mem_Icc, Finset.mem_union]; omega
  have hdisj : Disjoint (Finset.Icc 1 t0) (Finset.Icc (t0 + 1) t) := by
    rw [Finset.disjoint_left]; intro τ h1 h2; simp only [Finset.mem_Icc] at h1 h2; omega
  rw [hunion, Finset.sum_union hdisj]
  congr 1
  · rw [Finset.sum_congr rfl hY_sync_sq, ← Finset.mul_sum, Finset.sum_comm]
  · refine Finset.sum_congr rfl fun τ hτ => ?_
    have hgt : ¬ τ ≤ t0 := by have := (Finset.mem_Icc.1 hτ).1; omega
    simp [Y, hgt]

end MartingaleAndVariance

end Papers.arxiv_2606_01128
