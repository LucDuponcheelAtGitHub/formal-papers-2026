module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kevin Han Huang, Boris Hanin, "Top Singular
   Value in Sum-Products of Random Matrices", arXiv:2607.04047,
   https://arxiv.org/abs/2607.04047. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_04047.ModerateColdRegime
public import Papers.arxiv_2607_04047.ReductionToREM
public import Papers.arxiv_2607_04047.UltrahighRegime

/-!
# Main Theorems: Fixed-Direction Norm and Top Singular Value Concentration

This module combines the Section 2 reduction to the non-Gaussian random energy model
(`ReductionToREM`) with the ultra-high temperature (`UltrahighRegime`) and moderate-to-cold
temperature (`ModerateColdRegime`) REM concentration bounds to prove the paper's two main theorems
(`thm:pointwise` and `thm:top:Lyapunov`) on the sum-product Gaussian random matrix model, together
with canonical non-vacuity witnesses across all three temperature phases, formalized under standard
Lean axioms.

## Main declarations

* **REM concentration transported to truncated matrix products**:
  `eq_final_ultrahot`, `eq_final_moderate_cold`.
* **Theorem 1 (`thm:pointwise`, fixed 1-dimensional subspace)**:
  `thm_pointwise_ultrahot`, `thm_pointwise_moderate_cold`, `thm_pointwise`.
* **Theorem 2 (`thm:top:Lyapunov`, top singular value / top Lyapunov exponent)**:
  `thm_top_Lyapunov_ultrahot`, `thm_top_Lyapunov_moderate_cold`, `thm_top_Lyapunov`.
* **Intended-domain joint non-vacuity witnesses**:
  `exists_ultrahot_sumProduct_witness`, `exists_high_temp_sumProduct_witness`,
  `exists_low_temp_sumProduct_witness`.

## Source correspondence

* Main statements: `1_intro.tex`.
* Proofs and intermediate restatements: `6_main_proof.tex`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Asymptotics Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators Topology

namespace Papers.arxiv_2607_04047

/-! ### 1. Null-Measurability and Complement Helpers -/

section MeasureHelpers

private lemma measureReal_compl_eq_one_sub_of_nullMeas {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {S : Set Ω} (hS : NullMeasurableSet S P) :
    P.real Sᶜ = 1 - P.real S := by
  rw [measureReal_def, measureReal_def, prob_compl_eq_one_sub₀ hS,
    ENNReal.toReal_sub_of_le (prob_le_one) ENNReal.one_ne_top, ENNReal.toReal_one]

private lemma one_sub_le_measureReal_of_compl_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {S : Set Ω} (hS : NullMeasurableSet S P) {p : ℝ}
    (h : P.real Sᶜ ≤ p) : 1 - p ≤ P.real S := by
  have hc := measureReal_compl_eq_one_sub_of_nullMeas hS
  linarith

private lemma measureReal_union_le_add {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (A B : Set Ω) :
    P.real (A ∪ B) ≤ P.real A + P.real B := by
  rw [measureReal_def, measureReal_def, measureReal_def,
    ← ENNReal.toReal_add (measure_ne_top P A) (measure_ne_top P B)]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨measure_ne_top P A, measure_ne_top P B⟩)
    (measure_union_le A B)

private lemma measureReal_mono_prob {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {A B : Set Ω} (h : A ⊆ B) : P.real A ≤ P.real B := by
  rw [measureReal_def, measureReal_def]
  exact ENNReal.toReal_mono (measure_ne_top P B) (measure_mono h)

private lemma aemeasurable_log_avg_sq_truncProductMatrix {m n N : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {X : Fin m → Fin N → Ω → Matrix (Fin n) (Fin n) ℝ}
    (hX : IsSumProductModel P X) (θ : EuclideanSpace ℝ (Fin n)) :
    AEMeasurable (fun ω ↦ Real.log ((1 / (m : ℝ)) *
      ∑ i : Fin m, ‖matVec (truncProductMatrix X i ω) θ‖ ^ 2)) P := by
  have hterm (i : Fin m) : AEMeasurable (fun ω ↦ ‖matVec (truncProductMatrix X i ω) θ‖ ^ 2) P :=
    ((continuous_norm.measurable.comp (measurable_matVec_left θ)).pow_const 2).comp_aemeasurable
      (hX.aemeasurable_truncProductMatrix i)
  have hsum : AEMeasurable (fun ω ↦ ∑ i : Fin m, ‖matVec (truncProductMatrix X i ω) θ‖ ^ 2) P :=
    Finset.aemeasurable_fun_sum Finset.univ fun i _ ↦ hterm i
  exact Real.measurable_log.comp_aemeasurable (hsum.const_mul _)

private lemma aemeasurable_log_norm_sumProductMatrix {m n N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Fin m → Fin N → Ω → Matrix (Fin n) (Fin n) ℝ}
    (hX : IsSumProductModel P X) (θ : EuclideanSpace ℝ (Fin n)) :
    AEMeasurable (fun ω ↦ Real.log ‖matVec (sumProductMatrix X ω) θ‖) P :=
  (Real.measurable_log.comp (continuous_norm.measurable.comp
    (measurable_matVec_left θ))).comp_aemeasurable hX.aemeasurable_sumProductMatrix

private lemma aemeasurable_log_topSingularValue_sumProductMatrix {m n N : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {X : Fin m → Fin N → Ω → Matrix (Fin n) (Fin n) ℝ}
    (hX : IsSumProductModel P X) :
    AEMeasurable (fun ω ↦ Real.log (topSingularValue (sumProductMatrix X ω))) P :=
  (Real.measurable_log.comp (measurable_topSingularValue n)).comp_aemeasurable
    hX.aemeasurable_sumProductMatrix

end MeasureHelpers

/-! ### 2. Transporting REM Concentration to Truncated Matrix Products (`6_main_proof.tex`) -/

section TransportedREM

/-- **Equation (`eq:final:ultrahot`)**: ultra-high temperature concentration transported from
`remLogPartition` to $\log\big(\frac{1}{m} \sum_{i=1}^m \|X_{i, N-1:1} \theta\|^2\big)$ via the
distributional identity `identDistrib_log_avg_sq_truncProductMatrix_remLogPartition`. -/
theorem eq_final_ultrahot :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
      ∀ {ι : Type*} {l : Filter ι} {m n N : ι → ℕ},
        Tendsto m l atTop → Tendsto n l atTop → Tendsto N l atTop →
        (fun k ↦ remBeta (m k) (n k) (N k)) =o[l] (fun _ ↦ (1 : ℝ)) →
        ∀ᶠ k in l,
          ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
            {X : Fin (m k) → Fin (N k) → Ω → Matrix (Fin (n k)) (Fin (n k)) ℝ},
            IsSumProductModel P X →
            ∀ {θ : EuclideanSpace ℝ (Fin (n k))}, θ ∈ unitSphere (n k) →
              ∀ {ε : ℝ}, ε ∈ Ioo (0 : ℝ) 1 →
                P.real {ω | |Real.log ((1 / (m k : ℝ)) *
                    ∑ i : Fin (m k), ‖matVec (truncProductMatrix X i ω) θ‖ ^ 2) -
                    remBarE (m k) (n k) (N k)| ≥
                  C * (ε / (1 - ε) +
                    remBeta (m k) (n k) (N k) ^ 2 * Real.log (m k : ℝ) / (n k : ℝ))} ≤
                  ε ^ (-2 : ℝ) * Real.exp (-c * Real.log (m k : ℝ)) := by
  obtain ⟨C, c, hC, hc, hprop⟩ := prop_ultrahot
  refine ⟨C, c, hC, hc, fun {ι} {l} {m} {n} {N} hm hn hN hβ ↦ ?_⟩
  filter_upwards [hn.eventually (eventually_ge_atTop 1), hprop hm hn hN hβ] with k hnk hk
  intro Ω _ P X hX θ hθ ε hε
  let Q := iidLogChiSqMeasure (m k) (N k - 1) (n k)
  let Y := canonicalLogChiSq (m k) (N k - 1)
  have hY : IsIIDLogChiSq (n k) Q Y := isIIDLogChiSq_canonicalLogChiSq (m k) (N k - 1) hnk
  have hid := identDistrib_log_avg_sq_truncProductMatrix_remLogPartition hnk hX hY hθ
  set rhs : ℝ := C * (ε / (1 - ε) +
    remBeta (m k) (n k) (N k) ^ 2 * Real.log (m k : ℝ) / (n k : ℝ))
  let S : Set ℝ := {u | |u - remBarE (m k) (n k) (N k)| ≥ rhs}
  have hS : MeasurableSet S :=
    measurableSet_le measurable_const (continuous_abs.measurable.comp (measurable_id.sub_const _))
  have hmeq : P.real {ω | |Real.log ((1 / (m k : ℝ)) *
      ∑ i : Fin (m k), ‖matVec (truncProductMatrix X i ω) θ‖ ^ 2) -
      remBarE (m k) (n k) (N k)| ≥ rhs} =
      Q.real {ω' | |remLogPartition Y ω' - remBarE (m k) (n k) (N k)| ≥ rhs} := by
    simpa only [Measure.real, S, Set.preimage, Set.mem_ofPred_eq] using
      congrArg ENNReal.toReal (hid.measure_mem_eq hS)
  rw [hmeq]
  exact hk hY hε

/-- **Equation (`eq:final:moderate:cold`)**: moderate-to-cold temperature concentration transported
from `remLogPartition` to $\log\big(\frac{1}{m} \sum_{i=1}^m \|X_{i, N-1:1} \theta\|^2\big)$. -/
theorem eq_final_moderate_cold :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
      ∀ {ι : Type*} {l : Filter ι} {m n N : ι → ℕ},
        Tendsto m l atTop → Tendsto n l atTop → Tendsto N l atTop →
        (∃ β₀ : ℝ, 0 < β₀ ∧ ∀ᶠ k in l, β₀ ≤ remBeta (m k) (n k) (N k)) →
        (fun k ↦ Real.log (m k : ℝ)) =o[l] (fun k ↦ (N k : ℝ) ^ ((1 : ℝ) / 3)) →
        (fun k ↦ (N k : ℝ)) =o[l] (fun k ↦ (n k : ℝ) ^ 3) →
        ∀ᶠ k in l,
          ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
            {X : Fin (m k) → Fin (N k) → Ω → Matrix (Fin (n k)) (Fin (n k)) ℝ},
            IsSumProductModel P X →
            ∀ {θ : EuclideanSpace ℝ (Fin (n k))}, θ ∈ unitSphere (n k) →
              ∀ {ε : ℝ}, ε ∈ Ioo (0 : ℝ) 1 →
                P.real {ω | |Real.log ((1 / (m k : ℝ)) *
                    ∑ i : Fin (m k), ‖matVec (truncProductMatrix X i ω) θ‖ ^ 2) -
                    remBarE (m k) (n k) (N k)| /
                    (remBeta (m k) (n k) (N k) ^ 2 * Real.log (m k : ℝ)) >
                  C * (ε / ((1 - ε) * remBeta (m k) (n k) (N k) * Real.log (m k : ℝ)) +
                    1 / (remBeta (m k) (n k) (N k) * Real.log (m k : ℝ) ^ ((1 : ℝ) / 4)))} ≤
                  (1 + ε ^ (-2 : ℝ)) * Real.exp (-c * Real.log (m k : ℝ) ^ ((3 : ℝ) / 4)) := by
  obtain ⟨C, c, hC, hc, hprop⟩ := prop_moderate_cold
  refine ⟨C, c, hC, hc, fun {ι} {l} {m} {n} {N} hm hn hN hβ_lo hmN hNn ↦ ?_⟩
  filter_upwards [hn.eventually (eventually_ge_atTop 1),
    hprop hm hn hN hβ_lo hmN hNn] with k hnk hk
  intro Ω _ P X hX θ hθ ε hε
  let Q := iidLogChiSqMeasure (m k) (N k - 1) (n k)
  let Y := canonicalLogChiSq (m k) (N k - 1)
  have hY : IsIIDLogChiSq (n k) Q Y := isIIDLogChiSq_canonicalLogChiSq (m k) (N k - 1) hnk
  have hid := identDistrib_log_avg_sq_truncProductMatrix_remLogPartition hnk hX hY hθ
  set rhs : ℝ := C * (ε / ((1 - ε) * remBeta (m k) (n k) (N k) * Real.log (m k : ℝ)) +
    1 / (remBeta (m k) (n k) (N k) * Real.log (m k : ℝ) ^ ((1 : ℝ) / 4)))
  let S : Set ℝ := {u | |u - remBarE (m k) (n k) (N k)| /
    (remBeta (m k) (n k) (N k) ^ 2 * Real.log (m k : ℝ)) > rhs}
  have hS : MeasurableSet S :=
    measurableSet_lt measurable_const
      ((continuous_abs.measurable.comp (measurable_id.sub_const _)).div_const _)
  have hmeq : P.real {ω | |Real.log ((1 / (m k : ℝ)) *
      ∑ i : Fin (m k), ‖matVec (truncProductMatrix X i ω) θ‖ ^ 2) -
      remBarE (m k) (n k) (N k)| /
      (remBeta (m k) (n k) (N k) ^ 2 * Real.log (m k : ℝ)) > rhs} =
      Q.real {ω' | |remLogPartition Y ω' - remBarE (m k) (n k) (N k)| /
        (remBeta (m k) (n k) (N k) ^ 2 * Real.log (m k : ℝ)) > rhs} := by
    simpa only [Measure.real, S, Set.preimage, Set.mem_ofPred_eq] using
      congrArg ENNReal.toReal (hid.measure_mem_eq hS)
  rw [hmeq]
  exact hk hY hε

end TransportedREM

/-! ### 3. Theorem 1 (`thm:pointwise`): Fixed 1-Dimensional Subspace -/

section Theorem1Pointwise

/-- **Theorem 1 (`thm:pointwise`), Part (i) (ultra-high temperature $\beta = o(1)$)**:
with universal constants $c, C > 0$, eventually for every $\theta \in \mathcal{S}^{n-1}$ and
$\varepsilon \in (0, 1)$, $|\log \|X \theta\| - Z| \le C(\frac{\varepsilon}{1 - \varepsilon} +
\frac{\beta^2 \log m}{n})$ holds with probability at least
$1 - \varepsilon^{-2} e^{-c \log m} - 2 e^{-c n \varepsilon^2}$. -/
theorem thm_pointwise_ultrahot :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ {ι : Type*} {l : Filter ι} {m n N : ι → ℕ},
        Tendsto m l atTop → Tendsto n l atTop → Tendsto N l atTop →
        (fun k ↦ remBeta (m k) (n k) (N k)) =o[l] (fun _ ↦ (1 : ℝ)) →
        ∀ᶠ k in l,
          ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
            {X : Fin (m k) → Fin (N k) → Ω → Matrix (Fin (n k)) (Fin (n k)) ℝ},
            IsSumProductModel P X →
            ∀ {θ : EuclideanSpace ℝ (Fin (n k))}, θ ∈ unitSphere (n k) →
              ∀ {ε : ℝ}, ε ∈ Ioo (0 : ℝ) 1 →
                1 - ε ^ (-2 : ℝ) * Real.exp (-c * Real.log (m k : ℝ)) -
                    2 * Real.exp (-c * (n k : ℝ) * ε ^ 2) ≤
                  P.real {ω | |Real.log ‖matVec (sumProductMatrix X ω) θ‖ -
                      remLimitZ (m k) (n k) (N k)| ≤
                    C * (ε / (1 - ε) +
                      remBeta (m k) (n k) (N k) ^ 2 * Real.log (m k : ℝ) / (n k : ℝ))} := by
  obtain ⟨C_u, c_u, hC_u, hc_u, hu⟩ := eq_final_ultrahot
  let c : ℝ := min c_u (1 / 8)
  let C : ℝ := (C_u + 1) / 2
  refine ⟨c, C, lt_min hc_u (by norm_num), by positivity, fun {ι} {l} {m} {n} {N} hm hn hN hβ ↦ ?_⟩
  filter_upwards [hm.eventually (eventually_ge_atTop 2), hn.eventually (eventually_ge_atTop 1),
    hN.eventually (eventually_ge_atTop 2), hu hm hn hN hβ] with k hmk hnk hNk huk
  intro Ω _ P X hX θ hθ ε hε
  let _ : IsProbabilityMeasure P := hX.isProbabilityMeasure
  have hθ_ne : θ ≠ 0 := ne_zero_of_mem_unitSphere hθ
  set avg : Ω → ℝ := fun ω ↦ Real.log ((1 / (m k : ℝ)) *
    ∑ i : Fin (m k), ‖matVec (truncProductMatrix X i ω) θ‖ ^ 2)
  set err_u : ℝ := C_u * (ε / (1 - ε) +
    remBeta (m k) (n k) (N k) ^ 2 * Real.log (m k : ℝ) / (n k : ℝ))
  set err_hw : ℝ := ε / (2 * (1 - ε))
  set err_tot : ℝ := C * (ε / (1 - ε) +
    remBeta (m k) (n k) (N k) ^ 2 * Real.log (m k : ℝ) / (n k : ℝ))
  set S : Set Ω := {ω | |Real.log ‖matVec (sumProductMatrix X ω) θ‖ -
    remLimitZ (m k) (n k) (N k)| ≤ err_tot}
  have hS_null : NullMeasurableSet S P :=
    (continuous_abs.measurable.comp_aemeasurable
      ((aemeasurable_log_norm_sumProductMatrix hX θ).sub aemeasurable_const)).nullMeasurable
        measurableSet_Iic
  have hcompl_sub : Sᶜ ⊆
      {ω | |avg ω - remBarE (m k) (n k) (N k)| ≥ err_u} ∪
      {ω | |Real.log ‖matVec (sumProductMatrix X ω) θ‖ - (1 / 2 : ℝ) * avg ω| ≥ err_hw} := by
    intro ω hω
    by_contra hnot
    rw [mem_union, not_or] at hnot
    obtain ⟨h1, h2⟩ := hnot
    simp only [mem_ofPred_eq, not_le] at h1 h2
    have hZ : remBarE (m k) (n k) (N k) = 2 * remLimitZ (m k) (n k) (N k) :=
      remBarE_eq_two_mul_remLimitZ (m k) (n k) (N k)
    have htri : |Real.log ‖matVec (sumProductMatrix X ω) θ‖ - remLimitZ (m k) (n k) (N k)| ≤
        |Real.log ‖matVec (sumProductMatrix X ω) θ‖ - (1 / 2 : ℝ) * avg ω| +
        |(1 / 2 : ℝ) * avg ω - remLimitZ (m k) (n k) (N k)| := abs_sub_le _ _ _
    have hhalf : |(1 / 2 : ℝ) * avg ω - remLimitZ (m k) (n k) (N k)| =
        (1 / 2 : ℝ) * |avg ω - remBarE (m k) (n k) (N k)| := by
      rw [hZ, show (1 / 2 : ℝ) * avg ω - remLimitZ (m k) (n k) (N k) =
        (1 / 2 : ℝ) * (avg ω - 2 * remLimitZ (m k) (n k) (N k)) by ring,
        abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    have hlog_nn : 0 ≤ Real.log (m k : ℝ) :=
      Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ m k))
    have hterm_nn : 0 ≤ remBeta (m k) (n k) (N k) ^ 2 * Real.log (m k : ℝ) / (n k : ℝ) := by
      positivity
    have h1ε_ne : 1 - ε ≠ 0 := (sub_pos.mpr hε.2).ne'
    have hhw_eq : err_hw = (1 / 2 : ℝ) * (ε / (1 - ε)) := by
      dsimp only [err_hw]; field_simp [h1ε_ne]
    have hle : |Real.log ‖matVec (sumProductMatrix X ω) θ‖ - remLimitZ (m k) (n k) (N k)| ≤
        err_tot := by
      dsimp only [err_tot, C, err_u] at h1 ⊢
      linarith [htri, hhalf, hhw_eq, hterm_nn]
    exact hω hle
  have h1_bd := huk hX hθ hε
  have h2_bd := cor_log_Hanson_Wright_explicit (by omega) hnk (by omega) hX hε hθ_ne
  have hc_u_le : Real.exp (-c_u * Real.log (m k : ℝ)) ≤ Real.exp (-c * Real.log (m k : ℝ)) := by
    have hlog_nn : 0 ≤ Real.log (m k : ℝ) :=
      Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ m k))
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_left _ _)) hlog_nn)
  have hc_hw_le : Real.exp (-(1 / 8 : ℝ) * (n k : ℝ) * ε ^ 2) ≤
      Real.exp (-c * (n k : ℝ) * ε ^ 2) := by
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_right _ _)) (Nat.cast_nonneg _))
      (sq_nonneg _))
  have hbad_le : P.real Sᶜ ≤ ε ^ (-2 : ℝ) * Real.exp (-c * Real.log (m k : ℝ)) +
      2 * Real.exp (-c * (n k : ℝ) * ε ^ 2) := by
    calc
      P.real Sᶜ ≤ P.real ({ω | |avg ω - remBarE (m k) (n k) (N k)| ≥ err_u} ∪
          {ω | |Real.log ‖matVec (sumProductMatrix X ω) θ‖ - (1 / 2 : ℝ) * avg ω| ≥ err_hw}) :=
        measureReal_mono_prob hcompl_sub
      _ ≤ P.real {ω | |avg ω - remBarE (m k) (n k) (N k)| ≥ err_u} +
          P.real {ω | |Real.log ‖matVec (sumProductMatrix X ω) θ‖ -
            (1 / 2 : ℝ) * avg ω| ≥ err_hw} :=
        measureReal_union_le_add _ _
      _ ≤ ε ^ (-2 : ℝ) * Real.exp (-c_u * Real.log (m k : ℝ)) +
          2 * Real.exp (-(1 / 8 : ℝ) * (n k : ℝ) * ε ^ 2) := add_le_add h1_bd h2_bd
      _ ≤ ε ^ (-2 : ℝ) * Real.exp (-c * Real.log (m k : ℝ)) +
          2 * Real.exp (-c * (n k : ℝ) * ε ^ 2) :=
        add_le_add (mul_le_mul_of_nonneg_left hc_u_le (rpow_nonneg hε.1.le _))
          (mul_le_mul_of_nonneg_left hc_hw_le (by norm_num))
  have hgood := one_sub_le_measureReal_of_compl_le hS_null hbad_le
  linarith

/-- **Theorem 1 (`thm:pointwise`), Part (ii)** (moderate-to-cold temperature $\beta = \Omega(1)$):
with universal constants $c, C > 0$ (independent of the lower bound $\beta_0$),
eventually for every $\theta \in \mathcal{S}^{n-1}$ and $\varepsilon \in (0, 1)$,
$\frac{1}{\beta^2 \log m} |\log \|X \theta\| - Z| \le C(\frac{\varepsilon}{(1 - \varepsilon)
\beta \log m} + \frac{1}{\beta (\log m)^{1/4}})$ holds with probability at least
$1 - (1 + \varepsilon^{-2}) e^{-c (\log m)^{3/4}} - 2 e^{-c n \varepsilon^2}$. -/
theorem thm_pointwise_moderate_cold :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ {ι : Type*} {l : Filter ι} {m n N : ι → ℕ},
        Tendsto m l atTop → Tendsto n l atTop → Tendsto N l atTop →
        (∃ β₀ : ℝ, 0 < β₀ ∧ ∀ᶠ k in l, β₀ ≤ remBeta (m k) (n k) (N k)) →
        (fun k ↦ Real.log (m k : ℝ)) =o[l] (fun k ↦ (N k : ℝ) ^ ((1 : ℝ) / 3)) →
        (fun k ↦ (N k : ℝ)) =o[l] (fun k ↦ (n k : ℝ) ^ 3) →
        ∀ᶠ k in l,
          ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
            {X : Fin (m k) → Fin (N k) → Ω → Matrix (Fin (n k)) (Fin (n k)) ℝ},
            IsSumProductModel P X →
            ∀ {θ : EuclideanSpace ℝ (Fin (n k))}, θ ∈ unitSphere (n k) →
              ∀ {ε : ℝ}, ε ∈ Ioo (0 : ℝ) 1 →
                1 - (1 + ε ^ (-2 : ℝ)) * Real.exp (-c * Real.log (m k : ℝ) ^ ((3 : ℝ) / 4)) -
                    2 * Real.exp (-c * (n k : ℝ) * ε ^ 2) ≤
                  P.real {ω | (1 / (remBeta (m k) (n k) (N k) ^ 2 * Real.log (m k : ℝ))) *
                      |Real.log ‖matVec (sumProductMatrix X ω) θ‖ -
                        remLimitZ (m k) (n k) (N k)| ≤
                    C * (ε / ((1 - ε) * remBeta (m k) (n k) (N k) * Real.log (m k : ℝ)) +
                      1 / (remBeta (m k) (n k) (N k) *
                        Real.log (m k : ℝ) ^ ((1 : ℝ) / 4)))} := by
  obtain ⟨C_m, c_m, hC_m, hc_m, hm_prop⟩ := eq_final_moderate_cold
  let c : ℝ := min c_m (1 / 32)
  let C : ℝ := C_m / 2 + 1
  refine ⟨c, C, lt_min hc_m (by norm_num), by positivity,
    fun {ι} {l} {m} {n} {N} hm hn hN hβ_lo hmN hNn ↦ ?_⟩
  obtain ⟨β₀, hβ₀, hβ_ev⟩ := hβ_lo
  have hlog34_top : Tendsto (fun k ↦ Real.log (m k : ℝ) ^ ((3 : ℝ) / 4)) l atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 3 / 4)).comp
      (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp hm))
  filter_upwards [hm.eventually (eventually_ge_atTop 2), hn.eventually (eventually_ge_atTop 1),
    hN.eventually (eventually_ge_atTop 2), hβ_ev,
    hlog34_top.eventually (eventually_ge_atTop (1 / (2 * β₀))),
    hm_prop hm hn hN ⟨β₀, hβ₀, hβ_ev⟩ hmN hNn] with k hmk hnk hNk hβk hlog34k hmk_prop
  intro Ω _ P X hX θ hθ ε hε
  let _ : IsProbabilityMeasure P := hX.isProbabilityMeasure
  have hθ_ne : θ ≠ 0 := ne_zero_of_mem_unitSphere hθ
  have hlog_pos : 0 < Real.log (m k : ℝ) := Real.log_pos (by exact_mod_cast hmk)
  have hβ_pos : 0 < remBeta (m k) (n k) (N k) := lt_of_lt_of_le hβ₀ hβk
  have hden_pos : 0 < remBeta (m k) (n k) (N k) ^ 2 * Real.log (m k : ℝ) := by positivity
  set avg : Ω → ℝ := fun ω ↦ Real.log ((1 / (m k : ℝ)) *
    ∑ i : Fin (m k), ‖matVec (truncProductMatrix X i ω) θ‖ ^ 2)
  set err_m : ℝ := C_m * (ε / ((1 - ε) * remBeta (m k) (n k) (N k) * Real.log (m k : ℝ)) +
    1 / (remBeta (m k) (n k) (N k) * Real.log (m k : ℝ) ^ ((1 : ℝ) / 4)))
  set ε' : ℝ := ε / 2
  have hε' : ε' ∈ Ioo (0 : ℝ) 1 := ⟨by dsimp only [ε']; linarith [hε.1],
    by dsimp only [ε']; linarith [hε.2]⟩
  set err_hw : ℝ := ε' / (2 * (1 - ε'))
  set err_tot : ℝ := C * (ε / ((1 - ε) * remBeta (m k) (n k) (N k) * Real.log (m k : ℝ)) +
    1 / (remBeta (m k) (n k) (N k) * Real.log (m k : ℝ) ^ ((1 : ℝ) / 4)))
  set S : Set Ω := {ω | (1 / (remBeta (m k) (n k) (N k) ^ 2 * Real.log (m k : ℝ))) *
    |Real.log ‖matVec (sumProductMatrix X ω) θ‖ - remLimitZ (m k) (n k) (N k)| ≤ err_tot}
  have hS_null : NullMeasurableSet S P :=
    ((continuous_abs.measurable.comp_aemeasurable
      ((aemeasurable_log_norm_sumProductMatrix hX θ).sub aemeasurable_const)).const_mul
        _).nullMeasurable measurableSet_Iic
  have hhw_le_half : err_hw ≤ 1 / 2 := by
    dsimp only [err_hw, ε']
    rw [div_le_div_iff₀ (by linarith [hε.2]) (by norm_num : (0 : ℝ) < 2)]
    linarith [hε.2]
  have hhw_scaled : err_hw / (remBeta (m k) (n k) (N k) ^ 2 * Real.log (m k : ℝ)) ≤
      1 / (remBeta (m k) (n k) (N k) * Real.log (m k : ℝ) ^ ((1 : ℝ) / 4)) := by
    have hlog_split : Real.log (m k : ℝ) =
        Real.log (m k : ℝ) ^ ((3 : ℝ) / 4) * Real.log (m k : ℝ) ^ ((1 : ℝ) / 4) := by
      rw [← Real.rpow_add hlog_pos]; norm_num
    have h2βL : 1 ≤ 2 * remBeta (m k) (n k) (N k) * Real.log (m k : ℝ) ^ ((3 : ℝ) / 4) := by
      have h1 : 1 ≤ 2 * β₀ * Real.log (m k : ℝ) ^ ((3 : ℝ) / 4) := by
        have := mul_le_mul_of_nonneg_left hlog34k (by positivity : 0 ≤ 2 * β₀)
        rwa [mul_one_div_cancel (by positivity : 2 * β₀ ≠ 0)] at this
      exact h1.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hβk (by norm_num)) (rpow_nonneg hlog_pos.le _))
    calc
      err_hw / (remBeta (m k) (n k) (N k) ^ 2 * Real.log (m k : ℝ))
          ≤ (1 / 2 : ℝ) / (remBeta (m k) (n k) (N k) ^ 2 * Real.log (m k : ℝ)) :=
            div_le_div_of_nonneg_right hhw_le_half hden_pos.le
      _ ≤ 1 / (remBeta (m k) (n k) (N k) * Real.log (m k : ℝ) ^ ((1 : ℝ) / 4)) := by
            have hden_eq : remBeta (m k) (n k) (N k) ^ 2 * Real.log (m k : ℝ) =
                (remBeta (m k) (n k) (N k) * Real.log (m k : ℝ) ^ ((3 : ℝ) / 4)) *
                  (remBeta (m k) (n k) (N k) * Real.log (m k : ℝ) ^ ((1 : ℝ) / 4)) := by
              conv_lhs => rw [hlog_split]
              ring
            rw [div_le_div_iff₀ hden_pos (by positivity), hden_eq]
            have hfac_pos : 0 < remBeta (m k) (n k) (N k) *
                Real.log (m k : ℝ) ^ ((1 : ℝ) / 4) := by positivity
            nlinarith
  have hcompl_sub : Sᶜ ⊆
      {ω | |avg ω - remBarE (m k) (n k) (N k)| /
          (remBeta (m k) (n k) (N k) ^ 2 * Real.log (m k : ℝ)) > err_m} ∪
      {ω | |Real.log ‖matVec (sumProductMatrix X ω) θ‖ - (1 / 2 : ℝ) * avg ω| ≥ err_hw} := by
    intro ω hω
    by_contra hnot
    rw [mem_union, not_or] at hnot
    obtain ⟨h1, h2⟩ := hnot
    simp only [mem_ofPred_eq, not_lt, not_le] at h1 h2
    have hZ : remBarE (m k) (n k) (N k) = 2 * remLimitZ (m k) (n k) (N k) :=
      remBarE_eq_two_mul_remLimitZ (m k) (n k) (N k)
    have htri : |Real.log ‖matVec (sumProductMatrix X ω) θ‖ - remLimitZ (m k) (n k) (N k)| ≤
        |Real.log ‖matVec (sumProductMatrix X ω) θ‖ - (1 / 2 : ℝ) * avg ω| +
        (1 / 2 : ℝ) * |avg ω - remBarE (m k) (n k) (N k)| := by
      have hhalf : |(1 / 2 : ℝ) * avg ω - remLimitZ (m k) (n k) (N k)| =
          (1 / 2 : ℝ) * |avg ω - remBarE (m k) (n k) (N k)| := by
        rw [hZ, show (1 / 2 : ℝ) * avg ω - remLimitZ (m k) (n k) (N k) =
          (1 / 2 : ℝ) * (avg ω - 2 * remLimitZ (m k) (n k) (N k)) by ring,
          abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      linarith [abs_sub_le (Real.log ‖matVec (sumProductMatrix X ω) θ‖) ((1 / 2 : ℝ) * avg ω)
        (remLimitZ (m k) (n k) (N k))]
    have hterm1_nn : 0 ≤ ε / ((1 - ε) * remBeta (m k) (n k) (N k) * Real.log (m k : ℝ)) := by
      have hε_pos : 0 < ε := hε.1
      have h1ε : 0 < 1 - ε := sub_pos.mpr hε.2
      positivity
    have hle : (1 / (remBeta (m k) (n k) (N k) ^ 2 * Real.log (m k : ℝ))) *
        |Real.log ‖matVec (sumProductMatrix X ω) θ‖ - remLimitZ (m k) (n k) (N k)| ≤ err_tot := by
      calc
        (1 / (remBeta (m k) (n k) (N k) ^ 2 * Real.log (m k : ℝ))) *
            |Real.log ‖matVec (sumProductMatrix X ω) θ‖ - remLimitZ (m k) (n k) (N k)|
            ≤ (1 / (remBeta (m k) (n k) (N k) ^ 2 * Real.log (m k : ℝ))) *
              (|Real.log ‖matVec (sumProductMatrix X ω) θ‖ - (1 / 2 : ℝ) * avg ω| +
                (1 / 2 : ℝ) * |avg ω - remBarE (m k) (n k) (N k)|) :=
              mul_le_mul_of_nonneg_left htri (by positivity)
        _ = |Real.log ‖matVec (sumProductMatrix X ω) θ‖ - (1 / 2 : ℝ) * avg ω| /
              (remBeta (m k) (n k) (N k) ^ 2 * Real.log (m k : ℝ)) +
            (1 / 2 : ℝ) * (|avg ω - remBarE (m k) (n k) (N k)| /
              (remBeta (m k) (n k) (N k) ^ 2 * Real.log (m k : ℝ))) := by ring
        _ ≤ err_hw / (remBeta (m k) (n k) (N k) ^ 2 * Real.log (m k : ℝ)) +
              (1 / 2 : ℝ) * err_m :=
            add_le_add (div_le_div_of_nonneg_right h2.le hden_pos.le)
              (mul_le_mul_of_nonneg_left h1 (by norm_num))
        _ ≤ 1 / (remBeta (m k) (n k) (N k) * Real.log (m k : ℝ) ^ ((1 : ℝ) / 4)) +
              (1 / 2 : ℝ) * err_m := add_le_add hhw_scaled le_rfl
        _ ≤ err_tot := by dsimp only [err_tot, err_m, C]; linarith [hterm1_nn]
    exact hω hle
  have h1_bd := hmk_prop hX hθ hε
  have h2_bd := cor_log_Hanson_Wright_explicit (by omega) hnk (by omega) hX hε' hθ_ne
  have h2_bd' : P.real {ω | |Real.log ‖matVec (sumProductMatrix X ω) θ‖ -
      (1 / 2 : ℝ) * avg ω| ≥ err_hw} ≤ 2 * Real.exp (-c * (n k : ℝ) * ε ^ 2) := by
    refine h2_bd.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num))
    have heq : -(1 / 8 : ℝ) * (n k : ℝ) * ε' ^ 2 = -(1 / 32 : ℝ) * (n k : ℝ) * ε ^ 2 := by
      dsimp only [ε']; ring
    rw [heq]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_right _ _)) (Nat.cast_nonneg _))
      (sq_nonneg _)
  have hc_m_le : Real.exp (-c_m * Real.log (m k : ℝ) ^ ((3 : ℝ) / 4)) ≤
      Real.exp (-c * Real.log (m k : ℝ) ^ ((3 : ℝ) / 4)) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_left _ _))
      (rpow_nonneg hlog_pos.le _))
  have hbad_le : P.real Sᶜ ≤
      (1 + ε ^ (-2 : ℝ)) * Real.exp (-c * Real.log (m k : ℝ) ^ ((3 : ℝ) / 4)) +
        2 * Real.exp (-c * (n k : ℝ) * ε ^ 2) := by
    have h1p : 0 ≤ 1 + ε ^ (-2 : ℝ) := add_nonneg zero_le_one (rpow_nonneg hε.1.le _)
    calc
      P.real Sᶜ ≤ P.real ({ω | |avg ω - remBarE (m k) (n k) (N k)| /
              (remBeta (m k) (n k) (N k) ^ 2 * Real.log (m k : ℝ)) > err_m} ∪
          {ω | |Real.log ‖matVec (sumProductMatrix X ω) θ‖ - (1 / 2 : ℝ) * avg ω| ≥ err_hw}) :=
        measureReal_mono_prob hcompl_sub
      _ ≤ P.real {ω | |avg ω - remBarE (m k) (n k) (N k)| /
              (remBeta (m k) (n k) (N k) ^ 2 * Real.log (m k : ℝ)) > err_m} +
          P.real {ω | |Real.log ‖matVec (sumProductMatrix X ω) θ‖ -
            (1 / 2 : ℝ) * avg ω| ≥ err_hw} :=
        measureReal_union_le_add _ _
      _ ≤ (1 + ε ^ (-2 : ℝ)) * Real.exp (-c_m * Real.log (m k : ℝ) ^ ((3 : ℝ) / 4)) +
          2 * Real.exp (-c * (n k : ℝ) * ε ^ 2) := add_le_add h1_bd h2_bd'
      _ ≤ (1 + ε ^ (-2 : ℝ)) * Real.exp (-c * Real.log (m k : ℝ) ^ ((3 : ℝ) / 4)) +
          2 * Real.exp (-c * (n k : ℝ) * ε ^ 2) :=
        add_le_add (mul_le_mul_of_nonneg_left hc_m_le h1p) le_rfl
  have hgood := one_sub_le_measureReal_of_compl_le hS_null hbad_le
  linarith

/-- **Theorem 1 (`thm:pointwise`, Effect of $X$ on a fixed 1-dimensional subspace)**:
there exist universal constants $c, C > 0$ jointly governing both the ultra-high temperature regime
($\beta = o(1)$) and the moderate-to-cold temperature regime ($\beta = \Omega(1)$,
$\log m = o(N^{1/3})$, $N = o(n^3)$). -/
theorem thm_pointwise :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      (∀ {ι : Type*} {l : Filter ι} {m n N : ι → ℕ},
        Tendsto m l atTop → Tendsto n l atTop → Tendsto N l atTop →
        (fun k ↦ remBeta (m k) (n k) (N k)) =o[l] (fun _ ↦ (1 : ℝ)) →
        ∀ᶠ k in l,
          ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
            {X : Fin (m k) → Fin (N k) → Ω → Matrix (Fin (n k)) (Fin (n k)) ℝ},
            IsSumProductModel P X →
            ∀ {θ : EuclideanSpace ℝ (Fin (n k))}, θ ∈ unitSphere (n k) →
              ∀ {ε : ℝ}, ε ∈ Ioo (0 : ℝ) 1 →
                1 - ε ^ (-2 : ℝ) * Real.exp (-c * Real.log (m k : ℝ)) -
                    2 * Real.exp (-c * (n k : ℝ) * ε ^ 2) ≤
                  P.real {ω | |Real.log ‖matVec (sumProductMatrix X ω) θ‖ -
                      remLimitZ (m k) (n k) (N k)| ≤
                    C * (ε / (1 - ε) +
                      remBeta (m k) (n k) (N k) ^ 2 * Real.log (m k : ℝ) / (n k : ℝ))}) ∧
      (∀ {ι : Type*} {l : Filter ι} {m n N : ι → ℕ},
        Tendsto m l atTop → Tendsto n l atTop → Tendsto N l atTop →
        (∃ β₀ : ℝ, 0 < β₀ ∧ ∀ᶠ k in l, β₀ ≤ remBeta (m k) (n k) (N k)) →
        (fun k ↦ Real.log (m k : ℝ)) =o[l] (fun k ↦ (N k : ℝ) ^ ((1 : ℝ) / 3)) →
        (fun k ↦ (N k : ℝ)) =o[l] (fun k ↦ (n k : ℝ) ^ 3) →
        ∀ᶠ k in l,
          ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
            {X : Fin (m k) → Fin (N k) → Ω → Matrix (Fin (n k)) (Fin (n k)) ℝ},
            IsSumProductModel P X →
            ∀ {θ : EuclideanSpace ℝ (Fin (n k))}, θ ∈ unitSphere (n k) →
              ∀ {ε : ℝ}, ε ∈ Ioo (0 : ℝ) 1 →
                1 - (1 + ε ^ (-2 : ℝ)) * Real.exp (-c * Real.log (m k : ℝ) ^ ((3 : ℝ) / 4)) -
                    2 * Real.exp (-c * (n k : ℝ) * ε ^ 2) ≤
                  P.real {ω | (1 / (remBeta (m k) (n k) (N k) ^ 2 * Real.log (m k : ℝ))) *
                      |Real.log ‖matVec (sumProductMatrix X ω) θ‖ -
                        remLimitZ (m k) (n k) (N k)| ≤
                    C * (ε / ((1 - ε) * remBeta (m k) (n k) (N k) * Real.log (m k : ℝ)) +
                      1 / (remBeta (m k) (n k) (N k) *
                        Real.log (m k : ℝ) ^ ((1 : ℝ) / 4)))}) := by
  obtain ⟨c₁, C₁, hc₁, hC₁, h1⟩ := thm_pointwise_ultrahot
  obtain ⟨c₂, C₂, hc₂, hC₂, h2⟩ := thm_pointwise_moderate_cold
  refine ⟨min c₁ c₂, max C₁ C₂, lt_min hc₁ hc₂, lt_of_lt_of_le hC₁ (le_max_left _ _), ?_, ?_⟩
  · intro ι l m n N hm hn hN hβ
    filter_upwards [hm.eventually (eventually_ge_atTop 2), h1 hm hn hN hβ] with k hmk hk
    intro Ω _ P X hX θ hθ ε hε
    let _ : IsProbabilityMeasure P := hX.isProbabilityMeasure
    have hlog_nn : 0 ≤ Real.log (m k : ℝ) :=
      Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ m k))
    have hterm_nn : 0 ≤ ε / (1 - ε) +
        remBeta (m k) (n k) (N k) ^ 2 * Real.log (m k : ℝ) / (n k : ℝ) := by
      have hε_pos : 0 < ε := hε.1
      have h1ε : 0 < 1 - ε := sub_pos.mpr hε.2
      positivity
    have hsub : {ω | |Real.log ‖matVec (sumProductMatrix X ω) θ‖ - remLimitZ (m k) (n k) (N k)| ≤
        C₁ * (ε / (1 - ε) + remBeta (m k) (n k) (N k) ^ 2 * Real.log (m k : ℝ) / (n k : ℝ))} ⊆
        {ω | |Real.log ‖matVec (sumProductMatrix X ω) θ‖ - remLimitZ (m k) (n k) (N k)| ≤
          max C₁ C₂ * (ε / (1 - ε) +
            remBeta (m k) (n k) (N k) ^ 2 * Real.log (m k : ℝ) / (n k : ℝ))} :=
      fun ω hω ↦ hω.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hterm_nn)
    have hexp1 : Real.exp (-c₁ * Real.log (m k : ℝ)) ≤
        Real.exp (-min c₁ c₂ * Real.log (m k : ℝ)) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_left _ _)) hlog_nn)
    have hexp2 : Real.exp (-c₁ * (n k : ℝ) * ε ^ 2) ≤
        Real.exp (-min c₁ c₂ * (n k : ℝ) * ε ^ 2) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_left _ _)) (Nat.cast_nonneg _))
        (sq_nonneg _))
    calc
      1 - ε ^ (-2 : ℝ) * Real.exp (-min c₁ c₂ * Real.log (m k : ℝ)) -
            2 * Real.exp (-min c₁ c₂ * (n k : ℝ) * ε ^ 2)
          ≤ 1 - ε ^ (-2 : ℝ) * Real.exp (-c₁ * Real.log (m k : ℝ)) -
              2 * Real.exp (-c₁ * (n k : ℝ) * ε ^ 2) := by
            nlinarith [mul_le_mul_of_nonneg_left hexp1 (rpow_nonneg hε.1.le (-2 : ℝ)), hexp2]
      _ ≤ _ := hk hX hθ hε
      _ ≤ _ := measureReal_mono_prob hsub
  · intro ι l m n N hm hn hN hβ_lo hmN hNn
    obtain ⟨β₀, hβ₀, hβ_ev⟩ := hβ_lo
    filter_upwards [hm.eventually (eventually_ge_atTop 2), hβ_ev,
      h2 hm hn hN ⟨β₀, hβ₀, hβ_ev⟩ hmN hNn] with k hmk hβk hk
    intro Ω _ P X hX θ hθ ε hε
    let _ : IsProbabilityMeasure P := hX.isProbabilityMeasure
    have hlog_pos : 0 < Real.log (m k : ℝ) := Real.log_pos (by exact_mod_cast hmk)
    have hβ_pos : 0 < remBeta (m k) (n k) (N k) := lt_of_lt_of_le hβ₀ hβk
    have hterm_nn : 0 ≤ ε / ((1 - ε) * remBeta (m k) (n k) (N k) * Real.log (m k : ℝ)) +
        1 / (remBeta (m k) (n k) (N k) * Real.log (m k : ℝ) ^ ((1 : ℝ) / 4)) := by
      have hε_pos : 0 < ε := hε.1
      have h1ε : 0 < 1 - ε := sub_pos.mpr hε.2
      positivity
    have hsub : {ω | (1 / (remBeta (m k) (n k) (N k) ^ 2 * Real.log (m k : ℝ))) *
          |Real.log ‖matVec (sumProductMatrix X ω) θ‖ - remLimitZ (m k) (n k) (N k)| ≤
        C₂ * (ε / ((1 - ε) * remBeta (m k) (n k) (N k) * Real.log (m k : ℝ)) +
          1 / (remBeta (m k) (n k) (N k) * Real.log (m k : ℝ) ^ ((1 : ℝ) / 4)))} ⊆
        {ω | (1 / (remBeta (m k) (n k) (N k) ^ 2 * Real.log (m k : ℝ))) *
            |Real.log ‖matVec (sumProductMatrix X ω) θ‖ - remLimitZ (m k) (n k) (N k)| ≤
          max C₁ C₂ * (ε / ((1 - ε) * remBeta (m k) (n k) (N k) * Real.log (m k : ℝ)) +
            1 / (remBeta (m k) (n k) (N k) * Real.log (m k : ℝ) ^ ((1 : ℝ) / 4)))} :=
      fun ω hω ↦ hω.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hterm_nn)
    have hexp1 : Real.exp (-c₂ * Real.log (m k : ℝ) ^ ((3 : ℝ) / 4)) ≤
        Real.exp (-min c₁ c₂ * Real.log (m k : ℝ) ^ ((3 : ℝ) / 4)) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_right _ _))
        (rpow_nonneg hlog_pos.le _))
    have hexp2 : Real.exp (-c₂ * (n k : ℝ) * ε ^ 2) ≤
        Real.exp (-min c₁ c₂ * (n k : ℝ) * ε ^ 2) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_right _ _)) (Nat.cast_nonneg _))
        (sq_nonneg _))
    calc
      1 - (1 + ε ^ (-2 : ℝ)) * Real.exp (-min c₁ c₂ * Real.log (m k : ℝ) ^ ((3 : ℝ) / 4)) -
            2 * Real.exp (-min c₁ c₂ * (n k : ℝ) * ε ^ 2)
          ≤ 1 - (1 + ε ^ (-2 : ℝ)) * Real.exp (-c₂ * Real.log (m k : ℝ) ^ ((3 : ℝ) / 4)) -
              2 * Real.exp (-c₂ * (n k : ℝ) * ε ^ 2) := by
            have h1p : 0 ≤ 1 + ε ^ (-2 : ℝ) := add_nonneg zero_le_one (rpow_nonneg hε.1.le _)
            linarith [mul_le_mul_of_nonneg_left hexp1 h1p, hexp2]
      _ ≤ _ := hk hX hθ hε
      _ ≤ _ := measureReal_mono_prob hsub

end Theorem1Pointwise

/-! ### 4. Theorem 2 (`thm:top:Lyapunov`): Top Singular Value / Top Lyapunov Exponent -/

section Theorem2TopLyapunov

private lemma half_log_div_rpow_neg_sq {n : ℕ} (hn : 2 ≤ n) {α : ℝ} :
    (1 / 2 : ℝ) * Real.log ((n : ℝ) / ((n : ℝ) ^ (-α)) ^ 2) =
      (1 + 2 * α) * Real.log (n : ℝ) / 2 := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hp_pos : 0 < (n : ℝ) ^ (-α) := Real.rpow_pos_of_pos hn_pos (-α)
  rw [Real.log_div hn_pos.ne' (sq_pos_of_pos hp_pos).ne', Real.log_pow,
    Real.log_rpow hn_pos]
  push_cast
  ring

private lemma rpow_neg_mem_Ioo {n : ℕ} (hn : 2 ≤ n) {α : ℝ} (hα : 0 < α) :
    (n : ℝ) ^ (-α) ∈ Ioo (0 : ℝ) 1 := by
  have hn1 : (1 : ℝ) < n := by exact_mod_cast (by omega : 1 < n)
  refine ⟨Real.rpow_pos_of_pos (zero_lt_one.trans hn1) (-α), ?_⟩
  exact Real.rpow_lt_one_of_one_lt_of_neg hn1 (neg_lt_zero.mpr hα)

/-- **Theorem 2 (`thm:top:Lyapunov`), Part (i) (ultra-high temperature $\beta = o(1)$)**:
with universal constants $c, C, C' > 0$, eventually for every $\varepsilon \in (0, 1)$ and
$\alpha > 0$, $|\log s_1(X) - Z| \le C(\frac{\varepsilon}{1 - \varepsilon} +
\frac{\beta^2 \log m}{n}) + \frac{(1 + 2\alpha) \log n}{2}$ holds with probability at least
$1 - \varepsilon^{-2} e^{-c \log m} - 2 e^{-c n \varepsilon^2} - C' n^{-\alpha}$. -/
theorem thm_top_Lyapunov_ultrahot :
    ∃ c C C' : ℝ, 0 < c ∧ 0 < C ∧ 0 < C' ∧
      ∀ {ι : Type*} {l : Filter ι} {m n N : ι → ℕ},
        Tendsto m l atTop → Tendsto n l atTop → Tendsto N l atTop →
        (fun k ↦ remBeta (m k) (n k) (N k)) =o[l] (fun _ ↦ (1 : ℝ)) →
        ∀ᶠ k in l,
          ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
            {X : Fin (m k) → Fin (N k) → Ω → Matrix (Fin (n k)) (Fin (n k)) ℝ},
            IsSumProductModel P X →
            ∀ {ε α : ℝ}, ε ∈ Ioo (0 : ℝ) 1 → 0 < α →
              1 - ε ^ (-2 : ℝ) * Real.exp (-c * Real.log (m k : ℝ)) -
                  2 * Real.exp (-c * (n k : ℝ) * ε ^ 2) - C' * (n k : ℝ) ^ (-α) ≤
                P.real {ω | |Real.log (topSingularValue (sumProductMatrix X ω)) -
                    remLimitZ (m k) (n k) (N k)| ≤
                  C * (ε / (1 - ε) +
                    remBeta (m k) (n k) (N k) ^ 2 * Real.log (m k : ℝ) / (n k : ℝ)) +
                    (1 + 2 * α) * Real.log (n k : ℝ) / 2} := by
  obtain ⟨c, C, hc, hC, hpt⟩ := thm_pointwise_ultrahot
  refine ⟨c, C, 1, hc, hC, zero_lt_one, fun {ι} {l} {m} {n} {N} hm hn hN hβ ↦ ?_⟩
  filter_upwards [hm.eventually (eventually_ge_atTop 2), hn.eventually (eventually_ge_atTop 2),
    hN.eventually (eventually_ge_atTop 2), hpt hm hn hN hβ] with k hmk hnk hNk hptk
  intro Ω _ P X hX ε α hε hα
  let _ : IsProbabilityMeasure P := hX.isProbabilityMeasure
  obtain ⟨θ₀, hθ₀⟩ := unitSphere_nonempty (by omega : 1 ≤ n k)
  set err_pt : ℝ := C * (ε / (1 - ε) +
    remBeta (m k) (n k) (N k) ^ 2 * Real.log (m k : ℝ) / (n k : ℝ))
  set err_sup : ℝ := (1 + 2 * α) * Real.log (n k : ℝ) / 2
  set S : Set Ω := {ω | |Real.log (topSingularValue (sumProductMatrix X ω)) -
    remLimitZ (m k) (n k) (N k)| ≤ err_pt + err_sup}
  set S_pt : Set Ω := {ω | |Real.log ‖matVec (sumProductMatrix X ω) θ₀‖ -
    remLimitZ (m k) (n k) (N k)| ≤ err_pt}
  set B_sup : Set Ω := {ω | |Real.log ‖matVec (sumProductMatrix X ω) θ₀‖ -
    Real.log (topSingularValue (sumProductMatrix X ω))| ≥
      (1 / 2 : ℝ) * Real.log ((n k : ℝ) / ((n k : ℝ) ^ (-α)) ^ 2)}
  have hS_null : NullMeasurableSet S P :=
    (continuous_abs.measurable.comp_aemeasurable
      ((aemeasurable_log_topSingularValue_sumProductMatrix hX).sub
        aemeasurable_const)).nullMeasurable measurableSet_Iic
  have hSpt_null : NullMeasurableSet S_pt P :=
    (continuous_abs.measurable.comp_aemeasurable
      ((aemeasurable_log_norm_sumProductMatrix hX θ₀).sub
        aemeasurable_const)).nullMeasurable measurableSet_Iic
  have hcompl_sub : Sᶜ ⊆ S_ptᶜ ∪ B_sup := by
    intro ω hω
    by_contra hnot
    rw [mem_union, not_or] at hnot
    obtain ⟨h1, h2⟩ := hnot
    rw [mem_compl_iff, not_not] at h1
    simp only [B_sup, mem_ofPred_eq, not_le, half_log_div_rpow_neg_sq hnk] at h2
    have htri : |Real.log (topSingularValue (sumProductMatrix X ω)) -
        remLimitZ (m k) (n k) (N k)| ≤
        |Real.log (topSingularValue (sumProductMatrix X ω)) -
          Real.log ‖matVec (sumProductMatrix X ω) θ₀‖| +
        |Real.log ‖matVec (sumProductMatrix X ω) θ₀‖ - remLimitZ (m k) (n k) (N k)| :=
      abs_sub_le _ _ _
    rw [abs_sub_comm (Real.log (topSingularValue (sumProductMatrix X ω)))
      (Real.log ‖matVec (sumProductMatrix X ω) θ₀‖)] at htri
    dsimp only [S_pt, mem_ofPred_eq] at h1
    exact hω (by dsimp only [S, err_sup, mem_ofPred_eq]; linarith [h1, h2, htri])
  have hpt_bd : P.real S_ptᶜ ≤ ε ^ (-2 : ℝ) * Real.exp (-c * Real.log (m k : ℝ)) +
      2 * Real.exp (-c * (n k : ℝ) * ε ^ 2) := by
    rw [measureReal_compl_eq_one_sub_of_nullMeas hSpt_null]
    linarith [hptk hX hθ₀ hε]
  have hsup_bd : P.real B_sup ≤ (n k : ℝ) ^ (-α) :=
    lem_sup_to_pointwise_unnormalized (by omega) (by omega) (by omega) hX
      (rpow_neg_mem_Ioo hnk hα) hθ₀
  have hbad_le : P.real Sᶜ ≤ ε ^ (-2 : ℝ) * Real.exp (-c * Real.log (m k : ℝ)) +
      2 * Real.exp (-c * (n k : ℝ) * ε ^ 2) + 1 * (n k : ℝ) ^ (-α) := by
    calc
      P.real Sᶜ ≤ P.real (S_ptᶜ ∪ B_sup) := measureReal_mono_prob hcompl_sub
      _ ≤ P.real S_ptᶜ + P.real B_sup := measureReal_union_le_add _ _
      _ ≤ _ := by linarith [hpt_bd, hsup_bd]
  have hgood := one_sub_le_measureReal_of_compl_le hS_null hbad_le
  linarith

/-- **Theorem 2 (`thm:top:Lyapunov`), Part (ii)** (moderate-to-cold $\beta = \Omega(1)$):
with universal constants $c, C, C' > 0$, eventually for every $\varepsilon \in (0, 1)$ and
$\alpha > 0$, $\frac{1}{\beta^2 \log m} |\log s_1(X) - Z| \le
C(\frac{\varepsilon}{(1 - \varepsilon)\beta \log m} + \frac{1}{\beta (\log m)^{1/4}}) +
\frac{(1 + 2\alpha) \log n}{2 \beta^2 \log m}$ holds with probability at least
$1 - (1 + \varepsilon^{-2}) e^{-c (\log m)^{3/4}} - 2 e^{-c n \varepsilon^2} - C' n^{-\alpha / 2}$.
-/
theorem thm_top_Lyapunov_moderate_cold :
    ∃ c C C' : ℝ, 0 < c ∧ 0 < C ∧ 0 < C' ∧
      ∀ {ι : Type*} {l : Filter ι} {m n N : ι → ℕ},
        Tendsto m l atTop → Tendsto n l atTop → Tendsto N l atTop →
        (∃ β₀ : ℝ, 0 < β₀ ∧ ∀ᶠ k in l, β₀ ≤ remBeta (m k) (n k) (N k)) →
        (fun k ↦ Real.log (m k : ℝ)) =o[l] (fun k ↦ (N k : ℝ) ^ ((1 : ℝ) / 3)) →
        (fun k ↦ (N k : ℝ)) =o[l] (fun k ↦ (n k : ℝ) ^ 3) →
        ∀ᶠ k in l,
          ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
            {X : Fin (m k) → Fin (N k) → Ω → Matrix (Fin (n k)) (Fin (n k)) ℝ},
            IsSumProductModel P X →
            ∀ {ε α : ℝ}, ε ∈ Ioo (0 : ℝ) 1 → 0 < α →
              1 - (1 + ε ^ (-2 : ℝ)) * Real.exp (-c * Real.log (m k : ℝ) ^ ((3 : ℝ) / 4)) -
                  2 * Real.exp (-c * (n k : ℝ) * ε ^ 2) - C' * (n k : ℝ) ^ (-α / 2) ≤
                P.real {ω | (1 / (remBeta (m k) (n k) (N k) ^ 2 * Real.log (m k : ℝ))) *
                    |Real.log (topSingularValue (sumProductMatrix X ω)) -
                      remLimitZ (m k) (n k) (N k)| ≤
                  C * (ε / ((1 - ε) * remBeta (m k) (n k) (N k) * Real.log (m k : ℝ)) +
                    1 / (remBeta (m k) (n k) (N k) *
                      Real.log (m k : ℝ) ^ ((1 : ℝ) / 4))) +
                    (1 + 2 * α) * Real.log (n k : ℝ) /
                      (2 * remBeta (m k) (n k) (N k) ^ 2 * Real.log (m k : ℝ))} := by
  obtain ⟨c, C, hc, hC, hpt⟩ := thm_pointwise_moderate_cold
  refine ⟨c, C, 1, hc, hC, zero_lt_one, fun {ι} {l} {m} {n} {N} hm hn hN hβ_lo hmN hNn ↦ ?_⟩
  obtain ⟨β₀, hβ₀, hβ_ev⟩ := hβ_lo
  filter_upwards [hm.eventually (eventually_ge_atTop 2), hn.eventually (eventually_ge_atTop 2),
    hN.eventually (eventually_ge_atTop 2), hβ_ev,
    hpt hm hn hN ⟨β₀, hβ₀, hβ_ev⟩ hmN hNn] with k hmk hnk hNk hβk hptk
  intro Ω _ P X hX ε α hε hα
  let _ : IsProbabilityMeasure P := hX.isProbabilityMeasure
  obtain ⟨θ₀, hθ₀⟩ := unitSphere_nonempty (by omega : 1 ≤ n k)
  have hlog_pos : 0 < Real.log (m k : ℝ) := Real.log_pos (by exact_mod_cast hmk)
  have hβ_pos : 0 < remBeta (m k) (n k) (N k) := lt_of_lt_of_le hβ₀ hβk
  have hden_pos : 0 < remBeta (m k) (n k) (N k) ^ 2 * Real.log (m k : ℝ) := by positivity
  set err_pt : ℝ := C * (ε / ((1 - ε) * remBeta (m k) (n k) (N k) * Real.log (m k : ℝ)) +
    1 / (remBeta (m k) (n k) (N k) * Real.log (m k : ℝ) ^ ((1 : ℝ) / 4)))
  set err_sup : ℝ := (1 + 2 * α) * Real.log (n k : ℝ) /
    (2 * remBeta (m k) (n k) (N k) ^ 2 * Real.log (m k : ℝ))
  set S : Set Ω := {ω | (1 / (remBeta (m k) (n k) (N k) ^ 2 * Real.log (m k : ℝ))) *
    |Real.log (topSingularValue (sumProductMatrix X ω)) - remLimitZ (m k) (n k) (N k)| ≤
      err_pt + err_sup}
  set S_pt : Set Ω := {ω | (1 / (remBeta (m k) (n k) (N k) ^ 2 * Real.log (m k : ℝ))) *
    |Real.log ‖matVec (sumProductMatrix X ω) θ₀‖ - remLimitZ (m k) (n k) (N k)| ≤ err_pt}
  set B_sup : Set Ω := {ω | |Real.log ‖matVec (sumProductMatrix X ω) θ₀‖ -
    Real.log (topSingularValue (sumProductMatrix X ω))| ≥
      (1 / 2 : ℝ) * Real.log ((n k : ℝ) / ((n k : ℝ) ^ (-α)) ^ 2)}
  have hS_null : NullMeasurableSet S P :=
    ((continuous_abs.measurable.comp_aemeasurable
      ((aemeasurable_log_topSingularValue_sumProductMatrix hX).sub
        aemeasurable_const)).const_mul _).nullMeasurable measurableSet_Iic
  have hSpt_null : NullMeasurableSet S_pt P :=
    ((continuous_abs.measurable.comp_aemeasurable
      ((aemeasurable_log_norm_sumProductMatrix hX θ₀).sub
        aemeasurable_const)).const_mul _).nullMeasurable measurableSet_Iic
  have hcompl_sub : Sᶜ ⊆ S_ptᶜ ∪ B_sup := by
    intro ω hω
    by_contra hnot
    rw [mem_union, not_or] at hnot
    obtain ⟨h1, h2⟩ := hnot
    rw [mem_compl_iff, not_not] at h1
    dsimp only [S_pt, mem_ofPred_eq] at h1
    simp only [B_sup, mem_ofPred_eq, not_le, half_log_div_rpow_neg_sq hnk] at h2
    have htri : |Real.log (topSingularValue (sumProductMatrix X ω)) -
        remLimitZ (m k) (n k) (N k)| ≤
        |Real.log ‖matVec (sumProductMatrix X ω) θ₀‖ -
          Real.log (topSingularValue (sumProductMatrix X ω))| +
        |Real.log ‖matVec (sumProductMatrix X ω) θ₀‖ - remLimitZ (m k) (n k) (N k)| := by
      rw [abs_sub_comm (Real.log ‖matVec (sumProductMatrix X ω) θ₀‖)]
      exact abs_sub_le _ _ _
    have hmul := mul_le_mul_of_nonneg_left htri (by positivity :
      0 ≤ 1 / (remBeta (m k) (n k) (N k) ^ 2 * Real.log (m k : ℝ)))
    have hsup_div : (1 / (remBeta (m k) (n k) (N k) ^ 2 * Real.log (m k : ℝ))) *
        |Real.log ‖matVec (sumProductMatrix X ω) θ₀‖ -
          Real.log (topSingularValue (sumProductMatrix X ω))| ≤ err_sup := by
      have h1' := mul_le_mul_of_nonneg_left h2.le (by positivity :
        0 ≤ 1 / (remBeta (m k) (n k) (N k) ^ 2 * Real.log (m k : ℝ)))
      have heq : (1 / (remBeta (m k) (n k) (N k) ^ 2 * Real.log (m k : ℝ))) *
          ((1 + 2 * α) * Real.log (n k : ℝ) / 2) = err_sup := by
        dsimp only [err_sup]; ring
      linarith
    have hle : (1 / (remBeta (m k) (n k) (N k) ^ 2 * Real.log (m k : ℝ))) *
        |Real.log (topSingularValue (sumProductMatrix X ω)) -
          remLimitZ (m k) (n k) (N k)| ≤ err_pt + err_sup := by
      rw [mul_add] at hmul
      linarith [h1, hsup_div, hmul]
    exact hω hle
  have hpt_bd : P.real S_ptᶜ ≤
      (1 + ε ^ (-2 : ℝ)) * Real.exp (-c * Real.log (m k : ℝ) ^ ((3 : ℝ) / 4)) +
        2 * Real.exp (-c * (n k : ℝ) * ε ^ 2) := by
    rw [measureReal_compl_eq_one_sub_of_nullMeas hSpt_null]
    linarith [hptk hX hθ₀ hε]
  have hsup_bd : P.real B_sup ≤ (n k : ℝ) ^ (-α / 2) := by
    have h1 := lem_sup_to_pointwise_unnormalized (by omega) (by omega) (by omega) hX
      (rpow_neg_mem_Ioo hnk hα) hθ₀
    have hn1 : (1 : ℝ) ≤ n k := by exact_mod_cast (by omega : 1 ≤ n k)
    exact h1.trans (Real.rpow_le_rpow_of_exponent_le hn1 (by linarith))
  have hbad_le : P.real Sᶜ ≤
      (1 + ε ^ (-2 : ℝ)) * Real.exp (-c * Real.log (m k : ℝ) ^ ((3 : ℝ) / 4)) +
        2 * Real.exp (-c * (n k : ℝ) * ε ^ 2) + 1 * (n k : ℝ) ^ (-α / 2) := by
    calc
      P.real Sᶜ ≤ P.real (S_ptᶜ ∪ B_sup) := measureReal_mono_prob hcompl_sub
      _ ≤ P.real S_ptᶜ + P.real B_sup := measureReal_union_le_add _ _
      _ ≤ _ := by linarith [hpt_bd, hsup_bd]
  have hgood := one_sub_le_measureReal_of_compl_le hS_null hbad_le
  linarith

/-- **Theorem 2 (`thm:top:Lyapunov`, Top Lyapunov exponent of $X$)**:
there exist universal constants $c, C, C' > 0$ jointly governing both the ultra-high temperature
regime ($\beta = o(1)$) and the moderate-to-cold temperature regime ($\beta = \Omega(1)$,
$\log m = o(N^{1/3})$, $N = o(n^3)$). -/
theorem thm_top_Lyapunov :
    ∃ c C C' : ℝ, 0 < c ∧ 0 < C ∧ 0 < C' ∧
      (∀ {ι : Type*} {l : Filter ι} {m n N : ι → ℕ},
        Tendsto m l atTop → Tendsto n l atTop → Tendsto N l atTop →
        (fun k ↦ remBeta (m k) (n k) (N k)) =o[l] (fun _ ↦ (1 : ℝ)) →
        ∀ᶠ k in l,
          ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
            {X : Fin (m k) → Fin (N k) → Ω → Matrix (Fin (n k)) (Fin (n k)) ℝ},
            IsSumProductModel P X →
            ∀ {ε α : ℝ}, ε ∈ Ioo (0 : ℝ) 1 → 0 < α →
              1 - ε ^ (-2 : ℝ) * Real.exp (-c * Real.log (m k : ℝ)) -
                  2 * Real.exp (-c * (n k : ℝ) * ε ^ 2) - C' * (n k : ℝ) ^ (-α) ≤
                P.real {ω | |Real.log (topSingularValue (sumProductMatrix X ω)) -
                    remLimitZ (m k) (n k) (N k)| ≤
                  C * (ε / (1 - ε) +
                    remBeta (m k) (n k) (N k) ^ 2 * Real.log (m k : ℝ) / (n k : ℝ)) +
                    (1 + 2 * α) * Real.log (n k : ℝ) / 2}) ∧
      (∀ {ι : Type*} {l : Filter ι} {m n N : ι → ℕ},
        Tendsto m l atTop → Tendsto n l atTop → Tendsto N l atTop →
        (∃ β₀ : ℝ, 0 < β₀ ∧ ∀ᶠ k in l, β₀ ≤ remBeta (m k) (n k) (N k)) →
        (fun k ↦ Real.log (m k : ℝ)) =o[l] (fun k ↦ (N k : ℝ) ^ ((1 : ℝ) / 3)) →
        (fun k ↦ (N k : ℝ)) =o[l] (fun k ↦ (n k : ℝ) ^ 3) →
        ∀ᶠ k in l,
          ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
            {X : Fin (m k) → Fin (N k) → Ω → Matrix (Fin (n k)) (Fin (n k)) ℝ},
            IsSumProductModel P X →
            ∀ {ε α : ℝ}, ε ∈ Ioo (0 : ℝ) 1 → 0 < α →
              1 - (1 + ε ^ (-2 : ℝ)) * Real.exp (-c * Real.log (m k : ℝ) ^ ((3 : ℝ) / 4)) -
                  2 * Real.exp (-c * (n k : ℝ) * ε ^ 2) - C' * (n k : ℝ) ^ (-α / 2) ≤
                P.real {ω | (1 / (remBeta (m k) (n k) (N k) ^ 2 * Real.log (m k : ℝ))) *
                    |Real.log (topSingularValue (sumProductMatrix X ω)) -
                      remLimitZ (m k) (n k) (N k)| ≤
                  C * (ε / ((1 - ε) * remBeta (m k) (n k) (N k) * Real.log (m k : ℝ)) +
                    1 / (remBeta (m k) (n k) (N k) *
                      Real.log (m k : ℝ) ^ ((1 : ℝ) / 4))) +
                    (1 + 2 * α) * Real.log (n k : ℝ) /
                      (2 * remBeta (m k) (n k) (N k) ^ 2 * Real.log (m k : ℝ))}) := by
  obtain ⟨c₁, C₁, C₁', hc₁, hC₁, hC₁', h1⟩ := thm_top_Lyapunov_ultrahot
  obtain ⟨c₂, C₂, C₂', hc₂, hC₂, hC₂', h2⟩ := thm_top_Lyapunov_moderate_cold
  refine ⟨min c₁ c₂, max C₁ C₂, max C₁' C₂', lt_min hc₁ hc₂,
    lt_of_lt_of_le hC₁ (le_max_left _ _), lt_of_lt_of_le hC₁' (le_max_left _ _), ?_, ?_⟩
  · intro ι l m n N hm hn hN hβ
    filter_upwards [hm.eventually (eventually_ge_atTop 2), hn.eventually (eventually_ge_atTop 2),
      h1 hm hn hN hβ] with k hmk hnk hk
    intro Ω _ P X hX ε α hε hα
    let _ : IsProbabilityMeasure P := hX.isProbabilityMeasure
    have hlog_nn : 0 ≤ Real.log (m k : ℝ) :=
      Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ m k))
    have hterm_nn : 0 ≤ ε / (1 - ε) +
        remBeta (m k) (n k) (N k) ^ 2 * Real.log (m k : ℝ) / (n k : ℝ) := by
      have hε_pos : 0 < ε := hε.1
      have h1ε : 0 < 1 - ε := sub_pos.mpr hε.2
      positivity
    have hsub : {ω | |Real.log (topSingularValue (sumProductMatrix X ω)) -
            remLimitZ (m k) (n k) (N k)| ≤
          C₁ * (ε / (1 - ε) + remBeta (m k) (n k) (N k) ^ 2 * Real.log (m k : ℝ) / (n k : ℝ)) +
            (1 + 2 * α) * Real.log (n k : ℝ) / 2} ⊆
        {ω | |Real.log (topSingularValue (sumProductMatrix X ω)) -
            remLimitZ (m k) (n k) (N k)| ≤
          max C₁ C₂ * (ε / (1 - ε) +
              remBeta (m k) (n k) (N k) ^ 2 * Real.log (m k : ℝ) / (n k : ℝ)) +
            (1 + 2 * α) * Real.log (n k : ℝ) / 2} := fun ω hω ↦
      hω.trans (add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) hterm_nn) le_rfl)
    have hexp1 : Real.exp (-c₁ * Real.log (m k : ℝ)) ≤
        Real.exp (-min c₁ c₂ * Real.log (m k : ℝ)) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_left _ _)) hlog_nn)
    have hexp2 : Real.exp (-c₁ * (n k : ℝ) * ε ^ 2) ≤
        Real.exp (-min c₁ c₂ * (n k : ℝ) * ε ^ 2) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_left _ _)) (Nat.cast_nonneg _))
        (sq_nonneg _))
    have hpow : C₁' * (n k : ℝ) ^ (-α) ≤ max C₁' C₂' * (n k : ℝ) ^ (-α) :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) (rpow_nonneg (Nat.cast_nonneg _) _)
    calc
      1 - ε ^ (-2 : ℝ) * Real.exp (-min c₁ c₂ * Real.log (m k : ℝ)) -
            2 * Real.exp (-min c₁ c₂ * (n k : ℝ) * ε ^ 2) - max C₁' C₂' * (n k : ℝ) ^ (-α)
          ≤ 1 - ε ^ (-2 : ℝ) * Real.exp (-c₁ * Real.log (m k : ℝ)) -
              2 * Real.exp (-c₁ * (n k : ℝ) * ε ^ 2) - C₁' * (n k : ℝ) ^ (-α) := by
            linarith [mul_le_mul_of_nonneg_left hexp1 (rpow_nonneg hε.1.le (-2 : ℝ)), hexp2, hpow]
      _ ≤ _ := hk hX hε hα
      _ ≤ _ := measureReal_mono_prob hsub
  · intro ι l m n N hm hn hN hβ_lo hmN hNn
    obtain ⟨β₀, hβ₀, hβ_ev⟩ := hβ_lo
    filter_upwards [hm.eventually (eventually_ge_atTop 2), hn.eventually (eventually_ge_atTop 2),
      hβ_ev, h2 hm hn hN ⟨β₀, hβ₀, hβ_ev⟩ hmN hNn] with k hmk hnk hβk hk
    intro Ω _ P X hX ε α hε hα
    let _ : IsProbabilityMeasure P := hX.isProbabilityMeasure
    have hlog_pos : 0 < Real.log (m k : ℝ) := Real.log_pos (by exact_mod_cast hmk)
    have hβ_pos : 0 < remBeta (m k) (n k) (N k) := lt_of_lt_of_le hβ₀ hβk
    have hterm_nn : 0 ≤ ε / ((1 - ε) * remBeta (m k) (n k) (N k) * Real.log (m k : ℝ)) +
        1 / (remBeta (m k) (n k) (N k) * Real.log (m k : ℝ) ^ ((1 : ℝ) / 4)) := by
      have hε_pos : 0 < ε := hε.1
      have h1ε : 0 < 1 - ε := sub_pos.mpr hε.2
      positivity
    have hsub : {ω | (1 / (remBeta (m k) (n k) (N k) ^ 2 * Real.log (m k : ℝ))) *
            |Real.log (topSingularValue (sumProductMatrix X ω)) -
              remLimitZ (m k) (n k) (N k)| ≤
          C₂ * (ε / ((1 - ε) * remBeta (m k) (n k) (N k) * Real.log (m k : ℝ)) +
            1 / (remBeta (m k) (n k) (N k) * Real.log (m k : ℝ) ^ ((1 : ℝ) / 4))) +
            (1 + 2 * α) * Real.log (n k : ℝ) /
              (2 * remBeta (m k) (n k) (N k) ^ 2 * Real.log (m k : ℝ))} ⊆
        {ω | (1 / (remBeta (m k) (n k) (N k) ^ 2 * Real.log (m k : ℝ))) *
            |Real.log (topSingularValue (sumProductMatrix X ω)) -
              remLimitZ (m k) (n k) (N k)| ≤
          max C₁ C₂ * (ε / ((1 - ε) * remBeta (m k) (n k) (N k) * Real.log (m k : ℝ)) +
            1 / (remBeta (m k) (n k) (N k) * Real.log (m k : ℝ) ^ ((1 : ℝ) / 4))) +
            (1 + 2 * α) * Real.log (n k : ℝ) /
              (2 * remBeta (m k) (n k) (N k) ^ 2 * Real.log (m k : ℝ))} := fun ω hω ↦
      hω.trans (add_le_add (mul_le_mul_of_nonneg_right (le_max_right _ _) hterm_nn) le_rfl)
    have hexp1 : Real.exp (-c₂ * Real.log (m k : ℝ) ^ ((3 : ℝ) / 4)) ≤
        Real.exp (-min c₁ c₂ * Real.log (m k : ℝ) ^ ((3 : ℝ) / 4)) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_right _ _))
        (rpow_nonneg hlog_pos.le _))
    have hexp2 : Real.exp (-c₂ * (n k : ℝ) * ε ^ 2) ≤
        Real.exp (-min c₁ c₂ * (n k : ℝ) * ε ^ 2) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_right _ _)) (Nat.cast_nonneg _))
        (sq_nonneg _))
    have hpow : C₂' * (n k : ℝ) ^ (-α / 2) ≤ max C₁' C₂' * (n k : ℝ) ^ (-α / 2) :=
      mul_le_mul_of_nonneg_right (le_max_right _ _) (rpow_nonneg (Nat.cast_nonneg _) _)
    calc
      1 - (1 + ε ^ (-2 : ℝ)) * Real.exp (-min c₁ c₂ * Real.log (m k : ℝ) ^ ((3 : ℝ) / 4)) -
            2 * Real.exp (-min c₁ c₂ * (n k : ℝ) * ε ^ 2) - max C₁' C₂' * (n k : ℝ) ^ (-α / 2)
          ≤ 1 - (1 + ε ^ (-2 : ℝ)) * Real.exp (-c₂ * Real.log (m k : ℝ) ^ ((3 : ℝ) / 4)) -
              2 * Real.exp (-c₂ * (n k : ℝ) * ε ^ 2) - C₂' * (n k : ℝ) ^ (-α / 2) := by
            have h1p : 0 ≤ 1 + ε ^ (-2 : ℝ) := add_nonneg zero_le_one (rpow_nonneg hε.1.le _)
            linarith [mul_le_mul_of_nonneg_left hexp1 h1p, hexp2, hpow]
      _ ≤ _ := hk hX hε hα
      _ ≤ _ := measureReal_mono_prob hsub

end Theorem2TopLyapunov

/-! ### 5. Joint Intended-Domain Non-Vacuity Witnesses -/

section NonVacuityWitnesses

private lemma tendsto_nat_pow_add_atTop (d c : ℕ) (hd : 1 ≤ d) :
    Tendsto (fun k : ℕ ↦ k ^ d + c) atTop atTop := by
  refine tendsto_atTop_mono (fun k ↦ show k ≤ k ^ d + c from
    (Nat.le_self_pow (by omega : d ≠ 0) k).trans (Nat.le_add_right _ _)) tendsto_id

private lemma isLittleO_linear_rpow_four_thirds :
    (fun k : ℕ ↦ (k : ℝ)) =o[atTop] (fun k : ℕ ↦ ((k ^ 4 + 1 : ℕ) : ℝ) ^ ((1 : ℝ) / 3)) := by
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  filter_upwards [eventually_gt_atTop 0,
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 3)).comp tendsto_natCast_atTop_atTop
      |>.eventually (eventually_ge_atTop (1 / c))] with k hk hck
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hpow_ge : (k : ℝ) ^ (4 : ℝ) ≤ ((k ^ 4 + 1 : ℕ) : ℝ) := by
    rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    push_cast; linarith
  have hrpow_ge : (k : ℝ) ^ ((4 : ℝ) / 3) ≤ ((k ^ 4 + 1 : ℕ) : ℝ) ^ ((1 : ℝ) / 3) := by
    have h1 := Real.rpow_le_rpow (by positivity) hpow_ge (by norm_num : (0 : ℝ) ≤ 1 / 3)
    rwa [← Real.rpow_mul hk_pos.le, show (4 : ℝ) * ((1 : ℝ) / 3) = (4 : ℝ) / 3 by ring] at h1
  have hsplit : (k : ℝ) ^ ((4 : ℝ) / 3) = (k : ℝ) * (k : ℝ) ^ ((1 : ℝ) / 3) := by
    rw [← Real.rpow_one_add' hk_pos.le (by norm_num : (1 : ℝ) + 1 / 3 ≠ 0)]
    congr 1; norm_num
  have h1c : 1 ≤ c * (k : ℝ) ^ ((1 : ℝ) / 3) := by
    have h1 := mul_le_mul_of_nonneg_left hck hc.le
    rwa [mul_one_div_cancel hc.ne'] at h1
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hk_pos,
    abs_of_nonneg (rpow_nonneg (Nat.cast_nonneg _) _)]
  calc
    (k : ℝ) = (k : ℝ) * 1 := (mul_one _).symm
    _ ≤ (k : ℝ) * (c * (k : ℝ) ^ ((1 : ℝ) / 3)) := mul_le_mul_of_nonneg_left h1c hk_pos.le
    _ = c * (k : ℝ) ^ ((4 : ℝ) / 3) := by rw [hsplit]; ring
    _ ≤ c * ((k ^ 4 + 1 : ℕ) : ℝ) ^ ((1 : ℝ) / 3) := mul_le_mul_of_nonneg_left hrpow_ge hc.le

private lemma isLittleO_quartic_cube_cubic (a : ℕ) (ha : 1 ≤ a) :
    (fun k : ℕ ↦ ((k ^ 4 + 1 : ℕ) : ℝ)) =o[atTop]
      (fun k : ℕ ↦ ((a * k ^ 3 + 1 : ℕ) : ℝ) ^ 3) := by
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  filter_upwards [eventually_ge_atTop 1,
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (2 / c))] with k hk hck
  have hk_real : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have ha_real : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have hnum : ((k ^ 4 + 1 : ℕ) : ℝ) ≤ 2 * (k : ℝ) ^ 4 := by
    push_cast
    have : (1 : ℝ) ≤ (k : ℝ) ^ 4 := one_le_pow₀ hk_real
    linarith
  have hden : (k : ℝ) ^ 9 ≤ ((a * k ^ 3 + 1 : ℕ) : ℝ) ^ 3 := by
    have hbase : (k : ℝ) ^ 3 ≤ ((a * k ^ 3 + 1 : ℕ) : ℝ) := by
      push_cast
      nlinarith [pow_nonneg (by linarith : (0 : ℝ) ≤ k) 3]
    calc
      (k : ℝ) ^ 9 = ((k : ℝ) ^ 3) ^ 3 := by ring
      _ ≤ ((a * k ^ 3 + 1 : ℕ) : ℝ) ^ 3 := pow_le_pow_left₀ (by positivity) hbase 3
  have h2c : 2 ≤ c * (k : ℝ) := by
    have h1 := mul_le_mul_of_nonneg_left hck hc.le
    rwa [mul_div_cancel₀ 2 hc.ne'] at h1
  have hk4_le : (k : ℝ) ^ 4 ≤ (k : ℝ) ^ 8 :=
    pow_le_pow_right₀ hk_real (by norm_num : 4 ≤ 8)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _),
    abs_of_nonneg (by positivity)]
  calc
    ((k ^ 4 + 1 : ℕ) : ℝ) ≤ 2 * (k : ℝ) ^ 4 := hnum
    _ ≤ (c * (k : ℝ)) * (k : ℝ) ^ 8 :=
      mul_le_mul h2c hk4_le (by positivity) (by positivity)
    _ = c * (k : ℝ) ^ 9 := by ring
    _ ≤ c * ((a * k ^ 3 + 1 : ℕ) : ℝ) ^ 3 := mul_le_mul_of_nonneg_left hden hc.le

/-- **Intended-domain non-vacuity witness (ultra-high temperature $\beta = o(1)$)**:
the canonical sum-product ensemble on `sumProductMeasure (k + 2) (k^2 + 2) (k + 2)` satisfies
all hypotheses of Theorems 1(i) and 2(i) with $Z = 0$. -/
theorem exists_ultrahot_sumProduct_witness :
    ∃ m n N : ℕ → ℕ,
      Tendsto m atTop atTop ∧ Tendsto n atTop atTop ∧ Tendsto N atTop atTop ∧
      (fun k ↦ remBeta (m k) (n k) (N k)) =o[atTop] (fun _ ↦ (1 : ℝ)) ∧
      (∀ k, IsSumProductModel (sumProductMeasure (m k) (n k) (N k))
        (canonicalFactors (m k) (n k) (N k))) ∧
      (∀ᶠ k in atTop, remLimitZ (m k) (n k) (N k) = 0) := by
  let m : ℕ → ℕ := fun k ↦ k + 2
  let n : ℕ → ℕ := fun k ↦ k ^ 2 + 2
  let N : ℕ → ℕ := fun k ↦ k + 2
  have hm : Tendsto m atTop atTop :=
    tendsto_atTop_mono (fun k ↦ Nat.le_add_right k 2) tendsto_id
  have hn : Tendsto n atTop atTop := tendsto_nat_pow_add_atTop 2 2 (by norm_num)
  have hN : Tendsto N atTop atTop := hm
  have hβ_o : (fun k ↦ remBeta (m k) (n k) (N k)) =o[atTop] (fun _ ↦ (1 : ℝ)) := by
    rw [Asymptotics.isLittleO_iff]
    intro c hc
    filter_upwards [eventually_ge_atTop 1,
      tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (8 / (c ^ 2 * Real.log 2)))]
      with k hk hck
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hlog_ge : Real.log 2 ≤ Real.log (m k : ℝ) :=
      Real.log_le_log (by norm_num) (by dsimp only [m]; exact_mod_cast (by omega : 2 ≤ k + 2))
    have hsq : remBeta (m k) (n k) (N k) ^ 2 ≤ c ^ 2 := by
      have h1 : remBeta (m k) (n k) (N k) ^ 2 * Real.log (m k : ℝ) =
          2 * ((N k - 1 : ℕ) : ℝ) / (n k : ℝ) :=
        remBeta_sq (by dsimp only [m]; omega) (by dsimp only [n]; omega) (N k)
      have hlog_pos : 0 < Real.log (m k : ℝ) := hlog2.trans_le hlog_ge
      have h2 : remBeta (m k) (n k) (N k) ^ 2 =
          2 * ((N k - 1 : ℕ) : ℝ) / ((n k : ℝ) * Real.log (m k : ℝ)) := by
        rw [div_mul_eq_div_div, ← h1, mul_div_cancel_right₀ _ hlog_pos.ne']
      rw [h2]
      have hk_real : (1 : ℝ) ≤ k := by exact_mod_cast hk
      have hnum : 2 * ((N k - 1 : ℕ) : ℝ) ≤ 4 * (k : ℝ) := by
        dsimp only [N]; rw [show k + 2 - 1 = k + 1 by omega]; push_cast; linarith
      have hden : (k : ℝ) ^ 2 * Real.log 2 ≤ (n k : ℝ) * Real.log (m k : ℝ) := by
        refine mul_le_mul ?_ hlog_ge hlog2.le (by positivity)
        dsimp only [n]; push_cast; linarith
      have h8 : 8 ≤ c ^ 2 * Real.log 2 * (k : ℝ) := by
        have := mul_le_mul_of_nonneg_left hck (by positivity : 0 ≤ c ^ 2 * Real.log 2)
        rwa [mul_div_cancel₀ 8 (by positivity : c ^ 2 * Real.log 2 ≠ 0)] at this
      calc
        2 * ((N k - 1 : ℕ) : ℝ) / ((n k : ℝ) * Real.log (m k : ℝ))
            ≤ (4 * (k : ℝ)) / ((k : ℝ) ^ 2 * Real.log 2) :=
              div_le_div₀ (by positivity) hnum (by positivity) hden
        _ ≤ c ^ 2 := by
              rw [div_le_iff₀ (by positivity)]
              nlinarith [sq_nonneg (k : ℝ)]
    rw [Real.norm_eq_abs, abs_of_nonneg (remBeta_nonneg _ _ _), norm_one, mul_one]
    exact le_of_sq_le_sq hsq hc.le
  refine ⟨m, n, N, hm, hn, hN, hβ_o, fun k ↦ isSumProductModel_canonicalFactors _ _ _, ?_⟩
  filter_upwards [hβ_o.bound (Real.sqrt_pos.mpr two_pos)] with k hk
  rw [Real.norm_eq_abs, abs_of_nonneg (remBeta_nonneg _ _ _), norm_one, mul_one] at hk
  exact remLimitZ_of_le hk

/-- **Intended-domain non-vacuity witness (high temperature $\beta \in [\frac{1}{2}, \sqrt{2}]$)**:
the canonical sum-product ensemble on `sumProductMeasure (4^k) (2*k^3 + 1) (k^4 + 1)` satisfies
all hypotheses of Theorems 1(ii) and 2(ii) inside the high-temperature phase $\beta \le \sqrt{2}$.
-/
theorem exists_high_temp_sumProduct_witness :
    ∃ m n N : ℕ → ℕ,
      Tendsto m atTop atTop ∧ Tendsto n atTop atTop ∧ Tendsto N atTop atTop ∧
      (∃ β₀ : ℝ, 0 < β₀ ∧ ∀ᶠ k in atTop, β₀ ≤ remBeta (m k) (n k) (N k)) ∧
      (fun k ↦ Real.log (m k : ℝ)) =o[atTop] (fun k ↦ (N k : ℝ) ^ ((1 : ℝ) / 3)) ∧
      (fun k ↦ (N k : ℝ)) =o[atTop] (fun k ↦ (n k : ℝ) ^ 3) ∧
      (∀ k, IsSumProductModel (sumProductMeasure (m k) (n k) (N k))
        (canonicalFactors (m k) (n k) (N k))) ∧
      (∀ᶠ k in atTop, remBeta (m k) (n k) (N k) ≤ Real.sqrt 2 ∧
        remLimitZ (m k) (n k) (N k) = 0) := by
  let m : ℕ → ℕ := fun k ↦ 4 ^ k
  let n : ℕ → ℕ := fun k ↦ 2 * k ^ 3 + 1
  let N : ℕ → ℕ := fun k ↦ k ^ 4 + 1
  have hm : Tendsto m atTop atTop :=
    tendsto_atTop_mono (fun k ↦ (Nat.le_of_lt Nat.lt_two_pow_self).trans
      (Nat.pow_le_pow_left (by norm_num : 2 ≤ 4) k)) tendsto_id
  have hn : Tendsto n atTop atTop :=
    tendsto_atTop_mono (fun k ↦ show k ≤ 2 * k ^ 3 + 1 by
      have h1 : k ≤ k ^ 3 := Nat.le_self_pow (by norm_num) k; omega) tendsto_id
  have hN : Tendsto N atTop atTop := tendsto_nat_pow_add_atTop 4 1 (by norm_num)
  have hlogm (k : ℕ) : Real.log (m k : ℝ) = (k : ℝ) * Real.log 4 := by
    dsimp only [m]; push_cast; rw [Real.log_pow]
  have hmN : (fun k ↦ Real.log (m k : ℝ)) =o[atTop] (fun k ↦ (N k : ℝ) ^ ((1 : ℝ) / 3)) := by
    simpa only [hlogm, mul_comm _ (Real.log 4)] using
      isLittleO_linear_rpow_four_thirds.const_mul_left (Real.log 4)
  have hNn : (fun k ↦ (N k : ℝ)) =o[atTop] (fun k ↦ (n k : ℝ) ^ 3) :=
    isLittleO_quartic_cube_cubic 2 (by norm_num)
  have hlog4_pos : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have hlog4_gt : (1 : ℝ) < Real.log 4 := by
    have h4 : Real.exp 1 < (4 : ℝ) := by linarith [Real.exp_one_lt_d9]
    have := Real.log_lt_log (Real.exp_pos 1) h4
    rwa [Real.log_exp] at this
  have hlog4_lt : Real.log 4 < 3 / 2 := by
    have h1 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
    linarith [Real.log_two_lt_d9]
  have hβ_band : ∀ᶠ k in atTop, (1 / 2 : ℝ) ≤ remBeta (m k) (n k) (N k) ∧
      remBeta (m k) (n k) (N k) ≤ Real.sqrt 2 := by
    filter_upwards [eventually_ge_atTop 2] with k hk
    have hmk : 2 ≤ m k := by
      dsimp only [m]
      calc 2 ≤ 4 ^ 1 := by norm_num
        _ ≤ 4 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hnk : 1 ≤ n k := by change 1 ≤ 2 * k ^ 3 + 1; omega
    have hsq := remBeta_sq hmk hnk (N k)
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
    have hlog_pos : 0 < Real.log (m k : ℝ) := Real.log_pos (by exact_mod_cast hmk)
    have hβ_sq : remBeta (m k) (n k) (N k) ^ 2 =
        2 * (k : ℝ) ^ 4 / (((2 * k ^ 3 + 1 : ℕ) : ℝ) * ((k : ℝ) * Real.log 4)) := by
      have hsub : ((N k - 1 : ℕ) : ℝ) = (k : ℝ) ^ 4 := by
        dsimp only [N]; rw [show k ^ 4 + 1 - 1 = k ^ 4 by omega]; push_cast; rfl
      rw [← hlogm k, div_mul_eq_div_div, ← hsub]
      change remBeta (m k) (n k) (N k) ^ 2 =
        2 * ((N k - 1 : ℕ) : ℝ) / (n k : ℝ) / Real.log (m k : ℝ)
      rw [← hsq, mul_div_cancel_right₀ _ hlog_pos.ne']
    have hk_ge2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
    have hlo_sq : (1 / 2 : ℝ) ^ 2 ≤ remBeta (m k) (n k) (N k) ^ 2 := by
      rw [hβ_sq, le_div_iff₀ (by positivity)]
      push_cast
      have h1 : (1 : ℝ) ≤ (k : ℝ) ^ 3 := one_le_pow₀ (by linarith)
      have h2 : (2 * (k : ℝ) ^ 3 + 1) * ((k : ℝ) * Real.log 4) ≤ (9 / 2 : ℝ) * (k : ℝ) ^ 4 := by
        have h3 : (2 * (k : ℝ) ^ 3 + 1) * (k : ℝ) ≤ 3 * (k : ℝ) ^ 4 := by
          have : (k : ℝ) ^ 3 * (k : ℝ) = (k : ℝ) ^ 4 := by ring
          nlinarith
        have h4 : 0 ≤ (2 * (k : ℝ) ^ 3 + 1) * (k : ℝ) := by positivity
        nlinarith [mul_le_mul_of_nonneg_left hlog4_lt.le h4]
      nlinarith [pow_nonneg hk_pos.le 4]
    have hhi_sq : remBeta (m k) (n k) (N k) ^ 2 ≤ Real.sqrt 2 ^ 2 := by
      rw [Real.sq_sqrt (by norm_num), hβ_sq, div_le_iff₀ (by positivity)]
      push_cast
      have h1 : 2 * (k : ℝ) ^ 4 ≤ (2 * (k : ℝ) ^ 3 + 1) * (k : ℝ) := by
        have : (k : ℝ) ^ 3 * (k : ℝ) = (k : ℝ) ^ 4 := by ring
        nlinarith
      have h2 : 0 ≤ (2 * (k : ℝ) ^ 3 + 1) * (k : ℝ) := by positivity
      have h3 : (2 * (k : ℝ) ^ 3 + 1) * (k : ℝ) ≤
          (2 * (k : ℝ) ^ 3 + 1) * ((k : ℝ) * Real.log 4) := by
        have := mul_le_mul_of_nonneg_left hlog4_gt.le h2
        linarith
      nlinarith
    exact ⟨le_of_sq_le_sq hlo_sq (remBeta_nonneg _ _ _),
      le_of_sq_le_sq hhi_sq (Real.sqrt_nonneg 2)⟩
  refine ⟨m, n, N, hm, hn, hN, ⟨1 / 2, by norm_num, hβ_band.mono fun _ h ↦ h.1⟩, hmN, hNn,
    fun k ↦ isSumProductModel_canonicalFactors _ _ _,
    hβ_band.mono fun _ h ↦ ⟨h.2, remLimitZ_of_le h.2⟩⟩

/-- **Intended-domain non-vacuity witness (low temperature $\beta > \sqrt{2}$, $Z < 0$)**:
the canonical sum-product ensemble on `sumProductMeasure (2^k) (k^3 + 1) (k^4 + 1)` satisfies
all hypotheses of Theorems 1(ii) and 2(ii) strictly inside the low-temperature frozen phase
$\beta > \sqrt{2}$ where $Z < 0$. -/
theorem exists_low_temp_sumProduct_witness :
    ∃ m n N : ℕ → ℕ,
      Tendsto m atTop atTop ∧ Tendsto n atTop atTop ∧ Tendsto N atTop atTop ∧
      (∃ β₀ : ℝ, 0 < β₀ ∧ ∀ᶠ k in atTop, β₀ ≤ remBeta (m k) (n k) (N k)) ∧
      (fun k ↦ Real.log (m k : ℝ)) =o[atTop] (fun k ↦ (N k : ℝ) ^ ((1 : ℝ) / 3)) ∧
      (fun k ↦ (N k : ℝ)) =o[atTop] (fun k ↦ (n k : ℝ) ^ 3) ∧
      (∀ k, IsSumProductModel (sumProductMeasure (m k) (n k) (N k))
        (canonicalFactors (m k) (n k) (N k))) ∧
      (∀ᶠ k in atTop, Real.sqrt 2 < remBeta (m k) (n k) (N k) ∧
        remLimitZ (m k) (n k) (N k) < 0) := by
  let m : ℕ → ℕ := fun k ↦ 2 ^ k
  let n : ℕ → ℕ := fun k ↦ k ^ 3 + 1
  let N : ℕ → ℕ := fun k ↦ k ^ 4 + 1
  have hm : Tendsto m atTop atTop :=
    tendsto_atTop_mono (fun k ↦ Nat.le_of_lt Nat.lt_two_pow_self) tendsto_id
  have hn : Tendsto n atTop atTop := tendsto_nat_pow_add_atTop 3 1 (by norm_num)
  have hN : Tendsto N atTop atTop := tendsto_nat_pow_add_atTop 4 1 (by norm_num)
  have hlogm (k : ℕ) : Real.log (m k : ℝ) = (k : ℝ) * Real.log 2 := by
    dsimp only [m]; push_cast; rw [Real.log_pow]
  have hmN : (fun k ↦ Real.log (m k : ℝ)) =o[atTop] (fun k ↦ (N k : ℝ) ^ ((1 : ℝ) / 3)) := by
    simpa only [hlogm, mul_comm _ (Real.log 2)] using
      isLittleO_linear_rpow_four_thirds.const_mul_left (Real.log 2)
  have hNn : (fun k ↦ (N k : ℝ)) =o[atTop] (fun k ↦ (n k : ℝ) ^ 3) := by
    simpa only [one_mul] using isLittleO_quartic_cube_cubic 1 (by norm_num)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_lt : Real.log 2 < 3 / 4 := by linarith [Real.log_two_lt_d9]
  have hβ_gt : ∀ᶠ k in atTop, Real.sqrt 2 < remBeta (m k) (n k) (N k) := by
    filter_upwards [eventually_ge_atTop 2] with k hk
    have hmk : 2 ≤ m k := by
      dsimp only [m]
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hnk : 1 ≤ n k := by change 1 ≤ k ^ 3 + 1; omega
    have hsq := remBeta_sq hmk hnk (N k)
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
    have hlog_pos : 0 < Real.log (m k : ℝ) := Real.log_pos (by exact_mod_cast hmk)
    have hβ_sq : remBeta (m k) (n k) (N k) ^ 2 =
        2 * (k : ℝ) ^ 4 / (((k ^ 3 + 1 : ℕ) : ℝ) * ((k : ℝ) * Real.log 2)) := by
      have hsub : ((N k - 1 : ℕ) : ℝ) = (k : ℝ) ^ 4 := by
        dsimp only [N]; rw [show k ^ 4 + 1 - 1 = k ^ 4 by omega]; push_cast; rfl
      rw [← hlogm k, div_mul_eq_div_div, ← hsub]
      change remBeta (m k) (n k) (N k) ^ 2 =
        2 * ((N k - 1 : ℕ) : ℝ) / (n k : ℝ) / Real.log (m k : ℝ)
      rw [← hsq, mul_div_cancel_right₀ _ hlog_pos.ne']
    have hk_ge2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
    have hgt_sq : Real.sqrt 2 ^ 2 < remBeta (m k) (n k) (N k) ^ 2 := by
      rw [Real.sq_sqrt (by norm_num), hβ_sq, lt_div_iff₀ (by positivity)]
      push_cast
      have hk3 : (8 : ℝ) ≤ (k : ℝ) ^ 3 := by
        calc (8 : ℝ) = (2 : ℝ) ^ 3 := by norm_num
          _ ≤ (k : ℝ) ^ 3 := pow_le_pow_left₀ (by norm_num) hk_ge2 3
      have h1 : ((k : ℝ) ^ 3 + 1) * (k : ℝ) ≤ (9 / 8 : ℝ) * (k : ℝ) ^ 4 := by
        have : (k : ℝ) ^ 3 * (k : ℝ) = (k : ℝ) ^ 4 := by ring
        nlinarith
      have h2 : 0 < ((k : ℝ) ^ 3 + 1) * (k : ℝ) := by positivity
      have h3 : ((k : ℝ) ^ 3 + 1) * ((k : ℝ) * Real.log 2) <
          (3 / 4 : ℝ) * (((k : ℝ) ^ 3 + 1) * (k : ℝ)) := by
        have := mul_lt_mul_of_pos_left hlog2_lt h2
        linarith
      nlinarith [pow_pos hk_pos 4]
    by_contra hle
    push Not at hle
    exact not_lt_of_ge (pow_le_pow_left₀ (remBeta_nonneg _ _ _) hle 2) hgt_sq
  refine ⟨m, n, N, hm, hn, hN, ⟨Real.sqrt 2, Real.sqrt_pos.mpr two_pos,
    hβ_gt.mono fun _ h ↦ h.le⟩, hmN, hNn, fun k ↦ isSumProductModel_canonicalFactors _ _ _, ?_⟩
  filter_upwards [eventually_ge_atTop 2, hβ_gt] with k hk hgt
  have hmk : 2 ≤ m k := by
    dsimp only [m]
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hlog_pos : 0 < Real.log (m k : ℝ) := Real.log_pos (by exact_mod_cast hmk)
  refine ⟨hgt, ?_⟩
  rw [remLimitZ_of_gt hgt]
  have hpos : 0 < (remBeta (m k) (n k) (N k) - Real.sqrt 2) ^ 2 / 4 * Real.log (m k : ℝ) :=
    mul_pos (div_pos (sq_pos_of_pos (sub_pos.mpr hgt)) (by norm_num)) hlog_pos
  linarith

end NonVacuityWitnesses

end Papers.arxiv_2607_04047

end
