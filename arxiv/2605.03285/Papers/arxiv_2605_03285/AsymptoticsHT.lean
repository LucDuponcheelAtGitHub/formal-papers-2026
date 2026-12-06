module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tsubasa Ito, Shonosuke Sugasawa, "Causal
   Small Area Estimation with Survey-only Covariates", arXiv:2605.03285,
   https://arxiv.org/abs/2605.03285. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_03285.AsymptoticsNuisanceL2

/-!
# Horvitz–Thompson Area-ATE Remainder Convergence and Asymptotic Normality

Establishes the $\sqrt{n}$-scale empirical-process and population second-order remainder bounds
(`tendstoInMeasure_sqrt_mul_empProcRem_zero`, `tendstoInMeasure_sqrt_mul_popRem_zero`) and
Theorem 3 (`thm:an`) for the cross-fitted Horvitz–Thompson area-ATE estimator
$\widehat{\tau}_j^{\mathrm{HT}}$ (`sqrt_mul_htAreaATE_sub_linear_repr`,
`tendstoInDistribution_sqrt_mul_htAreaATE_sub`) in
*Causal Small Area Estimation with Survey-only Covariates* (`arXiv:2605.03285`).

## Main declarations

- `Papers.arxiv_2605_03285.tendstoInMeasure_sqrt_mul_empProcRem_zero`: $\sqrt{n}\, R_{n1}
  \xrightarrow{p} 0$ (`main.tex:1745-1779`).
- `Papers.arxiv_2605_03285.tendstoInMeasure_sqrt_mul_popRem_zero`: $\sqrt{n}\, R_{n2}
  \xrightarrow{p} 0$ (`main.tex:1783-1805`).
- `Papers.arxiv_2605_03285.sqrt_mul_htAreaATE_sub_linear_repr`: asymptotic linear
  representation of $\widehat{\tau}_j^{\mathrm{HT}}$ (`thm:an`).
- `Papers.arxiv_2605_03285.tendstoInDistribution_sqrt_mul_htAreaATE_sub`: asymptotic normality
  of $\widehat{\tau}_j^{\mathrm{HT}}$ (`thm:an`).

## Source correspondence

Source: `main.tex` (`arXiv:2605.03285`), Section 3.4 and Appendix S4 (`main.tex:1745-1805`).
-/

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology InnerProductSpace

namespace Papers.arxiv_2605_03285

public section

section AsymptoticsHT

variable {Ω 𝒳 𝒵 𝒜 : Type*} [mΩ : MeasurableSpace Ω]
  [MeasurableSpace 𝒳] [MeasurableSpace 𝒵] [MeasurableSpace 𝒜]
  {P : Measure Ω} [IsProbabilityMeasure P]
  {X : ℕ → Ω → 𝒳} {Z : ℕ → Ω → 𝒵} {A : ℕ → Ω → 𝒜} {T S : ℕ → Ω → Bool}
  {Y : ℕ → Bool → Ω → ℝ}
  {πS : 𝒳 → 𝒜 → ℝ} {πA₀ : 𝒜 → 𝒳 → 𝒵 → ℝ} {e₀ : 𝒳 → 𝒵 → ℝ} {m₀ : Bool → 𝒳 → 𝒵 → ℝ}
  {K : ℕ} {fold : ∀ n, Fin n → Fin K}
  {mHat : ℕ → Fin K → Ω → Bool → 𝒳 → 𝒵 → ℝ}
  {eHat : ℕ → Fin K → Ω → 𝒳 → 𝒵 → ℝ}
  {πAHat : ℕ → Fin K → Ω → 𝒜 → 𝒳 → 𝒵 → ℝ}

/-- **Empirical-process remainder convergence (`main.tex:1745-1779`)**: under `(SA1)`–`(SA3)`,
$\sqrt{n}\, R_{n1} \xrightarrow{p} 0$. -/
theorem tendstoInMeasure_sqrt_mul_empProcRem_zero
    [StandardBorelSpace Ω] [MeasurableSingletonClass 𝒜]
    {Θ : Type*} [MeasurableSpace Θ] {θHat : ℕ → Fin K → Ω → Θ}
    {mEval : Θ → Bool → 𝒳 → 𝒵 → ℝ} {eEval : Θ → 𝒳 → 𝒵 → ℝ}
    {πAEval : Θ → 𝒜 → 𝒳 → 𝒵 → ℝ}
    (hX : ∀ m, Measurable (X m)) (hZ : ∀ m, Measurable (Z m))
    (hA : ∀ m, Measurable (A m)) (hT : ∀ m, Measurable (T m)) (hS : ∀ m, Measurable (S m))
    (hY_meas : ∀ m t, Measurable (Y m t))
    (hindep : iIndepFun (unitTuple Y X Z T A S) P)
    (hident : ∀ m, IdentDistrib (unitTuple Y X Z T A S m) (unitTuple Y X Z T A S 0) P P)
    (hπS : IsSamplingProb P (X 0) (A 0) (S 0) πS)
    (hπA₀ : IsSampleAreaProb P (X 0) (Z 0) (A 0) (S 0) πA₀)
    (he₀ : IsSamplePropensity P (X 0) (Z 0) (T 0) (S 0) e₀)
    (hm₀ : IsOutcomeRegression P (X 0) (Z 0) (T 0) (S 0) (realizedOutcome (T 0) (Y 0)) m₀)
    (hA2 : IsSampleUnconfounded P (X 0) (Z 0) (T 0) (S 0) (Y 0) (hX 0) (hZ 0))
    (hov : HasAreaCausalOverlap πS πA₀ e₀) (j : 𝒜)
    (hSA1 : HasSecondMoments P (T 0) (Y 0))
    (hSA2 : HasQuarterRateConvergence P (X 0) (Z 0) (S 0) m₀ e₀ πA₀ mHat eHat πAHat j)
    (hθ_meas : ∀ n k, Measurable (θHat n k))
    (hSA3 : ∀ n, IsCrossFittedIndep P (fold n) (θHat n) (unitTuple Y X Z T A S))
    (hmEval : ∀ b, Measurable (fun p : Θ × 𝒳 × 𝒵 ↦ mEval p.1 b p.2.1 p.2.2))
    (heEval : Measurable (fun p : Θ × 𝒳 × 𝒵 ↦ eEval p.1 p.2.1 p.2.2))
    (hπAEval : Measurable (fun p : Θ × 𝒳 × 𝒵 ↦ πAEval p.1 j p.2.1 p.2.2))
    (hm_eq : ∀ n k ω, mHat n k ω = mEval (θHat n k ω))
    (he_eq : ∀ n k ω, eHat n k ω = eEval (θHat n k ω))
    (hπA_eq : ∀ n k ω, πAHat n k ω = πAEval (θHat n k ω)) :
    TendstoInMeasure P (fun (n : ℕ) ω ↦ (√(n : ℝ)) * ((n : ℝ)⁻¹ * ∑ i : Fin n,
      ((drScore πS (areaProb P (A 0)) (crossFittedOutcomeReg (fold n) (mHat n · ω) i)
          (crossFittedPropensity (fold n) (eHat n · ω) i)
          (crossFittedAreaProb (fold n) (πAHat n · ω) i) j
          (realizedOutcome (T i.1) (Y i.1) ω)
          (X i.1 ω) (Z i.1 ω) (T i.1 ω) (A i.1 ω) (S i.1 ω) -
        drScore πS (areaProb P (A 0)) m₀ e₀ πA₀ j
          (realizedOutcome (T i.1) (Y i.1) ω)
          (X i.1 ω) (Z i.1 ω) (T i.1 ω) (A i.1 ω) (S i.1 ω)) -
        ∫ ω', (drScore πS (areaProb P (A 0)) (mHat n (fold n i) ω)
            (eHat n (fold n i) ω) (πAHat n (fold n i) ω) j
            (realizedOutcome (T 0) (Y 0) ω')
            (X 0 ω') (Z 0 ω') (T 0 ω') (A 0 ω') (S 0 ω') -
          drScore πS (areaProb P (A 0)) m₀ e₀ πA₀ j
            (realizedOutcome (T 0) (Y 0) ω')
            (X 0 ω') (Z 0 ω') (T 0 ω') (A 0 ω') (S 0 ω')) ∂P)))
      atTop 0 := by
  classical
  obtain ⟨ε, hε, hπS_Ioo, hπA₀_Ioo, he₀_Ioo⟩ := hasAreaCausalOverlap_iff.mp hov
  obtain ⟨δ, C_π, hδ, hC_π, hm_m, he_m, hπA_m, hm_2, he_ov, hπA_bd⟩ := hSA2.1
  have hp_pos := areaProb_pos_of_overlap (hX 0) (hZ 0) (hA 0) (hS 0) hπS hπA₀ hov j
  have hr_2 := memLp_resid_zero (hX 0) (hZ 0) (hA 0) (hT 0) (hS 0)
    (hY_meas 0 false) (hY_meas 0 true) hπS he₀ hm₀ hA2 hov hSA1
  have hY_2Q : ∀ t, MemLp (Y 0 t) 2 (sampledMeasure P (S 0)) := fun t ↦
    memLp_two_potential_sampled_of_realized (hX 0) (hZ 0) (hA 0) (hT 0) (hS 0)
      (hY_meas 0 false) (hY_meas 0 true) hSA1 hπS he₀ hA2 hov t
  have hm₀_2Q : ∀ t, MemLp (fun ω' ↦ m₀ t (X 0 ω') (Z 0 ω')) 2 (sampledMeasure P (S 0)) :=
    fun t ↦ memLp_two_outcomeReg_of_sampled (hX 0) (hZ 0) (hA 0) (hT 0) (hS 0)
      (hY_meas 0 false) (hY_meas 0 true) (hY_2Q false) (hY_2Q true) hπS he₀ hm₀ hA2 hov t
  let nrm : Bool → Θ → ℝ := fun t θ ↦ l2SurveyNorm P (X 0) (Z 0) (S 0) (mEval θ t) (m₀ t)
  have hnrm_meas : ∀ t, Measurable (nrm t) := fun t ↦ by
    let g : Θ × Ω → ℝ :=
      fun p ↦ (mEval p.1 t (X 0 p.2) (Z 0 p.2) - m₀ t (X 0 p.2) (Z 0 p.2)) ^ 2
    have hg : Measurable g :=
      (((hmEval t).comp (measurable_fst.prodMk
        (((hX 0).comp measurable_snd).prodMk ((hZ 0).comp measurable_snd)))).sub
        ((isOutcomeRegression_meas hm₀ t).comp
          (((hX 0).comp measurable_snd).prodMk ((hZ 0).comp measurable_snd)))).pow_const 2
    exact hg.stronglyMeasurable.integral_prod_right'.measurable.sqrt
  let goodM : (Bool → 𝒳 → 𝒵 → ℝ) → Prop := fun m ↦
    l2SurveyNorm P (X 0) (Z 0) (S 0) (m false) (m₀ false) ≤ 1 ∧
      l2SurveyNorm P (X 0) (Z 0) (S 0) (m true) (m₀ true) ≤ 1
  have hgood_θ : MeasurableSet {θ : Θ | goodM (mEval θ)} :=
    ((hnrm_meas false) measurableSet_Iic).inter ((hnrm_meas true) measurableSet_Iic)
  let mEval' : Θ → Bool → 𝒳 → 𝒵 → ℝ := fun θ ↦ if goodM (mEval θ) then mEval θ else m₀
  let mHat' : ℕ → Fin K → Ω → Bool → 𝒳 → 𝒵 → ℝ :=
    fun n k ω ↦ if goodM (mHat n k ω) then mHat n k ω else m₀
  have hm_eq' : ∀ n k ω, mHat' n k ω = mEval' (θHat n k ω) := fun n k ω ↦ by
    dsimp only [mHat', mEval']; rw [hm_eq n k ω]
  have hmEval' : ∀ b, Measurable (fun p : Θ × 𝒳 × 𝒵 ↦ mEval' p.1 b p.2.1 p.2.2) := fun b ↦ by
    have heq : (fun p : Θ × 𝒳 × 𝒵 ↦ mEval' p.1 b p.2.1 p.2.2) =
        fun p ↦ if goodM (mEval p.1) then mEval p.1 b p.2.1 p.2.2 else m₀ b p.2.1 p.2.2 := by
      ext p; dsimp only [mEval']; split_ifs <;> rfl
    rw [heq]
    exact Measurable.ite (hgood_θ.preimage measurable_fst) (hmEval b)
      ((isOutcomeRegression_meas hm₀ b).comp measurable_snd)
  have hm_m' : ∀ n k t, Measurable (fun p : Ω × 𝒳 × 𝒵 ↦ mHat' n k p.1 t p.2.1 p.2.2) :=
    fun n k t ↦ by
      have heq : (fun p : Ω × 𝒳 × 𝒵 ↦ mHat' n k p.1 t p.2.1 p.2.2) =
          fun p ↦ mEval' (θHat n k p.1) t p.2.1 p.2.2 := by
        ext p; rw [hm_eq' n k p.1]
      rw [heq]; exact (hmEval' t).comp (((hθ_meas n k).comp measurable_fst).prodMk measurable_snd)
  have hm_2' : ∀ n k ω t,
      MemLp (fun ω' ↦ mHat' n k ω t (X 0 ω') (Z 0 ω')) 2 (sampledMeasure P (S 0)) :=
    fun n k ω t ↦ by
      dsimp only [mHat']; split_ifs
      · exact hm_2 n k ω t
      · exact hm₀_2Q t
  have hSA2' : HasQuarterRateConvergence P (X 0) (Z 0) (S 0) m₀ e₀ πA₀ mHat' eHat πAHat j := by
    refine ⟨⟨δ, C_π, hδ, hC_π, hm_m', he_m, hπA_m, hm_2', he_ov, hπA_bd⟩,
      fun k t ↦ tendstoInMeasure_of_abs_le_ae (fun n ↦ Eventually.of_forall fun ω ↦ ?_)
        (hSA2.2.1 k t), hSA2.2.2.1, hSA2.2.2.2⟩
    have hnn : 0 ≤ l2SurveyNorm P (X 0) (Z 0) (S 0) (mHat' n k ω t) (m₀ t) := by
      rw [l2SurveyNorm_def]; exact Real.sqrt_nonneg _
    rw [abs_of_nonneg (mul_nonneg (by positivity) hnn)]
    dsimp only [mHat']; split_ifs
    · exact le_rfl
    · simp only [l2SurveyNorm_def, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow, integral_zero, Real.sqrt_zero, mul_zero]
      exact mul_nonneg (by positivity) (Real.sqrt_nonneg _)
  have hm_l2_bd' : ∀ n k ω t, l2SurveyNorm P (X 0) (Z 0) (S 0) (mHat' n k ω t) (m₀ t) ≤ 1 :=
    fun n k ω t ↦ by
      dsimp only [mHat']; split_ifs with hgood
      · cases t
        · exact hgood.1
        · exact hgood.2
      · simp [l2SurveyNorm_def]
  let 𝒲_t := (ℝ × ℝ) × (𝒳 × 𝒵) × (Bool × 𝒜 × Bool)
  let Δ' : Θ → 𝒲_t → ℝ := fun θ w ↦
    drScore πS (areaProb P (A 0)) (mEval' θ) (eEval θ) (πAEval θ) j
      (if w.2.2.1 then w.1.2 else w.1.1) w.2.1.1 w.2.1.2 w.2.2.1 w.2.2.2.1 w.2.2.2.2 -
    drScore πS (areaProb P (A 0)) m₀ e₀ πA₀ j
      (if w.2.2.1 then w.1.2 else w.1.1) w.2.1.1 w.2.1.2 w.2.2.1 w.2.2.2.1 w.2.2.2.2
  have hΔ'_meas : Measurable (Function.uncurry Δ') :=
    (measurable_drScore_theta_w hπS j hmEval' heEval hπAEval).sub
      ((measurable_drScore_w hπS hπA₀ he₀ hm₀ j).comp measurable_snd)
  have hy_eq : ∀ m ω', (if T m ω' = true then Y m true ω' else Y m false ω') = Y m (T m ω') ω' :=
    fun m ω' ↦ by cases T m ω' <;> rfl
  have hΔ'_pt : ∀ n k ω ω', Δ' (θHat n k ω) (unitTuple Y X Z T A S 0 ω') =
      drScore πS (areaProb P (A 0)) (mHat' n k ω) (eHat n k ω) (πAHat n k ω) j
        (realizedOutcome (T 0) (Y 0) ω') (X 0 ω') (Z 0 ω') (T 0 ω') (A 0 ω') (S 0 ω') -
      drScore πS (areaProb P (A 0)) m₀ e₀ πA₀ j
        (realizedOutcome (T 0) (Y 0) ω') (X 0 ω') (Z 0 ω') (T 0 ω') (A 0 ω') (S 0 ω') := by
    intro n k ω ω'
    dsimp only [Δ']; rw [unitTuple_def]; dsimp only
    rw [hy_eq 0 ω', ← hm_eq', ← he_eq, ← hπA_eq, ← realizedOutcome_apply (T 0) (Y 0) ω']
  have hΔ'_2 : ∀ n k ω, MemLp (fun ω' ↦ Δ' (θHat n k ω) (unitTuple Y X Z T A S 0 ω')) 2 P :=
    fun n k ω ↦ by
      have hm_part := (integrable_and_integral_drScore_m_diff_sq_le (hX 0) (hZ 0) (hA 0) (hS 0)
        (hT 0) hπS hπA₀ hov j hε hδ hC_π (fun x ↦ (hπS_Ioo j x).1.le)
        (m := mHat' n k ω) (e := eHat n k ω) (πA := πAHat n k ω)
        (fun t ↦ (hm_m' n k t).comp ((measurable_const (a := ω)).prodMk measurable_id))
        (isOutcomeRegression_meas hm₀)
        ((he_m n k).comp ((measurable_const (a := ω)).prodMk measurable_id))
        ((hπA_m n k).comp ((measurable_const (a := ω)).prodMk measurable_id))
        (he_ov n k ω) (hπA_bd n k ω)
        (fun t ↦ (hm_2' n k ω t).sub (hm₀_2Q t)) (realizedOutcome (T 0) (Y 0))).1
      let B_c := (ε * areaProb P (A 0) j)⁻¹ *
        ((1 + C_π * δ⁻¹) + 2 * C_π * (δ * ε)⁻¹ + ε⁻¹) * (2 * 0 + 1 + (C_π + 1))
      have hm_zero_bd : ∀ t, ∀ᵐ ω' ∂(sampledMeasure P (S 0)),
          |m₀ t (X 0 ω') (Z 0 ω') - m₀ t (X 0 ω') (Z 0 ω')| ≤ 0 := fun _ ↦
        Eventually.of_forall fun _ ↦ by simp
      have hdom := drScore_diff_sq_ae_dom (T := T) (hS 0) j hp_pos hε hδ hC_π le_rfl
        (fun x ↦ (hπS_Ioo j x).1.le) hπA₀_Ioo he₀_Ioo hm_zero_bd (he_ov n k ω) (hπA_bd n k ω)
        (realizedOutcome (T 0) (Y 0))
      have hG : Integrable (fun ω' ↦ 2 * B_c ^ 2 + 2 * B_c ^ 2 *
          (boolInd (S 0 ω') *
            (realizedOutcome (T 0) (Y 0) ω' - m₀ (T 0 ω') (X 0 ω') (Z 0 ω'))) ^ 2) P :=
        (integrable_const _).add (hr_2.integrable_sq.const_mul _)
      have hscore_m0 : Measurable (Function.uncurry fun θ (w : 𝒲_t) ↦
          drScore πS (areaProb P (A 0)) m₀ (eEval θ) (πAEval θ) j
            (if w.2.2.1 then w.1.2 else w.1.1) w.2.1.1 w.2.1.2 w.2.2.1 w.2.2.2.1 w.2.2.2.2) :=
        measurable_drScore_theta_w (mEval := fun _ ↦ m₀) hπS j
          (fun t ↦ (isOutcomeRegression_meas hm₀ t).comp measurable_snd) heEval hπAEval
      have hfeπ_meas : Measurable (fun ω' ↦ drScore πS (areaProb P (A 0)) m₀ (eHat n k ω)
          (πAHat n k ω) j (realizedOutcome (T 0) (Y 0) ω')
            (X 0 ω') (Z 0 ω') (T 0 ω') (A 0 ω') (S 0 ω') -
          drScore πS (areaProb P (A 0)) m₀ e₀ πA₀ j (realizedOutcome (T 0) (Y 0) ω')
            (X 0 ω') (Z 0 ω') (T 0 ω') (A 0 ω') (S 0 ω')) := by
        have hm := (hscore_m0.sub ((measurable_drScore_w (pArea := areaProb P (A 0))
          hπS hπA₀ he₀ hm₀ j).comp measurable_snd)).comp
            ((measurable_const (a := θHat n k ω)).prodMk
              (measurable_unitTuple hX hZ hA hT hS hY_meas 0))
        convert hm using 1; ext ω'; dsimp only [Function.comp_apply, Function.uncurry, Pi.sub_apply]
        rw [unitTuple_def]; dsimp only
        rw [hy_eq 0 ω', ← he_eq, ← hπA_eq, ← realizedOutcome_apply (T 0) (Y 0) ω']
      have hfeπ_int : Integrable (fun ω' ↦ (drScore πS (areaProb P (A 0)) m₀ (eHat n k ω)
          (πAHat n k ω) j (realizedOutcome (T 0) (Y 0) ω')
            (X 0 ω') (Z 0 ω') (T 0 ω') (A 0 ω') (S 0 ω') -
          drScore πS (areaProb P (A 0)) m₀ e₀ πA₀ j (realizedOutcome (T 0) (Y 0) ω')
            (X 0 ω') (Z 0 ω') (T 0 ω') (A 0 ω') (S 0 ω')) ^ 2) P := by
        refine hG.mono' (hfeπ_meas.pow_const 2).aestronglyMeasurable ?_
        filter_upwards [hdom] with ω' hω'
        rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hω'
      refine (memLp_two_iff_integrable_sq
        ((hΔ'_meas.comp (measurable_const.prodMk
          (measurable_unitTuple hX hZ hA hT hS hY_meas 0))).aestronglyMeasurable)).mpr ?_
      refine ((hm_part.const_mul 2).add (hfeπ_int.const_mul 2)).mono'
        (((hΔ'_meas.comp (measurable_const.prodMk
          (measurable_unitTuple hX hZ hA hT hS hY_meas 0))).pow_const 2).aestronglyMeasurable)
        (Eventually.of_forall fun ω' ↦ ?_)
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      dsimp only [Function.comp_apply, Function.uncurry, Pi.add_apply]
      rw [hΔ'_pt]
      nlinarith [sq_nonneg ((drScore πS (areaProb P (A 0)) (mHat' n k ω) (eHat n k ω)
        (πAHat n k ω) j (realizedOutcome (T 0) (Y 0) ω') (X 0 ω') (Z 0 ω') (T 0 ω')
        (A 0 ω') (S 0 ω') - drScore πS (areaProb P (A 0)) m₀ (eHat n k ω) (πAHat n k ω) j
        (realizedOutcome (T 0) (Y 0) ω') (X 0 ω') (Z 0 ω') (T 0 ω') (A 0 ω') (S 0 ω')) -
        (drScore πS (areaProb P (A 0)) m₀ (eHat n k ω) (πAHat n k ω) j
        (realizedOutcome (T 0) (Y 0) ω') (X 0 ω') (Z 0 ω') (T 0 ω') (A 0 ω') (S 0 ω') -
        drScore πS (areaProb P (A 0)) m₀ e₀ πA₀ j (realizedOutcome (T 0) (Y 0) ω')
        (X 0 ω') (Z 0 ω') (T 0 ω') (A 0 ω') (S 0 ω')))]
  have hlim' : ∀ k, Tendsto (fun n ↦ ∫ ω, (∫ ω', Δ' (θHat n k ω)
      (unitTuple Y X Z T A S 0 ω') ^ 2 ∂P) ∂P) atTop (𝓝 0) := fun k ↦ by
    simp_rw [hΔ'_pt]
    exact tendsto_integral_drScore_diff_sq_zero (hX 0) (hZ 0) (hA 0) (hT 0) (hS 0)
      (hY_meas 0 false) (hY_meas 0 true) hπS hπA₀ he₀ hm₀ hA2 hov j hSA1 hSA2' zero_le_one
      hm_l2_bd' k
  have hemp' : TendstoInMeasure P (fun (n : ℕ) ω ↦ (√(n : ℝ)) * ((n : ℝ)⁻¹ * ∑ i : Fin n,
      ((drScore πS (areaProb P (A 0)) (crossFittedOutcomeReg (fold n) (mHat' n · ω) i)
          (crossFittedPropensity (fold n) (eHat n · ω) i)
          (crossFittedAreaProb (fold n) (πAHat n · ω) i) j
          (realizedOutcome (T i.1) (Y i.1) ω)
          (X i.1 ω) (Z i.1 ω) (T i.1 ω) (A i.1 ω) (S i.1 ω) -
        drScore πS (areaProb P (A 0)) m₀ e₀ πA₀ j
          (realizedOutcome (T i.1) (Y i.1) ω)
          (X i.1 ω) (Z i.1 ω) (T i.1 ω) (A i.1 ω) (S i.1 ω)) -
        ∫ ω', (drScore πS (areaProb P (A 0)) (mHat' n (fold n i) ω)
            (eHat n (fold n i) ω) (πAHat n (fold n i) ω) j
            (realizedOutcome (T 0) (Y 0) ω')
            (X 0 ω') (Z 0 ω') (T 0 ω') (A 0 ω') (S 0 ω') -
          drScore πS (areaProb P (A 0)) m₀ e₀ πA₀ j
            (realizedOutcome (T 0) (Y 0) ω')
            (X 0 ω') (Z 0 ω') (T 0 ω') (A 0 ω') (S 0 ω')) ∂P))) atTop 0 := by
    refine (tendstoInMeasure_fold_empProc_sqrt_zero
      (measurable_unitTuple hX hZ hA hT hS hY_meas) hindep hident hθ_meas hSA3 hΔ'_meas hΔ'_2
      (fun n k i ↦ by
        have hm := memLp_drScore_diff_joint hX hZ hA hT hS hY_meas hident hπS hπA₀ he₀ hm₀ hA2
          hov j hSA1 hSA2' hm_l2_bd' hθ_meas hSA3 hmEval' heEval hπAEval hm_eq' he_eq hπA_eq n
          i.1
        rw [i.2] at hm
        refine hm.ae_eq (Eventually.of_forall fun ω ↦ ?_)
        dsimp only [Δ']; rw [unitTuple_def]; dsimp only
        rw [hy_eq i.1.1 ω, ← hm_eq', ← he_eq, ← hπA_eq, ← realizedOutcome_apply (T i.1.1)
          (Y i.1.1) ω])
      hlim').congr' (Eventually.of_forall fun n ↦ Eventually.of_forall fun ω ↦ ?_)
      (Eventually.of_forall fun _ ↦ rfl)
    congr 1; congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
    have h1 : Δ' (θHat n (fold n i) ω) (unitTuple Y X Z T A S i.1 ω) =
        drScore πS (areaProb P (A 0)) (crossFittedOutcomeReg (fold n) (mHat' n · ω) i)
          (crossFittedPropensity (fold n) (eHat n · ω) i)
          (crossFittedAreaProb (fold n) (πAHat n · ω) i) j
          (realizedOutcome (T i.1) (Y i.1) ω)
          (X i.1 ω) (Z i.1 ω) (T i.1 ω) (A i.1 ω) (S i.1 ω) -
        drScore πS (areaProb P (A 0)) m₀ e₀ πA₀ j
          (realizedOutcome (T i.1) (Y i.1) ω)
          (X i.1 ω) (Z i.1 ω) (T i.1 ω) (A i.1 ω) (S i.1 ω) := by
      dsimp only [Δ']; rw [unitTuple_def]; dsimp only
      rw [hy_eq i.1 ω, ← hm_eq', ← he_eq, ← hπA_eq, ← realizedOutcome_apply (T i.1) (Y i.1) ω,
        show crossFittedOutcomeReg (fold n) (mHat' n · ω) i = mHat' n (fold n i) ω from
          by ext t x z; exact crossFittedOutcomeReg_apply _ _ _ t x z,
        show crossFittedPropensity (fold n) (eHat n · ω) i = eHat n (fold n i) ω from
          by ext x z; exact crossFittedPropensity_apply _ _ _ x z,
        show crossFittedAreaProb (fold n) (πAHat n · ω) i = πAHat n (fold n i) ω from
          by ext a x z; exact crossFittedAreaProb_apply _ _ _ a x z]
    rw [h1, show (fun ω' ↦ Δ' (θHat n (fold n i) ω) (unitTuple Y X Z T A S 0 ω')) = _ from
      funext (hΔ'_pt n (fold n i) ω)]
  refine tendstoInMeasure_of_tendstoInMeasure_ne_tendsto_zero hemp' ?_
  have hbad : ∀ k : Fin K, Tendsto (fun n ↦ P {ω | ¬ goodM (mHat n k ω)}) atTop (𝓝 0) :=
    fun k ↦ by
      have h0 := tendsto_measure_not_le_one_of_quarter_rate (hSA2.2.1 k false)
      have h1 := tendsto_measure_not_le_one_of_quarter_rate (hSA2.2.1 k true)
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (by simpa only [add_zero] using h0.add h1) (fun _ ↦ zero_le) fun n ↦ ?_
      calc P {ω | ¬ goodM (mHat n k ω)}
          ≤ P ({ω | ¬ l2SurveyNorm P (X 0) (Z 0) (S 0) (mHat n k ω false) (m₀ false) ≤ 1} ∪
              {ω | ¬ l2SurveyNorm P (X 0) (Z 0) (S 0) (mHat n k ω true) (m₀ true) ≤ 1}) :=
            measure_mono fun ω hω ↦ by simp only [Set.mem_union, Set.mem_ofPred_eq]; tauto
        _ ≤ P {ω | ¬ l2SurveyNorm P (X 0) (Z 0) (S 0) (mHat n k ω false) (m₀ false) ≤ 1} +
            P {ω | ¬ l2SurveyNorm P (X 0) (Z 0) (S 0) (mHat n k ω true) (m₀ true) ≤ 1} :=
            measure_union_le _ _
  have hbad_sum : ∀ s : Finset (Fin K),
      Tendsto (fun n ↦ ∑ k ∈ s, P {ω | ¬ goodM (mHat n k ω)}) atTop (𝓝 0) := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert k s hk ih =>
        simpa only [Finset.sum_insert hk, add_zero] using (hbad k).add ih
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (hbad_sum Finset.univ) (fun _ ↦ zero_le) fun n ↦ ?_
  refine (measure_mono (t := ⋃ k ∈ (Finset.univ : Finset (Fin K)),
    {ω | ¬ goodM (mHat n k ω)}) fun ω hω ↦ ?_).trans (measure_biUnion_finset_le _ _)
  by_cases hall : ∀ k, goodM (mHat n k ω)
  · exfalso
    have hm_eq_all : ∀ k, mHat' n k ω = mHat n k ω := fun k ↦ by
      dsimp only [mHat']; split_ifs with hneg
      · rfl
      · exact absurd (hall k) hneg
    apply hω
    simp_rw [hm_eq_all]
  · push Not at hall
    rcases hall with ⟨k, hk⟩
    exact Set.mem_biUnion (Finset.mem_univ k) hk

/-- **Population second-order remainder convergence (`main.tex:1783-1805`)**: under
`(SA1)`–`(SA2)`, $\sqrt{n}\, R_{n2} \xrightarrow{p} 0$. -/
theorem tendstoInMeasure_sqrt_mul_popRem_zero
    [StandardBorelSpace Ω] [MeasurableSingletonClass 𝒜]
    (hX₀ : Measurable (X 0)) (hZ₀ : Measurable (Z 0)) (hA₀ : Measurable (A 0))
    (hT₀ : Measurable (T 0)) (hS₀ : Measurable (S 0))
    (hY₀_meas : Measurable (Y 0 false)) (hY₁_meas : Measurable (Y 0 true))
    (hπS : IsSamplingProb P (X 0) (A 0) (S 0) πS)
    (hπA₀ : IsSampleAreaProb P (X 0) (Z 0) (A 0) (S 0) πA₀)
    (he₀ : IsSamplePropensity P (X 0) (Z 0) (T 0) (S 0) e₀)
    (hm₀ : IsOutcomeRegression P (X 0) (Z 0) (T 0) (S 0) (realizedOutcome (T 0) (Y 0)) m₀)
    (hA1 : IsSamplingIgnorable P (X 0) (Z 0) (A 0) (T 0) (S 0) (Y 0) hX₀ hA₀)
    (hA2 : IsSampleUnconfounded P (X 0) (Z 0) (T 0) (S 0) (Y 0) hX₀ hZ₀)
    (hov : HasAreaCausalOverlap πS πA₀ e₀)
    (hA4 : IsAreaIgnorable P (X 0) (Z 0) (A 0) (T 0) (S 0) (Y 0) hX₀ hZ₀) (j : 𝒜)
    (hSA1 : HasSecondMoments P (T 0) (Y 0))
    (hSA2 : HasQuarterRateConvergence P (X 0) (Z 0) (S 0) m₀ e₀ πA₀ mHat eHat πAHat j) :
    TendstoInMeasure P (fun (n : ℕ) ω ↦ (√(n : ℝ)) * ((n : ℝ)⁻¹ * ∑ i : Fin n,
      ((∫ ω', drScore πS (areaProb P (A 0)) (mHat n (fold n i) ω)
          (eHat n (fold n i) ω) (πAHat n (fold n i) ω) j
          (realizedOutcome (T 0) (Y 0) ω')
          (X 0 ω') (Z 0 ω') (T 0 ω') (A 0 ω') (S 0 ω') ∂P) -
        areaATE P (A 0) (Y 0) j))) atTop 0 := by
  obtain ⟨ε, hε, hπS_Ioo, hπA₀_Ioo, he₀_Ioo⟩ := hasAreaCausalOverlap_iff.mp hov
  obtain ⟨δ, C_π, hδ, hC_π, hm_m, he_m, hπA_m, hm_2, he_ov, hπA_bd⟩ := hSA2.1
  have hY₀_2 : MemLp (Y 0 false) 2 P :=
    memLp_two_potential_of_realized hX₀ hZ₀ hA₀ hT₀ hS₀ hY₀_meas hY₁_meas hSA1
      hπS he₀ hA1 hA2 hov false
  have hY₁_2 : MemLp (Y 0 true) 2 P :=
    memLp_two_potential_of_realized hX₀ hZ₀ hA₀ hT₀ hS₀ hY₀_meas hY₁_meas hSA1
      hπS he₀ hA1 hA2 hov true
  have hY_2Q : ∀ t, MemLp (Y 0 t) 2 (sampledMeasure P (S 0)) := fun t ↦
    memLp_two_potential_sampled_of_realized hX₀ hZ₀ hA₀ hT₀ hS₀ hY₀_meas hY₁_meas hSA1
      hπS he₀ hA2 hov t
  have hm₀_2Q : ∀ t, MemLp (fun ω' ↦ m₀ t (X 0 ω') (Z 0 ω')) 2 (sampledMeasure P (S 0)) :=
    fun t ↦ memLp_two_outcomeReg_of_sampled hX₀ hZ₀ hA₀ hT₀ hS₀ hY₀_meas hY₁_meas
      (hY_2Q false) (hY_2Q true) hπS he₀ hm₀ hA2 hov t
  have hp_pos := areaProb_pos_of_overlap hX₀ hZ₀ hA₀ hS₀ hπS hπA₀ hov j
  let C_pop := P.real {ω | S 0 ω = true} * (ε * areaProb P (A 0) j)⁻¹
  have hC_pop : 0 ≤ C_pop := mul_nonneg measureReal_nonneg (inv_nonneg.mpr (mul_pos hε hp_pos).le)
  let Φ_fold : ℕ → Fin K → Ω → ℝ := fun n k ω ↦ C_pop *
    ((l2SurveyNorm P (X 0) (Z 0) (S 0) (πAHat n k ω j) (πA₀ j) +
      C_π * δ⁻¹ * l2SurveyNorm P (X 0) (Z 0) (S 0) (eHat n k ω) e₀) *
    (l2SurveyNorm P (X 0) (Z 0) (S 0) (mHat n k ω true) (m₀ true) +
      l2SurveyNorm P (X 0) (Z 0) (S 0) (mHat n k ω false) (m₀ false)))
  have hfold_pop : ∀ k : Fin K,
      TendstoInMeasure P (fun (n : ℕ) ω ↦ (√(n : ℝ)) * Φ_fold n k ω) atTop 0 := fun k ↦ by
    have hq_e : TendstoInMeasure P (fun (n : ℕ) ω ↦ (C_π * δ⁻¹) *
        ((n : ℝ) ^ ((1 : ℝ) / 4) * l2SurveyNorm P (X 0) (Z 0) (S 0) (eHat n k ω) e₀))
        atTop 0 := by
      convert tendstoInMeasure_const_mul (C_π * δ⁻¹) (hSA2.2.2.1 k) using 1
      ext; change (0 : ℝ) = _ * (0 : ℝ); rw [mul_zero]
    have hfac1 := tendstoInMeasure_add_zero (hSA2.2.2.2 k) hq_e
    have hfac2 := tendstoInMeasure_add_zero (hSA2.2.1 k true) (hSA2.2.1 k false)
    have hprod : TendstoInMeasure P (fun (n : ℕ) ω ↦ C_pop *
        (((n : ℝ) ^ ((1 : ℝ) / 4) * l2SurveyNorm P (X 0) (Z 0) (S 0) (πAHat n k ω j) (πA₀ j) +
          C_π * δ⁻¹ *
            ((n : ℝ) ^ ((1 : ℝ) / 4) * l2SurveyNorm P (X 0) (Z 0) (S 0) (eHat n k ω) e₀)) *
         ((n : ℝ) ^ ((1 : ℝ) / 4) * l2SurveyNorm P (X 0) (Z 0) (S 0) (mHat n k ω true) (m₀ true) +
          (n : ℝ) ^ ((1 : ℝ) / 4) *
            l2SurveyNorm P (X 0) (Z 0) (S 0) (mHat n k ω false) (m₀ false)))) atTop 0 := by
      convert tendstoInMeasure_const_mul C_pop
        (tendstoInMeasure_mul_const_lim (a := (0 : ℝ)) (b := (0 : ℝ)) hfac1 hfac2) using 1
      ext; simp [-mul_eq_zero, -zero_eq_mul]
    refine hprod.congr' (Eventually.of_forall fun (n : ℕ) ↦ Eventually.of_forall fun ω ↦ ?_)
      (Eventually.of_forall fun _ ↦ rfl)
    have hsqrt : (√(n : ℝ)) = (n : ℝ) ^ ((1 : ℝ) / 4) * (n : ℝ) ^ ((1 : ℝ) / 4) := by
      rw [← Real.rpow_add_of_nonneg (Nat.cast_nonneg n) (by norm_num) (by norm_num),
        Real.sqrt_eq_rpow]; norm_num
    dsimp [Φ_fold]; rw [hsqrt]; ring
  refine tendstoInMeasure_of_abs_le_ae (fun (n : ℕ) ↦ Eventually.of_forall fun ω ↦ ?_)
    (tendstoInMeasure_sum_fin Finset.univ fun k _ ↦ hfold_pop k)
  by_cases hn : n = 0
  · subst hn; simp
  · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    have hterm_le : ∀ i : Fin n,
        |(∫ ω', drScore πS (areaProb P (A 0)) (mHat n (fold n i) ω)
            (eHat n (fold n i) ω) (πAHat n (fold n i) ω) j
            (realizedOutcome (T 0) (Y 0) ω')
            (X 0 ω') (Z 0 ω') (T 0 ω') (A 0 ω') (S 0 ω') ∂P) -
          areaATE P (A 0) (Y 0) j| ≤ Φ_fold n (fold n i) ω := by
      intro i; let k := fold n i
      exact abs_popRem_le_quarter_prod hX₀ hZ₀ hA₀ hT₀ hS₀ hY₀_meas hY₁_meas hY₀_2 hY₁_2
        hπS hπA₀ he₀ hm₀ hA1 hA2 hov hA4 j (m := mHat n k ω) (e := eHat n k ω)
        (πA := πAHat n k ω)
        (fun t ↦ (hm_m n k t).comp ((measurable_const (a := ω)).prodMk measurable_id))
        ((he_m n k).comp ((measurable_const (a := ω)).prodMk measurable_id))
        ((hπA_m n k).comp ((measurable_const (a := ω)).prodMk measurable_id))
        hε hδ hC_π (fun x ↦ (hπS_Ioo j x).1.le) (he_ov n k ω) (hπA_bd n k ω)
        (hm_2 n k ω)
        (memLp_survey_diff_of_ae_bound (P := P) (S₀ := S 0) (B := C_π + 1) hX₀ hZ₀
          (f := fun ω x z ↦ πAHat n k ω j x z) (hπA_m n k) (isSampleAreaProb_meas hπA₀ j) ω
          ((hπA_bd n k ω).mono fun ω' hω' ↦ (abs_sub _ _).trans (add_le_add hω'
            (abs_le.mpr ⟨by linarith [(hπA₀_Ioo j (X 0 ω') (Z 0 ω')).1, hε],
              by linarith [(hπA₀_Ioo j (X 0 ω') (Z 0 ω')).2, hε]⟩))))
        (memLp_survey_diff_of_ae_bound (P := P) (S₀ := S 0) (B := 1) hX₀ hZ₀
          (he_m n k) (isSamplePropensity_meas he₀) ω
          ((he_ov n k ω).mono fun ω' hω' ↦ abs_le.mpr
            ⟨by linarith [hω'.1, (he₀_Ioo (X 0 ω') (Z 0 ω')).2, hε, hδ],
             by linarith [hω'.2, (he₀_Ioo (X 0 ω') (Z 0 ω')).1, hε, hδ]⟩))
        ((hm_2 n k ω false).sub (hm₀_2Q false))
        ((hm_2 n k ω true).sub (hm₀_2Q true))
    have hnonneg : ∀ k : Fin K, 0 ≤ (√(n : ℝ)) * Φ_fold n k ω := fun k ↦ by
      have h0 : ∀ f f₀, 0 ≤ l2SurveyNorm P (X 0) (Z 0) (S 0) f f₀ := fun _ _ ↦ Real.sqrt_nonneg _
      have := h0 (πAHat n k ω j) (πA₀ j); have := h0 (eHat n k ω) e₀
      have := h0 (mHat n k ω true) (m₀ true); have := h0 (mHat n k ω false) (m₀ false)
      dsimp [Φ_fold]; positivity
    rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), abs_mul, abs_of_nonneg (by positivity)]
    calc √(n : ℝ) * ((n : ℝ)⁻¹ * |∑ i : Fin n,
          ((∫ ω', drScore πS (areaProb P (A 0)) (mHat n (fold n i) ω)
              (eHat n (fold n i) ω) (πAHat n (fold n i) ω) j
              (realizedOutcome (T 0) (Y 0) ω')
              (X 0 ω') (Z 0 ω') (T 0 ω') (A 0 ω') (S 0 ω') ∂P) -
            areaATE P (A 0) (Y 0) j)|)
        ≤ √(n : ℝ) * ((n : ℝ)⁻¹ * ∑ i : Fin n,
            |(∫ ω', drScore πS (areaProb P (A 0)) (mHat n (fold n i) ω)
                (eHat n (fold n i) ω) (πAHat n (fold n i) ω) j
                (realizedOutcome (T 0) (Y 0) ω')
                (X 0 ω') (Z 0 ω') (T 0 ω') (A 0 ω') (S 0 ω') ∂P) -
              areaATE P (A 0) (Y 0) j|) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _)
            (by positivity)) (Real.sqrt_nonneg _)
      _ ≤ √(n : ℝ) * ((n : ℝ)⁻¹ * ∑ i : Fin n, Φ_fold n (fold n i) ω) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun i _ ↦ hterm_le i) (by positivity)) (Real.sqrt_nonneg _)
      _ = (n : ℝ)⁻¹ * ∑ i : Fin n, (√(n : ℝ)) * Φ_fold n (fold n i) ω := by
          simp only [Finset.mul_sum]; ring_nf
      _ ≤ (n : ℝ)⁻¹ * ∑ _ : Fin n, ∑ k : Fin K, (√(n : ℝ)) * Φ_fold n k ω :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦
            Finset.single_le_sum (fun k _ ↦ hnonneg k) (Finset.mem_univ (fold n i))) (by positivity)
      _ = ∑ k : Fin K, (√(n : ℝ)) * Φ_fold n k ω := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          field_simp [hn_pos.ne']

/-- Population difference $\mathbb{E}[\phi_{ij}(W; \widehat{\eta}^{(-k)}) - \phi_{ij}(W; \eta_0)]$
equals $\mathbb{E}[\phi_{ij}(W; \widehat{\eta}^{(-k)})] - \tau_j$. -/
theorem integral_cf_drScore_sub_oracle
    [StandardBorelSpace Ω] [MeasurableSingletonClass 𝒜]
    (hX₀ : Measurable (X 0)) (hZ₀ : Measurable (Z 0)) (hA₀ : Measurable (A 0))
    (hT₀ : Measurable (T 0)) (hS₀ : Measurable (S 0))
    (hY₀_meas : Measurable (Y 0 false)) (hY₁_meas : Measurable (Y 0 true))
    (hπS : IsSamplingProb P (X 0) (A 0) (S 0) πS)
    (hπA₀ : IsSampleAreaProb P (X 0) (Z 0) (A 0) (S 0) πA₀)
    (he₀ : IsSamplePropensity P (X 0) (Z 0) (T 0) (S 0) e₀)
    (hm₀ : IsOutcomeRegression P (X 0) (Z 0) (T 0) (S 0) (realizedOutcome (T 0) (Y 0)) m₀)
    (hA1 : IsSamplingIgnorable P (X 0) (Z 0) (A 0) (T 0) (S 0) (Y 0) hX₀ hA₀)
    (hA2 : IsSampleUnconfounded P (X 0) (Z 0) (T 0) (S 0) (Y 0) hX₀ hZ₀)
    (hov : HasAreaCausalOverlap πS πA₀ e₀)
    (hA4 : IsAreaIgnorable P (X 0) (Z 0) (A 0) (T 0) (S 0) (Y 0) hX₀ hZ₀) (j : 𝒜)
    (hSA1 : HasSecondMoments P (T 0) (Y 0))
    (hSA2 : HasQuarterRateConvergence P (X 0) (Z 0) (S 0) m₀ e₀ πA₀ mHat eHat πAHat j)
    (n : ℕ) (k : Fin K) (ω : Ω) :
    ∫ ω', (drScore πS (areaProb P (A 0)) (mHat n k ω) (eHat n k ω) (πAHat n k ω) j
        (realizedOutcome (T 0) (Y 0) ω') (X 0 ω') (Z 0 ω') (T 0 ω') (A 0 ω') (S 0 ω') -
      drScore πS (areaProb P (A 0)) m₀ e₀ πA₀ j
        (realizedOutcome (T 0) (Y 0) ω') (X 0 ω') (Z 0 ω') (T 0 ω') (A 0 ω') (S 0 ω')) ∂P =
    (∫ ω', drScore πS (areaProb P (A 0)) (mHat n k ω) (eHat n k ω) (πAHat n k ω) j
        (realizedOutcome (T 0) (Y 0) ω') (X 0 ω') (Z 0 ω') (T 0 ω') (A 0 ω') (S 0 ω') ∂P) -
      areaATE P (A 0) (Y 0) j := by
  obtain ⟨δ, C_π, hδ, hC_π, _, he_m, hπA_m, hm_2, he_ov, hπA_bd⟩ := hSA2.1
  have hY₀_2 : MemLp (Y 0 false) 2 P :=
    memLp_two_potential_of_realized hX₀ hZ₀ hA₀ hT₀ hS₀ hY₀_meas hY₁_meas hSA1
      hπS he₀ hA1 hA2 hov false
  have hY₁_2 : MemLp (Y 0 true) 2 P :=
    memLp_two_potential_of_realized hX₀ hZ₀ hA₀ hT₀ hS₀ hY₀_meas hY₁_meas hSA1
      hπS he₀ hA1 hA2 hov true
  have hφ0_2 := memLp_drScore_zero hX₀ hZ₀ hA₀ hT₀ hS₀ hY₀_meas hY₁_meas hπS hπA₀ he₀ hm₀ hA2
    hov j hSA1
  have hxz := hX₀.prodMk hZ₀
  have hπA_2 : MemLp (fun ω' ↦ πAHat n k ω j (X 0 ω') (Z 0 ω')) 2 (sampledMeasure P (S 0)) :=
    MemLp.of_bound
      (((hπA_m n k).comp ((measurable_const (a := ω)).prodMk hxz)).aestronglyMeasurable) C_π
      ((hπA_bd n k ω).mono fun ω' hω' ↦ by rwa [Real.norm_eq_abs])
  have hmHat_int : Integrable (fun ω' ↦ drScore πS (areaProb P (A 0)) (mHat n k ω) (eHat n k ω)
      (πAHat n k ω) j (realizedOutcome (T 0) (Y 0) ω')
      (X 0 ω') (Z 0 ω') (T 0 ω') (A 0 ω') (S 0 ω')) P :=
    integrable_drScore_of_memLp hX₀ hZ₀ hA₀ hT₀ hS₀ hY₀_2 hY₁_2 hπS hπA₀ hov j
      ((he_m n k).comp ((measurable_const (a := ω)).prodMk measurable_id)) hδ (he_ov n k ω)
      (hm_2 n k ω) hπA_2
  rw [integral_sub hmHat_int (hφ0_2.integrable one_le_two),
    integral_drScore_zero_eq_areaATE hX₀ hZ₀ hA₀ hT₀ hS₀ hY₀_meas hY₁_meas hπS hπA₀ he₀ hm₀
      hA1 hA2 hov hA4 j hSA1]

/-- **Theorem 3 (`thm:an`), Part 1a (Asymptotic linear representation of
$\widehat{\tau}_j^{\mathrm{HT}}$)**:
$$\sqrt{n}\left(\widehat{\tau}_j^{\mathrm{HT}} - \tau_j\right) - \frac{1}{\sqrt{n}}\sum_{i=1}^n
\big(\phi_{ij}(W_i; \eta_0) - \tau_j\big) \xrightarrow{p} 0.$$ -/
theorem sqrt_mul_htAreaATE_sub_linear_repr
    [StandardBorelSpace Ω] [MeasurableSingletonClass 𝒜]
    {Θ : Type*} [MeasurableSpace Θ] {θHat : ℕ → Fin K → Ω → Θ}
    {mEval : Θ → Bool → 𝒳 → 𝒵 → ℝ} {eEval : Θ → 𝒳 → 𝒵 → ℝ}
    {πAEval : Θ → 𝒜 → 𝒳 → 𝒵 → ℝ}
    (hX : ∀ m, Measurable (X m)) (hZ : ∀ m, Measurable (Z m))
    (hA : ∀ m, Measurable (A m)) (hT : ∀ m, Measurable (T m)) (hS : ∀ m, Measurable (S m))
    (hY_meas : ∀ m t, Measurable (Y m t))
    (hindep : iIndepFun (unitTuple Y X Z T A S) P)
    (hident : ∀ m, IdentDistrib (unitTuple Y X Z T A S m) (unitTuple Y X Z T A S 0) P P)
    (hπS : IsSamplingProb P (X 0) (A 0) (S 0) πS)
    (hπA₀ : IsSampleAreaProb P (X 0) (Z 0) (A 0) (S 0) πA₀)
    (he₀ : IsSamplePropensity P (X 0) (Z 0) (T 0) (S 0) e₀)
    (hm₀ : IsOutcomeRegression P (X 0) (Z 0) (T 0) (S 0) (realizedOutcome (T 0) (Y 0)) m₀)
    (hA1 : IsSamplingIgnorable P (X 0) (Z 0) (A 0) (T 0) (S 0) (Y 0) (hX 0) (hA 0))
    (hA2 : IsSampleUnconfounded P (X 0) (Z 0) (T 0) (S 0) (Y 0) (hX 0) (hZ 0))
    (hov : HasAreaCausalOverlap πS πA₀ e₀)
    (hA4 : IsAreaIgnorable P (X 0) (Z 0) (A 0) (T 0) (S 0) (Y 0) (hX 0) (hZ 0)) (j : 𝒜)
    (hSA1 : HasSecondMoments P (T 0) (Y 0))
    (hSA2 : HasQuarterRateConvergence P (X 0) (Z 0) (S 0) m₀ e₀ πA₀ mHat eHat πAHat j)
    (hθ_meas : ∀ n k, Measurable (θHat n k))
    (hSA3 : ∀ n, IsCrossFittedIndep P (fold n) (θHat n) (unitTuple Y X Z T A S))
    (hmEval : ∀ b, Measurable (fun p : Θ × 𝒳 × 𝒵 ↦ mEval p.1 b p.2.1 p.2.2))
    (heEval : Measurable (fun p : Θ × 𝒳 × 𝒵 ↦ eEval p.1 p.2.1 p.2.2))
    (hπAEval : Measurable (fun p : Θ × 𝒳 × 𝒵 ↦ πAEval p.1 j p.2.1 p.2.2))
    (hm_eq : ∀ n k ω, mHat n k ω = mEval (θHat n k ω))
    (he_eq : ∀ n k ω, eHat n k ω = eEval (θHat n k ω))
    (hπA_eq : ∀ n k ω, πAHat n k ω = πAEval (θHat n k ω)) :
    TendstoInMeasure P (fun (n : ℕ) ω ↦ (√(n : ℝ)) *
      (htAreaATE πS (areaProb P (A 0)) (crossFittedOutcomeReg (fold n) (mHat n · ω))
          (crossFittedPropensity (fold n) (eHat n · ω))
          (crossFittedAreaProb (fold n) (πAHat n · ω)) j
          (fun i : Fin n ↦ realizedOutcome (T i.1) (Y i.1) ω)
          (fun i : Fin n ↦ X i.1 ω) (fun i : Fin n ↦ Z i.1 ω)
          (fun i : Fin n ↦ T i.1 ω) (fun i : Fin n ↦ A i.1 ω) (fun i : Fin n ↦ S i.1 ω) -
        areaATE P (A 0) (Y 0) j) -
      (√(n : ℝ))⁻¹ * ∑ i : Fin n, (drScore πS (areaProb P (A 0)) m₀ e₀ πA₀ j
        (realizedOutcome (T i.1) (Y i.1) ω) (X i.1 ω) (Z i.1 ω) (T i.1 ω) (A i.1 ω) (S i.1 ω) -
        areaATE P (A 0) (Y 0) j)) atTop 0 := by
  have hemp := tendstoInMeasure_sqrt_mul_empProcRem_zero hX hZ hA hT hS hY_meas hindep hident
    hπS hπA₀ he₀ hm₀ hA2 hov j hSA1 hSA2 hθ_meas hSA3 hmEval heEval hπAEval hm_eq he_eq hπA_eq
  have hpop := tendstoInMeasure_sqrt_mul_popRem_zero (fold := fold) (hX 0) (hZ 0) (hA 0) (hT 0)
    (hS 0) (hY_meas 0 false) (hY_meas 0 true) hπS hπA₀ he₀ hm₀ hA1 hA2 hov hA4 j hSA1 hSA2
  refine (tendstoInMeasure_add_zero hemp hpop).congr'
    (Eventually.of_forall fun (n : ℕ) ↦ Eventually.of_forall fun ω ↦ ?_)
    (Eventually.of_forall fun _ ↦ rfl)
  by_cases hn : n = 0
  · subst hn; simp
  · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    have hdecomp := htAreaATE_sub_eq_oracle_add_rem hn πS (areaProb P (A 0)) m₀ e₀ πA₀
      (crossFittedOutcomeReg (fold n) (mHat n · ω))
      (crossFittedPropensity (fold n) (eHat n · ω))
      (crossFittedAreaProb (fold n) (πAHat n · ω)) j
      (fun i : Fin n ↦ realizedOutcome (T i.1) (Y i.1) ω)
      (fun i : Fin n ↦ X i.1 ω) (fun i : Fin n ↦ Z i.1 ω)
      (fun i : Fin n ↦ T i.1 ω) (fun i : Fin n ↦ A i.1 ω) (fun i : Fin n ↦ S i.1 ω)
      (areaATE P (A 0) (Y 0) j)
      (fun i : Fin n ↦ ∫ ω', (drScore πS (areaProb P (A 0)) (mHat n (fold n i) ω)
          (eHat n (fold n i) ω) (πAHat n (fold n i) ω) j
          (realizedOutcome (T 0) (Y 0) ω') (X 0 ω') (Z 0 ω') (T 0 ω') (A 0 ω') (S 0 ω') -
        drScore πS (areaProb P (A 0)) m₀ e₀ πA₀ j
          (realizedOutcome (T 0) (Y 0) ω') (X 0 ω') (Z 0 ω') (T 0 ω') (A 0 ω') (S 0 ω')) ∂P)
    have hsqrt_inv : √(n : ℝ) * (n : ℝ)⁻¹ = (√(n : ℝ))⁻¹ :=
      calc √(n : ℝ) * (n : ℝ)⁻¹
          = √(n : ℝ) * (√(n : ℝ) * √(n : ℝ))⁻¹ := by rw [Real.mul_self_sqrt hn_pos.le]
        _ = (√(n : ℝ))⁻¹ := by
          rw [mul_inv, ← mul_assoc, mul_inv_cancel₀ (Real.sqrt_pos.mpr hn_pos).ne', one_mul]
    dsimp only; rw [hdecomp]
    simp_rw [integral_cf_drScore_sub_oracle (hX 0) (hZ 0) (hA 0) (hT 0) (hS 0)
      (hY_meas 0 false) (hY_meas 0 true) hπS hπA₀ he₀ hm₀ hA1 hA2 hov hA4 j hSA1 hSA2]
    simp only [mul_add, ← mul_assoc, hsqrt_inv]; ring

/-- **Theorem 3 (`thm:an`), Part 1b (Asymptotic normality of $\widehat{\tau}_j^{\mathrm{HT}}$)**:
$$\sqrt{n}\left(\widehat{\tau}_j^{\mathrm{HT}} - \tau_j\right) \xrightarrow{d}
\mathcal{N}\!\left(0,\, \mathrm{Var}\big[\phi_{ij}(W; \eta_0)\big]\right).$$ -/
theorem tendstoInDistribution_sqrt_mul_htAreaATE_sub
    [StandardBorelSpace Ω] [MeasurableSingletonClass 𝒜]
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Θ : Type*} [MeasurableSpace Θ] {θHat : ℕ → Fin K → Ω → Θ}
    {mEval : Θ → Bool → 𝒳 → 𝒵 → ℝ} {eEval : Θ → 𝒳 → 𝒵 → ℝ}
    {πAEval : Θ → 𝒜 → 𝒳 → 𝒵 → ℝ}
    (hX : ∀ m, Measurable (X m)) (hZ : ∀ m, Measurable (Z m))
    (hA : ∀ m, Measurable (A m)) (hT : ∀ m, Measurable (T m)) (hS : ∀ m, Measurable (S m))
    (hY_meas : ∀ m t, Measurable (Y m t))
    (hindep : iIndepFun (unitTuple Y X Z T A S) P)
    (hident : ∀ m, IdentDistrib (unitTuple Y X Z T A S m) (unitTuple Y X Z T A S 0) P P)
    (hπS : IsSamplingProb P (X 0) (A 0) (S 0) πS)
    (hπA₀ : IsSampleAreaProb P (X 0) (Z 0) (A 0) (S 0) πA₀)
    (he₀ : IsSamplePropensity P (X 0) (Z 0) (T 0) (S 0) e₀)
    (hm₀ : IsOutcomeRegression P (X 0) (Z 0) (T 0) (S 0) (realizedOutcome (T 0) (Y 0)) m₀)
    (hA1 : IsSamplingIgnorable P (X 0) (Z 0) (A 0) (T 0) (S 0) (Y 0) (hX 0) (hA 0))
    (hA2 : IsSampleUnconfounded P (X 0) (Z 0) (T 0) (S 0) (Y 0) (hX 0) (hZ 0))
    (hov : HasAreaCausalOverlap πS πA₀ e₀)
    (hA4 : IsAreaIgnorable P (X 0) (Z 0) (A 0) (T 0) (S 0) (Y 0) (hX 0) (hZ 0)) (j : 𝒜)
    (hSA1 : HasSecondMoments P (T 0) (Y 0))
    (hSA2 : HasQuarterRateConvergence P (X 0) (Z 0) (S 0) m₀ e₀ πA₀ mHat eHat πAHat j)
    (hθ_meas : ∀ n k, Measurable (θHat n k))
    (hSA3 : ∀ n, IsCrossFittedIndep P (fold n) (θHat n) (unitTuple Y X Z T A S))
    (hmEval : ∀ b, Measurable (fun p : Θ × 𝒳 × 𝒵 ↦ mEval p.1 b p.2.1 p.2.2))
    (heEval : Measurable (fun p : Θ × 𝒳 × 𝒵 ↦ eEval p.1 p.2.1 p.2.2))
    (hπAEval : Measurable (fun p : Θ × 𝒳 × 𝒵 ↦ πAEval p.1 j p.2.1 p.2.2))
    (hm_eq : ∀ n k ω, mHat n k ω = mEval (θHat n k ω))
    (he_eq : ∀ n k ω, eHat n k ω = eEval (θHat n k ω))
    (hπA_eq : ∀ n k ω, πAHat n k ω = πAEval (θHat n k ω))
    {G : Ω' → ℝ}
    (hG : HasLaw G (gaussianReal 0 Var[fun ω ↦ drScore πS (areaProb P (A 0)) m₀ e₀ πA₀ j
      (realizedOutcome (T 0) (Y 0) ω)
      (X 0 ω) (Z 0 ω) (T 0 ω) (A 0 ω) (S 0 ω); P].toNNReal) P') :
    TendstoInDistribution (fun (n : ℕ) ω ↦ (√(n : ℝ)) *
      (htAreaATE πS (areaProb P (A 0)) (crossFittedOutcomeReg (fold n) (mHat n · ω))
          (crossFittedPropensity (fold n) (eHat n · ω))
          (crossFittedAreaProb (fold n) (πAHat n · ω)) j
          (fun i : Fin n ↦ realizedOutcome (T i.1) (Y i.1) ω)
          (fun i : Fin n ↦ X i.1 ω) (fun i : Fin n ↦ Z i.1 ω)
          (fun i : Fin n ↦ T i.1 ω) (fun i : Fin n ↦ A i.1 ω) (fun i : Fin n ↦ S i.1 ω) -
        areaATE P (A 0) (Y 0) j)) atTop G (fun _ ↦ P) P' := by
  let 𝒲_t := (ℝ × ℝ) × (𝒳 × 𝒵) × (Bool × 𝒜 × Bool)
  let ψ : 𝒲_t → ℝ := fun w ↦ drScore πS (areaProb P (A 0)) m₀ e₀ πA₀ j
    (if w.2.2.1 then w.1.2 else w.1.1) w.2.1.1 w.2.1.2 w.2.2.1 w.2.2.2.1 w.2.2.2.2 -
    areaATE P (A 0) (Y 0) j
  have hψ_meas : Measurable ψ :=
    (measurable_drScore_w hπS hπA₀ he₀ hm₀ j).sub measurable_const
  have hφ0_2 := memLp_drScore_zero (hX 0) (hZ 0) (hA 0) (hT 0) (hS 0)
    (hY_meas 0 false) (hY_meas 0 true) hπS hπA₀ he₀ hm₀ hA2 hov j hSA1
  have hy_eq : ∀ m ω, (if T m ω = true then Y m true ω else Y m false ω) = Y m (T m ω) ω :=
    fun m ω ↦ by cases T m ω <;> rfl
  have hψ_pt : ∀ m ω, ψ (unitTuple Y X Z T A S m ω) =
      drScore πS (areaProb P (A 0)) m₀ e₀ πA₀ j
        (realizedOutcome (T m) (Y m) ω) (X m ω) (Z m ω) (T m ω) (A m ω) (S m ω) -
      areaATE P (A 0) (Y 0) j := by
    intro m ω; dsimp only [ψ]; rw [unitTuple_def]; dsimp only
    rw [hy_eq m ω, ← realizedOutcome_apply (T m) (Y m) ω]
  have hψ_2 : MemLp (fun ω ↦ ψ (unitTuple Y X Z T A S 0 ω)) 2 P :=
    (hφ0_2.sub (memLp_const (areaATE P (A 0) (Y 0) j))).ae_eq
      (Eventually.of_forall fun ω ↦ (hψ_pt 0 ω).symm)
  have hψ_mean : ∫ ω, ψ (unitTuple Y X Z T A S 0 ω) ∂P = 0 := by
    have heq : (fun ω ↦ ψ (unitTuple Y X Z T A S 0 ω)) = fun ω ↦
        drScore πS (areaProb P (A 0)) m₀ e₀ πA₀ j
          (realizedOutcome (T 0) (Y 0) ω) (X 0 ω) (Z 0 ω) (T 0 ω) (A 0 ω) (S 0 ω) -
        areaATE P (A 0) (Y 0) j := funext (hψ_pt 0)
    rw [heq, integral_sub (hφ0_2.integrable one_le_two) (integrable_const _),
      integral_const, probReal_univ, one_smul,
      integral_drScore_zero_eq_areaATE (hX 0) (hZ 0) (hA 0) (hT 0) (hS 0)
        (hY_meas 0 false) (hY_meas 0 true) hπS hπA₀ he₀ hm₀ hA1 hA2 hov hA4 j hSA1]; ring
  have hG' : HasLaw G (gaussianReal 0
      Var[fun ω ↦ ψ (unitTuple Y X Z T A S 0 ω); P].toNNReal) P' := by
    have hvar : Var[fun ω ↦ ψ (unitTuple Y X Z T A S 0 ω); P] =
        Var[fun ω ↦ drScore πS (areaProb P (A 0)) m₀ e₀ πA₀ j
          (realizedOutcome (T 0) (Y 0) ω) (X 0 ω) (Z 0 ω) (T 0 ω) (A 0 ω) (S 0 ω); P] := by
      have heq : (fun ω ↦ ψ (unitTuple Y X Z T A S 0 ω)) =
          fun ω ↦ drScore πS (areaProb P (A 0)) m₀ e₀ πA₀ j
            (realizedOutcome (T 0) (Y 0) ω) (X 0 ω) (Z 0 ω) (T 0 ω) (A 0 ω) (S 0 ω) -
            areaATE P (A 0) (Y 0) j := funext (hψ_pt 0)
      rw [heq, variance_sub_const hφ0_2.aestronglyMeasurable]
    rwa [hvar]
  have hV_meas : ∀ n : ℕ, Measurable (fun ω ↦ (√(n : ℝ)) *
      (htAreaATE πS (areaProb P (A 0)) (crossFittedOutcomeReg (fold n) (mHat n · ω))
          (crossFittedPropensity (fold n) (eHat n · ω))
          (crossFittedAreaProb (fold n) (πAHat n · ω)) j
          (fun i : Fin n ↦ realizedOutcome (T i.1) (Y i.1) ω)
          (fun i : Fin n ↦ X i.1 ω) (fun i : Fin n ↦ Z i.1 ω)
          (fun i : Fin n ↦ T i.1 ω) (fun i : Fin n ↦ A i.1 ω) (fun i : Fin n ↦ S i.1 ω) -
        areaATE P (A 0) (Y 0) j)) := fun n ↦
    measurable_const.mul ((measurable_cf_htAreaATE hX hZ hA hT hS hY_meas hπS j hθ_meas hmEval
      heEval hπAEval hm_eq he_eq hπA_eq n).sub measurable_const)
  have hlin' : TendstoInMeasure P (fun (n : ℕ) ω ↦ (√(n : ℝ)) *
      (htAreaATE πS (areaProb P (A 0)) (crossFittedOutcomeReg (fold n) (mHat n · ω))
          (crossFittedPropensity (fold n) (eHat n · ω))
          (crossFittedAreaProb (fold n) (πAHat n · ω)) j
          (fun i : Fin n ↦ realizedOutcome (T i.1) (Y i.1) ω)
          (fun i : Fin n ↦ X i.1 ω) (fun i : Fin n ↦ Z i.1 ω)
          (fun i : Fin n ↦ T i.1 ω) (fun i : Fin n ↦ A i.1 ω) (fun i : Fin n ↦ S i.1 ω) -
        areaATE P (A 0) (Y 0) j) -
      (√(n : ℝ))⁻¹ * ∑ i : Fin n, ψ (unitTuple Y X Z T A S i.1 ω)) atTop 0 := by
    simp_rw [hψ_pt]
    exact sqrt_mul_htAreaATE_sub_linear_repr hX hZ hA hT hS hY_meas hindep hident hπS hπA₀ he₀ hm₀
      hA1 hA2 hov hA4 j hSA1 hSA2 hθ_meas hSA3 hmEval heEval hπAEval hm_eq he_eq hπA_eq
  exact tendstoInDistribution_clt_of_linear_repr hindep hident hψ_meas hψ_2 hψ_mean hV_meas hG'
    hlin'

end AsymptoticsHT

end

end Papers.arxiv_2605_03285
