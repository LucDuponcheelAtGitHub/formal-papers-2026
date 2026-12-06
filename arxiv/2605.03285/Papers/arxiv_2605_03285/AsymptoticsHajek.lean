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

public import Papers.arxiv_2605_03285.AsymptoticsHT

/-!
# Standard Hájek Area-ATE Weight Convergence and Asymptotic Normality

Establishes the empirical-process bound for `drWeight₁`, convergence in probability of
`hajekWeightMean - 1` (`tendstoInMeasure_hajekWeightMean_sub_one`), and Theorem 3 (`thm:an`) for
the standard Hájek estimator `hajekAreaATE` (`sqrt_mul_hajekAreaATE_sub_linear_repr`,
`tendstoInDistribution_sqrt_mul_hajekAreaATE_sub`) under `(SA1)`–`(SA3)` together with the
explicit $o_p(n^{-1/2})$ $\pi_A$-sensitivity bias condition, in
*Causal Small Area Estimation with Survey-only Covariates* (`arXiv:2605.03285`).

## Main declarations

- `Papers.arxiv_2605_03285.tendstoInMeasure_hajekWeightMean_sub_one`: $\overline{w}_{j1} - 1
  \xrightarrow{p} 0$ under `(SA2)`–`(SA3)`.
- `Papers.arxiv_2605_03285.sqrt_mul_hajekAreaATE_sub_linear_repr`: asymptotic linear
  representation of $\widehat{\tau}_j^{\mathrm{Hajek}}$ under `(SA1)`–`(SA3)` and vanishing
  $\pi_A$-sensitivity bias (`thm:an`).
- `Papers.arxiv_2605_03285.tendstoInDistribution_sqrt_mul_hajekAreaATE_sub`: asymptotic normality
  of $\widehat{\tau}_j^{\mathrm{Hajek}}$ (`thm:an`).

## Source correspondence

Source: `main.tex` (`arXiv:2605.03285`), Section 3.4 and Appendix S4 (`main.tex:1820-1866`).

## Formalization Notes

In `main.tex` (`arXiv:2605.03285`, Appendix S4, lines 1837–1843), the Hájek denominator expansion
omits the first-order $\pi_A$-sensitivity bias term
$\sqrt{n}\,\tau_j\,\mathbb{P}[w_{ij1}(\widehat{\eta}) - w_{ij1}(\eta_0)]$. Here this bias is
supplied as explicit hypothesis `hπA_bias` (see `README.md#formalization-notes` and
`ErrataCounterexamples.lean`).
-/

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology InnerProductSpace

namespace Papers.arxiv_2605_03285

public section

section AsymptoticsHajek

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

private lemma tendstoInMeasure_drWeight₁_emp_sqrt_zero
    [MeasurableSingletonClass 𝒜]
    {Θ : Type*} [MeasurableSpace Θ] {θHat : ℕ → Fin K → Ω → Θ}
    {πAEval : Θ → 𝒜 → 𝒳 → 𝒵 → ℝ}
    (hX : ∀ m, Measurable (X m)) (hZ : ∀ m, Measurable (Z m))
    (hA : ∀ m, Measurable (A m)) (hT : ∀ m, Measurable (T m)) (hS : ∀ m, Measurable (S m))
    (hY_meas : ∀ m t, Measurable (Y m t))
    (hindep : iIndepFun (unitTuple Y X Z T A S) P)
    (hident : ∀ m, IdentDistrib (unitTuple Y X Z T A S m) (unitTuple Y X Z T A S 0) P P)
    (hπS : IsSamplingProb P (X 0) (A 0) (S 0) πS)
    (hπA₀ : IsSampleAreaProb P (X 0) (Z 0) (A 0) (S 0) πA₀)
    (hov : HasAreaCausalOverlap πS πA₀ e₀) (j : 𝒜)
    (hSA2 : HasQuarterRateConvergence P (X 0) (Z 0) (S 0) m₀ e₀ πA₀ mHat eHat πAHat j)
    (hθ_meas : ∀ n k, Measurable (θHat n k))
    (hSA3 : ∀ n, IsCrossFittedIndep P (fold n) (θHat n) (unitTuple Y X Z T A S))
    (hπAEval : Measurable (fun p : Θ × 𝒳 × 𝒵 ↦ πAEval p.1 j p.2.1 p.2.2))
    (hπA_eq : ∀ n k ω, πAHat n k ω = πAEval (θHat n k ω)) :
    TendstoInMeasure P (fun (n : ℕ) ω ↦ (√(n : ℝ)) * ((n : ℝ)⁻¹ * ∑ i : Fin n,
      ((drWeight₁ πS (areaProb P (A 0)) (crossFittedAreaProb (fold n) (πAHat n · ω) i) j
          (X i.1 ω) (Z i.1 ω) (S i.1 ω) -
        drWeight₁ πS (areaProb P (A 0)) πA₀ j (X i.1 ω) (Z i.1 ω) (S i.1 ω)) -
        ∫ ω', (drWeight₁ πS (areaProb P (A 0)) (πAHat n (fold n i) ω) j
            (X 0 ω') (Z 0 ω') (S 0 ω') -
          drWeight₁ πS (areaProb P (A 0)) πA₀ j (X 0 ω') (Z 0 ω') (S 0 ω')) ∂P))) atTop 0 := by
  let 𝒲_t := (ℝ × ℝ) × (𝒳 × 𝒵) × (Bool × 𝒜 × Bool)
  let Δw : Θ → 𝒲_t → ℝ := fun θ w ↦
    drWeight₁ πS (areaProb P (A 0)) (πAEval θ) j w.2.1.1 w.2.1.2 w.2.2.2.2 -
    drWeight₁ πS (areaProb P (A 0)) πA₀ j w.2.1.1 w.2.1.2 w.2.2.2.2
  have hΔw_meas : Measurable (Function.uncurry Δw) :=
    (measurable_drWeight₁_theta_w hπS j hπAEval).sub
      ((measurable_drWeight₁_w hπS hπA₀ j).comp measurable_snd)
  obtain ⟨ε, hε, hπS_Ioo, hπA₀_Ioo, _⟩ := hasAreaCausalOverlap_iff.mp hov
  obtain ⟨_, C_π, _, hC_π, _, _, _, _, _, hπA_bd⟩ := hSA2.1
  have hp_pos := areaProb_pos_of_overlap (hX 0) (hZ 0) (hA 0) (hS 0) hπS hπA₀ hov j
  have hΔw_pt : ∀ n k ω ω', Δw (θHat n k ω) (unitTuple Y X Z T A S 0 ω') =
      drWeight₁ πS (areaProb P (A 0)) (πAHat n k ω) j (X 0 ω') (Z 0 ω') (S 0 ω') -
      drWeight₁ πS (areaProb P (A 0)) πA₀ j (X 0 ω') (Z 0 ω') (S 0 ω') := by
    intro n k ω ω'; dsimp only [Δw]; rw [unitTuple_def]; dsimp only; rw [← hπA_eq]
  have hΔw_2 : ∀ n k ω, MemLp (fun ω' ↦ Δw (θHat n k ω) (unitTuple Y X Z T A S 0 ω')) 2 P :=
    fun n k ω ↦ MemLp.of_bound ((hΔw_meas.comp (measurable_const.prodMk
      (measurable_unitTuple hX hZ hA hT hS hY_meas 0))).aestronglyMeasurable)
      ((ε * areaProb P (A 0) j)⁻¹ * (C_π + 1))
      ((ae_imp_of_ae_sampledMeasure (hS 0) (hπA_bd n k ω)).mono fun ω' hπA' ↦ by
        rw [Real.norm_eq_abs, hΔw_pt]
        exact abs_drWeight₁_sub_le_pointwise j ω' hε hC_π hp_pos (fun x ↦ (hπS_Ioo j x).1.le)
          hπA₀_Ioo hπA')
  have hlim : ∀ k, Tendsto (fun n ↦ ∫ ω, (∫ ω', Δw (θHat n k ω)
      (unitTuple Y X Z T A S 0 ω') ^ 2 ∂P) ∂P) atTop (𝓝 0) := fun k ↦ by
    simp_rw [hΔw_pt]
    exact tendsto_integral_drWeight₁_diff_sq_zero (hX 0) (hZ 0) (hA 0) (hS 0)
      hπS hπA₀ hov j hSA2 k
  refine (tendstoInMeasure_fold_empProc_sqrt_zero
    (measurable_unitTuple hX hZ hA hT hS hY_meas) hindep hident hθ_meas hSA3 hΔw_meas hΔw_2
    (fun n k i ↦ by
      have hm := memLp_drWeight₁_diff_joint hX hZ hA hT hS hY_meas hident hπS hπA₀ hov j hSA2
        hθ_meas hSA3 hπAEval hπA_eq n i.1
      rw [i.2] at hm
      refine hm.ae_eq (Eventually.of_forall fun ω ↦ ?_)
      dsimp only [Δw]; rw [unitTuple_def]; dsimp only; rw [← hπA_eq]) hlim).congr'
    (Eventually.of_forall fun n ↦ Eventually.of_forall fun ω ↦ by
      congr 1; congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
      have h1 : Δw (θHat n (fold n i) ω) (unitTuple Y X Z T A S i.1 ω) =
          drWeight₁ πS (areaProb P (A 0)) (crossFittedAreaProb (fold n) (πAHat n · ω) i) j
            (X i.1 ω) (Z i.1 ω) (S i.1 ω) -
          drWeight₁ πS (areaProb P (A 0)) πA₀ j (X i.1 ω) (Z i.1 ω) (S i.1 ω) := by
        dsimp only [Δw]; rw [unitTuple_def]; dsimp only
        rw [← hπA_eq, show crossFittedAreaProb (fold n) (πAHat n · ω) i = πAHat n (fold n i) ω from
          by ext a x z; exact crossFittedAreaProb_apply _ _ _ a x z]
      rw [h1, show (fun ω' ↦ Δw (θHat n (fold n i) ω) (unitTuple Y X Z T A S 0 ω')) = _ from
        funext (hΔw_pt n (fold n i) ω)])
    (Eventually.of_forall fun _ ↦ rfl)

/-- Consistency of the Hájek weight mean $\overline{w}_{j1} \xrightarrow{p} 1$ under
`(SA2)`–`(SA3)`. -/
theorem tendstoInMeasure_hajekWeightMean_sub_one
    [StandardBorelSpace Ω] [MeasurableSingletonClass 𝒜]
    {Θ : Type*} [MeasurableSpace Θ] {θHat : ℕ → Fin K → Ω → Θ}
    {πAEval : Θ → 𝒜 → 𝒳 → 𝒵 → ℝ}
    (hX : ∀ m, Measurable (X m)) (hZ : ∀ m, Measurable (Z m))
    (hA : ∀ m, Measurable (A m)) (hT : ∀ m, Measurable (T m)) (hS : ∀ m, Measurable (S m))
    (hY_meas : ∀ m t, Measurable (Y m t))
    (hindep : iIndepFun (unitTuple Y X Z T A S) P)
    (hident : ∀ m, IdentDistrib (unitTuple Y X Z T A S m) (unitTuple Y X Z T A S 0) P P)
    (hπS : IsSamplingProb P (X 0) (A 0) (S 0) πS)
    (hπA₀ : IsSampleAreaProb P (X 0) (Z 0) (A 0) (S 0) πA₀)
    (hA1 : IsSamplingIgnorable P (X 0) (Z 0) (A 0) (T 0) (S 0) (Y 0) (hX 0) (hA 0))
    (hov : HasAreaCausalOverlap πS πA₀ e₀)
    (hA4 : IsAreaIgnorable P (X 0) (Z 0) (A 0) (T 0) (S 0) (Y 0) (hX 0) (hZ 0)) (j : 𝒜)
    (hSA2 : HasQuarterRateConvergence P (X 0) (Z 0) (S 0) m₀ e₀ πA₀ mHat eHat πAHat j)
    (hθ_meas : ∀ n k, Measurable (θHat n k))
    (hSA3 : ∀ n, IsCrossFittedIndep P (fold n) (θHat n) (unitTuple Y X Z T A S))
    (hπAEval : Measurable (fun p : Θ × 𝒳 × 𝒵 ↦ πAEval p.1 j p.2.1 p.2.2))
    (hπA_eq : ∀ n k ω, πAHat n k ω = πAEval (θHat n k ω)) :
    TendstoInMeasure P (fun (n : ℕ) ω ↦
      hajekWeightMean πS (areaProb P (A 0)) (crossFittedAreaProb (fold n) (πAHat n · ω)) j
        (fun i : Fin n ↦ X i.1 ω) (fun i : Fin n ↦ Z i.1 ω) (fun i : Fin n ↦ S i.1 ω) - 1)
      atTop 0 := by
  let 𝒲_t := (ℝ × ℝ) × (𝒳 × 𝒵) × (Bool × 𝒜 × Bool)
  have hw1_emp : TendstoInMeasure P (fun (n : ℕ) ω ↦ (√(n : ℝ))⁻¹ * ((√(n : ℝ)) *
      ((n : ℝ)⁻¹ * ∑ i : Fin n,
        ((drWeight₁ πS (areaProb P (A 0)) (crossFittedAreaProb (fold n) (πAHat n · ω) i) j
            (X i.1 ω) (Z i.1 ω) (S i.1 ω) -
          drWeight₁ πS (areaProb P (A 0)) πA₀ j (X i.1 ω) (Z i.1 ω) (S i.1 ω)) -
          ∫ ω', (drWeight₁ πS (areaProb P (A 0)) (πAHat n (fold n i) ω) j
              (X 0 ω') (Z 0 ω') (S 0 ω') -
            drWeight₁ πS (areaProb P (A 0)) πA₀ j (X 0 ω') (Z 0 ω') (S 0 ω')) ∂P))))
      atTop 0 := by
    convert tendstoInMeasure_mul_const_lim (a := (0 : ℝ)) (b := (0 : ℝ))
      tendstoInMeasure_inv_sqrt_atTop
      (tendstoInMeasure_drWeight₁_emp_sqrt_zero hX hZ hA hT hS hY_meas hindep
        hident hπS hπA₀ hov j hSA2 hθ_meas hSA3 hπAEval hπA_eq) using 1
    ext; simp [-mul_eq_zero, -zero_eq_mul]
  have hw1_emp' : TendstoInMeasure P (fun (n : ℕ) ω ↦ (n : ℝ)⁻¹ * ∑ i : Fin n,
      ((drWeight₁ πS (areaProb P (A 0)) (crossFittedAreaProb (fold n) (πAHat n · ω) i) j
          (X i.1 ω) (Z i.1 ω) (S i.1 ω) -
        drWeight₁ πS (areaProb P (A 0)) πA₀ j (X i.1 ω) (Z i.1 ω) (S i.1 ω)) -
        ∫ ω', (drWeight₁ πS (areaProb P (A 0)) (πAHat n (fold n i) ω) j
            (X 0 ω') (Z 0 ω') (S 0 ω') -
          drWeight₁ πS (areaProb P (A 0)) πA₀ j (X 0 ω') (Z 0 ω') (S 0 ω')) ∂P)) atTop 0 := by
    refine hw1_emp.congr' (Eventually.of_forall fun (n : ℕ) ↦ Eventually.of_forall fun ω ↦ ?_)
      (Eventually.of_forall fun _ ↦ rfl)
    by_cases hn : n = 0
    · subst hn; simp
    · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
      rw [← mul_assoc, inv_mul_cancel₀ (Real.sqrt_pos.mpr hn_pos).ne', one_mul]
  let w1_w : 𝒲_t → ℝ := fun w ↦ drWeight₁ πS (areaProb P (A 0)) πA₀ j w.2.1.1 w.2.1.2 w.2.2.2.2
  have hw1_w_meas : Measurable w1_w := measurable_drWeight₁_w hπS hπA₀ j
  have hw1_slln : TendstoInMeasure P (fun (n : ℕ) ω ↦ (n : ℝ)⁻¹ * ∑ i : Fin n,
      (drWeight₁ πS (areaProb P (A 0)) πA₀ j (X i.1 ω) (Z i.1 ω) (S i.1 ω) - 1)) atTop 0 := by
    have hslln := tendstoInMeasure_iid_sampleMean_sub_zero
      ((memLp_two_drWeight₁ (hX 0) (hZ 0) (hA 0) (hS 0) hπS hπA₀ hov j).integrable one_le_two)
      (hindep.comp (fun _ ↦ w1_w) (fun _ ↦ hw1_w_meas))
      (fun m ↦ (hident m).comp hw1_w_meas)
    refine hslln.congr' (Eventually.of_forall fun _ ↦ Eventually.of_forall fun _ ↦ ?_)
      (Eventually.of_forall fun _ ↦ rfl)
    dsimp only [w1_w, Function.comp_apply]; simp_rw [unitTuple_def]
    rw [integral_drWeight₁_eq_one (hX 0) (hZ 0) (hA 0) (hT 0) (hS 0)
      (hY_meas 0 false) (hY_meas 0 true) hπS hπA₀ hA1 hov hA4 j]
  have hw1_pop_0 : TendstoInMeasure P (fun (n : ℕ) ω ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, ∫ ω',
      (drWeight₁ πS (areaProb P (A 0)) (πAHat n (fold n i) ω) j (X 0 ω') (Z 0 ω') (S 0 ω') -
       drWeight₁ πS (areaProb P (A 0)) πA₀ j (X 0 ω') (Z 0 ω') (S 0 ω')) ∂P) atTop 0 := by
    obtain ⟨ε, hε, hπS_Ioo, hπA₀_Ioo, _⟩ := hasAreaCausalOverlap_iff.mp hov
    obtain ⟨_, C_π, _, hC_π, _, _, hπA_m, _, _, hπA_bd⟩ := hSA2.1
    have hp_pos := areaProb_pos_of_overlap (hX 0) (hZ 0) (hA 0) (hS 0) hπS hπA₀ hov j
    let Cw := (ε * areaProb P (A 0) j)⁻¹
    have hfold_w : ∀ k : Fin K, TendstoInMeasure P
        (fun (n : ℕ) ω ↦ Cw * l2SurveyNorm P (X 0) (Z 0) (S 0) (πAHat n k ω j) (πA₀ j))
        atTop 0 := fun k ↦ by
      convert tendstoInMeasure_const_mul Cw
        (tendstoInMeasure_l2SurveyNorm_of_quarter_rate (hSA2.2.2.2 k)) using 1
      ext; change (0 : ℝ) = _ * (0 : ℝ); rw [mul_zero]
    refine tendstoInMeasure_of_abs_le_ae (fun (n : ℕ) ↦ Eventually.of_forall fun ω ↦ ?_)
      (tendstoInMeasure_sum_fin Finset.univ fun k _ ↦ hfold_w k)
    by_cases hn : n = 0
    · subst hn; simp only [Nat.cast_zero, inv_zero, zero_mul, abs_zero]
      exact Finset.sum_nonneg fun k _ ↦ mul_nonneg (by dsimp [Cw]; positivity) (Real.sqrt_nonneg _)
    · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
      have hS0 := sampling_measure_ne_zero_of_overlap (hX 0) (hA 0) (hS 0) hπS hov
      have : IsProbabilityMeasure (sampledMeasure P (S 0)) :=
        isProbabilityMeasure_sampledMeasure hS0
      have hterm_w : ∀ i : Fin n, |∫ ω', (drWeight₁ πS (areaProb P (A 0)) (πAHat n (fold n i) ω) j
            (X 0 ω') (Z 0 ω') (S 0 ω') -
          drWeight₁ πS (areaProb P (A 0)) πA₀ j (X 0 ω') (Z 0 ω') (S 0 ω')) ∂P| ≤
          Cw * l2SurveyNorm P (X 0) (Z 0) (S 0) (πAHat n (fold n i) ω j) (πA₀ j) := by
        intro i; let k := fold n i
        have hdiff_meas : Measurable (fun ω' ↦ drWeight₁ πS (areaProb P (A 0)) (πAHat n k ω) j
              (X 0 ω') (Z 0 ω') (S 0 ω') -
            drWeight₁ πS (areaProb P (A 0)) πA₀ j (X 0 ω') (Z 0 ω') (S 0 ω')) := by
          have hxz := (hX 0).prodMk (hZ 0)
          have hπ1 := (hπA_m n k).comp ((measurable_const (a := ω)).prodMk hxz)
          have hπ0 := (isSampleAreaProb_meas hπA₀ j).comp hxz
          have hπS_m := (isSamplingProb_meas hπS j).comp (hX 0)
          have hbool_s := measurable_boolInd_comp (hS 0)
          simp only [drWeight₁_def]
          exact ((hbool_s.div measurable_const).mul (hπ1.div hπS_m)).sub
            ((hbool_s.div measurable_const).mul (hπ0.div hπS_m))
        have hdiff_2 : MemLp (fun ω' ↦ drWeight₁ πS (areaProb P (A 0)) (πAHat n k ω) j
              (X 0 ω') (Z 0 ω') (S 0 ω') -
            drWeight₁ πS (areaProb P (A 0)) πA₀ j (X 0 ω') (Z 0 ω') (S 0 ω')) 2 P :=
          MemLp.of_bound hdiff_meas.aestronglyMeasurable
            ((ε * areaProb P (A 0) j)⁻¹ * (C_π + 1))
            ((ae_imp_of_ae_sampledMeasure (hS 0) (hπA_bd n k ω)).mono fun ω' hπA' ↦ by
              rw [Real.norm_eq_abs]; exact abs_drWeight₁_sub_le_pointwise j ω' hε hC_π hp_pos
                (fun x ↦ (hπS_Ioo j x).1.le) hπA₀_Ioo hπA')
        have hsq_le := integral_drWeight₁_sub_sq_le (hX 0) (hZ 0) (hA 0) (hS 0) hπS hπA₀ hov j
          hε (fun x ↦ (hπS_Ioo j x).1.le)
          (memLp_survey_diff_of_ae_bound (P := P) (S₀ := S 0) (B := C_π + 1) (hX 0) (hZ 0)
            (f := fun ω x z ↦ πAHat n k ω j x z) (hπA_m n k) (isSampleAreaProb_meas hπA₀ j) ω
            ((hπA_bd n k ω).mono fun ω' hω' ↦
              (abs_sub _ _).trans (add_le_add hω' (abs_le.mpr
                ⟨by linarith [(hπA₀_Ioo j (X 0 ω') (Z 0 ω')).1, hε],
                 by linarith [(hπA₀_Ioo j (X 0 ω') (Z 0 ω')).2, hε]⟩))))
        have hvar := variance_nonneg (fun ω' ↦ |drWeight₁ πS (areaProb P (A 0)) (πAHat n k ω) j
            (X 0 ω') (Z 0 ω') (S 0 ω') -
          drWeight₁ πS (areaProb P (A 0)) πA₀ j (X 0 ω') (Z 0 ω') (S 0 ω')|) P
        simp_rw [← Real.norm_eq_abs] at hvar
        rw [variance_eq_sub hdiff_2.norm] at hvar
        simp only [Pi.pow_apply, Real.norm_eq_abs, sq_abs] at hvar
        have hp_le1 : P.real {ω | S 0 ω = true} ≤ 1 := measureReal_le_one
        have hsq_bound : (∫ ω', |drWeight₁ πS (areaProb P (A 0)) (πAHat n k ω) j
              (X 0 ω') (Z 0 ω') (S 0 ω') -
            drWeight₁ πS (areaProb P (A 0)) πA₀ j (X 0 ω') (Z 0 ω') (S 0 ω')| ∂P) ^ 2 ≤
            (Cw * l2SurveyNorm P (X 0) (Z 0) (S 0) (πAHat n k ω j) (πA₀ j)) ^ 2 := by
          calc (∫ ω', |drWeight₁ πS (areaProb P (A 0)) (πAHat n k ω) j
                  (X 0 ω') (Z 0 ω') (S 0 ω') -
                drWeight₁ πS (areaProb P (A 0)) πA₀ j (X 0 ω') (Z 0 ω') (S 0 ω')| ∂P) ^ 2
              ≤ ∫ ω', (drWeight₁ πS (areaProb P (A 0)) (πAHat n k ω) j
                  (X 0 ω') (Z 0 ω') (S 0 ω') -
                drWeight₁ πS (areaProb P (A 0)) πA₀ j (X 0 ω') (Z 0 ω') (S 0 ω')) ^ 2 ∂P := by
                linarith
            _ ≤ P.real {ω | S 0 ω = true} * (ε * areaProb P (A 0) j)⁻¹ ^ 2 *
                  l2SurveyNorm P (X 0) (Z 0) (S 0) (πAHat n k ω j) (πA₀ j) ^ 2 := hsq_le
            _ ≤ 1 * (ε * areaProb P (A 0) j)⁻¹ ^ 2 *
                  l2SurveyNorm P (X 0) (Z 0) (S 0) (πAHat n k ω j) (πA₀ j) ^ 2 :=
                mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_right hp_le1 (sq_nonneg _)) (sq_nonneg _)
            _ = (Cw * l2SurveyNorm P (X 0) (Z 0) (S 0) (πAHat n k ω j) (πA₀ j)) ^ 2 := by
                dsimp [Cw]; ring
        have habs_le : ∫ ω', |drWeight₁ πS (areaProb P (A 0)) (πAHat n k ω) j
              (X 0 ω') (Z 0 ω') (S 0 ω') -
            drWeight₁ πS (areaProb P (A 0)) πA₀ j (X 0 ω') (Z 0 ω') (S 0 ω')| ∂P ≤
            Cw * l2SurveyNorm P (X 0) (Z 0) (S 0) (πAHat n k ω j) (πA₀ j) := by
          have hrhs_nn :
              0 ≤ Cw * l2SurveyNorm P (X 0) (Z 0) (S 0) (πAHat n k ω j) (πA₀ j) := by
            have := Real.sqrt_nonneg (∫ ω', (πAHat n k ω j (X 0 ω') (Z 0 ω') -
              πA₀ j (X 0 ω') (Z 0 ω')) ^ 2 ∂(sampledMeasure P (S 0)))
            dsimp only [Cw]; rw [l2SurveyNorm_def]; positivity
          have hint_nn : 0 ≤ ∫ ω', |drWeight₁ πS (areaProb P (A 0)) (πAHat n k ω) j
              (X 0 ω') (Z 0 ω') (S 0 ω') -
              drWeight₁ πS (areaProb P (A 0)) πA₀ j (X 0 ω') (Z 0 ω') (S 0 ω')| ∂P :=
            integral_nonneg fun _ ↦ abs_nonneg _
          nlinarith [hint_nn]
        exact abs_integral_le_integral_abs.trans habs_le
      have hnonneg :
          ∀ k : Fin K, 0 ≤ Cw * l2SurveyNorm P (X 0) (Z 0) (S 0) (πAHat n k ω j) (πA₀ j) :=
        fun k ↦ mul_nonneg (by positivity) (Real.sqrt_nonneg _)
      rw [abs_mul, abs_of_nonneg (by positivity)]
      calc (n : ℝ)⁻¹ * |∑ i : Fin n, ∫ ω', (drWeight₁ πS (areaProb P (A 0))
              (πAHat n (fold n i) ω) j (X 0 ω') (Z 0 ω') (S 0 ω') -
            drWeight₁ πS (areaProb P (A 0)) πA₀ j (X 0 ω') (Z 0 ω') (S 0 ω')) ∂P|
          ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, |∫ ω', (drWeight₁ πS (areaProb P (A 0))
              (πAHat n (fold n i) ω) j (X 0 ω') (Z 0 ω') (S 0 ω') -
            drWeight₁ πS (areaProb P (A 0)) πA₀ j (X 0 ω') (Z 0 ω') (S 0 ω')) ∂P| :=
            mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
        _ ≤ (n : ℝ)⁻¹ * ∑ i : Fin n,
              Cw * l2SurveyNorm P (X 0) (Z 0) (S 0) (πAHat n (fold n i) ω j) (πA₀ j) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hterm_w i) (by positivity)
        _ ≤ (n : ℝ)⁻¹ * ∑ _ : Fin n,
              ∑ k : Fin K, Cw * l2SurveyNorm P (X 0) (Z 0) (S 0) (πAHat n k ω j) (πA₀ j) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦
              Finset.single_le_sum (fun k _ ↦ hnonneg k) (Finset.mem_univ (fold n i)))
              (by positivity)
        _ = ∑ k : Fin K, Cw * l2SurveyNorm P (X 0) (Z 0) (S 0) (πAHat n k ω j) (πA₀ j) := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            field_simp [hn_pos.ne']
  refine (tendstoInMeasure_add_zero (tendstoInMeasure_add_zero hw1_slln hw1_emp') hw1_pop_0).congr'
    (eventually_atTop.mpr ⟨1, fun n hn ↦ Eventually.of_forall fun ω ↦ ?_⟩)
    (Eventually.of_forall fun _ ↦ rfl)
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  dsimp only
  rw [hajekWeightMean_def, ← mul_add, ← mul_add,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  have hpt : ∀ i : Fin n,
      (drWeight₁ πS (areaProb P (A 0)) πA₀ j (X i.1 ω) (Z i.1 ω) (S i.1 ω) - 1) +
      ((drWeight₁ πS (areaProb P (A 0)) (crossFittedAreaProb (fold n) (πAHat n · ω) i) j
          (X i.1 ω) (Z i.1 ω) (S i.1 ω) -
        drWeight₁ πS (areaProb P (A 0)) πA₀ j (X i.1 ω) (Z i.1 ω) (S i.1 ω)) -
        ∫ ω', (drWeight₁ πS (areaProb P (A 0)) (πAHat n (fold n i) ω) j
            (X 0 ω') (Z 0 ω') (S 0 ω') -
          drWeight₁ πS (areaProb P (A 0)) πA₀ j (X 0 ω') (Z 0 ω') (S 0 ω')) ∂P) +
      ∫ ω', (drWeight₁ πS (areaProb P (A 0)) (πAHat n (fold n i) ω) j
          (X 0 ω') (Z 0 ω') (S 0 ω') -
        drWeight₁ πS (areaProb P (A 0)) πA₀ j (X 0 ω') (Z 0 ω') (S 0 ω')) ∂P =
      drWeight₁ πS (areaProb P (A 0)) (crossFittedAreaProb (fold n) (πAHat n · ω) i) j
        (X i.1 ω) (Z i.1 ω) (S i.1 ω) - 1 := fun i ↦ by ring
  simp_rw [hpt]
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one, mul_sub, inv_mul_cancel₀ hn_ne]

/-- **Theorem 3 (`thm:an`), Part 2c (Asymptotic linear representation of standard Hájek
$\widehat{\tau}_j^{\mathrm{Hajek}}$ when the $\pi_A$-sensitivity bias vanishes at
$o_p(n^{-1/2})$)**:
$$\sqrt{n}\left(\widehat{\tau}_j^{\mathrm{Hajek}} - \tau_j\right) - \frac{1}{\sqrt{n}}
\sum_{i=1}^n \big(\phi_{ij}(W_i; \eta_0) - \tau_j w_{ij1}(W_i; \eta_0)\big) \xrightarrow{p} 0.$$
-/
theorem sqrt_mul_hajekAreaATE_sub_linear_repr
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
    (hπA_eq : ∀ n k ω, πAHat n k ω = πAEval (θHat n k ω))
    (hπA_bias : TendstoInMeasure P (fun (n : ℕ) ω ↦ (√(n : ℝ)) *
      (areaATE P (A 0) (Y 0) j * ((n : ℝ)⁻¹ * ∑ i : Fin n, ∫ ω',
        (drWeight₁ πS (areaProb P (A 0)) (πAHat n (fold n i) ω) j (X 0 ω') (Z 0 ω') (S 0 ω') -
         drWeight₁ πS (areaProb P (A 0)) πA₀ j (X 0 ω') (Z 0 ω') (S 0 ω')) ∂P))) atTop 0) :
    TendstoInMeasure P (fun (n : ℕ) ω ↦ (√(n : ℝ)) *
      (hajekAreaATE πS (areaProb P (A 0)) (crossFittedOutcomeReg (fold n) (mHat n · ω))
          (crossFittedPropensity (fold n) (eHat n · ω))
          (crossFittedAreaProb (fold n) (πAHat n · ω)) j
          (fun i : Fin n ↦ realizedOutcome (T i.1) (Y i.1) ω)
          (fun i : Fin n ↦ X i.1 ω) (fun i : Fin n ↦ Z i.1 ω)
          (fun i : Fin n ↦ T i.1 ω) (fun i : Fin n ↦ A i.1 ω) (fun i : Fin n ↦ S i.1 ω) -
        areaATE P (A 0) (Y 0) j) -
      (√(n : ℝ))⁻¹ * ∑ i : Fin n, (drScore πS (areaProb P (A 0)) m₀ e₀ πA₀ j
        (realizedOutcome (T i.1) (Y i.1) ω) (X i.1 ω) (Z i.1 ω) (T i.1 ω) (A i.1 ω) (S i.1 ω) -
        areaATE P (A 0) (Y 0) j *
          drWeight₁ πS (areaProb P (A 0)) πA₀ j (X i.1 ω) (Z i.1 ω) (S i.1 ω))) atTop 0 := by
  let τ := areaATE P (A 0) (Y 0) j
  let 𝒲_t := (ℝ × ℝ) × (𝒳 × 𝒵) × (Bool × 𝒜 × Bool)
  let wBar1 : ℕ → Ω → ℝ := fun n ω ↦ hajekWeightMean πS (areaProb P (A 0))
    (crossFittedAreaProb (fold n) (πAHat n · ω)) j
    (fun i : Fin n ↦ X i.1 ω) (fun i : Fin n ↦ Z i.1 ω) (fun i : Fin n ↦ S i.1 ω)
  have hwBar_sub := tendstoInMeasure_hajekWeightMean_sub_one hX hZ hA hT hS hY_meas hindep hident
    hπS hπA₀ hA1 hov hA4 j hSA2 hθ_meas hSA3 hπAEval hπA_eq
  have hwBar_one : TendstoInMeasure P wBar1 atTop (fun _ ↦ (1 : ℝ)) := by
    have hadd : TendstoInMeasure P (fun (n : ℕ) ω ↦ (wBar1 n ω - 1) + 1)
        atTop (fun _ ↦ (1 : ℝ)) := by
      convert tendstoInMeasure_add_const (a := (0 : ℝ)) (b := (1 : ℝ)) hwBar_sub
        (tendstoInMeasure_of_tendsto_ae (fun _ ↦ aestronglyMeasurable_const)
          (Eventually.of_forall fun _ ↦ tendsto_const_nhds (x := (1 : ℝ)))) using 1
      ext; ring
    refine hadd.congr'
      (Eventually.of_forall fun _ ↦ Eventually.of_forall fun _ ↦ by dsimp only [wBar1]; ring)
      (Eventually.of_forall fun _ ↦ rfl)
  have hwBar_inv_sub : TendstoInMeasure P (fun (n : ℕ) ω ↦ (wBar1 n ω)⁻¹ - 1) atTop 0 := by
    convert tendstoInMeasure_sub_const (a := (1 : ℝ)) (b := (1 : ℝ))
      (by simpa only [inv_one] using tendstoInMeasure_inv_const_lim one_ne_zero hwBar_one)
      (tendstoInMeasure_of_tendsto_ae (fun _ ↦ aestronglyMeasurable_const)
        (Eventually.of_forall fun _ ↦ tendsto_const_nhds (x := (1 : ℝ)))) using 1
    ext; simp [-mul_eq_zero, -zero_eq_mul]
  have hemp := tendstoInMeasure_sqrt_mul_empProcRem_zero hX hZ hA hT hS hY_meas hindep hident
    hπS hπA₀ he₀ hm₀ hA2 hov j hSA1 hSA2 hθ_meas hSA3 hmEval heEval hπAEval hm_eq he_eq hπA_eq
  have hpop := tendstoInMeasure_sqrt_mul_popRem_zero (fold := fold) (hX 0) (hZ 0) (hA 0) (hT 0)
    (hS 0) (hY_meas 0 false) (hY_meas 0 true) hπS hπA₀ he₀ hm₀ hA1 hA2 hov hA4 j hSA1 hSA2
  have hτ_emp : TendstoInMeasure P (fun (n : ℕ) ω ↦ τ * ((√(n : ℝ)) * ((n : ℝ)⁻¹ * ∑ i : Fin n,
      ((drWeight₁ πS (areaProb P (A 0)) (crossFittedAreaProb (fold n) (πAHat n · ω) i) j
          (X i.1 ω) (Z i.1 ω) (S i.1 ω) -
        drWeight₁ πS (areaProb P (A 0)) πA₀ j (X i.1 ω) (Z i.1 ω) (S i.1 ω)) -
        ∫ ω', (drWeight₁ πS (areaProb P (A 0)) (πAHat n (fold n i) ω) j
            (X 0 ω') (Z 0 ω') (S 0 ω') -
          drWeight₁ πS (areaProb P (A 0)) πA₀ j (X 0 ω') (Z 0 ω') (S 0 ω')) ∂P))))
      atTop 0 := by
    convert tendstoInMeasure_const_mul τ (tendstoInMeasure_drWeight₁_emp_sqrt_zero
      hX hZ hA hT hS hY_meas hindep hident hπS hπA₀ hov j hSA2 hθ_meas hSA3 hπAEval
      hπA_eq) using 1
    ext; change (0 : ℝ) = τ * (0 : ℝ); rw [mul_zero]
  let R_lin : ℕ → Ω → ℝ := fun n ω ↦
    (√(n : ℝ)) * ((n : ℝ)⁻¹ * ∑ i : Fin n,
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
            (X 0 ω') (Z 0 ω') (T 0 ω') (A 0 ω') (S 0 ω')) ∂P)) +
    (√(n : ℝ)) * ((n : ℝ)⁻¹ * ∑ i : Fin n,
      ((∫ ω', drScore πS (areaProb P (A 0)) (mHat n (fold n i) ω)
          (eHat n (fold n i) ω) (πAHat n (fold n i) ω) j
          (realizedOutcome (T 0) (Y 0) ω')
          (X 0 ω') (Z 0 ω') (T 0 ω') (A 0 ω') (S 0 ω') ∂P) - τ)) -
    τ * ((√(n : ℝ)) * ((n : ℝ)⁻¹ * ∑ i : Fin n,
      ((drWeight₁ πS (areaProb P (A 0)) (crossFittedAreaProb (fold n) (πAHat n · ω) i) j
          (X i.1 ω) (Z i.1 ω) (S i.1 ω) -
        drWeight₁ πS (areaProb P (A 0)) πA₀ j (X i.1 ω) (Z i.1 ω) (S i.1 ω)) -
        ∫ ω', (drWeight₁ πS (areaProb P (A 0)) (πAHat n (fold n i) ω) j
            (X 0 ω') (Z 0 ω') (S 0 ω') -
          drWeight₁ πS (areaProb P (A 0)) πA₀ j (X 0 ω') (Z 0 ω') (S 0 ω')) ∂P))) -
    (√(n : ℝ)) * (τ * ((n : ℝ)⁻¹ * ∑ i : Fin n, ∫ ω',
      (drWeight₁ πS (areaProb P (A 0)) (πAHat n (fold n i) ω) j (X 0 ω') (Z 0 ω') (S 0 ω') -
       drWeight₁ πS (areaProb P (A 0)) πA₀ j (X 0 ω') (Z 0 ω') (S 0 ω')) ∂P))
  have hR_lin : TendstoInMeasure P R_lin atTop 0 :=
    tendstoInMeasure_sub_zero
      (tendstoInMeasure_sub_zero (tendstoInMeasure_add_zero hemp hpop) hτ_emp) hπA_bias
  let ψ_h : ℕ → Ω → ℝ := fun m ω ↦ drScore πS (areaProb P (A 0)) m₀ e₀ πA₀ j
    (realizedOutcome (T m) (Y m) ω) (X m ω) (Z m ω) (T m ω) (A m ω) (S m ω) -
    τ * drWeight₁ πS (areaProb P (A 0)) πA₀ j (X m ω) (Z m ω) (S m ω)
  let ψ_hw : 𝒲_t → ℝ := fun w ↦ drScore πS (areaProb P (A 0)) m₀ e₀ πA₀ j
    (if w.2.2.1 then w.1.2 else w.1.1) w.2.1.1 w.2.1.2 w.2.2.1 w.2.2.2.1 w.2.2.2.2 -
    τ * drWeight₁ πS (areaProb P (A 0)) πA₀ j w.2.1.1 w.2.1.2 w.2.2.2.2
  have hψ_hw_meas : Measurable ψ_hw :=
    (measurable_drScore_w hπS hπA₀ he₀ hm₀ j).sub
      (measurable_const.mul (measurable_drWeight₁_w hπS hπA₀ j))
  have hy_eq : ∀ m ω, (if T m ω = true then Y m true ω else Y m false ω) = Y m (T m ω) ω :=
    fun m ω ↦ by cases T m ω <;> rfl
  have hψ_h_eq : ∀ m, ψ_h m = ψ_hw ∘ unitTuple Y X Z T A S m := fun m ↦ by
    ext ω; dsimp only [ψ_h, ψ_hw, Function.comp_apply]; rw [unitTuple_def]; dsimp only
    rw [hy_eq m ω, ← realizedOutcome_apply (T m) (Y m) ω]
  have hφ0_2 := memLp_drScore_zero (hX 0) (hZ 0) (hA 0) (hT 0) (hS 0)
    (hY_meas 0 false) (hY_meas 0 true) hπS hπA₀ he₀ hm₀ hA2 hov j hSA1
  have hw1_2 := memLp_two_drWeight₁ (hX 0) (hZ 0) (hA 0) (hS 0) hπS hπA₀ hov j
  have hψ_h_2 : MemLp (ψ_h 0) 2 P := hφ0_2.sub (hw1_2.const_mul τ)
  have hψ_h_mean : ∫ ω, ψ_h 0 ω ∂P = 0 := by
    dsimp only [ψ_h, τ]; rw [integral_sub (hφ0_2.integrable one_le_two)
      ((hw1_2.integrable one_le_two).const_mul _), integral_const_mul,
      integral_drScore_zero_eq_areaATE (hX 0) (hZ 0) (hA 0) (hT 0) (hS 0)
        (hY_meas 0 false) (hY_meas 0 true) hπS hπA₀ he₀ hm₀ hA1 hA2 hov hA4 j hSA1,
      integral_drWeight₁_eq_one (hX 0) (hZ 0) (hA 0) (hT 0) (hS 0)
        (hY_meas 0 false) (hY_meas 0 true) hπS hπA₀ hA1 hov hA4 j]; ring
  let Sn : ℕ → Ω → ℝ := fun n ω ↦ (√(n : ℝ))⁻¹ * ∑ i : Fin n, ψ_h i.1 ω
  have hSn_meas : ∀ n, Measurable (Sn n) := fun n ↦
    measurable_const.mul (Finset.measurable_sum Finset.univ fun i _ ↦ by
      rw [hψ_h_eq i.1]; exact hψ_hw_meas.comp (measurable_unitTuple hX hZ hA hT hS hY_meas i.1))
  have hSn_int2 : ∀ n, Integrable (fun ω ↦ Sn n ω ^ 2) P := fun n ↦ by
    have hsum : MemLp (fun ω ↦ ∑ i : Fin n, ψ_h i.1 ω) 2 P :=
      memLp_finsetSum Finset.univ fun i _ ↦ by
        rw [hψ_h_eq i.1]
        exact ((hident i.1).comp hψ_hw_meas).memLp_iff.mpr (by rw [← hψ_h_eq 0]; exact hψ_h_2)
    exact (hsum.const_mul (√(n : ℝ))⁻¹).integrable_sq
  have hratio_Sn : TendstoInMeasure P (fun (n : ℕ) ω ↦ ((wBar1 n ω)⁻¹ - 1) * Sn n ω) atTop 0 :=
    tendstoInMeasure_mul_zero_of_bdd_integral_sq (B_seq := Sn) hwBar_inv_sub hSn_meas hSn_int2
      (integral_nonneg fun _ ↦ sq_nonneg _)
      (integral_inv_sqrt_sum_sq_le hindep hident hψ_hw_meas hψ_h_eq hψ_h_2 hψ_h_mean)
  have hratio_R : TendstoInMeasure P (fun (n : ℕ) ω ↦ ((wBar1 n ω)⁻¹ - 1) * R_lin n ω)
      atTop 0 := by
    convert tendstoInMeasure_mul_const_lim (a := (0 : ℝ)) (b := (0 : ℝ)) hwBar_inv_sub hR_lin
      using 1
    ext; simp [-mul_eq_zero, -zero_eq_mul]
  have hzero_ev : TendstoInMeasure P (fun (n : ℕ) ω ↦
      if wBar1 n ω = 0 then -(√(n : ℝ) * τ) else 0) atTop 0 := by
    rw [tendstoInMeasure_iff_dist]; intro ε hε
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      ((tendstoInMeasure_iff_dist.mp hwBar_sub) (1 / 2) (by norm_num))
      (fun _ ↦ zero_le) fun n ↦ measure_mono fun ω hω ↦ ?_
    simp only [Set.mem_ofPred_eq, Real.dist_eq, Pi.zero_apply, sub_zero] at hω ⊢
    by_cases hw0 : wBar1 n ω = 0
    · dsimp only [wBar1] at hw0; simp [hw0]; norm_num
    · simp only [hw0, ↓reduceIte, abs_zero] at hω; linarith
  refine (tendstoInMeasure_add_zero
    (tendstoInMeasure_add_zero (tendstoInMeasure_add_zero hR_lin hratio_Sn) hratio_R)
    hzero_ev).congr'
    (Eventually.of_forall fun (n : ℕ) ↦ Eventually.of_forall fun ω ↦ ?_)
    (Eventually.of_forall fun _ ↦ rfl)
  dsimp only
  by_cases hn : n = 0
  · subst hn; simp [Sn, R_lin, wBar1, hajekWeightMean_def, hajekAreaATE_def]
  · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    have hsqrt_inv : √(n : ℝ) * (n : ℝ)⁻¹ = (√(n : ℝ))⁻¹ :=
      calc √(n : ℝ) * (n : ℝ)⁻¹
          = √(n : ℝ) * (√(n : ℝ) * √(n : ℝ))⁻¹ := by rw [Real.mul_self_sqrt hn_pos.le]
        _ = (√(n : ℝ))⁻¹ := by
          rw [mul_inv, ← mul_assoc, mul_inv_cancel₀ (Real.sqrt_pos.mpr hn_pos).ne', one_mul]
    have hSn_rhs : (√(n : ℝ))⁻¹ * ∑ i : Fin n, (drScore πS (areaProb P (A 0)) m₀ e₀ πA₀ j
        (realizedOutcome (T i.1) (Y i.1) ω) (X i.1 ω) (Z i.1 ω) (T i.1 ω) (A i.1 ω) (S i.1 ω) -
        areaATE P (A 0) (Y 0) j *
          drWeight₁ πS (areaProb P (A 0)) πA₀ j (X i.1 ω) (Z i.1 ω) (S i.1 ω)) =
        Sn n ω := by dsimp only [Sn, ψ_h, τ]
    by_cases hw0 : wBar1 n ω = 0
    · have hden0 : ∑ i : Fin n, drWeight₁ πS (areaProb P (A 0))
          (crossFittedAreaProb (fold n) (πAHat n · ω) i) j (X i.1 ω) (Z i.1 ω) (S i.1 ω) = 0 :=
        (mul_eq_zero.mp (hw0 : (n : ℝ)⁻¹ * ∑ i : Fin n, drWeight₁ πS (areaProb P (A 0))
          (crossFittedAreaProb (fold n) (πAHat n · ω) i) j
          (X i.1 ω) (Z i.1 ω) (S i.1 ω) = 0)).resolve_left (inv_ne_zero hn_pos.ne')
      rw [hajekAreaATE_def, hden0, div_zero, hSn_rhs]
      simp only [hw0, ↓reduceIte, inv_zero, zero_sub, neg_mul, one_mul]
      dsimp only [τ]; ring
    · simp only [hw0, ↓reduceIte, add_zero]
      have hratio_eq : hajekAreaATE πS (areaProb P (A 0))
          (crossFittedOutcomeReg (fold n) (mHat n · ω))
          (crossFittedPropensity (fold n) (eHat n · ω))
          (crossFittedAreaProb (fold n) (πAHat n · ω)) j
          (fun i : Fin n ↦ realizedOutcome (T i.1) (Y i.1) ω)
          (fun i : Fin n ↦ X i.1 ω) (fun i : Fin n ↦ Z i.1 ω)
          (fun i : Fin n ↦ T i.1 ω) (fun i : Fin n ↦ A i.1 ω) (fun i : Fin n ↦ S i.1 ω) =
          htAreaATE πS (areaProb P (A 0)) (crossFittedOutcomeReg (fold n) (mHat n · ω))
            (crossFittedPropensity (fold n) (eHat n · ω))
            (crossFittedAreaProb (fold n) (πAHat n · ω)) j
            (fun i : Fin n ↦ realizedOutcome (T i.1) (Y i.1) ω)
            (fun i : Fin n ↦ X i.1 ω) (fun i : Fin n ↦ Z i.1 ω)
            (fun i : Fin n ↦ T i.1 ω) (fun i : Fin n ↦ A i.1 ω) (fun i : Fin n ↦ S i.1 ω) /
          wBar1 n ω :=
        hajekAreaATE_eq_div_hajekWeightMean hn _ _ _ _ _ _ _ _ _ _ _ _
      have hht_w1 : √(n : ℝ) *
          (htAreaATE πS (areaProb P (A 0)) (crossFittedOutcomeReg (fold n) (mHat n · ω))
              (crossFittedPropensity (fold n) (eHat n · ω))
              (crossFittedAreaProb (fold n) (πAHat n · ω)) j
              (fun i : Fin n ↦ realizedOutcome (T i.1) (Y i.1) ω)
              (fun i : Fin n ↦ X i.1 ω) (fun i : Fin n ↦ Z i.1 ω)
              (fun i : Fin n ↦ T i.1 ω) (fun i : Fin n ↦ A i.1 ω) (fun i : Fin n ↦ S i.1 ω) -
            τ * wBar1 n ω) = Sn n ω + R_lin n ω := by
        dsimp only [wBar1, Sn, ψ_h, R_lin]
        rw [htAreaATE_def, hajekWeightMean_def]
        simp_rw [integral_cf_drScore_sub_oracle (hX 0) (hZ 0) (hA 0) (hT 0) (hS 0)
          (hY_meas 0 false) (hY_meas 0 true) hπS hπA₀ he₀ hm₀ hA1 hA2 hov hA4 j hSA1 hSA2]
        dsimp only [τ]
        have hpt : ∀ i : Fin n,
            drScore πS (areaProb P (A 0)) (crossFittedOutcomeReg (fold n) (mHat n · ω) i)
              (crossFittedPropensity (fold n) (eHat n · ω) i)
              (crossFittedAreaProb (fold n) (πAHat n · ω) i) j
              (realizedOutcome (T i.1) (Y i.1) ω)
              (X i.1 ω) (Z i.1 ω) (T i.1 ω) (A i.1 ω) (S i.1 ω) -
            areaATE P (A 0) (Y 0) j *
              drWeight₁ πS (areaProb P (A 0)) (crossFittedAreaProb (fold n) (πAHat n · ω) i) j
                (X i.1 ω) (Z i.1 ω) (S i.1 ω) =
            (drScore πS (areaProb P (A 0)) m₀ e₀ πA₀ j (realizedOutcome (T i.1) (Y i.1) ω)
                (X i.1 ω) (Z i.1 ω) (T i.1 ω) (A i.1 ω) (S i.1 ω) -
              areaATE P (A 0) (Y 0) j *
                drWeight₁ πS (areaProb P (A 0)) πA₀ j (X i.1 ω) (Z i.1 ω) (S i.1 ω)) +
            ((drScore πS (areaProb P (A 0)) (crossFittedOutcomeReg (fold n) (mHat n · ω) i)
                (crossFittedPropensity (fold n) (eHat n · ω) i)
                (crossFittedAreaProb (fold n) (πAHat n · ω) i) j
                (realizedOutcome (T i.1) (Y i.1) ω)
                (X i.1 ω) (Z i.1 ω) (T i.1 ω) (A i.1 ω) (S i.1 ω) -
              drScore πS (areaProb P (A 0)) m₀ e₀ πA₀ j (realizedOutcome (T i.1) (Y i.1) ω)
                (X i.1 ω) (Z i.1 ω) (T i.1 ω) (A i.1 ω) (S i.1 ω)) -
              ∫ ω', (drScore πS (areaProb P (A 0)) (mHat n (fold n i) ω)
                  (eHat n (fold n i) ω) (πAHat n (fold n i) ω) j
                  (realizedOutcome (T 0) (Y 0) ω')
                  (X 0 ω') (Z 0 ω') (T 0 ω') (A 0 ω') (S 0 ω') -
                drScore πS (areaProb P (A 0)) m₀ e₀ πA₀ j
                  (realizedOutcome (T 0) (Y 0) ω')
                  (X 0 ω') (Z 0 ω') (T 0 ω') (A 0 ω') (S 0 ω')) ∂P) +
            (∫ ω', (drScore πS (areaProb P (A 0)) (mHat n (fold n i) ω)
                (eHat n (fold n i) ω) (πAHat n (fold n i) ω) j
                (realizedOutcome (T 0) (Y 0) ω')
                (X 0 ω') (Z 0 ω') (T 0 ω') (A 0 ω') (S 0 ω') -
              drScore πS (areaProb P (A 0)) m₀ e₀ πA₀ j
                (realizedOutcome (T 0) (Y 0) ω')
                (X 0 ω') (Z 0 ω') (T 0 ω') (A 0 ω') (S 0 ω')) ∂P) -
            areaATE P (A 0) (Y 0) j *
              ((drWeight₁ πS (areaProb P (A 0)) (crossFittedAreaProb (fold n) (πAHat n · ω) i) j
                  (X i.1 ω) (Z i.1 ω) (S i.1 ω) -
                drWeight₁ πS (areaProb P (A 0)) πA₀ j (X i.1 ω) (Z i.1 ω) (S i.1 ω)) -
                ∫ ω', (drWeight₁ πS (areaProb P (A 0)) (πAHat n (fold n i) ω) j
                    (X 0 ω') (Z 0 ω') (S 0 ω') -
                  drWeight₁ πS (areaProb P (A 0)) πA₀ j (X 0 ω') (Z 0 ω') (S 0 ω')) ∂P) -
            areaATE P (A 0) (Y 0) j *
              ∫ ω', (drWeight₁ πS (areaProb P (A 0)) (πAHat n (fold n i) ω) j
                  (X 0 ω') (Z 0 ω') (S 0 ω') -
                drWeight₁ πS (areaProb P (A 0)) πA₀ j (X 0 ω') (Z 0 ω') (S 0 ω')) ∂P :=
          fun i ↦ by ring
        calc √(n : ℝ) * ((n : ℝ)⁻¹ * ∑ i : Fin n, drScore πS (areaProb P (A 0))
                (crossFittedOutcomeReg (fold n) (mHat n · ω) i)
                (crossFittedPropensity (fold n) (eHat n · ω) i)
                (crossFittedAreaProb (fold n) (πAHat n · ω) i) j
                (realizedOutcome (T i.1) (Y i.1) ω)
                (X i.1 ω) (Z i.1 ω) (T i.1 ω) (A i.1 ω) (S i.1 ω) -
              areaATE P (A 0) (Y 0) j * ((n : ℝ)⁻¹ * ∑ i : Fin n, drWeight₁ πS (areaProb P (A 0))
                (crossFittedAreaProb (fold n) (πAHat n · ω) i) j
                (X i.1 ω) (Z i.1 ω) (S i.1 ω)))
            = (√(n : ℝ))⁻¹ * ∑ i : Fin n,
                (drScore πS (areaProb P (A 0)) (crossFittedOutcomeReg (fold n) (mHat n · ω) i)
                    (crossFittedPropensity (fold n) (eHat n · ω) i)
                    (crossFittedAreaProb (fold n) (πAHat n · ω) i) j
                    (realizedOutcome (T i.1) (Y i.1) ω)
                    (X i.1 ω) (Z i.1 ω) (T i.1 ω) (A i.1 ω) (S i.1 ω) -
                  areaATE P (A 0) (Y 0) j * drWeight₁ πS (areaProb P (A 0))
                    (crossFittedAreaProb (fold n) (πAHat n · ω) i) j
                    (X i.1 ω) (Z i.1 ω) (S i.1 ω)) := by
              rw [mul_sub, ← mul_assoc, hsqrt_inv,
                mul_left_comm (√(n : ℝ)) (areaATE P (A 0) (Y 0) j),
                ← mul_assoc (√(n : ℝ)) (n : ℝ)⁻¹, hsqrt_inv,
                mul_left_comm (areaATE P (A 0) (Y 0) j) (√(n : ℝ))⁻¹,
                Finset.mul_sum (a := areaATE P (A 0) (Y 0) j),
                ← mul_sub, ← Finset.sum_sub_distrib]
          _ = (√(n : ℝ))⁻¹ * ∑ i : Fin n,
                ((drScore πS (areaProb P (A 0)) m₀ e₀ πA₀ j (realizedOutcome (T i.1) (Y i.1) ω)
                    (X i.1 ω) (Z i.1 ω) (T i.1 ω) (A i.1 ω) (S i.1 ω) -
                  areaATE P (A 0) (Y 0) j *
                    drWeight₁ πS (areaProb P (A 0)) πA₀ j (X i.1 ω) (Z i.1 ω) (S i.1 ω)) +
                ((drScore πS (areaProb P (A 0)) (crossFittedOutcomeReg (fold n) (mHat n · ω) i)
                    (crossFittedPropensity (fold n) (eHat n · ω) i)
                    (crossFittedAreaProb (fold n) (πAHat n · ω) i) j
                    (realizedOutcome (T i.1) (Y i.1) ω)
                    (X i.1 ω) (Z i.1 ω) (T i.1 ω) (A i.1 ω) (S i.1 ω) -
                  drScore πS (areaProb P (A 0)) m₀ e₀ πA₀ j (realizedOutcome (T i.1) (Y i.1) ω)
                    (X i.1 ω) (Z i.1 ω) (T i.1 ω) (A i.1 ω) (S i.1 ω)) -
                  ∫ ω', (drScore πS (areaProb P (A 0)) (mHat n (fold n i) ω)
                      (eHat n (fold n i) ω) (πAHat n (fold n i) ω) j
                      (realizedOutcome (T 0) (Y 0) ω')
                      (X 0 ω') (Z 0 ω') (T 0 ω') (A 0 ω') (S 0 ω') -
                    drScore πS (areaProb P (A 0)) m₀ e₀ πA₀ j
                      (realizedOutcome (T 0) (Y 0) ω')
                      (X 0 ω') (Z 0 ω') (T 0 ω') (A 0 ω') (S 0 ω')) ∂P) +
                (∫ ω', (drScore πS (areaProb P (A 0)) (mHat n (fold n i) ω)
                    (eHat n (fold n i) ω) (πAHat n (fold n i) ω) j
                    (realizedOutcome (T 0) (Y 0) ω')
                    (X 0 ω') (Z 0 ω') (T 0 ω') (A 0 ω') (S 0 ω') -
                  drScore πS (areaProb P (A 0)) m₀ e₀ πA₀ j
                    (realizedOutcome (T 0) (Y 0) ω')
                    (X 0 ω') (Z 0 ω') (T 0 ω') (A 0 ω') (S 0 ω')) ∂P) -
                areaATE P (A 0) (Y 0) j *
                  ((drWeight₁ πS (areaProb P (A 0)) (crossFittedAreaProb (fold n) (πAHat n · ω) i) j
                      (X i.1 ω) (Z i.1 ω) (S i.1 ω) -
                    drWeight₁ πS (areaProb P (A 0)) πA₀ j (X i.1 ω) (Z i.1 ω) (S i.1 ω)) -
                    ∫ ω', (drWeight₁ πS (areaProb P (A 0)) (πAHat n (fold n i) ω) j
                        (X 0 ω') (Z 0 ω') (S 0 ω') -
                      drWeight₁ πS (areaProb P (A 0)) πA₀ j (X 0 ω') (Z 0 ω') (S 0 ω')) ∂P) -
                areaATE P (A 0) (Y 0) j *
                  ∫ ω', (drWeight₁ πS (areaProb P (A 0)) (πAHat n (fold n i) ω) j
                      (X 0 ω') (Z 0 ω') (S 0 ω') -
                    drWeight₁ πS (areaProb P (A 0)) πA₀ j (X 0 ω') (Z 0 ω') (S 0 ω')) ∂P) := by
              simp_rw [hpt]
          _ = _ := by
              simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
                mul_sub, mul_add]
              simp only [← mul_assoc (√(n : ℝ)) (n : ℝ)⁻¹, hsqrt_inv]
              have hτ_w1 : ∀ s : ℝ, √(n : ℝ) * (areaATE P (A 0) (Y 0) j * ((n : ℝ)⁻¹ * s)) =
                  areaATE P (A 0) (Y 0) j * ((√(n : ℝ))⁻¹ * s) := fun s ↦ by
                calc √(n : ℝ) * (areaATE P (A 0) (Y 0) j * ((n : ℝ)⁻¹ * s))
                    = areaATE P (A 0) (Y 0) j * (√(n : ℝ) * (n : ℝ)⁻¹ * s) := by ring
                  _ = areaATE P (A 0) (Y 0) j * ((√(n : ℝ))⁻¹ * s) := by rw [hsqrt_inv]
              rw [hτ_w1]
              ring
      rw [hratio_eq, hSn_rhs]
      have hdiv : √(n : ℝ) *
          (htAreaATE πS (areaProb P (A 0)) (crossFittedOutcomeReg (fold n) (mHat n · ω))
              (crossFittedPropensity (fold n) (eHat n · ω))
              (crossFittedAreaProb (fold n) (πAHat n · ω)) j
              (fun i : Fin n ↦ realizedOutcome (T i.1) (Y i.1) ω)
              (fun i : Fin n ↦ X i.1 ω) (fun i : Fin n ↦ Z i.1 ω)
              (fun i : Fin n ↦ T i.1 ω) (fun i : Fin n ↦ A i.1 ω) (fun i : Fin n ↦ S i.1 ω) /
            wBar1 n ω - τ) =
          (wBar1 n ω)⁻¹ * (√(n : ℝ) *
            (htAreaATE πS (areaProb P (A 0)) (crossFittedOutcomeReg (fold n) (mHat n · ω))
                (crossFittedPropensity (fold n) (eHat n · ω))
                (crossFittedAreaProb (fold n) (πAHat n · ω)) j
                (fun i : Fin n ↦ realizedOutcome (T i.1) (Y i.1) ω)
                (fun i : Fin n ↦ X i.1 ω) (fun i : Fin n ↦ Z i.1 ω)
                (fun i : Fin n ↦ T i.1 ω) (fun i : Fin n ↦ A i.1 ω) (fun i : Fin n ↦ S i.1 ω) -
              τ * wBar1 n ω)) := by
        field_simp [hw0]
      rw [hdiv, hht_w1]; ring

/-- **Theorem 3 (`thm:an`), Part 2d (Asymptotic normality of standard Hájek
$\widehat{\tau}_j^{\mathrm{Hajek}}$ when the $\pi_A$-sensitivity bias vanishes at
$o_p(n^{-1/2})$)**:
$$\sqrt{n}\left(\widehat{\tau}_j^{\mathrm{Hajek}} - \tau_j\right) \xrightarrow{d}
\mathcal{N}\!\left(0,\,
  \mathrm{Var}\big[\phi_{ij}(W; \eta_0) - \tau_j w_{ij1}(W; \eta_0)\big]\right).$$
-/
theorem tendstoInDistribution_sqrt_mul_hajekAreaATE_sub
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
    (hπA_bias : TendstoInMeasure P (fun (n : ℕ) ω ↦ (√(n : ℝ)) *
      (areaATE P (A 0) (Y 0) j * ((n : ℝ)⁻¹ * ∑ i : Fin n, ∫ ω',
        (drWeight₁ πS (areaProb P (A 0)) (πAHat n (fold n i) ω) j (X 0 ω') (Z 0 ω') (S 0 ω') -
         drWeight₁ πS (areaProb P (A 0)) πA₀ j (X 0 ω') (Z 0 ω') (S 0 ω')) ∂P))) atTop 0)
    {G : Ω' → ℝ}
    (hG : HasLaw G (gaussianReal 0 Var[fun ω ↦ drScore πS (areaProb P (A 0)) m₀ e₀ πA₀ j
      (realizedOutcome (T 0) (Y 0) ω) (X 0 ω) (Z 0 ω) (T 0 ω) (A 0 ω) (S 0 ω) -
      areaATE P (A 0) (Y 0) j *
        drWeight₁ πS (areaProb P (A 0)) πA₀ j (X 0 ω) (Z 0 ω) (S 0 ω); P].toNNReal) P') :
    TendstoInDistribution (fun (n : ℕ) ω ↦ (√(n : ℝ)) *
      (hajekAreaATE πS (areaProb P (A 0)) (crossFittedOutcomeReg (fold n) (mHat n · ω))
          (crossFittedPropensity (fold n) (eHat n · ω))
          (crossFittedAreaProb (fold n) (πAHat n · ω)) j
          (fun i : Fin n ↦ realizedOutcome (T i.1) (Y i.1) ω)
          (fun i : Fin n ↦ X i.1 ω) (fun i : Fin n ↦ Z i.1 ω)
          (fun i : Fin n ↦ T i.1 ω) (fun i : Fin n ↦ A i.1 ω) (fun i : Fin n ↦ S i.1 ω) -
        areaATE P (A 0) (Y 0) j)) atTop G (fun _ ↦ P) P' := by
  let τ := areaATE P (A 0) (Y 0) j
  let 𝒲_t := (ℝ × ℝ) × (𝒳 × 𝒵) × (Bool × 𝒜 × Bool)
  let ψ : 𝒲_t → ℝ := fun w ↦ drScore πS (areaProb P (A 0)) m₀ e₀ πA₀ j
    (if w.2.2.1 then w.1.2 else w.1.1) w.2.1.1 w.2.1.2 w.2.2.1 w.2.2.2.1 w.2.2.2.2 -
    τ * drWeight₁ πS (areaProb P (A 0)) πA₀ j w.2.1.1 w.2.1.2 w.2.2.2.2
  have hψ_meas : Measurable ψ :=
    (measurable_drScore_w hπS hπA₀ he₀ hm₀ j).sub
      (measurable_const.mul (measurable_drWeight₁_w hπS hπA₀ j))
  have hy_eq : ∀ m ω, (if T m ω = true then Y m true ω else Y m false ω) = Y m (T m ω) ω :=
    fun m ω ↦ by cases T m ω <;> rfl
  have hψ_pt : ∀ m ω, ψ (unitTuple Y X Z T A S m ω) =
      drScore πS (areaProb P (A 0)) m₀ e₀ πA₀ j
        (realizedOutcome (T m) (Y m) ω) (X m ω) (Z m ω) (T m ω) (A m ω) (S m ω) -
      τ * drWeight₁ πS (areaProb P (A 0)) πA₀ j (X m ω) (Z m ω) (S m ω) := by
    intro m ω; dsimp only [ψ]; rw [unitTuple_def]; dsimp only
    rw [hy_eq m ω, ← realizedOutcome_apply (T m) (Y m) ω]
  have hψ_2 : MemLp (fun ω ↦ ψ (unitTuple Y X Z T A S 0 ω)) 2 P :=
    ((memLp_drScore_zero (hX 0) (hZ 0) (hA 0) (hT 0) (hS 0) (hY_meas 0 false) (hY_meas 0 true)
      hπS hπA₀ he₀ hm₀ hA2 hov j hSA1).sub
      ((memLp_two_drWeight₁ (hX 0) (hZ 0) (hA 0) (hS 0) hπS hπA₀ hov j).const_mul τ)).ae_eq
      (Eventually.of_forall fun ω ↦ (hψ_pt 0 ω).symm)
  have hψ_mean : ∫ ω, ψ (unitTuple Y X Z T A S 0 ω) ∂P = 0 := by
    have hφ0_2 := memLp_drScore_zero (hX 0) (hZ 0) (hA 0) (hT 0) (hS 0)
      (hY_meas 0 false) (hY_meas 0 true) hπS hπA₀ he₀ hm₀ hA2 hov j hSA1
    have hw1_2 := memLp_two_drWeight₁ (hX 0) (hZ 0) (hA 0) (hS 0) hπS hπA₀ hov j
    rw [show (fun ω ↦ ψ (unitTuple Y X Z T A S 0 ω)) = _ from funext (hψ_pt 0),
      integral_sub (hφ0_2.integrable one_le_two) ((hw1_2.integrable one_le_two).const_mul _),
      integral_const_mul, integral_drScore_zero_eq_areaATE (hX 0) (hZ 0) (hA 0) (hT 0) (hS 0)
        (hY_meas 0 false) (hY_meas 0 true) hπS hπA₀ he₀ hm₀ hA1 hA2 hov hA4 j hSA1,
      integral_drWeight₁_eq_one (hX 0) (hZ 0) (hA 0) (hT 0) (hS 0)
        (hY_meas 0 false) (hY_meas 0 true) hπS hπA₀ hA1 hov hA4 j]; ring
  have hV_meas : ∀ n : ℕ, Measurable (fun ω ↦ (√(n : ℝ)) *
      (hajekAreaATE πS (areaProb P (A 0)) (crossFittedOutcomeReg (fold n) (mHat n · ω))
          (crossFittedPropensity (fold n) (eHat n · ω))
          (crossFittedAreaProb (fold n) (πAHat n · ω)) j
          (fun i : Fin n ↦ realizedOutcome (T i.1) (Y i.1) ω)
          (fun i : Fin n ↦ X i.1 ω) (fun i : Fin n ↦ Z i.1 ω)
          (fun i : Fin n ↦ T i.1 ω) (fun i : Fin n ↦ A i.1 ω) (fun i : Fin n ↦ S i.1 ω) -
        areaATE P (A 0) (Y 0) j)) := fun n ↦
    measurable_const.mul ((measurable_cf_hajekAreaATE hX hZ hA hT hS hY_meas hπS j hθ_meas hmEval
      heEval hπAEval hm_eq he_eq hπA_eq n).sub measurable_const)
  have hG' : HasLaw G (gaussianReal 0
      Var[fun ω ↦ ψ (unitTuple Y X Z T A S 0 ω); P].toNNReal) P' := by
    rw [show (fun ω ↦ ψ (unitTuple Y X Z T A S 0 ω)) = _ from funext (hψ_pt 0)]
    exact hG
  have hlin' : TendstoInMeasure P (fun (n : ℕ) ω ↦ (√(n : ℝ)) *
      (hajekAreaATE πS (areaProb P (A 0)) (crossFittedOutcomeReg (fold n) (mHat n · ω))
          (crossFittedPropensity (fold n) (eHat n · ω))
          (crossFittedAreaProb (fold n) (πAHat n · ω)) j
          (fun i : Fin n ↦ realizedOutcome (T i.1) (Y i.1) ω)
          (fun i : Fin n ↦ X i.1 ω) (fun i : Fin n ↦ Z i.1 ω)
          (fun i : Fin n ↦ T i.1 ω) (fun i : Fin n ↦ A i.1 ω) (fun i : Fin n ↦ S i.1 ω) -
        areaATE P (A 0) (Y 0) j) -
      (√(n : ℝ))⁻¹ * ∑ i : Fin n, ψ (unitTuple Y X Z T A S i.1 ω)) atTop 0 := by
    simp_rw [hψ_pt]
    exact sqrt_mul_hajekAreaATE_sub_linear_repr hX hZ hA hT hS hY_meas hindep hident
      hπS hπA₀ he₀ hm₀ hA1 hA2 hov hA4 j hSA1 hSA2 hθ_meas hSA3 hmEval heEval hπAEval
      hm_eq he_eq hπA_eq hπA_bias
  exact tendstoInDistribution_clt_of_linear_repr hindep hident hψ_meas hψ_2 hψ_mean hV_meas hG'
    hlin'

end AsymptoticsHajek

end

end Papers.arxiv_2605_03285
