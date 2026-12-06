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

public import Papers.arxiv_2605_03285.AsymptoticsHajek

/-!
# Variance Estimator Consistency for Horvitz–Thompson and Hájek Area-ATE Estimators

Establishes consistency in probability of the Horvitz–Thompson point estimator
`htAreaATE` and the scaled sample-analogue variance estimators $n \widehat{V}_j^{\mathrm{HT}}$
and $n \widehat{V}_j^{\mathrm{Hajek}}$ (`eqn:vht`) under `(SA1)`–`(SA3)` for
*Causal Small Area Estimation with Survey-only Covariates* (`arXiv:2605.03285`).

## Main declarations

- `Papers.arxiv_2605_03285.tendstoInMeasure_htAreaATE_sub`: $\widehat{\tau}_j^{\mathrm{HT}} -
  \tau_j \xrightarrow{p} 0$.
- `Papers.arxiv_2605_03285.tendstoInMeasure_nha_htAreaVarEst`: $n \widehat{V}_j^{\mathrm{HT}}
  \xrightarrow{p} \mathrm{Var}[\phi_{ij}(W; \eta_0)]$ (`eqn:vht`, `main.tex:772`).
- `Papers.arxiv_2605_03285.tendstoInMeasure_nha_hajekAreaVarEst`:
  $n \widehat{V}_j^{\mathrm{Hajek}} \xrightarrow{p}
  \mathbb{E}[(\phi_{ij}(W; \eta_0) - \tau_j w_{ij1}(W; \eta_0))^2]$ (`eqn:vht`, `main.tex:773`).

## Source correspondence

Source: `main.tex` (`arXiv:2605.03285`), Section 3.4
(Equation (7), `main.tex:771-784`).
-/

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology InnerProductSpace

namespace Papers.arxiv_2605_03285

public section

private lemma tendstoInMeasure_const_mul_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f : ℕ → Ω → ℝ} (c : ℝ) (hf : TendstoInMeasure P f atTop 0) :
    TendstoInMeasure P (fun n ω ↦ c * f n ω) atTop 0 :=
  (tendstoInMeasure_const_mul c (a := (0 : ℝ)) hf).congr'
    (Eventually.of_forall fun _ ↦ Eventually.of_forall fun _ ↦ rfl)
    (Eventually.of_forall fun _ ↦ by change c * (0 : ℝ) = 0; rw [mul_zero])

private lemma tendstoInMeasure_zero_mul_const_lim {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f g : ℕ → Ω → ℝ} {b : ℝ}
    (hf : TendstoInMeasure P f atTop 0) (hg : TendstoInMeasure P g atTop (fun _ ↦ b)) :
    TendstoInMeasure P (fun n ω ↦ f n ω * g n ω) atTop 0 :=
  (tendstoInMeasure_mul_const_lim (a := (0 : ℝ)) (b := b) hf hg).congr'
    (Eventually.of_forall fun _ ↦ Eventually.of_forall fun _ ↦ rfl)
    (Eventually.of_forall fun _ ↦ by change (0 : ℝ) * b = 0; rw [zero_mul])

section AsymptoticsVariance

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

/-- Consistency in probability $\widehat{\tau}_j^{\mathrm{HT}} - \tau_j \xrightarrow{p} 0$
under `(SA1)`–`(SA3)`. -/
theorem tendstoInMeasure_htAreaATE_sub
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
    TendstoInMeasure P (fun (n : ℕ) ω ↦
      htAreaATE πS (areaProb P (A 0)) (crossFittedOutcomeReg (fold n) (mHat n · ω))
          (crossFittedPropensity (fold n) (eHat n · ω))
          (crossFittedAreaProb (fold n) (πAHat n · ω)) j
          (fun i : Fin n ↦ realizedOutcome (T i.1) (Y i.1) ω)
          (fun i : Fin n ↦ X i.1 ω) (fun i : Fin n ↦ Z i.1 ω)
          (fun i : Fin n ↦ T i.1 ω) (fun i : Fin n ↦ A i.1 ω) (fun i : Fin n ↦ S i.1 ω) -
        areaATE P (A 0) (Y 0) j) atTop 0 := by
  let 𝒲_t := (ℝ × ℝ) × (𝒳 × 𝒵) × (Bool × 𝒜 × Bool)
  let φ0_w : 𝒲_t → ℝ := fun w ↦ drScore πS (areaProb P (A 0)) m₀ e₀ πA₀ j
    (if w.2.2.1 then w.1.2 else w.1.1) w.2.1.1 w.2.1.2 w.2.2.1 w.2.2.2.1 w.2.2.2.2
  have hφ0_w_meas : Measurable φ0_w := measurable_drScore_w hπS hπA₀ he₀ hm₀ j
  have hφ0_2 := memLp_drScore_zero (hX 0) (hZ 0) (hA 0) (hT 0) (hS 0)
    (hY_meas 0 false) (hY_meas 0 true) hπS hπA₀ he₀ hm₀ hA2 hov j hSA1
  have hlin := sqrt_mul_htAreaATE_sub_linear_repr hX hZ hA hT hS hY_meas hindep hident
    hπS hπA₀ he₀ hm₀ hA1 hA2 hov hA4 j hSA1 hSA2 hθ_meas hSA3 hmEval heEval hπAEval
    hm_eq he_eq hπA_eq
  have h1 : TendstoInMeasure P (fun (n : ℕ) ω ↦ (√(n : ℝ))⁻¹ * ((√(n : ℝ)) *
      (htAreaATE πS (areaProb P (A 0)) (crossFittedOutcomeReg (fold n) (mHat n · ω))
          (crossFittedPropensity (fold n) (eHat n · ω))
          (crossFittedAreaProb (fold n) (πAHat n · ω)) j
          (fun i : Fin n ↦ realizedOutcome (T i.1) (Y i.1) ω)
          (fun i : Fin n ↦ X i.1 ω) (fun i : Fin n ↦ Z i.1 ω)
          (fun i : Fin n ↦ T i.1 ω) (fun i : Fin n ↦ A i.1 ω) (fun i : Fin n ↦ S i.1 ω) -
        areaATE P (A 0) (Y 0) j) -
      (√(n : ℝ))⁻¹ * ∑ i : Fin n, (drScore πS (areaProb P (A 0)) m₀ e₀ πA₀ j
        (realizedOutcome (T i.1) (Y i.1) ω) (X i.1 ω) (Z i.1 ω) (T i.1 ω) (A i.1 ω) (S i.1 ω) -
        areaATE P (A 0) (Y 0) j))) atTop 0 :=
    (tendstoInMeasure_mul_const_lim (a := (0 : ℝ)) (b := (0 : ℝ))
      tendstoInMeasure_inv_sqrt_atTop hlin).congr'
      (Eventually.of_forall fun _ ↦ Eventually.of_forall fun _ ↦ rfl)
      (Eventually.of_forall fun _ ↦ by change (0 : ℝ) * (0 : ℝ) = 0; rw [zero_mul])
  have hy_eq : ∀ m ω, (if T m ω = true then Y m true ω else Y m false ω) = Y m (T m ω) ω :=
    fun m ω ↦ by cases T m ω <;> rfl
  have hφ_pt : ∀ m ω, φ0_w (unitTuple Y X Z T A S m ω) =
      drScore πS (areaProb P (A 0)) m₀ e₀ πA₀ j
        (realizedOutcome (T m) (Y m) ω) (X m ω) (Z m ω) (T m ω) (A m ω) (S m ω) :=
    fun m ω ↦ by
      dsimp only [φ0_w]; rw [unitTuple_def]; dsimp only
      rw [hy_eq m ω, ← realizedOutcome_apply (T m) (Y m) ω]
  have hφ0_int : Integrable (fun ω ↦ φ0_w (unitTuple Y X Z T A S 0 ω)) P :=
    (hφ0_2.ae_eq (Eventually.of_forall fun ω ↦ (hφ_pt 0 ω).symm)).integrable one_le_two
  have hslln := tendstoInMeasure_iid_sampleMean_sub_zero hφ0_int
    (hindep.comp (fun _ ↦ φ0_w) (fun _ ↦ hφ0_w_meas))
    (fun m ↦ (hident m).comp hφ0_w_meas)
  have hmean := integral_drScore_zero_eq_areaATE (hX 0) (hZ 0) (hA 0) (hT 0) (hS 0)
    (hY_meas 0 false) (hY_meas 0 true) hπS hπA₀ he₀ hm₀ hA1 hA2 hov hA4 j hSA1
  refine (tendstoInMeasure_add_zero h1 hslln).congr'
    (eventually_atTop.mpr ⟨1, fun n hn ↦ Eventually.of_forall fun ω ↦ ?_⟩)
    (Eventually.of_forall fun _ ↦ rfl)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hsq_inv : (√(n : ℝ))⁻¹ * (√(n : ℝ))⁻¹ = (n : ℝ)⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt hn_pos.le]
  simp_rw [Function.comp_apply, hφ_pt, hmean]
  rw [mul_sub, ← mul_assoc, inv_mul_cancel₀ (Real.sqrt_pos.mpr hn_pos).ne', one_mul,
    ← mul_assoc, hsq_inv]
  ring

private lemma tendstoInMeasure_drScore_diff_sq_zero
    [StandardBorelSpace Ω] [MeasurableSingletonClass 𝒜]
    {Θ : Type*} [MeasurableSpace Θ] {θHat : ℕ → Fin K → Ω → Θ}
    {mEval : Θ → Bool → 𝒳 → 𝒵 → ℝ} {eEval : Θ → 𝒳 → 𝒵 → ℝ}
    {πAEval : Θ → 𝒜 → 𝒳 → 𝒵 → ℝ}
    (hX : ∀ m, Measurable (X m)) (hZ : ∀ m, Measurable (Z m))
    (hA : ∀ m, Measurable (A m)) (hT : ∀ m, Measurable (T m)) (hS : ∀ m, Measurable (S m))
    (hY_meas : ∀ m t, Measurable (Y m t))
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
    TendstoInMeasure P (fun (n : ℕ) ω ↦ (n : ℝ)⁻¹ * ∑ i : Fin n,
      (drScore πS (areaProb P (A 0)) (crossFittedOutcomeReg (fold n) (mHat n · ω) i)
        (crossFittedPropensity (fold n) (eHat n · ω) i)
        (crossFittedAreaProb (fold n) (πAHat n · ω) i) j
        (realizedOutcome (T i.1) (Y i.1) ω) (X i.1 ω) (Z i.1 ω) (T i.1 ω) (A i.1 ω) (S i.1 ω) -
      drScore πS (areaProb P (A 0)) m₀ e₀ πA₀ j
        (realizedOutcome (T i.1) (Y i.1) ω)
        (X i.1 ω) (Z i.1 ω) (T i.1 ω) (A i.1 ω) (S i.1 ω)) ^ 2)
      atTop 0 := by
  classical
  obtain ⟨_, _, _, _, hm_m, _, _, hm_2, _, _⟩ := hSA2.1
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
    obtain ⟨δ, C_π, hδ, hC_π, _, he_m, hπA_m, _, he_ov, hπA_bd⟩ := hSA2.1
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
  let Δs' : Θ → 𝒲_t → ℝ := fun θ w ↦
    drScore πS (areaProb P (A 0)) (mEval' θ) (eEval θ) (πAEval θ) j
      (if w.2.2.1 then w.1.2 else w.1.1) w.2.1.1 w.2.1.2 w.2.2.1 w.2.2.2.1 w.2.2.2.2 -
    drScore πS (areaProb P (A 0)) m₀ e₀ πA₀ j
      (if w.2.2.1 then w.1.2 else w.1.1) w.2.1.1 w.2.1.2 w.2.2.1 w.2.2.2.1 w.2.2.2.2
  have hΔs'_meas : Measurable (Function.uncurry Δs') :=
    (measurable_drScore_theta_w hπS j hmEval' heEval hπAEval).sub
      ((measurable_drScore_w hπS hπA₀ he₀ hm₀ j).comp measurable_snd)
  have hy_eq : ∀ m ω', (if T m ω' = true then Y m true ω' else Y m false ω') = Y m (T m ω') ω' :=
    fun m ω' ↦ by cases T m ω' <;> rfl
  have hΔs'_pt : ∀ n k ω ω', Δs' (θHat n k ω) (unitTuple Y X Z T A S 0 ω') =
      drScore πS (areaProb P (A 0)) (mHat' n k ω) (eHat n k ω) (πAHat n k ω) j
        (realizedOutcome (T 0) (Y 0) ω') (X 0 ω') (Z 0 ω') (T 0 ω') (A 0 ω') (S 0 ω') -
      drScore πS (areaProb P (A 0)) m₀ e₀ πA₀ j
        (realizedOutcome (T 0) (Y 0) ω') (X 0 ω') (Z 0 ω') (T 0 ω') (A 0 ω') (S 0 ω') := by
    intro n k ω ω'; dsimp only [Δs']; rw [unitTuple_def]; dsimp only
    rw [hy_eq 0 ω', ← hm_eq', ← he_eq, ← hπA_eq, ← realizedOutcome_apply (T 0) (Y 0) ω']
  have hlim' : ∀ k, Tendsto (fun n ↦ ∫ ω, (∫ ω', Δs' (θHat n k ω)
      (unitTuple Y X Z T A S 0 ω') ^ 2 ∂P) ∂P) atTop (𝓝 0) := fun k ↦ by
    simp_rw [hΔs'_pt]
    exact tendsto_integral_drScore_diff_sq_zero (hX 0) (hZ 0) (hA 0) (hT 0) (hS 0)
      (hY_meas 0 false) (hY_meas 0 true) hπS hπA₀ he₀ hm₀ hA2 hov j hSA1 hSA2' zero_le_one
      hm_l2_bd' k
  have hdiff' : TendstoInMeasure P (fun (n : ℕ) ω ↦ (n : ℝ)⁻¹ * ∑ i : Fin n,
      (drScore πS (areaProb P (A 0)) (crossFittedOutcomeReg (fold n) (mHat' n · ω) i)
        (crossFittedPropensity (fold n) (eHat n · ω) i)
        (crossFittedAreaProb (fold n) (πAHat n · ω) i) j
        (realizedOutcome (T i.1) (Y i.1) ω) (X i.1 ω) (Z i.1 ω) (T i.1 ω) (A i.1 ω) (S i.1 ω) -
      drScore πS (areaProb P (A 0)) m₀ e₀ πA₀ j
        (realizedOutcome (T i.1) (Y i.1) ω)
        (X i.1 ω) (Z i.1 ω) (T i.1 ω) (A i.1 ω) (S i.1 ω)) ^ 2) atTop 0 := by
    refine (tendstoInMeasure_fold_sampleMean_sq_zero
      (measurable_unitTuple hX hZ hA hT hS hY_meas) hident hθ_meas hSA3 hΔs'_meas
      (fun n i ↦ by
        have hm := memLp_drScore_diff_joint hX hZ hA hT hS hY_meas hident hπS hπA₀ he₀ hm₀ hA2
          hov j hSA1 hSA2' hm_l2_bd' hθ_meas hSA3 hmEval' heEval hπAEval hm_eq' he_eq hπA_eq n i
        refine hm.ae_eq (Eventually.of_forall fun ω ↦ ?_)
        dsimp only [Δs']; rw [unitTuple_def]; dsimp only
        rw [hy_eq i.1 ω, ← hm_eq', ← he_eq, ← hπA_eq, ← realizedOutcome_apply (T i.1) (Y i.1) ω])
      hlim').congr'
      (Eventually.of_forall fun n ↦ Eventually.of_forall fun ω ↦ by
        congr 1; refine Finset.sum_congr rfl fun i _ ↦ congrArg (· ^ 2) (by
          have hcf_m : crossFittedOutcomeReg (fold n) (mHat' n · ω) i = mHat' n (fold n i) ω := by
            ext t x z; simp
          have hcf_e : crossFittedPropensity (fold n) (eHat n · ω) i = eHat n (fold n i) ω := by
            ext x z; simp
          have hcf_π : crossFittedAreaProb (fold n) (πAHat n · ω) i = πAHat n (fold n i) ω := by
            ext a x z; simp
          dsimp only [Δs']; rw [unitTuple_def]; dsimp only
          rw [hcf_m, hcf_e, hcf_π, hy_eq i.1 ω, ← hm_eq', ← he_eq, ← hπA_eq,
            ← realizedOutcome_apply (T i.1) (Y i.1) ω]))
      (Eventually.of_forall fun _ ↦ rfl)
  refine tendstoInMeasure_of_tendstoInMeasure_ne_tendsto_zero hdiff' ?_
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
    have hcf_all : ∀ i : Fin n,
        crossFittedOutcomeReg (fold n) (mHat' n · ω) i =
          crossFittedOutcomeReg (fold n) (mHat n · ω) i := fun i ↦ by
      ext t x z; simp [crossFittedOutcomeReg_apply, hm_eq_all]
    apply hω
    simp_rw [hcf_all]
  · push Not at hall
    rcases hall with ⟨k, hk⟩
    exact Set.mem_biUnion (Finset.mem_univ k) hk

private lemma tendstoInMeasure_drWeight₁_diff_sq_zero
    [MeasurableSingletonClass 𝒜]
    {Θ : Type*} [MeasurableSpace Θ] {θHat : ℕ → Fin K → Ω → Θ}
    {πAEval : Θ → 𝒜 → 𝒳 → 𝒵 → ℝ}
    (hX : ∀ m, Measurable (X m)) (hZ : ∀ m, Measurable (Z m))
    (hA : ∀ m, Measurable (A m)) (hT : ∀ m, Measurable (T m)) (hS : ∀ m, Measurable (S m))
    (hY_meas : ∀ m t, Measurable (Y m t))
    (hident : ∀ m, IdentDistrib (unitTuple Y X Z T A S m) (unitTuple Y X Z T A S 0) P P)
    (hπS : IsSamplingProb P (X 0) (A 0) (S 0) πS)
    (hπA₀ : IsSampleAreaProb P (X 0) (Z 0) (A 0) (S 0) πA₀)
    (hov : HasAreaCausalOverlap πS πA₀ e₀) (j : 𝒜)
    (hSA2 : HasQuarterRateConvergence P (X 0) (Z 0) (S 0) m₀ e₀ πA₀ mHat eHat πAHat j)
    (hθ_meas : ∀ n k, Measurable (θHat n k))
    (hSA3 : ∀ n, IsCrossFittedIndep P (fold n) (θHat n) (unitTuple Y X Z T A S))
    (hπAEval : Measurable (fun p : Θ × 𝒳 × 𝒵 ↦ πAEval p.1 j p.2.1 p.2.2))
    (hπA_eq : ∀ n k ω, πAHat n k ω = πAEval (θHat n k ω)) :
    TendstoInMeasure P (fun (n : ℕ) ω ↦ (n : ℝ)⁻¹ * ∑ i : Fin n,
      (drWeight₁ πS (areaProb P (A 0)) (crossFittedAreaProb (fold n) (πAHat n · ω) i) j
        (X i.1 ω) (Z i.1 ω) (S i.1 ω) -
      drWeight₁ πS (areaProb P (A 0)) πA₀ j (X i.1 ω) (Z i.1 ω) (S i.1 ω)) ^ 2)
      atTop 0 := by
  let 𝒲_t := (ℝ × ℝ) × (𝒳 × 𝒵) × (Bool × 𝒜 × Bool)
  let Δw : Θ → 𝒲_t → ℝ := fun θ w ↦
    drWeight₁ πS (areaProb P (A 0)) (πAEval θ) j w.2.1.1 w.2.1.2 w.2.2.2.2 -
    drWeight₁ πS (areaProb P (A 0)) πA₀ j w.2.1.1 w.2.1.2 w.2.2.2.2
  have hΔw_meas : Measurable (Function.uncurry Δw) :=
    (measurable_drWeight₁_theta_w hπS j hπAEval).sub
      ((measurable_drWeight₁_w hπS hπA₀ j).comp measurable_snd)
  have hΔw_pt : ∀ n k ω ω', Δw (θHat n k ω) (unitTuple Y X Z T A S 0 ω') =
      drWeight₁ πS (areaProb P (A 0)) (πAHat n k ω) j (X 0 ω') (Z 0 ω') (S 0 ω') -
      drWeight₁ πS (areaProb P (A 0)) πA₀ j (X 0 ω') (Z 0 ω') (S 0 ω') := by
    intro n k ω ω'; dsimp only [Δw]; rw [unitTuple_def]; dsimp only; rw [← hπA_eq]
  have hlim : ∀ k, Tendsto (fun n ↦ ∫ ω, (∫ ω', Δw (θHat n k ω)
      (unitTuple Y X Z T A S 0 ω') ^ 2 ∂P) ∂P) atTop (𝓝 0) := fun k ↦ by
    simp_rw [hΔw_pt]
    exact tendsto_integral_drWeight₁_diff_sq_zero (hX 0) (hZ 0) (hA 0) (hS 0)
      hπS hπA₀ hov j hSA2 k
  refine (tendstoInMeasure_fold_sampleMean_sq_zero
    (measurable_unitTuple hX hZ hA hT hS hY_meas) hident hθ_meas hSA3 hΔw_meas
    (fun n i ↦ by
      have hm := memLp_drWeight₁_diff_joint hX hZ hA hT hS hY_meas hident hπS hπA₀ hov j hSA2
        hθ_meas hSA3 hπAEval hπA_eq n i
      refine hm.ae_eq (Eventually.of_forall fun ω ↦ ?_)
      dsimp only [Δw]; rw [unitTuple_def]; dsimp only; rw [← hπA_eq]) hlim).congr'
    (Eventually.of_forall fun n ↦ Eventually.of_forall fun ω ↦ by
      congr 1; refine Finset.sum_congr rfl fun i _ ↦ congrArg (· ^ 2) (by
        have hcf_π : crossFittedAreaProb (fold n) (πAHat n · ω) i = πAHat n (fold n i) ω := by
          ext a x z; simp
        dsimp only [Δw]; rw [unitTuple_def]; dsimp only
        rw [hcf_π, ← hπA_eq]))
    (Eventually.of_forall fun _ ↦ rfl)

/-- **Variance estimator consistency (`eqn:vht`, `main.tex:772`) for
$\widehat{V}_j^{\mathrm{HT}}$**:
$$n \widehat{V}_j^{\mathrm{HT}} \xrightarrow{p} \mathrm{Var}\big[\phi_{ij}(W; \eta_0)\big].$$ -/
theorem tendstoInMeasure_nha_htAreaVarEst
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
    TendstoInMeasure P (fun (n : ℕ) ω ↦ (n : ℝ) *
      htAreaVarEst
        (fun i : Fin n ↦ drScore πS (areaProb P (A 0))
          (crossFittedOutcomeReg (fold n) (mHat n · ω) i)
          (crossFittedPropensity (fold n) (eHat n · ω) i)
          (crossFittedAreaProb (fold n) (πAHat n · ω) i) j
          (realizedOutcome (T i.1) (Y i.1) ω) (X i.1 ω) (Z i.1 ω) (T i.1 ω) (A i.1 ω) (S i.1 ω))
        (htAreaATE πS (areaProb P (A 0)) (crossFittedOutcomeReg (fold n) (mHat n · ω))
          (crossFittedPropensity (fold n) (eHat n · ω))
          (crossFittedAreaProb (fold n) (πAHat n · ω)) j
          (fun i : Fin n ↦ realizedOutcome (T i.1) (Y i.1) ω)
          (fun i : Fin n ↦ X i.1 ω) (fun i : Fin n ↦ Z i.1 ω)
          (fun i : Fin n ↦ T i.1 ω) (fun i : Fin n ↦ A i.1 ω) (fun i : Fin n ↦ S i.1 ω)))
      atTop (fun _ ↦ Var[fun ω ↦ drScore πS (areaProb P (A 0)) m₀ e₀ πA₀ j
        (realizedOutcome (T 0) (Y 0) ω) (X 0 ω) (Z 0 ω) (T 0 ω) (A 0 ω) (S 0 ω); P]) := by
  let τ := areaATE P (A 0) (Y 0) j
  let 𝒲_t := (ℝ × ℝ) × (𝒳 × 𝒵) × (Bool × 𝒜 × Bool)
  let φ0 : ℕ → Ω → ℝ := fun m ω ↦ drScore πS (areaProb P (A 0)) m₀ e₀ πA₀ j
    (realizedOutcome (T m) (Y m) ω) (X m ω) (Z m ω) (T m ω) (A m ω) (S m ω)
  let φ0_w : 𝒲_t → ℝ := fun w ↦ drScore πS (areaProb P (A 0)) m₀ e₀ πA₀ j
    (if w.2.2.1 then w.1.2 else w.1.1) w.2.1.1 w.2.1.2 w.2.2.1 w.2.2.2.1 w.2.2.2.2
  have hφ0_w_meas : Measurable φ0_w := measurable_drScore_w hπS hπA₀ he₀ hm₀ j
  have hφ0_2 := memLp_drScore_zero (hX 0) (hZ 0) (hA 0) (hT 0) (hS 0)
    (hY_meas 0 false) (hY_meas 0 true) hπS hπA₀ he₀ hm₀ hA2 hov j hSA1
  have hvar_eq : Var[φ0 0; P] = ∫ ω, (φ0 0 ω - τ) ^ 2 ∂P := by
    rw [variance_eq_integral hφ0_2.aemeasurable,
      integral_drScore_zero_eq_areaATE (hX 0) (hZ 0) (hA 0) (hT 0) (hS 0)
        (hY_meas 0 false) (hY_meas 0 true) hπS hπA₀ he₀ hm₀ hA1 hA2 hov hA4 j hSA1]
  let tauHT : ℕ → Ω → ℝ := fun n ω ↦ htAreaATE πS (areaProb P (A 0))
    (crossFittedOutcomeReg (fold n) (mHat n · ω)) (crossFittedPropensity (fold n) (eHat n · ω))
    (crossFittedAreaProb (fold n) (πAHat n · ω)) j
    (fun i : Fin n ↦ realizedOutcome (T i.1) (Y i.1) ω)
    (fun i : Fin n ↦ X i.1 ω) (fun i : Fin n ↦ Z i.1 ω)
    (fun i : Fin n ↦ T i.1 ω) (fun i : Fin n ↦ A i.1 ω) (fun i : Fin n ↦ S i.1 ω)
  have htauHT_sub := tendstoInMeasure_htAreaATE_sub hX hZ hA hT hS hY_meas hindep hident hπS hπA₀
    he₀ hm₀ hA1 hA2 hov hA4 j hSA1 hSA2 hθ_meas hSA3 hmEval heEval hπAEval hm_eq he_eq hπA_eq
  have hΔ_sq_0 := tendstoInMeasure_drScore_diff_sq_zero hX hZ hA hT hS hY_meas hident hπS hπA₀
    he₀ hm₀ hA2 hov j hSA1 hSA2 hθ_meas hSA3 hmEval heEval hπAEval hm_eq he_eq hπA_eq
  let u : ℕ → ℕ → Ω → ℝ := fun _ m ω ↦ φ0 m ω - τ
  let d : ℕ → ℕ → Ω → ℝ := fun n m ω ↦ if h : m < n then
    (drScore πS (areaProb P (A 0)) (crossFittedOutcomeReg (fold n) (mHat n · ω) ⟨m, h⟩)
      (crossFittedPropensity (fold n) (eHat n · ω) ⟨m, h⟩)
      (crossFittedAreaProb (fold n) (πAHat n · ω) ⟨m, h⟩) j
      (realizedOutcome (T m) (Y m) ω) (X m ω) (Z m ω) (T m ω) (A m ω) (S m ω) - φ0 m ω) -
    (tauHT n ω - τ) else 0
  have hu_lim : TendstoInMeasure P (fun (n : ℕ) ω ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, u n i.1 ω ^ 2)
      atTop (fun _ ↦ Var[φ0 0; P]) := by
    rw [hvar_eq]
    have hy_eq : ∀ m ω, (if T m ω = true then Y m true ω else Y m false ω) = Y m (T m ω) ω :=
      fun m ω ↦ by cases T m ω <;> rfl
    have heq : ∀ m ω, (φ0_w (unitTuple Y X Z T A S m ω) - τ) = φ0 m ω - τ := fun m ω ↦ by
      dsimp only [φ0_w, φ0]; rw [unitTuple_def]; dsimp only
      rw [hy_eq m ω, ← realizedOutcome_apply (T m) (Y m) ω]
    exact tendstoInMeasure_iid_sampleMean_sq (hφ0_2.sub (memLp_const τ))
      (by have : (fun m ω ↦ φ0 m ω - τ) =
            fun m ↦ (fun x ↦ x - τ) ∘ φ0_w ∘ unitTuple Y X Z T A S m := by
            ext m ω; exact (heq m ω).symm
          rw [this]
          exact hindep.comp _ fun _ ↦ (measurable_id.sub measurable_const).comp hφ0_w_meas)
      (fun m ↦ by
        have hm := (hident m).comp (u := fun w ↦ φ0_w w - τ) (hφ0_w_meas.sub measurable_const)
        rw [Function.comp_def, Function.comp_def] at hm
        simp only [heq] at hm; exact hm)
  have hd_pt : ∀ (n : ℕ) (i : Fin n) (ω : Ω), d n i.1 ω =
      (drScore πS (areaProb P (A 0)) (crossFittedOutcomeReg (fold n) (mHat n · ω) i)
        (crossFittedPropensity (fold n) (eHat n · ω) i)
        (crossFittedAreaProb (fold n) (πAHat n · ω) i) j
        (realizedOutcome (T i.1) (Y i.1) ω) (X i.1 ω) (Z i.1 ω) (T i.1 ω) (A i.1 ω) (S i.1 ω) -
        φ0 i.1 ω) - (tauHT n ω - τ) := fun n i ω ↦ by
    dsimp only [d]; split_ifs with h
    · rfl
    · exact absurd i.2 h
  have hd_lim : TendstoInMeasure P (fun (n : ℕ) ω ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, d n i.1 ω ^ 2)
      atTop 0 := by
    have htau_sq : TendstoInMeasure P (fun (n : ℕ) ω ↦ (tauHT n ω - τ) * (tauHT n ω - τ))
        atTop 0 :=
      tendstoInMeasure_zero_mul_const_lim htauHT_sub (b := 0) htauHT_sub
    have hsum : TendstoInMeasure P (fun (n : ℕ) ω ↦
        2 * ((n : ℝ)⁻¹ * ∑ i : Fin n,
          (drScore πS (areaProb P (A 0)) (crossFittedOutcomeReg (fold n) (mHat n · ω) i)
            (crossFittedPropensity (fold n) (eHat n · ω) i)
            (crossFittedAreaProb (fold n) (πAHat n · ω) i) j
            (realizedOutcome (T i.1) (Y i.1) ω)
            (X i.1 ω) (Z i.1 ω) (T i.1 ω) (A i.1 ω) (S i.1 ω) - φ0 i.1 ω) ^ 2) +
        2 * ((tauHT n ω - τ) * (tauHT n ω - τ))) atTop 0 :=
      (tendstoInMeasure_add_zero
        (tendstoInMeasure_const_mul_zero 2 hΔ_sq_0)
        (tendstoInMeasure_const_mul_zero 2 htau_sq)).congr'
        (Eventually.of_forall fun _ ↦ Eventually.of_forall fun _ ↦ by dsimp only [φ0])
        (Eventually.of_forall fun _ ↦ rfl)
    refine tendstoInMeasure_of_abs_le_ae (fun (n : ℕ) ↦ Eventually.of_forall fun ω ↦ ?_) hsum
    by_cases hn : n = 0
    · subst hn
      simp only [d, Nat.cast_zero, inv_zero, zero_mul, abs_zero, mul_zero, zero_add]
      exact mul_nonneg zero_le_two (mul_self_nonneg _)
    · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
      rw [abs_of_nonneg (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))]
      calc (n : ℝ)⁻¹ * ∑ i : Fin n, d n i.1 ω ^ 2
          ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, (2 * (drScore πS (areaProb P (A 0))
              (crossFittedOutcomeReg (fold n) (mHat n · ω) i)
              (crossFittedPropensity (fold n) (eHat n · ω) i)
              (crossFittedAreaProb (fold n) (πAHat n · ω) i) j
              (realizedOutcome (T i.1) (Y i.1) ω)
              (X i.1 ω) (Z i.1 ω) (T i.1 ω) (A i.1 ω) (S i.1 ω) - φ0 i.1 ω) ^ 2 +
              2 * ((tauHT n ω - τ) * (tauHT n ω - τ))) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ by
              rw [hd_pt]; nlinarith [sq_nonneg ((drScore πS (areaProb P (A 0))
                (crossFittedOutcomeReg (fold n) (mHat n · ω) i)
                (crossFittedPropensity (fold n) (eHat n · ω) i)
                (crossFittedAreaProb (fold n) (πAHat n · ω) i) j
                (realizedOutcome (T i.1) (Y i.1) ω)
                (X i.1 ω) (Z i.1 ω) (T i.1 ω) (A i.1 ω) (S i.1 ω) - φ0 i.1 ω) +
                (tauHT n ω - τ))]) (by positivity)
        _ = 2 * ((n : ℝ)⁻¹ * ∑ i : Fin n, (drScore πS (areaProb P (A 0))
              (crossFittedOutcomeReg (fold n) (mHat n · ω) i)
              (crossFittedPropensity (fold n) (eHat n · ω) i)
              (crossFittedAreaProb (fold n) (πAHat n · ω) i) j
              (realizedOutcome (T i.1) (Y i.1) ω)
              (X i.1 ω) (Z i.1 ω) (T i.1 ω) (A i.1 ω) (S i.1 ω) - φ0 i.1 ω) ^ 2) +
              2 * ((tauHT n ω - τ) * (tauHT n ω - τ)) := by
            simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
              Fintype.card_fin, nsmul_eq_mul, mul_add]; field_simp [hn_pos.ne']
  refine (tendstoInMeasure_sampleMean_sq_pert hu_lim hd_lim).congr'
    (Eventually.of_forall fun (n : ℕ) ↦ Eventually.of_forall fun ω ↦ ?_)
    (Eventually.of_forall fun _ ↦ rfl)
  dsimp only
  by_cases hn : n = 0
  · subst hn; simp [htAreaVarEst_def]
  · have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
    rw [htAreaVarEst_def]
    have hpt : ∀ i : Fin n, u n i.1 ω + d n i.1 ω =
        drScore πS (areaProb P (A 0)) (crossFittedOutcomeReg (fold n) (mHat n · ω) i)
          (crossFittedPropensity (fold n) (eHat n · ω) i)
          (crossFittedAreaProb (fold n) (πAHat n · ω) i) j
          (realizedOutcome (T i.1) (Y i.1) ω)
          (X i.1 ω) (Z i.1 ω) (T i.1 ω) (A i.1 ω) (S i.1 ω) - tauHT n ω :=
      fun i ↦ by rw [hd_pt]; dsimp only [u, φ0]; ring
    simp_rw [hpt]; dsimp only [tauHT]; field_simp [hn_ne]

/-- **Variance estimator consistency (`eqn:vht`, `main.tex:773`) for
$\widehat{V}_j^{\mathrm{Hajek}}$**:
$$n \widehat{V}_j^{\mathrm{Hajek}} \xrightarrow{p}
\mathbb{E}\!\left[\big(\phi_{ij}(W; \eta_0) - \tau_j w_{ij1}(W; \eta_0)\big)^2\right].$$ -/
theorem tendstoInMeasure_nha_hajekAreaVarEst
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
    TendstoInMeasure P (fun (n : ℕ) ω ↦ (n : ℝ) *
      hajekAreaVarEst
        (fun i : Fin n ↦ drScore πS (areaProb P (A 0))
          (crossFittedOutcomeReg (fold n) (mHat n · ω) i)
          (crossFittedPropensity (fold n) (eHat n · ω) i)
          (crossFittedAreaProb (fold n) (πAHat n · ω) i) j
          (realizedOutcome (T i.1) (Y i.1) ω) (X i.1 ω) (Z i.1 ω) (T i.1 ω) (A i.1 ω) (S i.1 ω))
        (fun i : Fin n ↦ drWeight₁ πS (areaProb P (A 0))
          (crossFittedAreaProb (fold n) (πAHat n · ω) i) j (X i.1 ω) (Z i.1 ω) (S i.1 ω))
        (hajekWeightMean πS (areaProb P (A 0)) (crossFittedAreaProb (fold n) (πAHat n · ω)) j
          (fun i : Fin n ↦ X i.1 ω) (fun i : Fin n ↦ Z i.1 ω) (fun i : Fin n ↦ S i.1 ω))
        (hajekAreaATE πS (areaProb P (A 0)) (crossFittedOutcomeReg (fold n) (mHat n · ω))
          (crossFittedPropensity (fold n) (eHat n · ω))
          (crossFittedAreaProb (fold n) (πAHat n · ω)) j
          (fun i : Fin n ↦ realizedOutcome (T i.1) (Y i.1) ω)
          (fun i : Fin n ↦ X i.1 ω) (fun i : Fin n ↦ Z i.1 ω)
          (fun i : Fin n ↦ T i.1 ω) (fun i : Fin n ↦ A i.1 ω) (fun i : Fin n ↦ S i.1 ω)))
      atTop (fun _ ↦ ∫ ω, (drScore πS (areaProb P (A 0)) m₀ e₀ πA₀ j
        (realizedOutcome (T 0) (Y 0) ω) (X 0 ω) (Z 0 ω) (T 0 ω) (A 0 ω) (S 0 ω) -
        areaATE P (A 0) (Y 0) j *
          drWeight₁ πS (areaProb P (A 0)) πA₀ j (X 0 ω) (Z 0 ω) (S 0 ω)) ^ 2 ∂P) := by
  let τ := areaATE P (A 0) (Y 0) j
  let 𝒲_t := (ℝ × ℝ) × (𝒳 × 𝒵) × (Bool × 𝒜 × Bool)
  let φ0 : ℕ → Ω → ℝ := fun m ω ↦ drScore πS (areaProb P (A 0)) m₀ e₀ πA₀ j
    (realizedOutcome (T m) (Y m) ω) (X m ω) (Z m ω) (T m ω) (A m ω) (S m ω)
  let w1_0 : ℕ → Ω → ℝ := fun m ω ↦ drWeight₁ πS (areaProb P (A 0)) πA₀ j (X m ω) (Z m ω) (S m ω)
  let φ0_w : 𝒲_t → ℝ := fun w ↦ drScore πS (areaProb P (A 0)) m₀ e₀ πA₀ j
    (if w.2.2.1 then w.1.2 else w.1.1) w.2.1.1 w.2.1.2 w.2.2.1 w.2.2.2.1 w.2.2.2.2
  let w1_w : 𝒲_t → ℝ := fun w ↦ drWeight₁ πS (areaProb P (A 0)) πA₀ j w.2.1.1 w.2.1.2 w.2.2.2.2
  have hφ0_w_meas : Measurable φ0_w := measurable_drScore_w hπS hπA₀ he₀ hm₀ j
  have hw1_w_meas : Measurable w1_w := measurable_drWeight₁_w hπS hπA₀ j
  have hφ0_2 := memLp_drScore_zero (hX 0) (hZ 0) (hA 0) (hT 0) (hS 0)
    (hY_meas 0 false) (hY_meas 0 true) hπS hπA₀ he₀ hm₀ hA2 hov j hSA1
  have hw1_2 : MemLp (w1_0 0) 2 P :=
    memLp_two_drWeight₁ (hX 0) (hZ 0) (hA 0) (hS 0) hπS hπA₀ hov j
  let wBar1 : ℕ → Ω → ℝ := fun n ω ↦ hajekWeightMean πS (areaProb P (A 0))
    (crossFittedAreaProb (fold n) (πAHat n · ω)) j
    (fun i : Fin n ↦ X i.1 ω) (fun i : Fin n ↦ Z i.1 ω) (fun i : Fin n ↦ S i.1 ω)
  let tauHT : ℕ → Ω → ℝ := fun n ω ↦ htAreaATE πS (areaProb P (A 0))
    (crossFittedOutcomeReg (fold n) (mHat n · ω)) (crossFittedPropensity (fold n) (eHat n · ω))
    (crossFittedAreaProb (fold n) (πAHat n · ω)) j
    (fun i : Fin n ↦ realizedOutcome (T i.1) (Y i.1) ω)
    (fun i : Fin n ↦ X i.1 ω) (fun i : Fin n ↦ Z i.1 ω)
    (fun i : Fin n ↦ T i.1 ω) (fun i : Fin n ↦ A i.1 ω) (fun i : Fin n ↦ S i.1 ω)
  let tauHajek : ℕ → Ω → ℝ := fun n ω ↦ hajekAreaATE πS (areaProb P (A 0))
    (crossFittedOutcomeReg (fold n) (mHat n · ω)) (crossFittedPropensity (fold n) (eHat n · ω))
    (crossFittedAreaProb (fold n) (πAHat n · ω)) j
    (fun i : Fin n ↦ realizedOutcome (T i.1) (Y i.1) ω)
    (fun i : Fin n ↦ X i.1 ω) (fun i : Fin n ↦ Z i.1 ω)
    (fun i : Fin n ↦ T i.1 ω) (fun i : Fin n ↦ A i.1 ω) (fun i : Fin n ↦ S i.1 ω)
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
      (Eventually.of_forall fun _ ↦ Eventually.of_forall fun _ ↦ by dsimp [wBar1]; ring)
      (Eventually.of_forall fun _ ↦ rfl)
  have hwBar_inv : TendstoInMeasure P (fun (n : ℕ) ω ↦ (wBar1 n ω)⁻¹) atTop (fun _ ↦ (1 : ℝ)) := by
    simpa using tendstoInMeasure_inv_const_lim one_ne_zero hwBar_one
  have hwBar_inv_sq :
      TendstoInMeasure P (fun (n : ℕ) ω ↦ (wBar1 n ω)⁻¹ ^ 2) atTop (fun _ ↦ (1 : ℝ)) := by
    have hm : TendstoInMeasure P (fun (n : ℕ) ω ↦ (wBar1 n ω)⁻¹ * (wBar1 n ω)⁻¹)
        atTop (fun _ ↦ (1 : ℝ)) := by
      convert tendstoInMeasure_mul_const_lim (a := (1 : ℝ)) (b := (1 : ℝ)) hwBar_inv hwBar_inv
        using 1
      ext; simp [-mul_eq_zero, -zero_eq_mul]
    refine hm.congr' (Eventually.of_forall fun _ ↦ Eventually.of_forall fun _ ↦ by ring)
      (Eventually.of_forall fun _ ↦ rfl)
  have htauHT_sub := tendstoInMeasure_htAreaATE_sub hX hZ hA hT hS hY_meas hindep hident hπS hπA₀
    he₀ hm₀ hA1 hA2 hov hA4 j hSA1 hSA2 hθ_meas hSA3 hmEval heEval hπAEval hm_eq he_eq hπA_eq
  have htauHT_lim : TendstoInMeasure P tauHT atTop (fun _ ↦ τ) := by
    have hadd : TendstoInMeasure P (fun (n : ℕ) ω ↦ (tauHT n ω - τ) + τ) atTop (fun _ ↦ τ) := by
      convert tendstoInMeasure_add_const (a := (0 : ℝ)) (b := τ) htauHT_sub
        (tendstoInMeasure_of_tendsto_ae (fun _ ↦ aestronglyMeasurable_const)
          (Eventually.of_forall fun _ ↦ tendsto_const_nhds (x := τ))) using 1
      ext; simp [-mul_eq_zero, -zero_eq_mul]
    refine hadd.congr' (Eventually.of_forall fun _ ↦ Eventually.of_forall fun _ ↦ by ring)
      (Eventually.of_forall fun _ ↦ rfl)
  have htauHajek_sub : TendstoInMeasure P (fun (n : ℕ) ω ↦ tauHajek n ω - τ) atTop 0 := by
    have hprod : TendstoInMeasure P (fun (n : ℕ) ω ↦ tauHT n ω * (wBar1 n ω)⁻¹)
        atTop (fun _ ↦ τ) := by
      convert tendstoInMeasure_mul_const_lim (a := τ) (b := (1 : ℝ)) htauHT_lim hwBar_inv using 1
      ext; simp [-mul_eq_zero, -zero_eq_mul]
    have hsub : TendstoInMeasure P (fun (n : ℕ) ω ↦ tauHT n ω * (wBar1 n ω)⁻¹ - τ) atTop 0 := by
      convert tendstoInMeasure_sub_const (a := τ) (b := τ) hprod
        (tendstoInMeasure_of_tendsto_ae (fun _ ↦ aestronglyMeasurable_const)
          (Eventually.of_forall fun _ ↦ tendsto_const_nhds (x := τ))) using 1
      ext; simp [-mul_eq_zero, -zero_eq_mul]
    refine hsub.congr' (Eventually.of_forall fun (n : ℕ) ↦ Eventually.of_forall fun ω ↦ ?_)
      (Eventually.of_forall fun _ ↦ rfl)
    by_cases hn : n = 0
    · subst hn; simp [tauHajek, tauHT, wBar1, hajekAreaATE_def, htAreaATE_def, hajekWeightMean_def]
    · dsimp [tauHajek, tauHT, wBar1]; rw [hajekAreaATE_eq_div_hajekWeightMean hn, div_eq_mul_inv]
  have hΔs_sq_0 := tendstoInMeasure_drScore_diff_sq_zero hX hZ hA hT hS hY_meas hident hπS hπA₀
    he₀ hm₀ hA2 hov j hSA1 hSA2 hθ_meas hSA3 hmEval heEval hπAEval hm_eq he_eq hπA_eq
  have hΔw_sq_0 := tendstoInMeasure_drWeight₁_diff_sq_zero hX hZ hA hT hS hY_meas hident hπS hπA₀
    hov j hSA2 hθ_meas hSA3 hπAEval hπA_eq
  let u : ℕ → ℕ → Ω → ℝ := fun _ m ω ↦ φ0 m ω - τ * w1_0 m ω
  let d : ℕ → ℕ → Ω → ℝ := fun n m ω ↦ if h : m < n then
    (drScore πS (areaProb P (A 0)) (crossFittedOutcomeReg (fold n) (mHat n · ω) ⟨m, h⟩)
      (crossFittedPropensity (fold n) (eHat n · ω) ⟨m, h⟩)
      (crossFittedAreaProb (fold n) (πAHat n · ω) ⟨m, h⟩) j
      (realizedOutcome (T m) (Y m) ω) (X m ω) (Z m ω) (T m ω) (A m ω) (S m ω) - φ0 m ω) -
    τ * (drWeight₁ πS (areaProb P (A 0)) (crossFittedAreaProb (fold n) (πAHat n · ω) ⟨m, h⟩) j
      (X m ω) (Z m ω) (S m ω) - w1_0 m ω) -
    (tauHajek n ω - τ) * drWeight₁ πS (areaProb P (A 0))
      (crossFittedAreaProb (fold n) (πAHat n · ω) ⟨m, h⟩) j (X m ω) (Z m ω) (S m ω) else 0
  have hu_lim : TendstoInMeasure P (fun (n : ℕ) ω ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, u n i.1 ω ^ 2)
      atTop (fun _ ↦ ∫ ω, u 0 0 ω ^ 2 ∂P) := by
    have hy_eq : ∀ m ω, (if T m ω = true then Y m true ω else Y m false ω) = Y m (T m ω) ω :=
      fun m ω ↦ by cases T m ω <;> rfl
    have heq : ∀ m ω, φ0_w (unitTuple Y X Z T A S m ω) - τ * w1_w (unitTuple Y X Z T A S m ω) =
        φ0 m ω - τ * w1_0 m ω := fun m ω ↦ by
      dsimp only [φ0_w, w1_w, φ0, w1_0]; rw [unitTuple_def]; dsimp only
      rw [hy_eq m ω, ← realizedOutcome_apply (T m) (Y m) ω]
    exact tendstoInMeasure_iid_sampleMean_sq (hφ0_2.sub (hw1_2.const_mul τ))
      (by have : (fun m ω ↦ φ0 m ω - τ * w1_0 m ω) =
            fun m ↦ (fun w ↦ φ0_w w - τ * w1_w w) ∘ unitTuple Y X Z T A S m := by
            ext m ω; exact (heq m ω).symm
          rw [this]; exact hindep.comp _ fun _ ↦ hφ0_w_meas.sub (measurable_const.mul hw1_w_meas))
      (fun m ↦ by
        have hm := (hident m).comp (u := fun w ↦ φ0_w w - τ * w1_w w)
          (hφ0_w_meas.sub (measurable_const.mul hw1_w_meas))
        rw [Function.comp_def, Function.comp_def] at hm
        simp only [heq] at hm; exact hm)
  have hd_pt : ∀ (n : ℕ) (i : Fin n) (ω : Ω), d n i.1 ω =
      (drScore πS (areaProb P (A 0)) (crossFittedOutcomeReg (fold n) (mHat n · ω) i)
        (crossFittedPropensity (fold n) (eHat n · ω) i)
        (crossFittedAreaProb (fold n) (πAHat n · ω) i) j
        (realizedOutcome (T i.1) (Y i.1) ω) (X i.1 ω) (Z i.1 ω) (T i.1 ω) (A i.1 ω) (S i.1 ω) -
        φ0 i.1 ω) -
      τ * (drWeight₁ πS (areaProb P (A 0)) (crossFittedAreaProb (fold n) (πAHat n · ω) i) j
        (X i.1 ω) (Z i.1 ω) (S i.1 ω) - w1_0 i.1 ω) -
      (tauHajek n ω - τ) * drWeight₁ πS (areaProb P (A 0))
        (crossFittedAreaProb (fold n) (πAHat n · ω) i) j (X i.1 ω) (Z i.1 ω) (S i.1 ω) :=
    fun n i ω ↦ by
      dsimp only [d]; split_ifs with h
      · rfl
      · exact absurd i.2 h
  have hd_lim : TendstoInMeasure P (fun (n : ℕ) ω ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, d n i.1 ω ^ 2)
      atTop 0 := by
    have htau_sq : TendstoInMeasure P (fun (n : ℕ) ω ↦ (tauHajek n ω - τ) ^ 2) atTop 0 :=
      (tendstoInMeasure_zero_mul_const_lim htauHajek_sub (b := 0) htauHajek_sub).congr'
        (Eventually.of_forall fun _ ↦ Eventually.of_forall fun _ ↦ by dsimp only; ring)
        (Eventually.of_forall fun _ ↦ rfl)
    have hw1_sq_slln := tendstoInMeasure_iid_sampleMean_sq hw1_2
      (hindep.comp (fun _ ↦ w1_w) (fun _ ↦ hw1_w_meas))
      (fun m ↦ (hident m).comp hw1_w_meas)
    have h3 : TendstoInMeasure P (fun (n : ℕ) ω ↦
        6 * (tauHajek n ω - τ) ^ 2 *
          ((n : ℝ)⁻¹ * ∑ i : Fin n, w1_w (unitTuple Y X Z T A S i.1 ω) ^ 2)) atTop 0 :=
      tendstoInMeasure_zero_mul_const_lim (tendstoInMeasure_const_mul_zero 6 htau_sq)
        hw1_sq_slln
    have h4 : TendstoInMeasure P (fun (n : ℕ) ω ↦
        6 * (tauHajek n ω - τ) ^ 2 *
          ((n : ℝ)⁻¹ * ∑ i : Fin n, (drWeight₁ πS (areaProb P (A 0))
            (crossFittedAreaProb (fold n) (πAHat n · ω) i) j
            (X i.1 ω) (Z i.1 ω) (S i.1 ω) - w1_0 i.1 ω) ^ 2)) atTop 0 :=
      (tendstoInMeasure_zero_mul_const_lim (tendstoInMeasure_const_mul_zero 6 htau_sq)
        (b := 0) hΔw_sq_0).congr'
        (Eventually.of_forall fun _ ↦ Eventually.of_forall fun _ ↦ by dsimp only [w1_0])
        (Eventually.of_forall fun _ ↦ rfl)
    have hsum : TendstoInMeasure P (fun (n : ℕ) ω ↦
        3 * ((n : ℝ)⁻¹ * ∑ i : Fin n, (drScore πS (areaProb P (A 0))
          (crossFittedOutcomeReg (fold n) (mHat n · ω) i)
          (crossFittedPropensity (fold n) (eHat n · ω) i)
          (crossFittedAreaProb (fold n) (πAHat n · ω) i) j
          (realizedOutcome (T i.1) (Y i.1) ω)
          (X i.1 ω) (Z i.1 ω) (T i.1 ω) (A i.1 ω) (S i.1 ω) - φ0 i.1 ω) ^ 2) +
        3 * τ ^ 2 * ((n : ℝ)⁻¹ * ∑ i : Fin n, (drWeight₁ πS (areaProb P (A 0))
          (crossFittedAreaProb (fold n) (πAHat n · ω) i) j
          (X i.1 ω) (Z i.1 ω) (S i.1 ω) - w1_0 i.1 ω) ^ 2) +
        6 * (tauHajek n ω - τ) ^ 2 *
          ((n : ℝ)⁻¹ * ∑ i : Fin n, w1_w (unitTuple Y X Z T A S i.1 ω) ^ 2) +
        6 * (tauHajek n ω - τ) ^ 2 * ((n : ℝ)⁻¹ * ∑ i : Fin n, (drWeight₁ πS (areaProb P (A 0))
          (crossFittedAreaProb (fold n) (πAHat n · ω) i) j
          (X i.1 ω) (Z i.1 ω) (S i.1 ω) - w1_0 i.1 ω) ^ 2)) atTop 0 :=
      (tendstoInMeasure_add_zero
        (tendstoInMeasure_add_zero
          (tendstoInMeasure_add_zero
            (tendstoInMeasure_const_mul_zero 3 hΔs_sq_0)
            (tendstoInMeasure_const_mul_zero (3 * τ ^ 2) hΔw_sq_0))
          h3)
        h4).congr'
        (Eventually.of_forall fun _ ↦ Eventually.of_forall fun _ ↦ by
          dsimp only [φ0, w1_0])
        (Eventually.of_forall fun _ ↦ rfl)
    refine tendstoInMeasure_of_abs_le_ae (fun (n : ℕ) ↦ Eventually.of_forall fun ω ↦ ?_) hsum
    by_cases hn : n = 0
    · subst hn; simp [d]
    · rw [abs_of_nonneg (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))]
      have hpt : ∀ i : Fin n, d n i.1 ω ^ 2 ≤
          3 * (drScore πS (areaProb P (A 0)) (crossFittedOutcomeReg (fold n) (mHat n · ω) i)
              (crossFittedPropensity (fold n) (eHat n · ω) i)
              (crossFittedAreaProb (fold n) (πAHat n · ω) i) j
              (realizedOutcome (T i.1) (Y i.1) ω)
              (X i.1 ω) (Z i.1 ω) (T i.1 ω) (A i.1 ω) (S i.1 ω) - φ0 i.1 ω) ^ 2 +
          3 * τ ^ 2 * (drWeight₁ πS (areaProb P (A 0))
              (crossFittedAreaProb (fold n) (πAHat n · ω) i) j
              (X i.1 ω) (Z i.1 ω) (S i.1 ω) - w1_0 i.1 ω) ^ 2 +
          6 * (tauHajek n ω - τ) ^ 2 * w1_w (unitTuple Y X Z T A S i.1 ω) ^ 2 +
          6 * (tauHajek n ω - τ) ^ 2 * (drWeight₁ πS (areaProb P (A 0))
              (crossFittedAreaProb (fold n) (πAHat n · ω) i) j
              (X i.1 ω) (Z i.1 ω) (S i.1 ω) - w1_0 i.1 ω) ^ 2 := fun i ↦ by
        rw [hd_pt]
        set a := drScore πS (areaProb P (A 0)) (crossFittedOutcomeReg (fold n) (mHat n · ω) i)
            (crossFittedPropensity (fold n) (eHat n · ω) i)
            (crossFittedAreaProb (fold n) (πAHat n · ω) i) j
            (realizedOutcome (T i.1) (Y i.1) ω)
            (X i.1 ω) (Z i.1 ω) (T i.1 ω) (A i.1 ω) (S i.1 ω) - φ0 i.1 ω
        set b := drWeight₁ πS (areaProb P (A 0)) (crossFittedAreaProb (fold n) (πAHat n · ω) i) j
            (X i.1 ω) (Z i.1 ω) (S i.1 ω) - w1_0 i.1 ω
        set c := tauHajek n ω - τ
        have hw1_id : drWeight₁ πS (areaProb P (A 0))
            (crossFittedAreaProb (fold n) (πAHat n · ω) i) j (X i.1 ω) (Z i.1 ω) (S i.1 ω) =
            w1_w (unitTuple Y X Z T A S i.1 ω) + b := by
          dsimp only [b, w1_0, w1_w]; rw [unitTuple_def]; dsimp only; ring
        rw [hw1_id]
        nlinarith [sq_nonneg (a + τ * b),
          sq_nonneg (a + c * (w1_w (unitTuple Y X Z T A S i.1 ω) + b)),
          sq_nonneg (τ * b - c * (w1_w (unitTuple Y X Z T A S i.1 ω) + b)),
          sq_nonneg (c * (w1_w (unitTuple Y X Z T A S i.1 ω) - b))]
      calc (n : ℝ)⁻¹ * ∑ i : Fin n, d n i.1 ω ^ 2
          ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, (3 * (drScore πS (areaProb P (A 0))
              (crossFittedOutcomeReg (fold n) (mHat n · ω) i)
              (crossFittedPropensity (fold n) (eHat n · ω) i)
              (crossFittedAreaProb (fold n) (πAHat n · ω) i) j
              (realizedOutcome (T i.1) (Y i.1) ω)
              (X i.1 ω) (Z i.1 ω) (T i.1 ω) (A i.1 ω) (S i.1 ω) - φ0 i.1 ω) ^ 2 +
            3 * τ ^ 2 * (drWeight₁ πS (areaProb P (A 0))
              (crossFittedAreaProb (fold n) (πAHat n · ω) i) j
              (X i.1 ω) (Z i.1 ω) (S i.1 ω) - w1_0 i.1 ω) ^ 2 +
            6 * (tauHajek n ω - τ) ^ 2 * w1_w (unitTuple Y X Z T A S i.1 ω) ^ 2 +
            6 * (tauHajek n ω - τ) ^ 2 * (drWeight₁ πS (areaProb P (A 0))
              (crossFittedAreaProb (fold n) (πAHat n · ω) i) j
              (X i.1 ω) (Z i.1 ω) (S i.1 ω) - w1_0 i.1 ω) ^ 2) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hpt i) (by positivity)
        _ = 3 * ((n : ℝ)⁻¹ * ∑ i : Fin n, (drScore πS (areaProb P (A 0))
              (crossFittedOutcomeReg (fold n) (mHat n · ω) i)
              (crossFittedPropensity (fold n) (eHat n · ω) i)
              (crossFittedAreaProb (fold n) (πAHat n · ω) i) j
              (realizedOutcome (T i.1) (Y i.1) ω)
              (X i.1 ω) (Z i.1 ω) (T i.1 ω) (A i.1 ω) (S i.1 ω) - φ0 i.1 ω) ^ 2) +
            3 * τ ^ 2 * ((n : ℝ)⁻¹ * ∑ i : Fin n, (drWeight₁ πS (areaProb P (A 0))
              (crossFittedAreaProb (fold n) (πAHat n · ω) i) j
              (X i.1 ω) (Z i.1 ω) (S i.1 ω) - w1_0 i.1 ω) ^ 2) +
            6 * (tauHajek n ω - τ) ^ 2 * ((n : ℝ)⁻¹ * ∑ i : Fin n,
              w1_w (unitTuple Y X Z T A S i.1 ω) ^ 2) +
            6 * (tauHajek n ω - τ) ^ 2 * ((n : ℝ)⁻¹ * ∑ i : Fin n, (drWeight₁ πS (areaProb P (A 0))
              (crossFittedAreaProb (fold n) (πAHat n · ω) i) j
              (X i.1 ω) (Z i.1 ω) (S i.1 ω) - w1_0 i.1 ω) ^ 2) := by
            simp only [Finset.sum_add_distrib, ← Finset.mul_sum, mul_add]; ring
  have hnum := tendstoInMeasure_sampleMean_sq_pert hu_lim hd_lim
  have htot : TendstoInMeasure P (fun (n : ℕ) ω ↦ (wBar1 n ω)⁻¹ ^ 2 *
      ((n : ℝ)⁻¹ * ∑ i : Fin n, (u n i.1 ω + d n i.1 ω) ^ 2))
      atTop (fun _ ↦ ∫ ω, u 0 0 ω ^ 2 ∂P) :=
    (tendstoInMeasure_mul_const_lim (a := (1 : ℝ)) (b := ∫ ω, u 0 0 ω ^ 2 ∂P)
      hwBar_inv_sq hnum).congr'
      (Eventually.of_forall fun _ ↦ Eventually.of_forall fun _ ↦ rfl)
      (Eventually.of_forall fun _ ↦ by
        change (1 : ℝ) * (∫ ω, u 0 0 ω ^ 2 ∂P) = ∫ ω, u 0 0 ω ^ 2 ∂P
        rw [one_mul])
  refine htot.congr' (Eventually.of_forall fun (n : ℕ) ↦ Eventually.of_forall fun ω ↦ ?_)
    (Eventually.of_forall fun _ ↦ rfl)
  dsimp only
  by_cases hn : n = 0
  · subst hn; simp [hajekAreaVarEst_def]
  · have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
    rw [hajekAreaVarEst_def]
    have hpt : ∀ i : Fin n, u n i.1 ω + d n i.1 ω =
        drScore πS (areaProb P (A 0)) (crossFittedOutcomeReg (fold n) (mHat n · ω) i)
          (crossFittedPropensity (fold n) (eHat n · ω) i)
          (crossFittedAreaProb (fold n) (πAHat n · ω) i) j
          (realizedOutcome (T i.1) (Y i.1) ω)
          (X i.1 ω) (Z i.1 ω) (T i.1 ω) (A i.1 ω) (S i.1 ω) -
        tauHajek n ω * drWeight₁ πS (areaProb P (A 0))
          (crossFittedAreaProb (fold n) (πAHat n · ω) i) j (X i.1 ω) (Z i.1 ω) (S i.1 ω) :=
      fun i ↦ by rw [hd_pt]; dsimp only [u, φ0, w1_0]; ring
    simp_rw [hpt]; dsimp only [wBar1, tauHajek]; field_simp [hn_ne]

end AsymptoticsVariance

end

end Papers.arxiv_2605_03285
