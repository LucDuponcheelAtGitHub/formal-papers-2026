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

public import Papers.arxiv_2605_03285.AsymptoticsRates
public import Mathlib.Probability.CentralLimitTheorem

/-!
# Cross-Fitted Empirical-Process Bounds, Measurability, and CLT Bridge

Develops unit-tuple and score measurability lemmas, zero-mean and $L^2$ properties of the oracle
doubly robust score `drScore`, cross-fitted empirical-process convergence-in-probability lemmas
(`tendstoInMeasure_fold_empProc_sqrt_zero` and `tendstoInMeasure_fold_sampleMean_sq_zero`), and the
linear-representation CLT transfer lemma `tendstoInDistribution_clt_of_linear_repr` for Theorem 3
(`thm:an`) and variance consistency (`eqn:vht`) in
*Causal Small Area Estimation with Survey-only Covariates* (`arXiv:2605.03285`).

## Main declarations

- `Papers.arxiv_2605_03285.measurable_drScore_w`,
  `Papers.arxiv_2605_03285.measurable_drScore_theta_w`,
  `Papers.arxiv_2605_03285.measurable_drWeight₁_w`,
  `Papers.arxiv_2605_03285.measurable_drWeight₁_theta_w`,
  `Papers.arxiv_2605_03285.measurable_cf_drScore`,
  `Papers.arxiv_2605_03285.measurable_cf_drWeight₁`,
  `Papers.arxiv_2605_03285.measurable_cf_htAreaATE`,
  `Papers.arxiv_2605_03285.measurable_cf_orthoHajekAreaATE`,
  `Papers.arxiv_2605_03285.measurable_cf_hajekAreaATE`: measurability of working-model and
  cross-fitted estimators.
- `Papers.arxiv_2605_03285.memLp_drScore_zero`,
  `Papers.arxiv_2605_03285.integral_drScore_zero_eq_areaATE`: $L^2$ integrability and
  unbiasedness of the oracle score.
- `Papers.arxiv_2605_03285.tendstoInMeasure_fold_empProc_sqrt_zero`,
  `Papers.arxiv_2605_03285.tendstoInMeasure_fold_sampleMean_sq_zero`: cross-fitted $K$-fold
  empirical-process convergence in probability.
- `Papers.arxiv_2605_03285.tendstoInDistribution_clt_of_linear_repr`: CLT bridge from an
  asymptotically linear representation.

## Source correspondence

Source: `main.tex` (`arXiv:2605.03285`), Section 3.4 and
Appendix S4 (`main.tex:1745-1779`).
-/

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology InnerProductSpace

namespace Papers.arxiv_2605_03285

public section

section CrossFitBounds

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

/-- Boolean branch-selection identity `(if t = true then f true else f false) = f t`. -/
theorem bool_ite_apply {α : Type*} (f : Bool → α) (t : Bool) :
    (if t = true then f true else f false) = f t := by
  cases t <;> rfl

/-- Measurability of the unit observable/potential tuple `unitTuple Y X Z T A S m`. -/
theorem measurable_unitTuple (hX : ∀ m, Measurable (X m)) (hZ : ∀ m, Measurable (Z m))
    (hA : ∀ m, Measurable (A m)) (hT : ∀ m, Measurable (T m)) (hS : ∀ m, Measurable (S m))
    (hY_meas : ∀ m t, Measurable (Y m t)) (m : ℕ) : Measurable (unitTuple Y X Z T A S m) :=
  ((hY_meas m false).prodMk (hY_meas m true)).prodMk
    (((hX m).prodMk (hZ m)).prodMk ((hT m).prodMk ((hA m).prodMk (hS m))))

omit [IsProbabilityMeasure P] in
/-- Measurability of `drScore` as a function of the single-unit tuple `w`. -/
theorem measurable_drScore_w [MeasurableSingletonClass 𝒜]
    {pArea : 𝒜 → ℝ} (hπS : IsSamplingProb P (X 0) (A 0) (S 0) πS)
    (hπA₀ : IsSampleAreaProb P (X 0) (Z 0) (A 0) (S 0) πA₀)
    (he₀ : IsSamplePropensity P (X 0) (Z 0) (T 0) (S 0) e₀)
    (hm₀ : IsOutcomeRegression P (X 0) (Z 0) (T 0) (S 0) (realizedOutcome (T 0) (Y 0)) m₀)
    (j : 𝒜) :
    Measurable (fun w : (ℝ × ℝ) × (𝒳 × 𝒵) × (Bool × 𝒜 × Bool) ↦
      drScore πS pArea m₀ e₀ πA₀ j
        (if w.2.2.1 then w.1.2 else w.1.1) w.2.1.1 w.2.1.2 w.2.2.1 w.2.2.2.1 w.2.2.2.2) := by
  let 𝒲_t := (ℝ × ℝ) × (𝒳 × 𝒵) × (Bool × 𝒜 × Bool)
  have hy0 : Measurable (fun w : 𝒲_t ↦ w.1.1) := measurable_fst.comp measurable_fst
  have hy1 : Measurable (fun w : 𝒲_t ↦ w.1.2) := measurable_snd.comp measurable_fst
  have hx : Measurable (fun w : 𝒲_t ↦ w.2.1.1) :=
    measurable_fst.comp (measurable_fst.comp measurable_snd)
  have hz : Measurable (fun w : 𝒲_t ↦ w.2.1.2) :=
    measurable_snd.comp (measurable_fst.comp measurable_snd)
  have ht : Measurable (fun w : 𝒲_t ↦ w.2.2.1) :=
    measurable_fst.comp (measurable_snd.comp measurable_snd)
  have ha : Measurable (fun w : 𝒲_t ↦ w.2.2.2.1) :=
    measurable_fst.comp (measurable_snd.comp (measurable_snd.comp measurable_snd))
  have hs : Measurable (fun w : 𝒲_t ↦ w.2.2.2.2) :=
    measurable_snd.comp (measurable_snd.comp (measurable_snd.comp measurable_snd))
  have hy : Measurable (fun w : 𝒲_t ↦ if w.2.2.1 then w.1.2 else w.1.1) :=
    Measurable.ite (ht (measurableSet_singleton true)) hy1 hy0
  have hbool_s := measurable_boolInd_comp hs
  have harea_a := measurable_areaInd_comp ha j
  have hbool_t := measurable_boolInd_comp ht
  have hm0 := (isOutcomeRegression_meas hm₀ false).comp (hx.prodMk hz)
  have hm1 := (isOutcomeRegression_meas hm₀ true).comp (hx.prodMk hz)
  have he0 := (isSamplePropensity_meas he₀).comp (hx.prodMk hz)
  have hπ0 := (isSampleAreaProb_meas hπA₀ j).comp (hx.prodMk hz)
  have hπS_m := (isSamplingProb_meas hπS j).comp hx
  simp only [drScore_def]
  exact (((hbool_s.div hπS_m).mul (hπ0.div measurable_const)).mul
    ((((((hbool_t.mul (hy.sub hm1)).div he0).sub
      (((measurable_const.sub hbool_t).mul (hy.sub hm0)).div
        (measurable_const.sub he0))).add hm1).sub hm0))).add
    (((hbool_s.div hπS_m).mul ((harea_a.sub hπ0).div measurable_const)).mul (hm1.sub hm0))

omit [IsProbabilityMeasure P] in
/-- Joint measurability of `drScore` in working-model nuisance parameter `θ` and unit tuple `w`. -/
theorem measurable_drScore_theta_w [MeasurableSingletonClass 𝒜]
    {Θ : Type*} [MeasurableSpace Θ]
    {mEval : Θ → Bool → 𝒳 → 𝒵 → ℝ} {eEval : Θ → 𝒳 → 𝒵 → ℝ}
    {πAEval : Θ → 𝒜 → 𝒳 → 𝒵 → ℝ}
    {pArea : 𝒜 → ℝ} (hπS : IsSamplingProb P (X 0) (A 0) (S 0) πS) (j : 𝒜)
    (hmEval : ∀ b, Measurable (fun p : Θ × 𝒳 × 𝒵 ↦ mEval p.1 b p.2.1 p.2.2))
    (heEval : Measurable (fun p : Θ × 𝒳 × 𝒵 ↦ eEval p.1 p.2.1 p.2.2))
    (hπAEval : Measurable (fun p : Θ × 𝒳 × 𝒵 ↦ πAEval p.1 j p.2.1 p.2.2)) :
    Measurable (fun p : Θ × (ℝ × ℝ) × (𝒳 × 𝒵) × (Bool × 𝒜 × Bool) ↦
      drScore πS pArea (mEval p.1) (eEval p.1) (πAEval p.1) j
        (if p.2.2.2.1 then p.2.1.2 else p.2.1.1)
        p.2.2.1.1 p.2.2.1.2 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2) := by
  let 𝒲_t := (ℝ × ℝ) × (𝒳 × 𝒵) × (Bool × 𝒜 × Bool)
  have hy0 : Measurable (fun p : Θ × 𝒲_t ↦ p.2.1.1) :=
    measurable_fst.comp (measurable_fst.comp measurable_snd)
  have hy1 : Measurable (fun p : Θ × 𝒲_t ↦ p.2.1.2) :=
    measurable_snd.comp (measurable_fst.comp measurable_snd)
  have hx : Measurable (fun p : Θ × 𝒲_t ↦ p.2.2.1.1) :=
    measurable_fst.comp (measurable_fst.comp (measurable_snd.comp measurable_snd))
  have hz : Measurable (fun p : Θ × 𝒲_t ↦ p.2.2.1.2) :=
    measurable_snd.comp (measurable_fst.comp (measurable_snd.comp measurable_snd))
  have ht : Measurable (fun p : Θ × 𝒲_t ↦ p.2.2.2.1) :=
    measurable_fst.comp (measurable_snd.comp (measurable_snd.comp measurable_snd))
  have ha : Measurable (fun p : Θ × 𝒲_t ↦ p.2.2.2.2.1) :=
    measurable_fst.comp
      (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp measurable_snd)))
  have hs : Measurable (fun p : Θ × 𝒲_t ↦ p.2.2.2.2.2) :=
    measurable_snd.comp
      (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp measurable_snd)))
  have hy : Measurable (fun p : Θ × 𝒲_t ↦ if p.2.2.2.1 then p.2.1.2 else p.2.1.1) :=
    Measurable.ite (ht (measurableSet_singleton true)) hy1 hy0
  have hbool_s := measurable_boolInd_comp hs
  have harea_a := measurable_areaInd_comp ha j
  have hbool_t := measurable_boolInd_comp ht
  have hm0 := (hmEval false).comp (measurable_fst.prodMk (hx.prodMk hz))
  have hm1 := (hmEval true).comp (measurable_fst.prodMk (hx.prodMk hz))
  have he1 := heEval.comp (measurable_fst.prodMk (hx.prodMk hz))
  have hπ1 := hπAEval.comp (measurable_fst.prodMk (hx.prodMk hz))
  have hπS_m := (isSamplingProb_meas hπS j).comp hx
  simp only [drScore_def]
  exact (((hbool_s.div hπS_m).mul (hπ1.div measurable_const)).mul
    ((((((hbool_t.mul (hy.sub hm1)).div he1).sub
      (((measurable_const.sub hbool_t).mul (hy.sub hm0)).div
        (measurable_const.sub he1))).add hm1).sub hm0))).add
    (((hbool_s.div hπS_m).mul ((harea_a.sub hπ1).div measurable_const)).mul (hm1.sub hm0))

omit [IsProbabilityMeasure P] in
/-- Measurability of `drWeight₁` as a function of the single-unit tuple `w`. -/
theorem measurable_drWeight₁_w {pArea : 𝒜 → ℝ} (hπS : IsSamplingProb P (X 0) (A 0) (S 0) πS)
    (hπA₀ : IsSampleAreaProb P (X 0) (Z 0) (A 0) (S 0) πA₀) (j : 𝒜) :
    Measurable (fun w : (ℝ × ℝ) × (𝒳 × 𝒵) × (Bool × 𝒜 × Bool) ↦
      drWeight₁ πS pArea πA₀ j w.2.1.1 w.2.1.2 w.2.2.2.2) := by
  let 𝒲_t := (ℝ × ℝ) × (𝒳 × 𝒵) × (Bool × 𝒜 × Bool)
  have hx : Measurable (fun w : 𝒲_t ↦ w.2.1.1) :=
    measurable_fst.comp (measurable_fst.comp measurable_snd)
  have hz : Measurable (fun w : 𝒲_t ↦ w.2.1.2) :=
    measurable_snd.comp (measurable_fst.comp measurable_snd)
  have hs : Measurable (fun w : 𝒲_t ↦ w.2.2.2.2) :=
    measurable_snd.comp (measurable_snd.comp (measurable_snd.comp measurable_snd))
  have hbool_s := measurable_boolInd_comp hs
  have hπ0 := (isSampleAreaProb_meas hπA₀ j).comp (hx.prodMk hz)
  have hπS_m := (isSamplingProb_meas hπS j).comp hx
  simp only [drWeight₁_def]
  exact (hbool_s.div measurable_const).mul (hπ0.div hπS_m)

omit [IsProbabilityMeasure P] in
/-- Joint measurability of `drWeight₁` in working-model nuisance parameter `θ` and unit
tuple `w`. -/
theorem measurable_drWeight₁_theta_w {Θ : Type*} [MeasurableSpace Θ]
    {πAEval : Θ → 𝒜 → 𝒳 → 𝒵 → ℝ} {pArea : 𝒜 → ℝ}
    (hπS : IsSamplingProb P (X 0) (A 0) (S 0) πS) (j : 𝒜)
    (hπAEval : Measurable (fun p : Θ × 𝒳 × 𝒵 ↦ πAEval p.1 j p.2.1 p.2.2)) :
    Measurable (fun p : Θ × (ℝ × ℝ) × (𝒳 × 𝒵) × (Bool × 𝒜 × Bool) ↦
      drWeight₁ πS pArea (πAEval p.1) j p.2.2.1.1 p.2.2.1.2 p.2.2.2.2.2) := by
  let 𝒲_t := (ℝ × ℝ) × (𝒳 × 𝒵) × (Bool × 𝒜 × Bool)
  have hx : Measurable (fun p : Θ × 𝒲_t ↦ p.2.2.1.1) :=
    measurable_fst.comp (measurable_fst.comp (measurable_snd.comp measurable_snd))
  have hz : Measurable (fun p : Θ × 𝒲_t ↦ p.2.2.1.2) :=
    measurable_snd.comp (measurable_fst.comp (measurable_snd.comp measurable_snd))
  have hs : Measurable (fun p : Θ × 𝒲_t ↦ p.2.2.2.2.2) :=
    measurable_snd.comp
      (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp measurable_snd)))
  have hbool_s := measurable_boolInd_comp hs
  have hπ1 := hπAEval.comp (measurable_fst.prodMk (hx.prodMk hz))
  have hπS_m := (isSamplingProb_meas hπS j).comp hx
  simp only [drWeight₁_def]
  exact (hbool_s.div measurable_const).mul (hπ1.div hπS_m)

omit [IsProbabilityMeasure P] in
/-- Measurability of the cross-fitted unit score `drScore` under the working-model factorization
of `θHat`. -/
theorem measurable_cf_drScore [MeasurableSingletonClass 𝒜]
    {Θ : Type*} [MeasurableSpace Θ]
    {θHat : ℕ → Fin K → Ω → Θ}
    {mEval : Θ → Bool → 𝒳 → 𝒵 → ℝ} {eEval : Θ → 𝒳 → 𝒵 → ℝ}
    {πAEval : Θ → 𝒜 → 𝒳 → 𝒵 → ℝ}
    (hX : ∀ m, Measurable (X m)) (hZ : ∀ m, Measurable (Z m))
    (hA : ∀ m, Measurable (A m)) (hT : ∀ m, Measurable (T m)) (hS : ∀ m, Measurable (S m))
    (hY_meas : ∀ m t, Measurable (Y m t))
    (hπS : IsSamplingProb P (X 0) (A 0) (S 0) πS) (j : 𝒜)
    (hθ_meas : ∀ n k, Measurable (θHat n k))
    (hmEval : ∀ b, Measurable (fun p : Θ × 𝒳 × 𝒵 ↦ mEval p.1 b p.2.1 p.2.2))
    (heEval : Measurable (fun p : Θ × 𝒳 × 𝒵 ↦ eEval p.1 p.2.1 p.2.2))
    (hπAEval : Measurable (fun p : Θ × 𝒳 × 𝒵 ↦ πAEval p.1 j p.2.1 p.2.2))
    (hm_eq : ∀ n k ω, mHat n k ω = mEval (θHat n k ω))
    (he_eq : ∀ n k ω, eHat n k ω = eEval (θHat n k ω))
    (hπA_eq : ∀ n k ω, πAHat n k ω = πAEval (θHat n k ω)) (n : ℕ) (i : Fin n) :
    Measurable (fun ω ↦ drScore πS (areaProb P (A 0))
      (crossFittedOutcomeReg (fold n) (mHat n · ω) i)
      (crossFittedPropensity (fold n) (eHat n · ω) i)
      (crossFittedAreaProb (fold n) (πAHat n · ω) i) j
      (realizedOutcome (T i.1) (Y i.1) ω)
      (X i.1 ω) (Z i.1 ω) (T i.1 ω) (A i.1 ω) (S i.1 ω)) := by
  simp only [hm_eq, he_eq, hπA_eq]
  have hxz := (hX i.1).prodMk (hZ i.1)
  have hm0 := (hmEval false).comp ((hθ_meas n (fold n i)).prodMk hxz)
  have hm1 := (hmEval true).comp ((hθ_meas n (fold n i)).prodMk hxz)
  have he1 := heEval.comp ((hθ_meas n (fold n i)).prodMk hxz)
  have hπ1 := hπAEval.comp ((hθ_meas n (fold n i)).prodMk hxz)
  have hπS_m := (isSamplingProb_meas hπS j).comp (hX i.1)
  have hbool_s := measurable_boolInd_comp (hS i.1)
  have harea_a := measurable_areaInd_comp (hA i.1) j
  have hbool_t := measurable_boolInd_comp (hT i.1)
  have hy_m : Measurable (fun ω ↦ realizedOutcome (T i.1) (Y i.1) ω) := by
    have : realizedOutcome (T i.1) (Y i.1) = fun ω ↦
        boolInd (T i.1 ω) * Y i.1 true ω + (1 - boolInd (T i.1 ω)) * Y i.1 false ω := by
      ext ω; cases h : T i.1 ω <;> simp [realizedOutcome_apply, h]
    change Measurable (realizedOutcome (T i.1) (Y i.1))
    rw [this]; exact (hbool_t.mul (hY_meas i.1 true)).add
      ((measurable_const.sub hbool_t).mul (hY_meas i.1 false))
  simp only [drScore_def, crossFittedOutcomeReg_apply, crossFittedPropensity_apply,
    crossFittedAreaProb_apply]
  exact (((hbool_s.div hπS_m).mul (hπ1.div measurable_const)).mul
    ((((((hbool_t.mul (hy_m.sub hm1)).div he1).sub
      (((measurable_const.sub hbool_t).mul (hy_m.sub hm0)).div
        (measurable_const.sub he1))).add hm1).sub hm0))).add
    (((hbool_s.div hπS_m).mul ((harea_a.sub hπ1).div measurable_const)).mul (hm1.sub hm0))

omit [IsProbabilityMeasure P] in
/-- Measurability of the cross-fitted Hájek weight `drWeight₁` under `θHat`. -/
theorem measurable_cf_drWeight₁
    {Θ : Type*} [MeasurableSpace Θ] {θHat : ℕ → Fin K → Ω → Θ}
    {πAEval : Θ → 𝒜 → 𝒳 → 𝒵 → ℝ}
    (hX : ∀ m, Measurable (X m)) (hZ : ∀ m, Measurable (Z m)) (hS : ∀ m, Measurable (S m))
    (hπS : IsSamplingProb P (X 0) (A 0) (S 0) πS) (j : 𝒜)
    (hθ_meas : ∀ n k, Measurable (θHat n k))
    (hπAEval : Measurable (fun p : Θ × 𝒳 × 𝒵 ↦ πAEval p.1 j p.2.1 p.2.2))
    (hπA_eq : ∀ n k ω, πAHat n k ω = πAEval (θHat n k ω)) (n : ℕ) (i : Fin n) :
    Measurable (fun ω ↦ drWeight₁ πS (areaProb P (A 0))
      (crossFittedAreaProb (fold n) (πAHat n · ω) i) j (X i.1 ω) (Z i.1 ω) (S i.1 ω)) := by
  simp only [hπA_eq]
  have hxz := (hX i.1).prodMk (hZ i.1)
  have hπ1 := hπAEval.comp ((hθ_meas n (fold n i)).prodMk hxz)
  have hπS_m := (isSamplingProb_meas hπS j).comp (hX i.1)
  have hbool_s := measurable_boolInd_comp (hS i.1)
  simp only [drWeight₁_def, crossFittedAreaProb_apply]
  exact (hbool_s.div measurable_const).mul (hπ1.div hπS_m)

omit [IsProbabilityMeasure P] in
/-- Measurability of the cross-fitted Horvitz–Thompson estimator `htAreaATE`. -/
theorem measurable_cf_htAreaATE [MeasurableSingletonClass 𝒜]
    {Θ : Type*} [MeasurableSpace Θ] {θHat : ℕ → Fin K → Ω → Θ}
    {mEval : Θ → Bool → 𝒳 → 𝒵 → ℝ} {eEval : Θ → 𝒳 → 𝒵 → ℝ}
    {πAEval : Θ → 𝒜 → 𝒳 → 𝒵 → ℝ}
    (hX : ∀ m, Measurable (X m)) (hZ : ∀ m, Measurable (Z m))
    (hA : ∀ m, Measurable (A m)) (hT : ∀ m, Measurable (T m)) (hS : ∀ m, Measurable (S m))
    (hY_meas : ∀ m t, Measurable (Y m t))
    (hπS : IsSamplingProb P (X 0) (A 0) (S 0) πS) (j : 𝒜)
    (hθ_meas : ∀ n k, Measurable (θHat n k))
    (hmEval : ∀ b, Measurable (fun p : Θ × 𝒳 × 𝒵 ↦ mEval p.1 b p.2.1 p.2.2))
    (heEval : Measurable (fun p : Θ × 𝒳 × 𝒵 ↦ eEval p.1 p.2.1 p.2.2))
    (hπAEval : Measurable (fun p : Θ × 𝒳 × 𝒵 ↦ πAEval p.1 j p.2.1 p.2.2))
    (hm_eq : ∀ n k ω, mHat n k ω = mEval (θHat n k ω))
    (he_eq : ∀ n k ω, eHat n k ω = eEval (θHat n k ω))
    (hπA_eq : ∀ n k ω, πAHat n k ω = πAEval (θHat n k ω)) (n : ℕ) :
    Measurable (fun ω ↦ htAreaATE πS (areaProb P (A 0))
      (crossFittedOutcomeReg (fold n) (mHat n · ω))
      (crossFittedPropensity (fold n) (eHat n · ω))
      (crossFittedAreaProb (fold n) (πAHat n · ω)) j
      (fun i : Fin n ↦ realizedOutcome (T i.1) (Y i.1) ω)
      (fun i : Fin n ↦ X i.1 ω) (fun i : Fin n ↦ Z i.1 ω)
      (fun i : Fin n ↦ T i.1 ω) (fun i : Fin n ↦ A i.1 ω) (fun i : Fin n ↦ S i.1 ω)) := by
  simp only [htAreaATE_def]
  exact measurable_const.mul (Finset.measurable_sum Finset.univ fun i _ ↦
    measurable_cf_drScore hX hZ hA hT hS hY_meas hπS j hθ_meas hmEval heEval hπAEval
      hm_eq he_eq hπA_eq n i)

omit [IsProbabilityMeasure P] in
/-- Measurability of the cross-fitted orthogonalized Hájek estimator `orthoHajekAreaATE`. -/
theorem measurable_cf_orthoHajekAreaATE [MeasurableSingletonClass 𝒜]
    {Θ : Type*} [MeasurableSpace Θ] {θHat : ℕ → Fin K → Ω → Θ}
    {mEval : Θ → Bool → 𝒳 → 𝒵 → ℝ} {eEval : Θ → 𝒳 → 𝒵 → ℝ}
    {πAEval : Θ → 𝒜 → 𝒳 → 𝒵 → ℝ}
    (hX : ∀ m, Measurable (X m)) (hZ : ∀ m, Measurable (Z m))
    (hA : ∀ m, Measurable (A m)) (hT : ∀ m, Measurable (T m)) (hS : ∀ m, Measurable (S m))
    (hY_meas : ∀ m t, Measurable (Y m t))
    (hπS : IsSamplingProb P (X 0) (A 0) (S 0) πS) (j : 𝒜)
    (hθ_meas : ∀ n k, Measurable (θHat n k))
    (hmEval : ∀ b, Measurable (fun p : Θ × 𝒳 × 𝒵 ↦ mEval p.1 b p.2.1 p.2.2))
    (heEval : Measurable (fun p : Θ × 𝒳 × 𝒵 ↦ eEval p.1 p.2.1 p.2.2))
    (hπAEval : Measurable (fun p : Θ × 𝒳 × 𝒵 ↦ πAEval p.1 j p.2.1 p.2.2))
    (hm_eq : ∀ n k ω, mHat n k ω = mEval (θHat n k ω))
    (he_eq : ∀ n k ω, eHat n k ω = eEval (θHat n k ω))
    (hπA_eq : ∀ n k ω, πAHat n k ω = πAEval (θHat n k ω)) (n : ℕ) :
    Measurable (fun ω ↦ orthoHajekAreaATE πS (areaProb P (A 0))
      (crossFittedOutcomeReg (fold n) (mHat n · ω))
      (crossFittedPropensity (fold n) (eHat n · ω))
      (crossFittedAreaProb (fold n) (πAHat n · ω)) j
      (fun i : Fin n ↦ realizedOutcome (T i.1) (Y i.1) ω)
      (fun i : Fin n ↦ X i.1 ω) (fun i : Fin n ↦ Z i.1 ω)
      (fun i : Fin n ↦ T i.1 ω) (fun i : Fin n ↦ A i.1 ω) (fun i : Fin n ↦ S i.1 ω)) := by
  simp only [orthoHajekAreaATE_eq]
  refine Measurable.div
    (Finset.measurable_sum Finset.univ fun i _ ↦
      measurable_cf_drScore hX hZ hA hT hS hY_meas hπS j hθ_meas hmEval heEval hπAEval
        hm_eq he_eq hπA_eq n i)
    (Finset.measurable_sum Finset.univ fun i _ ↦ ?_)
  have hπS_m := (isSamplingProb_meas hπS j).comp (hX i.1)
  have hbool_s := measurable_boolInd_comp (hS i.1)
  have harea_a := measurable_areaInd_comp (hA i.1) j
  exact (hbool_s.mul harea_a).div (hπS_m.mul measurable_const)

omit [IsProbabilityMeasure P] in
/-- Measurability of the cross-fitted standard Hájek estimator `hajekAreaATE`. -/
theorem measurable_cf_hajekAreaATE [MeasurableSingletonClass 𝒜]
    {Θ : Type*} [MeasurableSpace Θ] {θHat : ℕ → Fin K → Ω → Θ}
    {mEval : Θ → Bool → 𝒳 → 𝒵 → ℝ} {eEval : Θ → 𝒳 → 𝒵 → ℝ}
    {πAEval : Θ → 𝒜 → 𝒳 → 𝒵 → ℝ}
    (hX : ∀ m, Measurable (X m)) (hZ : ∀ m, Measurable (Z m))
    (hA : ∀ m, Measurable (A m)) (hT : ∀ m, Measurable (T m)) (hS : ∀ m, Measurable (S m))
    (hY_meas : ∀ m t, Measurable (Y m t))
    (hπS : IsSamplingProb P (X 0) (A 0) (S 0) πS) (j : 𝒜)
    (hθ_meas : ∀ n k, Measurable (θHat n k))
    (hmEval : ∀ b, Measurable (fun p : Θ × 𝒳 × 𝒵 ↦ mEval p.1 b p.2.1 p.2.2))
    (heEval : Measurable (fun p : Θ × 𝒳 × 𝒵 ↦ eEval p.1 p.2.1 p.2.2))
    (hπAEval : Measurable (fun p : Θ × 𝒳 × 𝒵 ↦ πAEval p.1 j p.2.1 p.2.2))
    (hm_eq : ∀ n k ω, mHat n k ω = mEval (θHat n k ω))
    (he_eq : ∀ n k ω, eHat n k ω = eEval (θHat n k ω))
    (hπA_eq : ∀ n k ω, πAHat n k ω = πAEval (θHat n k ω)) (n : ℕ) :
    Measurable (fun ω ↦ hajekAreaATE πS (areaProb P (A 0))
      (crossFittedOutcomeReg (fold n) (mHat n · ω))
      (crossFittedPropensity (fold n) (eHat n · ω))
      (crossFittedAreaProb (fold n) (πAHat n · ω)) j
      (fun i : Fin n ↦ realizedOutcome (T i.1) (Y i.1) ω)
      (fun i : Fin n ↦ X i.1 ω) (fun i : Fin n ↦ Z i.1 ω)
      (fun i : Fin n ↦ T i.1 ω) (fun i : Fin n ↦ A i.1 ω) (fun i : Fin n ↦ S i.1 ω)) := by
  simp only [hajekAreaATE_def]
  exact Measurable.div
    (Finset.measurable_sum Finset.univ fun i _ ↦
      measurable_cf_drScore hX hZ hA hT hS hY_meas hπS j hθ_meas hmEval heEval hπAEval
        hm_eq he_eq hπA_eq n i)
    (Finset.measurable_sum Finset.univ fun i _ ↦
      measurable_cf_drWeight₁ hX hZ hS hπS j hθ_meas hπAEval hπA_eq n i)

/-- Square-integrability of the oracle score `drScore` at unit `0` under `(SA1)`. -/
theorem memLp_drScore_zero [StandardBorelSpace Ω] [MeasurableSingletonClass 𝒜]
    (hX₀ : Measurable (X 0)) (hZ₀ : Measurable (Z 0))
    (hA₀ : Measurable (A 0)) (hT₀ : Measurable (T 0)) (hS₀ : Measurable (S 0))
    (hY₀_meas : Measurable (Y 0 false)) (hY₁_meas : Measurable (Y 0 true))
    (hπS : IsSamplingProb P (X 0) (A 0) (S 0) πS)
    (hπA₀ : IsSampleAreaProb P (X 0) (Z 0) (A 0) (S 0) πA₀)
    (he₀ : IsSamplePropensity P (X 0) (Z 0) (T 0) (S 0) e₀)
    (hm₀ : IsOutcomeRegression P (X 0) (Z 0) (T 0) (S 0) (realizedOutcome (T 0) (Y 0)) m₀)
    (hA2 : IsSampleUnconfounded P (X 0) (Z 0) (T 0) (S 0) (Y 0) hX₀ hZ₀)
    (hov : HasAreaCausalOverlap πS πA₀ e₀) (j : 𝒜) (hSA1 : HasSecondMoments P (T 0) (Y 0)) :
    MemLp (fun ω ↦ drScore πS (areaProb P (A 0)) m₀ e₀ πA₀ j
      (realizedOutcome (T 0) (Y 0) ω) (X 0 ω) (Z 0 ω) (T 0 ω) (A 0 ω) (S 0 ω)) 2 P :=
  have hY_2Q : ∀ t, MemLp (Y 0 t) 2 (sampledMeasure P (S 0)) := fun t ↦
    memLp_two_potential_sampled_of_realized hX₀ hZ₀ hA₀ hT₀ hS₀ hY₀_meas hY₁_meas hSA1
      hπS he₀ hA2 hov t
  memLp_two_drScore_of_sampled hX₀ hZ₀ hA₀ hT₀ hS₀ hY₀_meas hY₁_meas (hY_2Q false) (hY_2Q true)
    hπS hπA₀ he₀ hm₀ hA2 hov j

/-- Unbiasedness of the oracle score `drScore` at unit `0` under `(A1)`–`(A4)`. -/
theorem integral_drScore_zero_eq_areaATE [StandardBorelSpace Ω] [MeasurableSingletonClass 𝒜]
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
    (hA4 : IsAreaIgnorable P (X 0) (Z 0) (A 0) (T 0) (S 0) (Y 0) hX₀ hZ₀)
    (j : 𝒜) (hSA1 : HasSecondMoments P (T 0) (Y 0)) :
    ∫ ω, drScore πS (areaProb P (A 0)) m₀ e₀ πA₀ j
      (realizedOutcome (T 0) (Y 0) ω) (X 0 ω) (Z 0 ω) (T 0 ω) (A 0 ω) (S 0 ω) ∂P =
      areaATE P (A 0) (Y 0) j := by
  obtain ⟨ε, hε, _, hπA₀_Ioo, he₀_Ioo⟩ := hasAreaCausalOverlap_iff.mp hov
  have hS0 := sampling_measure_ne_zero_of_overlap hX₀ hA₀ hS₀ hπS hov
  have : IsProbabilityMeasure (sampledMeasure P (S 0)) := isProbabilityMeasure_sampledMeasure hS0
  have hY_2 : ∀ t, MemLp (Y 0 t) 2 P := fun t ↦
    memLp_two_potential_of_realized hX₀ hZ₀ hA₀ hT₀ hS₀ hY₀_meas hY₁_meas hSA1
      hπS he₀ hA1 hA2 hov t
  exact (drScore_expectation_eq_of_outcome hX₀ hZ₀ hA₀ hT₀ hS₀ hY₀_meas hY₁_meas
    ((hY_2 false).integrable one_le_two) ((hY_2 true).integrable one_le_two)
    hπS hπA₀ he₀ hm₀ hA1 hA2 hov hA4 j
    (isOutcomeRegression_meas hm₀) (isSamplePropensity_meas he₀) (isSampleAreaProb_meas hπA₀ j)
    hε (Eventually.of_forall fun ω ↦
      ⟨(he₀_Ioo (X 0 ω) (Z 0 ω)).1.le, (he₀_Ioo (X 0 ω) (Z 0 ω)).2.le⟩)
    (C := 1) (Eventually.of_forall fun ω ↦ abs_le.mpr
      ⟨by linarith [(hπA₀_Ioo j (X 0 ω) (Z 0 ω)).1, hε],
       by linarith [(hπA₀_Ioo j (X 0 ω) (Z 0 ω)).2, hε]⟩)
    (fun _ ↦ Eventually.of_forall fun _ ↦ rfl)).symm

/-- Uniform $L^2$ bound `E[(n^{-1/2} ∑ ψ_i)^2] ≤ E[ψ_0^2]` for centered i.i.d. scores. -/
theorem integral_inv_sqrt_sum_sq_le {ψ : ℕ → Ω → ℝ}
    {ψ_w : (ℝ × ℝ) × (𝒳 × 𝒵) × (Bool × 𝒜 × Bool) → ℝ}
    (hindep : iIndepFun (unitTuple Y X Z T A S) P)
    (hident : ∀ m, IdentDistrib (unitTuple Y X Z T A S m) (unitTuple Y X Z T A S 0) P P)
    (hψ_w_meas : Measurable ψ_w) (hψ_eq : ∀ m, ψ m = ψ_w ∘ unitTuple Y X Z T A S m)
    (hψ_2 : MemLp (ψ 0) 2 P) (hψ_mean : ∫ ω, ψ 0 ω ∂P = 0) (n : ℕ) :
    ∫ ω, ((√(n : ℝ))⁻¹ * ∑ i : Fin n, ψ i.1 ω) ^ 2 ∂P ≤ ∫ ω, ψ 0 ω ^ 2 ∂P := by
  by_cases hn : n = 0
  · subst hn
    rw [show (fun ω ↦ ((√((0 : ℕ) : ℝ))⁻¹ * ∑ i : Fin 0, ψ i.1 ω) ^ 2) = fun _ ↦ 0 from by
      ext; simp, integral_zero]
    exact integral_nonneg fun _ ↦ sq_nonneg _
  · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    have hψ_0 : ψ 0 = fun ω ↦ ψ_w (unitTuple Y X Z T A S 0 ω) := by rw [hψ_eq 0]; rfl
    have hvar := variance_fold_empProc_le_of_iid hindep 0 hident hψ_w_meas
      (hψ_0 ▸ hψ_2) (Finset.range n)
    have hψ_pt : ∀ m ω, ψ_w (unitTuple Y X Z T A S m ω) = ψ m ω := fun m ω ↦ by
      rw [hψ_eq m]; rfl
    simp_rw [hψ_pt, hψ_mean, sub_zero, ← Fin.sum_univ_eq_sum_range, Finset.card_range] at hvar
    have hrew : (fun ω ↦ ((√(n : ℝ))⁻¹ * ∑ i : Fin n, ψ i.1 ω) ^ 2) =
        fun ω ↦ (n : ℝ)⁻¹ * (∑ i : Fin n, ψ i.1 ω) ^ 2 := by
      ext ω; rw [mul_pow, inv_pow, Real.sq_sqrt hn_pos.le]
    rw [hrew, integral_const_mul]
    calc (n : ℝ)⁻¹ * ∫ ω, (∑ i : Fin n, ψ i.1 ω) ^ 2 ∂P
        ≤ (n : ℝ)⁻¹ * ((n : ℝ) * ∫ ω, ψ 0 ω ^ 2 ∂P) :=
          mul_le_mul_of_nonneg_left hvar (by positivity)
      _ = ∫ ω, ψ 0 ω ^ 2 ∂P := inv_mul_cancel_left₀ hn_pos.ne' _

omit [MeasurableSpace 𝒳] [MeasurableSpace 𝒵] [MeasurableSpace 𝒜] in
/-- Cross-fitted empirical process remainder converges to `0` in probability at `√n` scale under
`(SA3)` and vanishing fold-$L^2$ error. -/
theorem tendstoInMeasure_fold_empProc_sqrt_zero
    {Θ 𝒲 : Type*} [MeasurableSpace Θ] [MeasurableSpace 𝒲]
    {W : ℕ → Ω → 𝒲} (hW_meas : ∀ m, Measurable (W m))
    (hindep : iIndepFun W P) (hident : ∀ m, IdentDistrib (W m) (W 0) P P)
    {θHat : ℕ → Fin K → Ω → Θ} (hθ_meas : ∀ n k, Measurable (θHat n k))
    (hSA3 : ∀ n, IsCrossFittedIndep P (fold n) (θHat n) W)
    {Δ : Θ → 𝒲 → ℝ} (hΔ_meas : Measurable (Function.uncurry Δ))
    (hΔ_theta_2 : ∀ n k ω, MemLp (fun ω' ↦ Δ (θHat n k ω) (W 0 ω')) 2 P)
    (hΔ_joint_2 : ∀ n k (i : {i : Fin n // fold n i = k}),
      MemLp (fun ω ↦ Δ (θHat n k ω) (W i.1.1 ω)) 2 P)
    (hΔ_lim : ∀ k, Tendsto (fun n ↦ ∫ ω, (∫ ω', Δ (θHat n k ω) (W 0 ω') ^ 2 ∂P) ∂P)
      atTop (𝓝 0)) :
    TendstoInMeasure P (fun (n : ℕ) ω ↦ (√(n : ℝ)) * ((n : ℝ)⁻¹ * ∑ i : Fin n,
      (Δ (θHat n (fold n i) ω) (W i.1 ω) - ∫ ω', Δ (θHat n (fold n i) ω) (W 0 ω') ∂P)))
      atTop 0 := by
  have hμ_meas : ∀ n k, Measurable (fun ω ↦ ∫ ω', Δ (θHat n k ω) (W 0 ω') ∂P) := fun n k ↦
    (hΔ_meas.comp (((hθ_meas n k).comp measurable_fst).prodMk
      ((hW_meas 0).comp measurable_snd))).stronglyMeasurable.integral_prod_right'.measurable
  have hfold_tm : ∀ k : Fin K, TendstoInMeasure P (fun (n : ℕ) ω ↦ (√(n : ℝ)) * ((n : ℝ)⁻¹ *
      ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ fold n i = k),
        (Δ (θHat n k ω) (W i.1 ω) - ∫ ω', Δ (θHat n k ω) (W 0 ω') ∂P))) atTop 0 := by
    intro k
    let Tk : ℕ → Ω → ℝ := fun n ω ↦ (√(n : ℝ)) * ((n : ℝ)⁻¹ *
      ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ fold n i = k),
        (Δ (θHat n k ω) (W i.1 ω) - ∫ ω', Δ (θHat n k ω) (W 0 ω') ∂P))
    have hTk_meas : ∀ n, Measurable (Tk n) := fun n ↦
      measurable_const.mul (measurable_const.mul
        (Finset.measurable_sum _ fun i _ ↦ (hΔ_meas.comp ((hθ_meas n k).prodMk (hW_meas i.1))).sub
          (hμ_meas n k)))
    have hTk_int2 : ∀ n, Integrable (fun ω ↦ Tk n ω ^ 2) P := fun n ↦ by
      let Ik := Finset.univ.filter (fun i : Fin n ↦ fold n i = k)
      have hsum_2 : MemLp (fun ω ↦ ∑ i ∈ Ik,
          (Δ (θHat n k ω) (W i.1 ω) - ∫ ω', Δ (θHat n k ω) (W 0 ω') ∂P)) 2 P := by
        refine memLp_finsetSum Ik fun i hi ↦ ?_
        let i' : {i : Fin n // fold n i = k} := ⟨i, (Finset.mem_filter.mp hi).2⟩
        refine (hΔ_joint_2 n k i').sub ?_
        have hmap_i := map_prod_eq_of_indep_ident (hθ_meas n k) (hW_meas i.1)
          ((hSA3 n k).comp measurable_id (measurable_pi_apply i')) (hident i.1)
        have hG_int : Integrable (fun p : Θ × 𝒲 ↦ (Δ p.1 p.2) ^ 2)
            ((P.map (θHat n k)).prod (P.map (W 0))) := by
          rw [← hmap_i]
          exact (integrable_map_measure (hΔ_meas.pow_const 2).aestronglyMeasurable
            ((hθ_meas n k).prodMk (hW_meas i.1)).aemeasurable).mpr
            (hΔ_joint_2 n k i').integrable_sq
        have hμ_le : ∀ ω, (∫ ω', Δ (θHat n k ω) (W 0 ω') ∂P) ^ 2 ≤
            ∫ w, (Δ (θHat n k ω) w) ^ 2 ∂(P.map (W 0)) := fun ω ↦ by
          have h0 : MemLp (Δ (θHat n k ω)) 2 (P.map (W 0)) :=
            (memLp_map_measure_iff (hΔ_meas.comp
              (measurable_const.prodMk measurable_id)).aestronglyMeasurable
              (hW_meas 0).aemeasurable).mpr (hΔ_theta_2 n k ω)
          have hv := variance_nonneg (Δ (θHat n k ω)) (P.map (W 0))
          rw [variance_eq_sub h0] at hv
          have hinter : ∫ w, Δ (θHat n k ω) w ∂(P.map (W 0)) =
              ∫ ω', Δ (θHat n k ω) (W 0 ω') ∂P :=
            integral_map (hW_meas 0).aemeasurable
              (hΔ_meas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
          rw [hinter] at hv; simp only [Pi.pow_apply] at hv; linarith
        refine (memLp_two_iff_integrable_sq (hμ_meas n k).aestronglyMeasurable).mpr ?_
        have hint_dom : Integrable (fun ω ↦ ∫ w, (Δ (θHat n k ω) w) ^ 2 ∂(P.map (W 0))) P := by
          have hm_int : Measurable (fun θ ↦ ∫ w, (Δ θ w) ^ 2 ∂(P.map (W 0))) :=
            (hΔ_meas.pow_const 2).stronglyMeasurable.integral_prod_right'.measurable
          exact (integrable_map_measure hm_int.aestronglyMeasurable
            (hθ_meas n k).aemeasurable).mp hG_int.integral_prod_left
        exact hint_dom.mono' ((hμ_meas n k).pow_const 2).aestronglyMeasurable
          (Eventually.of_forall fun ω ↦ by
            rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hμ_le ω)
      exact ((hsum_2.const_mul (n : ℝ)⁻¹).const_mul (√(n : ℝ))).integrable_sq
    refine tendstoInMeasure_of_tendsto_integral_sq hTk_meas hTk_int2 ?_
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hΔ_lim k)
      (fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) fun n ↦ ?_
    let Ik := Finset.univ.filter (fun i : Fin n ↦ fold n i = k)
    by_cases hIk : Ik = ∅
    · simp only [Ik, hIk, Finset.sum_empty, mul_zero, zero_pow two_ne_zero, integral_zero]
      exact integral_nonneg fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
    · have hcard_pos : (0 : ℝ) < Ik.card :=
        Nat.cast_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hIk).card_pos
      have hcard_le : (Ik.card : ℝ) ≤ (n : ℝ) := by
        exact_mod_cast (Finset.card_le_univ Ik).trans_eq (Fintype.card_fin n)
      have hn_pos : (0 : ℝ) < (n : ℝ) := hcard_pos.trans_le hcard_le
      have hrew : (fun ω ↦ Tk n ω ^ 2) = fun ω ↦ ((n : ℝ)⁻¹ * (Ik.card : ℝ) ^ 2) *
          (((Ik.card : ℝ)⁻¹ * ∑ i ∈ Ik,
            (Δ (θHat n k ω) (W i.1 ω) - ∫ ω', Δ (θHat n k ω) (W 0 ω') ∂P)) ^ 2) := by
        ext ω; dsimp [Tk, Ik]
        have hsq_n : √(n : ℝ) ^ 2 = (n : ℝ) := Real.sq_sqrt hn_pos.le
        calc (√(n : ℝ) * ((n : ℝ)⁻¹ * ∑ i ∈ Ik,
              (Δ (θHat n k ω) (W i.1 ω) - ∫ ω', Δ (θHat n k ω) (W 0 ω') ∂P))) ^ 2
            = (√(n : ℝ) ^ 2 * ((n : ℝ)⁻¹) ^ 2 * (Ik.card : ℝ) ^ 2) *
                (((Ik.card : ℝ)⁻¹ * ∑ i ∈ Ik,
                  (Δ (θHat n k ω) (W i.1 ω) - ∫ ω', Δ (θHat n k ω) (W 0 ω') ∂P)) ^ 2) := by
                field_simp [hcard_pos.ne']
          _ = ((n : ℝ)⁻¹ * (Ik.card : ℝ) ^ 2) *
                (((Ik.card : ℝ)⁻¹ * ∑ i ∈ Ik,
                  (Δ (θHat n k ω) (W i.1 ω) - ∫ ω', Δ (θHat n k ω) (W 0 ω') ∂P)) ^ 2) := by
                rw [hsq_n]; field_simp [hn_pos.ne']
      have hcond := cond_variance_fold_empProc_le hW_meas hindep hident (fold n) k (hθ_meas n k)
        (hSA3 n k) hΔ_meas (hΔ_joint_2 n k)
      have hmap_eq : ∫ θ, (∫ w, (Δ θ w) ^ 2 ∂(P.map (W 0))) ∂(P.map (θHat n k)) =
          ∫ ω, (∫ ω', Δ (θHat n k ω) (W 0 ω') ^ 2 ∂P) ∂P := by
        have hinner : ∀ θ, ∫ w, (Δ θ w) ^ 2 ∂(P.map (W 0)) = ∫ ω', Δ θ (W 0 ω') ^ 2 ∂P :=
          fun θ ↦ integral_map (hW_meas 0).aemeasurable
            ((hΔ_meas.comp (measurable_const.prodMk measurable_id)).pow_const
              2).aestronglyMeasurable
        simp_rw [hinner]
        exact integral_map (hθ_meas n k).aemeasurable
          ((hΔ_meas.comp (measurable_fst.prodMk ((hW_meas 0).comp measurable_snd))).pow_const
            2).stronglyMeasurable.integral_prod_right'.measurable.aestronglyMeasurable
      rw [hrew, integral_const_mul]
      calc ((n : ℝ)⁻¹ * (Ik.card : ℝ) ^ 2) *
            ∫ ω, (((Ik.card : ℝ)⁻¹ * ∑ i ∈ Ik,
              (Δ (θHat n k ω) (W i.1 ω) - ∫ ω', Δ (θHat n k ω) (W 0 ω') ∂P)) ^ 2) ∂P
          ≤ ((n : ℝ)⁻¹ * (Ik.card : ℝ) ^ 2) *
              ((Ik.card : ℝ)⁻¹ * ∫ ω, (∫ ω', Δ (θHat n k ω) (W 0 ω') ^ 2 ∂P) ∂P) :=
            mul_le_mul_of_nonneg_left (hcond.trans_eq (by rw [hmap_eq])) (by positivity)
        _ = ((Ik.card : ℝ) / (n : ℝ)) * ∫ ω, (∫ ω', Δ (θHat n k ω) (W 0 ω') ^ 2 ∂P) ∂P := by
            field_simp [hcard_pos.ne', hn_pos.ne']
        _ ≤ 1 * ∫ ω, (∫ ω', Δ (θHat n k ω) (W 0 ω') ^ 2 ∂P) ∂P :=
            mul_le_mul_of_nonneg_right ((div_le_one hn_pos).mpr hcard_le)
              (integral_nonneg fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
        _ = ∫ ω, (∫ ω', Δ (θHat n k ω) (W 0 ω') ^ 2 ∂P) ∂P := one_mul _
  have hsum := tendstoInMeasure_sum_fin Finset.univ fun k _ ↦ hfold_tm k
  have heq : (fun (n : ℕ) ω ↦ ∑ k : Fin K, (√(n : ℝ)) * ((n : ℝ)⁻¹ *
      ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ fold n i = k),
        (Δ (θHat n k ω) (W i.1 ω) - ∫ ω', Δ (θHat n k ω) (W 0 ω') ∂P))) =
      fun (n : ℕ) ω ↦ (√(n : ℝ)) * ((n : ℝ)⁻¹ * ∑ i : Fin n,
        (Δ (θHat n (fold n i) ω) (W i.1 ω) - ∫ ω', Δ (θHat n (fold n i) ω) (W 0 ω') ∂P)) := by
    ext n ω
    simp_rw [← Finset.mul_sum]; congr 1; congr 1
    trans ∑ k : Fin K, ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ fold n i = k),
        (Δ (θHat n (fold n i) ω) (W i.1 ω) - ∫ ω', Δ (θHat n (fold n i) ω) (W 0 ω') ∂P)
    · exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i hi ↦ by
        rw [(Finset.mem_filter.mp hi).2]
    · exact Finset.sum_fiberwise_of_maps_to (fun _ _ ↦ Finset.mem_univ _) _
  rwa [heq] at hsum

omit [MeasurableSpace 𝒳] [MeasurableSpace 𝒵] [MeasurableSpace 𝒜] in
/-- Cross-fitted sample second moment of nuisance estimation error converges to `0` in
probability. -/
theorem tendstoInMeasure_fold_sampleMean_sq_zero
    {Θ 𝒲 : Type*} [MeasurableSpace Θ] [MeasurableSpace 𝒲]
    {W : ℕ → Ω → 𝒲} (hW_meas : ∀ m, Measurable (W m))
    (hident : ∀ m, IdentDistrib (W m) (W 0) P P)
    {θHat : ℕ → Fin K → Ω → Θ} (hθ_meas : ∀ n k, Measurable (θHat n k))
    (hSA3 : ∀ n, IsCrossFittedIndep P (fold n) (θHat n) W)
    {Δ : Θ → 𝒲 → ℝ} (hΔ_meas : Measurable (Function.uncurry Δ))
    (hΔ_joint_2 : ∀ n (i : Fin n), MemLp (fun ω ↦ Δ (θHat n (fold n i) ω) (W i.1 ω)) 2 P)
    (hΔ_lim : ∀ k, Tendsto (fun n ↦ ∫ ω, (∫ ω', Δ (θHat n k ω) (W 0 ω') ^ 2 ∂P) ∂P)
      atTop (𝓝 0)) :
    TendstoInMeasure P (fun (n : ℕ) ω ↦ (n : ℝ)⁻¹ * ∑ i : Fin n,
      Δ (θHat n (fold n i) ω) (W i.1 ω) ^ 2) atTop 0 := by
  let V : ℕ → Ω → ℝ := fun n ω ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, Δ (θHat n (fold n i) ω) (W i.1 ω) ^ 2
  have hV_meas : ∀ n, Measurable (V n) := fun n ↦
    measurable_const.mul (Finset.measurable_sum Finset.univ fun i _ ↦
      (hΔ_meas.comp ((hθ_meas n (fold n i)).prodMk (hW_meas i.1))).pow_const 2)
  have hV_int : ∀ n, Integrable (V n) P := fun n ↦
    (integrable_finsetSum Finset.univ fun i _ ↦ (hΔ_joint_2 n i).integrable_sq).const_mul _
  refine tendstoInMeasure_of_tendsto_integral_nonneg hV_meas
    (fun n ω ↦ mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)) hV_int ?_
  have hbound : ∀ n, ∫ ω, V n ω ∂P ≤
      ∑ k : Fin K, ∫ ω, (∫ ω', Δ (θHat n k ω) (W 0 ω') ^ 2 ∂P) ∂P := by
    intro n; by_cases hn : n = 0
    · subst hn; simp only [V, Nat.cast_zero, inv_zero, zero_mul, integral_zero]
      exact Finset.sum_nonneg fun _ _ ↦
        integral_nonneg fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
    · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
      dsimp [V]
      rw [integral_const_mul,
        integral_finsetSum Finset.univ fun i _ ↦ (hΔ_joint_2 n i).integrable_sq]
      have hterm_eq : ∀ i : Fin n, ∫ ω, Δ (θHat n (fold n i) ω) (W i.1 ω) ^ 2 ∂P =
          ∫ ω, (∫ ω', Δ (θHat n (fold n i) ω) (W 0 ω') ^ 2 ∂P) ∂P := fun i ↦
        integral_sq_eq_nested_of_indep (hθ_meas n (fold n i)) (hW_meas i.1) (hW_meas 0)
          (by simpa only [Function.comp_def, id_eq] using
            (hSA3 n (fold n i)).comp measurable_id (measurable_pi_apply ⟨i, rfl⟩))
          (hident i.1) hΔ_meas (hΔ_joint_2 n i)
      simp_rw [hterm_eq]
      calc (n : ℝ)⁻¹ * ∑ i : Fin n, ∫ ω, (∫ ω', Δ (θHat n (fold n i) ω) (W 0 ω') ^ 2 ∂P) ∂P
          ≤ (n : ℝ)⁻¹ * ∑ _ : Fin n,
              ∑ k : Fin K, ∫ ω, (∫ ω', Δ (θHat n k ω) (W 0 ω') ^ 2 ∂P) ∂P :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦
              Finset.single_le_sum
                (f := fun k : Fin K ↦ ∫ ω, (∫ ω', Δ (θHat n k ω) (W 0 ω') ^ 2 ∂P) ∂P)
                (fun k _ ↦ integral_nonneg fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
                (Finset.mem_univ (fold n i))) (by positivity)
        _ = ∑ k : Fin K, ∫ ω, (∫ ω', Δ (θHat n k ω) (W 0 ω') ^ 2 ∂P) ∂P := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            field_simp [hn_pos.ne']
  have hsum_lim : Tendsto (fun n ↦ ∑ k : Fin K, ∫ ω, (∫ ω', Δ (θHat n k ω) (W 0 ω') ^ 2 ∂P) ∂P)
      atTop (𝓝 0) := by
    simpa using tendsto_finsetSum Finset.univ fun k _ ↦ hΔ_lim k
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum_lim
    (fun _ ↦ integral_nonneg fun _ ↦ mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦
      sq_nonneg _)) hbound

/-- CLT transfer: an asymptotically linear estimator with i.i.d. mean-zero `L²` score `ψ`
converges in distribution to the centered Gaussian law with variance `Var[ψ]`. -/
theorem tendstoInDistribution_clt_of_linear_repr
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    (hindep : iIndepFun (unitTuple Y X Z T A S) P)
    (hident : ∀ m, IdentDistrib (unitTuple Y X Z T A S m) (unitTuple Y X Z T A S 0) P P)
    {ψ : (ℝ × ℝ) × (𝒳 × 𝒵) × (Bool × 𝒜 × Bool) → ℝ} (hψ_meas : Measurable ψ)
    (hψ_2 : MemLp (fun ω ↦ ψ (unitTuple Y X Z T A S 0 ω)) 2 P)
    (hψ_mean : ∫ ω, ψ (unitTuple Y X Z T A S 0 ω) ∂P = 0)
    {V : ℕ → Ω → ℝ} (hV_meas : ∀ n, Measurable (V n)) {G : Ω' → ℝ}
    (hG : HasLaw G
      (gaussianReal 0 Var[fun ω ↦ ψ (unitTuple Y X Z T A S 0 ω); P].toNNReal) P')
    (hlin : TendstoInMeasure P (fun (n : ℕ) ω ↦ V n ω -
      (√(n : ℝ))⁻¹ * ∑ i : Fin n, ψ (unitTuple Y X Z T A S i.1 ω)) atTop 0) :
    TendstoInDistribution V atTop G (fun _ ↦ P) P' := by
  let ξ : ℕ → Ω → ℝ := fun m ω ↦ ψ (unitTuple Y X Z T A S m ω)
  have hclt := ProbabilityTheory.tendstoInDistribution_inv_sqrt_mul_sum_sub (X := ξ) hG hψ_2
    (hindep.comp (fun _ ↦ ψ) (fun _ ↦ hψ_meas))
    (fun m ↦ (hident m).comp hψ_meas)
  have hclt' : TendstoInDistribution
      (fun (n : ℕ) ω ↦ (√(n : ℝ))⁻¹ * ∑ i : Fin n, ψ (unitTuple Y X Z T A S i.1 ω))
      atTop G (fun _ ↦ P) P' := by
    have heq : (fun (n : ℕ) ω ↦ (√(n : ℝ))⁻¹ *
        (∑ k ∈ Finset.range n, ξ k ω - n * P[ξ 0])) =
        fun (n : ℕ) ω ↦ (√(n : ℝ))⁻¹ * ∑ i : Fin n, ψ (unitTuple Y X Z T A S i.1 ω) := by
      ext n ω; dsimp [ξ]; simp only [hψ_mean, mul_zero, sub_zero]; congr 1
      exact (Fin.sum_univ_eq_sum_range (fun k ↦ ψ (unitTuple Y X Z T A S k ω)) n).symm
    rwa [heq] at hclt
  exact tendstoInDistribution_of_tendstoInMeasure_sub hclt' hV_meas hlin

end CrossFitBounds

end

end Papers.arxiv_2605_03285
