module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Apratim Dey, "The Phase Transition in
   Online PCA Depends on $n/d\log(d)$, not $n/d$", arXiv:2607.23914 (v2),
   https://arxiv.org/abs/2607.23914. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_23914.Defs
public import Papers.arxiv_2607_23914.FiltrationAndProb
public import Papers.arxiv_2607_23914.ParametersAndODE
public import Papers.arxiv_2607_23914.ComponentIndependence
public import Papers.arxiv_2607_23914.SphereInitLimit
public import Papers.arxiv_2607_23914.MainRecursion
public import Papers.arxiv_2607_23914.SphericalRecursion
public import Papers.arxiv_2607_23914.MomentBounds
public import Papers.arxiv_2607_23914.SubcriticalAndMartingale
public import Papers.arxiv_2607_23914.GaussianLeadingSum
public import Papers.arxiv_2607_23914.ODETracking
public import Papers.arxiv_2607_23914.CriticalPhase
public import Mathlib.Basic.Sign.Defs
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Probability.Distributions.Gaussian.Real

import PaperLib.Probability.CentralLimitTheorem.PolyaSlutsky
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Measure.Portmanteau

/-!
# Critical Upper Boundary, Supercritical Phase, Spherical Oja Theorem, and Canonical Witness

Completion of the phase-transition characterization for ordinary and spherical Oja's algorithm in
Apratim Dey, *The Phase Transition in Online PCA Depends on $n/d\log(d)$, not $n/d$*
(`arXiv:2607.23914v2`):

* `upperCriticalIndex`, `lemma_critical_upper_boundary_signed`, `lemma_critical_upper_boundary`,
  `lemma_critical_upper_boundary_abs`, and spherical counterparts: signed Rademacher limit
  $\rho_{n_+} \stackrel{d}{\to} \rho_* \mathrm{sign}(G)$ and unrestricted probability convergence
  $|\rho_{n_+}| \stackrel{p}{\to} \rho_*$ for $n_+ = \lfloor \gamma_* d \log d + t_d d \rfloor$
  with $t_d \to \infty$ and $t_d / \log d \to 0$ (`lemma:critical_upper_boundary`).
* `thm_supercritical`, `spherical_supercritical`: supercritical saturation
  $|\rho_{n_d}| \stackrel{p}{\to} \rho_*$ whenever $n_d / (d \log d) \to \gamma > \gamma_*$
  (`thm:supercritical`).
* `thm_BAGJ`: unified three-regime phase-transition characterization for spherical Oja's algorithm
  (`thm:BAGJ`).
* `canonicalStreaming_phase_transition_witness`: concrete non-vacuity witness on
  `(StreamingSpace d, streamingMeasure 1 (canonicalSpike d))` across all $d \ge 2$.

## Source correspondence

* `sections/main_results.tex` (`thm:supercritical`), `sections/BAGJ.tex` (`thm:BAGJ`),
  `sections/proofs.tex` (`lemma:critical_upper_boundary`, proof of `thm:supercritical`,
  proof of `thm:BAGJ`).

## Formalization Notes

None in the results of this module.
-/

public section

open Filter MeasureTheory ProbabilityTheory TauCeti TauCeti.Probability
open scoped RealInnerProductSpace Topology NNReal ENNReal

namespace Papers.arxiv_2607_23914

universe u

/-! ### 1. Bounded $L^2$ Convergence Bridge Across Varying Probability Spaces -/

private lemma measurable_variant_overlap' (sph : Bool) {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (δ : ℝ) (v₀ : EuclideanSpace ℝ (Fin d))
    {vHat₀ : Ω → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1}
    {X : ℕ → Ω → EuclideanSpace ℝ (Fin d)} (hv : Measurable vHat₀) (hX : ∀ j, Measurable (X j))
    (k : ℕ) :
    Measurable (fun ω ↦ if sph then sphericalOjaOverlap δ v₀ (vHat₀ ω) (fun j ↦ X j ω) k
      else ojaOverlap δ v₀ (vHat₀ ω) (fun j ↦ X j ω) k) := by
  cases sph
  · rw [show (fun ω ↦ if false then sphericalOjaOverlap δ v₀ (vHat₀ ω) (fun j ↦ X j ω) k
        else ojaOverlap δ v₀ (vHat₀ ω) (fun j ↦ X j ω) k) =
      fun ω ↦ ⟪(ojaIterate δ (vHat₀ ω) (fun j ↦ X j ω) k : EuclideanSpace ℝ (Fin d)), v₀⟫ from
      funext fun ω ↦ by simp only [Bool.false_eq_true, ↓reduceIte, ojaOverlap_def]]
    exact continuous_inner.measurable.comp ((continuous_subtype_val.measurable.comp
      ((measurable_ojaIterate_streamingFiltration δ vHat₀ X hv hX k).mono
        ((streamingFiltration vHat₀ X hv hX).le k) le_rfl)).prodMk measurable_const)
  · rw [show (fun ω ↦ if true then sphericalOjaOverlap δ v₀ (vHat₀ ω) (fun j ↦ X j ω) k
        else ojaOverlap δ v₀ (vHat₀ ω) (fun j ↦ X j ω) k) =
      fun ω ↦ ⟪(sphericalOjaIterate δ (vHat₀ ω) (fun j ↦ X j ω) k :
        EuclideanSpace ℝ (Fin d)), v₀⟫ from
      funext fun ω ↦ by simp only [↓reduceIte, sphericalOjaOverlap_def]]
    exact continuous_inner.measurable.comp ((continuous_subtype_val.measurable.comp
      ((measurable_sphericalOjaIterate_streamingFiltration δ vHat₀ X hv hX k).mono
        ((streamingFiltration vHat₀ X hv hX).le k) le_rfl)).prodMk measurable_const)

/-- Bounded convergence in probability to $0$ implies $L^2$ convergence to $0$ across varying
probability spaces. -/
theorem tendsto_integral_sq_of_tendstoInProb_of_le {ι : Type*} {Ω : ι → Type*}
    [∀ i, MeasurableSpace (Ω i)] {P : ∀ i, Measure (Ω i)} [∀ i, IsProbabilityMeasure (P i)]
    {l : Filter ι} {Y : ∀ i, Ω i → ℝ} {B : ℝ} (_hB : 0 ≤ B)
    (hYm : ∀ i, Measurable (Y i)) (hY_le : ∀ i ω, |Y i ω| ≤ B)
    (hY_prob : TendstoInProb P Y l 0) :
    Tendsto (fun i ↦ ∫ ω, Y i ω ^ 2 ∂P i) l (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  set η : ℝ := Real.sqrt (ε / 2)
  have hη_pos : 0 < η := Real.sqrt_pos.mpr (half_pos hε)
  have hB_pos : 0 < B ^ 2 + 1 := by positivity
  have htail := (tendstoInProb_iff P Y l 0).mp hY_prob η hη_pos
  have hsmall : ∀ᶠ i in l, (B ^ 2 + 1) * (P i).real {ω | η < |Y i ω - 0|} < ε / 2 := by
    have hmul : Tendsto (fun i ↦ (B ^ 2 + 1) * (P i).real {ω | η < |Y i ω - 0|}) l (𝓝 0) := by
      simpa only [mul_zero] using htail.const_mul (B ^ 2 + 1)
    exact (tendsto_order.mp hmul).2 (ε / 2) (half_pos hε)
  filter_upwards [hsmall] with i hi
  let S : Set (Ω i) := {ω | η < |Y i ω|}
  have hS_eq : S = {ω | η < |Y i ω - 0|} := by ext ω; simp [S]
  have hS_meas : MeasurableSet S :=
    measurableSet_lt measurable_const (continuous_abs.measurable.comp (hYm i))
  let indFun : Ω i → ℝ := S.indicator (fun _ ↦ (1 : ℝ))
  have hind_int : Integrable indFun (P i) := (integrable_const (1 : ℝ)).indicator hS_meas
  have hY2_int : Integrable (fun ω ↦ Y i ω ^ 2) (P i) :=
    Integrable.of_bound ((hYm i).pow_const 2).aestronglyMeasurable (B ^ 2)
      (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hY_le i ω) 2)
  have hdom_int : Integrable (fun ω ↦ ε / 2 + B ^ 2 * indFun ω) (P i) :=
    (integrable_const (ε / 2)).add (hind_int.const_mul (B ^ 2))
  have hpt : ∀ ω, Y i ω ^ 2 ≤ ε / 2 + B ^ 2 * indFun ω := fun ω ↦ by
    by_cases hω : ω ∈ S
    · simp only [indFun, Set.indicator_of_mem hω, mul_one]
      have hsq : Y i ω ^ 2 ≤ B ^ 2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hY_le i ω) 2
      linarith
    · simp only [indFun, Set.indicator_of_notMem hω, mul_zero, add_zero]
      simp only [S, Set.mem_ofPred_eq, not_lt] at hω
      calc Y i ω ^ 2 = |Y i ω| ^ 2 := (sq_abs _).symm
        _ ≤ η ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hω 2
        _ = ε / 2 := Real.sq_sqrt (half_pos hε).le
  have hint_le : ∫ ω, Y i ω ^ 2 ∂P i ≤ ε / 2 + B ^ 2 * (P i).real S := by
    calc ∫ ω, Y i ω ^ 2 ∂P i
        ≤ ∫ ω, (ε / 2 + B ^ 2 * indFun ω) ∂P i := integral_mono hY2_int hdom_int hpt
      _ = ε / 2 + B ^ 2 * ∫ ω, indFun ω ∂P i := by
          rw [integral_add (integrable_const (ε / 2)) (hind_int.const_mul (B ^ 2)),
            integral_const, probReal_univ, one_smul, integral_const_mul]
      _ = ε / 2 + B ^ 2 * (P i).real S := by
          congr 2
          rw [integral_indicator hS_meas, integral_const,
            measureReal_restrict_apply MeasurableSet.univ, Set.univ_inter, smul_eq_mul, mul_one]
  have hnn : 0 ≤ ∫ ω, Y i ω ^ 2 ∂P i := integral_nonneg fun _ ↦ sq_nonneg _
  have hB2_le : B ^ 2 * (P i).real S ≤ (B ^ 2 + 1) * (P i).real {ω | η < |Y i ω - 0|} := by
    rw [← hS_eq]
    nlinarith [measureReal_nonneg (μ := P i) (s := S)]
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]
  linarith

private lemma tendsto_integral_sq_sq_sub_of_tendstoInProb_abs {ι : Type*} {Ω : ι → Type*}
    [∀ i, MeasurableSpace (Ω i)] {P : ∀ i, Measure (Ω i)} [∀ i, IsProbabilityMeasure (P i)]
    {l : Filter ι} {r : ∀ i, Ω i → ℝ} {rStar : ℝ} (hrStar_nn : 0 ≤ rStar)
    (hrStar_le : rStar ≤ 1) (hrm : ∀ i, Measurable (r i)) (hr_le : ∀ i ω, |r i ω| ≤ 1)
    (hprob : TendstoInProb P (fun i ω ↦ |r i ω|) l rStar) :
    Tendsto (fun i ↦ ∫ ω, (r i ω ^ 2 - rStar ^ 2) ^ 2 ∂P i) l (𝓝 0) := by
  refine tendsto_integral_sq_of_tendstoInProb_of_le zero_le_one
    (fun i ↦ ((hrm i).pow_const 2).sub measurable_const)
    (fun i ω ↦ by
      have hr2 : r i ω ^ 2 ≤ 1 := by
        rw [← sq_abs]; simpa only [one_pow] using pow_le_pow_left₀ (abs_nonneg _) (hr_le i ω) 2
      have hs2 : rStar ^ 2 ≤ 1 := by nlinarith
      exact abs_le.mpr ⟨by linarith [sq_nonneg (r i ω)], by linarith [sq_nonneg rStar]⟩) ?_
  rw [tendstoInProb_iff] at hprob ⊢
  intro ε hε
  refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun i ↦ measureReal_mono ?_)
    (hprob (ε / 2) (half_pos hε))
  intro ω hω
  simp only [Set.mem_ofPred_eq, sub_zero] at hω ⊢
  have hfac : |r i ω ^ 2 - rStar ^ 2| = |(|r i ω| - rStar)| * (|r i ω| + rStar) := by
    rw [show r i ω ^ 2 - rStar ^ 2 = (|r i ω| - rStar) * (|r i ω| + rStar) by
      rw [← sq_abs (r i ω)]; ring, abs_mul, abs_of_nonneg (add_nonneg (abs_nonneg _) hrStar_nn)]
  rw [hfac] at hω
  have hsum_le : |r i ω| + rStar ≤ 2 := by linarith [hr_le i ω]
  nlinarith [abs_nonneg (|r i ω| - rStar)]

private lemma tendstoInProb_abs_of_tendsto_integral_sq_sq_sub {ι : Type*} {Ω : ι → Type*}
    [∀ i, MeasurableSpace (Ω i)] {P : ∀ i, Measure (Ω i)} [∀ i, IsProbabilityMeasure (P i)]
    {l : Filter ι} {r : ∀ i, Ω i → ℝ} {rStar : ℝ} (hrStar_pos : 0 < rStar)
    (hrStar_le : rStar ≤ 1) (hrm : ∀ i, Measurable (r i)) (hr_le : ∀ i ω, |r i ω| ≤ 1)
    (hL2 : Tendsto (fun i ↦ ∫ ω, (r i ω ^ 2 - rStar ^ 2) ^ 2 ∂P i) l (𝓝 0)) :
    TendstoInProb P (fun i ω ↦ |r i ω|) l rStar := by
  have he_prob : TendstoInProb P (fun i ω ↦ r i ω ^ 2 - rStar ^ 2) l 0 :=
    tendstoInProb_of_tendsto_integral_sq
      (Eventually.of_forall fun i ↦ by
        have hm : Measurable (fun ω ↦ (r i ω ^ 2 - rStar ^ 2 - 0) ^ 2) :=
          (((hrm i).pow_const 2).sub measurable_const |>.sub measurable_const).pow_const 2
        refine Integrable.of_bound hm.aestronglyMeasurable 1 (Eventually.of_forall fun ω ↦ ?_)
        rw [Real.norm_of_nonneg (sq_nonneg _), sub_zero]
        have hr2 : r i ω ^ 2 ≤ 1 := by
          rw [← sq_abs]
          have := pow_le_pow_left₀ (abs_nonneg _) (hr_le i ω) 2
          linarith
        have he1 : |r i ω ^ 2 - rStar ^ 2| ≤ 1 :=
          abs_le.mpr ⟨by nlinarith [sq_nonneg (r i ω)], by nlinarith [sq_nonneg rStar]⟩
        rw [← sq_abs]
        have := pow_le_pow_left₀ (abs_nonneg _) he1 2
        linarith)
      (by simpa only [sub_zero] using hL2)
  rw [tendstoInProb_iff] at he_prob ⊢
  intro ε hε
  refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun i ↦ measureReal_mono ?_)
    (he_prob (ε * rStar) (mul_pos hε hrStar_pos))
  intro ω hω
  simp only [Set.mem_ofPred_eq, sub_zero] at hω ⊢
  have hfac : |r i ω ^ 2 - rStar ^ 2| = |(|r i ω| - rStar)| * (|r i ω| + rStar) := by
    rw [show r i ω ^ 2 - rStar ^ 2 = (|r i ω| - rStar) * (|r i ω| + rStar) by
      rw [← sq_abs (r i ω)]; ring, abs_mul,
      abs_of_nonneg (add_nonneg (abs_nonneg _) hrStar_pos.le)]
  rw [hfac]
  nlinarith [abs_nonneg (r i ω), abs_nonneg (|r i ω| - rStar)]

/-! ### 2. Critical Upper Boundary (`lemma:critical_upper_boundary`) -/

/-- The upper-critical boundary iteration index
$n_+ = \lfloor \gamma_* d \log d + t_d d \rfloor$ (`lemma:critical_upper_boundary`). -/
noncomputable def upperCriticalIndex (θ δ : ℝ) (t : ℕ → ℝ) (d : ℕ) : ℕ :=
  Nat.floor (gammaStar θ δ * (d : ℝ) * Real.log (d : ℝ) + t d * (d : ℝ))

theorem upperCriticalIndex_def (θ δ : ℝ) (t : ℕ → ℝ) (d : ℕ) :
    upperCriticalIndex θ δ t d =
      Nat.floor (gammaStar θ δ * (d : ℝ) * Real.log (d : ℝ) + t d * (d : ℝ)) := by rfl

/-- Eventual unit-distance approximation $|n_+ - (\gamma_* d \log d + t_d d)| \le 1$ when
$t_d \ge 0$ eventually. -/
theorem tendsto_upperCriticalIndex_abs_sub_le {θ δ : ℝ} (hδ : 0 < δ) (hδ2 : δ < 2 * θ ^ 2)
    {t : ℕ → ℝ} (ht_nn : ∀ᶠ d : ℕ in atTop, 0 ≤ t d) :
    ∀ᶠ d : ℕ in atTop,
      |(upperCriticalIndex θ δ t d : ℝ) -
        (gammaStar θ δ * (d : ℝ) * Real.log (d : ℝ) + t d * (d : ℝ))| ≤ 1 := by
  have hγ : 0 < gammaStar θ δ := gammaStar_pos hδ hδ2
  filter_upwards [ht_nn, eventually_ge_atTop 2] with d htd hd2
  have hd_nn : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
  have hlog_nn : 0 ≤ Real.log (d : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (show 1 ≤ d by omega))
  have hnn : 0 ≤ gammaStar θ δ * (d : ℝ) * Real.log (d : ℝ) + t d * (d : ℝ) := by positivity
  rw [upperCriticalIndex_def]
  set x : ℝ := gammaStar θ δ * (d : ℝ) * Real.log (d : ℝ) + t d * (d : ℝ)
  exact abs_le.mpr ⟨by linarith [Nat.lt_floor_add_one x], by linarith [Nat.floor_le hnn]⟩

private lemma real_coe_sign_eq (x : ℝ) :
    (SignType.sign x : ℝ) = if 0 < x then 1 else if x < 0 then -1 else 0 := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · simp [sign_neg hx, hx, not_lt_of_gt hx]
  · simp
  · simp [sign_pos hx, hx]

private lemma measurable_real_sign : Measurable fun x : ℝ ↦ (SignType.sign x : ℝ) := by
  simp_rw [real_coe_sign_eq]
  exact Measurable.ite (measurableSet_lt measurable_const measurable_id) measurable_const
    (Measurable.ite (measurableSet_lt measurable_id measurable_const) measurable_const
      measurable_const)

private lemma continuousOn_real_sign :
    ContinuousOn (fun x : ℝ ↦ (SignType.sign x : ℝ)) {x : ℝ | x ≠ 0} := by
  intro x hx
  apply ContinuousAt.continuousWithinAt
  rcases lt_or_gt_of_ne hx with hlt | hgt
  · refine (continuousAt_const (y := (SignType.sign x : ℝ))).congr ?_
    filter_upwards [isOpen_Iio.mem_nhds hlt] with y hy
    rw [sign_neg hy, sign_neg hlt]
  · refine (continuousAt_const (y := (SignType.sign x : ℝ))).congr ?_
    filter_upwards [isOpen_Ioi.mem_nhds hgt] with y hy
    rw [sign_pos hy, sign_pos hgt]

private lemma sign_div_pos_eq (x : ℝ) {c : ℝ} (hc : 0 < c) :
    SignType.sign (x / c) = SignType.sign x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [sign_neg (div_neg_of_neg_of_pos hx hc), sign_neg hx]
  · simp
  · rw [sign_pos (div_pos hx hc), sign_pos hx]

private lemma sign_mul_abs_eq (x : ℝ) : (SignType.sign x : ℝ) * |x| = x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · simp [sign_neg hx, abs_of_neg hx]
  · simp
  · simp [sign_pos hx, abs_of_pos hx]

private lemma alpha_le_beta' {θ δ : ℝ} (hθ : 0 < θ) (hδ : 0 < δ) :
    alpha θ δ ≤ beta θ δ := by
  rw [alpha_def, beta_def]
  have h1 : 0 ≤ δ ^ 2 * θ ^ 2 := by positivity
  nlinarith [sq_nonneg δ]

private lemma variant_critical_upper_boundary_slow (sph : Bool) {θ δ : ℝ}
    (hθ : 0 < θ) (hδ : 0 < δ) (hδ2 : δ < 2 * θ ^ 2)
    {t : ℕ → ℝ} (ht_top : Tendsto t atTop atTop)
    (ht_log : Tendsto (fun d : ℕ ↦ t d / Real.log (d : ℝ)) atTop (𝓝 0))
    (ht_slow : ∀ᶠ d : ℕ in atTop, t d ≤ Real.log (Real.log (d : ℝ)))
    {Ω : {d : ℕ // 2 ≤ d} → Type u} [∀ d, MeasurableSpace (Ω d)]
    {P : ∀ d, Measure (Ω d)} [∀ d, IsProbabilityMeasure (P d)]
    {v₀ : ∀ d : {d : ℕ // 2 ≤ d}, EuclideanSpace ℝ (Fin d)} (hv₀ : ∀ d, ‖v₀ d‖ = 1)
    {vHat₀ : ∀ d : {d : ℕ // 2 ≤ d}, Ω d → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1}
    (hvHat₀_meas : ∀ d, Measurable (vHat₀ d))
    (hvHat₀_law : ∀ d, HasLaw (vHat₀ d) (uniformSphereMeasure (EuclideanSpace ℝ (Fin d))) (P d))
    {X : ∀ d : {d : ℕ // 2 ≤ d}, ℕ → Ω d → EuclideanSpace ℝ (Fin d)}
    (hX_meas : ∀ d j, Measurable (X d j))
    (hX_indep : ∀ d, iIndepFun (X d) (P d))
    (hv₀_indep : ∀ d, IndepFun (vHat₀ d) (fun ω j ↦ X d j ω) (P d))
    (hX_law : ∀ d j, HasLaw (X d j) (multivariateGaussian 0 (spikedCov θ (v₀ d))) (P d))
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {G : Ω' → ℝ} (hG : HasLaw G (gaussianReal 0 1) P') :
    TendstoInDistribution
      (fun (d : {d : ℕ // 2 ≤ d}) ω ↦
        if sph then sphericalOjaOverlap δ (v₀ d) (vHat₀ d ω) (fun j ↦ X d j ω)
            (upperCriticalIndex θ δ t d)
        else ojaOverlap δ (v₀ d) (vHat₀ d ω) (fun j ↦ X d j ω) (upperCriticalIndex θ δ t d))
      atTop (fun ω' ↦ rhoStar θ δ * (SignType.sign (G ω') : ℝ)) P P' := by
  have hα : 0 < alpha θ δ := alpha_pos hδ hδ2
  have hβ : 0 < beta θ δ := beta_pos hθ hδ
  have hαβ : alpha θ δ ≤ beta θ δ := alpha_le_beta' hθ hδ
  have hρs_pos : 0 < rhoStar θ δ := rhoStar_pos hθ hδ hδ2
  have h2αγ : 2 * alpha θ δ * gammaStar θ δ = 1 := two_mul_alpha_mul_gammaStar hα.ne'
  let n₀ : ℕ → ℕ := subcriticalIndex θ δ t
  let n₁ : ℕ → ℕ := upperCriticalIndex θ δ t
  let ρ : ∀ d : {d : ℕ // 2 ≤ d}, ℕ → Ω d → ℝ := fun d k ω ↦
    if sph then sphericalOjaOverlap δ (v₀ d) (vHat₀ d ω) (fun j ↦ X d j ω) k
    else ojaOverlap δ (v₀ d) (vHat₀ d ω) (fun j ↦ X d j ω) k
  let W : ∀ d : {d : ℕ // 2 ≤ d}, Ω d → ℝ := fun d ω ↦
    Real.exp (alpha θ δ * t d) * ρ d (n₀ d) ω
  let ψd : ∀ _d : {d : ℕ // 2 ≤ d}, ℝ → ℝ := fun d w ↦
    Real.sqrt (alpha θ δ) * w * Real.exp (alpha θ δ * t d) /
      Real.sqrt (alpha θ δ + beta θ δ * w ^ 2 * Real.exp (2 * alpha θ δ * t d))
  let sFun : ℝ → ℝ := fun w ↦ rhoStar θ δ * (SignType.sign w : ℝ)
  have hZ_law := hasLaw_div_rhoStar_of_stdNormal hθ hδ hδ2 hG
  have hW_dist : TendstoInDistribution W atTop (fun ω' ↦ G ω' / rhoStar θ δ) P P' := by
    cases sph
    · simpa only [W, ρ, Bool.false_eq_true, ↓reduceIte] using
        lemma_exact_behavior_rho_subcritical hθ hδ hδ2 ht_top ht_log hv₀ hvHat₀_meas hvHat₀_law
          hX_meas hX_indep hv₀_indep hX_law hZ_law
    · simpa only [W, ρ, ↓reduceIte] using
        spherical_exact_behavior_rho_subcritical hθ hδ hδ2 ht_top ht_log hv₀ hvHat₀_meas
          hvHat₀_law hX_meas hX_indep hv₀_indep hX_law hZ_law
  have hG_ne_zero : ∀ᵐ ω' ∂P', G ω' / rhoStar θ δ ≠ 0 := by
    rw [ae_iff]
    have hset : {ω' : Ω' | ¬ G ω' / rhoStar θ δ ≠ 0} = G ⁻¹' {(0 : ℝ)} := by
      ext ω'; simp [div_eq_zero_iff, hρs_pos.ne']
    rw [hset, ← Measure.map_apply_of_aemeasurable hG.aemeasurable (measurableSet_singleton 0),
      hG.map_eq]
    have : NullSingletonClass (gaussianReal 0 1) :=
      nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero
    exact measure_singleton (0 : ℝ)
  have hsW_dist : TendstoInDistribution (fun d ω ↦ sFun (W d ω)) atTop
      (fun ω' ↦ rhoStar θ δ * (SignType.sign (G ω') : ℝ)) P P' := by
    have hcomp := tendstoInDistribution_continuousOn_open_comp
      isOpen_compl_singleton
      (measurable_real_sign.const_mul (rhoStar θ δ))
      (continuousOn_const.mul continuousOn_real_sign) hG_ne_zero hW_dist
    exact hcomp.congr (fun _ ↦ EventuallyEq.rfl)
      (Eventually.of_forall fun ω' ↦ by
        dsimp only [sFun]; rw [sign_div_pos_eq (G ω') hρs_pos])
  refine tendstoInDistribution_of_tendstoInProb_sub hsW_dist
    (fun d ↦ (measurable_variant_overlap' sph δ (v₀ d) (hvHat₀_meas d) (hX_meas d)
      (n₁ d)).aemeasurable) ?_
  -- Step A: `ρ_{n_+} - ψd(W) →ᵖ 0` via ODE tracking + time-Lipschitz + criticalApprox
  have hpartA : TendstoInProb P (fun d ω ↦ ρ d (n₁ d) ω - ψd d (W d ω)) atTop 0 := by
    have hode_ex : ∃ Code > 0, ∀ d : {d : ℕ // 2 ≤ d}, ∀ m k : ℕ, ∀ {Mt : ℝ}, 0 ≤ Mt →
        (k : ℝ) ≤ Mt * (d : ℝ) →
        ∫ ω, |ρ d (m + k) ω -
          logisticOdeSol (alpha θ δ) (beta θ δ) (ρ d m ω) ((k : ℝ) / (d : ℝ))| ∂P d ≤
        Code * (Real.sqrt (Mt / (d : ℝ)) + Mt / (d : ℝ)) * Real.exp (Code * Mt) := by
      cases sph
      · obtain ⟨Code, hCode_pos, hCode⟩ := lemma_ode_tracking_of_le_mul.{u} hθ hδ hδ2
        exact ⟨Code, hCode_pos, fun d m k {Mt} hMt hk ↦ by
          simpa only [ρ, Bool.false_eq_true, ↓reduceIte] using
            hCode d.2 (hv₀ d) (hvHat₀_meas d) (hX_meas d) (hX_indep d) (hv₀_indep d) (hX_law d)
              m k hMt hk⟩
      · obtain ⟨Code, hCode_pos, hCode⟩ := spherical_ode_tracking_of_le_mul.{u} hθ hδ hδ2
        exact ⟨Code, hCode_pos, fun d m k {Mt} hMt hk ↦ by
          simpa only [ρ, ↓reduceIte] using
            hCode d.2 (hv₀ d) (hvHat₀_meas d) (hX_meas d) (hX_indep d) (hv₀_indep d) (hX_law d)
              m k hMt hk⟩
    obtain ⟨Code, hCode_pos, hCode⟩ := hode_ex
    have hsq_ex : ∃ C₂ > 0, ∀ d : {d : ℕ // 2 ≤ d}, ∀ k : ℕ,
        ∫ ω, ρ d k ω ^ 2 ∂P d ≤
          C₂ * Real.exp (2 * alpha θ δ * (k : ℝ) / (d : ℝ)) / (d : ℝ) := by
      cases sph
      · obtain ⟨C₂, hC₂_pos, hC₂⟩ := ojaOverlap_sq_moment_bound_pos_alpha.{u} hθ hδ hδ2
        exact ⟨C₂, hC₂_pos, fun d k ↦ by
          simpa only [ρ, Bool.false_eq_true, ↓reduceIte] using
            hC₂ d.2 (hv₀ d) (hvHat₀_meas d) (hvHat₀_law d) (hX_meas d) (hX_indep d)
              (hv₀_indep d) (hX_law d) k⟩
      · obtain ⟨C₂, hC₂_pos, hC₂⟩ := sphericalOjaOverlap_sq_moment_bound_pos_alpha.{u} hθ hδ hδ2
        exact ⟨C₂, hC₂_pos, fun d k ↦ by
          simpa only [ρ, ↓reduceIte] using
            hC₂ d.2 (hv₀ d) (hvHat₀_meas d) (hvHat₀_law d) (hX_meas d) (hX_indep d)
              (hv₀_indep d) (hX_law d) k⟩
    obtain ⟨C₂, hC₂_pos, hC₂⟩ := hsq_ex
    have hψd_cont : ∀ d : {d : ℕ // 2 ≤ d}, Continuous (ψd d) := fun d ↦ by
      refine Continuous.div (by fun_prop) (Continuous.sqrt (by fun_prop)) fun w ↦ ?_
      have hterm_nn : 0 ≤ beta θ δ * w ^ 2 * Real.exp (2 * alpha θ δ * t d) := by positivity
      exact (Real.sqrt_pos.mpr (by linarith)).ne'
    have hψd_le1 : ∀ d w, |ψd d w| ≤ 1 := fun d w ↦ by
      have hterm_nn : 0 ≤ beta θ δ * w ^ 2 * Real.exp (2 * alpha θ δ * t d) := by positivity
      have hden_pos : 0 < alpha θ δ + beta θ δ * w ^ 2 * Real.exp (2 * alpha θ δ * t d) := by
        linarith
      dsimp only [ψd]
      rw [abs_div, abs_mul, abs_mul, abs_of_pos (Real.sqrt_pos.mpr hα),
        abs_of_pos (Real.exp_pos _), abs_of_pos (Real.sqrt_pos.mpr hden_pos),
        div_le_one (Real.sqrt_pos.mpr hden_pos)]
      have hsq : (Real.sqrt (alpha θ δ) * |w| * Real.exp (alpha θ δ * t d)) ^ 2 ≤
          alpha θ δ + beta θ δ * w ^ 2 * Real.exp (2 * alpha θ δ * t d) := by
        have hexp2 : Real.exp (alpha θ δ * t d) ^ 2 = Real.exp (2 * alpha θ δ * t d) := by
          rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
        have h1 : (Real.sqrt (alpha θ δ) * |w| * Real.exp (alpha θ δ * t d)) ^ 2 =
            alpha θ δ * w ^ 2 * Real.exp (2 * alpha θ δ * t d) := by
          calc (Real.sqrt (alpha θ δ) * |w| * Real.exp (alpha θ δ * t d)) ^ 2
              = Real.sqrt (alpha θ δ) ^ 2 * |w| ^ 2 * Real.exp (alpha θ δ * t d) ^ 2 := by ring
            _ = alpha θ δ * w ^ 2 * Real.exp (2 * alpha θ δ * t d) := by
                rw [Real.sq_sqrt hα.le, sq_abs, hexp2]
        rw [h1]
        have hwexp : 0 ≤ w ^ 2 * Real.exp (2 * alpha θ δ * t d) := by positivity
        nlinarith [mul_le_mul_of_nonneg_right hαβ hwexp]
      exact (Real.sqrt_sq (by positivity)).symm.trans_le (Real.sqrt_le_sqrt hsq)
    have hdiff_int : ∀ d : {d : ℕ // 2 ≤ d},
        Integrable (fun ω ↦ |ρ d (n₁ d) ω - ψd d (W d ω)|) (P d) := fun d ↦ by
      have hm1 := measurable_variant_overlap' sph δ (v₀ d) (hvHat₀_meas d) (hX_meas d) (n₁ d)
      have hm0 := measurable_variant_overlap' sph δ (v₀ d) (hvHat₀_meas d) (hX_meas d) (n₀ d)
      have hm_sub : Measurable (fun ω ↦ ρ d (n₁ d) ω - ψd d (W d ω)) :=
        hm1.sub ((hψd_cont d).measurable.comp (hm0.const_mul (Real.exp (alpha θ δ * t d))))
      refine Integrable.of_bound (continuous_abs.measurable.comp hm_sub).aestronglyMeasurable 2
        (Eventually.of_forall fun ω ↦ ?_)
      rw [Real.norm_of_nonneg (abs_nonneg _)]
      have hρ1 : |ρ d (n₁ d) ω| ≤ 1 := by
        cases sph
        · simpa only [ρ, Bool.false_eq_true, ↓reduceIte] using
            abs_ojaOverlap_le_one δ (hv₀ d) _ _ (n₁ d)
        · simpa only [ρ, ↓reduceIte] using
            abs_sphericalOjaOverlap_le_one δ (hv₀ d) _ _ (n₁ d)
      linarith [abs_sub (ρ d (n₁ d) ω) (ψd d (W d ω)), hψd_le1 d (W d ω)]
    let ll : ℕ → ℝ := fun d ↦ Real.log (Real.log (d : ℝ))
    let dom : {d : ℕ // 2 ≤ d} → ℝ := fun d ↦
      (3 * Code) * (Real.sqrt (ll d / (d : ℝ)) + ll d / (d : ℝ)) * Real.exp ((3 * Code) * ll d) +
        (alpha θ δ + beta θ δ) * (2 / (d : ℝ)) +
        (Real.sqrt (beta θ δ / alpha θ δ) / 2) * (C₂ * Real.exp (-(2 * alpha θ δ * t d)))
    have hdom_zero : Tendsto dom atTop (𝓝 0) := by
      have h1 : Tendsto (fun d : {d : ℕ // 2 ≤ d} ↦
          (3 * Code) * (Real.sqrt (ll d / (d : ℝ)) + ll d / (d : ℝ)) *
            Real.exp ((3 * Code) * ll d)) atTop (𝓝 0) :=
        ((tendsto_log_log_ode_error (3 * Code)).comp tendsto_coe_dim_atTop).congr fun _ ↦ rfl
      have h2 : Tendsto (fun d : {d : ℕ // 2 ≤ d} ↦
          (alpha θ δ + beta θ δ) * (2 / (d : ℝ))) atTop (𝓝 0) := by
        have hb : Tendsto (fun d : {d : ℕ // 2 ≤ d} ↦ 2 / (d : ℝ)) atTop (𝓝 0) :=
          (((tendsto_const_nhds (x := (2 : ℝ))).div_atTop tendsto_natCast_atTop_atTop).comp
            tendsto_coe_dim_atTop).congr fun _ ↦ rfl
        simpa only [mul_zero] using hb.const_mul (alpha θ δ + beta θ δ)
      have h3 : Tendsto (fun d : {d : ℕ // 2 ≤ d} ↦
          (Real.sqrt (beta θ δ / alpha θ δ) / 2) * (C₂ * Real.exp (-(2 * alpha θ δ * t d))))
          atTop (𝓝 0) := by
        have ht_dim : Tendsto (fun d : {d : ℕ // 2 ≤ d} ↦ t d) atTop atTop :=
          ht_top.comp tendsto_coe_dim_atTop
        have hb : Tendsto (fun d : {d : ℕ // 2 ≤ d} ↦ Real.exp (-(2 * alpha θ δ * t d)))
            atTop (𝓝 0) :=
          (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
            (ht_dim.const_mul_atTop (mul_pos two_pos hα)))).congr fun _ ↦ rfl
        simpa only [mul_zero] using
          (hb.const_mul C₂).const_mul (Real.sqrt (beta θ δ / alpha θ δ) / 2)
      simpa only [add_zero] using (h1.add h2).add h3
    refine tendstoInProb_of_tendsto_integral_abs
      (Eventually.of_forall fun d ↦ by simpa only [sub_zero] using hdiff_int d)
      (squeeze_zero' (Eventually.of_forall fun _ ↦ integral_nonneg fun _ ↦ abs_nonneg _)
        ?_ hdom_zero)
    have ht_gt2 : ∀ᶠ d : ℕ in atTop, (2 : ℝ) < t d := ht_top.eventually_gt_atTop 2
    have ht_lt_γ : ∀ᶠ d : ℕ in atTop, t d / Real.log (d : ℝ) < gammaStar θ δ :=
      (tendsto_order.mp ht_log).2 (gammaStar θ δ) (gammaStar_pos hδ hδ2)
    have hn1_sub := tendsto_upperCriticalIndex_abs_sub_le hδ hδ2
      (ht_top.eventually_ge_atTop 0)
    have hn0_sub := tendsto_subcriticalIndex_abs_sub_le hδ hδ2 ht_log
    filter_upwards [tendsto_coe_dim_atTop.eventually hn1_sub,
      tendsto_coe_dim_atTop.eventually hn0_sub,
      tendsto_coe_dim_atTop.eventually ht_gt2,
      tendsto_coe_dim_atTop.eventually ht_lt_γ,
      tendsto_coe_dim_atTop.eventually ht_slow] with d hn1d hn0d htd2 htγ htslow
    change |(n₁ d : ℝ) - (gammaStar θ δ * (d : ℝ) * Real.log (d : ℝ) + t d * (d : ℝ))| ≤ 1
      at hn1d
    change |(n₀ d : ℝ) - (gammaStar θ δ * (d : ℝ) * Real.log (d : ℝ) - t d * (d : ℝ))| ≤ 1
      at hn0d
    change (2 : ℝ) < t d at htd2
    change t d / Real.log (d : ℝ) < gammaStar θ δ at htγ
    change t d ≤ ll d at htslow
    have hd_ge2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast d.2
    have hd_pos : (0 : ℝ) < (d : ℝ) := by linarith
    have hlog_pos : 0 < Real.log (d : ℝ) :=
      Real.log_pos (by exact_mod_cast (by omega : 1 < (d : ℕ)))
    have htd_pos : 0 < t d := by linarith
    have hll_nn : 0 ≤ ll d := by linarith
    have hdiff_ge : 0 < (n₁ d : ℝ) - (n₀ d : ℝ) := by
      have h1 : 2 * t d * (d : ℝ) - 2 ≤ (n₁ d : ℝ) - (n₀ d : ℝ) := by
        linarith [(abs_le.mp hn1d).1, (abs_le.mp hn0d).2]
      nlinarith
    have hn0_le_n1 : n₀ d ≤ n₁ d :=
      (Nat.cast_lt (α := ℝ).mp (by linarith : (n₀ d : ℝ) < (n₁ d : ℝ))).le
    set k : ℕ := n₁ d - n₀ d
    have hnk : n₀ d + k = n₁ d := Nat.add_sub_of_le hn0_le_n1
    have hk_real : (k : ℝ) = (n₁ d : ℝ) - (n₀ d : ℝ) := Nat.cast_sub hn0_le_n1
    have hk_abs : |(k : ℝ) - 2 * t d * (d : ℝ)| ≤ 2 := by
      rw [hk_real]
      exact abs_le.mpr ⟨by linarith [(abs_le.mp hn1d).1, (abs_le.mp hn0d).2],
        by linarith [(abs_le.mp hn1d).2, (abs_le.mp hn0d).1]⟩
    have hk_div : |(k : ℝ) / (d : ℝ) - 2 * t d| ≤ 2 / (d : ℝ) := by
      have heq : (k : ℝ) / (d : ℝ) - 2 * t d =
          ((k : ℝ) - 2 * t d * (d : ℝ)) / (d : ℝ) := by field_simp [hd_pos.ne']
      rw [heq, abs_div, abs_of_pos hd_pos]
      exact div_le_div_of_nonneg_right hk_abs hd_pos.le
    have hk_le_three : (k : ℝ) ≤ (3 * ll d) * (d : ℝ) := by
      have h1 : (k : ℝ) ≤ (3 * t d) * (d : ℝ) := by nlinarith [(abs_le.mp hk_abs).2]
      exact h1.trans (mul_le_mul_of_nonneg_right (by linarith) hd_pos.le)
    have hn0_upper : (n₀ d : ℝ) ≤
        gammaStar θ δ * (d : ℝ) * Real.log (d : ℝ) - t d * (d : ℝ) := by
      have htd_lt : t d < gammaStar θ δ * Real.log (d : ℝ) := (div_lt_iff₀ hlog_pos).mp htγ
      dsimp only [n₀]; rw [subcriticalIndex_def]
      exact Nat.floor_le (by nlinarith)
    have hρ_le1 : ∀ m ω, |ρ d m ω| ≤ 1 := fun m ω ↦ by
      cases sph
      · simpa only [ρ, Bool.false_eq_true, ↓reduceIte] using
          abs_ojaOverlap_le_one δ (hv₀ d) _ _ m
      · simpa only [ρ, ↓reduceIte] using
          abs_sphericalOjaOverlap_le_one δ (hv₀ d) _ _ m
    let odeStep : Ω d → ℝ := fun ω ↦
      |ρ d (n₀ d + k) ω -
        logisticOdeSol (alpha θ δ) (beta θ δ) (ρ d (n₀ d) ω) ((k : ℝ) / (d : ℝ))|
    have hkd_nn : 0 ≤ (k : ℝ) / (d : ℝ) := div_nonneg (Nat.cast_nonneg k) hd_pos.le
    have hode_int : Integrable odeStep (P d) := by
      have hm1 := measurable_variant_overlap' sph δ (v₀ d) (hvHat₀_meas d) (hX_meas d) (n₀ d + k)
      have hm0 := measurable_variant_overlap' sph δ (v₀ d) (hvHat₀_meas d) (hX_meas d) (n₀ d)
      have hsol_cont : Continuous (fun r : ℝ ↦
          logisticOdeSol (alpha θ δ) (beta θ δ) r ((k : ℝ) / (d : ℝ))) := by
        simp_rw [logisticOdeSol_def]
        refine Continuous.div (by fun_prop) (Continuous.sqrt (by fun_prop)) fun r ↦ ?_
        exact (Real.sqrt_pos.mpr (logisticOdeSol_denom_pos hα hβ hkd_nn)).ne'
      have hm : Measurable odeStep :=
        continuous_abs.measurable.comp (hm1.sub (hsol_cont.measurable.comp hm0))
      refine Integrable.of_bound hm.aestronglyMeasurable 2 (Eventually.of_forall fun ω ↦ ?_)
      rw [Real.norm_of_nonneg (abs_nonneg _)]
      have hsol_le := abs_logisticOdeSol_le_one hα hαβ (hρ_le1 (n₀ d) ω) hkd_nn
      linarith [abs_sub (ρ d (n₀ d + k) ω)
        (logisticOdeSol (alpha θ δ) (beta θ δ) (ρ d (n₀ d) ω) ((k : ℝ) / (d : ℝ))),
        hρ_le1 (n₀ d + k) ω]
    have hρ0_sq_int : Integrable (fun ω ↦ ρ d (n₀ d) ω ^ 2) (P d) :=
      integrable_pow_of_abs_le_one
        (measurable_variant_overlap' sph δ (v₀ d) (hvHat₀_meas d) (hX_meas d) (n₀ d))
        (hρ_le1 (n₀ d)) 2
    have h12_int : Integrable (fun ω ↦ odeStep ω + (alpha θ δ + beta θ δ) * (2 / (d : ℝ)))
        (P d) := hode_int.add (integrable_const _)
    have h3_int : Integrable (fun ω ↦ (Real.sqrt (beta θ δ / alpha θ δ) / 2) * ρ d (n₀ d) ω ^ 2)
        (P d) := hρ0_sq_int.const_mul _
    let rhsFun : Ω d → ℝ := fun ω ↦
      odeStep ω + (alpha θ δ + beta θ δ) * (2 / (d : ℝ)) +
        (Real.sqrt (beta θ δ / alpha θ δ) / 2) * ρ d (n₀ d) ω ^ 2
    have hrhs_int : Integrable rhsFun (P d) := h12_int.add h3_int
    have hpt : ∀ ω, |ρ d (n₁ d) ω - ψd d (W d ω)| ≤ rhsFun ω := fun ω ↦ by
      rw [← hnk]
      set s₁ := logisticOdeSol (alpha θ δ) (beta θ δ) (ρ d (n₀ d) ω) ((k : ℝ) / (d : ℝ))
      set s₂ := logisticOdeSol (alpha θ δ) (beta θ δ) (ρ d (n₀ d) ω) (t d + t d)
      have h2t : t d + t d = 2 * t d := by ring
      have htri1 := abs_sub_le (ρ d (n₀ d + k) ω) s₁ (ψd d (W d ω))
      have htri2 := abs_sub_le s₁ s₂ (ψd d (W d ω))
      have hlip : |s₁ - s₂| ≤ (alpha θ δ + beta θ δ) * (2 / (d : ℝ)) := by
        have h := abs_logisticOdeSol_sub_le hα hαβ (hρ_le1 (n₀ d) ω) hkd_nn
          (add_nonneg htd_pos.le htd_pos.le)
        dsimp only [s₁, s₂]
        refine h.trans ?_
        rw [h2t]
        exact mul_le_mul_of_nonneg_left hk_div (by positivity)
      have happr : |s₂ - ψd d (W d ω)| ≤
          (Real.sqrt (beta θ δ / alpha θ δ) / 2) * ρ d (n₀ d) ω ^ 2 :=
        abs_logisticOdeSol_sub_criticalApprox_le hα hβ (by positivity)
      dsimp only [rhsFun, odeStep]
      linarith
    have hsq_bd : ∫ ω, ρ d (n₀ d) ω ^ 2 ∂P d ≤ C₂ * Real.exp (-(2 * alpha θ δ * t d)) := by
      have hexp_le : Real.exp (2 * alpha θ δ * (n₀ d : ℝ) / (d : ℝ)) / (d : ℝ) ≤
          Real.exp (-(2 * alpha θ δ * t d)) := by
        have harg : 2 * alpha θ δ * (n₀ d : ℝ) / (d : ℝ) ≤
            Real.log (d : ℝ) - 2 * alpha θ δ * t d := by
          refine (div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left hn0_upper (by positivity : 0 ≤ 2 * alpha θ δ))
            hd_pos.le).trans_eq ?_
          calc 2 * alpha θ δ *
                (gammaStar θ δ * (d : ℝ) * Real.log (d : ℝ) - t d * (d : ℝ)) / (d : ℝ)
              = (2 * alpha θ δ * gammaStar θ δ) * Real.log (d : ℝ) - 2 * alpha θ δ * t d := by
                  field_simp [hd_pos.ne']
            _ = Real.log (d : ℝ) - 2 * alpha θ δ * t d := by rw [h2αγ, one_mul]
        calc Real.exp (2 * alpha θ δ * (n₀ d : ℝ) / (d : ℝ)) / (d : ℝ)
            ≤ Real.exp (Real.log (d : ℝ) - 2 * alpha θ δ * t d) / (d : ℝ) := by gcongr
          _ = ((d : ℝ) * Real.exp (-(2 * alpha θ δ * t d))) / (d : ℝ) := by
                rw [sub_eq_add_neg, Real.exp_add, Real.exp_log hd_pos]
          _ = Real.exp (-(2 * alpha θ δ * t d)) := by field_simp [hd_pos.ne']
      calc ∫ ω, ρ d (n₀ d) ω ^ 2 ∂P d
          ≤ C₂ * Real.exp (2 * alpha θ δ * (n₀ d : ℝ) / (d : ℝ)) / (d : ℝ) := hC₂ d (n₀ d)
        _ = C₂ * (Real.exp (2 * alpha θ δ * (n₀ d : ℝ) / (d : ℝ)) / (d : ℝ)) := by ring
        _ ≤ C₂ * Real.exp (-(2 * alpha θ δ * t d)) :=
              mul_le_mul_of_nonneg_left hexp_le hC₂_pos.le
    have hode_3 : Code * (Real.sqrt ((3 * ll d) / (d : ℝ)) + (3 * ll d) / (d : ℝ)) *
        Real.exp (Code * (3 * ll d)) ≤
        (3 * Code) * (Real.sqrt (ll d / (d : ℝ)) + ll d / (d : ℝ)) *
          Real.exp ((3 * Code) * ll d) := by
      have hsq3 : Real.sqrt ((3 * ll d) / (d : ℝ)) ≤ 3 * Real.sqrt (ll d / (d : ℝ)) := by
        rw [show (3 * ll d) / (d : ℝ) = 3 * (ll d / (d : ℝ)) by ring,
          Real.sqrt_mul (by norm_num)]
        refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)
        exact Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
      have hsum3 : Real.sqrt ((3 * ll d) / (d : ℝ)) + (3 * ll d) / (d : ℝ) ≤
          3 * (Real.sqrt (ll d / (d : ℝ)) + ll d / (d : ℝ)) := by
        have hdiv3 : (3 * ll d) / (d : ℝ) = 3 * (ll d / (d : ℝ)) := mul_div_assoc 3 (ll d) (d : ℝ)
        linarith
      have hexp_eq : Code * (3 * ll d) = (3 * Code) * ll d := by ring
      rw [hexp_eq]
      calc Code * (Real.sqrt ((3 * ll d) / (d : ℝ)) + (3 * ll d) / (d : ℝ)) *
              Real.exp ((3 * Code) * ll d)
          ≤ Code * (3 * (Real.sqrt (ll d / (d : ℝ)) + ll d / (d : ℝ))) *
              Real.exp ((3 * Code) * ll d) := by gcongr
        _ = (3 * Code) * (Real.sqrt (ll d / (d : ℝ)) + ll d / (d : ℝ)) *
              Real.exp ((3 * Code) * ll d) := by ring
    simp only [sub_zero]
    calc ∫ ω, |ρ d (n₁ d) ω - ψd d (W d ω)| ∂P d
        ≤ ∫ ω, rhsFun ω ∂P d := integral_mono (hdiff_int d) hrhs_int hpt
      _ = (∫ ω, odeStep ω ∂P d) + (alpha θ δ + beta θ δ) * (2 / (d : ℝ)) +
            (Real.sqrt (beta θ δ / alpha θ δ) / 2) * ∫ ω, ρ d (n₀ d) ω ^ 2 ∂P d := by
          dsimp only [rhsFun]
          rw [integral_add h12_int h3_int, integral_add hode_int (integrable_const _),
            integral_const, probReal_univ, one_smul, integral_const_mul]
      _ ≤ dom d := by
          dsimp only [dom]
          have hode_le := (hCode d (n₀ d) k (by positivity : 0 ≤ 3 * ll d) hk_le_three).trans hode_3
          have h3_le := mul_le_mul_of_nonneg_left hsq_bd
            (show 0 ≤ Real.sqrt (beta θ δ / alpha θ δ) / 2 by positivity)
          linarith
  -- Step B: `ψd(W) - sFun(W) →ᵖ 0` via Gaussian anti-concentration around 0
  have hpartB : TendstoInProb P (fun d ω ↦ ψd d (W d ω) - sFun (W d ω)) atTop 0 := by
    rw [tendstoInProb_iff]
    intro ε hε
    rw [Metric.tendsto_nhds]
    intro η' hη'
    let vZ : ℝ≥0 := ⟨1 + gammaStar θ δ * δ ^ 2 * (θ ^ 2 + 1),
      add_nonneg zero_le_one
        (mul_nonneg (mul_nonneg (gammaStar_pos hδ hδ2).le (sq_nonneg δ)) (by positivity))⟩
    have hvZ_ne : vZ ≠ 0 := by
      intro h0
      have : (vZ : ℝ) = 0 := congrArg NNReal.toReal h0
      change 1 + gammaStar θ δ * δ ^ 2 * (θ ^ 2 + 1) = 0 at this
      have hv_nn : 0 ≤ gammaStar θ δ * δ ^ 2 * (θ ^ 2 + 1) :=
        mul_nonneg (mul_nonneg (gammaStar_pos hδ hδ2).le (sq_nonneg δ)) (by positivity)
      linarith
    have hns : NullSingletonClass
        ((⟨P'.map (fun ω' ↦ G ω' / rhoStar θ δ), inferInstance⟩ :
          ProbabilityMeasure ℝ) : Measure ℝ) := by
      change NullSingletonClass (P'.map (fun ω' ↦ G ω' / rhoStar θ δ))
      rw [hZ_law.map_eq]
      exact nullSingletonClass_gaussianReal hvZ_ne
    obtain ⟨δ₀, hδ₀_pos, hanti⟩ :=
      @ProbabilityMeasure.eventually_forall_measureReal_Icc_lt_of_tendsto _ _ _ _ hns
        hW_dist.tendsto _ hη'
    have hexp_small : ∀ᶠ d : {d : ℕ // 2 ≤ d} in atTop,
        (rhoStar θ δ ^ 2 / δ₀) * Real.exp (-(alpha θ δ * t d)) < ε := by
      have ht_dim : Tendsto (fun d : {d : ℕ // 2 ≤ d} ↦ t d) atTop atTop :=
        ht_top.comp tendsto_coe_dim_atTop
      have hb : Tendsto (fun d : {d : ℕ // 2 ≤ d} ↦
          (rhoStar θ δ ^ 2 / δ₀) * Real.exp (-(alpha θ δ * t d))) atTop (𝓝 0) := by
        have h0 : Tendsto (fun d : {d : ℕ // 2 ≤ d} ↦ Real.exp (-(alpha θ δ * t d)))
            atTop (𝓝 0) :=
          (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
            (ht_dim.const_mul_atTop hα))).congr fun _ ↦ rfl
        simpa only [mul_zero] using h0.const_mul (rhoStar θ δ ^ 2 / δ₀)
      exact (tendsto_order.mp hb).2 ε hε
    filter_upwards [hanti, hexp_small] with d hanti_d hexp_d
    have hsub : {ω : Ω d | ε < |ψd d (W d ω) - sFun (W d ω) - 0|} ⊆
        (W d) ⁻¹' Set.Icc (-δ₀) δ₀ := by
      intro ω hω
      simp only [Set.mem_ofPred_eq, sub_zero] at hω
      simp only [Set.mem_preimage, Set.mem_Icc, ← abs_le]
      by_contra hgt
      rw [not_le] at hgt
      set w := W d ω
      have hw_ne : w ≠ 0 := fun h0 ↦ by rw [h0, abs_zero] at hgt; linarith
      set E := Real.exp (alpha θ δ * t d)
      have hE_pos : 0 < E := Real.exp_pos _
      have hE2 : Real.exp (2 * alpha θ δ * t d) = E ^ 2 := by
        rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
      set B : ℝ := beta θ δ * w ^ 2 * E ^ 2
      have hB_pos : 0 < B := by
        dsimp only [B]
        exact mul_pos (mul_pos hβ (sq_pos_of_ne_zero hw_ne)) (sq_pos_of_pos hE_pos)
      have hsB : Real.sqrt B = Real.sqrt (beta θ δ) * |w| * E := by
        dsimp only [B]
        rw [Real.sqrt_mul (by positivity), Real.sqrt_mul hβ.le, Real.sqrt_sq_eq_abs,
          Real.sqrt_sq hE_pos.le]
      have hψ_id : ψd d w = sFun w * (Real.sqrt B / Real.sqrt (alpha θ δ + B)) := by
        dsimp only [ψd, sFun]
        rw [rhoStar_def, Real.sqrt_div hα.le, hE2, show beta θ δ * w ^ 2 * E ^ 2 = B from rfl,
          hsB]
        have hsβ : Real.sqrt (beta θ δ) ≠ 0 := (Real.sqrt_pos.mpr hβ).ne'
        have hsAB : Real.sqrt (alpha θ δ + B) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
        calc Real.sqrt (alpha θ δ) * w * E / Real.sqrt (alpha θ δ + B)
            = Real.sqrt (alpha θ δ) * ((SignType.sign w : ℝ) * |w|) * E /
                Real.sqrt (alpha θ δ + B) := by rw [sign_mul_abs_eq]
          _ = Real.sqrt (alpha θ δ) / Real.sqrt (beta θ δ) * (SignType.sign w : ℝ) *
                (Real.sqrt (beta θ δ) * |w| * E / Real.sqrt (alpha θ δ + B)) := by
                field_simp [hsβ, hsAB]
      have hsign_abs : |(SignType.sign w : ℝ)| = 1 := by
        rcases lt_or_gt_of_ne hw_ne with hlt | hgt'
        · simp [sign_neg hlt]
        · simp [sign_pos hgt']
      have h1sub : |Real.sqrt B / Real.sqrt (alpha θ δ + B) - 1| ≤
          Real.sqrt (alpha θ δ) / Real.sqrt B := by
        have hsAB_pos : 0 < Real.sqrt (alpha θ δ + B) := Real.sqrt_pos.mpr (by positivity)
        have hsB_pos : 0 < Real.sqrt B := Real.sqrt_pos.mpr hB_pos
        have hsB_le : Real.sqrt B ≤ Real.sqrt (alpha θ δ + B) :=
          Real.sqrt_le_sqrt (by linarith)
        have hdiv_le1 : Real.sqrt B / Real.sqrt (alpha θ δ + B) ≤ 1 :=
          (div_le_one hsAB_pos).mpr hsB_le
        have hsub_sqrt : Real.sqrt (alpha θ δ + B) - Real.sqrt B ≤ Real.sqrt (alpha θ δ) := by
          have hsq : (Real.sqrt B + Real.sqrt (alpha θ δ)) ^ 2 ≥ alpha θ δ + B := by
            nlinarith [Real.sq_sqrt hB_pos.le, Real.sq_sqrt hα.le,
              mul_nonneg hsB_pos.le (Real.sqrt_nonneg (alpha θ δ))]
          linarith [Real.sqrt_le_iff.mpr ⟨by positivity, hsq⟩]
        rw [abs_of_nonpos (by linarith), neg_sub, one_sub_div hsAB_pos.ne']
        calc (Real.sqrt (alpha θ δ + B) - Real.sqrt B) / Real.sqrt (alpha θ δ + B)
            ≤ Real.sqrt (alpha θ δ) / Real.sqrt (alpha θ δ + B) :=
              div_le_div_of_nonneg_right hsub_sqrt hsAB_pos.le
          _ ≤ Real.sqrt (alpha θ δ) / Real.sqrt B :=
              div_le_div_of_nonneg_left (Real.sqrt_nonneg _) hsB_pos hsB_le
      have hdiff_le : |ψd d w - sFun w| ≤
          (rhoStar θ δ ^ 2 / δ₀) * Real.exp (-(alpha θ δ * t d)) := by
        rw [hψ_id, show sFun w * (Real.sqrt B / Real.sqrt (alpha θ δ + B)) - sFun w =
          sFun w * (Real.sqrt B / Real.sqrt (alpha θ δ + B) - 1) by ring, abs_mul]
        have hsFun_abs : |sFun w| = rhoStar θ δ := by
          dsimp only [sFun]; rw [abs_mul, abs_of_pos hρs_pos, hsign_abs, mul_one]
        rw [hsFun_abs]
        calc rhoStar θ δ * |Real.sqrt B / Real.sqrt (alpha θ δ + B) - 1|
            ≤ rhoStar θ δ * (Real.sqrt (alpha θ δ) / Real.sqrt B) :=
              mul_le_mul_of_nonneg_left h1sub hρs_pos.le
          _ = (rhoStar θ δ * Real.sqrt (alpha θ δ) / Real.sqrt (beta θ δ)) / (|w| * E) := by
              rw [hsB]; ring
          _ = rhoStar θ δ ^ 2 / (|w| * E) := by
              congr 1
              rw [rhoStar_sq hθ hδ hδ2.le, rhoStar_def, Real.sqrt_div hα.le]
              have hsβ : Real.sqrt (beta θ δ) ≠ 0 := (Real.sqrt_pos.mpr hβ).ne'
              field_simp [hsβ]; rw [Real.sq_sqrt hα.le, Real.sq_sqrt hβ.le, mul_comm]
          _ ≤ rhoStar θ δ ^ 2 / (δ₀ * E) :=
              div_le_div_of_nonneg_left (sq_nonneg _) (mul_pos hδ₀_pos hE_pos)
                (mul_le_mul_of_nonneg_right hgt.le hE_pos.le)
          _ = (rhoStar θ δ ^ 2 / δ₀) * Real.exp (-(alpha θ δ * t d)) := by
              dsimp only [E]; rw [Real.exp_neg]; ring
      linarith
    have hmeas_le : (P d).real {ω | ε < |ψd d (W d ω) - sFun (W d ω) - 0|} ≤
        ((P d).map (W d)).real (Set.Icc (-δ₀) δ₀) := by
      simp_rw [measureReal_def]
      rw [Measure.map_apply_of_aemeasurable (hW_dist.forall_aemeasurable d) measurableSet_Icc]
      simp_rw [← measureReal_def]
      exact measureReal_mono hsub
    have h0 := hanti_d 0
    change ((P d).map (W d)).real (Set.Icc (0 - δ₀) (0 + δ₀)) < η' at h0
    rw [zero_sub, zero_add] at h0
    rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
    exact hmeas_le.trans_lt h0
  have hsum := hpartA.add hpartB
  rw [add_zero] at hsum
  rw [tendstoInProb_iff] at hsum ⊢
  intro ε hε
  refine (hsum ε hε).congr fun d ↦ ?_
  congr 1; ext ω; simp only [Set.mem_ofPred_eq]; dsimp only [ρ, n₁]; ring_nf

/-- Signed Rademacher limit at the upper-critical boundary (`sections/proofs.tex:483-488`) under
slow divergence $t_d \le \log\log d$: $\rho_{n_+} \stackrel{d}{\to} \rho_* \mathrm{sign}(G)$ for
$G \sim \mathcal{N}(0, 1)$. -/
theorem lemma_critical_upper_boundary_signed {θ δ : ℝ} (hθ : 0 < θ) (hδ : 0 < δ)
    (hδ2 : δ < 2 * θ ^ 2) {t : ℕ → ℝ} (ht_top : Tendsto t atTop atTop)
    (ht_log : Tendsto (fun d : ℕ ↦ t d / Real.log (d : ℝ)) atTop (𝓝 0))
    (ht_slow : ∀ᶠ d : ℕ in atTop, t d ≤ Real.log (Real.log (d : ℝ)))
    {Ω : {d : ℕ // 2 ≤ d} → Type u} [∀ d, MeasurableSpace (Ω d)]
    {P : ∀ d, Measure (Ω d)} [∀ d, IsProbabilityMeasure (P d)]
    {v₀ : ∀ d : {d : ℕ // 2 ≤ d}, EuclideanSpace ℝ (Fin d)} (hv₀ : ∀ d, ‖v₀ d‖ = 1)
    {vHat₀ : ∀ d : {d : ℕ // 2 ≤ d}, Ω d → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1}
    (hvHat₀_meas : ∀ d, Measurable (vHat₀ d))
    (hvHat₀_law : ∀ d, HasLaw (vHat₀ d) (uniformSphereMeasure (EuclideanSpace ℝ (Fin d))) (P d))
    {X : ∀ d : {d : ℕ // 2 ≤ d}, ℕ → Ω d → EuclideanSpace ℝ (Fin d)}
    (hX_meas : ∀ d j, Measurable (X d j))
    (hX_indep : ∀ d, iIndepFun (X d) (P d))
    (hv₀_indep : ∀ d, IndepFun (vHat₀ d) (fun ω j ↦ X d j ω) (P d))
    (hX_law : ∀ d j, HasLaw (X d j) (multivariateGaussian 0 (spikedCov θ (v₀ d))) (P d))
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {G : Ω' → ℝ} (hG : HasLaw G (gaussianReal 0 1) P') :
    TendstoInDistribution
      (fun (d : {d : ℕ // 2 ≤ d}) ω ↦
        ojaOverlap δ (v₀ d) (vHat₀ d ω) (fun j ↦ X d j ω) (upperCriticalIndex θ δ t d))
      atTop (fun ω' ↦ rhoStar θ δ * (SignType.sign (G ω') : ℝ)) P P' := by
  simpa only [Bool.false_eq_true, ↓reduceIte] using
    variant_critical_upper_boundary_slow false hθ hδ hδ2 ht_top ht_log ht_slow hv₀ hvHat₀_meas
      hvHat₀_law hX_meas hX_indep hv₀_indep hX_law hG

/-- Spherical Oja counterpart of `lemma_critical_upper_boundary_signed`:
$\rho_{n_+}^{\mathrm{sph}} \stackrel{d}{\to} \rho_* \mathrm{sign}(G)$. -/
theorem spherical_critical_upper_boundary_signed {θ δ : ℝ} (hθ : 0 < θ) (hδ : 0 < δ)
    (hδ2 : δ < 2 * θ ^ 2) {t : ℕ → ℝ} (ht_top : Tendsto t atTop atTop)
    (ht_log : Tendsto (fun d : ℕ ↦ t d / Real.log (d : ℝ)) atTop (𝓝 0))
    (ht_slow : ∀ᶠ d : ℕ in atTop, t d ≤ Real.log (Real.log (d : ℝ)))
    {Ω : {d : ℕ // 2 ≤ d} → Type u} [∀ d, MeasurableSpace (Ω d)]
    {P : ∀ d, Measure (Ω d)} [∀ d, IsProbabilityMeasure (P d)]
    {v₀ : ∀ d : {d : ℕ // 2 ≤ d}, EuclideanSpace ℝ (Fin d)} (hv₀ : ∀ d, ‖v₀ d‖ = 1)
    {vHat₀ : ∀ d : {d : ℕ // 2 ≤ d}, Ω d → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1}
    (hvHat₀_meas : ∀ d, Measurable (vHat₀ d))
    (hvHat₀_law : ∀ d, HasLaw (vHat₀ d) (uniformSphereMeasure (EuclideanSpace ℝ (Fin d))) (P d))
    {X : ∀ d : {d : ℕ // 2 ≤ d}, ℕ → Ω d → EuclideanSpace ℝ (Fin d)}
    (hX_meas : ∀ d j, Measurable (X d j))
    (hX_indep : ∀ d, iIndepFun (X d) (P d))
    (hv₀_indep : ∀ d, IndepFun (vHat₀ d) (fun ω j ↦ X d j ω) (P d))
    (hX_law : ∀ d j, HasLaw (X d j) (multivariateGaussian 0 (spikedCov θ (v₀ d))) (P d))
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {G : Ω' → ℝ} (hG : HasLaw G (gaussianReal 0 1) P') :
    TendstoInDistribution
      (fun (d : {d : ℕ // 2 ≤ d}) ω ↦
        sphericalOjaOverlap δ (v₀ d) (vHat₀ d ω) (fun j ↦ X d j ω) (upperCriticalIndex θ δ t d))
      atTop (fun ω' ↦ rhoStar θ δ * (SignType.sign (G ω') : ℝ)) P P' := by
  simpa only [↓reduceIte] using
    variant_critical_upper_boundary_slow true hθ hδ hδ2 ht_top ht_log ht_slow hv₀ hvHat₀_meas
      hvHat₀_law hX_meas hX_indep hv₀_indep hX_law hG

private lemma variant_critical_upper_boundary (sph : Bool) {θ δ : ℝ}
    (hθ : 0 < θ) (hδ : 0 < δ) (hδ2 : δ < 2 * θ ^ 2)
    {t : ℕ → ℝ} (ht_top : Tendsto t atTop atTop)
    (ht_log : Tendsto (fun d : ℕ ↦ t d / Real.log (d : ℝ)) atTop (𝓝 0))
    {Ω : {d : ℕ // 2 ≤ d} → Type u} [∀ d, MeasurableSpace (Ω d)]
    {P : ∀ d, Measure (Ω d)} [∀ d, IsProbabilityMeasure (P d)]
    {v₀ : ∀ d : {d : ℕ // 2 ≤ d}, EuclideanSpace ℝ (Fin d)} (hv₀ : ∀ d, ‖v₀ d‖ = 1)
    {vHat₀ : ∀ d : {d : ℕ // 2 ≤ d}, Ω d → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1}
    (hvHat₀_meas : ∀ d, Measurable (vHat₀ d))
    (hvHat₀_law : ∀ d, HasLaw (vHat₀ d) (uniformSphereMeasure (EuclideanSpace ℝ (Fin d))) (P d))
    {X : ∀ d : {d : ℕ // 2 ≤ d}, ℕ → Ω d → EuclideanSpace ℝ (Fin d)}
    (hX_meas : ∀ d j, Measurable (X d j))
    (hX_indep : ∀ d, iIndepFun (X d) (P d))
    (hv₀_indep : ∀ d, IndepFun (vHat₀ d) (fun ω j ↦ X d j ω) (P d))
    (hX_law : ∀ d j, HasLaw (X d j) (multivariateGaussian 0 (spikedCov θ (v₀ d))) (P d)) :
    TendstoInProb P
      (fun (d : {d : ℕ // 2 ≤ d}) ω ↦
        |if sph then sphericalOjaOverlap δ (v₀ d) (vHat₀ d ω) (fun j ↦ X d j ω)
            (upperCriticalIndex θ δ t d)
         else ojaOverlap δ (v₀ d) (vHat₀ d ω) (fun j ↦ X d j ω) (upperCriticalIndex θ δ t d)|)
      atTop (rhoStar θ δ) := by
  have hρs_pos : 0 < rhoStar θ δ := rhoStar_pos hθ hδ hδ2
  have hρs_le : rhoStar θ δ ≤ 1 := (rhoStar_lt_one hθ hδ).le
  let ll : ℕ → ℝ := fun d ↦ Real.log (Real.log (d : ℝ))
  let tTilde : ℕ → ℝ := fun d ↦ min (t d) (ll d)
  have hll_top : Tendsto ll atTop atTop :=
    Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have hll_log : Tendsto (fun d : ℕ ↦ ll d / Real.log (d : ℝ)) atTop (𝓝 0) := by
    have hb : Tendsto (fun y : ℝ ↦ Real.log y / y) atTop (𝓝 0) :=
      ((isLittleO_log_rpow_atTop one_pos).tendsto_div_nhds_zero).congr fun y ↦ by rw [Real.rpow_one]
    exact (hb.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)).congr fun _ ↦ rfl
  have htTilde_top : Tendsto tTilde atTop atTop :=
    Filter.tendsto_atTop.mpr fun b ↦ (Filter.tendsto_atTop.mp ht_top b).mp
      ((Filter.tendsto_atTop.mp hll_top b).mono fun _ h1 h2 ↦ le_min h2 h1)
  have htTilde_log : Tendsto (fun d : ℕ ↦ tTilde d / Real.log (d : ℝ)) atTop (𝓝 0) := by
    refine squeeze_zero' ?_ ?_ ht_log
    · filter_upwards [htTilde_top.eventually_ge_atTop 0, eventually_ge_atTop 2] with d hnn hd2
      exact div_nonneg hnn (Real.log_nonneg (by exact_mod_cast (show 1 ≤ d by omega)))
    · filter_upwards [eventually_ge_atTop 2] with d hd2
      exact div_le_div_of_nonneg_right (min_le_left _ _)
        (Real.log_nonneg (by exact_mod_cast (show 1 ≤ d by omega)))
  have hslow_dist := variant_critical_upper_boundary_slow sph hθ hδ hδ2 htTilde_top htTilde_log
    (Eventually.of_forall fun _ ↦ min_le_right _ _) hv₀ hvHat₀_meas hvHat₀_law hX_meas hX_indep
    hv₀_indep hX_law (HasLaw.id (μ := gaussianReal 0 1))
  have hG_ne0 : ∀ᵐ x : ℝ ∂gaussianReal 0 1, x ≠ 0 := by
    rw [ae_iff]
    have : NullSingletonClass (gaussianReal 0 1) :=
      nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero
    simp
  have habs_dist : TendstoInDistribution
      (fun (d : {d : ℕ // 2 ≤ d}) ω ↦
        |if sph then sphericalOjaOverlap δ (v₀ d) (vHat₀ d ω) (fun j ↦ X d j ω)
            (upperCriticalIndex θ δ tTilde d)
         else ojaOverlap δ (v₀ d) (vHat₀ d ω) (fun j ↦ X d j ω)
            (upperCriticalIndex θ δ tTilde d)|)
      atTop (fun _ : ℝ ↦ rhoStar θ δ) P (gaussianReal 0 1) := by
    refine (hslow_dist.continuous_comp continuous_abs).congr (fun _ ↦ EventuallyEq.rfl) ?_
    filter_upwards [hG_ne0] with x hx
    dsimp only [Function.comp_def, id_eq]
    rw [abs_mul, abs_of_pos hρs_pos]
    rcases lt_or_gt_of_ne hx with hlt | hgt
    · simp [sign_neg hlt]
    · simp [sign_pos hgt]
  have habs_prob : TendstoInProb P
      (fun (d : {d : ℕ // 2 ≤ d}) ω ↦
        |if sph then sphericalOjaOverlap δ (v₀ d) (vHat₀ d ω) (fun j ↦ X d j ω)
            (upperCriticalIndex θ δ tTilde d)
         else ojaOverlap δ (v₀ d) (vHat₀ d ω) (fun j ↦ X d j ω)
            (upperCriticalIndex θ δ tTilde d)|)
      atTop (rhoStar θ δ) :=
    tendstoInProb_of_tendstoInDistribution_const habs_dist
  let ρ : ∀ d : {d : ℕ // 2 ≤ d}, ℕ → Ω d → ℝ := fun d k ω ↦
    if sph then sphericalOjaOverlap δ (v₀ d) (vHat₀ d ω) (fun j ↦ X d j ω) k
    else ojaOverlap δ (v₀ d) (vHat₀ d ω) (fun j ↦ X d j ω) k
  have hρ_le1 : ∀ d m ω, |ρ d m ω| ≤ 1 := fun d m ω ↦ by
    cases sph
    · simpa only [ρ, Bool.false_eq_true, ↓reduceIte] using abs_ojaOverlap_le_one δ (hv₀ d) _ _ m
    · simpa only [ρ, ↓reduceIte] using abs_sphericalOjaOverlap_le_one δ (hv₀ d) _ _ m
  have hL2_tilde : Tendsto
      (fun d : {d : ℕ // 2 ≤ d} ↦
        ∫ ω, (ρ d (upperCriticalIndex θ δ tTilde d) ω ^ 2 - rhoStar θ δ ^ 2) ^ 2 ∂P d)
      atTop (𝓝 0) :=
    tendsto_integral_sq_sq_sub_of_tendstoInProb_abs hρs_pos.le hρs_le
      (fun d ↦ measurable_variant_overlap' sph δ (v₀ d) (hvHat₀_meas d) (hX_meas d) _)
      (fun d ω ↦ hρ_le1 d _ ω) habs_prob
  have hdrift_ex : ∃ C > 0, ∀ d : {d : ℕ // 2 ≤ d}, ∀ {l k : ℕ}, l ≤ k →
      ∫ ω, (ρ d k ω ^ 2 - rhoStar θ δ ^ 2) ^ 2 ∂P d ≤
        ∫ ω, (ρ d l ω ^ 2 - rhoStar θ δ ^ 2) ^ 2 ∂P d +
          C * ((k - l : ℕ) : ℝ) / (d : ℝ) ^ 2 := by
    cases sph
    · obtain ⟨C, hC_pos, hC⟩ := oja_supercritical_energy_drift.{u} hθ hδ hδ2
      exact ⟨C, hC_pos, fun d {l k} hlk ↦ by
        simpa only [ρ, Bool.false_eq_true, ↓reduceIte] using
          hC d.2 (hv₀ d) (hvHat₀_meas d) (hX_meas d) (hX_indep d) (hv₀_indep d) (hX_law d) hlk⟩
    · obtain ⟨C, hC_pos, hC⟩ := spherical_supercritical_energy_drift.{u} hθ hδ hδ2
      exact ⟨C, hC_pos, fun d {l k} hlk ↦ by
        simpa only [ρ, ↓reduceIte] using
          hC d.2 (hv₀ d) (hvHat₀_meas d) (hX_meas d) (hX_indep d) (hv₀_indep d) (hX_law d) hlk⟩
  obtain ⟨C, hC_pos, hdrift⟩ := hdrift_ex
  refine tendstoInProb_abs_of_tendsto_integral_sq_sq_sub hρs_pos hρs_le
    (fun d ↦ measurable_variant_overlap' sph δ (v₀ d) (hvHat₀_meas d) (hX_meas d) _)
    (fun d ω ↦ hρ_le1 d _ ω) ?_
  have hrem_zero : Tendsto (fun d : {d : ℕ // 2 ≤ d} ↦
      C * ((t d / Real.log (d : ℝ)) * (Real.log (d : ℝ) / (d : ℝ)) + 2 / (d : ℝ) ^ 2))
      atTop (𝓝 0) := by
    have ht_div : Tendsto (fun d : {d : ℕ // 2 ≤ d} ↦ t d / Real.log (d : ℝ)) atTop (𝓝 0) :=
      (ht_log.comp tendsto_coe_dim_atTop).congr fun _ ↦ rfl
    have hlog_div : Tendsto (fun d : {d : ℕ // 2 ≤ d} ↦ Real.log (d : ℝ) / (d : ℝ))
        atTop (𝓝 0) :=
      ((((isLittleO_log_rpow_atTop one_pos).tendsto_div_nhds_zero.comp
        tendsto_natCast_atTop_atTop).comp tendsto_coe_dim_atTop).congr fun _ ↦ by
          simp only [Function.comp_apply, Real.rpow_one])
    have h2_div : Tendsto (fun d : {d : ℕ // 2 ≤ d} ↦ 2 / (d : ℝ) ^ 2) atTop (𝓝 0) := by
      have hd2 : Tendsto (fun d : {d : ℕ // 2 ≤ d} ↦ (d : ℝ) ^ 2) atTop atTop :=
        ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp
          (tendsto_natCast_atTop_atTop.comp tendsto_coe_dim_atTop)).congr fun _ ↦ rfl
      exact (tendsto_const_nhds (x := (2 : ℝ))).div_atTop hd2
    have hsum : Tendsto (fun d : {d : ℕ // 2 ≤ d} ↦
        (t d / Real.log (d : ℝ)) * (Real.log (d : ℝ) / (d : ℝ)) + 2 / (d : ℝ) ^ 2)
        atTop (𝓝 0) := by
      simpa using (ht_div.mul hlog_div).add h2_div
    simpa only [mul_zero] using hsum.const_mul C
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
    ?_ (by simpa only [add_zero] using hL2_tilde.add hrem_zero)
  have hn_t := tendsto_upperCriticalIndex_abs_sub_le hδ hδ2 (ht_top.eventually_ge_atTop 0)
  have hn_tt := tendsto_upperCriticalIndex_abs_sub_le hδ hδ2 (htTilde_top.eventually_ge_atTop 0)
  filter_upwards [tendsto_coe_dim_atTop.eventually hn_t,
    tendsto_coe_dim_atTop.eventually hn_tt,
    tendsto_coe_dim_atTop.eventually (htTilde_top.eventually_ge_atTop 0)] with d hnt hntt htt0
  change |(upperCriticalIndex θ δ t d : ℝ) -
    (gammaStar θ δ * (d : ℝ) * Real.log (d : ℝ) + t d * (d : ℝ))| ≤ 1 at hnt
  change |(upperCriticalIndex θ δ tTilde d : ℝ) -
    (gammaStar θ δ * (d : ℝ) * Real.log (d : ℝ) + tTilde d * (d : ℝ))| ≤ 1 at hntt
  change 0 ≤ tTilde d at htt0
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < (d : ℕ))
  have hlog_pos : 0 < Real.log (d : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < (d : ℕ)))
  have hle_idx : upperCriticalIndex θ δ tTilde d ≤ upperCriticalIndex θ δ t d := by
    rw [upperCriticalIndex_def, upperCriticalIndex_def]
    exact Nat.floor_mono
      (add_le_add_right (mul_le_mul_of_nonneg_right (min_le_left _ _) hd_pos.le) _)
  have hsub_le : ((upperCriticalIndex θ δ t d - upperCriticalIndex θ δ tTilde d : ℕ) : ℝ) ≤
      t d * (d : ℝ) + 2 := by
    rw [Nat.cast_sub hle_idx]
    nlinarith [(abs_le.mp hnt).2, (abs_le.mp hntt).1]
  have hdiv_le : C * ((upperCriticalIndex θ δ t d - upperCriticalIndex θ δ tTilde d : ℕ) : ℝ) /
      (d : ℝ) ^ 2 ≤
      C * ((t d / Real.log (d : ℝ)) * (Real.log (d : ℝ) / (d : ℝ)) + 2 / (d : ℝ) ^ 2) := by
    calc C * ((upperCriticalIndex θ δ t d - upperCriticalIndex θ δ tTilde d : ℕ) : ℝ) /
            (d : ℝ) ^ 2
        ≤ C * (t d * (d : ℝ) + 2) / (d : ℝ) ^ 2 := by gcongr
      _ = C * ((t d / Real.log (d : ℝ)) * (Real.log (d : ℝ) / (d : ℝ)) + 2 / (d : ℝ) ^ 2) := by
          field_simp [hd_pos.ne', hlog_pos.ne']
  exact (hdrift d hle_idx).trans (add_le_add_right hdiv_le _)

/-- Formalization of `lemma:critical_upper_boundary` (`sections/proofs.tex:473-478`): for any
$t_d \to \infty$ with $t_d / \log d \to 0$ and $n_+ = \lfloor \gamma_* d \log d + t_d d \rfloor$,
$|\rho_{n_+}| \stackrel{p}{\to} \rho_*$. -/
theorem lemma_critical_upper_boundary {θ δ : ℝ} (hθ : 0 < θ) (hδ : 0 < δ) (hδ2 : δ < 2 * θ ^ 2)
    {t : ℕ → ℝ} (ht_top : Tendsto t atTop atTop)
    (ht_log : Tendsto (fun d : ℕ ↦ t d / Real.log (d : ℝ)) atTop (𝓝 0))
    {Ω : {d : ℕ // 2 ≤ d} → Type u} [∀ d, MeasurableSpace (Ω d)]
    {P : ∀ d, Measure (Ω d)} [∀ d, IsProbabilityMeasure (P d)]
    {v₀ : ∀ d : {d : ℕ // 2 ≤ d}, EuclideanSpace ℝ (Fin d)} (hv₀ : ∀ d, ‖v₀ d‖ = 1)
    {vHat₀ : ∀ d : {d : ℕ // 2 ≤ d}, Ω d → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1}
    (hvHat₀_meas : ∀ d, Measurable (vHat₀ d))
    (hvHat₀_law : ∀ d, HasLaw (vHat₀ d) (uniformSphereMeasure (EuclideanSpace ℝ (Fin d))) (P d))
    {X : ∀ d : {d : ℕ // 2 ≤ d}, ℕ → Ω d → EuclideanSpace ℝ (Fin d)}
    (hX_meas : ∀ d j, Measurable (X d j))
    (hX_indep : ∀ d, iIndepFun (X d) (P d))
    (hv₀_indep : ∀ d, IndepFun (vHat₀ d) (fun ω j ↦ X d j ω) (P d))
    (hX_law : ∀ d j, HasLaw (X d j) (multivariateGaussian 0 (spikedCov θ (v₀ d))) (P d)) :
    TendstoInProb P
      (fun (d : {d : ℕ // 2 ≤ d}) ω ↦
        |ojaOverlap δ (v₀ d) (vHat₀ d ω) (fun j ↦ X d j ω) (upperCriticalIndex θ δ t d)|)
      atTop (rhoStar θ δ) := by
  simpa only [Bool.false_eq_true, ↓reduceIte] using
    variant_critical_upper_boundary false hθ hδ hδ2 ht_top ht_log hv₀ hvHat₀_meas hvHat₀_law
      hX_meas hX_indep hv₀_indep hX_law

/-- Literal $|\rho_*|$ phrasing of `lemma:critical_upper_boundary`
(`sections/proofs.tex:476`: $|\rho_{n_+}| \stackrel{p}{\to} |\rho_*|$). -/
theorem lemma_critical_upper_boundary_abs {θ δ : ℝ} (hθ : 0 < θ) (hδ : 0 < δ)
    (hδ2 : δ < 2 * θ ^ 2) {t : ℕ → ℝ} (ht_top : Tendsto t atTop atTop)
    (ht_log : Tendsto (fun d : ℕ ↦ t d / Real.log (d : ℝ)) atTop (𝓝 0))
    {Ω : {d : ℕ // 2 ≤ d} → Type u} [∀ d, MeasurableSpace (Ω d)]
    {P : ∀ d, Measure (Ω d)} [∀ d, IsProbabilityMeasure (P d)]
    {v₀ : ∀ d : {d : ℕ // 2 ≤ d}, EuclideanSpace ℝ (Fin d)} (hv₀ : ∀ d, ‖v₀ d‖ = 1)
    {vHat₀ : ∀ d : {d : ℕ // 2 ≤ d}, Ω d → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1}
    (hvHat₀_meas : ∀ d, Measurable (vHat₀ d))
    (hvHat₀_law : ∀ d, HasLaw (vHat₀ d) (uniformSphereMeasure (EuclideanSpace ℝ (Fin d))) (P d))
    {X : ∀ d : {d : ℕ // 2 ≤ d}, ℕ → Ω d → EuclideanSpace ℝ (Fin d)}
    (hX_meas : ∀ d j, Measurable (X d j))
    (hX_indep : ∀ d, iIndepFun (X d) (P d))
    (hv₀_indep : ∀ d, IndepFun (vHat₀ d) (fun ω j ↦ X d j ω) (P d))
    (hX_law : ∀ d j, HasLaw (X d j) (multivariateGaussian 0 (spikedCov θ (v₀ d))) (P d)) :
    TendstoInProb P
      (fun (d : {d : ℕ // 2 ≤ d}) ω ↦
        |ojaOverlap δ (v₀ d) (vHat₀ d ω) (fun j ↦ X d j ω) (upperCriticalIndex θ δ t d)|)
      atTop |rhoStar θ δ| := by
  rw [abs_of_pos (rhoStar_pos hθ hδ hδ2)]
  exact lemma_critical_upper_boundary hθ hδ hδ2 ht_top ht_log hv₀ hvHat₀_meas hvHat₀_law hX_meas
    hX_indep hv₀_indep hX_law

/-- Spherical Oja counterpart of `lemma:critical_upper_boundary`:
$|\rho_{n_+}^{\mathrm{sph}}| \stackrel{p}{\to} \rho_*$. -/
theorem spherical_critical_upper_boundary {θ δ : ℝ} (hθ : 0 < θ) (hδ : 0 < δ)
    (hδ2 : δ < 2 * θ ^ 2) {t : ℕ → ℝ} (ht_top : Tendsto t atTop atTop)
    (ht_log : Tendsto (fun d : ℕ ↦ t d / Real.log (d : ℝ)) atTop (𝓝 0))
    {Ω : {d : ℕ // 2 ≤ d} → Type u} [∀ d, MeasurableSpace (Ω d)]
    {P : ∀ d, Measure (Ω d)} [∀ d, IsProbabilityMeasure (P d)]
    {v₀ : ∀ d : {d : ℕ // 2 ≤ d}, EuclideanSpace ℝ (Fin d)} (hv₀ : ∀ d, ‖v₀ d‖ = 1)
    {vHat₀ : ∀ d : {d : ℕ // 2 ≤ d}, Ω d → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1}
    (hvHat₀_meas : ∀ d, Measurable (vHat₀ d))
    (hvHat₀_law : ∀ d, HasLaw (vHat₀ d) (uniformSphereMeasure (EuclideanSpace ℝ (Fin d))) (P d))
    {X : ∀ d : {d : ℕ // 2 ≤ d}, ℕ → Ω d → EuclideanSpace ℝ (Fin d)}
    (hX_meas : ∀ d j, Measurable (X d j))
    (hX_indep : ∀ d, iIndepFun (X d) (P d))
    (hv₀_indep : ∀ d, IndepFun (vHat₀ d) (fun ω j ↦ X d j ω) (P d))
    (hX_law : ∀ d j, HasLaw (X d j) (multivariateGaussian 0 (spikedCov θ (v₀ d))) (P d)) :
    TendstoInProb P
      (fun (d : {d : ℕ // 2 ≤ d}) ω ↦
        |sphericalOjaOverlap δ (v₀ d) (vHat₀ d ω) (fun j ↦ X d j ω)
          (upperCriticalIndex θ δ t d)|)
      atTop (rhoStar θ δ) := by
  simpa only [↓reduceIte] using
    variant_critical_upper_boundary true hθ hδ hδ2 ht_top ht_log hv₀ hvHat₀_meas hvHat₀_law
      hX_meas hX_indep hv₀_indep hX_law

/-! ### 3. Supercritical Phase (`thm:supercritical`) and Spherical Oja (`thm:BAGJ`) -/

private lemma variant_supercritical (sph : Bool) {θ δ γ : ℝ} (hθ : 0 < θ) (hδ : 0 < δ)
    (hδ2 : δ < 2 * θ ^ 2) (hγ_gt : gammaStar θ δ < γ)
    {Ω : {d : ℕ // 2 ≤ d} → Type u} [∀ d, MeasurableSpace (Ω d)]
    {P : ∀ d, Measure (Ω d)} [∀ d, IsProbabilityMeasure (P d)]
    {v₀ : ∀ d : {d : ℕ // 2 ≤ d}, EuclideanSpace ℝ (Fin d)} (hv₀ : ∀ d, ‖v₀ d‖ = 1)
    {vHat₀ : ∀ d : {d : ℕ // 2 ≤ d}, Ω d → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1}
    (hvHat₀_meas : ∀ d, Measurable (vHat₀ d))
    (hvHat₀_law : ∀ d, HasLaw (vHat₀ d) (uniformSphereMeasure (EuclideanSpace ℝ (Fin d))) (P d))
    {X : ∀ d : {d : ℕ // 2 ≤ d}, ℕ → Ω d → EuclideanSpace ℝ (Fin d)}
    (hX_meas : ∀ d j, Measurable (X d j))
    (hX_indep : ∀ d, iIndepFun (X d) (P d))
    (hv₀_indep : ∀ d, IndepFun (vHat₀ d) (fun ω j ↦ X d j ω) (P d))
    (hX_law : ∀ d j, HasLaw (X d j) (multivariateGaussian 0 (spikedCov θ (v₀ d))) (P d))
    {n : ℕ → ℕ}
    (hγ : Tendsto (fun d : ℕ ↦ (n d : ℝ) / ((d : ℝ) * Real.log (d : ℝ))) atTop (𝓝 γ)) :
    TendstoInProb P
      (fun (d : {d : ℕ // 2 ≤ d}) ω ↦
        |if sph then sphericalOjaOverlap δ (v₀ d) (vHat₀ d ω) (fun j ↦ X d j ω) (n d)
         else ojaOverlap δ (v₀ d) (vHat₀ d ω) (fun j ↦ X d j ω) (n d)|)
      atTop (rhoStar θ δ) := by
  have hρs_pos : 0 < rhoStar θ δ := rhoStar_pos hθ hδ hδ2
  have hρs_le : rhoStar θ δ ≤ 1 := (rhoStar_lt_one hθ hδ).le
  let ll : ℕ → ℝ := fun d ↦ Real.log (Real.log (d : ℝ))
  let nPlus : ℕ → ℕ := upperCriticalIndex θ δ ll
  have hll_top : Tendsto ll atTop atTop :=
    Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have hll_log : Tendsto (fun d : ℕ ↦ ll d / Real.log (d : ℝ)) atTop (𝓝 0) := by
    have hb : Tendsto (fun y : ℝ ↦ Real.log y / y) atTop (𝓝 0) :=
      ((isLittleO_log_rpow_atTop one_pos).tendsto_div_nhds_zero).congr fun y ↦ by rw [Real.rpow_one]
    exact (hb.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)).congr fun _ ↦ rfl
  let ρ : ∀ d : {d : ℕ // 2 ≤ d}, ℕ → Ω d → ℝ := fun d k ω ↦
    if sph then sphericalOjaOverlap δ (v₀ d) (vHat₀ d ω) (fun j ↦ X d j ω) k
    else ojaOverlap δ (v₀ d) (vHat₀ d ω) (fun j ↦ X d j ω) k
  have hρ_le1 : ∀ d m ω, |ρ d m ω| ≤ 1 := fun d m ω ↦ by
    cases sph
    · simpa only [ρ, Bool.false_eq_true, ↓reduceIte] using abs_ojaOverlap_le_one δ (hv₀ d) _ _ m
    · simpa only [ρ, ↓reduceIte] using abs_sphericalOjaOverlap_le_one δ (hv₀ d) _ _ m
  have hupper_prob := variant_critical_upper_boundary sph hθ hδ hδ2 hll_top hll_log hv₀
    hvHat₀_meas hvHat₀_law hX_meas hX_indep hv₀_indep hX_law
  have hL2_plus : Tendsto
      (fun d : {d : ℕ // 2 ≤ d} ↦ ∫ ω, (ρ d (nPlus d) ω ^ 2 - rhoStar θ δ ^ 2) ^ 2 ∂P d)
      atTop (𝓝 0) :=
    tendsto_integral_sq_sq_sub_of_tendstoInProb_abs hρs_pos.le hρs_le
      (fun d ↦ measurable_variant_overlap' sph δ (v₀ d) (hvHat₀_meas d) (hX_meas d) _)
      (fun d ω ↦ hρ_le1 d _ ω) hupper_prob
  have hdrift_ex : ∃ C > 0, ∀ d : {d : ℕ // 2 ≤ d}, ∀ {l k : ℕ}, l ≤ k →
      ∫ ω, (ρ d k ω ^ 2 - rhoStar θ δ ^ 2) ^ 2 ∂P d ≤
        ∫ ω, (ρ d l ω ^ 2 - rhoStar θ δ ^ 2) ^ 2 ∂P d +
          C * ((k - l : ℕ) : ℝ) / (d : ℝ) ^ 2 := by
    cases sph
    · obtain ⟨C, hC_pos, hC⟩ := oja_supercritical_energy_drift.{u} hθ hδ hδ2
      exact ⟨C, hC_pos, fun d {l k} hlk ↦ by
        simpa only [ρ, Bool.false_eq_true, ↓reduceIte] using
          hC d.2 (hv₀ d) (hvHat₀_meas d) (hX_meas d) (hX_indep d) (hv₀_indep d) (hX_law d) hlk⟩
    · obtain ⟨C, hC_pos, hC⟩ := spherical_supercritical_energy_drift.{u} hθ hδ hδ2
      exact ⟨C, hC_pos, fun d {l k} hlk ↦ by
        simpa only [ρ, ↓reduceIte] using
          hC d.2 (hv₀ d) (hvHat₀_meas d) (hX_meas d) (hX_indep d) (hv₀_indep d) (hX_law d) hlk⟩
  obtain ⟨C, hC_pos, hdrift⟩ := hdrift_ex
  refine tendstoInProb_abs_of_tendsto_integral_sq_sq_sub hρs_pos hρs_le
    (fun d ↦ measurable_variant_overlap' sph δ (v₀ d) (hvHat₀_meas d) (hX_meas d) _)
    (fun d ω ↦ hρ_le1 d _ ω) ?_
  have hrem_zero : Tendsto (fun d : {d : ℕ // 2 ≤ d} ↦
      C * (γ + 1) * (Real.log (d : ℝ) / (d : ℝ))) atTop (𝓝 0) := by
    have hlog_div : Tendsto (fun d : {d : ℕ // 2 ≤ d} ↦ Real.log (d : ℝ) / (d : ℝ))
        atTop (𝓝 0) :=
      ((((isLittleO_log_rpow_atTop one_pos).tendsto_div_nhds_zero.comp
        tendsto_natCast_atTop_atTop).comp tendsto_coe_dim_atTop).congr fun _ ↦ by
          simp only [Function.comp_apply, Real.rpow_one])
    simpa only [mul_zero] using hlog_div.const_mul (C * (γ + 1))
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
    ?_ (by simpa only [add_zero] using hL2_plus.add hrem_zero)
  set mid : ℝ := (gammaStar θ δ + γ) / 2
  have hmid_lt : mid < γ := by linarith [show mid = (gammaStar θ δ + γ) / 2 from rfl]
  have hγ_lt_up : γ < γ + 1 := by linarith
  have hll_small : ∀ᶠ d : ℕ in atTop, ll d / Real.log (d : ℝ) < (γ - gammaStar θ δ) / 2 :=
    (tendsto_order.mp hll_log).2 _ (by linarith)
  have hn_lo : ∀ᶠ d : ℕ in atTop, mid < (n d : ℝ) / ((d : ℝ) * Real.log (d : ℝ)) :=
    (tendsto_order.mp hγ).1 mid hmid_lt
  have hn_hi : ∀ᶠ d : ℕ in atTop, (n d : ℝ) / ((d : ℝ) * Real.log (d : ℝ)) < γ + 1 :=
    (tendsto_order.mp hγ).2 (γ + 1) hγ_lt_up
  have hnPlus_sub := tendsto_upperCriticalIndex_abs_sub_le hδ hδ2 (hll_top.eventually_ge_atTop 0)
  filter_upwards [tendsto_coe_dim_atTop.eventually hll_small,
    tendsto_coe_dim_atTop.eventually hn_lo,
    tendsto_coe_dim_atTop.eventually hn_hi,
    tendsto_coe_dim_atTop.eventually hnPlus_sub] with d hll_d hlo hhi hnp
  change ll d / Real.log (d : ℝ) < (γ - gammaStar θ δ) / 2 at hll_d
  change mid < (n d : ℝ) / ((d : ℝ) * Real.log (d : ℝ)) at hlo
  change (n d : ℝ) / ((d : ℝ) * Real.log (d : ℝ)) < γ + 1 at hhi
  change |(nPlus d : ℝ) - (gammaStar θ δ * (d : ℝ) * Real.log (d : ℝ) + ll d * (d : ℝ))| ≤ 1
    at hnp
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < (d : ℕ))
  have hlog_pos : 0 < Real.log (d : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < (d : ℕ)))
  have hdlog_pos : 0 < (d : ℝ) * Real.log (d : ℝ) := mul_pos hd_pos hlog_pos
  have hn_gt_mid : mid * ((d : ℝ) * Real.log (d : ℝ)) < (n d : ℝ) :=
    (lt_div_iff₀ hdlog_pos).mp hlo
  have hn_le_up : (n d : ℝ) ≤ (γ + 1) * ((d : ℝ) * Real.log (d : ℝ)) :=
    ((div_lt_iff₀ hdlog_pos).mp hhi).le
  have hll_lt : ll d < ((γ - gammaStar θ δ) / 2) * Real.log (d : ℝ) :=
    (div_lt_iff₀ hlog_pos).mp hll_d
  have hnPlus_le_mid : (nPlus d : ℝ) ≤ mid * ((d : ℝ) * Real.log (d : ℝ)) := by
    dsimp only [nPlus]; rw [upperCriticalIndex_def]
    set x := gammaStar θ δ * (d : ℝ) * Real.log (d : ℝ) + ll d * (d : ℝ)
    have hmid_pos : 0 < mid := by
      dsimp only [mid]; linarith [gammaStar_pos hδ hδ2]
    rcases le_or_gt 0 x with hx | hx
    · refine (Nat.floor_le hx).trans ?_
      dsimp only [x, mid]
      nlinarith [mul_lt_mul_of_pos_right hll_lt hd_pos]
    · rw [Nat.floor_of_nonpos hx.le, Nat.cast_zero]
      positivity
  have hle_n : nPlus d ≤ n d :=
    (Nat.cast_lt (α := ℝ).mp (hnPlus_le_mid.trans_lt hn_gt_mid)).le
  have hdiff_le_n : ((n d - nPlus d : ℕ) : ℝ) ≤ (n d : ℝ) := by
    exact_mod_cast Nat.sub_le (n d) (nPlus d)
  have hdiv_le : C * ((n d - nPlus d : ℕ) : ℝ) / (d : ℝ) ^ 2 ≤
      C * (γ + 1) * (Real.log (d : ℝ) / (d : ℝ)) := by
    calc C * ((n d - nPlus d : ℕ) : ℝ) / (d : ℝ) ^ 2
        ≤ C * (n d : ℝ) / (d : ℝ) ^ 2 := by gcongr
      _ ≤ C * ((γ + 1) * ((d : ℝ) * Real.log (d : ℝ))) / (d : ℝ) ^ 2 := by gcongr
      _ = C * (γ + 1) * (Real.log (d : ℝ) / (d : ℝ)) := by field_simp [hd_pos.ne']
  exact (hdrift d hle_n).trans (add_le_add_right hdiv_le _)

/-- Formalization of `thm:supercritical` (`sections/main_results.tex:103-108`): when $\alpha > 0$
and $n_d / (d \log d) \to \gamma > \gamma_*$, the ordinary Oja overlap satisfies
$|\rho_{n_d}| \stackrel{p}{\to} \rho_*$. -/
theorem thm_supercritical {θ δ γ : ℝ} (hθ : 0 < θ) (hδ : 0 < δ) (hδ2 : δ < 2 * θ ^ 2)
    (hγ_gt : gammaStar θ δ < γ) {Ω : {d : ℕ // 2 ≤ d} → Type u} [∀ d, MeasurableSpace (Ω d)]
    {P : ∀ d, Measure (Ω d)} [∀ d, IsProbabilityMeasure (P d)]
    {v₀ : ∀ d : {d : ℕ // 2 ≤ d}, EuclideanSpace ℝ (Fin d)} (hv₀ : ∀ d, ‖v₀ d‖ = 1)
    {vHat₀ : ∀ d : {d : ℕ // 2 ≤ d}, Ω d → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1}
    (hvHat₀_meas : ∀ d, Measurable (vHat₀ d))
    (hvHat₀_law : ∀ d, HasLaw (vHat₀ d) (uniformSphereMeasure (EuclideanSpace ℝ (Fin d))) (P d))
    {X : ∀ d : {d : ℕ // 2 ≤ d}, ℕ → Ω d → EuclideanSpace ℝ (Fin d)}
    (hX_meas : ∀ d j, Measurable (X d j))
    (hX_indep : ∀ d, iIndepFun (X d) (P d))
    (hv₀_indep : ∀ d, IndepFun (vHat₀ d) (fun ω j ↦ X d j ω) (P d))
    (hX_law : ∀ d j, HasLaw (X d j) (multivariateGaussian 0 (spikedCov θ (v₀ d))) (P d))
    {n : ℕ → ℕ}
    (hγ : Tendsto (fun d : ℕ ↦ (n d : ℝ) / ((d : ℝ) * Real.log (d : ℝ))) atTop (𝓝 γ)) :
    TendstoInProb P
      (fun (d : {d : ℕ // 2 ≤ d}) ω ↦
        |ojaOverlap δ (v₀ d) (vHat₀ d ω) (fun j ↦ X d j ω) (n d)|)
      atTop (rhoStar θ δ) := by
  simpa only [Bool.false_eq_true, ↓reduceIte] using
    variant_supercritical false hθ hδ hδ2 hγ_gt hv₀ hvHat₀_meas hvHat₀_law hX_meas hX_indep
      hv₀_indep hX_law hγ

/-- Spherical Oja supercritical phase (`thm:BAGJ`, supercritical clause): when $\alpha > 0$ and
$n_d / (d \log d) \to \gamma > \gamma_*$, $|\rho_{n_d}^{\mathrm{sph}}| \stackrel{p}{\to} \rho_*$. -/
theorem spherical_supercritical {θ δ γ : ℝ} (hθ : 0 < θ) (hδ : 0 < δ) (hδ2 : δ < 2 * θ ^ 2)
    (hγ_gt : gammaStar θ δ < γ) {Ω : {d : ℕ // 2 ≤ d} → Type u} [∀ d, MeasurableSpace (Ω d)]
    {P : ∀ d, Measure (Ω d)} [∀ d, IsProbabilityMeasure (P d)]
    {v₀ : ∀ d : {d : ℕ // 2 ≤ d}, EuclideanSpace ℝ (Fin d)} (hv₀ : ∀ d, ‖v₀ d‖ = 1)
    {vHat₀ : ∀ d : {d : ℕ // 2 ≤ d}, Ω d → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1}
    (hvHat₀_meas : ∀ d, Measurable (vHat₀ d))
    (hvHat₀_law : ∀ d, HasLaw (vHat₀ d) (uniformSphereMeasure (EuclideanSpace ℝ (Fin d))) (P d))
    {X : ∀ d : {d : ℕ // 2 ≤ d}, ℕ → Ω d → EuclideanSpace ℝ (Fin d)}
    (hX_meas : ∀ d j, Measurable (X d j))
    (hX_indep : ∀ d, iIndepFun (X d) (P d))
    (hv₀_indep : ∀ d, IndepFun (vHat₀ d) (fun ω j ↦ X d j ω) (P d))
    (hX_law : ∀ d j, HasLaw (X d j) (multivariateGaussian 0 (spikedCov θ (v₀ d))) (P d))
    {n : ℕ → ℕ}
    (hγ : Tendsto (fun d : ℕ ↦ (n d : ℝ) / ((d : ℝ) * Real.log (d : ℝ))) atTop (𝓝 γ)) :
    TendstoInProb P
      (fun (d : {d : ℕ // 2 ≤ d}) ω ↦
        |sphericalOjaOverlap δ (v₀ d) (vHat₀ d ω) (fun j ↦ X d j ω) (n d)|)
      atTop (rhoStar θ δ) := by
  simpa only [↓reduceIte] using
    variant_supercritical true hθ hδ hδ2 hγ_gt hv₀ hvHat₀_meas hvHat₀_law hX_meas hX_indep
      hv₀_indep hX_law hγ

/-- Complete formalization of `thm:BAGJ` (`sections/BAGJ.tex:38-49`): spherical Oja exhibits the
exact same subcritical threshold $\gamma_*$, supercritical saturation $\rho_*$, and critical
window distribution as ordinary Oja. -/
theorem thm_BAGJ {θ δ : ℝ} (hθ : 0 < θ) (hδ : 0 < δ) (hδ2 : δ < 2 * θ ^ 2)
    {Ω : {d : ℕ // 2 ≤ d} → Type u} [∀ d, MeasurableSpace (Ω d)]
    {P : ∀ d, Measure (Ω d)} [∀ d, IsProbabilityMeasure (P d)]
    {v₀ : ∀ d : {d : ℕ // 2 ≤ d}, EuclideanSpace ℝ (Fin d)} (hv₀ : ∀ d, ‖v₀ d‖ = 1)
    {vHat₀ : ∀ d : {d : ℕ // 2 ≤ d}, Ω d → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1}
    (hvHat₀_meas : ∀ d, Measurable (vHat₀ d))
    (hvHat₀_law : ∀ d, HasLaw (vHat₀ d) (uniformSphereMeasure (EuclideanSpace ℝ (Fin d))) (P d))
    {X : ∀ d : {d : ℕ // 2 ≤ d}, ℕ → Ω d → EuclideanSpace ℝ (Fin d)}
    (hX_meas : ∀ d j, Measurable (X d j))
    (hX_indep : ∀ d, iIndepFun (X d) (P d))
    (hv₀_indep : ∀ d, IndepFun (vHat₀ d) (fun ω j ↦ X d j ω) (P d))
    (hX_law : ∀ d j, HasLaw (X d j) (multivariateGaussian 0 (spikedCov θ (v₀ d))) (P d)) :
    (∀ {γ : ℝ} {n : ℕ → ℕ}, 0 < γ → γ < gammaStar θ δ →
      Tendsto (fun d : ℕ ↦ (n d : ℝ) / ((d : ℝ) * Real.log (d : ℝ))) atTop (𝓝 γ) →
      TendstoInProb P
        (fun d ω ↦ |sphericalOjaOverlap δ (v₀ d) (vHat₀ d ω) (fun j ↦ X d j ω) (n d)|)
        atTop 0) ∧
    (∀ {γ : ℝ} {n : ℕ → ℕ}, gammaStar θ δ < γ →
      Tendsto (fun d : ℕ ↦ (n d : ℝ) / ((d : ℝ) * Real.log (d : ℝ))) atTop (𝓝 γ) →
      TendstoInProb P
        (fun d ω ↦ |sphericalOjaOverlap δ (v₀ d) (vHat₀ d ω) (fun j ↦ X d j ω) (n d)|)
        atTop (rhoStar θ δ)) ∧
    (∀ (η : ℝ) {Ω' : Type} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
        {G : Ω' → ℝ}, HasLaw G (gaussianReal 0 1) P' →
      TendstoInDistribution
        (fun d ω ↦
          |sphericalOjaOverlap δ (v₀ d) (vHat₀ d ω) (fun j ↦ X d j ω) (criticalIndex θ δ η d)|)
        atTop
        (fun ω' ↦ rhoStar θ δ * |G ω'| * Real.exp (η / (2 * gammaStar θ δ)) /
          Real.sqrt (rhoStar θ δ ^ 4 + G ω' ^ 2 * Real.exp (η / gammaStar θ δ)))
        P P') := by
  refine ⟨fun {γ n} _ hγ_lt hγ ↦ ?_, fun {γ n} hγ_gt hγ ↦ ?_,
    fun η {Ω'} _ {P'} _ {G} hG ↦ ?_⟩
  · simpa only [abs_zero] using
      (spherical_subcritical hθ hδ hδ2 hγ_lt hv₀ hvHat₀_meas hvHat₀_law hX_meas hX_indep
        hv₀_indep hX_law hγ).abs
  · exact spherical_supercritical hθ hδ hδ2 hγ_gt hv₀ hvHat₀_meas hvHat₀_law hX_meas hX_indep
      hv₀_indep hX_law hγ
  · exact spherical_critical_gammaStar hθ hδ hδ2 η hv₀ hvHat₀_meas hvHat₀_law hX_meas hX_indep
      hv₀_indep hX_law hG

/-! ### 4. Joint Canonical Non-Vacuity Witness Across All $d \ge 2$ -/

/-- Canonical first basis unit vector $e_0 \in \mathbb{R}^d$ for $d \ge 2$. -/
noncomputable def canonicalSpike (d : {d : ℕ // 2 ≤ d}) : EuclideanSpace ℝ (Fin d) :=
  EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ)

theorem canonicalSpike_def (d : {d : ℕ // 2 ≤ d}) :
    canonicalSpike d = EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ) := by rfl

theorem norm_canonicalSpike (d : {d : ℕ // 2 ≤ d}) : ‖canonicalSpike d‖ = 1 := by
  rw [canonicalSpike_def]
  simp

/-- Unconditional end-to-end non-vacuity witness instantiating the canonical product streaming
probability spaces `(StreamingSpace d, streamingMeasure 1 (canonicalSpike d))` across all
dimensions $d \ge 2$ at $\theta = 1, \delta = 1$ ($\alpha = 1/2 > 0$, $\gamma_* = 1$,
$\rho_* = 1 / \sqrt{3}$) and exhibiting simultaneous subcritical, critical, and supercritical
convergence for ordinary Oja's algorithm. -/
theorem canonicalStreaming_phase_transition_witness :
    let P : ∀ d : {d : ℕ // 2 ≤ d}, Measure (StreamingSpace d) :=
      fun d ↦ streamingMeasure 1 (canonicalSpike d)
    have : ∀ d : {d : ℕ // 2 ≤ d}, IsProbabilityMeasure (P d) :=
      fun d ↦ isProbabilityMeasure_streamingMeasure d.2 1 (canonicalSpike d)
    TendstoInProb P
      (fun d ω ↦ ojaOverlap 1 (canonicalSpike d) ω.1 ω.2
        (Nat.floor ((1 / 2 : ℝ) * (d : ℝ) * Real.log (d : ℝ)))) atTop 0 ∧
    TendstoInDistribution
      (fun d ω ↦ |ojaOverlap 1 (canonicalSpike d) ω.1 ω.2 (criticalIndex 1 1 0 d)|)
      atTop
      (fun g : ℝ ↦ rhoStar 1 1 * Real.exp (alpha 1 1 * 0) * |g| /
        Real.sqrt (rhoStar 1 1 ^ 4 + Real.exp (2 * alpha 1 1 * 0) * g ^ 2))
      P (gaussianReal 0 1) ∧
    TendstoInProb P
      (fun d ω ↦ |ojaOverlap 1 (canonicalSpike d) ω.1 ω.2
        (Nat.floor ((2 : ℝ) * (d : ℝ) * Real.log (d : ℝ)))|)
      atTop (rhoStar 1 1) := by
  let P : ∀ d : {d : ℕ // 2 ≤ d}, Measure (StreamingSpace d) :=
    fun d ↦ streamingMeasure 1 (canonicalSpike d)
  have : ∀ d : {d : ℕ // 2 ≤ d}, IsProbabilityMeasure (P d) :=
    fun d ↦ isProbabilityMeasure_streamingMeasure d.2 1 (canonicalSpike d)
  have hθ : (0 : ℝ) < 1 := one_pos
  have hδ : (0 : ℝ) < 1 := one_pos
  have hδ2 : (1 : ℝ) < 2 * (1 : ℝ) ^ 2 := by norm_num
  have hγ_eq : gammaStar 1 1 = 1 := by rw [gammaStar_def, alpha_def]; norm_num
  have hv₀ : ∀ d, ‖canonicalSpike d‖ = 1 := norm_canonicalSpike
  have hvm : ∀ d : {d : ℕ // 2 ≤ d},
      Measurable (Prod.fst : StreamingSpace d → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :=
    fun _ ↦ measurable_fst
  have hvl : ∀ d : {d : ℕ // 2 ≤ d},
      HasLaw (Prod.fst : StreamingSpace d → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
        (uniformSphereMeasure (EuclideanSpace ℝ (Fin d))) (P d) :=
    fun d ↦ hasLaw_fst_streamingMeasure d.2 1 (canonicalSpike d)
  have hXm : ∀ (d : {d : ℕ // 2 ≤ d}) (j : ℕ),
      Measurable (fun ω : StreamingSpace d ↦ ω.2 j) :=
    fun _ j ↦ (measurable_pi_apply j).comp measurable_snd
  have hXi : ∀ d : {d : ℕ // 2 ≤ d}, iIndepFun (fun j (ω : StreamingSpace d) ↦ ω.2 j) (P d) :=
    fun d ↦ iIndepFun_sample_streamingMeasure d.2 1 (canonicalSpike d)
  have hv0i : ∀ d : {d : ℕ // 2 ≤ d},
      IndepFun (Prod.fst : StreamingSpace d → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
        (fun ω j ↦ ω.2 j) (P d) :=
    fun d ↦ indepFun_init_samples_streamingMeasure d.2 1 (canonicalSpike d)
  have hXl : ∀ (d : {d : ℕ // 2 ≤ d}) (j : ℕ),
      HasLaw (fun ω : StreamingSpace d ↦ ω.2 j)
        (multivariateGaussian 0 (spikedCov 1 (canonicalSpike d))) (P d) :=
    fun d j ↦ hasLaw_sample_streamingMeasure d.2 1 (canonicalSpike d) j
  have hsched : ∀ c : ℝ, 0 ≤ c →
      Tendsto (fun d : ℕ ↦
        (Nat.floor (c * (d : ℝ) * Real.log (d : ℝ)) : ℝ) / ((d : ℝ) * Real.log (d : ℝ)))
        atTop (𝓝 c) := fun c hc ↦ by
    have hdlog_top : Tendsto (fun d : ℕ ↦ (d : ℝ) * Real.log (d : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_mul_atTop₀
        (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
    have hinv_zero : Tendsto (fun d : ℕ ↦ c - 1 / ((d : ℝ) * Real.log (d : ℝ))) atTop (𝓝 c) := by
      simpa only [sub_zero] using tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop hdlog_top)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hinv_zero tendsto_const_nhds ?_ ?_
    · filter_upwards [eventually_ge_atTop 3] with d hd3
      have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
      have hlog_pos : 0 < Real.log (d : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < d))
      have hdlog : 0 < (d : ℝ) * Real.log (d : ℝ) := mul_pos hd_pos hlog_pos
      have hlt := Nat.lt_floor_add_one (c * (d : ℝ) * Real.log (d : ℝ))
      calc c - 1 / ((d : ℝ) * Real.log (d : ℝ))
          = (c * (d : ℝ) * Real.log (d : ℝ) - 1) / ((d : ℝ) * Real.log (d : ℝ)) := by
              field_simp [hdlog.ne']
        _ ≤ (Nat.floor (c * (d : ℝ) * Real.log (d : ℝ)) : ℝ) /
              ((d : ℝ) * Real.log (d : ℝ)) :=
              div_le_div_of_nonneg_right (by linarith) hdlog.le
    · filter_upwards [eventually_ge_atTop 3] with d hd3
      have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
      have hlog_pos : 0 < Real.log (d : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < d))
      have hdlog : 0 < (d : ℝ) * Real.log (d : ℝ) := mul_pos hd_pos hlog_pos
      have hle := Nat.floor_le (show 0 ≤ c * (d : ℝ) * Real.log (d : ℝ) by positivity)
      exact (div_le_iff₀ hdlog).mpr (by linarith)
  refine ⟨?_, ?_, ?_⟩
  · exact thm_subcritical hθ hδ hδ2 (by rw [hγ_eq]; norm_num) hv₀ hvm hvl hXm hXi hv0i hXl
      (hsched (1 / 2) (by norm_num))
  · exact thm_critical hθ hδ hδ2 0 hv₀ hvm hvl hXm hXi hv0i hXl (HasLaw.id (μ := gaussianReal 0 1))
  · exact thm_supercritical hθ hδ hδ2 (by rw [hγ_eq]; norm_num) hv₀ hvm hvl hXm hXi hv0i hXl
      (hsched 2 (by norm_num))

end Papers.arxiv_2607_23914
