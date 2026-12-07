module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marcel Kaiser, Tobias Sutter, "A Recursive
   Domain- and Objective-Adaptive Frank-Wolfe Algorithm", arXiv:2606.03383 (v2),
   https://arxiv.org/abs/2606.03383. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2606_03383.UniformConcentration

/-!
# Moment-Based Domain Approximation Process (Section 5.1 & Appendix B.4)

Formalizes the moment-based empirical endpoint estimators $\mathbf{A}_n^{\mathrm{MB}}$ and
$\mathbf{B}_n^{\mathrm{MB}}$, the domain approximation process $\mathbf{D}^{\mathrm{MB}}$
(`EQ:exampleDomainApproximationProcess`), its uniform extension domain $E^{\mathrm{MB}}$, the
corrected factorial constant $c^{\mathrm{MB}}$ with factor $8$, and
`PRO:basicApproximationProperties` from Section 5.1 and Appendix B.4 of Kaiser–Sutter
(`arXiv:2606.03383v2`).
-/

public section

noncomputable section

namespace Papers.arxiv_2606_03383

open MeasureTheory ProbabilityTheory Set TopologicalSpace Filter
open scoped Topology Pointwise ENNReal NNReal RealInnerProductSpace

section MomentBasedEstimator

/-- Moment-based lower endpoint estimator
$\mathbf{A}_n^{\mathrm{MB}} = \mathbf{E}_n(\mathbf{Y}) - \sqrt{3 \mathbf{V}_n(\mathbf{Y})}$
(Section 5.1, L1940). -/
def mbLower {Ω : Type*} (Y : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  empiricalMean Y n ω - Real.sqrt (3 * empiricalVariance Y n ω)

/-- Moment-based upper endpoint estimator
$\mathbf{B}_n^{\mathrm{MB}} = \mathbf{E}_n(\mathbf{Y}) + \sqrt{3 \mathbf{V}_n(\mathbf{Y})}$
(Section 5.1, L1940). -/
def mbUpper {Ω : Type*} (Y : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  empiricalMean Y n ω + Real.sqrt (3 * empiricalVariance Y n ω)

/-- `mbLower ≤ mbUpper` unconditionally. -/
theorem mbLower_le_mbUpper {Ω : Type*} (Y : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    mbLower Y n ω ≤ mbUpper Y n ω := by
  unfold mbLower mbUpper; linarith [Real.sqrt_nonneg (3 * empiricalVariance Y n ω)]

/-- Moment-based domain approximation process $\mathbf{D}_n^{\mathrm{MB}} =
[\mathbf{A}_n^{\mathrm{MB}}, \mathbf{B}_n^{\mathrm{MB}}]$
(`EQ:exampleDomainApproximationProcess`, L1945). -/
def mbDomainProc {Ω : Type*} (Y : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ConvexBody ℝ :=
  intervalBody (mbLower Y n ω) (mbUpper Y n ω) (mbLower_le_mbUpper Y n ω)

/-- Ball representation $\mathbf{D}_n^{\mathrm{MB}} =
\mathbb{B}(\mathbf{E}_n(\mathbf{Y}), \sqrt{3 \mathbf{V}_n(\mathbf{Y})})$ (Section 5.1, L1950). -/
theorem mbDomainProc_eq_closedBall {Ω : Type*} (Y : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    mbDomainProc Y n ω =
      ConvexBody.closedBall (empiricalMean Y n ω) _
        (Real.sqrt_nonneg (3 * empiricalVariance Y n ω)) := by
  ext x
  simp only [mbDomainProc, coe_intervalBody, ConvexBody.coe_closedBall, Set.mem_Icc,
    Metric.mem_closedBall, mbLower, mbUpper, Real.dist_eq, abs_le]
  constructor <;> intro h <;> constructor <;> linarith

/-- Measurability of $\mathbf{D}_n^{\mathrm{MB}}$ into `ConvexBody ℝ` (Section 5.1, L1952). -/
theorem measurable_mbDomainProc {Ω : Type*} [MeasurableSpace Ω]
    {mC : MeasurableSpace (ConvexBody ℝ)} (hB : BorelSpace (ConvexBody ℝ))
    {Y : ℕ → Ω → ℝ} (hY : ∀ k, Measurable (Y k)) (n : ℕ) :
    Measurable (mbDomainProc Y n) := by
  have hrad : Measurable (fun ω ↦ Real.sqrt (3 * empiricalVariance Y n ω)) :=
    Real.continuous_sqrt.measurable.comp (measurable_const.mul (measurable_empiricalVariance hY n))
  exact measurable_intervalBody hB ((measurable_empiricalMean hY n).sub hrad)
    ((measurable_empiricalMean hY n).add hrad) (mbLower_le_mbUpper Y n)

/-- Uniform extension domain $E^{\mathrm{MB}} = 3(|a| + |b|)[-1, 1]$ (Section 5.1, L1963). -/
def mbExtDomain (a b : ℝ) : ConvexBody ℝ :=
  intervalBody (-3 * (|a| + |b|)) (3 * (|a| + |b|)) (by linarith [abs_nonneg a, abs_nonneg b])

/-- Unfolding lemma for `mbExtDomain`. -/
theorem mbExtDomain_def (a b : ℝ) :
    mbExtDomain a b =
      intervalBody (-3 * (|a| + |b|)) (3 * (|a| + |b|))
        (by linarith [abs_nonneg a, abs_nonneg b]) := by rfl

/-- Exact diameter $\mathrm{diam}(E^{\mathrm{MB}}) = 6(|a| + |b|)$ (Section 5.1, L2005). -/
theorem diam_mbExtDomain (a b : ℝ) :
    Metric.diam (mbExtDomain a b : Set ℝ) = 6 * (|a| + |b|) := by
  rw [mbExtDomain, diam_intervalBody]; ring

/-- Containment $D = [a, b] \subseteq E^{\mathrm{MB}}$ (Section 5.1, L1961). -/
theorem intervalBody_subset_mbExtDomain {a b : ℝ} (hab : a ≤ b) :
    (intervalBody a b hab : Set ℝ) ⊆ (mbExtDomain a b : Set ℝ) := fun x hx ↦ by
  simp only [coe_intervalBody, mbExtDomain, Set.mem_Icc] at hx ⊢
  exact ⟨by linarith [hx.1, neg_le_abs a, abs_nonneg a, abs_nonneg b],
    by linarith [hx.2, le_abs_self b, abs_nonneg a, abs_nonneg b]⟩

/-- Deterministic containment $\mathbf{D}_n^{\mathrm{MB}}(\omega) \subseteq E^{\mathrm{MB}}$
whenever all samples lie in $[a, b]$ (Section 5.1, L1954–1961). -/
theorem mbDomainProc_subset_mbExtDomain {Ω : Type*} {Y : ℕ → Ω → ℝ} {a b : ℝ} (hab : a ≤ b)
    {ω : Ω} (hω : ∀ k, Y k ω ∈ Set.Icc a b) {n : ℕ} (hn : 1 ≤ n) :
    (mbDomainProc Y n ω : Set ℝ) ⊆ (mbExtDomain a b : Set ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hmean_mem : empiricalMean Y n ω ∈ Set.Icc a b := by
    rw [empiricalMean_def]
    constructor
    · calc a = (n : ℝ)⁻¹ * ∑ _i : Fin n, a := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            field_simp
        _ ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, Y i.1 ω :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ (hω i.1).1) (by positivity)
    · calc (n : ℝ)⁻¹ * ∑ i : Fin n, Y i.1 ω
          ≤ (n : ℝ)⁻¹ * ∑ _i : Fin n, b :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ (hω i.1).2) (by positivity)
        _ = b := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            field_simp
  have hvar_le : empiricalVariance Y n ω ≤ (b - a) ^ 2 := by
    rw [empiricalVariance_def]
    calc (n : ℝ)⁻¹ * ∑ i : Fin n, (Y i.1 ω - empiricalMean Y n ω) ^ 2
        ≤ (n : ℝ)⁻¹ * ∑ _i : Fin n, (b - a) ^ 2 := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) (by positivity)
          have hd : |Y i.1 ω - empiricalMean Y n ω| ≤ b - a :=
            abs_le.mpr ⟨by linarith [(hω i.1).1, hmean_mem.2],
              by linarith [(hω i.1).2, hmean_mem.1]⟩
          rw [← sq_abs (Y i.1 ω - empiricalMean Y n ω)]
          exact pow_le_pow_left₀ (abs_nonneg _) hd 2
      _ = (b - a) ^ 2 := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          field_simp
  have hsqrt3_le : Real.sqrt 3 ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have hrad_le : Real.sqrt (3 * empiricalVariance Y n ω) ≤ Real.sqrt 3 * (b - a) :=
    (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hvar_le (by norm_num : (0 : ℝ) ≤ 3))).trans_eq
      (by rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (sub_nonneg.mpr hab)])
  have hsqrt3_nn : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
  intro x hx
  simp only [mbDomainProc, coe_intervalBody, mbLower, mbUpper, mbExtDomain, Set.mem_Icc] at hx ⊢
  constructor
  · have h1 : -(1 + Real.sqrt 3) * |a| - Real.sqrt 3 * |b| ≤
        (1 + Real.sqrt 3) * a - Real.sqrt 3 * b := by
      nlinarith [neg_le_abs a, le_abs_self b, hsqrt3_nn]
    nlinarith [hx.1, hmean_mem.1, hrad_le, hsqrt3_le, abs_nonneg a, abs_nonneg b]
  · have h2 : (1 + Real.sqrt 3) * b - Real.sqrt 3 * a ≤
        (1 + Real.sqrt 3) * |b| + Real.sqrt 3 * |a| := by
      nlinarith [le_abs_self b, neg_le_abs a, hsqrt3_nn]
    nlinarith [hx.2, hmean_mem.2, hrad_le, hsqrt3_le, abs_nonneg a, abs_nonneg b]

/-- `D_MB` satisfies Assumption 2 (`AssumpUnifDomainExt`) with $\varepsilon = 0$ and extension
domain $E^{\mathrm{MB}} = 3(|a| + |b|)[-1, 1]$ (Section 5.1, L1963–1967). -/
theorem assumpUnifDomainExt_mbDomainProc {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Y : ℕ → Ω → ℝ} {a b : ℝ} (hab : a < b)
    (hlaw : ∀ k, HasLaw (Y k) (TauCeti.Probability.uniformMeasure a b) P) :
    AssumpUnifDomainExt P (mbDomainProc Y) (intervalBody a b hab.le)
      (mbExtDomain a b) Set.univ 0 := by
  rw [assumpUnifDomainExt_iff]
  refine ⟨⟨le_rfl, zero_le_one⟩, intervalBody_subset_mbExtDomain hab.le, Set.subset_univ _, ?_⟩
  refine ofReal_one_sub_le_of_compl_le le_rfl ?_
  have hsub : {ω | ∀ k : ℕ, Y k ω ∈ Set.Ioc a b} ⊆ eventNPlus (mbDomainProc Y) (mbExtDomain a b) :=
    fun ω hω ↦ mem_eventNPlus_iff.mpr fun n ↦
      mbDomainProc_subset_mbExtDomain hab.le (fun k ↦ Set.Ioc_subset_Icc_self (hω k))
        (Nat.succ_pos n)
  have hnull : P (eventNPlus (mbDomainProc Y) (mbExtDomain a b))ᶜ = 0 :=
    measure_mono_null (Set.compl_subset_compl.mpr hsub)
      (ae_iff.mp (ae_forall_mem_Ioc_of_hasLaw_uniform hlaw))
  simp [hnull]

/-- Constant
$c^{\mathrm{MB}} = 6(b - a)\left(2 + \left(\frac{8 \Gamma(1/s)}{s \beta}\right)^{s/2}\right)^2$
($s = 1 - 2r$) from `PRO:basicApproximationProperties` (Section 5.1, L1978). -/
def mbConst (a b r β : ℝ) : ℝ :=
  6 * (b - a) *
    (2 + (8 * Real.Gamma (1 / (1 - 2 * r)) / ((1 - 2 * r) * β)) ^ ((1 - 2 * r) / 2)) ^ 2

/-- Unfolding lemma for `mbConst`. -/
theorem mbConst_def (a b r β : ℝ) :
    mbConst a b r β =
      6 * (b - a) *
        (2 + (8 * Real.Gamma (1 / (1 - 2 * r)) / ((1 - 2 * r) * β)) ^ ((1 - 2 * r) / 2)) ^ 2 := by
  rfl

/-- Positivity of `mbConst`. -/
theorem mbConst_pos {a b r β : ℝ} (hab : a < b) (hr : r < 1 / 2) (hβ : 0 < β) :
    0 < mbConst a b r β := by
  have hs : 0 < 1 - 2 * r := by linarith
  have hG : 0 < Real.Gamma (1 / (1 - 2 * r)) := Real.Gamma_pos_of_pos (by positivity)
  have hrp : 0 < (8 * Real.Gamma (1 / (1 - 2 * r)) / ((1 - 2 * r) * β)) ^ ((1 - 2 * r) / 2) :=
    Real.rpow_pos_of_pos (by positivity) _
  rw [mbConst_def]
  have hba : 0 < b - a := sub_pos.mpr hab
  positivity

/-- Exact factorial simplification of `mbConst` for $r = (m - 1)/(2m)$ and $\beta = 10^{-\tau}$
(repaired Section 5.1, L1994–2001: carries factor $8$ rather than the misprinted $2$). -/
theorem mbConst_eq_factorial {a b τ : ℝ} {m : ℕ} (hm : 1 ≤ m) :
    mbConst a b (((m : ℝ) - 1) / (2 * (m : ℝ))) ((10 : ℝ) ^ (-τ)) =
      6 * (b - a) *
        (2 + (8 * (10 : ℝ) ^ τ * (Nat.factorial m : ℝ)) ^ (1 / (2 * (m : ℝ)))) ^ 2 := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hs : 1 - 2 * (((m : ℝ) - 1) / (2 * (m : ℝ))) = 1 / (m : ℝ) := by field_simp; ring
  have hGm : Real.Gamma (m : ℝ) * (m : ℝ) = (Nat.factorial m : ℝ) := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
    have hnat : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
    rw [hnat, Real.Gamma_nat_eq_factorial, Nat.factorial_succ]; push_cast; ring
  rw [mbConst_def, hs, one_div_one_div, div_div, mul_comm (m : ℝ) 2]
  congr 4
  rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 10)]
  have h10 : (10 : ℝ) ^ τ ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) τ).ne'
  field_simp; linarith [hGm]

/-- `PRO:basicApproximationProperties` (Section 5.1, L1970–1981; Appendix B.4, L3462–3499):
for i.i.d. $\mathrm{Unif}(a, b)$ samples, the moment-based domain approximation process satisfies
$\mathbb{P}[d_H(\mathbf{D}_n^{\mathrm{MB}}, D) \le c^{\mathrm{MB}} n^{-r}\ \forall n \ge 1]
\ge 1 - \beta$ for all $r \in [0, 1/2)$ and $\beta \in (0, 1]$. -/
theorem basicApproximationProperties {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Y : ℕ → Ω → ℝ} {a b r β : ℝ} (hab : a < b)
    (hindep : iIndepFun Y P)
    (hlaw : ∀ k, HasLaw (Y k) (TauCeti.Probability.uniformMeasure a b) P)
    (hr : r ∈ Set.Ico (0 : ℝ) (1 / 2)) (hβ : β ∈ Set.Ioc (0 : ℝ) 1) :
    ENNReal.ofReal (1 - β) ≤
      P {ω | ∀ n : ℕ, 1 ≤ n →
        dist (mbDomainProc Y n ω) (intervalBody a b hab.le) ≤
          mbConst a b r β * (n : ℝ) ^ (-r)} := by
  have hba_pos : 0 < b - a := sub_pos.mpr hab
  have hβ_pos : 0 < β := hβ.1
  have hmeas : ∀ k, AEMeasurable (Y k) P := fun k ↦ (hlaw k).aemeasurable
  have hbound : ∀ k, ∀ᵐ ω ∂P, Y k ω ∈ Set.Icc a b := fun k ↦ by
    filter_upwards [(ae_map_iff (hlaw k).aemeasurable measurableSet_Ioc).mp
      ((hlaw k).map_eq.symm ▸ TauCeti.Probability.ae_mem_Ioc_uniformMeasure)] with ω hω
    exact Set.Ioc_subset_Icc_self hω
  have hmean : ∀ k, ∫ ω, Y k ω ∂P = (a + b) / 2 := fun k ↦ by
    rw [(hlaw k).integral_eq, TauCeti.Probability.integral_id_uniformMeasure hab]
  have hvar : ∀ k, ∫ ω, (Y k ω - (a + b) / 2) ^ 2 ∂P = (b - a) ^ 2 / 12 := fun k ↦ by
    rw [← hmean k, ← variance_eq_integral (hmeas k), (hlaw k).variance_eq,
      TauCeti.Probability.variance_id_uniformMeasure hab]
  have hβ8 : 0 < β / 8 := by positivity
  have hβ4 : 0 < β / 4 := by positivity
  have hE1 := empiricalMeanConstant_compl hab hindep hmeas hbound hmean hr hβ8
  have hE2 := empiricalVarianceConstant_compl hab hindep hmeas hbound hmean hvar hr hβ4
  set s := 1 - 2 * r
  have hs_pos : 0 < s := by linarith [hr.2]
  have hG_pos : 0 < Real.Gamma (1 / s) := Real.Gamma_pos_of_pos (by positivity)
  set sx := (8 * Real.Gamma (1 / s) / (s * β)) ^ (s / 2)
  have hsx_nn : 0 ≤ sx := Real.rpow_nonneg (by positivity) _
  have hc1_eq : empiricalMeanConst a b r (β / 8) = (b - a) * sx := by
    simp only [empiricalMeanConst_def, sx, s]; congr 2; field_simp
  have hc2_eq : empiricalVarianceConst a b r (β / 4) = (b - a) ^ 2 * (1 + sx) ^ 2 := by
    simp only [empiricalVarianceConst_def, sx, s]; congr 4; field_simp; ring
  set A1 := {ω | ∀ n : ℕ, 1 ≤ n →
    |empiricalMean Y n ω - (a + b) / 2| ≤ empiricalMeanConst a b r (β / 8) * (n : ℝ) ^ (-r)}
  set A2 := {ω | ∀ n : ℕ, 1 ≤ n →
    |empiricalVariance Y n ω - (b - a) ^ 2 / 12| ≤
      empiricalVarianceConst a b r (β / 4) * (n : ℝ) ^ (-r)}
  set A := {ω | ∀ n : ℕ, 1 ≤ n →
    dist (mbDomainProc Y n ω) (intervalBody a b hab.le) ≤ mbConst a b r β * (n : ℝ) ^ (-r)}
  have hsub : A1 ∩ A2 ⊆ A := by
    intro ω ⟨hω1, hω2⟩ n hn
    have h1 := hω1 n hn; rw [hc1_eq] at h1
    have h2 := hω2 n hn; rw [hc2_eq] at h2
    set σ := (b - a) / (2 * Real.sqrt 3)
    have hσ_pos : 0 < σ := by positivity
    have hσ_sq : σ ^ 2 = (b - a) ^ 2 / 12 := by
      dsimp only [σ]; rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]; ring
    have hsqrt3_σ : Real.sqrt 3 * σ = (b - a) / 2 := by
      dsimp only [σ]
      have hne : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
      field_simp
    have hsqrt_diff : Real.sqrt 3 * |Real.sqrt (empiricalVariance Y n ω) - σ| ≤
        6 * (b - a) * (1 + sx) ^ 2 * (n : ℝ) ^ (-r) := by
      have hv_nn := empiricalVariance_nonneg Y n ω
      have hsum_pos : 0 < Real.sqrt (empiricalVariance Y n ω) + σ :=
        add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _) hσ_pos
      have hprod : |Real.sqrt (empiricalVariance Y n ω) - σ| *
          (Real.sqrt (empiricalVariance Y n ω) + σ) = |empiricalVariance Y n ω - σ ^ 2| := by
        rw [← abs_of_pos hsum_pos, ← abs_mul]
        congr 1; nlinarith [Real.mul_self_sqrt hv_nn]
      have hdiv : |Real.sqrt (empiricalVariance Y n ω) - σ| ≤
          |empiricalVariance Y n ω - (b - a) ^ 2 / 12| / σ := by
        rw [le_div_iff₀ hσ_pos, ← hσ_sq, ← hprod]
        exact mul_le_mul_of_nonneg_left (by linarith [Real.sqrt_nonneg (empiricalVariance Y n ω)])
          (abs_nonneg _)
      have hratio : Real.sqrt 3 / σ = 6 / (b - a) := by
        dsimp only [σ]
        have hne1 : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
        have hne2 : b - a ≠ 0 := hba_pos.ne'
        have hsq3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
        field_simp; nlinarith
      calc Real.sqrt 3 * |Real.sqrt (empiricalVariance Y n ω) - σ|
          ≤ Real.sqrt 3 * (|empiricalVariance Y n ω - (b - a) ^ 2 / 12| / σ) :=
            mul_le_mul_of_nonneg_left hdiv (Real.sqrt_nonneg 3)
        _ = (Real.sqrt 3 / σ) * |empiricalVariance Y n ω - (b - a) ^ 2 / 12| := by ring
        _ ≤ (6 / (b - a)) * ((b - a) ^ 2 * (1 + sx) ^ 2 * (n : ℝ) ^ (-r)) := by
            rw [hratio]; gcongr
        _ = 6 * (b - a) * (1 + sx) ^ 2 * (n : ℝ) ^ (-r) := by
            have hne : b - a ≠ 0 := hba_pos.ne'; field_simp
    have hsqrt_mul : Real.sqrt (3 * empiricalVariance Y n ω) =
        Real.sqrt 3 * Real.sqrt (empiricalVariance Y n ω) := Real.sqrt_mul (by norm_num) _
    have hbound_end : ∀ sgn : ℝ, |sgn| = 1 →
        |(empiricalMean Y n ω - (a + b) / 2) +
          sgn * (Real.sqrt 3 * (Real.sqrt (empiricalVariance Y n ω) - σ))| ≤
          ((b - a) * sx + 6 * (b - a) * (1 + sx) ^ 2) * (n : ℝ) ^ (-r) := fun sgn hsgn ↦ by
      calc |(empiricalMean Y n ω - (a + b) / 2) +
              sgn * (Real.sqrt 3 * (Real.sqrt (empiricalVariance Y n ω) - σ))|
          ≤ |empiricalMean Y n ω - (a + b) / 2| +
              |sgn * (Real.sqrt 3 * (Real.sqrt (empiricalVariance Y n ω) - σ))| := abs_add_le _ _
        _ = |empiricalMean Y n ω - (a + b) / 2| +
              Real.sqrt 3 * |Real.sqrt (empiricalVariance Y n ω) - σ| := by
            rw [abs_mul, hsgn, one_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg 3)]
        _ ≤ ((b - a) * sx + 6 * (b - a) * (1 + sx) ^ 2) * (n : ℝ) ^ (-r) := by
            linarith [h1, hsqrt_diff]
    have hlo_err : |mbLower Y n ω - a| ≤
        ((b - a) * sx + 6 * (b - a) * (1 + sx) ^ 2) * (n : ℝ) ^ (-r) := by
      convert hbound_end (-1) (by norm_num) using 2
      simp only [mbLower, hsqrt_mul]; linarith [hsqrt3_σ]
    have hhi_err : |mbUpper Y n ω - b| ≤
        ((b - a) * sx + 6 * (b - a) * (1 + sx) ^ 2) * (n : ℝ) ^ (-r) := by
      convert hbound_end 1 (by norm_num) using 2
      simp only [mbUpper, hsqrt_mul]; linarith [hsqrt3_σ]
    have hconst_le : (b - a) * sx + 6 * (b - a) * (1 + sx) ^ 2 ≤ mbConst a b r β := by
      rw [mbConst_def]
      change (b - a) * sx + 6 * (b - a) * (1 + sx) ^ 2 ≤ 6 * (b - a) * (2 + sx) ^ 2
      nlinarith [hba_pos, hsx_nn]
    rw [mbDomainProc, dist_intervalBody]
    exact (max_le hlo_err hhi_err).trans
      (mul_le_mul_of_nonneg_right hconst_le (Real.rpow_nonneg (Nat.cast_nonneg n) _))
  refine ofReal_one_sub_le_of_compl_le hβ.1.le ?_
  have hcompl_sub : Aᶜ ⊆ A1ᶜ ∪ A2ᶜ := by
    rw [← Set.compl_inter]; exact Set.compl_subset_compl.mpr hsub
  calc P Aᶜ ≤ P (A1ᶜ ∪ A2ᶜ) := measure_mono hcompl_sub
    _ ≤ P A1ᶜ + P A2ᶜ := measure_union_le _ _
    _ ≤ ENNReal.ofReal (β / 8) + ENNReal.ofReal (β / 4) := add_le_add hE1 hE2
    _ = ENNReal.ofReal (β / 8 + β / 4) := (ENNReal.ofReal_add hβ8.le hβ4.le).symm
    _ ≤ ENNReal.ofReal β := ENNReal.ofReal_le_ofReal (by linarith [hβ.1])

/-- `D_MB` satisfies Assumption 4 (`AssumpDomainRate`) with $r_1 = r$, $\beta_1 = \beta$,
$\eta_1 = 0$, $c_1 = c^{\mathrm{MB}}$ for all $r \in (0, 1/2)$ and $\beta \in (0, 1]$
(Section 5.1, L1984–1992). -/
theorem assumpDomainRate_mbDomainProc {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Y : ℕ → Ω → ℝ} {a b r β : ℝ} (hab : a < b)
    (hindep : iIndepFun Y P)
    (hlaw : ∀ k, HasLaw (Y k) (TauCeti.Probability.uniformMeasure a b) P)
    (hr : r ∈ Set.Ioo (0 : ℝ) (1 / 2)) (hβ : β ∈ Set.Ioc (0 : ℝ) 1) :
    AssumpDomainRate P (mbDomainProc Y) (intervalBody a b hab.le) β r 0 (mbConst a b r β) := by
  rw [assumpDomainRate_iff, eventDomainRate_def]
  have hc_pos : 0 < mbConst a b r β := mbConst_pos hab hr.2 hβ.1
  refine ⟨⟨hβ.1.le, hβ.2⟩, ⟨hr.1, by linarith [hr.2]⟩, le_rfl, hc_pos, ?_⟩
  refine (basicApproximationProperties hab hindep hlaw ⟨hr.1.le, hr.2⟩ hβ).trans (measure_mono ?_)
  intro ω hω n _
  rw [add_zero]
  exact (hω (n + 1) (Nat.succ_pos n)).trans
    (mul_le_mul_of_nonneg_left (nat_add_one_rpow_neg_le_fwStepSize_rpow n hr.1.le) hc_pos.le)

end MomentBasedEstimator

end Papers.arxiv_2606_03383
