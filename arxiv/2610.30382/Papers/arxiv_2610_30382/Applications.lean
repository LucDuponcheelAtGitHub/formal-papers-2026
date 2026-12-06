module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jacopo Borga, Victor Dubach, "The longest
   increasing subsequences of Luce permutations and permutons", arXiv:2610.30382,
   https://arxiv.org/abs/2610.30382. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_30382.Defs
public import Papers.arxiv_2610_30382.ExponentialAndLuce
public import Papers.arxiv_2610_30382.GrowthRate
public import Papers.arxiv_2610_30382.GrowthRatePsi
public import Papers.arxiv_2610_30382.LuceDensityRegularity
public import Papers.arxiv_2610_30382.MainLLN
public import Papers.arxiv_2610_30382.VariationalBridge
public import Papers.arxiv_2610_30382.VariationalReformulation
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Concrete Applications and Joint-Hypothesis Instantiations

Instantiates the main laws of large numbers (`lln_luce_with_variational_constant` and
`intro_lln_theorem`) on the flagship non-degenerate models of Borga and Dubach
(`arXiv:2610.30382`):
1. **Sukhatme weights** $f(t) = 1 - t$ (Example 1.5, Example 2.9, Section 3.4), including the
   explicit lower bound $K(f) \ge \frac{2}{\sqrt{e}} \int_0^1 e^{s^2 / 2}\, ds$;
2. **Mallows-like weights** $f_\beta(t) = e^{-\beta t}$ for $\beta > 0$ (Section 1.6, Example 2.3,
   Section 3.4), including the strict comparison $K(f_\beta) > \mathcal{L}_\beta$ against the
   Mueller–Starr constant for $\beta \ge 7$.

These theorems also witness the joint satisfiability of all hypotheses of Theorems 1.7 and 3.13
on concrete intended-domain functions.
-/

public section

namespace Papers.arxiv_2610_30382

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology BigOperators

private lemma asympEq_luceExpectedLIS_sqrt_of_summable {f : ℝ → ℝ}
    (hf_pos : ∀ t ∈ Ico (0 : ℝ) 1, 0 < f t)
    (hf_anti : AntitoneOn f (Ico (0 : ℝ) 1))
    (hf0 : f 0 = 1)
    (hconv : ConvexOn ℝ (Ico (0 : ℝ) 1) (fun t ↦ -Real.log (f t)))
    (hsumm : Summable (fun k : ℕ ↦ Real.sqrt (levelMeasure f k))) :
    AsympEq (fun n : {n : ℕ // 1 ≤ n} ↦ luceExpectedLIS (canonicalWeights f n.1))
      (fun n ↦ Real.sqrt (n.1 : ℝ)) := by
  have hp_anti : Antitone (levelMeasure f) :=
    convex_neg_log_imp_antitone_levelMeasure hf_pos hf_anti hf0 hconv
  have hp_sum : Summable (levelMeasure f) := (tsum_levelMeasure_eq_one hf_pos hf_anti hf0).1
  obtain ⟨C₀, hC₀, hpsi_le⟩ := (psiFn_isBigO_sqrt_iff_summable_sqrt hp_sum).mpr hsumm
  have h1 : AsympEq (fun n : {n : ℕ // 1 ≤ n} ↦ luceExpectedLIS (canonicalWeights f n.1))
      (fun n ↦ growthSum (canonicalWeights f n.1)) := by
    obtain ⟨c, hc, hlo⟩ := exists_const_growthSum_le_luceExpectedLIS
    rw [asympEq_def]
    refine ⟨max c⁻¹ (2 * Real.exp (3 / 2 : ℝ)), by positivity, fun n ↦ ?_⟩
    have hcw_pos : ∀ i : Fin n.1, 0 < canonicalWeights f n.1 i := fun i ↦ by
      rw [canonicalWeights_apply]
      have hn0 : (0 : ℝ) < (n.1 : ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one n.2
      exact hf_pos _ ⟨by positivity, (div_lt_one hn0).mpr (by exact_mod_cast i.isLt)⟩
    have hcw_anti : Antitone (canonicalWeights f n.1) := fun i j hij ↦ by
      rw [canonicalWeights_apply, canonicalWeights_apply]
      have hn0 : (0 : ℝ) < (n.1 : ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one n.2
      exact hf_anti ⟨by positivity, (div_lt_one hn0).mpr (by exact_mod_cast i.isLt)⟩
        ⟨by positivity, (div_lt_one hn0).mpr (by exact_mod_cast j.isLt)⟩
        (div_le_div_of_nonneg_right (Nat.cast_le.mpr hij) (Nat.cast_nonneg _))
    have hM1 : (max c⁻¹ (2 * Real.exp (3 / 2 : ℝ)))⁻¹ ≤ c := by
      rw [inv_le_comm₀ (by positivity) hc]; exact le_max_left _ _
    refine ⟨(mul_le_mul_of_nonneg_right hM1 (growthSum_nonneg _)).trans
        (hlo n.1 (canonicalWeights f n.1) hcw_anti hcw_pos),
      (luceExpectedLIS_le_two_exp_three_halves_mul_growthSum hcw_pos).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (growthSum_nonneg _))⟩
  have h2 : AsympEq (fun n : {n : ℕ // 1 ≤ n} ↦ growthSum (canonicalWeights f n.1))
      (fun n ↦ psiFn f n.1) :=
    growthSum_canonicalWeights_asymp_psiFn hf_pos hf_anti hf0 hp_anti
  obtain ⟨C₁, hC₁, h12⟩ := (asympEq_def _ _).mp (h1.trans h2)
  rw [asympEq_def]
  refine ⟨max 1 (C₁ * C₀), by positivity, fun n ↦ ?_⟩
  have hcw_pos : ∀ i : Fin n.1, 0 < canonicalWeights f n.1 i := fun i ↦ by
    rw [canonicalWeights_apply]
    have hn0 : (0 : ℝ) < (n.1 : ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one n.2
    exact hf_pos _ ⟨by positivity, (div_lt_one hn0).mpr (by exact_mod_cast i.isLt)⟩
  have hcw_anti : Antitone (canonicalWeights f n.1) := fun i j hij ↦ by
    rw [canonicalWeights_apply, canonicalWeights_apply]
    have hn0 : (0 : ℝ) < (n.1 : ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one n.2
    exact hf_anti ⟨by positivity, (div_lt_one hn0).mpr (by exact_mod_cast i.isLt)⟩
      ⟨by positivity, (div_lt_one hn0).mpr (by exact_mod_cast j.isLt)⟩
      (div_le_div_of_nonneg_right (Nat.cast_le.mpr hij) (Nat.cast_nonneg _))
  refine ⟨?_, ?_⟩
  · have hinv : (max 1 (C₁ * C₀))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (le_max_left _ _)
    exact (mul_le_mul_of_nonneg_right hinv (Real.sqrt_nonneg _)).trans
      (by simpa using luceExpectedLIS_ge_sqrt hcw_anti hcw_pos)
  · exact (h12 n).2.trans <|
      (mul_le_mul_of_nonneg_left (hpsi_le n.1 n.2) hC₁.le).trans <|
      by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.sqrt_nonneg _)

/-- **Sukhatme weights LLN (Theorem 1.7 & Section 3.4)**:
For the Sukhatme weight function $f(t) = 1 - t$, all hypotheses of Theorems 1.7 and 3.13 hold,
the variational constant satisfies
$K(f) \ge \frac{2}{\sqrt{e}} \int_0^1 e^{s^2 / 2}\, ds$,
and both $\mathrm{LIS}(\tau_n) / \sqrt{n}$ and $\mathrm{LIS}(\sigma_{n, \mu_f}) / \sqrt{n}$
converge to $2 K(f)$ in probability and in expectation. -/
theorem sukhatme_lln :
    let f : ℝ → ℝ := fun t ↦ 1 - t
    (2 / Real.sqrt (Real.exp 1)) * ∫ s in (0 : ℝ)..1, Real.exp (s ^ 2 / 2) ≤ variationalConst f ∧
    (@TendstoInProbConst (fun n ↦ Equiv.Perm (Fin n)) (fun _ ↦ ⊤)
      (fun n ↦ luceMeasure (canonicalWeights f n))
      (fun n σ ↦ (σ.lis : ℝ) / Real.sqrt (n : ℝ)) (2 * variationalConst f)) ∧
    Tendsto (fun n : ℕ ↦ luceExpectedLIS (canonicalWeights f n) / Real.sqrt (n : ℝ))
      atTop (𝓝 (2 * variationalConst f)) ∧
    (@TendstoInProbConst (fun n ↦ Equiv.Perm (Fin n)) (fun _ ↦ ⊤)
      (fun n ↦ @unitSquareSamplePerm n (lucePermutonMeasure f) ⊤)
      (fun n σ ↦ (σ.lis : ℝ) / Real.sqrt (n : ℝ)) (2 * variationalConst f)) ∧
    Tendsto (fun n : ℕ ↦
      (let _ : MeasurableSpace (Equiv.Perm (Fin n)) := ⊤
       ∫ σ, (σ.lis : ℝ) / Real.sqrt (n : ℝ)
         ∂(@unitSquareSamplePerm n (lucePermutonMeasure f) ⊤)))
      atTop (𝓝 (2 * variationalConst f)) := by
  intro f
  have hf_c1 : ContDiffOn ℝ 1 f (Ico (0 : ℝ) 1) :=
    (contDiff_const.sub contDiff_id).contDiffOn
  have hf_meas : Measurable f := (continuous_const.sub continuous_id).measurable
  have hf_pos : ∀ t ∈ Ico (0 : ℝ) 1, 0 < f t := fun t ht ↦ sub_pos.mpr ht.2
  have hf_anti : AntitoneOn f (Ico (0 : ℝ) 1) := fun _ _ _ _ hab ↦ by dsimp [f]; linarith
  have hf0 : f 0 = 1 := by simp [f]
  have hf_conv : ConvexOn ℝ (Ico (0 : ℝ) 1) (fun t ↦ -Real.log (f t)) := by
    refine ⟨convex_Ico 0 1, fun x hx y hy a b ha hb hab ↦ ?_⟩
    have hx' : 0 < 1 - x := sub_pos.mpr hx.2
    have hy' : 0 < 1 - y := sub_pos.mpr hy.2
    have hconc := strictConcaveOn_log_Ioi.concaveOn.2 hx' hy' ha hb hab
    have hlin : 1 - (a * x + b * y) = a * (1 - x) + b * (1 - y) := by nlinarith
    simp only [f, smul_eq_mul] at hconc ⊢
    rw [hlin]; linarith
  have hsumm : Summable (fun k : ℕ ↦ Real.sqrt (levelMeasure f k)) := by
    have hle : ∀ k : ℕ, Real.sqrt (levelMeasure f k) ≤ (Real.exp (-(1 / 2 : ℝ))) ^ k := fun k ↦ by
      have hsub : levelSet f k ⊆ Icc (1 - Real.exp (-(k : ℝ))) 1 := fun x hx ↦ by
        rcases mem_levelSet_iff.mp hx with ⟨hxI, hlo, _⟩
        have hx1 : 0 < 1 - x := sub_pos.mpr hxI.2
        have h1 : 1 - x ≤ Real.exp (-(k : ℝ)) := by
          rw [← Real.log_le_iff_le_exp hx1]; linarith
        exact ⟨by linarith, hxI.2.le⟩
      have hvol : levelMeasure f k ≤ Real.exp (-(k : ℝ)) := by
        rw [levelMeasure_def]
        refine (measureReal_mono hsub
          (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)).trans ?_
        rw [Real.volume_real_Icc, sub_sub_cancel, max_eq_left (Real.exp_pos _).le]
      have hsq : Real.sqrt (Real.exp (-(k : ℝ))) = (Real.exp (-(1 / 2 : ℝ))) ^ k := by
        rw [← Real.exp_nat_mul, ← Real.exp_half]; congr 1; ring
      exact (Real.sqrt_le_sqrt hvol).trans_eq hsq
    exact Summable.of_nonneg_of_le (fun _ ↦ Real.sqrt_nonneg _) hle
      (summable_geometric_of_lt_one (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr (by norm_num)))
  have hf_sqrt : AsympEq (fun n : {n : ℕ // 1 ≤ n} ↦ luceExpectedLIS (canonicalWeights f n.1))
      (fun n ↦ Real.sqrt (n.1 : ℝ)) :=
    asympEq_luceExpectedLIS_sqrt_of_summable hf_pos hf_anti hf0 hf_conv hsumm
  obtain ⟨hne_top, _, _, _, _, _⟩ :=
    lln_luce_with_variational_constant hf_c1 hf_pos hf_anti hf_conv hf_sqrt
  obtain ⟨hKu, hτp, hτe, hσp, hσe⟩ :=
    intro_lln_theorem hf_c1 hf_pos hf_anti hf_conv hf_sqrt
  have hρ_cont : ContinuousOn (luceDensity f) (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1) := by
    intro p hp
    let γ : ℝ := (max p.1 p.2 + 1) / 2
    have hγ : γ ∈ Ioo (0 : ℝ) 1 := by
      dsimp only [γ]
      exact ⟨by linarith [hp.1.1, le_max_left p.1 p.2], by linarith [max_lt hp.1.2 hp.2.2]⟩
    have hc1 := (luceDensity_contDiffOn_and_pos hf_c1 hf_pos hf_anti hγ).1.continuousOn
    have hp_mem : p ∈ Ioo (0 : ℝ) γ ×ˢ Ioo (0 : ℝ) γ := by
      dsimp only [γ]
      exact ⟨⟨hp.1.1, by linarith [le_max_left p.1 p.2, max_lt hp.1.2 hp.2.2]⟩,
       ⟨hp.2.1, by linarith [le_max_right p.1 p.2, max_lt hp.1.2 hp.2.2]⟩⟩
    have hca : ContinuousAt (luceDensity f) p :=
      hc1.continuousAt <| Filter.mem_of_superset ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds hp_mem)
        (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)
    exact hca.continuousWithinAt
  have hρ_meas : Measurable ((Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1).indicator (luceDensity f)) := by
    have hpw := hρ_cont.measurable_piecewise continuous_zero.continuousOn
      (measurableSet_Ioo.prod measurableSet_Ioo)
    have heq : (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1).indicator (luceDensity f) =
        (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1).piecewise (luceDensity f) (fun _ ↦ 0) := by
      funext p; by_cases hp : p ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1 <;> simp [Set.piecewise, hp]
    exact heq ▸ hpw
  have hlb : (2 / Real.sqrt (Real.exp 1)) * ∫ s in (0 : ℝ)..1, Real.exp (s ^ 2 / 2) ≤
      variationalConst f := by
    rw [← variationalScoreU_sukhatme_naiveCurve, variationalConst_def,
      variationalConst_eq_toReal_of_continuousOn hρ_cont hne_top]
    let u₀ : ℝ → ℝ := naiveCurveU f
    have hu₀ : IsRightContNonnegCurve u₀ := isRightContNonnegCurve_naiveCurveU hf_c1 hf_pos hf_anti
    have hu₀_nn : ∀ s ∈ Ico (0 : ℝ) 1, 0 ≤ u₀ s := ((isRightContNonnegCurve_iff u₀).mp hu₀).2.1
    let φ₀ : ℝ → ℝ := luceCdf f ∘ u₀
    have hφ₀ : IsRightContMonoCurve 1 1 φ₀ := isRightContMonoCurve_comp_luceCdf hf_c1 hf_pos hu₀
    have hsc : variationalScoreU f u₀ = variationalIntegral (luceDensity f) 1 φ₀ := by
      rw [variationalIntegral_eq_variationalScoreU hf_c1 hf_pos hφ₀]
      have hcongr : ∀ t ∈ Ioo (0 : ℝ) 1,
          Real.sqrt (f t * deriv u₀ t * Real.exp (-f t * u₀ t)) =
            Real.sqrt (f t * deriv (luceCdfInv f ∘ φ₀) t *
              Real.exp (-f t * (luceCdfInv f ∘ φ₀) t)) := fun t ht ↦ by
        have heq_nhds : (luceCdfInv f ∘ φ₀) =ᶠ[𝓝 t] u₀ :=
          Filter.mem_of_superset (isOpen_Ioo.mem_nhds ht) fun s hs ↦
            luceCdfInv_luceCdf hf_meas hf_pos (hu₀_nn s (Ioo_subset_Ico_self hs))
        rw [heq_nhds.deriv_eq, heq_nhds.eq_of_nhds]
      rw [variationalScoreU_def, variationalScoreU_def,
        intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one,
        ← restrict_Ioo_eq_restrict_Ioc]
      exact setIntegral_congr_fun measurableSet_Ioo hcongr
    rw [hsc, ← ENNReal.ofReal_le_iff_le_toReal hne_top]
    have hint : Integrable (fun t ↦ Real.sqrt (deriv φ₀ t * luceDensity f (t, φ₀ t)))
        (volume.restrict (Ioo (0 : ℝ) 1)) := by
      rw [restrict_Ioo_eq_restrict_Ioc]
      exact (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
        (intervalIntegrable_variational_of_ne_top hρ_meas hne_top hφ₀)
    rw [variationalIntegral_def, intervalIntegral.integral_of_le zero_le_one,
      ← restrict_Ioo_eq_restrict_Ioc,
      ofReal_integral_eq_lintegral_ofReal hint
        (Filter.Eventually.of_forall fun _ ↦ Real.sqrt_nonneg _),
      variationalConstENN_def]
    exact le_iSup₂_of_le φ₀ hφ₀ le_rfl
  rw [hKu] at hτp hτe hσp hσe
  exact ⟨hlb, hτp, hτe, hσp, hσe⟩

/-- **Mallows-like Luce weights LLN and Mueller–Starr comparison (Theorem 1.7 & Section 3.4)**:
For $f_\beta(t) = e^{-\beta t}$ ($\beta > 0$), all hypotheses of Theorems 1.7 and 3.13 hold,
both $\mathrm{LIS}(\tau_n) / \sqrt{n}$ and $\mathrm{LIS}(\sigma_{n, \mu_{f_\beta}}) / \sqrt{n}$
converge to $2 K(f_\beta)$ in probability and in expectation, and for $\beta \ge 7$ the limit
constant strictly exceeds the Mueller–Starr Mallows constant $\mathcal{L}_\beta$. -/
theorem mallows_luce_lln {β : ℝ} (hβ : 0 < β) :
    let f : ℝ → ℝ := fun t ↦ Real.exp (-β * t)
    (7 ≤ β → mallowsLISConst β < variationalConst f) ∧
    (@TendstoInProbConst (fun n ↦ Equiv.Perm (Fin n)) (fun _ ↦ ⊤)
      (fun n ↦ luceMeasure (canonicalWeights f n))
      (fun n σ ↦ (σ.lis : ℝ) / Real.sqrt (n : ℝ)) (2 * variationalConst f)) ∧
    Tendsto (fun n : ℕ ↦ luceExpectedLIS (canonicalWeights f n) / Real.sqrt (n : ℝ))
      atTop (𝓝 (2 * variationalConst f)) ∧
    (@TendstoInProbConst (fun n ↦ Equiv.Perm (Fin n)) (fun _ ↦ ⊤)
      (fun n ↦ @unitSquareSamplePerm n (lucePermutonMeasure f) ⊤)
      (fun n σ ↦ (σ.lis : ℝ) / Real.sqrt (n : ℝ)) (2 * variationalConst f)) ∧
    Tendsto (fun n : ℕ ↦
      (let _ : MeasurableSpace (Equiv.Perm (Fin n)) := ⊤
       ∫ σ, (σ.lis : ℝ) / Real.sqrt (n : ℝ)
         ∂(@unitSquareSamplePerm n (lucePermutonMeasure f) ⊤)))
      atTop (𝓝 (2 * variationalConst f)) := by
  intro f
  have hf_c1 : ContDiffOn ℝ 1 f (Ico (0 : ℝ) 1) :=
    (contDiff_const.mul contDiff_id).exp.contDiffOn
  have hf_pos : ∀ t ∈ Ico (0 : ℝ) 1, 0 < f t := fun _ _ ↦ Real.exp_pos _
  have hf_anti : AntitoneOn f (Ico (0 : ℝ) 1) := fun a _ b _ hab ↦
    Real.exp_le_exp.mpr (by nlinarith)
  have hf0 : f 0 = 1 := by simp [f]
  have hf_conv : ConvexOn ℝ (Ico (0 : ℝ) 1) (fun t ↦ -Real.log (f t)) := by
    have hlin : EqOn (fun t ↦ -Real.log (f t)) (fun t ↦ β * t) (Ico (0 : ℝ) 1) := fun t _ ↦ by
      simp [f]
    exact ((convexOn_id (convex_Ico (0 : ℝ) 1)).smul hβ.le).congr (fun t ht ↦ (hlin ht).symm)
  have hsumm : Summable (fun k : ℕ ↦ Real.sqrt (levelMeasure f k)) := by
    refine summable_of_ne_finset_zero (s := Finset.range (⌊β⌋₊ + 1)) fun k hk ↦ ?_
    have hk_gt : β < (k : ℝ) := by
      have h1 : ⌊β⌋₊ + 1 ≤ k := Nat.le_of_not_lt (Finset.mem_range.not.mp hk)
      have h2 : (⌊β⌋₊ : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast h1
      exact lt_of_lt_of_le (Nat.lt_floor_add_one β) h2
    have hemp : levelSet f k = ∅ := by
      ext x; simp only [mem_levelSet_iff, mem_empty_iff_false, iff_false, not_and, f,
        Real.log_exp]
      intro hx hle
      have : β * x < β := by nlinarith [hx.2]
      linarith
    simp [levelMeasure_def, hemp]
  have hf_sqrt : AsympEq (fun n : {n : ℕ // 1 ≤ n} ↦ luceExpectedLIS (canonicalWeights f n.1))
      (fun n ↦ Real.sqrt (n.1 : ℝ)) :=
    asympEq_luceExpectedLIS_sqrt_of_summable hf_pos hf_anti hf0 hf_conv hsumm
  obtain ⟨hKu, hτp, hτe, hσp, hσe⟩ :=
    intro_lln_theorem hf_c1 hf_pos hf_anti hf_conv hf_sqrt
  rw [hKu] at hτp hτe hσp hσe
  exact ⟨fun h7 ↦ mallowsLISConst_lt_variationalConst_of_seven_le h7, hτp, hτe, hσp, hσe⟩

end Papers.arxiv_2610_30382
