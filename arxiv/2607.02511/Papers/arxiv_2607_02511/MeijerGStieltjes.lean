module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zakaria Derbazi, "A Probabilistic Sign Rule
   for Quotients of Positive Series and Integral Transforms", arXiv:2607.02511,
   https://arxiv.org/abs/2607.02511. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Convex.IntervalJensen.Basic
public import Papers.arxiv_2607_02511.KalmykovKarpTransform
public import Papers.arxiv_2607_02511.MeijerGDensity
import Mathlib.Analysis.Convex.Deriv

/-!
# Meijer-$G$ Stieltjes Representation, Positive Families, Bounds, and Kalmykov–Karp Corollaries

Formalization of the second half of Subsection 3.2 (Corollary 3.1, Remark 3.2, and Proposition 3.3)
and the Meijer-$G$ / partial-sum specializations of Subsection 3.5 of `arXiv:2607.02511` in Lean
with standard axioms (see `MeijerGCounterexamples.lean` for the companion explicit $q = 1$ Beta
evaluation and left-bent Mellin–Barnes counterexamples).

## Main declarations

All declarations live in `Papers.arxiv_2607_02511`:

* `HasPositiveStieltjesFamily`, `karpSitnikStieltjesMeasure`,
  `hasPositiveStieltjesFamily_karpSitnik`, `meijerGStieltjesMeasure`,
  `hasPositiveStieltjesFamily_meijerG`, `stieltjes_family_quotient_sign_rule`,
  `stieltjes_family_generalized_quotient_sign_rule`, `meijerG_quotient_sign_rule`,
  `meijerG_generalized_quotient_sign_rule`:
  positive Stieltjes representing families (Remark 3.2) and repaired Corollary 3.1 sign rules
  under $0 < \sum_{i=1}^q (b_i - a_i)$ and all $\sigma \in \mathbb{R}$.
* `strictConvexOn_rpow_one_add_mul`, `stieltjes_two_sided_bounds`, `karpSitnikStieltjes_bounds`,
  `karpSitnik_stieltjes_bounds`, `meijerGStieltjes_bounds`, `meijerG_stieltjes_bounds`:
  two-sided Jensen and Edmundson–Madansky bounds (Proposition 3.3) on $(-1, \infty)$ and
  $(-1, 1)$.
* `convexOn_log_shiftedHypergeomSeries_of_meijerGDensity`,
  `kalmykovKarp_turan_of_meijerGDensity`, `kalmykovKarp_turan_of_meijerGDensity_subvector`,
  `karpPrilepkina_rpow_sum_nonneg_of_partial_sums`:
  Subsection 3.5 balanced ($p = q$) and unbalanced ($p \ge q$) Meijer-$G$ Turán corollaries and
  the ordered partial-sum condition for Karp–Prilepkina positivity.

## Source correspondence

* Subsection 3.2, Corollary 3.1: omits parameter balance $\sum_{i=1}^q (b_i - a_i) > 0$; see
  `meijerG_quotient_sign_rule`, `meijerG_generalized_quotient_sign_rule`, and
  `MeijerGCounterexamples.lean`.
* Subsection 3.2, Remark 3.2: `HasPositiveStieltjesFamily`,
  `hasPositiveStieltjesFamily_karpSitnik`, `hasPositiveStieltjesFamily_meijerG`,
  `stieltjes_family_quotient_sign_rule`, `stieltjes_family_generalized_quotient_sign_rule`.
* Subsection 3.2, Proposition 3.3: asserts the two-sided bounds without
  $\sum_{i=1}^q (b_i - a_i) > 0$ on the Meijer-$G$ branch; see `stieltjes_two_sided_bounds`,
  `karpSitnikStieltjes_bounds`, `karpSitnik_stieltjes_bounds`, `meijerGStieltjes_bounds`,
  `meijerG_stieltjes_bounds`, and `MeijerGCounterexamples.lean`.
* Subsection 3.5, Proposition 3.7 and corollaries:
  `convexOn_log_shiftedHypergeomSeries_of_meijerGDensity`,
  `kalmykovKarp_turan_of_meijerGDensity`, `kalmykovKarp_turan_of_meijerGDensity_subvector`,
  `karpPrilepkina_rpow_sum_nonneg_of_partial_sums`.
-/

public section

open Filter Function MeasureTheory Set
open scoped ContDiff ENNReal NNReal Topology

namespace Papers.arxiv_2607_02511

private theorem prod_gamma_ne_zero {q : ℕ} {c : Fin q → ℝ} (hc : ∀ i : Fin q, 0 < c i) :
    (∏ i : Fin q, Real.Gamma (c i)) ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun i _ ↦ (Real.Gamma_pos_of_pos (hc i)).ne'

/-! ### 1. Positive Stieltjes Representing Families and Quotient Monotonicity -/

section PositiveStieltjesFamilies

/-- A family $(\beta_\delta)_{\delta \ge 0}$ of positive finite measures supported on $[0, 1]$
representing ${}_{q+1}F_q(\sigma, \mathbf{a} + \delta; \mathbf{b} + \delta; -x)$ for real
$\sigma \in \mathbb{R}$ as a generalized Stieltjes transform with Radon–Nikodym shift density
$\mathrm{d}\beta_\delta / \mathrm{d}\beta_0(s) = C_\delta s^\delta$ ($C_\delta > 0$)
(Remark 3.2). -/
structure HasPositiveStieltjesFamily (q : ℕ) (a b : Fin q → ℝ) (β : ℝ → Measure ℝ) : Prop where
  measure_compl_Icc_eq_zero : ∀ δ : ℝ, 0 ≤ δ → β δ (Set.Icc (0 : ℝ) 1)ᶜ = 0
  isFiniteMeasure : ∀ δ : ℝ, 0 ≤ δ → IsFiniteMeasure (β δ)
  measure_Icc_pos : ∀ δ : ℝ, 0 ≤ δ → 0 < β δ (Set.Icc (0 : ℝ) 1)
  shift_radonNikodym : ∀ δ : ℝ, 0 ≤ δ → ∃ C : ℝ, 0 < C ∧
    (β δ).restrict (Set.Icc (0 : ℝ) 1) =
      ((β 0).restrict (Set.Icc (0 : ℝ) 1)).withDensity (fun s ↦ ENNReal.ofReal (C * s ^ δ))
  integral_eq_generalized : ∀ δ : ℝ, 0 ≤ δ → ∀ σ : ℝ, ∀ x ∈ Set.Ioo (-1 : ℝ) 1,
    ∫ s in Set.Icc (0 : ℝ) 1, (1 + x * s) ^ (-σ) ∂(β δ) =
      Hypergeometric.generalized (Fin.cons σ (fun i ↦ a i + δ)) (fun i ↦ b i + δ) (-x)

private theorem integrableOn_karpSitnikDensity_of_pos {q : ℕ} {a b : Fin (q + 1) → ℝ}
    (hab : ∀ k : Fin (q + 1), 0 < a k ∧ a k < b k) :
    IntegrableOn (karpSitnikDensity q a b) (Ioo (0 : ℝ) 1) volume := by
  have h1 : IntegrableOn (fun s : ℝ ↦ (1 + s * (0 : ℝ)) ^ (-(1 : ℝ)) * karpSitnikDensity q a b s)
      (Ioo (0 : ℝ) 1) volume := by
    have hpos := karpSitnikStieltjes_pos (1 : ℝ) hab (x := 0) (by norm_num)
    rw [karpSitnikStieltjes_apply] at hpos
    by_contra hnot; rw [integral_undef hnot] at hpos; exact lt_irrefl 0 hpos
  exact h1.congr_fun (fun s _ ↦ by simp) measurableSet_Ioo

private theorem setIntegral_withDensity_ofReal_eq {μ : Measure ℝ} {S : Set ℝ}
    (hS : MeasurableSet S) {w : ℝ → ℝ} (hw_meas : AEStronglyMeasurable w (μ.restrict S))
    (hw_nn : ∀ s ∈ S, 0 ≤ w s) (f : ℝ → ℝ) :
    ∫ s in S, f s ∂((μ.restrict S).withDensity fun s ↦ ENNReal.ofReal (w s)) =
      ∫ s in S, f s * w s ∂μ := by
  have hself : ((μ.restrict S).withDensity fun s ↦ ENNReal.ofReal (w s)).restrict S =
      (μ.restrict S).withDensity fun s ↦ ENNReal.ofReal (w s) := by
    ext A hA; rw [Measure.restrict_apply hA, withDensity_apply _ (hA.inter hS),
      withDensity_apply _ hA, Measure.restrict_restrict hA,
      Measure.restrict_restrict (hA.inter hS), inter_assoc, inter_self]
  rw [hself, integral_withDensity_eq_integral_toReal_smul₀ hw_meas.aemeasurable.ennreal_ofReal
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integral_congr_ae ((ae_restrict_mem hS).mono fun s hs ↦ ?_)
  change (ENNReal.ofReal (w s)).toReal • f s = f s * w s
  rw [ENNReal.toReal_ofReal (hw_nn s hs), smul_eq_mul, mul_comm]

private theorem withDensity_restrict_Ioo_eq_withDensity_mul {w₁ w₂ C : ℝ → ℝ}
    (hw₁_meas : AEStronglyMeasurable w₁ (volume.restrict (Ioo (0 : ℝ) 1)))
    (hC_meas : Measurable C) (hC : ∀ s ∈ Ioo (0 : ℝ) 1, 0 ≤ C s)
    (heq : ∀ s ∈ Ioo (0 : ℝ) 1, w₂ s = C s * w₁ s) :
    ((volume.restrict (Ioo (0 : ℝ) 1)).withDensity fun s ↦ ENNReal.ofReal (w₂ s)).restrict
        (Ioo (0 : ℝ) 1) =
      (((volume.restrict (Ioo (0 : ℝ) 1)).withDensity fun s ↦
          ENNReal.ofReal (w₁ s)).restrict (Ioo (0 : ℝ) 1)).withDensity
        fun s ↦ ENNReal.ofReal (C s) := by
  ext S hS
  rw [Measure.restrict_apply hS, withDensity_apply _ (hS.inter measurableSet_Ioo),
    withDensity_apply _ hS, Measure.restrict_restrict (hS.inter measurableSet_Ioo),
    inter_assoc, inter_self]
  have hsub_meas :
      (((volume.restrict (Ioo (0 : ℝ) 1)).withDensity fun s ↦
          ENNReal.ofReal (w₁ s)).restrict (Ioo (0 : ℝ) 1)).restrict S =
        (volume.restrict (S ∩ Ioo (0 : ℝ) 1)).withDensity fun s ↦ ENNReal.ofReal (w₁ s) := by
    ext A hA; rw [Measure.restrict_apply hA, Measure.restrict_apply (hA.inter hS),
      withDensity_apply _ ((hA.inter hS).inter measurableSet_Ioo), withDensity_apply _ hA,
      Measure.restrict_restrict ((hA.inter hS).inter measurableSet_Ioo),
      Measure.restrict_restrict hA, show (A ∩ S) ∩ Ioo 0 1 ∩ Ioo 0 1 = A ∩ (S ∩ Ioo 0 1) by
        ext x; simp [and_left_comm, and_assoc]]
  rw [hsub_meas, lintegral_withDensity_eq_lintegral_mul₀
    ((hw₁_meas.mono_measure
      (Measure.restrict_mono inter_subset_right le_rfl)).aemeasurable.ennreal_ofReal)
    hC_meas.ennreal_ofReal.aemeasurable]
  refine setLIntegral_congr_fun (hS.inter measurableSet_Ioo) fun s hs ↦ ?_
  simp only [Pi.mul_apply]; rw [heq s hs.2, ENNReal.ofReal_mul (hC s hs.2), mul_comm]

private theorem isProbabilityMeasure_withDensity_Ioo {w : ℝ → ℝ}
    (hint : IntegrableOn w (Ioo (0 : ℝ) 1) volume) (hnn : ∀ s ∈ Ioo (0 : ℝ) 1, 0 ≤ w s)
    (hval : ∫ s in Ioo (0 : ℝ) 1, w s = 1) :
    IsProbabilityMeasure
      ((volume.restrict (Ioo (0 : ℝ) 1)).withDensity fun s ↦ ENNReal.ofReal (w s)) :=
  ⟨by rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hint
      (ae_restrict_of_forall_mem measurableSet_Ioo hnn), hval, ENNReal.ofReal_one]⟩

private theorem finite_and_pos_withDensity_Ioo {w : ℝ → ℝ}
    (hint : IntegrableOn w (Ioo (0 : ℝ) 1) volume) (hnn : ∀ s ∈ Ioo (0 : ℝ) 1, 0 ≤ w s)
    (hval : ∫ s in Ioo (0 : ℝ) 1, w s = 1) :
    IsFiniteMeasure
        ((volume.restrict (Ioo (0 : ℝ) 1)).withDensity fun s ↦ ENNReal.ofReal (w s)) ∧
      0 < ((volume.restrict (Ioo (0 : ℝ) 1)).withDensity fun s ↦ ENNReal.ofReal (w s))
        (Ioo (0 : ℝ) 1) := by
  have _ := isProbabilityMeasure_withDensity_Ioo hint hnn hval
  refine ⟨inferInstance, ?_⟩
  rw [withDensity_apply _ measurableSet_Ioo, Measure.restrict_restrict measurableSet_Ioo,
    inter_self, ← ofReal_integral_eq_lintegral_ofReal hint
      (ae_restrict_of_forall_mem measurableSet_Ioo hnn), hval, ENNReal.ofReal_one]
  exact zero_lt_one

private theorem restrict_Icc_eq_restrict_Ioo_of_compl {μ : Measure ℝ}
    (hμ : μ (Ioo (0 : ℝ) 1)ᶜ = 0) :
    μ.restrict (Icc (0 : ℝ) 1) = μ.restrict (Ioo (0 : ℝ) 1) := by
  refine Measure.restrict_congr_set ?_
  rw [ae_eq_set]
  exact ⟨measure_mono_null (fun _ hs ↦ hs.2) hμ,
    by rw [sdiff_eq_empty.mpr Ioo_subset_Icc_self, measure_empty]⟩

private theorem setIntegral_Icc_eq_Ioo_of_compl {μ : Measure ℝ}
    (hμ : μ (Ioo (0 : ℝ) 1)ᶜ = 0) (f : ℝ → ℝ) :
    ∫ s in Icc (0 : ℝ) 1, f s ∂μ = ∫ s in Ioo (0 : ℝ) 1, f s ∂μ := by
  rw [restrict_Icc_eq_restrict_Ioo_of_compl hμ]

/-- The Karp–Sitnik Stieltjes measure family on $[0, 1]$ induced by the $(q + 1)$-fold
multiplicative Beta convolution density. -/
@[nolint defsWithUnderscore]
noncomputable def karpSitnikStieltjesMeasure (q : ℕ) (a b : Fin (q + 1) → ℝ) (δ : ℝ) :
    Measure ℝ :=
  (volume.restrict (Set.Ioo (0 : ℝ) 1)).withDensity
    (fun s ↦ ENNReal.ofReal (karpSitnikDensity q (fun k ↦ a k + δ) (fun k ↦ b k + δ) s))

/-- Unfolding identity for `karpSitnikStieltjesMeasure`. -/
theorem karpSitnikStieltjesMeasure_def (q : ℕ) (a b : Fin (q + 1) → ℝ) (δ : ℝ) :
    karpSitnikStieltjesMeasure q a b δ =
      (volume.restrict (Set.Ioo (0 : ℝ) 1)).withDensity
        (fun s ↦ ENNReal.ofReal (karpSitnikDensity q (fun k ↦ a k + δ) (fun k ↦ b k + δ) s)) := by
  unfold karpSitnikStieltjesMeasure; rfl

/-- The Karp–Sitnik Beta-convolution measure family satisfies `HasPositiveStieltjesFamily`
whenever $0 < a_k < b_k$ for all $k$ (Remark 3.2). -/
theorem hasPositiveStieltjesFamily_karpSitnik {q : ℕ} {a b : Fin (q + 1) → ℝ}
    (hab : ∀ k : Fin (q + 1), 0 < a k ∧ a k < b k) :
    HasPositiveStieltjesFamily (q + 1) a b (karpSitnikStieltjesMeasure q a b) := by
  have hab_δ : ∀ δ : ℝ, 0 ≤ δ → ∀ k : Fin (q + 1), 0 < a k + δ ∧ a k + δ < b k + δ :=
    fun δ hδ k ↦ ⟨by linarith [(hab k).1], by linarith [(hab k).2]⟩
  have hcompl : ∀ δ : ℝ, karpSitnikStieltjesMeasure q a b δ (Ioo (0 : ℝ) 1)ᶜ = 0 := fun δ ↦ by
    rw [karpSitnikStieltjesMeasure, withDensity_apply _ measurableSet_Ioo.compl]; simp
  have hprob : ∀ {δ : ℝ} (hδ : 0 ≤ δ), IsFiniteMeasure (karpSitnikStieltjesMeasure q a b δ) ∧
      0 < karpSitnikStieltjesMeasure q a b δ (Ioo (0 : ℝ) 1) := fun {δ} hδ ↦
    finite_and_pos_withDensity_Ioo (integrableOn_karpSitnikDensity_of_pos (hab_δ δ hδ))
      (fun s hs ↦ karpSitnikDensity_nonneg (hab_δ δ hδ) hs)
      (integral_karpSitnikDensity (hab_δ δ hδ))
  refine ⟨fun δ _ ↦ measure_mono_null (compl_subset_compl.mpr Ioo_subset_Icc_self) (hcompl δ),
    fun _ hδ ↦ (hprob hδ).1,
    fun _ hδ ↦ (hprob hδ).2.trans_le (measure_mono Ioo_subset_Icc_self),
    fun δ hδ ↦ ?_, fun δ hδ σ x hx ↦ ?_⟩
  · let C : ℝ := ∏ k : Fin (q + 1),
      (Real.Gamma (b k + δ) * Real.Gamma (a k)) / (Real.Gamma (a k + δ) * Real.Gamma (b k))
    have hC_pos : 0 < C := Finset.prod_pos fun k _ ↦ by
      have := (hab k).1; have := (hab k).2
      exact div_pos (mul_pos (Real.Gamma_pos_of_pos (by linarith))
        (Real.Gamma_pos_of_pos (by linarith))) (mul_pos (Real.Gamma_pos_of_pos (by linarith))
        (Real.Gamma_pos_of_pos (by linarith)))
    refine ⟨C, hC_pos, ?_⟩
    rw [restrict_Icc_eq_restrict_Ioo_of_compl (hcompl δ),
      restrict_Icc_eq_restrict_Ioo_of_compl (hcompl 0)]
    simp only [karpSitnikStieltjesMeasure, add_zero]
    exact withDensity_restrict_Ioo_eq_withDensity_mul
      (integrableOn_karpSitnikDensity_of_pos hab).aestronglyMeasurable
      (measurable_const.mul (measurable_id.pow_const δ))
      (fun s hs ↦ mul_nonneg hC_pos.le (Real.rpow_nonneg hs.1.le δ))
      (fun s hs ↦ karpSitnikDensity_shift q hab δ hs)
  · rw [setIntegral_Icc_eq_Ioo_of_compl (hcompl δ), karpSitnikStieltjesMeasure,
      setIntegral_withDensity_ofReal_eq measurableSet_Ioo
        (integrableOn_karpSitnikDensity_of_pos (hab_δ δ hδ)).aestronglyMeasurable
        (fun s hs ↦ karpSitnikDensity_nonneg (hab_δ δ hδ) hs),
      setIntegral_congr_fun measurableSet_Ioo (fun s _ ↦ by simp only [mul_comm x s] : EqOn _
        (fun s : ℝ ↦ (1 + s * x) ^ (-σ) *
          karpSitnikDensity q (fun k ↦ a k + δ) (fun k ↦ b k + δ) s) (Ioo (0 : ℝ) 1)),
      ← karpSitnikStieltjes_apply,
      karpSitnikStieltjes_eq_generalized σ (hab_δ δ hδ) (abs_lt.mpr hx)]

private theorem meijerG_norm_density_props {q : ℕ} {a b : Fin q → ℝ}
    (ha : ∀ i : Fin q, 0 < a i) (hb : ∀ i : Fin q, 0 < b i)
    (hsum : 0 < ∑ i : Fin q, (b i - a i))
    (hnn : ∀ s ∈ Ioo (0 : ℝ) 1, 0 ≤ meijerGDensity q a b s) :
    let w : ℝ → ℝ := fun s ↦
      ((∏ i : Fin q, Real.Gamma (b i)) / (∏ i : Fin q, Real.Gamma (a i))) *
        (meijerGDensity q a b s / s)
    (∀ s ∈ Ioo (0 : ℝ) 1, 0 ≤ w s) ∧ IntegrableOn w (Ioo (0 : ℝ) 1) volume ∧
      ∫ s in Ioo (0 : ℝ) 1, w s = 1 ∧ ∫ s in Ioo (0 : ℝ) 1, s * w s = ∏ i : Fin q, a i / b i := by
  intro w; let N₀ : ℝ := (∏ i : Fin q, Real.Gamma (b i)) / (∏ i : Fin q, Real.Gamma (a i))
  have hN₀_nn : 0 ≤ N₀ := div_nonneg
    (Finset.prod_nonneg fun i _ ↦ (Real.Gamma_pos_of_pos (hb i)).le)
    (Finset.prod_nonneg fun i _ ↦ (Real.Gamma_pos_of_pos (ha i)).le)
  have hint0 : IntegrableOn w (Ioo (0 : ℝ) 1) volume := by
    have hint_rho0 : IntegrableOn (fun s : ℝ ↦ meijerGDensity q a b s / s)
        (Ioo (0 : ℝ) 1) volume := by
      have h0 := integral_rpow_mul_meijerGDensity_div ha hb hsum le_rfl
      simp only [Real.rpow_zero, one_mul, add_zero] at h0
      have hpos : 0 < ∫ s in Ioo (0 : ℝ) 1, meijerGDensity q a b s / s := by
        rw [h0]
        exact div_pos (Finset.prod_pos fun i _ ↦ Real.Gamma_pos_of_pos (ha i))
          (Finset.prod_pos fun i _ ↦ Real.Gamma_pos_of_pos (hb i))
      by_contra hnot; rw [integral_undef hnot] at hpos; exact lt_irrefl 0 hpos
    exact hint_rho0.const_mul N₀
  have hval0 : ∫ s in Ioo (0 : ℝ) 1, w s = 1 := by
    dsimp only [w, N₀]; rw [integral_const_mul]
    have h0 := integral_rpow_mul_meijerGDensity_div ha hb hsum le_rfl
    simp only [Real.rpow_zero, one_mul, add_zero] at h0; rw [h0]
    field_simp [prod_gamma_ne_zero ha, prod_gamma_ne_zero hb]
  have hmean0 : ∫ s in Ioo (0 : ℝ) 1, s * w s = ∏ i : Fin q, a i / b i := by
    have hΓ_succ : ∀ c : Fin q → ℝ, (∀ i, 0 < c i) → (∏ i : Fin q, Real.Gamma (c i + 1)) =
        (∏ i : Fin q, c i) * ∏ i : Fin q, Real.Gamma (c i) := fun c hc ↦ by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun i _ ↦ Real.Gamma_add_one (hc i).ne'
    rw [setIntegral_congr_fun measurableSet_Ioo (fun s _ ↦ by
          dsimp only [w, N₀]; simp only [Real.rpow_one]; ring : EqOn _
          (fun s : ℝ ↦ N₀ * (s ^ (1 : ℝ) * (meijerGDensity q a b s / s))) (Ioo (0 : ℝ) 1)),
      integral_const_mul, integral_rpow_mul_meijerGDensity_div ha hb hsum zero_le_one]
    dsimp only [N₀]; rw [Finset.prod_div_distrib, hΓ_succ a ha, hΓ_succ b hb]
    field_simp [prod_gamma_ne_zero ha, prod_gamma_ne_zero hb,
      prod_gamma_ne_zero fun i ↦ add_pos (hb i) zero_lt_one]
  exact ⟨fun s hs ↦ mul_nonneg hN₀_nn (div_nonneg (hnn s hs) hs.1.le), hint0, hval0, hmean0⟩

private theorem meijerG_shift_hyps {q : ℕ} {a b : Fin q → ℝ}
    (ha : ∀ i : Fin q, 0 < a i) (hb : ∀ i : Fin q, 0 < b i)
    (hsum : 0 < ∑ i : Fin q, (b i - a i))
    (hnn : ∀ s ∈ Ioo (0 : ℝ) 1, 0 ≤ meijerGDensity q a b s) {δ : ℝ} (hδ : 0 ≤ δ) :
    (∀ i : Fin q, 0 < a i + δ) ∧ (∀ i : Fin q, 0 < b i + δ) ∧
      0 < ∑ i : Fin q, ((b i + δ) - (a i + δ)) ∧
      (∀ s ∈ Ioo (0 : ℝ) 1, 0 ≤ meijerGDensity q (fun i ↦ a i + δ) (fun i ↦ b i + δ) s) :=
  ⟨fun i ↦ by linarith [ha i], fun i ↦ by linarith [hb i],
    by simpa [add_sub_add_right_eq_sub] using hsum, fun s hs ↦ by
      rw [meijerGDensity_shift ha hb hsum hδ hs]
      exact mul_nonneg (Real.rpow_nonneg hs.1.le δ) (hnn s hs)⟩

/-- The Meijer-$G$ Stieltjes measure family on $[0, 1]$ normalized by
$\Gamma(\mathbf{b} + \delta) / \Gamma(\mathbf{a} + \delta)$. -/
@[nolint defsWithUnderscore]
noncomputable def meijerGStieltjesMeasure (q : ℕ) (a b : Fin q → ℝ) (δ : ℝ) : Measure ℝ :=
  (volume.restrict (Set.Ioo (0 : ℝ) 1)).withDensity
    (fun s ↦ ENNReal.ofReal
      (((∏ i : Fin q, Real.Gamma (b i + δ)) / (∏ i : Fin q, Real.Gamma (a i + δ))) *
        (meijerGDensity q (fun i ↦ a i + δ) (fun i ↦ b i + δ) s / s)))

/-- Unfolding identity for `meijerGStieltjesMeasure`. -/
theorem meijerGStieltjesMeasure_def (q : ℕ) (a b : Fin q → ℝ) (δ : ℝ) :
    meijerGStieltjesMeasure q a b δ =
      (volume.restrict (Set.Ioo (0 : ℝ) 1)).withDensity
        (fun s ↦ ENNReal.ofReal
          (((∏ i : Fin q, Real.Gamma (b i + δ)) / (∏ i : Fin q, Real.Gamma (a i + δ))) *
            (meijerGDensity q (fun i ↦ a i + δ) (fun i ↦ b i + δ) s / s))) := by
  unfold meijerGStieltjesMeasure; rfl

/-- The Meijer-$G$ measure family satisfies `HasPositiveStieltjesFamily` whenever
$a_i, b_i > 0$, $0 < \sum_i (b_i - a_i)$, and $\rho_{\mathbf{a},\mathbf{b}} \ge 0$ on $(0, 1)$
(Remark 3.2 and Corollary 3.1). -/
theorem hasPositiveStieltjesFamily_meijerG {q : ℕ} {a b : Fin q → ℝ}
    (ha : ∀ i : Fin q, 0 < a i) (hb : ∀ i : Fin q, 0 < b i)
    (hsum : 0 < ∑ i : Fin q, (b i - a i))
    (hnn : ∀ s ∈ Set.Ioo (0 : ℝ) 1, 0 ≤ meijerGDensity q a b s) :
    HasPositiveStieltjesFamily q a b (meijerGStieltjesMeasure q a b) := by
  have hcompl : ∀ δ : ℝ, meijerGStieltjesMeasure q a b δ (Ioo (0 : ℝ) 1)ᶜ = 0 := fun δ ↦ by
    rw [meijerGStieltjesMeasure, withDensity_apply _ measurableSet_Ioo.compl]; simp
  have hmp : ∀ {δ : ℝ} (hδ : 0 ≤ δ), IsFiniteMeasure (meijerGStieltjesMeasure q a b δ) ∧
      0 < meijerGStieltjesMeasure q a b δ (Ioo (0 : ℝ) 1) := fun {δ} hδ ↦ by
    obtain ⟨haδ, hbδ, hsumδ, hnnδ⟩ := meijerG_shift_hyps ha hb hsum hnn hδ
    obtain ⟨h1, h2, h3, _⟩ := meijerG_norm_density_props haδ hbδ hsumδ hnnδ
    exact finite_and_pos_withDensity_Ioo h2 h1 h3
  refine ⟨fun δ _ ↦ measure_mono_null (compl_subset_compl.mpr Ioo_subset_Icc_self) (hcompl δ),
    fun _ hδ ↦ (hmp hδ).1,
    fun _ hδ ↦ (hmp hδ).2.trans_le (measure_mono Ioo_subset_Icc_self),
    fun δ hδ ↦ ?_, fun δ hδ σ x hx ↦ ?_⟩
  · obtain ⟨haδ, hbδ, _, _⟩ := meijerG_shift_hyps ha hb hsum hnn hδ
    obtain ⟨_, hint₀, _, _⟩ := meijerG_norm_density_props ha hb hsum hnn
    let N₀ : ℝ := (∏ i : Fin q, Real.Gamma (b i)) / (∏ i : Fin q, Real.Gamma (a i))
    let Nδ : ℝ := (∏ i : Fin q, Real.Gamma (b i + δ)) / (∏ i : Fin q, Real.Gamma (a i + δ))
    have hN_pos : 0 < Nδ / N₀ := div_pos
      (div_pos (Finset.prod_pos fun i _ ↦ Real.Gamma_pos_of_pos (hbδ i))
        (Finset.prod_pos fun i _ ↦ Real.Gamma_pos_of_pos (haδ i)))
      (div_pos (Finset.prod_pos fun i _ ↦ Real.Gamma_pos_of_pos (hb i))
        (Finset.prod_pos fun i _ ↦ Real.Gamma_pos_of_pos (ha i)))
    refine ⟨Nδ / N₀, hN_pos, ?_⟩
    rw [restrict_Icc_eq_restrict_Ioo_of_compl (hcompl δ),
      restrict_Icc_eq_restrict_Ioo_of_compl (hcompl 0)]
    simp only [meijerGStieltjesMeasure, add_zero]
    refine withDensity_restrict_Ioo_eq_withDensity_mul hint₀.aestronglyMeasurable
      (measurable_const.mul (measurable_id.pow_const δ))
      (fun s hs ↦ mul_nonneg hN_pos.le (Real.rpow_nonneg hs.1.le δ)) fun s hs ↦ ?_
    rw [meijerGDensity_shift ha hb hsum hδ hs]; dsimp only [N₀, Nδ]
    field_simp [prod_gamma_ne_zero ha, prod_gamma_ne_zero hb, prod_gamma_ne_zero haδ, hs.1.ne']
  · obtain ⟨haδ, hbδ, hsumδ, hnnδ⟩ := meijerG_shift_hyps ha hb hsum hnn hδ
    obtain ⟨h1, h2, _, _⟩ := meijerG_norm_density_props haδ hbδ hsumδ hnnδ
    rw [setIntegral_Icc_eq_Ioo_of_compl (hcompl δ), meijerGStieltjesMeasure,
      setIntegral_withDensity_ofReal_eq measurableSet_Ioo h2.aestronglyMeasurable h1,
      setIntegral_congr_fun measurableSet_Ioo (fun s _ ↦ by ring : EqOn _
        (fun s : ℝ ↦ ((∏ i : Fin q, Real.Gamma (b i + δ)) / (∏ i : Fin q, Real.Gamma (a i + δ))) *
          ((1 + x * s) ^ (-σ) * (meijerGDensity q (fun i ↦ a i + δ) (fun i ↦ b i + δ) s / s)))
        (Ioo (0 : ℝ) 1)),
      integral_const_mul, ← meijerGStieltjes_apply,
      meijerGStieltjes_eq_generalized σ haδ hbδ hsumδ hnnδ (abs_lt.mpr hx)]

private theorem one_add_mul_pos_of_Icc' {r s : ℝ} (hr : -1 < r) (hs : s ∈ Icc (0 : ℝ) 1) :
    0 < 1 + r * s := by by_cases hr0 : 0 ≤ r <;> nlinarith [hs.1, hs.2]

private theorem rpow_one_add_mul_le_of_Icc' {c d : ℝ} (hc : -1 < c) (γ : ℝ) :
    ∃ M : ℝ, 0 < M ∧ ∀ r ∈ Icc c d, ∀ s ∈ Icc (0 : ℝ) 1, (1 + r * s) ^ γ ≤ M := by
  let lo : ℝ := min 1 (1 + c); let hi : ℝ := 1 + max 0 d
  have hlo : 0 < lo := lt_min zero_lt_one (by linarith)
  refine ⟨max (lo ^ γ) (hi ^ γ),
    lt_of_lt_of_le (Real.rpow_pos_of_pos hlo γ) (le_max_left _ _), fun r hr s hs ↦ ?_⟩
  have hpos : 0 < 1 + r * s := one_add_mul_pos_of_Icc' (hc.trans_le hr.1) hs
  have h_lo : lo ≤ 1 + r * s := by
    by_cases hr0 : 0 ≤ r <;> [exact (min_le_left _ _).trans (by nlinarith [hs.1]);
      exact (min_le_right _ _).trans (by push Not at hr0; nlinarith [hs.2, hr.1])]
  have h_hi : 1 + r * s ≤ hi := by
    have := hr.2.trans (le_max_right 0 d); have := le_max_left 0 d
    dsimp only [hi]; nlinarith [hs.1, hs.2]
  rcases le_or_gt 0 γ with hγ | hγ
  · exact (Real.rpow_le_rpow hpos.le h_hi hγ).trans (le_max_right _ _)
  · exact (Real.rpow_le_rpow_of_nonpos hlo h_lo hγ.le).trans (le_max_left _ _)

private theorem hasDerivAt_rpow_one_add_mul_left' {r s : ℝ} (hr : -1 < r)
    (hs : s ∈ Icc (0 : ℝ) 1) (γ : ℝ) :
    HasDerivAt (fun u : ℝ ↦ (1 + u * s) ^ γ) (γ * s * (1 + r * s) ^ (γ - 1)) r := by
  have hlin : HasDerivAt (fun u : ℝ ↦ 1 + u * s) s r := by
    convert (hasDerivAt_const r (1 : ℝ)).add ((hasDerivAt_id' r).mul_const s) using 1; ring
  convert hlin.rpow_const (Or.inl (one_add_mul_pos_of_Icc' hr hs).ne') using 1; ring

private theorem integrableOn_rpow_one_add_mul_Ioc {μ : Measure ℝ} [IsFiniteMeasure μ]
    (σ : ℝ) {r : ℝ} (hr : -1 < r) :
    IntegrableOn (fun s : ℝ ↦ (1 + r * s) ^ (-σ)) (Ioc (0 : ℝ) 1) μ := by
  obtain ⟨M, hM_pos, hM⟩ := rpow_one_add_mul_le_of_Icc' hr (d := r) (-σ)
  refine (integrableOn_const (C := M) (hs := measure_ne_top μ _)).mono'
    (((measurable_const.add (measurable_const.mul measurable_id)).pow_const
      (-σ)).aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
  rw [Real.norm_of_nonneg (Real.rpow_pos_of_pos (one_add_mul_pos_of_Icc' hr
    (Ioc_subset_Icc_self hs)) (-σ)).le]
  exact hM r ⟨le_rfl, le_rfl⟩ s (Ioc_subset_Icc_self hs)

private theorem hasParamRegularity_stieltjes_finiteMeasure {μ : Measure ℝ} [IsFiniteMeasure μ]
    (σ : ℝ) {ρ : ℝ → ℝ} (hρ_meas : Measurable ρ) (hρ_pos : ∀ s ∈ Ioc (0 : ℝ) 1, 0 < ρ s)
    (hρ_le : ∀ s ∈ Ioc (0 : ℝ) 1, ρ s ≤ 1) :
    HasParamRegularity μ (Ioc (0 : ℝ) 1) (Ioi (-1 : ℝ))
      (fun r s ↦ (1 + r * s) ^ (-σ) * ρ s) where
  pos r hr s hs :=
    mul_pos (Real.rpow_pos_of_pos (one_add_mul_pos_of_Icc' hr (Ioc_subset_Icc_self hs)) (-σ))
      (hρ_pos s hs)
  contDiffOn_log s hs := by
    have hlin : ContDiffOn ℝ 1 (fun r : ℝ ↦ 1 + r * s) (Ioi (-1 : ℝ)) :=
      contDiffOn_const.add (contDiffOn_id.mul contDiffOn_const)
    have hrpow : ContDiffOn ℝ 1 (fun r : ℝ ↦ (1 + r * s) ^ (-σ)) (Ioi (-1 : ℝ)) := fun r hr ↦
      (((hlin r hr).contDiffAt (isOpen_Ioi.mem_nhds hr)).rpow
        (contDiffAt_const (n := 1))
        (one_add_mul_pos_of_Icc' hr (Ioc_subset_Icc_self hs)).ne').contDiffWithinAt
    exact (hrpow.mul contDiffOn_const).log fun r hr ↦
      (mul_pos (Real.rpow_pos_of_pos (one_add_mul_pos_of_Icc' hr (Ioc_subset_Icc_self hs)) (-σ))
        (hρ_pos s hs)).ne'
  integrableOn r hr := by
    obtain ⟨M, hM_pos, hM⟩ := rpow_one_add_mul_le_of_Icc' hr (d := r) (-σ)
    refine (integrableOn_const (C := M) (hs := measure_ne_top μ _)).mono'
      ((((measurable_const.add (measurable_const.mul measurable_id)).pow_const (-σ)).mul
        hρ_meas).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    rw [Real.norm_of_nonneg (mul_nonneg
      (Real.rpow_pos_of_pos (one_add_mul_pos_of_Icc' hr (Ioc_subset_Icc_self hs)) (-σ)).le
      (hρ_pos s hs).le)]
    exact (mul_le_mul (hM r ⟨le_rfl, le_rfl⟩ s (Ioc_subset_Icc_self hs)) (hρ_le s hs)
      (hρ_pos s hs).le hM_pos.le).trans_eq (mul_one M)
  exists_majorant c d hcd hsub := by
    have hc : -1 < c := hsub (left_mem_Icc.mpr hcd)
    obtain ⟨M, _, hM⟩ := rpow_one_add_mul_le_of_Icc' hc (d := d) (-σ - 1)
    refine ⟨fun _ ↦ |σ| * M, integrableOn_const (hs := measure_ne_top μ _),
      ae_restrict_of_forall_mem measurableSet_Ioc fun s hs r hr ↦ ?_⟩
    have hs_icc := Ioc_subset_Icc_self hs
    rw [((hasDerivAt_rpow_one_add_mul_left' (hc.trans_le hr.1) hs_icc (-σ)).mul_const (ρ s)).deriv]
    have hpos : 0 < 1 + r * s := one_add_mul_pos_of_Icc' (hc.trans_le hr.1) hs_icc
    simp_rw [abs_mul, abs_neg, abs_of_pos hs.1, abs_of_pos (hρ_pos s hs),
      abs_of_pos (Real.rpow_pos_of_pos hpos (-σ - 1))]
    exact (mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hs.2 (abs_nonneg σ))
      (hM r hr s hs_icc) (Real.rpow_pos_of_pos hpos _).le (by positivity)) (hρ_le s hs)
      (hρ_pos s hs).le (by positivity)).trans_eq (by ring)

private theorem oneParamKernel_stieltjes_finiteMeasure_eq (σ : ℝ) {ρ : ℝ → ℝ}
    {x : ℝ} (hx : -1 < x) {s : ℝ} (hs : s ∈ Ioc (0 : ℝ) 1) (hρ : 0 < ρ s) :
    oneParamKernel (fun r t ↦ (1 + r * t) ^ (-σ) * ρ t) x s = -σ * s / (1 + x * s) := by
  have hs_icc := Ioc_subset_Icc_self hs
  have hd := (hasDerivAt_rpow_one_add_mul_left' hx hs_icc (-σ)).mul_const (ρ s)
  have hpos : 0 < 1 + x * s := one_add_mul_pos_of_Icc' hx hs_icc
  have hw_pos : 0 < (1 + x * s) ^ (-σ) * ρ s := mul_pos (Real.rpow_pos_of_pos hpos (-σ)) hρ
  rw [oneParamKernel_def, deriv.log hd.differentiableAt hw_pos.ne', hd.deriv,
    show (1 + x * s) ^ (-σ - 1) = (1 + x * s) ^ (-σ) * (1 + x * s)⁻¹ by
      rw [sub_eq_add_neg, Real.rpow_add hpos, Real.rpow_neg_one]]
  have hpos' : 0 < 1 + s * x := by rw [mul_comm s x]; exact hpos
  field_simp [hw_pos.ne', hpos.ne', hpos'.ne', (Real.rpow_pos_of_pos hpos' (-σ)).ne', hρ.ne']

/-- **General Stieltjes Quotient Sign Rule (Remark 3.2)**:
for any positive finite representing family $(\beta_\delta)_{\delta \ge 0}$ on $[0, 1]$
satisfying `HasPositiveStieltjesFamily`, $\delta > 0$, $x > -1$, and $\sigma \in \mathbb{R}$,
$$-\mathrm{sgn}(\sigma)\,\partial_x
  \frac{\int_0^1 (1 + x s)^{-\sigma}\,\beta_\delta(\mathrm{d}s)}
       {\int_0^1 (1 + x s)^{-\sigma}\,\beta_0(\mathrm{d}s)} \ge 0.$$ -/
theorem stieltjes_family_quotient_sign_rule {q : ℕ} {a b : Fin q → ℝ} {β : ℝ → Measure ℝ}
    (hβ : HasPositiveStieltjesFamily q a b β) {δ : ℝ} (hδ : 0 < δ) {x : ℝ} (hx : -1 < x)
    (σ : ℝ) :
    0 ≤ -sgn σ * deriv (fun t : ℝ ↦
      (∫ s in Set.Icc (0 : ℝ) 1, (1 + t * s) ^ (-σ) ∂(β δ)) /
        (∫ s in Set.Icc (0 : ℝ) 1, (1 + t * s) ^ (-σ) ∂(β 0))) x := by
  by_cases hσ : σ = 0
  · rw [hσ]; simp
  have hfin0 : IsFiniteMeasure (β 0) := hβ.isFiniteMeasure 0 le_rfl
  have hfinδ : IsFiniteMeasure (β δ) := hβ.isFiniteMeasure δ hδ.le
  obtain ⟨C, hC, hRN⟩ := hβ.shift_radonNikodym δ hδ.le
  have hRN_Ioc : (β δ).restrict (Ioc (0 : ℝ) 1) =
      ((β 0).restrict (Ioc (0 : ℝ) 1)).withDensity (fun s ↦ ENNReal.ofReal (C * s ^ δ)) := by
    have hrw : ∀ μ : Measure ℝ, (μ.restrict (Icc (0 : ℝ) 1)).restrict (Ioc (0 : ℝ) 1) =
        μ.restrict (Ioc (0 : ℝ) 1) := fun μ ↦ by
      rw [Measure.restrict_restrict measurableSet_Ioc, inter_eq_left.mpr Ioc_subset_Icc_self]
    have hrw_wd : ∀ (μ : Measure ℝ) (f : ℝ → ℝ≥0∞),
        (μ.withDensity f).restrict (Ioc (0 : ℝ) 1) = (μ.restrict (Ioc (0 : ℝ) 1)).withDensity f :=
      fun μ f ↦ by
        ext A hA
        rw [Measure.restrict_apply hA, withDensity_apply _ (hA.inter measurableSet_Ioc),
          withDensity_apply _ hA, Measure.restrict_restrict hA]
    rw [← hrw (β δ), hRN, hrw_wd, hrw (β 0)]
  have hβδ_zero : β δ ({0} : Set ℝ) = 0 := by
    have hsub0 : ({0} : Set ℝ) ⊆ Icc (0 : ℝ) 1 := singleton_subset_iff.mpr ⟨le_rfl, zero_le_one⟩
    rw [show β δ ({0} : Set ℝ) = ((β δ).restrict (Icc (0 : ℝ) 1)) ({0} : Set ℝ) by
        rw [Measure.restrict_apply (MeasurableSet.singleton (0 : ℝ)), inter_eq_left.mpr hsub0],
      hRN, withDensity_apply _ (MeasurableSet.singleton (0 : ℝ))]
    calc ∫⁻ s in ({0} : Set ℝ), ENNReal.ofReal (C * s ^ δ) ∂((β 0).restrict (Icc (0 : ℝ) 1))
        = ∫⁻ _s in ({0} : Set ℝ), 0 ∂((β 0).restrict (Icc (0 : ℝ) 1)) := by
            refine setLIntegral_congr_fun (MeasurableSet.singleton (0 : ℝ)) fun s hs ↦ ?_
            simp [mem_singleton_iff.mp hs, Real.zero_rpow hδ.ne']
      _ = 0 := by simp
  have hIcc_split : Icc (0 : ℝ) 1 = ({0} : Set ℝ) ∪ Ioc (0 : ℝ) 1 := by
    ext s; simp only [mem_Icc, mem_union, mem_singleton_iff, mem_Ioc]
    constructor
    · rintro ⟨hs0, hs1⟩
      rcases eq_or_lt_of_le hs0 with rfl | hlt
      · exact Or.inl rfl
      · exact Or.inr ⟨hlt, hs1⟩
    · rintro (rfl | ⟨hs0, hs1⟩) <;> [exact ⟨le_rfl, zero_le_one⟩; exact ⟨hs0.le, hs1⟩]
  have hdisj : Disjoint ({0} : Set ℝ) (Ioc (0 : ℝ) 1) :=
    Set.disjoint_singleton_left.mpr fun h ↦ h.1.ne' rfl
  have hβδ_pos : 0 < β δ (Ioc (0 : ℝ) 1) := by
    have hu := hβ.measure_Icc_pos δ hδ.le
    rwa [hIcc_split, measure_union hdisj measurableSet_Ioc, hβδ_zero, zero_add] at hu
  have hβ0_pos : 0 < β 0 (Ioc (0 : ℝ) 1) := by
    by_contra hnot
    have h0 : β 0 (Ioc (0 : ℝ) 1) = 0 := le_antisymm (not_lt.mp hnot) (by positivity)
    have hδ0 : β δ (Ioc (0 : ℝ) 1) = 0 := by
      calc β δ (Ioc (0 : ℝ) 1)
          = ((β δ).restrict (Ioc (0 : ℝ) 1)) (Ioc (0 : ℝ) 1) := by
              rw [Measure.restrict_apply measurableSet_Ioc, inter_self]
        _ = (((β 0).restrict (Ioc (0 : ℝ) 1)).withDensity
              (fun s ↦ ENNReal.ofReal (C * s ^ δ))) (Ioc (0 : ℝ) 1) := by rw [hRN_Ioc]
        _ = 0 := by
            rw [Measure.restrict_eq_zero.mpr h0, withDensity_apply _ measurableSet_Ioc]; simp
    exact hβδ_pos.ne' hδ0
  let ρδ : ℝ → ℝ := fun s ↦ s ^ δ; let ρ₀ : ℝ → ℝ := fun _ ↦ 1
  let w : ℝ → ℝ → ℝ → ℝ := fun r θ s ↦ (1 + r * s) ^ (-σ) * (if θ = 0 then ρ₀ s else ρδ s)
  have hwδ_eq : (fun r s ↦ w r δ s) = fun r s ↦ (1 + r * s) ^ (-σ) * ρδ s := by
    ext r s; simp [w, hδ.ne']
  have hw₀_eq : (fun r s ↦ w r 0 s) = fun r s ↦ (1 + r * s) ^ (-σ) * ρ₀ s := by ext r s; simp [w]
  have hregδ : HasParamRegularity (β 0) (Ioc (0 : ℝ) 1) (Ioi (-1 : ℝ)) (fun r s ↦ w r δ s) := by
    rw [hwδ_eq]; exact hasParamRegularity_stieltjes_finiteMeasure σ (measurable_id.pow_const δ)
      (fun s hs ↦ Real.rpow_pos_of_pos hs.1 δ) (fun s hs ↦ Real.rpow_le_one hs.1.le hs.2 hδ.le)
  have hreg₀ : HasParamRegularity (β 0) (Ioc (0 : ℝ) 1) (Ioi (-1 : ℝ)) (fun r s ↦ w r 0 s) := by
    rw [hw₀_eq]; exact hasParamRegularity_stieltjes_finiteMeasure σ measurable_const
      (fun _ _ ↦ zero_lt_one) (fun _ _ ↦ le_rfl)
  have hk_congr : EqOn (lambdaKernel w x δ)
      (fun s : ℝ ↦ -σ * s / (1 + x * s)) (Ioc (0 : ℝ) 1) := fun s hs ↦ by
    rw [lambdaKernel_def]
    change deriv (fun r ↦ Real.log ((fun r s ↦ w r δ s) r s)) x = -σ * s / (1 + x * s)
    rw [hwδ_eq]
    exact oneParamKernel_stieltjes_finiteMeasure_eq σ hx hs (Real.rpow_pos_of_pos hs.1 δ)
  have hk : ∀ s ∈ Ioc (0 : ℝ) 1, lambdaKernel w x δ s = lambdaKernel w x 0 s := fun s hs ↦ by
    rw [hk_congr hs, lambdaKernel_def]; symm
    change deriv (fun r ↦ Real.log ((fun r s ↦ w r 0 s) r s)) x = -σ * s / (1 + x * s)
    rw [hw₀_eq]; exact oneParamKernel_stieltjes_finiteMeasure_eq σ hx hs zero_lt_one
  have hJ_nontriv : (Ioc (0 : ℝ) 1).Nontrivial :=
    ⟨1 / 4, by norm_num, 3 / 4, by norm_num, by norm_num⟩
  have hdiff : ∀ s₁ ∈ Ioc (0 : ℝ) 1, ∀ s₂ ∈ Ioc (0 : ℝ) 1,
      lambdaKernel w x δ s₂ - lambdaKernel w x δ s₁ =
        -σ * (s₂ - s₁) / ((1 + x * s₂) * (1 + x * s₁)) := fun s₁ hs₁ s₂ hs₂ ↦ by
    rw [hk_congr hs₁, hk_congr hs₂]
    have h1 : 1 + x * s₁ ≠ 0 := (one_add_mul_pos_of_Icc' hx (Ioc_subset_Icc_self hs₁)).ne'
    have h2 : 1 + x * s₂ ≠ 0 := (one_add_mul_pos_of_Icc' hx (Ioc_subset_Icc_self hs₂)).ne'
    field_simp [h1, h2, (show 1 + s₂ * x ≠ 0 from fun h ↦ h2 (by linear_combination h))]; ring
  obtain ⟨hk_mono, hk_sign⟩ :
      (MonotoneOn (lambdaKernel w x δ) (Ioc (0 : ℝ) 1) ∨
        AntitoneOn (lambdaKernel w x δ) (Ioc (0 : ℝ) 1)) ∧
      monotonicitySignOn (Ioc (0 : ℝ) 1) (lambdaKernel w x δ) = -sgn σ := by
    rcases lt_or_gt_of_ne hσ with hσ_neg | hσ_pos
    · have hm : StrictMonoOn (lambdaKernel w x δ) (Ioc (0 : ℝ) 1) := fun s₁ hs₁ s₂ hs₂ hlt ↦ by
        rw [← sub_pos, hdiff s₁ hs₁ s₂ hs₂]
        exact div_pos (mul_pos (neg_pos.mpr hσ_neg) (sub_pos.mpr hlt))
          (mul_pos (one_add_mul_pos_of_Icc' hx (Ioc_subset_Icc_self hs₂))
            (one_add_mul_pos_of_Icc' hx (Ioc_subset_Icc_self hs₁)))
      rw [sgn_of_neg hσ_neg, neg_neg]
      exact ⟨Or.inl hm.monotoneOn, monotonicitySignOn_of_strictMonoOn hJ_nontriv hm⟩
    · have ha : StrictAntiOn (lambdaKernel w x δ) (Ioc (0 : ℝ) 1) := fun s₁ hs₁ s₂ hs₂ hlt ↦ by
        rw [← sub_neg, hdiff s₁ hs₁ s₂ hs₂]
        exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (neg_lt_zero.mpr hσ_pos)
          (sub_pos.mpr hlt)) (mul_pos (one_add_mul_pos_of_Icc' hx (Ioc_subset_Icc_self hs₂))
          (one_add_mul_pos_of_Icc' hx (Ioc_subset_Icc_self hs₁)))
      rw [sgn_of_pos hσ_pos]
      exact ⟨Or.inr ha.antitoneOn, monotonicitySignOn_of_strictAntiOn hJ_nontriv ha⟩
  have hl_congr : EqOn (weightRatio w x δ 0) ρδ (Ioc (0 : ℝ) 1) := fun s hs ↦ by
    rw [weightRatio_apply, congrFun (congrFun hwδ_eq x) s, congrFun (congrFun hw₀_eq x) s]
    dsimp only [ρ₀]
    field_simp [(Real.rpow_pos_of_pos
      (one_add_mul_pos_of_Icc' hx (Ioc_subset_Icc_self hs)) (-σ)).ne']
  have hl_smono : StrictMonoOn (weightRatio w x δ 0) (Ioc (0 : ℝ) 1) := fun s₁ hs₁ s₂ hs₂ hlt ↦ by
    rw [hl_congr hs₁, hl_congr hs₂]; exact Real.rpow_lt_rpow hs₁.1.le hlt hδ
  have hrule := oneKernel_quotient_sign_rule measurableSet_Ioc hβ0_pos
    isOpen_Ioi hregδ hreg₀ hx hk hk_mono (Or.inl hl_smono.monotoneOn)
  rw [hk_sign, monotonicitySignOn_of_strictMonoOn hJ_nontriv hl_smono, mul_one] at hrule
  let N : ℝ → ℝ := fun t ↦ ∫ s in Ioc (0 : ℝ) 1, (1 + t * s) ^ (-σ) ∂(β δ)
  let D₀ : ℝ → ℝ := fun t ↦ ∫ s in Ioc (0 : ℝ) 1, (1 + t * s) ^ (-σ) ∂(β 0)
  let c₀ : ℝ := (β 0).real {0}
  have hc₀ : 0 ≤ c₀ := ENNReal.toReal_nonneg
  have hnum : ∀ t : ℝ, C * weightIntegral (β 0) (Ioc (0 : ℝ) 1) w t δ = N t := fun t ↦ by
    dsimp only [N]
    rw [hRN_Ioc, integral_withDensity_eq_integral_toReal_smul₀
        ((measurable_id'.pow_const δ).const_mul C).aemeasurable.ennreal_ofReal
        (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top), weightIntegral_def, ← integral_const_mul]
    refine integral_congr_ae ((ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦ ?_)
    change C * w t δ s = (ENNReal.ofReal (C * s ^ δ)).toReal • (1 + t * s) ^ (-σ)
    rw [ENNReal.toReal_ofReal (mul_nonneg hC.le (Real.rpow_nonneg hs.1.le δ)), smul_eq_mul]
    dsimp only [w, ρδ]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h hδ.ne']; ring
  have hden : ∀ t : ℝ, weightIntegral (β 0) (Ioc (0 : ℝ) 1) w t 0 = D₀ t := fun t ↦ by
    dsimp only [D₀]; rw [weightIntegral_def]
    exact setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ by simp [w, ρ₀]
  have hquot_eq : (fun r ↦ weightIntegral (β 0) (Ioc (0 : ℝ) 1) w r δ /
        weightIntegral (β 0) (Ioc (0 : ℝ) 1) w r 0) = fun t : ℝ ↦ C⁻¹ * (N t / D₀ t) := by
    ext t; rw [← hnum t, hden t]; field_simp [hC.ne']
  rw [hquot_eq, deriv_const_mul_field, mul_left_comm (-sgn σ) C⁻¹] at hrule
  have hND₀_nonneg : 0 ≤ -sgn σ * deriv (fun t : ℝ ↦ N t / D₀ t) x :=
    nonneg_of_mul_nonneg_right hrule (inv_pos.mpr hC)
  have hN_has_deriv : HasDerivAt N (C * ∫ s in Ioc (0 : ℝ) 1, deriv (fun r ↦ w r δ s) x ∂(β 0)) x :=
    ((hregδ.hasDerivAt_weightIntegral measurableSet_Ioc isOpen_Ioi hx).2.const_mul
      C).congr_of_eventuallyEq (Eventually.of_forall fun t ↦ (hnum t).symm)
  have hN_has : HasDerivAt N (deriv N x) x := hN_has_deriv.differentiableAt.hasDerivAt
  have hD₀_has : HasDerivAt D₀ (deriv D₀ x) x :=
    ((hreg₀.hasDerivAt_weightIntegral measurableSet_Ioc isOpen_Ioi hx).2.congr_of_eventuallyEq
      (Eventually.of_forall fun t ↦ (hden t).symm)).differentiableAt.hasDerivAt
  have hD₀_pos : 0 < D₀ x := by
    rw [← hden x]
    exact weightIntegral_pos measurableSet_Ioc hβ0_pos (hreg₀.integrableOn x hx) (hreg₀.pos x hx)
  have hderiv_N_sign : 0 ≤ -sgn σ * deriv N x := by
    rw [hN_has_deriv.deriv, mul_left_comm (-sgn σ) C, ← integral_const_mul (-sgn σ)]
    refine mul_nonneg hC.le (setIntegral_nonneg measurableSet_Ioc fun s hs ↦ ?_)
    have hws : HasDerivAt (fun r ↦ w r δ s) ((-σ) * s * (1 + x * s) ^ (-σ - 1) * ρδ s) x := by
      have hfun : (fun r ↦ w r δ s) = fun r ↦ (1 + r * s) ^ (-σ) * ρδ s :=
        funext fun r ↦ congrFun (congrFun hwδ_eq r) s
      rw [hfun]
      exact (hasDerivAt_rpow_one_add_mul_left' hx (Ioc_subset_Icc_self hs) (-σ)).mul_const (ρδ s)
    rw [hws.deriv]
    have hsgnσ : 0 ≤ sgn σ * σ := by
      rcases lt_or_gt_of_ne hσ with hneg | hpos
      · rw [sgn_of_neg hneg]; linarith
      · rw [sgn_of_pos hpos]; linarith
    have hpos_xs : 0 < 1 + x * s := one_add_mul_pos_of_Icc' hx (Ioc_subset_Icc_self hs)
    calc 0 ≤ (sgn σ * σ) * s * (1 + x * s) ^ (-σ - 1) * ρδ s :=
          mul_nonneg (mul_nonneg (mul_nonneg hsgnσ hs.1.le)
            (Real.rpow_pos_of_pos hpos_xs _).le) (Real.rpow_nonneg hs.1.le δ)
      _ = -sgn σ * ((-σ) * s * (1 + x * s) ^ (-σ - 1) * ρδ s) := by ring
  have hev : (fun t : ℝ ↦
      (∫ s in Set.Icc (0 : ℝ) 1, (1 + t * s) ^ (-σ) ∂(β δ)) /
        (∫ s in Set.Icc (0 : ℝ) 1, (1 + t * s) ^ (-σ) ∂(β 0))) =ᶠ[𝓝 x]
      fun t : ℝ ↦ N t / (c₀ + D₀ t) := by
    refine Filter.eventuallyEq_of_mem (isOpen_Ioi.mem_nhds hx) fun t (ht : -1 < t) ↦ ?_
    have hint0_sing : ∀ {μ : Measure ℝ}, IsFiniteMeasure μ →
        IntegrableOn (fun s : ℝ ↦ (1 + t * s) ^ (-σ)) ({0} : Set ℝ) μ := fun {μ} _ ↦
      (integrableOn_const (C := (1 : ℝ)) (hs := measure_ne_top μ _)).congr_fun
        (fun s hs ↦ by simp [mem_singleton_iff.mp hs]) (MeasurableSet.singleton (0 : ℝ))
    have hN_eq : ∫ s in Icc (0 : ℝ) 1, (1 + t * s) ^ (-σ) ∂(β δ) = N t := by
      rw [hIcc_split, setIntegral_union hdisj measurableSet_Ioc (hint0_sing hfinδ)
        (integrableOn_rpow_one_add_mul_Ioc σ ht)]
      have hzero : ∫ s in ({0} : Set ℝ), (1 + t * s) ^ (-σ) ∂(β δ) = 0 := by
        rw [Measure.restrict_eq_zero.mpr hβδ_zero, integral_zero_measure]
      rw [hzero, zero_add]
    have hD_eq : ∫ s in Icc (0 : ℝ) 1, (1 + t * s) ^ (-σ) ∂(β 0) = c₀ + D₀ t := by
      rw [hIcc_split, setIntegral_union hdisj measurableSet_Ioc (hint0_sing hfin0)
        (integrableOn_rpow_one_add_mul_Ioc σ ht)]
      have hzero : ∫ s in ({0} : Set ℝ), (1 + t * s) ^ (-σ) ∂(β 0) = c₀ := by
        rw [setIntegral_congr_fun (MeasurableSet.singleton (0 : ℝ))
          (fun s hs ↦ by simp [mem_singleton_iff.mp hs] :
            EqOn (fun s : ℝ ↦ (1 + t * s) ^ (-σ)) (fun _ ↦ (1 : ℝ)) {0}),
          setIntegral_const, smul_eq_mul, mul_one]
      rw [hzero]
    rw [hN_eq, hD_eq]
  rw [hev.deriv_eq]
  have hden_pos : 0 < c₀ + D₀ x := by linarith
  have hq1 : deriv (fun t : ℝ ↦ N t / D₀ t) x =
      (deriv N x * D₀ x - N x * deriv D₀ x) / D₀ x ^ 2 :=
    (hN_has.fun_div hD₀_has hD₀_pos.ne').deriv
  have hq2 : deriv (fun t : ℝ ↦ N t / (c₀ + D₀ t)) x =
      (deriv N x * (c₀ + D₀ x) - N x * deriv D₀ x) / (c₀ + D₀ x) ^ 2 :=
    (hN_has.fun_div (hD₀_has.const_add c₀) hden_pos.ne').deriv
  have hcomb : -sgn σ * deriv (fun t : ℝ ↦ N t / (c₀ + D₀ t)) x =
      (c₀ * (-sgn σ * deriv N x) + D₀ x ^ 2 * (-sgn σ * deriv (fun t : ℝ ↦ N t / D₀ t) x)) /
        (c₀ + D₀ x) ^ 2 := by
    rw [hq1, hq2]
    field_simp [hD₀_pos.ne', hden_pos.ne']
    ring
  rw [hcomb]
  exact div_nonneg (add_nonneg (mul_nonneg hc₀ hderiv_N_sign)
    (mul_nonneg (sq_nonneg _) hND₀_nonneg)) (sq_nonneg _)

/-- Hypergeometric form of `stieltjes_family_quotient_sign_rule` on $(-1, 1)$ for all real
$\sigma \in \mathbb{R}$ and $\delta > 0$:
$$-\mathrm{sgn}(\sigma)\,\partial_x
  \frac{{}_{q+1}F_q(\sigma, \mathbf{a} + \delta; \mathbf{b} + \delta; -x)}
       {{}_{q+1}F_q(\sigma, \mathbf{a}; \mathbf{b}; -x)} \ge 0.$$ -/
theorem stieltjes_family_generalized_quotient_sign_rule {q : ℕ} {a b : Fin q → ℝ}
    {β : ℝ → Measure ℝ} (hβ : HasPositiveStieltjesFamily q a b β)
    (σ : ℝ) {δ : ℝ} (hδ : 0 < δ) {x : ℝ} (hx : x ∈ Set.Ioo (-1 : ℝ) 1) :
    0 ≤ -sgn σ * deriv (fun t : ℝ ↦
      Hypergeometric.generalized (Fin.cons σ (fun i ↦ a i + δ)) (fun i ↦ b i + δ) (-t) /
        Hypergeometric.generalized (Fin.cons σ a) b (-t)) x := by
  have hev : (fun t : ℝ ↦
      Hypergeometric.generalized (Fin.cons σ (fun i ↦ a i + δ)) (fun i ↦ b i + δ) (-t) /
        Hypergeometric.generalized (Fin.cons σ a) b (-t)) =ᶠ[𝓝 x]
      fun t : ℝ ↦ (∫ s in Icc (0 : ℝ) 1, (1 + t * s) ^ (-σ) ∂(β δ)) /
        (∫ s in Icc (0 : ℝ) 1, (1 + t * s) ^ (-σ) ∂(β 0)) :=
    Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hx) fun t ht ↦ by
      have h0 := hβ.integral_eq_generalized 0 le_rfl σ t ht
      simp only [add_zero] at h0; rw [hβ.integral_eq_generalized δ hδ.le σ t ht, h0]
  have hrule := stieltjes_family_quotient_sign_rule hβ hδ hx.1 σ
  rwa [hev.deriv_eq]

private theorem integral_meijerGStieltjesMeasure_eq {q : ℕ} {a b : Fin q → ℝ}
    (ha : ∀ i : Fin q, 0 < a i) (hb : ∀ i : Fin q, 0 < b i)
    (hsum : 0 < ∑ i : Fin q, (b i - a i))
    (hnn : ∀ s ∈ Ioo (0 : ℝ) 1, 0 ≤ meijerGDensity q a b s) (σ t : ℝ) :
    ∫ s in Ioo (0 : ℝ) 1, (1 + t * s) ^ (-σ) ∂(meijerGStieltjesMeasure q a b 0) =
      meijerGStieltjes q σ a b t := by
  obtain ⟨h1, h2, _, _⟩ := meijerG_norm_density_props ha hb hsum hnn
  simp only [meijerGStieltjesMeasure, add_zero]
  rw [setIntegral_withDensity_ofReal_eq measurableSet_Ioo h2.aestronglyMeasurable h1,
    setIntegral_congr_fun measurableSet_Ioo (fun s _ ↦ by ring : EqOn _
      (fun s : ℝ ↦ ((∏ i : Fin q, Real.Gamma (b i)) / (∏ i : Fin q, Real.Gamma (a i))) *
        ((1 + t * s) ^ (-σ) * (meijerGDensity q a b s / s))) (Ioo (0 : ℝ) 1)),
    integral_const_mul, meijerGStieltjes_apply]

/-- **Repaired Corollary 3.1**:
under $a_i, b_i > 0$, $0 < \sum_{i=1}^q (b_i - a_i)$, and $\rho_{\mathbf{a},\mathbf{b}}(s) \ge 0$
on $(0, 1)$, for every $\delta > 0$, $x > -1$, and $\sigma \in \mathbb{R}$,
$$-\mathrm{sgn}(\sigma)\,\partial_x
  \frac{\int_0^1 (1 + x s)^{-\sigma}\,\rho_{\mathbf{a} + \delta, \mathbf{b} + \delta}(s)\,
    \frac{\mathrm{d}s}{s}}
       {\int_0^1 (1 + x s)^{-\sigma}\,\rho_{\mathbf{a}, \mathbf{b}}(s)\,\frac{\mathrm{d}s}{s}}
  \ge 0.$$ -/
theorem meijerG_quotient_sign_rule {q : ℕ} {a b : Fin q → ℝ}
    (ha : ∀ i : Fin q, 0 < a i) (hb : ∀ i : Fin q, 0 < b i)
    (hsum : 0 < ∑ i : Fin q, (b i - a i))
    (hnn : ∀ s ∈ Set.Ioo (0 : ℝ) 1, 0 ≤ meijerGDensity q a b s)
    {δ : ℝ} (hδ : 0 < δ) {x : ℝ} (hx : -1 < x) (σ : ℝ) :
    0 ≤ -sgn σ * deriv (fun t : ℝ ↦
      meijerGStieltjes q σ (fun i ↦ a i + δ) (fun i ↦ b i + δ) t /
        meijerGStieltjes q σ a b t) x := by
  have hrule := stieltjes_family_quotient_sign_rule
    (hasPositiveStieltjesFamily_meijerG ha hb hsum hnn) hδ hx σ
  obtain ⟨haδ, hbδ, hsumδ, hnnδ⟩ := meijerG_shift_hyps ha hb hsum hnn hδ.le
  have hcompl : ∀ r : ℝ, meijerGStieltjesMeasure q a b r (Ioo (0 : ℝ) 1)ᶜ = 0 := fun r ↦ by
    rw [meijerGStieltjesMeasure, withDensity_apply _ measurableSet_Ioo.compl]; simp
  rwa [show (fun t : ℝ ↦
      (∫ s in Icc (0 : ℝ) 1, (1 + t * s) ^ (-σ) ∂(meijerGStieltjesMeasure q a b δ)) /
        (∫ s in Icc (0 : ℝ) 1, (1 + t * s) ^ (-σ) ∂(meijerGStieltjesMeasure q a b 0))) =
      fun t : ℝ ↦ meijerGStieltjes q σ (fun i ↦ a i + δ) (fun i ↦ b i + δ) t /
        meijerGStieltjes q σ a b t by
    ext t
    rw [setIntegral_Icc_eq_Ioo_of_compl (hcompl δ), setIntegral_Icc_eq_Ioo_of_compl (hcompl 0)]
    simp only [show meijerGStieltjesMeasure q a b δ =
      meijerGStieltjesMeasure q (fun i ↦ a i + δ) (fun i ↦ b i + δ) 0 by
      simp only [meijerGStieltjesMeasure, add_zero],
      integral_meijerGStieltjesMeasure_eq haδ hbδ hsumδ hnnδ σ t,
      integral_meijerGStieltjesMeasure_eq ha hb hsum hnn σ t]] at hrule

/-- **Repaired Corollary 3.1 (hypergeometric form)**: under $a_i, b_i > 0$,
$0 < \sum_{i=1}^q (b_i - a_i)$, and $\rho_{\mathbf{a},\mathbf{b}}(s) \ge 0$ on $(0, 1)$, for every
real $\sigma \in \mathbb{R}$, $\delta > 0$, and $x \in (-1, 1)$,
$$-\mathrm{sgn}(\sigma)\,\partial_x
  \frac{{}_{q+1}F_q(\sigma, \mathbf{a} + \delta; \mathbf{b} + \delta; -x)}
       {{}_{q+1}F_q(\sigma, \mathbf{a}; \mathbf{b}; -x)} \ge 0.$$ -/
theorem meijerG_generalized_quotient_sign_rule {q : ℕ} {a b : Fin q → ℝ}
    (ha : ∀ i : Fin q, 0 < a i) (hb : ∀ i : Fin q, 0 < b i)
    (hsum : 0 < ∑ i : Fin q, (b i - a i))
    (hnn : ∀ s ∈ Set.Ioo (0 : ℝ) 1, 0 ≤ meijerGDensity q a b s)
    (σ : ℝ) {δ : ℝ} (hδ : 0 < δ) {x : ℝ} (hx : x ∈ Set.Ioo (-1 : ℝ) 1) :
    0 ≤ -sgn σ * deriv (fun t : ℝ ↦
      Hypergeometric.generalized (Fin.cons σ (fun i ↦ a i + δ)) (fun i ↦ b i + δ) (-t) /
        Hypergeometric.generalized (Fin.cons σ a) b (-t)) x :=
  stieltjes_family_generalized_quotient_sign_rule
    (hasPositiveStieltjesFamily_meijerG ha hb hsum hnn) σ hδ hx

end PositiveStieltjesFamilies

/-! ### 2. Two-Sided Jensen and Edmundson–Madansky Bounds (Proposition 3.3) -/

section TwoSidedStieltjesBounds

/-- Strict convexity of $s \mapsto (1 + x s)^{-\sigma}$ on $[0, 1]$ for $\sigma > 0$, $x > -1$,
and $x \ne 0$. -/
theorem strictConvexOn_rpow_one_add_mul {σ x : ℝ} (hσ : 0 < σ) (hx : -1 < x) (hx0 : x ≠ 0) :
    StrictConvexOn ℝ (Set.Icc (0 : ℝ) 1) (fun s : ℝ ↦ (1 + x * s) ^ (-σ)) := by
  have hpos : ∀ s ∈ Icc (0 : ℝ) 1, 0 < 1 + x * s := fun s hs ↦ by
    by_cases hx_nn : 0 ≤ x <;> nlinarith [hs.1, hs.2]
  have hlin : ∀ s : ℝ, HasDerivAt (fun u : ℝ ↦ 1 + x * u) x s := fun s ↦ by
    convert (hasDerivAt_const s (1 : ℝ)).add ((hasDerivAt_id' s).const_mul x) using 1; ring
  have hd1 (s : ℝ) (hs : s ∈ Ioo (0 : ℝ) 1) :
      HasDerivAt (fun u : ℝ ↦ (1 + x * u) ^ (-σ)) (-σ * x * (1 + x * s) ^ (-σ - 1)) s := by
    convert (hlin s).rpow_const (Or.inl (hpos s (Ioo_subset_Icc_self hs)).ne') using 1; ring
  have hd2 (s : ℝ) (hs : s ∈ Ioo (0 : ℝ) 1) : HasDerivAt (deriv (fun u : ℝ ↦ (1 + x * u) ^ (-σ)))
      (σ * (σ + 1) * x ^ 2 * (1 + x * s) ^ (-σ - 2)) s :=
    (show HasDerivAt (fun u : ℝ ↦ -σ * x * (1 + x * u) ^ (-σ - 1)) _ s by
      convert ((hlin s).rpow_const (p := -σ - 1)
        (Or.inl (hpos s (Ioo_subset_Icc_self hs)).ne')).const_mul (-σ * x) using 1
      rw [show -σ - 1 - 1 = -σ - 2 by ring]; ring).congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hs) fun u hu ↦ (hd1 u hu).deriv)
  have hmono : StrictMonoOn (deriv (fun u : ℝ ↦ (1 + x * u) ^ (-σ))) (Ioo (0 : ℝ) 1) := by
    refine strictMonoOn_of_deriv_pos (convex_Ioo 0 1)
      (fun s hs ↦ (hd2 s hs).continuousAt.continuousWithinAt) fun s hs ↦ ?_
    rw [interior_Ioo] at hs; rw [(hd2 s hs).deriv]
    exact mul_pos (mul_pos (mul_pos hσ (by linarith)) (sq_pos_of_ne_zero hx0))
      (Real.rpow_pos_of_pos (hpos s (Ioo_subset_Icc_self hs)) _)
  rw [← interior_Icc] at hmono
  exact hmono.strictConvexOn_of_deriv (convex_Icc 0 1)
    ((continuousOn_const.add (continuousOn_const.mul continuousOn_id)).rpow_const
      fun s hs ↦ Or.inl (hpos s hs).ne')

/-- **General Two-Sided Stieltjes Bounds (Proposition 3.3)**:
for any nondegenerate probability measure $\beta$ supported on $(0, 1)$ with mean
$\mu_0 \in (0, 1)$, $\sigma > 0$, and nonzero $x > -1$,
$$(1 + x \mu_0)^{-\sigma} < \int_0^1 (1 + x s)^{-\sigma}\,\beta(\mathrm{d}s) <
  (1 - \mu_0) + \mu_0 (1 + x)^{-\sigma}.$$ -/
theorem stieltjes_two_sided_bounds {β : Measure ℝ} [IsProbabilityMeasure β]
    (hsupp : β (Set.Ioo (0 : ℝ) 1)ᶜ = 0) {μ₀ : ℝ}
    (hmean : ∫ s in Set.Ioo (0 : ℝ) 1, s ∂β = μ₀)
    (hndeg : ¬ ((fun s : ℝ ↦ s) =ᵐ[β] Function.const ℝ μ₀))
    {σ : ℝ} (hσ : 0 < σ) {x : ℝ} (hx : -1 < x) (hx0 : x ≠ 0) :
    (1 + x * μ₀) ^ (-σ) < ∫ s in Set.Ioo (0 : ℝ) 1, (1 + x * s) ^ (-σ) ∂β ∧
      ∫ s in Set.Ioo (0 : ℝ) 1, (1 + x * s) ^ (-σ) ∂β < (1 - μ₀) + μ₀ * (1 + x) ^ (-σ) := by
  let φ : ℝ → ℝ := fun s ↦ (1 + x * s) ^ (-σ)
  have hsc : StrictConvexOn ℝ (Icc (0 : ℝ) 1) φ := strictConvexOn_rpow_one_add_mul hσ hx hx0
  have hae_Ioo : ∀ᵐ s ∂β, s ∈ Ioo (0 : ℝ) 1 := by rw [ae_iff]; exact hsupp
  have hae_Icc : ∀ᵐ s ∂β, s ∈ Icc (0 : ℝ) 1 := hae_Ioo.mono fun _ hs ↦ Ioo_subset_Icc_self hs
  have hint_id : Integrable (fun s : ℝ ↦ s) β :=
    ⟨measurable_id.aestronglyMeasurable, HasFiniteIntegral.of_bounded (C := 1)
      (hae_Icc.mono fun s hs ↦ by rw [Real.norm_eq_abs, abs_of_nonneg hs.1]; exact hs.2)⟩
  obtain ⟨M, _, hM⟩ := rpow_one_add_mul_le_of_Icc' hx (d := x) (-σ)
  have hint_φ : Integrable φ β :=
    ⟨((measurable_const.add (measurable_const.mul measurable_id)).pow_const
      (-σ)).aestronglyMeasurable, HasFiniteIntegral.of_bounded (C := M) (by
        filter_upwards [hae_Ioo] with s hs
        rw [Real.norm_of_nonneg
          (Real.rpow_nonneg (one_add_mul_pos_of_Icc' hx (Ioo_subset_Icc_self hs)).le _)]
        exact hM x ⟨le_rfl, le_rfl⟩ s (Ioo_subset_Icc_self hs))⟩
  have hfull : ∀ {f : ℝ → ℝ}, Integrable f β → ∫ s : ℝ, f s ∂β = ∫ s in Ioo (0 : ℝ) 1, f s ∂β :=
    fun hf ↦ by rw [← integral_add_compl measurableSet_Ioo hf,
      Measure.restrict_eq_zero.mpr hsupp, integral_zero_measure, add_zero]
  have hmean_full : ∫ s : ℝ, s ∂β = μ₀ := (hfull hint_id).trans hmean
  have hφ_full : ∫ s : ℝ, φ s ∂β = ∫ s in Ioo (0 : ℝ) 1, φ s ∂β := hfull hint_φ
  refine ⟨?_, ?_⟩
  · have hj := PaperLib.StrictConvexOn.ae_eq_const_or_map_integral_lt_real
      hsc hae_Icc hint_id hint_φ
    rw [hmean_full] at hj; have hlt := hj.resolve_left hndeg; rwa [hφ_full] at hlt
  · let upper : ℝ → ℝ := fun s ↦ 1 + ((1 + x) ^ (-σ) - 1) * s
    have hint_upper : Integrable upper β := (integrable_const (1 : ℝ)).add (hint_id.const_mul _)
    have hdiff_pos : ∀ s ∈ Ioo (0 : ℝ) 1, 0 < upper s - φ s := fun s hs ↦ by
      have hconv := hsc.2 ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_ne_one
        (sub_pos.mpr hs.2) hs.1 (sub_add_cancel 1 s)
      simp only [smul_eq_mul, mul_zero, mul_one, zero_add] at hconv
      rw [show φ 0 = 1 by simp [φ], show φ 1 = (1 + x) ^ (-σ) by simp [φ], mul_one] at hconv
      dsimp only [upper]; linarith
    have hdiff_int_pos : 0 < ∫ s : ℝ, (upper s - φ s) ∂β := by
      rw [integral_pos_iff_support_of_nonneg_ae
        (hae_Ioo.mono fun s hs ↦ (hdiff_pos s hs).le) (hint_upper.sub hint_φ)]
      have hIoo_pos : (0 : ℝ≥0∞) < β (Ioo (0 : ℝ) 1) := by
        have h1 : β (Ioo (0 : ℝ) 1) = 1 := by
          simpa [hsupp] using
            measure_add_measure_compl (μ := β) (measurableSet_Ioo (a := (0 : ℝ)) (b := 1))
        simp [h1]
      exact hIoo_pos.trans_le (measure_mono fun s hs ↦ (hdiff_pos s hs).ne')
    have hupper_val : ∫ s : ℝ, upper s ∂β = (1 - μ₀) + μ₀ * (1 + x) ^ (-σ) := by
      rw [integral_add (integrable_const (1 : ℝ)) (hint_id.const_mul _), integral_const,
        integral_const_mul, hmean_full, Measure.real, measure_univ]
      simp only [ENNReal.toReal_one, smul_eq_mul, mul_one]; ring
    rwa [integral_sub hint_upper hint_φ, hupper_val, hφ_full, sub_pos] at hdiff_int_pos

private theorem not_ae_eq_const_of_withDensity_pos_on_Ioo {w : ℝ → ℝ}
    (hw_meas : AEStronglyMeasurable w (volume.restrict (Ioo (0 : ℝ) 1)))
    {c d : ℝ} (hcd : c < d) (hsub : Ioo c d ⊆ Ioo (0 : ℝ) 1)
    (hw_pos : ∀ s ∈ Ioo c d, 0 < w s) (μ₀ : ℝ) :
    ¬ ((fun s : ℝ ↦ s) =ᵐ[(volume.restrict (Ioo (0 : ℝ) 1)).withDensity
      (fun s ↦ ENNReal.ofReal (w s))] Function.const ℝ μ₀) := by
  intro hae; let m := (c + d) / 2
  obtain ⟨u, v, huv, huv_sub, hμ_not⟩ :
      ∃ u v : ℝ, u < v ∧ Ioo u v ⊆ Ioo c d ∧ μ₀ ∉ Ioo u v := by
    by_cases hle : μ₀ ≤ m
    · exact ⟨m, d, by dsimp [m]; linarith,
        fun _ hs ↦ ⟨by dsimp [m] at hs; linarith [hs.1], hs.2⟩, fun hs ↦ not_lt_of_ge hle hs.1⟩
    · push Not at hle
      exact ⟨c, m, by dsimp [m]; linarith,
        fun _ hs ↦ ⟨hs.1, by dsimp [m] at hs; linarith [hs.2]⟩, fun hs ↦ not_lt_of_ge hs.2.le hle⟩
  have hmeas_zero : ((volume.restrict (Ioo (0 : ℝ) 1)).withDensity
      (fun s ↦ ENNReal.ofReal (w s))) (Ioo u v) = 0 :=
    measure_mono_null (fun s (hs : s ∈ Ioo u v) ↦ show s ≠ μ₀ from fun h ↦ hμ_not (h ▸ hs))
      (ae_iff.mp hae)
  rw [withDensity_apply _ measurableSet_Ioo, Measure.restrict_restrict measurableSet_Ioo,
    inter_eq_left.mpr (huv_sub.trans hsub)] at hmeas_zero
  have hae_mk : (fun s ↦ ENNReal.ofReal (w s)) =ᵐ[volume.restrict (Ioo u v)]
      fun s ↦ ENNReal.ofReal (hw_meas.mk w s) :=
    (ae_restrict_of_ae_restrict_of_subset (huv_sub.trans hsub) hw_meas.ae_eq_mk).mono
      fun _ h ↦ congrArg ENNReal.ofReal h
  have hpos_lint : 0 < ∫⁻ s in Ioo u v, ENNReal.ofReal (w s) := by
    rw [lintegral_congr_ae hae_mk, lintegral_pos_iff_support hw_meas.measurable_mk.ennreal_ofReal,
      Measure.restrict_apply' measurableSet_Ioo]
    have hae_eq := ae_restrict_of_ae_restrict_of_subset (huv_sub.trans hsub) hw_meas.ae_eq_mk
    rw [ae_iff, Measure.restrict_apply' measurableSet_Ioo] at hae_eq
    have hdiff_null :
        volume (Ioo u v \ support (fun s ↦ ENNReal.ofReal (hw_meas.mk w s))) = 0 := by
      refine measure_mono_null ?_ hae_eq
      exact fun s hs ↦ ⟨fun heq ↦ hs.2 (by
        rw [mem_support, ← heq]; exact (ENNReal.ofReal_pos.mpr (hw_pos s (huv_sub hs.1))).ne'),
        hs.1⟩
    refine (by simp [huv] : (0 : ℝ≥0∞) < volume (Ioo u v)).trans_le ?_
    rw [← measure_sdiff_null hdiff_null]
    exact measure_mono fun s hs ↦ ⟨Classical.byContradiction fun h ↦ hs.2 ⟨hs.1, h⟩, hs.1⟩
  exact hpos_lint.ne' hmeas_zero

/-- **Two-sided Karp–Sitnik Stieltjes bounds (Proposition 3.3, Stieltjes transform on
$(-1, \infty)$)**: for $0 < a_k < b_k$ ($k = 0, \dots, q$),
$\mu_0 = \prod_{k=0}^q a_k / b_k$, $\sigma > 0$, and nonzero $x > -1$,
$$(1 + x \mu_0)^{-\sigma} < \int_0^1 (1 + s x)^{-\sigma}\,\rho_q(\mathbf{a}; \mathbf{b}; s)\,
  \mathrm{d}s < (1 - \mu_0) + \mu_0 (1 + x)^{-\sigma}.$$ -/
theorem karpSitnikStieltjes_bounds {q : ℕ} {a b : Fin (q + 1) → ℝ}
    (hab : ∀ k : Fin (q + 1), 0 < a k ∧ a k < b k)
    {σ : ℝ} (hσ : 0 < σ) {x : ℝ} (hx : -1 < x) (hx0 : x ≠ 0) :
    let μ₀ : ℝ := ∏ k : Fin (q + 1), a k / b k
    (1 + x * μ₀) ^ (-σ) < karpSitnikStieltjes q σ a b x ∧
      karpSitnikStieltjes q σ a b x < (1 - μ₀) + μ₀ * (1 + x) ^ (-σ) := by
  intro μ₀; let β := karpSitnikStieltjesMeasure q a b 0
  have hβ_eq : β = (volume.restrict (Ioo (0 : ℝ) 1)).withDensity
      (fun s ↦ ENNReal.ofReal (karpSitnikDensity q a b s)) := by
    simp only [β, karpSitnikStieltjesMeasure, add_zero]
  have hβ_compl : β (Ioo (0 : ℝ) 1)ᶜ = 0 := by
    rw [hβ_eq, withDensity_apply _ measurableSet_Ioo.compl]; simp
  have hprob : IsProbabilityMeasure β := hβ_eq ▸ isProbabilityMeasure_withDensity_Ioo
    (integrableOn_karpSitnikDensity_of_pos hab)
    (fun s hs ↦ karpSitnikDensity_nonneg hab hs) (integral_karpSitnikDensity hab)
  have hmean : ∫ s in Ioo (0 : ℝ) 1, s ∂β = μ₀ := by
    rw [hβ_eq, setIntegral_withDensity_ofReal_eq measurableSet_Ioo
      (integrableOn_karpSitnikDensity_of_pos hab).aestronglyMeasurable
      (fun s hs ↦ karpSitnikDensity_nonneg hab hs),
      setIntegral_congr_fun measurableSet_Ioo (fun s _ ↦ by simp : EqOn _
        (fun s : ℝ ↦ s ^ (1 : ℝ) * karpSitnikDensity q a b s) (Ioo (0 : ℝ) 1)),
      integral_rpow_mul_karpSitnikDensity hab (fun k ↦ by linarith [(hab k).1])]
    dsimp only [μ₀]; refine Finset.prod_congr rfl fun k _ ↦ ?_
    have := (hab k).1; have := (hab k).2
    rw [Real.Gamma_add_one (by linarith), Real.Gamma_add_one (by linarith)]
    field_simp [(Real.Gamma_pos_of_pos (by linarith)).ne',
      (Real.Gamma_pos_of_pos (by linarith)).ne', (by linarith : b k + 1 ≠ 0)]
  have hndeg : ¬ ((fun s : ℝ ↦ s) =ᵐ[β] Function.const ℝ μ₀) :=
    hβ_eq ▸ not_ae_eq_const_of_withDensity_pos_on_Ioo
      (integrableOn_karpSitnikDensity_of_pos hab).aestronglyMeasurable
      zero_lt_one Subset.rfl (fun s hs ↦ karpSitnikDensity_pos hab hs) μ₀
  have hbnds := stieltjes_two_sided_bounds hβ_compl hmean hndeg hσ hx hx0
  have hint_eq : ∫ s in Ioo (0 : ℝ) 1, (1 + x * s) ^ (-σ) ∂β = karpSitnikStieltjes q σ a b x := by
    rw [hβ_eq, setIntegral_withDensity_ofReal_eq measurableSet_Ioo
      (integrableOn_karpSitnikDensity_of_pos hab).aestronglyMeasurable
      (fun s hs ↦ karpSitnikDensity_nonneg hab hs), karpSitnikStieltjes_apply]
    exact setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ by simp only [mul_comm x s]
  rwa [hint_eq] at hbnds

/-- **Two-sided Karp–Sitnik Stieltjes bounds (Proposition 3.3, power series on $(-1, 1)$)**:
for $0 < a_k < b_k$ ($k = 0, \dots, q$), $\mu_0 = \prod_{k=0}^q a_k / b_k$, $\sigma > 0$, and
nonzero $x \in (-1, 1)$,
$$(1 + x \mu_0)^{-\sigma} < {}_{q+2}F_{q+1}(\sigma, \mathbf{a}; \mathbf{b}; -x) <
  (1 - \mu_0) + \mu_0 (1 + x)^{-\sigma}.$$ -/
theorem karpSitnik_stieltjes_bounds {q : ℕ} {a b : Fin (q + 1) → ℝ}
    (hab : ∀ k : Fin (q + 1), 0 < a k ∧ a k < b k)
    {σ : ℝ} (hσ : 0 < σ) {x : ℝ} (hx : x ∈ Set.Ioo (-1 : ℝ) 1) (hx0 : x ≠ 0) :
    let μ₀ : ℝ := ∏ k : Fin (q + 1), a k / b k
    (1 + x * μ₀) ^ (-σ) < Hypergeometric.generalized (Fin.cons σ a) b (-x) ∧
      Hypergeometric.generalized (Fin.cons σ a) b (-x) < (1 - μ₀) + μ₀ * (1 + x) ^ (-σ) := by
  simpa only [karpSitnikStieltjes_eq_generalized σ hab (abs_lt.mpr hx)] using
    karpSitnikStieltjes_bounds hab hσ hx.1 hx0

/-- **Two-sided Meijer-$G$ Stieltjes bounds (repaired Proposition 3.3, Stieltjes transform on
$(-1, \infty)$)**: for $a_i, b_i > 0$ with $0 < \sum_{i=1}^q (b_i - a_i)$,
$\rho_{\mathbf{a},\mathbf{b}}(s) \ge 0$ on $(0, 1)$, $\mu_0 = \prod_{i=1}^q a_i / b_i$,
$\sigma > 0$, and nonzero $x > -1$,
$$(1 + x \mu_0)^{-\sigma} < \frac{\Gamma(\mathbf{b})}{\Gamma(\mathbf{a})}
  \int_0^1 (1 + x s)^{-\sigma}\,\rho_{\mathbf{a},\mathbf{b}}(s)\,\frac{\mathrm{d}s}{s} <
  (1 - \mu_0) + \mu_0 (1 + x)^{-\sigma}.$$ -/
theorem meijerGStieltjes_bounds {q : ℕ} {a b : Fin q → ℝ}
    (ha : ∀ i : Fin q, 0 < a i) (hb : ∀ i : Fin q, 0 < b i)
    (hsum : 0 < ∑ i : Fin q, (b i - a i))
    (hnn : ∀ s ∈ Set.Ioo (0 : ℝ) 1, 0 ≤ meijerGDensity q a b s)
    {σ : ℝ} (hσ : 0 < σ) {x : ℝ} (hx : -1 < x) (hx0 : x ≠ 0) :
    let μ₀ : ℝ := ∏ i : Fin q, a i / b i
    (1 + x * μ₀) ^ (-σ) < meijerGStieltjes q σ a b x ∧
      meijerGStieltjes q σ a b x < (1 - μ₀) + μ₀ * (1 + x) ^ (-σ) := by
  intro μ₀; let β := meijerGStieltjesMeasure q a b 0
  obtain ⟨hw₀_nn, hint_w₀, hval_w₀, hmean_w₀⟩ := meijerG_norm_density_props ha hb hsum hnn
  let w₀ : ℝ → ℝ := fun s ↦
    ((∏ i : Fin q, Real.Gamma (b i)) / (∏ i : Fin q, Real.Gamma (a i))) *
      (meijerGDensity q a b s / s)
  have hβ_eq : β = (volume.restrict (Ioo (0 : ℝ) 1)).withDensity
      (fun s ↦ ENNReal.ofReal (w₀ s)) := by simp only [β, meijerGStieltjesMeasure, add_zero, w₀]
  have hβ_compl : β (Ioo (0 : ℝ) 1)ᶜ = 0 := by
    rw [hβ_eq, withDensity_apply _ measurableSet_Ioo.compl]; simp
  have hprob : IsProbabilityMeasure β :=
    hβ_eq ▸ isProbabilityMeasure_withDensity_Ioo hint_w₀ hw₀_nn hval_w₀
  have hmean : ∫ s in Ioo (0 : ℝ) 1, s ∂β = μ₀ := by
    rw [hβ_eq, setIntegral_withDensity_ofReal_eq measurableSet_Ioo
      hint_w₀.aestronglyMeasurable hw₀_nn, hmean_w₀]
  obtain ⟨s₀, hs₀, hws₀⟩ : ∃ s₀ ∈ Ioo (0 : ℝ) 1, 0 < w₀ s₀ := by
    by_contra hall; push Not at hall
    have hzero : ∫ s in Ioo (0 : ℝ) 1, w₀ s = 0 :=
      setIntegral_eq_zero_of_forall_eq_zero fun s hs ↦ le_antisymm (hall s hs) (hw₀_nn s hs)
    linarith [hval_w₀]
  have hnhds : {s : ℝ | w₀ s₀ / 2 < w₀ s} ∈ 𝓝 s₀ := by
    rw [← nhdsWithin_eq_nhds.mpr (isOpen_Ioo.mem_nhds hs₀)]
    exact ((continuousOn_const.mul ((meijerGDensity_continuousOn_Ioo ha hb).div
      continuousOn_id fun s hs ↦ hs.1.ne')) s₀ hs₀).preimage_mem_nhdsWithin
      (Ioi_mem_nhds (half_lt_self hws₀))
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hnhds
  let δ₀ := min (ε / 2) (min (s₀ / 2) ((1 - s₀) / 2))
  have hδ₀ : 0 < δ₀ :=
    lt_min (half_pos hε) (lt_min (half_pos hs₀.1) (half_pos (sub_pos.mpr hs₀.2)))
  have hndeg : ¬ ((fun s : ℝ ↦ s) =ᵐ[β] Function.const ℝ μ₀) :=
    hβ_eq ▸ not_ae_eq_const_of_withDensity_pos_on_Ioo hint_w₀.aestronglyMeasurable
      (show s₀ - δ₀ < s₀ + δ₀ by linarith)
      (fun s hs ↦ ⟨by linarith [((min_le_right _ _).trans (min_le_left _ _) : δ₀ ≤ s₀ / 2), hs.1],
        by linarith [((min_le_right _ _).trans (min_le_right _ _) : δ₀ ≤ (1 - s₀) / 2), hs.2]⟩)
      (fun s hs ↦ (half_pos hws₀).trans (hball (Metric.mem_ball.mpr (by
        rw [Real.dist_eq, abs_lt]
        exact ⟨by linarith [min_le_left (ε / 2) (min (s₀ / 2) ((1 - s₀) / 2)), hs.1],
          by linarith [min_le_left (ε / 2) (min (s₀ / 2) ((1 - s₀) / 2)), hs.2]⟩)))) μ₀
  have hbnds := stieltjes_two_sided_bounds hβ_compl hmean hndeg hσ hx hx0
  have hint_eq : ∫ s in Ioo (0 : ℝ) 1, (1 + x * s) ^ (-σ) ∂β = meijerGStieltjes q σ a b x := by
    rw [hβ_eq, setIntegral_withDensity_ofReal_eq measurableSet_Ioo
      hint_w₀.aestronglyMeasurable hw₀_nn, meijerGStieltjes_apply, ← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ by ring
  rwa [hint_eq] at hbnds

/-- **Two-sided Meijer-$G$ Stieltjes bounds (repaired Proposition 3.3, power series on
$(-1, 1)$)**: for $a_i, b_i > 0$ with $0 < \sum_{i=1}^q (b_i - a_i)$,
$\rho_{\mathbf{a},\mathbf{b}}(s) \ge 0$ on $(0, 1)$, $\mu_0 = \prod_{i=1}^q a_i / b_i$,
$\sigma > 0$, and nonzero $x \in (-1, 1)$,
$$(1 + x \mu_0)^{-\sigma} < {}_{q+1}F_q(\sigma, \mathbf{a}; \mathbf{b}; -x) <
  (1 - \mu_0) + \mu_0 (1 + x)^{-\sigma}.$$ -/
theorem meijerG_stieltjes_bounds {q : ℕ} {a b : Fin q → ℝ}
    (ha : ∀ i : Fin q, 0 < a i) (hb : ∀ i : Fin q, 0 < b i)
    (hsum : 0 < ∑ i : Fin q, (b i - a i))
    (hnn : ∀ s ∈ Set.Ioo (0 : ℝ) 1, 0 ≤ meijerGDensity q a b s)
    {σ : ℝ} (hσ : 0 < σ) {x : ℝ} (hx : x ∈ Set.Ioo (-1 : ℝ) 1) (hx0 : x ≠ 0) :
    let μ₀ : ℝ := ∏ i : Fin q, a i / b i
    (1 + x * μ₀) ^ (-σ) < Hypergeometric.generalized (Fin.cons σ a) b (-x) ∧
      Hypergeometric.generalized (Fin.cons σ a) b (-x) < (1 - μ₀) + μ₀ * (1 + x) ^ (-σ) := by
  simpa only [meijerGStieltjes_eq_generalized σ ha hb hsum hnn (abs_lt.mpr hx)] using
    meijerGStieltjes_bounds ha hb hsum hnn hσ hx.1 hx0

end TwoSidedStieltjesBounds

/-! ### 3. Subsection 3.5 Kalmykov–Karp Meijer-$G$ and Partial-Sum Corollaries -/

section KalmykovKarpCorollaries

/-- Balanced ($p = q$) log-convexity specialization of Proposition 3.7 (Subsection 3.5) via the
Meijer-$G$ Mellin density $\rho_{\mathbf{a}, \mathbf{b}} \ge 0$ on $(0, 1)$. -/
theorem convexOn_log_shiftedHypergeomSeries_of_meijerGDensity {q : ℕ} {a b : Fin q → ℝ}
    (ha : ∀ i : Fin q, 0 < a i) (hb : ∀ j : Fin q, 0 < b j)
    (hsum : 0 < ∑ i : Fin q, (b i - a i))
    (hnn : ∀ s ∈ Set.Ioo (0 : ℝ) 1, 0 ≤ meijerGDensity q a b s)
    {x : ℝ} (hx : 0 ≤ x) :
    ConvexOn ℝ (Set.Ioi 0) (fun μ ↦ Real.log (shiftedHypergeomSeries q q a b μ x)) := by
  let g₀ : ℝ → ℝ := fun t ↦ if 0 < t then meijerGDensity q a b (Real.exp (-t)) else 0
  have hg₀_meas : Measurable g₀ := Measurable.ite measurableSet_Ioi
    ((measurable_meijerGDensity ha hb).comp (Real.measurable_exp.comp measurable_neg))
    measurable_const
  obtain ⟨hg₀_nn, hg₀_rep⟩ := meijerGDensity_laplace_representation ha hb hsum hnn
  exact convexOn_log_shiftedHypergeomSeries_of_laplace hg₀_meas hg₀_nn
    (fun _ hμ ↦ integrable_exp_neg_mul_meijerGDensity ha hb hsum hμ)
    (fun μ hμ ↦ by rw [shiftedGammaRatio_apply]; exact hg₀_rep hμ)
    hx (fun _ hμ ↦ summable_shiftedHypergeomSeries_of_le le_rfl a (fun j ↦ add_pos (hb j) hμ) x)
    (fun _ hμ ↦ shiftedHypergeomSeries_pos (fun i ↦ add_pos (ha i) hμ)
      (fun j ↦ add_pos (hb j) hμ) hx (Or.inr (Or.inl le_rfl)))

/-- Balanced ($p = q$) Kalmykov–Karp Turán inequality corollary (Subsection 3.5) from the
Meijer-$G$ Mellin representation. -/
theorem kalmykovKarp_turan_of_meijerGDensity {q : ℕ} {a b : Fin q → ℝ}
    (ha : ∀ i : Fin q, 0 < a i) (hb : ∀ j : Fin q, 0 < b j)
    (hsum : 0 < ∑ i : Fin q, (b i - a i))
    (hnn : ∀ s ∈ Set.Ioo (0 : ℝ) 1, 0 ≤ meijerGDensity q a b s)
    {x : ℝ} (hx : 0 ≤ x) {μ α β : ℝ} (hμ : 0 < μ) (hα : 0 ≤ α) (hβ : 0 ≤ β) :
    shiftedHypergeomTuran q q a b μ α β x ≤ 0 :=
  shiftedHypergeomTuran_nonpos_of_convexOn_log
    (convexOn_log_shiftedHypergeomSeries_of_meijerGDensity ha hb hsum hnn hx)
    (fun _ hr ↦ shiftedHypergeomSeries_pos (fun i ↦ add_pos (ha i) hr)
      (fun j ↦ add_pos (hb j) hr) hx (Or.inr (Or.inl le_rfl)))
    hμ hα hβ

/-- Unbalanced ($p \ge q$) Kalmykov–Karp Turán inequality corollary (Subsection 3.5): if a
$q$-subvector $\mathbf{a}' = \mathbf{a} \circ e$ satisfies $0 < \sum_j (b_j - a'_j)$ and
$\rho_{\mathbf{a}', \mathbf{b}} \ge 0$ on $(0, 1)$, then $\Delta_f(\mu; \alpha, \beta; x) \le 0$
for all $x \ge 0$ in the convergence domain. -/
theorem kalmykovKarp_turan_of_meijerGDensity_subvector {p q : ℕ} {a : Fin p → ℝ} {b : Fin q → ℝ}
    (ha : ∀ i : Fin p, 0 < a i) (hb : ∀ j : Fin q, 0 < b j) (e : Fin q ↪ Fin p)
    (hsum : 0 < ∑ j : Fin q, (b j - a (e j)))
    (hnn : ∀ s ∈ Set.Ioo (0 : ℝ) 1, 0 ≤ meijerGDensity q (a ∘ e) b s)
    {x : ℝ} (hx0 : 0 ≤ x) (hx : x = 0 ∨ p ≤ q ∨ (p = q + 1 ∧ |x| < 1))
    {μ α β : ℝ} (hμ : 0 < μ) (hα : 0 ≤ α) (hβ : 0 ≤ β) :
    shiftedHypergeomTuran p q a b μ α β x ≤ 0 := by
  let g₀ : ℝ → ℝ := fun t ↦ if 0 < t then meijerGDensity q (a ∘ e) b (Real.exp (-t)) else 0
  have hae : ∀ j : Fin q, 0 < (a ∘ e) j := fun j ↦ ha (e j)
  have hg₀_meas : Measurable g₀ := Measurable.ite measurableSet_Ioi
    ((measurable_meijerGDensity hae hb).comp (Real.measurable_exp.comp measurable_neg))
    measurable_const
  obtain ⟨hg₀_nn, hg₀_rep⟩ := meijerGDensity_laplace_representation hae hb hsum hnn
  exact shiftedHypergeomTuran_nonpos_of_subvector ha hb e hg₀_meas hg₀_nn
    (fun _ hμ' ↦ integrable_exp_neg_mul_meijerGDensity hae hb hsum hμ')
    (fun μ' hμ' ↦ by rw [shiftedGammaRatio_apply]; exact hg₀_rep hμ')
    hx0 hx hμ hα hβ

/-- Karp–Prilepkina ordered partial-sum positivity condition (Subsection 3.5): if $\mathbf{b}$ is
nondecreasing and $\sum_{i \le k} a_i \le \sum_{i \le k} b_i$ for all $k < q$, then
$\sum_{i=0}^{q-1} (t^{a_i} - t^{b_i}) \ge 0$ for every $t \in (0, 1)$. -/
theorem karpPrilepkina_rpow_sum_nonneg_of_partial_sums {q : ℕ} {a b : Fin q → ℝ}
    (hb : Monotone b)
    (hpart : ∀ k : Fin q, ∑ i ∈ Finset.Iic k, a i ≤ ∑ i ∈ Finset.Iic k, b i)
    {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    0 ≤ ∑ i : Fin q, (t ^ a i - t ^ b i) := by
  let d : ℕ → ℝ := fun i ↦ if h : i < q then b ⟨i, h⟩ - a ⟨i, h⟩ else 0
  let c : ℕ → ℝ := fun i ↦ if h : i < q then t ^ b ⟨i, h⟩ else 0
  let P : ℕ → ℝ := fun k ↦ ∑ i ∈ Finset.range k, d i
  have habel : ∀ n : ℕ, ∑ i ∈ Finset.range n, d i * c i =
      P n * c n + ∑ i ∈ Finset.range n, P (i + 1) * (c i - c (i + 1)) := by
    intro n; induction n with
    | zero => simp [P]
    | succ n ih =>
      rw [Finset.sum_range_succ, ih, Finset.sum_range_succ]
      have hd : d n = P (n + 1) - P n := by dsimp only [P]; rw [Finset.sum_range_succ]; ring
      rw [hd]; ring
  have hP_nonneg : ∀ i : ℕ, i < q → 0 ≤ P (i + 1) := by
    intro i hi
    have hsum_eq : P (i + 1) = ∑ j ∈ Finset.Iic (⟨i, hi⟩ : Fin q), (b j - a j) := by
      symm; dsimp only [P]
      refine Finset.sum_bij (fun j _ ↦ (j : ℕ)) ?_ ?_ ?_ ?_
      · intro j hj
        exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Fin.le_def.mp (Finset.mem_Iic.mp hj)))
      · intro j₁ _ j₂ _ h; exact Fin.ext h
      · intro m hm; refine ⟨⟨m, lt_of_lt_of_le (Finset.mem_range.mp hm) hi⟩,
          Finset.mem_Iic.mpr (Nat.le_of_lt_succ (Finset.mem_range.mp hm)), rfl⟩
      · intro j _; simp [d, j.isLt]
    rw [hsum_eq, Finset.sum_sub_distrib, sub_nonneg]
    exact hpart ⟨i, hi⟩
  have hcdiff_nonneg : ∀ i : ℕ, i < q → 0 ≤ c i - c (i + 1) := by
    intro i hi; dsimp only [c]; split_ifs with hi1
    · exact sub_nonneg.mpr (Real.rpow_le_rpow_of_exponent_ge ht.1 ht.2.le
        (hb (show (⟨i, hi⟩ : Fin q) ≤ ⟨i + 1, hi1⟩ from Nat.le_succ i)))
    · rw [sub_zero]; exact Real.rpow_nonneg ht.1.le _
  have hsum_dc : 0 ≤ ∑ i : Fin q, (b i - a i) * t ^ b i := by
    have hq_eq : ∑ i : Fin q, (b i - a i) * t ^ b i = ∑ i ∈ Finset.range q, d i * c i := by
      rw [← Fin.sum_univ_eq_sum_range (fun i : ℕ ↦ d i * c i)]
      exact Finset.sum_congr rfl fun i _ ↦ by simp [d, c, i.isLt]
    rw [hq_eq, habel q, show c q = 0 by simp [c], mul_zero, zero_add]
    exact Finset.sum_nonneg fun i hi ↦
      mul_nonneg (hP_nonneg i (Finset.mem_range.mp hi)) (hcdiff_nonneg i (Finset.mem_range.mp hi))
  have hlog_pos : 0 < -Real.log t := neg_pos.mpr (Real.log_neg ht.1 ht.2)
  have hterm : ∀ i : Fin q, (-Real.log t) * ((b i - a i) * t ^ b i) ≤ t ^ a i - t ^ b i := by
    intro i
    have hexp_le := mul_le_mul_of_nonneg_right
      (Real.add_one_le_exp ((-Real.log t) * (b i - a i))) (Real.rpow_nonneg ht.1.le (b i))
    have hexp_eq : Real.exp ((-Real.log t) * (b i - a i)) * t ^ b i = t ^ a i := by
      rw [Real.rpow_def_of_pos ht.1, Real.rpow_def_of_pos ht.1, ← Real.exp_add]
      congr 1; ring
    linarith
  calc 0 ≤ (-Real.log t) * ∑ i : Fin q, (b i - a i) * t ^ b i := mul_nonneg hlog_pos.le hsum_dc
    _ = ∑ i : Fin q, (-Real.log t) * ((b i - a i) * t ^ b i) := Finset.mul_sum _ _ _
    _ ≤ ∑ i : Fin q, (t ^ a i - t ^ b i) := Finset.sum_le_sum fun i _ ↦ hterm i

end KalmykovKarpCorollaries

end Papers.arxiv_2607_02511
