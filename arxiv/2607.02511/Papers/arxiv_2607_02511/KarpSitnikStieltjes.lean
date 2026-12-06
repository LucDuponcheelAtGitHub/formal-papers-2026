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

public import PaperLib.Analysis.SpecialFunctions.GaussHypergeomSum
public import PaperLib.Analysis.SpecialFunctions.Hypergeometric.FrobeniusSolution
public import PaperLib.Analysis.SpecialFunctions.Racah
public import Papers.arxiv_2607_02511.OneKernelSignRule
public import Papers.arxiv_2607_02511.VarianceRule
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.RingTheory.Polynomial.Pochhammer
import TauCeti.Analysis.Analytic.Binomial

/-!
# Karp–Sitnik Generalised Stieltjes Transform and Hypergeometric Ratio Sign Rules

This module formalizes the recursive $q$-fold Beta convolution Stieltjes density, its Mellin
moments and simultaneous parameter-shift invariance (Karp–Sitnik Lemma 1), the generalized
Stieltjes representation of ${}_{q+2}F_{q+1}(\sigma, \mathbf{a}; \mathbf{b}; -x)$, the Karp–Sitnik
ratio monotonicity theorem (Theorem 1), and log-convexity in $x > -1$ in Lean with standard
axioms.

## Main declarations

* `Papers.arxiv_2607_02511.betaUnitDensity`, `Papers.arxiv_2607_02511.karpSitnikDensity`:
  normalized Beta density on $(0, 1)$ and the recursive $(q + 1)$-fold multiplicative Beta
  convolution density.
* `Papers.arxiv_2607_02511.karpSitnikDensity_pos`,
  `Papers.arxiv_2607_02511.integral_rpow_mul_karpSitnikDensity`,
  `Papers.arxiv_2607_02511.karpSitnikDensity_shift`:
  positivity on $(0, 1)$, Mellin moment formula, and simultaneous parameter-shift identity
  (Karp–Sitnik Lemma 1).
* `Papers.arxiv_2607_02511.karpSitnikStieltjes`,
  `Papers.arxiv_2607_02511.karpSitnikStieltjes_pos`,
  `Papers.arxiv_2607_02511.karpSitnikStieltjes_eq_generalized`:
  generalized Stieltjes transform on $(-1, \infty)$, positivity, and power-series agreement with
  ${}_{q+2}F_{q+1}$ on $(-1, 1)$.
* `Papers.arxiv_2607_02511.karpSitnikStieltjes_quotient_sign_rule`,
  `Papers.arxiv_2607_02511.generalized_karpSitnik_quotient_sign_rule`,
  `Papers.arxiv_2607_02511.convexOn_log_karpSitnikStieltjes`:
  Karp–Sitnik quotient monotonicity theorem and log-convexity in $x > -1$.

## Source correspondence

* Subsection 3.2, The generalised Stieltjes transform:
  `betaUnitDensity`, `karpSitnikDensity`, `karpSitnikDensity_shift`, `karpSitnikStieltjes`,
  `karpSitnikStieltjes_eq_generalized`, `karpSitnikStieltjes_quotient_sign_rule`,
  `generalized_karpSitnik_quotient_sign_rule`, `convexOn_log_karpSitnikStieltjes`.

## Formalization Notes

None in this module.
-/

public section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ContDiff ENNReal NNReal Topology

namespace Papers.arxiv_2607_02511

/-! ### 1. Beta Density and Recursive Multiplicative Convolution -/

section BetaAndKarpSitnikDensity

/-- Normalized Beta probability density on $(0, 1)$ with shape parameters $\alpha, \beta > 0$:
$s^{\alpha - 1} (1 - s)^{\beta - 1} \Gamma(\alpha + \beta) / (\Gamma(\alpha) \Gamma(\beta))$. -/
@[nolint defsWithUnderscore]
noncomputable def betaUnitDensity (α β s : ℝ) : ℝ :=
  s ^ (α - 1) * (1 - s) ^ (β - 1) * (Real.Gamma (α + β) / (Real.Gamma α * Real.Gamma β))

/-- Unfolding identity for `betaUnitDensity`. -/
theorem betaUnitDensity_def (α β s : ℝ) :
    betaUnitDensity α β s =
      s ^ (α - 1) * (1 - s) ^ (β - 1) * (Real.Gamma (α + β) / (Real.Gamma α * Real.Gamma β)) := by
  unfold betaUnitDensity
  rfl

/-- Evaluation simp lemma for `betaUnitDensity`. -/
@[simp, grind =]
theorem betaUnitDensity_apply (α β s : ℝ) :
    betaUnitDensity α β s =
      s ^ (α - 1) * (1 - s) ^ (β - 1) * (Real.Gamma (α + β) / (Real.Gamma α * Real.Gamma β)) := by
  unfold betaUnitDensity
  rfl

/-- Strict positivity of `betaUnitDensity α β s` on $(0, 1)$ for $\alpha, \beta > 0$. -/
theorem betaUnitDensity_pos {α β s : ℝ} (hα : 0 < α) (hβ : 0 < β) (hs : s ∈ Set.Ioo (0 : ℝ) 1) :
    0 < betaUnitDensity α β s := by
  rw [betaUnitDensity_apply]
  refine mul_pos (mul_pos (Real.rpow_pos_of_pos hs.1 _)
    (Real.rpow_pos_of_pos (sub_pos.mpr hs.2) _)) ?_
  exact div_pos (Real.Gamma_pos_of_pos (add_pos hα hβ))
    (mul_pos (Real.Gamma_pos_of_pos hα) (Real.Gamma_pos_of_pos hβ))

/-- Nonnegativity of `betaUnitDensity α β s` on $(0, 1)$ for $\alpha, \beta > 0$. -/
theorem betaUnitDensity_nonneg {α β s : ℝ} (hα : 0 < α) (hβ : 0 < β) (hs : s ∈ Set.Ioo (0 : ℝ) 1) :
    0 ≤ betaUnitDensity α β s :=
  (betaUnitDensity_pos hα hβ hs).le

private theorem measurable_betaUnitDensity (α β : ℝ) : Measurable (betaUnitDensity α β) := by
  unfold betaUnitDensity
  exact ((measurable_id.pow_const _).mul
    ((measurable_const.sub measurable_id).pow_const _)).mul measurable_const

private theorem continuousOn_betaUnitDensity (α β : ℝ) :
    ContinuousOn (betaUnitDensity α β) (Set.Ioo (0 : ℝ) 1) := by
  unfold betaUnitDensity
  have h1 : ContinuousOn (fun s : ℝ ↦ s ^ (α - 1)) (Set.Ioo (0 : ℝ) 1) :=
    continuousOn_id.rpow_const fun s hs ↦ Or.inl hs.1.ne'
  have h2 : ContinuousOn (fun s : ℝ ↦ (1 - s) ^ (β - 1)) (Set.Ioo (0 : ℝ) 1) :=
    (continuousOn_const.sub continuousOn_id).rpow_const fun s hs ↦ Or.inl (sub_pos.mpr hs.2).ne'
  exact (h1.mul h2).mul continuousOn_const

/-- Mellin moment of `betaUnitDensity α β` on $(0, 1)$ for $\alpha + r > 0$ and $\beta > 0$. -/
theorem integral_rpow_mul_betaUnitDensity {α β r : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hαr : 0 < α + r) :
    ∫ s in Set.Ioo (0 : ℝ) 1, s ^ r * betaUnitDensity α β s =
      (Real.Gamma (α + r) * Real.Gamma (α + β)) / (Real.Gamma (α + β + r) * Real.Gamma α) := by
  have hcongr : EqOn (fun s : ℝ ↦ s ^ r * betaUnitDensity α β s)
      (fun s : ℝ ↦ (s ^ ((α + r) - 1) * (1 - s) ^ (β - 1)) *
        (Real.Gamma (α + β) / (Real.Gamma α * Real.Gamma β))) (Set.Ioo (0 : ℝ) 1) := by
    intro s hs
    dsimp only
    rw [betaUnitDensity_apply, ← mul_assoc, ← mul_assoc, ← Real.rpow_add hs.1]
    ring_nf
  rw [setIntegral_congr_fun measurableSet_Ioo hcongr, integral_mul_const,
    Real.betaIntegral_eq_gamma_div hαr hβ]
  have hΓα : Real.Gamma α ≠ 0 := (Real.Gamma_pos_of_pos hα).ne'
  have hΓβ : Real.Gamma β ≠ 0 := (Real.Gamma_pos_of_pos hβ).ne'
  have hΓαβ : Real.Gamma (α + β) ≠ 0 := (Real.Gamma_pos_of_pos (add_pos hα hβ)).ne'
  have hΓαβr : Real.Gamma (α + β + r) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hsum : α + r + β = α + β + r := by ring
  rw [hsum]
  field_simp [hΓα, hΓβ, hΓαβ, hΓαβr]

private theorem betaUnitDensity_shift (a b δ t : ℝ) (ha : 0 < a) (hab : a < b) (ht : 0 < t) :
    betaUnitDensity (a + δ) ((b + δ) - (a + δ)) t =
      ((Real.Gamma (b + δ) * Real.Gamma a) / (Real.Gamma (a + δ) * Real.Gamma b)) *
        t ^ δ * betaUnitDensity a (b - a) t := by
  have hba : 0 < b - a := sub_pos.mpr hab
  have hsub : (b + δ) - (a + δ) = b - a := by ring
  have hadd : a + δ + (b - a) = b + δ := by ring
  have hab_eq : a + (b - a) = b := add_sub_cancel a b
  rw [betaUnitDensity_apply, betaUnitDensity_apply, hsub, hadd, hab_eq]
  have hpow : t ^ (a + δ - 1) = t ^ δ * t ^ (a - 1) := by
    rw [show a + δ - 1 = δ + (a - 1) by ring, Real.rpow_add ht]
  rw [hpow]
  have hΓa : Real.Gamma a ≠ 0 := (Real.Gamma_pos_of_pos ha).ne'
  have hΓb : Real.Gamma b ≠ 0 := (Real.Gamma_pos_of_pos (ha.trans hab)).ne'
  have hΓba : Real.Gamma (b - a) ≠ 0 := (Real.Gamma_pos_of_pos hba).ne'
  by_cases hΓaδ : Real.Gamma (a + δ) = 0
  · simp [hΓaδ]
  · field_simp [hΓa, hΓb, hΓba, hΓaδ]

/-- Recursive $(q + 1)$-fold multiplicative Beta convolution Stieltjes density on $(0, 1)$
associated with parameters $0 < a_k < b_k$ ($k = 0, \dots, q$). -/
@[nolint defsWithUnderscore]
noncomputable def karpSitnikDensity :
    (q : ℕ) → (Fin (q + 1) → ℝ) → (Fin (q + 1) → ℝ) → ℝ → ℝ
  | 0, a, b, s => betaUnitDensity (a 0) (b 0 - a 0) s
  | q + 1, a, b, s =>
      ∫ u in Set.Ioo s 1,
        karpSitnikDensity q (Fin.init a) (Fin.init b) u *
          betaUnitDensity (a (Fin.last (q + 1)))
            (b (Fin.last (q + 1)) - a (Fin.last (q + 1))) (s / u) / u

/-- Base-case unfolding identity for `karpSitnikDensity`. -/
@[simp, grind =]
theorem karpSitnikDensity_zero (a b : Fin 1 → ℝ) (s : ℝ) :
    karpSitnikDensity 0 a b s = betaUnitDensity (a 0) (b 0 - a 0) s := by
  unfold karpSitnikDensity
  rfl

/-- Recursive-step unfolding identity for `karpSitnikDensity`. -/
theorem karpSitnikDensity_succ (q : ℕ) (a b : Fin (q + 2) → ℝ) (s : ℝ) :
    karpSitnikDensity (q + 1) a b s =
      ∫ u in Set.Ioo s 1,
        karpSitnikDensity q (Fin.init a) (Fin.init b) u *
          betaUnitDensity (a (Fin.last (q + 1)))
            (b (Fin.last (q + 1)) - a (Fin.last (q + 1))) (s / u) / u := by
  conv_lhs => unfold karpSitnikDensity

private theorem integrableOn_of_ofReal_lintegral_ne_top {s : Set ℝ} {f : ℝ → ℝ}
    (hf : AEStronglyMeasurable f (volume.restrict s))
    (hnn : ∀ᵐ x ∂(volume.restrict s), 0 ≤ f x)
    (hl : ∫⁻ x in s, ENNReal.ofReal (f x) ≠ ⊤) : IntegrableOn f s := by
  refine ⟨hf, ?_⟩
  rw [HasFiniteIntegral]
  have heq : (fun x ↦ (‖f x‖ₑ : ℝ≥0∞)) =ᵐ[volume.restrict s] fun x ↦ ENNReal.ofReal (f x) := by
    filter_upwards [hnn] with x hx
    rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg hx]
  rwa [lintegral_congr_ae heq, lt_top_iff_ne_top]

private theorem measurable_karpSitnikDensity :
    ∀ (q : ℕ) (a b : Fin (q + 1) → ℝ), Measurable (karpSitnikDensity q a b)
  | 0, a, b => measurable_betaUnitDensity (a 0) (b 0 - a 0)
  | q + 1, a, b => by
    have hq := measurable_karpSitnikDensity q (Fin.init a) (Fin.init b)
    have hβ := measurable_betaUnitDensity (a (Fin.last (q + 1)))
      (b (Fin.last (q + 1)) - a (Fin.last (q + 1)))
    have hset : MeasurableSet {p : ℝ × ℝ | p.1 < p.2 ∧ p.2 < 1} :=
      (isOpen_lt continuous_fst continuous_snd).measurableSet.inter
        (isOpen_lt continuous_snd continuous_const).measurableSet
    have hF : Measurable fun p : ℝ × ℝ ↦
        karpSitnikDensity q (Fin.init a) (Fin.init b) p.2 *
          betaUnitDensity (a (Fin.last (q + 1)))
            (b (Fin.last (q + 1)) - a (Fin.last (q + 1))) (p.1 / p.2) / p.2 :=
      ((hq.comp measurable_snd).mul
        (hβ.comp (measurable_fst.div measurable_snd))).div measurable_snd
    have hg : StronglyMeasurable
        ({p : ℝ × ℝ | p.1 < p.2 ∧ p.2 < 1}.indicator fun p ↦
          karpSitnikDensity q (Fin.init a) (Fin.init b) p.2 *
            betaUnitDensity (a (Fin.last (q + 1)))
              (b (Fin.last (q + 1)) - a (Fin.last (q + 1))) (p.1 / p.2) / p.2) :=
      (hF.indicator hset).stronglyMeasurable
    have hm : StronglyMeasurable fun s : ℝ ↦
        ∫ u : ℝ, ({p : ℝ × ℝ | p.1 < p.2 ∧ p.2 < 1}.indicator fun p ↦
          karpSitnikDensity q (Fin.init a) (Fin.init b) p.2 *
            betaUnitDensity (a (Fin.last (q + 1)))
              (b (Fin.last (q + 1)) - a (Fin.last (q + 1))) (p.1 / p.2) / p.2) (s, u) :=
      hg.integral_prod_right'
    have hfun : (fun s : ℝ ↦
        ∫ u : ℝ, ({p : ℝ × ℝ | p.1 < p.2 ∧ p.2 < 1}.indicator fun p ↦
          karpSitnikDensity q (Fin.init a) (Fin.init b) p.2 *
            betaUnitDensity (a (Fin.last (q + 1)))
              (b (Fin.last (q + 1)) - a (Fin.last (q + 1))) (p.1 / p.2) / p.2) (s, u)) =
        karpSitnikDensity (q + 1) a b := by
      ext s
      rw [karpSitnikDensity_succ, ← integral_indicator measurableSet_Ioo]
      refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
      by_cases hu : u ∈ Set.Ioo s 1
      · have hp : (s, u) ∈ {p : ℝ × ℝ | p.1 < p.2 ∧ p.2 < 1} := hu
        simp [hu, hp]
      · have hp : (s, u) ∉ {p : ℝ × ℝ | p.1 < p.2 ∧ p.2 < 1} := hu
        simp [hu, hp]
    rw [← hfun]
    exact hm.measurable

private theorem image_div_Ioo_right {s a b : ℝ} (hs : 0 < s) (ha : 0 < a) (hab : a ≤ b) :
    (fun u : ℝ ↦ s / u) '' Set.Ioo a b = Set.Ioo (s / b) (s / a) := by
  ext v
  simp only [mem_image, mem_Ioo]
  constructor
  · rintro ⟨u, ⟨hau, hub⟩, rfl⟩
    have hu : 0 < u := ha.trans hau
    exact ⟨div_lt_div_of_pos_left hs hu hub, div_lt_div_of_pos_left hs ha hau⟩
  · rintro ⟨hvb, hva⟩
    have hv : 0 < v := (div_pos hs (ha.trans_le hab)).trans hvb
    refine ⟨s / v, ⟨?_, ?_⟩, div_div_cancel₀ hs.ne'⟩
    · rw [lt_div_iff₀ hv]
      have h1 : v * a < s := (lt_div_iff₀ ha).mp hva
      linarith
    · rw [div_lt_iff₀ hv]
      have h1 : s < v * b := (div_lt_iff₀ (ha.trans_le hab)).mp hvb
      linarith

private theorem integrableOn_div_subst_Ioo_iff {s a b : ℝ} (hs : 0 < s) (ha : 0 < a) (hab : a ≤ b)
    (g : ℝ → ℝ) :
    IntegrableOn g (Set.Ioo (s / b) (s / a)) ↔
      IntegrableOn (fun u ↦ (s / u ^ 2) * g (s / u)) (Set.Ioo a b) := by
  rw [← image_div_Ioo_right hs ha hab]
  have hf' : ∀ u ∈ Set.Ioo a b, HasDerivWithinAt (fun t ↦ s / t) (-s / u ^ 2) (Set.Ioo a b) u := by
    intro u hu
    have hu_pos : 0 < u := ha.trans hu.1
    have hd : HasDerivAt (fun t ↦ s / t) (-s / u ^ 2) u := by
      convert (hasDerivAt_const u s).div (hasDerivAt_id' u) hu_pos.ne' using 1
      ring
    exact hd.hasDerivWithinAt
  have hanti : AntitoneOn (fun t ↦ s / t) (Set.Ioo a b) := by
    intro u₁ hu₁ u₂ _ hu₁₂
    exact div_le_div_of_nonneg_left hs.le (ha.trans hu₁.1) hu₁₂
  rw [integrableOn_image_iff_integrableOn_deriv_smul_of_antitoneOn measurableSet_Ioo hf' hanti g]
  refine integrableOn_congr_fun (fun u _ ↦ ?_) measurableSet_Ioo
  simp only [smul_eq_mul]
  ring

private theorem integrableOn_betaUnitDensity {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    IntegrableOn (betaUnitDensity α β) (Set.Ioo (0 : ℝ) 1) := by
  have hl := Real.lintegral_beta_eq_gamma_div hα hβ
  have h1 : IntegrableOn (fun s : ℝ ↦ s ^ (α - 1) * (1 - s) ^ (β - 1)) (Set.Ioo (0 : ℝ) 1) := by
    refine integrableOn_of_ofReal_lintegral_ne_top
      ((measurable_id.pow_const _).mul
        ((measurable_const.sub measurable_id).pow_const _)).aestronglyMeasurable
      (ae_restrict_of_forall_mem measurableSet_Ioo fun s hs ↦
        mul_nonneg (Real.rpow_nonneg hs.1.le _) (Real.rpow_nonneg (sub_nonneg.mpr hs.2.le) _)) ?_
    rw [hl]
    exact ENNReal.ofReal_ne_top
  exact h1.mul_const _

private theorem integrableOn_betaUnitDensity_div_of_pos_left {α β c : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hc : 0 < c) :
    IntegrableOn (fun v ↦ betaUnitDensity α β v / v) (Set.Ioo c 1) := by
  by_cases hc1 : c < 1
  · have hsub : Set.Ioo c 1 ⊆ Set.Ioo (0 : ℝ) 1 := Set.Ioo_subset_Ioo_left hc.le
    have hdom : IntegrableOn (fun v ↦ (1 / c) * betaUnitDensity α β v) (Set.Ioo c 1) :=
      ((integrableOn_betaUnitDensity hα hβ).mono_set hsub).const_mul (1 / c)
    refine hdom.mono' (((measurable_betaUnitDensity α β).div measurable_id).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with v hv
    have hv_pos : 0 < v := hc.trans hv.1
    rw [Real.norm_of_nonneg (div_nonneg (betaUnitDensity_nonneg hα hβ (hsub hv)) hv_pos.le),
      div_eq_inv_mul, one_div]
    exact mul_le_mul_of_nonneg_right (inv_anti₀ hc hv.1.le)
      (betaUnitDensity_nonneg hα hβ (hsub hv))
  · have hemp : Set.Ioo c 1 = ∅ := Set.Ioo_eq_empty hc1
    rw [hemp]
    exact integrableOn_empty

private theorem integrableOn_betaUnitDensity_div_subst_left {α β s m : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hs : 0 < s) (hsm : s ≤ m) :
    IntegrableOn (fun u ↦ betaUnitDensity α β (s / u) / u) (Set.Ioo s m) := by
  have h1 := integrableOn_betaUnitDensity_div_of_pos_left hα hβ (div_pos hs (hs.trans_le hsm))
  have h1' : IntegrableOn (fun v ↦ betaUnitDensity α β v / v) (Set.Ioo (s / m) (s / s)) := by
    rwa [div_self hs.ne']
  rw [integrableOn_div_subst_Ioo_iff hs hs hsm] at h1'
  refine h1'.congr_fun (fun u hu ↦ ?_) measurableSet_Ioo
  have hu_pos : 0 < u := hs.trans hu.1
  field_simp [hs.ne', hu_pos.ne']

private theorem karpSitnikDensity_properties :
    ∀ (q : ℕ) {a b : Fin (q + 1) → ℝ},
      (∀ k : Fin (q + 1), 0 < a k ∧ a k < b k) →
      (∀ s ∈ Set.Ioo (0 : ℝ) 1, 0 < karpSitnikDensity q a b s) ∧
      (∀ c d : ℝ, 0 < c → d < 1 → ∃ M : ℝ, ∀ s ∈ Set.Icc c d, karpSitnikDensity q a b s ≤ M) ∧
      (∀ r : ℝ, (∀ k : Fin (q + 1), 0 < a k + r) →
        ∫⁻ s in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (s ^ r * karpSitnikDensity q a b s) =
          ENNReal.ofReal (∏ k : Fin (q + 1),
            (Real.Gamma (a k + r) * Real.Gamma (b k)) / (Real.Gamma (b k + r) * Real.Gamma (a k))))
  | 0, a, b, hab => by
    obtain ⟨ha0, hab0⟩ := hab 0
    have hβ0 : 0 < b 0 - a 0 := sub_pos.mpr hab0
    refine ⟨fun s hs ↦ betaUnitDensity_pos ha0 hβ0 hs, fun c d hc hd ↦ ?_, fun r hr ↦ ?_⟩
    · by_cases hcd : c ≤ d
      · have hsub : Set.Icc c d ⊆ Set.Ioo (0 : ℝ) 1 := fun s hs ↦
          ⟨hc.trans_le hs.1, hs.2.trans_lt hd⟩
        obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
          ((continuousOn_betaUnitDensity (a 0) (b 0 - a 0)).mono hsub)
        exact ⟨M, fun s hs ↦ (le_abs_self _).trans (hM s hs)⟩
      · exact ⟨0, fun s hs ↦ (hcd (hs.1.trans hs.2)).elim⟩
    · have hdom : IntegrableOn (fun s : ℝ ↦
          (s ^ ((a 0 + r) - 1) * (1 - s) ^ ((b 0 - a 0) - 1)) *
            (Real.Gamma (a 0 + (b 0 - a 0)) / (Real.Gamma (a 0) * Real.Gamma (b 0 - a 0))))
          (Set.Ioo (0 : ℝ) 1) := by
        have hl := Real.lintegral_beta_eq_gamma_div (hr 0) hβ0
        have h1 : IntegrableOn (fun s : ℝ ↦ s ^ (a 0 + r - 1) * (1 - s) ^ (b 0 - a 0 - 1))
            (Set.Ioo (0 : ℝ) 1) := by
          refine integrableOn_of_ofReal_lintegral_ne_top
            ((measurable_id.pow_const _).mul
              ((measurable_const.sub measurable_id).pow_const _)).aestronglyMeasurable
            (ae_restrict_of_forall_mem measurableSet_Ioo fun s hs ↦
              mul_nonneg (Real.rpow_nonneg hs.1.le _)
                (Real.rpow_nonneg (sub_nonneg.mpr hs.2.le) _)) ?_
          rw [hl]
          exact ENNReal.ofReal_ne_top
        exact h1.mul_const _
      have hint : IntegrableOn (fun s : ℝ ↦ s ^ r * betaUnitDensity (a 0) (b 0 - a 0) s)
          (Set.Ioo (0 : ℝ) 1) := by
        refine hdom.congr_fun (fun s hs ↦ ?_) measurableSet_Ioo
        dsimp only
        rw [betaUnitDensity_apply, ← mul_assoc, ← mul_assoc, ← Real.rpow_add hs.1]
        ring_nf
      have hnn : 0 ≤ᵐ[volume.restrict (Set.Ioo (0 : ℝ) 1)]
          fun s : ℝ ↦ s ^ r * betaUnitDensity (a 0) (b 0 - a 0) s := by
        refine ae_restrict_of_forall_mem measurableSet_Ioo fun s hs ↦ ?_
        exact mul_nonneg (Real.rpow_nonneg hs.1.le _) (betaUnitDensity_nonneg ha0 hβ0 hs)
      simp_rw [karpSitnikDensity_zero]
      rw [← ofReal_integral_eq_lintegral_ofReal hint hnn,
        integral_rpow_mul_betaUnitDensity ha0 hβ0 (hr 0), Fin.prod_univ_one]
      have hadd : a 0 + (b 0 - a 0) = b 0 := add_sub_cancel _ _
      rw [hadd]
  | q + 1, a, b, hab => by
    have hab_init : ∀ k : Fin (q + 1), 0 < Fin.init a k ∧ Fin.init a k < Fin.init b k :=
      fun k ↦ hab k.castSucc
    obtain ⟨hpos_q, hbdd_q, hlint_q⟩ := karpSitnikDensity_properties q hab_init
    obtain ⟨ha_last, hab_last⟩ := hab (Fin.last (q + 1))
    have hβ_last : 0 < b (Fin.last (q + 1)) - a (Fin.last (q + 1)) := sub_pos.mpr hab_last
    let ρ := karpSitnikDensity q (Fin.init a) (Fin.init b)
    let βd := betaUnitDensity (a (Fin.last (q + 1))) (b (Fin.last (q + 1)) - a (Fin.last (q + 1)))
    have hρ_int : IntegrableOn ρ (Set.Ioo (0 : ℝ) 1) := by
      have h0 : ∀ k : Fin (q + 1), 0 < Fin.init a k + 0 := fun k ↦ by
        rw [add_zero]; exact (hab_init k).1
      have hl0 := hlint_q 0 h0
      have hcongr :
          (fun s : ℝ ↦ ENNReal.ofReal (s ^ (0 : ℝ) * ρ s)) =ᵐ[volume.restrict (Set.Ioo 0 1)]
          fun s : ℝ ↦ ENNReal.ofReal (ρ s) := by
        refine ae_restrict_of_forall_mem measurableSet_Ioo fun s _ ↦ ?_
        simp [Real.rpow_zero]
      rw [lintegral_congr_ae hcongr] at hl0
      refine integrableOn_of_ofReal_lintegral_ne_top
        (measurable_karpSitnikDensity q (Fin.init a) (Fin.init b)).aestronglyMeasurable
        (ae_restrict_of_forall_mem measurableSet_Ioo fun s hs ↦ (hpos_q s hs).le) ?_
      rw [hl0]
      exact ENNReal.ofReal_ne_top
    have h_inner_int : ∀ s ∈ Set.Ioo (0 : ℝ) 1,
        IntegrableOn (fun u ↦ ρ u * βd (s / u) / u) (Set.Ioo s 1) := by
      intro s hs
      let m := (s + 1) / 2
      have hsm : s < m := by dsimp [m]; linarith [hs.2]
      have hm1 : m < 1 := by dsimp [m]; linarith [hs.2]
      have hunion : Set.Ioo s 1 = Set.Ioo s m ∪ Set.Ico m 1 :=
        (Set.Ioo_union_Ico_eq_Ioo hsm hm1.le).symm
      rw [hunion]
      refine IntegrableOn.union ?_ ?_
      · obtain ⟨M₁, hM₁⟩ := hbdd_q s m hs.1 hm1
        have hdom :=
          (integrableOn_betaUnitDensity_div_subst_left ha_last hβ_last hs.1 hsm.le).const_mul M₁
        refine hdom.mono' (((measurable_karpSitnikDensity q _ _).mul
          ((measurable_betaUnitDensity _ _).comp (measurable_const.div measurable_id))).div
            measurable_id).aestronglyMeasurable ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
        have hu_Ioo : u ∈ Set.Ioo (0 : ℝ) 1 := ⟨hs.1.trans hu.1, hu.2.trans hm1⟩
        have hsu_Ioo : s / u ∈ Set.Ioo (0 : ℝ) 1 :=
          ⟨div_pos hs.1 hu_Ioo.1, (div_lt_one hu_Ioo.1).mpr hu.1⟩
        have h_nn : 0 ≤ ρ u * βd (s / u) / u :=
          div_nonneg (mul_nonneg (hpos_q u hu_Ioo).le
            (betaUnitDensity_nonneg ha_last hβ_last hsu_Ioo)) hu_Ioo.1.le
        rw [Real.norm_of_nonneg h_nn, ← mul_div_assoc]
        exact div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right (hM₁ u ⟨hu.1.le, hu.2.le⟩)
            (betaUnitDensity_nonneg ha_last hβ_last hsu_Ioo)) hu_Ioo.1.le
      · have hcont : ContinuousOn (fun u : ℝ ↦ βd (s / u) / u) (Set.Icc m 1) := by
          refine ContinuousOn.div ?_ continuousOn_id fun u hu ↦ ((hs.1.trans hsm).trans_le hu.1).ne'
          refine (continuousOn_betaUnitDensity _ _).comp
            (continuousOn_const.div continuousOn_id fun u hu ↦ ((hs.1.trans hsm).trans_le hu.1).ne')
            fun u hu ↦ ?_
          have hu_pos : 0 < u := (hs.1.trans hsm).trans_le hu.1
          exact ⟨div_pos hs.1 hu_pos, (div_lt_one hu_pos).mpr (hsm.trans_le hu.1)⟩
        obtain ⟨M₂, hM₂⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
        have hdom := (hρ_int.mono_set (Set.Ico_subset_Ioo (hs.1.trans hsm) le_rfl)).const_mul M₂
        refine hdom.mono' (((measurable_karpSitnikDensity q _ _).mul
          ((measurable_betaUnitDensity _ _).comp (measurable_const.div measurable_id))).div
            measurable_id).aestronglyMeasurable ?_
        filter_upwards [ae_restrict_mem measurableSet_Ico] with u hu
        have hu_Ioo : u ∈ Set.Ioo (0 : ℝ) 1 := ⟨(hs.1.trans hsm).trans_le hu.1, hu.2⟩
        have hsu_Ioo : s / u ∈ Set.Ioo (0 : ℝ) 1 :=
          ⟨div_pos hs.1 hu_Ioo.1, (div_lt_one hu_Ioo.1).mpr (hsm.trans_le hu.1)⟩
        have h_nn : 0 ≤ ρ u * βd (s / u) / u :=
          div_nonneg (mul_nonneg (hpos_q u hu_Ioo).le
            (betaUnitDensity_nonneg ha_last hβ_last hsu_Ioo)) hu_Ioo.1.le
        rw [Real.norm_of_nonneg h_nn, mul_div_assoc, mul_comm]
        exact mul_le_mul_of_nonneg_right
          ((le_abs_self _).trans (hM₂ u ⟨hu.1, hu.2.le⟩)) (hpos_q u hu_Ioo).le
    have hpos_step : ∀ s ∈ Set.Ioo (0 : ℝ) 1, 0 < karpSitnikDensity (q + 1) a b s := by
      intro s hs
      rw [karpSitnikDensity_succ]
      rw [setIntegral_pos_iff_support_of_nonneg_ae
        (ae_restrict_of_forall_mem measurableSet_Ioo fun u hu ↦ ?_) (h_inner_int s hs)]
      · have hsub :
            Set.Ioo s 1 ⊆ Function.support (fun u ↦ ρ u * βd (s / u) / u) ∩ Set.Ioo s 1 := by
          intro u hu
          refine ⟨?_, hu⟩
          have hu_Ioo : u ∈ Set.Ioo (0 : ℝ) 1 := ⟨hs.1.trans hu.1, hu.2⟩
          have hsu_Ioo : s / u ∈ Set.Ioo (0 : ℝ) 1 :=
            ⟨div_pos hs.1 hu_Ioo.1, (div_lt_one hu_Ioo.1).mpr hu.1⟩
          exact (div_pos (mul_pos (hpos_q u hu_Ioo) (betaUnitDensity_pos ha_last hβ_last hsu_Ioo))
            hu_Ioo.1).ne'
        exact (by simp [hs.2] : 0 < volume (Set.Ioo s 1)).trans_le (measure_mono hsub)
      · have hu_Ioo : u ∈ Set.Ioo (0 : ℝ) 1 := ⟨hs.1.trans hu.1, hu.2⟩
        have hsu_Ioo : s / u ∈ Set.Ioo (0 : ℝ) 1 :=
          ⟨div_pos hs.1 hu_Ioo.1, (div_lt_one hu_Ioo.1).mpr hu.1⟩
        exact div_nonneg (mul_nonneg (hpos_q u hu_Ioo).le
          (betaUnitDensity_nonneg ha_last hβ_last hsu_Ioo)) hu_Ioo.1.le
    refine ⟨hpos_step, fun c d hc hd ↦ ?_, fun r hr ↦ ?_⟩
    · by_cases hcd : c ≤ d
      · let m := (d + 1) / 2
        have hdm : d < m := by dsimp [m]; linarith
        have hm1 : m < 1 := by dsimp [m]; linarith
        obtain ⟨M₁, hM₁⟩ := hbdd_q c m hc hm1
        have hβ_int_val : ∫ v in Set.Ioo (0 : ℝ) 1, βd v = 1 := by
          have h0 := integral_rpow_mul_betaUnitDensity ha_last hβ_last (r := 0) (by linarith)
          simp only [Real.rpow_zero, one_mul, add_zero] at h0
          have hΓa : Real.Gamma (a (Fin.last (q + 1))) ≠ 0 := (Real.Gamma_pos_of_pos ha_last).ne'
          have hΓb : Real.Gamma (a (Fin.last (q + 1)) +
              (b (Fin.last (q + 1)) - a (Fin.last (q + 1)))) ≠ 0 :=
            (Real.Gamma_pos_of_pos (add_pos ha_last hβ_last)).ne'
          rw [h0]
          field_simp [hΓa, hΓb]
        have hρ_int_val : ∫ u in Set.Ioo (0 : ℝ) 1, ρ u = 1 := by
          have h0 : ∀ k : Fin (q + 1), 0 < Fin.init a k + 0 := fun k ↦ by
            rw [add_zero]; exact (hab_init k).1
          have hl0 := hlint_q 0 h0
          have hcongr :
              (fun u : ℝ ↦ ENNReal.ofReal (u ^ (0 : ℝ) * ρ u)) =ᵐ[volume.restrict (Set.Ioo 0 1)]
              fun u : ℝ ↦ ENNReal.ofReal (ρ u) := by
            refine ae_restrict_of_forall_mem measurableSet_Ioo fun u _ ↦ ?_
            simp [Real.rpow_zero]
          rw [lintegral_congr_ae hcongr,
            ← ofReal_integral_eq_lintegral_ofReal hρ_int
              (ae_restrict_of_forall_mem measurableSet_Ioo fun u hu ↦ (hpos_q u hu).le)] at hl0
          have hprod1 : (∏ k : Fin (q + 1),
              (Real.Gamma (Fin.init a k + 0) * Real.Gamma (Fin.init b k)) /
                (Real.Gamma (Fin.init b k + 0) * Real.Gamma (Fin.init a k))) = 1 := by
            refine Finset.prod_eq_one fun k _ ↦ ?_
            simp only [add_zero]
            have hΓak : Real.Gamma (Fin.init a k) ≠ 0 := (Real.Gamma_pos_of_pos (hab_init k).1).ne'
            have hΓbk : Real.Gamma (Fin.init b k) ≠ 0 :=
              (Real.Gamma_pos_of_pos ((hab_init k).1.trans (hab_init k).2)).ne'
            field_simp [hΓak, hΓbk]
          rw [hprod1] at hl0
          exact (ENNReal.ofReal_eq_ofReal_iff
            (setIntegral_nonneg measurableSet_Ioo fun u hu ↦ (hpos_q u hu).le) zero_le_one).mp hl0
        let R := Set.Icc (c / 1) (d / m)
        have hR_sub : R ⊆ Set.Ioo (0 : ℝ) 1 := by
          intro v hv
          refine ⟨(div_pos hc zero_lt_one).trans_le hv.1, hv.2.trans_lt ?_⟩
          rw [div_lt_one (hc.trans_le (hcd.trans hdm.le))]
          exact hdm
        have hcont_β : ContinuousOn (fun v : ℝ ↦ βd v) R :=
          (continuousOn_betaUnitDensity _ _).mono hR_sub
        obtain ⟨M₂, hM₂⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont_β
        refine ⟨max 0 M₁ * (m / c) + (max 0 M₂ / m) * 1, fun s hs ↦ ?_⟩
        have hs_Ioo : s ∈ Set.Ioo (0 : ℝ) 1 := ⟨hc.trans_le hs.1, hs.2.trans_lt hd⟩
        have hsm : s < m := hs.2.trans_lt hdm
        rw [karpSitnikDensity_succ, ← Set.Ioo_union_Ico_eq_Ioo hsm hm1.le,
          setIntegral_union
            (disjoint_left.mpr fun u hu1 hu2 ↦
              not_lt_of_ge (Set.mem_Ico.mp hu2).1 (Set.mem_Ioo.mp hu1).2)
            measurableSet_Ico
            ((h_inner_int s hs_Ioo).mono_set (Set.Ioo_subset_Ioo_right hm1.le))
            ((h_inner_int s hs_Ioo).mono_set (Set.Ico_subset_Ioo_left hsm))]
        refine add_le_add ?_ ?_
        · have hle1 : ∫ u in Set.Ioo s m, ρ u * βd (s / u) / u ≤
              ∫ u in Set.Ioo s m, max 0 M₁ * (βd (s / u) / u) := by
            refine setIntegral_mono_on
              ((h_inner_int s hs_Ioo).mono_set (Set.Ioo_subset_Ioo_right hm1.le))
              ((integrableOn_betaUnitDensity_div_subst_left ha_last hβ_last
                hs_Ioo.1 hsm.le).const_mul _)
              measurableSet_Ioo fun u hu ↦ ?_
            have hu_Ioo : u ∈ Set.Ioo (0 : ℝ) 1 := ⟨hs_Ioo.1.trans hu.1, hu.2.trans hm1⟩
            have hsu_Ioo : s / u ∈ Set.Ioo (0 : ℝ) 1 :=
              ⟨div_pos hs_Ioo.1 hu_Ioo.1, (div_lt_one hu_Ioo.1).mpr hu.1⟩
            rw [← mul_div_assoc]
            exact div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_right
                ((hM₁ u ⟨hs.1.trans hu.1.le, hu.2.le⟩).trans (le_max_right _ _))
                (betaUnitDensity_nonneg ha_last hβ_last hsu_Ioo)) hu_Ioo.1.le
          have hsubst :
              ∫ u in Set.Ioo s m, βd (s / u) / u = ∫ v in Set.Ioo (s / m) 1, βd v / v := by
            have heq := integral_image_eq_integral_deriv_smul_of_antitoneOn
              (s := Set.Ioo s m) (f := fun t ↦ s / t) (f' := fun t ↦ -s / t ^ 2) measurableSet_Ioo
              (fun u hu ↦ by
                have hu_pos : 0 < u := hs_Ioo.1.trans hu.1
                have hd : HasDerivAt (fun t ↦ s / t) (-s / u ^ 2) u := by
                  convert (hasDerivAt_const u s).div (hasDerivAt_id' u) hu_pos.ne' using 1
                  ring
                exact hd.hasDerivWithinAt)
              (fun u₁ hu₁ u₂ _ hu₁₂ ↦
                div_le_div_of_nonneg_left hs_Ioo.1.le (hs_Ioo.1.trans hu₁.1) hu₁₂)
              (fun v ↦ βd v / v)
            rw [image_div_Ioo_right hs_Ioo.1 hs_Ioo.1 hsm.le, div_self hs_Ioo.1.ne'] at heq
            rw [heq]
            refine setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
            have hu_pos : 0 < u := hs_Ioo.1.trans hu.1
            simp only [smul_eq_mul]
            field_simp [hs_Ioo.1.ne', hu_pos.ne']
          have hle2 : ∫ v in Set.Ioo (s / m) 1, βd v / v ≤ (m / c) * 1 := by
            have h1 : (m / c) * 1 = ∫ v in Set.Ioo (0 : ℝ) 1, (m / c) * βd v := by
              rw [integral_const_mul, hβ_int_val]
            rw [h1]
            have hsm_pos : 0 < s / m := div_pos hs_Ioo.1 (hs_Ioo.1.trans hsm)
            have hsub : Set.Ioo (s / m) 1 ⊆ Set.Ioo (0 : ℝ) 1 := Set.Ioo_subset_Ioo_left hsm_pos.le
            calc
              ∫ v in Set.Ioo (s / m) 1, βd v / v ≤ ∫ v in Set.Ioo (s / m) 1, (m / c) * βd v := by
                refine setIntegral_mono_on
                  (integrableOn_betaUnitDensity_div_of_pos_left ha_last hβ_last hsm_pos)
                  (((integrableOn_betaUnitDensity ha_last hβ_last).mono_set hsub).const_mul _)
                  measurableSet_Ioo fun v hv ↦ ?_
                have hv_pos : 0 < v := hsm_pos.trans hv.1
                have hcm : c / m ≤ v :=
                  (div_le_div_of_nonneg_right hs.1 (hs_Ioo.1.trans hsm).le).trans hv.1.le
                have hinv : 1 / v ≤ m / c := by
                  rw [div_le_div_iff₀ hv_pos hc]
                  have h1 : c ≤ v * m := (div_le_iff₀ (hs_Ioo.1.trans hsm)).mp hcm
                  linarith
                rw [div_eq_inv_mul, ← one_div]
                exact mul_le_mul_of_nonneg_right hinv
                  (betaUnitDensity_nonneg ha_last hβ_last (hsub hv))
              _ ≤ ∫ v in Set.Ioo (0 : ℝ) 1, (m / c) * βd v :=
                setIntegral_mono_set
                  ((integrableOn_betaUnitDensity ha_last hβ_last).const_mul _)
                  (ae_restrict_of_forall_mem measurableSet_Ioo fun v hv ↦
                    mul_nonneg (div_nonneg (hs_Ioo.1.trans hsm).le hc.le)
                      (betaUnitDensity_nonneg ha_last hβ_last hv))
                  (Filter.Eventually.of_forall fun v hv ↦ hsub hv)
          calc
            ∫ u in Set.Ioo s m, ρ u * βd (s / u) / u ≤
                max 0 M₁ * ∫ u in Set.Ioo s m, βd (s / u) / u := by
              rw [← integral_const_mul]; exact hle1
            _ = max 0 M₁ * ∫ v in Set.Ioo (s / m) 1, βd v / v := by rw [hsubst]
            _ ≤ max 0 M₁ * ((m / c) * 1) := mul_le_mul_of_nonneg_left hle2 (le_max_left _ _)
            _ = max 0 M₁ * (m / c) := by ring
        · have hle3 : ∫ u in Set.Ico m 1, ρ u * βd (s / u) / u ≤
              ∫ u in Set.Ico m 1, (max 0 M₂ / m) * ρ u := by
            refine setIntegral_mono_on
              ((h_inner_int s hs_Ioo).mono_set (Set.Ico_subset_Ioo_left hsm))
              ((hρ_int.mono_set (Set.Ico_subset_Ioo (hs_Ioo.1.trans hsm) le_rfl)).const_mul _)
              measurableSet_Ico fun u hu ↦ ?_
            have hu_Ioo : u ∈ Set.Ioo (0 : ℝ) 1 := ⟨(hs_Ioo.1.trans hsm).trans_le hu.1, hu.2⟩
            have hsu_R : s / u ∈ R := show s / u ∈ Set.Icc (c / 1) (d / m) from
              ⟨(div_le_div_of_nonneg_right hs.1 zero_le_one).trans
                (div_le_div_of_nonneg_left (hc.trans_le hs.1).le hu_Ioo.1 hu.2.le),
              div_le_div₀ (hc.trans_le (hs.1.trans hs.2)).le hs.2 (hs_Ioo.1.trans hsm) hu.1⟩
            have hβ_le : βd (s / u) ≤ max 0 M₂ :=
              ((le_abs_self _).trans (hM₂ (s / u) hsu_R)).trans (le_max_right _ _)
            have hdiv_le : βd (s / u) / u ≤ max 0 M₂ / m :=
              div_le_div₀ (le_max_left _ _) hβ_le (hs_Ioo.1.trans hsm) hu.1
            rw [mul_div_assoc, mul_comm]
            exact mul_le_mul_of_nonneg_right hdiv_le (hpos_q u hu_Ioo).le
          have hle4 : ∫ u in Set.Ico m 1, (max 0 M₂ / m) * ρ u ≤ (max 0 M₂ / m) * 1 := by
            have h1 : (max 0 M₂ / m) * 1 = ∫ u in Set.Ioo (0 : ℝ) 1, (max 0 M₂ / m) * ρ u := by
              rw [integral_const_mul, hρ_int_val]
            rw [h1]
            exact setIntegral_mono_set (hρ_int.const_mul _)
              (ae_restrict_of_forall_mem measurableSet_Ioo fun u hu ↦
                mul_nonneg (div_nonneg (le_max_left _ _) (hs_Ioo.1.trans hsm).le)
                  (hpos_q u hu).le)
              (Filter.Eventually.of_forall fun u hu ↦
                Set.Ico_subset_Ioo (hs_Ioo.1.trans hsm) le_rfl hu)
          exact hle3.trans hle4
      · exact ⟨0, fun s hs ↦ (hcd (hs.1.trans hs.2)).elim⟩
    · let f_prod : ℝ × ℝ → ℝ := fun p ↦
        (p.1 ^ r * (ρ p.2 * βd (p.1 / p.2) / p.2))
      have hf_meas : Measurable fun p : ℝ × ℝ ↦ ENNReal.ofReal (f_prod p) := by
        refine ENNReal.measurable_ofReal.comp ?_
        dsimp only [f_prod, ρ, βd]
        simp_rw [div_eq_mul_inv]
        have hm := ((measurable_fst.pow_const r).mul
          (((measurable_karpSitnikDensity q (Fin.init a) (Fin.init b)).comp measurable_snd).mul
            ((measurable_betaUnitDensity (a (Fin.last (q + 1)))
              (b (Fin.last (q + 1)) - a (Fin.last (q + 1)))).comp
              (measurable_fst.mul measurable_snd.inv)))).mul measurable_snd.inv
        convert hm using 1
        ext p
        simp [mul_assoc]
      let S_tri : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.1 < p.2}
      have hS_meas : MeasurableSet S_tri := (isOpen_lt continuous_fst continuous_snd).measurableSet
      have h_lhs : ∫⁻ s in Set.Ioo (0 : ℝ) 1,
          ENNReal.ofReal (s ^ r * karpSitnikDensity (q + 1) a b s) =
          ∫⁻ p in Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1,
            S_tri.indicator (fun p ↦ ENNReal.ofReal (f_prod p)) p := by
        rw [Measure.volume_eq_prod, ← Measure.prod_restrict,
          lintegral_prod _ (hf_meas.indicator hS_meas).aemeasurable]
        refine setLIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
        have h_inner_eq : ENNReal.ofReal (s ^ r * karpSitnikDensity (q + 1) a b s) =
            ∫⁻ u in Set.Ioo s 1, ENNReal.ofReal (f_prod (s, u)) := by
          rw [karpSitnikDensity_succ, ← integral_const_mul]
          dsimp only [f_prod]
          rw [← ofReal_integral_eq_lintegral_ofReal ((h_inner_int s hs).const_mul _)
            (ae_restrict_of_forall_mem measurableSet_Ioo fun u hu ↦ ?_)]
          have hu_Ioo : u ∈ Set.Ioo (0 : ℝ) 1 := ⟨hs.1.trans hu.1, hu.2⟩
          have hsu_Ioo : s / u ∈ Set.Ioo (0 : ℝ) 1 :=
            ⟨div_pos hs.1 hu_Ioo.1, (div_lt_one hu_Ioo.1).mpr hu.1⟩
          exact mul_nonneg (Real.rpow_nonneg hs.1.le _)
            (div_nonneg (mul_nonneg (hpos_q u hu_Ioo).le
              (betaUnitDensity_nonneg ha_last hβ_last hsu_Ioo)) hu_Ioo.1.le)
        rw [h_inner_eq]
        conv_lhs => rw [← lintegral_indicator measurableSet_Ioo]
        conv_rhs => rw [← lintegral_indicator measurableSet_Ioo]
        refine lintegral_congr fun u ↦ ?_
        by_cases hu : u ∈ Set.Ioo s 1
        · have hu01 : u ∈ Set.Ioo (0 : ℝ) 1 := ⟨hs.1.trans hu.1, hu.2⟩
          have hp : (s, u) ∈ S_tri := hu.1
          simp [hu, hu01, hp]
        · by_cases hu01 : u ∈ Set.Ioo (0 : ℝ) 1
          · have hp : (s, u) ∉ S_tri := fun hlt ↦ hu ⟨hlt, hu01.2⟩
            simp [hu, hu01, hp]
          · simp [hu, hu01]
      have h_rhs : ∫⁻ p in Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1,
          S_tri.indicator (fun p ↦ ENNReal.ofReal (f_prod p)) p =
          ENNReal.ofReal (∏ k : Fin (q + 2),
            (Real.Gamma (a k + r) * Real.Gamma (b k)) /
              (Real.Gamma (b k + r) * Real.Gamma (a k))) := by
        rw [Measure.volume_eq_prod, ← Measure.prod_restrict,
          lintegral_prod_symm _ (hf_meas.indicator hS_meas).aemeasurable]
        have h_inner_u : ∀ u ∈ Set.Ioo (0 : ℝ) 1,
            ∫⁻ s in Set.Ioo (0 : ℝ) 1,
              S_tri.indicator (fun p ↦ ENNReal.ofReal (f_prod p)) (s, u) =
            ENNReal.ofReal (u ^ r * ρ u) *
              ENNReal.ofReal ((Real.Gamma (a (Fin.last (q + 1)) + r) *
                  Real.Gamma (b (Fin.last (q + 1)))) /
                (Real.Gamma (b (Fin.last (q + 1)) + r) *
                  Real.Gamma (a (Fin.last (q + 1))))) := by
          intro u hu
          have h_ind : ∫⁻ s in Set.Ioo (0 : ℝ) 1,
              S_tri.indicator (fun p ↦ ENNReal.ofReal (f_prod p)) (s, u) =
              ∫⁻ s in Set.Ioo 0 u, ENNReal.ofReal (f_prod (s, u)) := by
            conv_lhs => rw [← lintegral_indicator measurableSet_Ioo]
            conv_rhs => rw [← lintegral_indicator measurableSet_Ioo]
            refine lintegral_congr fun s ↦ ?_
            by_cases hs0u : s ∈ Set.Ioo 0 u
            · have hs01 : s ∈ Set.Ioo (0 : ℝ) 1 := ⟨hs0u.1, hs0u.2.trans hu.2⟩
              have hp : (s, u) ∈ S_tri := hs0u.2
              simp [hs0u, hs01, hp]
            · by_cases hs01 : s ∈ Set.Ioo (0 : ℝ) 1
              · have hp : (s, u) ∉ S_tri := fun hlt ↦ hs0u ⟨hs01.1, hlt⟩
                simp [hs0u, hs01, hp]
              · simp [hs0u, hs01]
          rw [h_ind]
          have hfac : ∀ s ∈ Set.Ioo 0 u,
              ENNReal.ofReal (f_prod (s, u)) =
                ENNReal.ofReal (u ^ r * ρ u) *
                  ENNReal.ofReal ((1 / u) * ((s / u) ^ r * βd (s / u))) := by
            intro s hs
            have hprod_nn : 0 ≤ u ^ r * ρ u :=
              mul_nonneg (Real.rpow_nonneg hu.1.le _) (hpos_q u hu).le
            rw [← ENNReal.ofReal_mul hprod_nn]
            congr 1
            dsimp [f_prod]
            rw [Real.div_rpow hs.1.le hu.1.le]
            field_simp [(Real.rpow_pos_of_pos hu.1 r).ne', hu.1.ne']
          have hm1 : Measurable fun s : ℝ ↦
              ENNReal.ofReal ((1 / u) * ((s / u) ^ r * βd (s / u))) := by
            dsimp only [βd]
            exact ENNReal.measurable_ofReal.comp
              (measurable_const.mul (((measurable_id.div measurable_const).pow_const r).mul
                ((measurable_betaUnitDensity _ _).comp (measurable_id.div measurable_const))))
          rw [setLIntegral_congr_fun measurableSet_Ioo hfac, lintegral_const_mul _ hm1]
          congr 1
          have himg : (fun s : ℝ ↦ s / u) '' Set.Ioo 0 u = Set.Ioo (0 : ℝ) 1 := by
            ext v
            simp only [mem_image, mem_Ioo]
            constructor
            · rintro ⟨s, ⟨hs0, hsu⟩, rfl⟩
              exact ⟨div_pos hs0 hu.1, (div_lt_one hu.1).mpr hsu⟩
            · rintro ⟨hv0, hv1⟩
              refine ⟨v * u, ⟨mul_pos hv0 hu.1, ?_⟩, mul_div_cancel_right₀ v hu.1.ne'⟩
              nlinarith [hu.1]
          have h_beta_lint : ∫⁻ v in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (v ^ r * βd v) =
              ENNReal.ofReal ((Real.Gamma (a (Fin.last (q + 1)) + r) *
                  Real.Gamma (b (Fin.last (q + 1)))) /
                (Real.Gamma (b (Fin.last (q + 1)) + r) *
                  Real.Gamma (a (Fin.last (q + 1))))) := by
            have hcongr :
                (fun v : ℝ ↦ ENNReal.ofReal (v ^ r * βd v)) =ᵐ[volume.restrict (Set.Ioo 0 1)]
                fun v : ℝ ↦ ENNReal.ofReal (v ^ ((a (Fin.last (q + 1)) + r) - 1) *
                  (1 - v) ^ ((b (Fin.last (q + 1)) - a (Fin.last (q + 1))) - 1)) *
                  ENNReal.ofReal (Real.Gamma (a (Fin.last (q + 1)) +
                      (b (Fin.last (q + 1)) - a (Fin.last (q + 1)))) /
                    (Real.Gamma (a (Fin.last (q + 1))) *
                      Real.Gamma (b (Fin.last (q + 1)) - a (Fin.last (q + 1))))) := by
              refine ae_restrict_of_forall_mem measurableSet_Ioo fun v hv ↦ ?_
              have hp_nn : 0 ≤ v ^ ((a (Fin.last (q + 1)) + r) - 1) *
                  (1 - v) ^ ((b (Fin.last (q + 1)) - a (Fin.last (q + 1))) - 1) :=
                mul_nonneg (Real.rpow_nonneg hv.1.le _)
                  (Real.rpow_nonneg (sub_nonneg.mpr hv.2.le) _)
              dsimp only
              rw [← ENNReal.ofReal_mul hp_nn]
              congr 1
              dsimp [βd]
              rw [betaUnitDensity_apply, ← mul_assoc, ← mul_assoc, ← Real.rpow_add hv.1]
              ring_nf
            have hm2 : Measurable fun v : ℝ ↦
                ENNReal.ofReal (v ^ ((a (Fin.last (q + 1)) + r) - 1) *
                  (1 - v) ^ ((b (Fin.last (q + 1)) - a (Fin.last (q + 1))) - 1)) :=
              ENNReal.measurable_ofReal.comp
                ((measurable_id.pow_const _).mul ((measurable_const.sub measurable_id).pow_const _))
            rw [lintegral_congr_ae hcongr, lintegral_mul_const _ hm2,
              Real.lintegral_beta_eq_gamma_div (hr (Fin.last (q + 1))) hβ_last,
              ← ENNReal.ofReal_mul (div_nonneg
                (mul_nonneg (Real.Gamma_pos_of_pos (hr (Fin.last (q + 1)))).le
                  (Real.Gamma_pos_of_pos hβ_last).le)
                (Real.Gamma_pos_of_pos (add_pos (hr (Fin.last (q + 1))) hβ_last)).le)]
            congr 1
            have hadd : a (Fin.last (q + 1)) + (b (Fin.last (q + 1)) - a (Fin.last (q + 1))) =
                b (Fin.last (q + 1)) := add_sub_cancel _ _
            have haddr : a (Fin.last (q + 1)) + r +
                (b (Fin.last (q + 1)) - a (Fin.last (q + 1))) =
                b (Fin.last (q + 1)) + r := by linarith
            rw [hadd, haddr]
            have hΓa : Real.Gamma (a (Fin.last (q + 1))) ≠ 0 := (Real.Gamma_pos_of_pos ha_last).ne'
            have hΓb : Real.Gamma (b (Fin.last (q + 1))) ≠ 0 :=
              (Real.Gamma_pos_of_pos (ha_last.trans hab_last)).ne'
            have hΓβ : Real.Gamma (b (Fin.last (q + 1)) - a (Fin.last (q + 1))) ≠ 0 :=
              (Real.Gamma_pos_of_pos hβ_last).ne'
            have hΓbr : Real.Gamma (b (Fin.last (q + 1)) + r) ≠ 0 :=
              (Real.Gamma_pos_of_pos (by linarith [hab_last, hr (Fin.last (q + 1))])).ne'
            field_simp [hΓa, hΓb, hΓβ, hΓbr]
          simp_rw [ENNReal.ofReal_mul (one_div_nonneg.mpr hu.1.le)]
          rw [← h_beta_lint, ← himg,
            lintegral_image_eq_lintegral_deriv_mul_of_monotoneOn measurableSet_Ioo
              (fun s _ ↦ ((hasDerivAt_id' s).div_const u).hasDerivWithinAt)
              (fun s₁ _ s₂ _ hs₁₂ ↦ div_le_div_of_nonneg_right hs₁₂ hu.1.le)]
        have hm3 : Measurable fun u : ℝ ↦ ENNReal.ofReal (u ^ r * ρ u) := by
          dsimp only [ρ]
          exact ENNReal.measurable_ofReal.comp
            ((measurable_id.pow_const r).mul (measurable_karpSitnikDensity q _ _))
        rw [setLIntegral_congr_fun measurableSet_Ioo h_inner_u, lintegral_mul_const _ hm3,
          hlint_q r (fun k ↦ hr k.castSucc)]
        dsimp only [Fin.init]
        have hprod_nn : 0 ≤ ∏ k : Fin (q + 1),
            (Real.Gamma (a k.castSucc + r) * Real.Gamma (b k.castSucc)) /
              (Real.Gamma (b k.castSucc + r) * Real.Gamma (a k.castSucc)) :=
          Finset.prod_nonneg fun k _ ↦ div_nonneg
            (mul_nonneg (Real.Gamma_pos_of_pos (hr k.castSucc)).le
              (Real.Gamma_pos_of_pos ((hab k.castSucc).1.trans (hab k.castSucc).2)).le)
            (mul_nonneg (Real.Gamma_pos_of_pos (by linarith [(hab k.castSucc).2, hr k.castSucc])).le
              (Real.Gamma_pos_of_pos (hab k.castSucc).1).le)
        rw [← ENNReal.ofReal_mul hprod_nn]
        congr 1
        conv_rhs => rw [Fin.prod_univ_castSucc]
      exact h_lhs.trans h_rhs

/-- Strict positivity of `karpSitnikDensity q a b s` on $(0, 1)$ when $0 < a_k < b_k$ for all
$k$. -/
theorem karpSitnikDensity_pos {q : ℕ} {a b : Fin (q + 1) → ℝ}
    (hab : ∀ k : Fin (q + 1), 0 < a k ∧ a k < b k) {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1) :
    0 < karpSitnikDensity q a b s :=
  (karpSitnikDensity_properties q hab).1 s hs

/-- Nonnegativity of `karpSitnikDensity q a b s` on $(0, 1)$ when $0 < a_k < b_k$ for all $k$. -/
theorem karpSitnikDensity_nonneg {q : ℕ} {a b : Fin (q + 1) → ℝ}
    (hab : ∀ k : Fin (q + 1), 0 < a k ∧ a k < b k) {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1) :
    0 ≤ karpSitnikDensity q a b s :=
  (karpSitnikDensity_pos hab hs).le

/-- Mellin moment formula on $(0, 1)$ for `karpSitnikDensity q a b`:
$\int_0^1 s^r \rho_q(\mathbf{a}; \mathbf{b}; s)\,\mathrm{d}s =
\prod_{k=0}^q \frac{\Gamma(a_k + r)\Gamma(b_k)}{\Gamma(b_k + r)\Gamma(a_k)}$
whenever $0 < a_k < b_k$ and $a_k + r > 0$ for all $k$. -/
theorem integral_rpow_mul_karpSitnikDensity {q : ℕ} {a b : Fin (q + 1) → ℝ}
    (hab : ∀ k : Fin (q + 1), 0 < a k ∧ a k < b k) {r : ℝ}
    (hr : ∀ k : Fin (q + 1), 0 < a k + r) :
    ∫ s in Set.Ioo (0 : ℝ) 1, s ^ r * karpSitnikDensity q a b s =
      ∏ k : Fin (q + 1),
        (Real.Gamma (a k + r) * Real.Gamma (b k)) / (Real.Gamma (b k + r) * Real.Gamma (a k)) := by
  have hl := (karpSitnikDensity_properties q hab).2.2 r hr
  have hnn : 0 ≤ᵐ[volume.restrict (Set.Ioo (0 : ℝ) 1)]
      fun s : ℝ ↦ s ^ r * karpSitnikDensity q a b s := by
    refine ae_restrict_of_forall_mem measurableSet_Ioo fun s hs ↦ ?_
    exact mul_nonneg (Real.rpow_nonneg hs.1.le _) (karpSitnikDensity_nonneg hab hs)
  have hint : IntegrableOn (fun s : ℝ ↦ s ^ r * karpSitnikDensity q a b s)
      (Set.Ioo (0 : ℝ) 1) := by
    refine integrableOn_of_ofReal_lintegral_ne_top
      ((measurable_id.pow_const r).mul (measurable_karpSitnikDensity q a b)).aestronglyMeasurable
      hnn ?_
    rw [hl]
    exact ENNReal.ofReal_ne_top
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnn] at hl
  have hprod_nn : 0 ≤ ∏ k : Fin (q + 1),
      (Real.Gamma (a k + r) * Real.Gamma (b k)) / (Real.Gamma (b k + r) * Real.Gamma (a k)) := by
    refine Finset.prod_nonneg fun k _ ↦ div_nonneg
      (mul_nonneg (Real.Gamma_pos_of_pos (hr k)).le
        (Real.Gamma_pos_of_pos ((hab k).1.trans (hab k).2)).le)
      (mul_nonneg (Real.Gamma_pos_of_pos (by linarith [(hab k).2, hr k])).le
        (Real.Gamma_pos_of_pos (hab k).1).le)
  exact (ENNReal.ofReal_eq_ofReal_iff
    (setIntegral_nonneg measurableSet_Ioo fun s hs ↦
      mul_nonneg (Real.rpow_nonneg hs.1.le _) (karpSitnikDensity_nonneg hab hs))
    hprod_nn).mp hl

/-- Total mass $1$ on $(0, 1)$ for `karpSitnikDensity q a b`. -/
theorem integral_karpSitnikDensity {q : ℕ} {a b : Fin (q + 1) → ℝ}
    (hab : ∀ k : Fin (q + 1), 0 < a k ∧ a k < b k) :
    ∫ s in Set.Ioo (0 : ℝ) 1, karpSitnikDensity q a b s = 1 := by
  have h0 := integral_rpow_mul_karpSitnikDensity hab (r := 0) (fun k ↦ by
    rw [add_zero]; exact (hab k).1)
  simp only [Real.rpow_zero, one_mul, add_zero] at h0
  rw [h0]
  refine Finset.prod_eq_one fun k _ ↦ ?_
  have hΓak : Real.Gamma (a k) ≠ 0 := (Real.Gamma_pos_of_pos (hab k).1).ne'
  have hΓbk : Real.Gamma (b k) ≠ 0 := (Real.Gamma_pos_of_pos ((hab k).1.trans (hab k).2)).ne'
  field_simp [hΓak, hΓbk]

/-- Simultaneous parameter-shift identity for `karpSitnikDensity` (Karp–Sitnik Lemma 1):
shifting every $(a_k, b_k)$ to $(a_k + \delta, b_k + \delta)$ multiplies the density on $(0, 1)$ by
$C_\delta\, s^\delta$. -/
theorem karpSitnikDensity_shift :
    ∀ (q : ℕ) {a b : Fin (q + 1) → ℝ},
      (∀ k : Fin (q + 1), 0 < a k ∧ a k < b k) →
      ∀ (δ : ℝ) {s : ℝ}, s ∈ Set.Ioo (0 : ℝ) 1 →
        karpSitnikDensity q (fun k ↦ a k + δ) (fun k ↦ b k + δ) s =
          (∏ k : Fin (q + 1),
            (Real.Gamma (b k + δ) * Real.Gamma (a k)) /
              (Real.Gamma (a k + δ) * Real.Gamma (b k))) *
            s ^ δ * karpSitnikDensity q a b s
  | 0, a, b, hab, δ, s, hs => by
    rw [karpSitnikDensity_zero, karpSitnikDensity_zero, Fin.prod_univ_one]
    exact betaUnitDensity_shift (a 0) (b 0) δ s (hab 0).1 (hab 0).2 hs.1
  | q + 1, a, b, hab, δ, s, hs => by
    rw [karpSitnikDensity_succ, karpSitnikDensity_succ, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
    have hu_Ioo : u ∈ Set.Ioo (0 : ℝ) 1 := ⟨hs.1.trans hu.1, hu.2⟩
    have hsu_pos : 0 < s / u := div_pos hs.1 hu_Ioo.1
    have ih := karpSitnikDensity_shift q (fun k ↦ hab k.castSucc) δ hu_Ioo
    have hlast := betaUnitDensity_shift (a (Fin.last (q + 1))) (b (Fin.last (q + 1))) δ (s / u)
      (hab (Fin.last (q + 1))).1 (hab (Fin.last (q + 1))).2 hsu_pos
    have hinit_a : Fin.init (fun k : Fin (q + 2) ↦ a k + δ) = fun k ↦ a k.castSucc + δ := rfl
    have hinit_b : Fin.init (fun k : Fin (q + 2) ↦ b k + δ) = fun k ↦ b k.castSucc + δ := rfl
    rw [hinit_a, hinit_b, ih, hlast,
      show (fun k ↦ a k.castSucc) = Fin.init a from rfl,
      show (fun k ↦ b k.castSucc) = Fin.init b from rfl]
    conv_rhs => rw [Fin.prod_univ_castSucc]
    have hpow : u ^ δ * (s / u) ^ δ = s ^ δ := by
      rw [Real.div_rpow hs.1.le hu_Ioo.1.le,
        mul_div_cancel₀ _ (Real.rpow_pos_of_pos hu_Ioo.1 δ).ne']
    rw [← hpow]; ring

end BetaAndKarpSitnikDensity

/-! ### 2. Karp–Sitnik Generalised Stieltjes Transform and ${}_{q+2}F_{q+1}$ Representation -/

section KarpSitnikStieltjes

private theorem one_add_mul_pos_of_Ioo {s x : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1) (hx : -1 < x) :
    0 < 1 + s * x := by
  nlinarith [hs.1, hs.2]

private theorem rpow_one_add_mul_le_of_Icc {c d : ℝ} (hc : -1 < c) (γ : ℝ) :
    ∃ M : ℝ, 0 < M ∧ ∀ r ∈ Set.Icc c d, ∀ s ∈ Set.Ioo (0 : ℝ) 1, (1 + s * r) ^ γ ≤ M := by
  let lo : ℝ := min 1 (1 + c)
  let hi : ℝ := 1 + max 0 d
  have hlo : 0 < lo := lt_min zero_lt_one (by linarith)
  have hhi : 0 < hi := by have : 0 ≤ max 0 d := le_max_left _ _; linarith
  refine ⟨max (lo ^ γ) (hi ^ γ),
    lt_of_lt_of_le (Real.rpow_pos_of_pos hlo γ) (le_max_left _ _), fun r hr s hs ↦ ?_⟩
  have hpos : 0 < 1 + s * r := one_add_mul_pos_of_Ioo hs (hc.trans_le hr.1)
  have h_lo : lo ≤ 1 + s * r := by
    by_cases hr0 : 0 ≤ r
    · exact (min_le_left _ _).trans (by nlinarith [hs.1])
    · push Not at hr0
      exact (min_le_right _ _).trans (by nlinarith [hs.2, hr.1])
  have h_hi : 1 + s * r ≤ hi := by
    have hrd : r ≤ max 0 d := hr.2.trans (le_max_right _ _)
    have h0d : 0 ≤ max 0 d := le_max_left _ _
    dsimp only [hi]
    nlinarith [hs.1, hs.2]
  rcases le_or_gt 0 γ with hγ | hγ
  · exact (Real.rpow_le_rpow hpos.le h_hi hγ).trans (le_max_right _ _)
  · exact (Real.rpow_le_rpow_of_nonpos hlo h_lo hγ.le).trans (le_max_left _ _)

private theorem integrableOn_karpSitnikDensity {q : ℕ} {a b : Fin (q + 1) → ℝ}
    (hab : ∀ k : Fin (q + 1), 0 < a k ∧ a k < b k) :
    IntegrableOn (karpSitnikDensity q a b) (Set.Ioo (0 : ℝ) 1) := by
  have hl0 := (karpSitnikDensity_properties q hab).2.2 0 (fun k ↦ by
    rw [add_zero]; exact (hab k).1)
  have hcongr :
      (fun s : ℝ ↦ ENNReal.ofReal (s ^ (0 : ℝ) * karpSitnikDensity q a b s)) =ᵐ[
        volume.restrict (Set.Ioo 0 1)]
      fun s : ℝ ↦ ENNReal.ofReal (karpSitnikDensity q a b s) :=
    ae_restrict_of_forall_mem measurableSet_Ioo fun s _ ↦ by simp [Real.rpow_zero]
  rw [lintegral_congr_ae hcongr] at hl0
  refine integrableOn_of_ofReal_lintegral_ne_top
    (measurable_karpSitnikDensity q a b).aestronglyMeasurable
    (ae_restrict_of_forall_mem measurableSet_Ioo fun s hs ↦ (karpSitnikDensity_pos hab hs).le) ?_
  rw [hl0]
  exact ENNReal.ofReal_ne_top

private theorem integrableOn_rpow_one_add_mul_karpSitnikDensity {q : ℕ} {a b : Fin (q + 1) → ℝ}
    (hab : ∀ k : Fin (q + 1), 0 < a k ∧ a k < b k) (γ : ℝ) {x : ℝ} (hx : -1 < x) :
    IntegrableOn (fun s : ℝ ↦ (1 + s * x) ^ γ * karpSitnikDensity q a b s)
      (Set.Ioo (0 : ℝ) 1) := by
  obtain ⟨M, _, hM⟩ := rpow_one_add_mul_le_of_Icc hx (d := x) γ
  refine ((integrableOn_karpSitnikDensity hab).const_mul M).mono'
    ((((measurable_const.add (measurable_id.mul measurable_const)).pow_const γ).mul
      (measurable_karpSitnikDensity q a b)).aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
  have hnn : 0 ≤ (1 + s * x) ^ γ * karpSitnikDensity q a b s :=
    mul_nonneg (Real.rpow_pos_of_pos (one_add_mul_pos_of_Ioo hs hx) γ).le
      (karpSitnikDensity_nonneg hab hs)
  rw [Real.norm_of_nonneg hnn]
  exact mul_le_mul_of_nonneg_right (hM x ⟨le_rfl, le_rfl⟩ s hs) (karpSitnikDensity_nonneg hab hs)

/-- The Karp–Sitnik generalized Stieltjes transform on $(-1, \infty)$:
$\int_0^1 (1 + s x)^{-\sigma}\,\rho_q(\mathbf{a}; \mathbf{b}; s)\,\mathrm{d}s$. -/
@[nolint defsWithUnderscore]
noncomputable def karpSitnikStieltjes (q : ℕ) (σ : ℝ) (a b : Fin (q + 1) → ℝ) (x : ℝ) : ℝ :=
  ∫ s in Set.Ioo (0 : ℝ) 1, (1 + s * x) ^ (-σ) * karpSitnikDensity q a b s

/-- Unfolding identity for `karpSitnikStieltjes`. -/
theorem karpSitnikStieltjes_def (q : ℕ) (σ : ℝ) (a b : Fin (q + 1) → ℝ) (x : ℝ) :
    karpSitnikStieltjes q σ a b x =
      ∫ s in Set.Ioo (0 : ℝ) 1, (1 + s * x) ^ (-σ) * karpSitnikDensity q a b s := by
  unfold karpSitnikStieltjes; rfl

/-- Application-level simp lemma for `karpSitnikStieltjes`. -/
@[simp, grind =]
theorem karpSitnikStieltjes_apply (q : ℕ) (σ : ℝ) (a b : Fin (q + 1) → ℝ) (x : ℝ) :
    karpSitnikStieltjes q σ a b x =
      ∫ s in Set.Ioo (0 : ℝ) 1, (1 + s * x) ^ (-σ) * karpSitnikDensity q a b s :=
  karpSitnikStieltjes_def q σ a b x

/-- Strict positivity of `karpSitnikStieltjes q σ a b x` for all $x > -1$ and
$\sigma \in \mathbb{R}$ when $0 < a_k < b_k$ for all $k$. -/
theorem karpSitnikStieltjes_pos {q : ℕ} (σ : ℝ) {a b : Fin (q + 1) → ℝ}
    (hab : ∀ k : Fin (q + 1), 0 < a k ∧ a k < b k) {x : ℝ} (hx : -1 < x) :
    0 < karpSitnikStieltjes q σ a b x := by
  rw [karpSitnikStieltjes_apply, setIntegral_pos_iff_support_of_nonneg_ae
    (ae_restrict_of_forall_mem measurableSet_Ioo fun s hs ↦
      mul_nonneg (Real.rpow_pos_of_pos (one_add_mul_pos_of_Ioo hs hx) (-σ)).le
        (karpSitnikDensity_nonneg hab hs))
    (integrableOn_rpow_one_add_mul_karpSitnikDensity hab (-σ) hx)]
  have hsub : Set.Ioo (0 : ℝ) 1 ⊆
      Function.support
        (fun s : ℝ ↦ (1 + s * x) ^ (-σ) * karpSitnikDensity q a b s) ∩ Set.Ioo (0 : ℝ) 1 :=
    fun s hs ↦ ⟨(mul_pos (Real.rpow_pos_of_pos (one_add_mul_pos_of_Ioo hs hx) (-σ))
      (karpSitnikDensity_pos hab hs)).ne', hs⟩
  exact (by simp : 0 < volume (Set.Ioo (0 : ℝ) 1)).trans_le (measure_mono hsub)

private theorem ascPochhammer_eval_real_eq_gamma_div {u : ℝ} (hu : 0 < u) (m : ℕ) :
    (_root_.ascPochhammer ℝ m).eval u = Real.Gamma (u + m) / Real.Gamma u := by
  induction m with
  | zero => simp [(Real.Gamma_pos_of_pos hu).ne']
  | succ m ih =>
    rw [_root_.ascPochhammer_succ_eval, ih, Nat.cast_add, Nat.cast_one, ← add_assoc,
      Real.Gamma_add_one (by positivity), mul_div_assoc, mul_comm (u + m)]

private theorem multichoose_eq_ascPochhammer_div_factorial (σ : ℝ) (m : ℕ) :
    Ring.multichoose σ m = (_root_.ascPochhammer ℝ m).eval σ / (Nat.factorial m : ℝ) := by
  have h := Ring.factorial_nsmul_multichoose_eq_ascPochhammer σ m
  rw [nsmul_eq_mul, Polynomial.ascPochhammer_smeval_eq_eval] at h
  exact (eq_div_iff (Nat.cast_ne_zero.mpr m.factorial_ne_zero)).mpr (by rw [mul_comm]; exact h)

private theorem abs_ascPochhammer_eval_le (σ : ℝ) (m : ℕ) :
    |(_root_.ascPochhammer ℝ m).eval σ| ≤
      Real.Gamma (max |σ| 1 + m) / Real.Gamma (max |σ| 1) := by
  have hmax : (0 : ℝ) < max |σ| 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  rw [← ascPochhammer_eval_real_eq_gamma_div hmax m]
  induction m with
  | zero => simp
  | succ m ih =>
    rw [_root_.ascPochhammer_succ_eval, _root_.ascPochhammer_succ_eval, abs_mul]
    have hnn : 0 ≤ (_root_.ascPochhammer ℝ m).eval (max |σ| 1) := by
      rw [ascPochhammer_eval_real_eq_gamma_div hmax m]
      exact div_nonneg (Real.Gamma_pos_of_pos (by positivity)).le (Real.Gamma_pos_of_pos hmax).le
    have hm : |(m : ℝ)| = (m : ℝ) := abs_of_nonneg (Nat.cast_nonneg m)
    have hterm : |σ + (m : ℝ)| ≤ max |σ| 1 + (m : ℝ) :=
      (abs_add_le σ (m : ℝ)).trans (by rw [hm]; linarith [le_max_left |σ| (1 : ℝ)])
    exact mul_le_mul ih hterm (abs_nonneg _) hnn

/-- Generalized hypergeometric series representation of `karpSitnikStieltjes` on $(-1, 1)$:
for all real $\sigma$, $0 < a_k < b_k$, and $|x| < 1$,
$\int_0^1 (1 + s x)^{-\sigma}\,\rho_q(\mathbf{a}; \mathbf{b}; s)\,\mathrm{d}s =
{}_{q+2}F_{q+1}(\sigma, \mathbf{a}; \mathbf{b}; -x)$. -/
theorem karpSitnikStieltjes_eq_generalized {q : ℕ} (σ : ℝ)
    {a b : Fin (q + 1) → ℝ} (hab : ∀ k : Fin (q + 1), 0 < a k ∧ a k < b k)
    {x : ℝ} (hx : |x| < 1) :
    karpSitnikStieltjes q σ a b x = Hypergeometric.generalized (Fin.cons σ a) b (-x) := by
  let coeff : ℕ → ℝ := fun m ↦ Ring.multichoose σ m * (-x) ^ m
  let term : ℕ → ℝ → ℝ := fun m s ↦ coeff m * (s ^ (m : ℝ) * karpSitnikDensity q a b s)
  have h_ptwise : ∀ s ∈ Set.Ioo (0 : ℝ) 1,
      HasSum (fun m ↦ term m s) ((1 + s * x) ^ (-σ) * karpSitnikDensity q a b s) := fun s hs ↦ by
    have habs : |-s * x| < 1 := by
      rw [abs_mul, abs_neg, abs_of_pos hs.1]; nlinarith [hs.1, hs.2, abs_nonneg x]
    have hnb := (TauCeti.hasSum_multichoose_mul_geometric_of_abs_lt_one (r := σ) habs).mul_right
      (karpSitnikDensity q a b s)
    rw [show 1 - (-s * x) = 1 + s * x by ring, one_div,
      ← Real.rpow_neg (one_add_mul_pos_of_Ioo hs (abs_lt.mp hx).1).le] at hnb
    refine hnb.congr_fun fun m ↦ ?_; dsimp only [term, coeff]
    rw [Real.rpow_natCast, show (-s * x) ^ m = s ^ m * (-x) ^ m by
      rw [show -s * x = s * (-x) by ring, mul_pow]]; ring
  have hf_meas : ∀ m : ℕ, AEStronglyMeasurable (term m) (volume.restrict (Set.Ioo 0 1)) := fun m ↦
    (measurable_const.mul ((measurable_id.pow_const (m : ℝ)).mul
      (measurable_karpSitnikDensity q a b))).aestronglyMeasurable
  have h_sum_ne_top : (∑' m : ℕ, ∫⁻ s in Set.Ioo (0 : ℝ) 1, ‖term m s‖ₑ) ≠ ⊤ := by
    let σ₀ : ℝ := max |σ| 1
    have hσ₀ : 0 < σ₀ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    let maj : ℕ → ℝ := fun m ↦
      (Real.Gamma (σ₀ + m) / (Real.Gamma σ₀ * (Nat.factorial m : ℝ))) * |x| ^ m
    have hmaj_nn : ∀ m : ℕ, 0 ≤ maj m := fun m ↦ by dsimp only [maj]; positivity
    have hmaj_sum : Summable maj :=
      (Real.hasSum_negBinom_of_abs_lt_one hσ₀ (show |(|x|)| < 1 by simpa)).summable
    have h_int_rho : ∫⁻ s in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (karpSitnikDensity q a b s) = 1 := by
      rw [← ofReal_integral_eq_lintegral_ofReal (integrableOn_karpSitnikDensity hab)
        (ae_restrict_of_forall_mem measurableSet_Ioo fun s hs ↦ karpSitnikDensity_nonneg hab hs),
        integral_karpSitnikDensity hab, ENNReal.ofReal_one]
    have h_le_maj : ∀ m : ℕ, ∫⁻ s in Set.Ioo (0 : ℝ) 1, ‖term m s‖ₑ ≤ ENNReal.ofReal (maj m) := by
      intro m
      have hfac : |(Nat.factorial m : ℝ)| = (Nat.factorial m : ℝ) :=
        abs_of_pos (Nat.cast_pos.mpr m.factorial_pos)
      have hcoeff_bd : |coeff m| ≤ maj m := by
        dsimp only [coeff, maj]
        rw [abs_mul, abs_pow, abs_neg, multichoose_eq_ascPochhammer_div_factorial, abs_div, hfac]
        have hdiv : |(_root_.ascPochhammer ℝ m).eval σ| / (Nat.factorial m : ℝ) ≤
            Real.Gamma (σ₀ + m) / (Real.Gamma σ₀ * (Nat.factorial m : ℝ)) := by
          rw [← div_div]
          exact div_le_div_of_nonneg_right (abs_ascPochhammer_eval_le σ m) (Nat.cast_nonneg _)
        exact mul_le_mul_of_nonneg_right hdiv (pow_nonneg (abs_nonneg x) m)
      have h_mono : ∫⁻ s in Set.Ioo (0 : ℝ) 1, ‖term m s‖ₑ ≤
          ∫⁻ s in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (maj m * karpSitnikDensity q a b s) := by
        refine setLIntegral_mono' measurableSet_Ioo fun s hs ↦ ?_
        rw [Real.eNorm_eq_ofReal_abs]; refine ENNReal.ofReal_le_ofReal ?_; dsimp only [term]
        rw [abs_mul, abs_mul (s ^ (m : ℝ)), abs_of_nonneg (Real.rpow_nonneg hs.1.le _),
          abs_of_nonneg (karpSitnikDensity_nonneg hab hs)]
        exact mul_le_mul hcoeff_bd (mul_le_of_le_one_left (karpSitnikDensity_nonneg hab hs)
          (Real.rpow_le_one hs.1.le hs.2.le (Nat.cast_nonneg m)))
          (mul_nonneg (Real.rpow_nonneg hs.1.le _) (karpSitnikDensity_nonneg hab hs)) (hmaj_nn m)
      refine h_mono.trans_eq ?_
      simp_rw [ENNReal.ofReal_mul (hmaj_nn m)]
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, h_int_rho, mul_one]
    refine ne_top_of_le_ne_top ?_
      (Summable.tsum_le_tsum h_le_maj CompleteLattice.summable CompleteLattice.summable)
    rw [← ENNReal.ofReal_tsum_of_nonneg hmaj_nn hmaj_sum]; exact ENNReal.ofReal_ne_top
  rw [karpSitnikStieltjes_apply,
    setIntegral_congr_fun measurableSet_Ioo (fun s hs ↦ (h_ptwise s hs).tsum_eq.symm),
    MeasureTheory.integral_tsum hf_meas h_sum_ne_top, Hypergeometric.generalized_def]
  refine tsum_congr fun m ↦ ?_; dsimp only [term, coeff]
  rw [integral_const_mul, integral_rpow_mul_karpSitnikDensity hab (r := (m : ℝ))
      (fun k ↦ add_pos_of_pos_of_nonneg (hab k).1 (Nat.cast_nonneg m)),
    Hypergeometric.generalizedCoeff_def]
  conv_rhs => rw [Fin.prod_univ_succ]; simp only [Fin.cons_zero, Fin.cons_succ]
  rw [multichoose_eq_ascPochhammer_div_factorial σ m]
  simp_rw [ascPochhammer_eval_real_eq_gamma_div (hab _).1 m,
    ascPochhammer_eval_real_eq_gamma_div ((hab _).1.trans (hab _).2) m]
  have hm_ne : (Nat.factorial m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
  have hprod_Γb : (∏ k : Fin (q + 1), Real.Gamma (b k)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun k _ ↦ (Real.Gamma_pos_of_pos ((hab k).1.trans (hab k).2)).ne'
  have hprod_Γbm : (∏ k : Fin (q + 1), Real.Gamma (b k + m)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun k _ ↦
      (Real.Gamma_pos_of_pos (by linarith [(hab k).1, (hab k).2, Nat.cast_nonneg (α := ℝ) m])).ne'
  have hprod_Γa : (∏ k : Fin (q + 1), Real.Gamma (a k)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun k _ ↦ (Real.Gamma_pos_of_pos (hab k).1).ne'
  have hprod_split1 :
      (∏ k : Fin (q + 1), (Real.Gamma (a k + m) * Real.Gamma (b k)) /
        (Real.Gamma (b k + m) * Real.Gamma (a k))) =
      ((∏ k : Fin (q + 1), Real.Gamma (a k + m)) * ∏ k : Fin (q + 1), Real.Gamma (b k)) /
        ((∏ k : Fin (q + 1), Real.Gamma (b k + m)) * ∏ k : Fin (q + 1), Real.Gamma (a k)) := by
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib, Finset.prod_div_distrib]
  rw [hprod_split1, Finset.prod_div_distrib, Finset.prod_div_distrib]
  field_simp [hm_ne, hprod_Γa, hprod_Γb, hprod_Γbm]

end KarpSitnikStieltjes

/-! ### 3. Karp–Sitnik Ratio Monotonicity (Theorem 1) and Log-Convexity in $x > -1$ -/

section KarpSitnikSignRuleAndConvexity

private theorem hasDerivAt_one_add_mul (s r : ℝ) :
    HasDerivAt (fun u : ℝ ↦ 1 + s * u) s r := by
  convert (hasDerivAt_const r (1 : ℝ)).add ((hasDerivAt_id' r).const_mul s) using 1
  ring

private theorem hasDerivAt_rpow_one_add_mul {s r : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1) (hr : -1 < r)
    (γ : ℝ) :
    HasDerivAt (fun u : ℝ ↦ (1 + s * u) ^ γ) (γ * s * (1 + s * r) ^ (γ - 1)) r := by
  convert (hasDerivAt_one_add_mul s r).rpow_const
    (Or.inl (one_add_mul_pos_of_Ioo hs hr).ne') using 1
  ring

private theorem contDiffOn_rpow_one_add_mul {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1) (γ : ℝ) :
    ContDiffOn ℝ 1 (fun u : ℝ ↦ (1 + s * u) ^ γ) (Set.Ioi (-1 : ℝ)) := fun _ hu ↦
  (((contDiffAt_const (n := 1)).add ((contDiffAt_const (n := 1)).mul (contDiffAt_id (n := 1)))).rpow
    (contDiffAt_const (n := 1)) (one_add_mul_pos_of_Ioo hs hu).ne').contDiffWithinAt

private theorem hasParamRegularity_karpSitnik {q : ℕ} (σ : ℝ) {a b : Fin (q + 1) → ℝ}
    (hab : ∀ k : Fin (q + 1), 0 < a k ∧ a k < b k) :
    HasParamRegularity volume (Set.Ioo (0 : ℝ) 1) (Set.Ioi (-1 : ℝ))
      (fun r s ↦ (1 + s * r) ^ (-σ) * karpSitnikDensity q a b s) where
  pos r hr s hs :=
    mul_pos (Real.rpow_pos_of_pos (one_add_mul_pos_of_Ioo hs hr) (-σ))
      (karpSitnikDensity_pos hab hs)
  contDiffOn_log s hs :=
    ((contDiffOn_rpow_one_add_mul hs (-σ)).mul contDiffOn_const).log
      (fun r hr ↦ (mul_pos (Real.rpow_pos_of_pos (one_add_mul_pos_of_Ioo hs hr) (-σ))
        (karpSitnikDensity_pos hab hs)).ne')
  integrableOn r hr := integrableOn_rpow_one_add_mul_karpSitnikDensity hab (-σ) hr
  exists_majorant c d hcd hsub := by
    have hc : -1 < c := hsub (Set.left_mem_Icc.mpr hcd)
    obtain ⟨M, _, hM⟩ := rpow_one_add_mul_le_of_Icc hc (d := d) (-σ - 1)
    refine ⟨(|σ| * M) • karpSitnikDensity q a b,
      (integrableOn_karpSitnikDensity hab).const_mul (|σ| * M), ?_⟩
    refine ae_restrict_of_forall_mem measurableSet_Ioo fun s hs r hr ↦ ?_
    have hd : HasDerivAt (fun u : ℝ ↦ (1 + s * u) ^ (-σ) * karpSitnikDensity q a b s)
        ((-σ * s) * (1 + s * r) ^ (-σ - 1) * karpSitnikDensity q a b s) r := by
      simpa [mul_assoc] using
        (hasDerivAt_rpow_one_add_mul hs (hc.trans_le hr.1) (-σ)).mul_const
          (karpSitnikDensity q a b s)
    rw [hd.deriv]
    simp only [Pi.smul_apply, smul_eq_mul]
    have hpos : 0 < 1 + s * r := one_add_mul_pos_of_Ioo hs (hc.trans_le hr.1)
    simp_rw [abs_mul, abs_neg]
    rw [abs_of_pos hs.1, abs_of_pos (Real.rpow_pos_of_pos hpos (-σ - 1)),
      abs_of_pos (karpSitnikDensity_pos hab hs)]
    have h2 : |σ| * s * (1 + s * r) ^ (-σ - 1) ≤ |σ| * M :=
      mul_le_mul (mul_le_of_le_one_right (abs_nonneg σ) hs.2.le) (hM r hr s hs)
        (Real.rpow_pos_of_pos hpos (-σ - 1)).le (abs_nonneg σ)
    exact mul_le_mul_of_nonneg_right h2 (karpSitnikDensity_nonneg hab hs)

private theorem oneParamKernel_karpSitnik_eq {q : ℕ} (σ : ℝ) {a b : Fin (q + 1) → ℝ}
    (hab : ∀ k : Fin (q + 1), 0 < a k ∧ a k < b k) {x : ℝ} (hx : -1 < x)
    {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1) :
    oneParamKernel (fun r t ↦ (1 + t * r) ^ (-σ) * karpSitnikDensity q a b t) x s =
      -σ * s / (1 + s * x) := by
  have hd : HasDerivAt (fun u : ℝ ↦ (1 + s * u) ^ (-σ) * karpSitnikDensity q a b s)
      ((-σ * s) * (1 + s * x) ^ (-σ - 1) * karpSitnikDensity q a b s) x := by
    simpa [mul_assoc] using
      (hasDerivAt_rpow_one_add_mul hs hx (-σ)).mul_const (karpSitnikDensity q a b s)
  have hpos : 0 < 1 + s * x := one_add_mul_pos_of_Ioo hs hx
  have hw_pos : 0 < (1 + s * x) ^ (-σ) * karpSitnikDensity q a b s :=
    mul_pos (Real.rpow_pos_of_pos hpos (-σ)) (karpSitnikDensity_pos hab hs)
  rw [oneParamKernel_def, deriv.log hd.differentiableAt hw_pos.ne', hd.deriv]
  have hrpow : (1 + s * x) ^ (-σ - 1) = (1 + s * x) ^ (-σ) * (1 + s * x)⁻¹ := by
    rw [sub_eq_add_neg, Real.rpow_add hpos, Real.rpow_neg_one]
  rw [hrpow]
  field_simp [hpos.ne', (Real.rpow_pos_of_pos hpos (-σ)).ne', (karpSitnikDensity_pos hab hs).ne']

private theorem deriv_oneParamKernel_karpSitnik_eq {q : ℕ} (σ : ℝ) {a b : Fin (q + 1) → ℝ}
    (hab : ∀ k : Fin (q + 1), 0 < a k ∧ a k < b k) {x : ℝ} (hx : -1 < x)
    {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1) :
    deriv
        (fun r ↦ oneParamKernel (fun u t ↦ (1 + t * u) ^ (-σ) * karpSitnikDensity q a b t) r s) x =
      σ * s ^ 2 / (1 + s * x) ^ 2 := by
  have hev :
      (fun r ↦ oneParamKernel (fun u t ↦ (1 + t * u) ^ (-σ) * karpSitnikDensity q a b t) r s)
      =ᶠ[𝓝 x] (fun r ↦ -σ * s / (1 + s * r)) :=
    Filter.eventuallyEq_of_mem (isOpen_Ioi.mem_nhds hx) fun r hr ↦
      oneParamKernel_karpSitnik_eq σ hab hr hs
  rw [hev.deriv_eq]
  have hd : HasDerivAt (fun r : ℝ ↦ -σ * s / (1 + s * r)) (σ * s ^ 2 / (1 + s * x) ^ 2) x := by
    convert (hasDerivAt_const x (-σ * s)).div (hasDerivAt_one_add_mul s x)
      (one_add_mul_pos_of_Ioo hs hx).ne' using 1
    ring
  exact hd.deriv

private theorem hasDerivDomination_kernel_mul_karpSitnik {q : ℕ} (σ : ℝ) {a b : Fin (q + 1) → ℝ}
    (hab : ∀ k : Fin (q + 1), 0 < a k ∧ a k < b k) :
    HasDerivDomination volume (Set.Ioo (0 : ℝ) 1) (Set.Ioi (-1 : ℝ))
      (fun r s ↦
        oneParamKernel (fun u t ↦ (1 + t * u) ^ (-σ) * karpSitnikDensity q a b t) r s *
          ((1 + s * r) ^ (-σ) * karpSitnikDensity q a b s)) := by
  let w : ℝ → ℝ → ℝ := fun r s ↦ (1 + s * r) ^ (-σ) * karpSitnikDensity q a b s
  have hrew : ∀ s ∈ Set.Ioo (0 : ℝ) 1, ∀ r ∈ Set.Ioi (-1 : ℝ),
      oneParamKernel w r s * w r s =
        (-σ * s) * (1 + s * r) ^ (-σ - 1) * karpSitnikDensity q a b s := by
    intro s hs r hr
    rw [oneParamKernel_karpSitnik_eq σ hab hr hs]
    dsimp only [w]
    have hpos : 0 < 1 + s * r := one_add_mul_pos_of_Ioo hs hr
    have hrpow : (1 + s * r) ^ (-σ - 1) = (1 + s * r) ^ (-σ) * (1 + s * r)⁻¹ := by
      rw [sub_eq_add_neg, Real.rpow_add hpos, Real.rpow_neg_one]
    rw [hrpow]
    field_simp [hpos.ne']
  refine
    { contDiffOn := fun s hs ↦
        ((contDiffOn_const.mul (contDiffOn_rpow_one_add_mul hs (-σ - 1))).mul
          contDiffOn_const).congr fun r hr ↦ hrew s hs r hr
      integrableOn := fun r hr ↦ by
        have hm_fn : Measurable fun s : ℝ ↦
            (-σ * s) * ((1 + s * r) ^ (-σ - 1) * karpSitnikDensity q a b s) :=
          (measurable_const.mul measurable_id).mul
            (((measurable_const.add (measurable_id.mul measurable_const)).pow_const (-σ - 1)).mul
              (measurable_karpSitnikDensity q a b))
        refine
          ((integrableOn_rpow_one_add_mul_karpSitnikDensity hab (-σ - 1) hr).const_mul |σ|).mono'
            (hm_fn.aestronglyMeasurable.congr
              (ae_restrict_of_forall_mem measurableSet_Ioo fun s hs ↦ by
                dsimp only; rw [hrew s hs r hr]; ring)) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
        rw [hrew s hs r hr, Real.norm_eq_abs]
        simp_rw [abs_mul, abs_neg]
        have hpos : 0 < 1 + s * r := one_add_mul_pos_of_Ioo hs hr
        rw [abs_of_pos hs.1, abs_of_pos (Real.rpow_pos_of_pos hpos (-σ - 1)),
          abs_of_pos (karpSitnikDensity_pos hab hs)]
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (abs_nonneg σ) hs.2.le)
            (Real.rpow_pos_of_pos hpos (-σ - 1)).le) (karpSitnikDensity_nonneg hab hs)
      exists_majorant := fun c d hcd hsub ↦ ?_ }
  have hc : -1 < c := hsub (Set.left_mem_Icc.mpr hcd)
  obtain ⟨M, _, hM⟩ := rpow_one_add_mul_le_of_Icc hc (d := d) (-σ - 2)
  refine ⟨(|σ * (σ + 1)| * M) • karpSitnikDensity q a b,
    (integrableOn_karpSitnikDensity hab).const_mul (|σ * (σ + 1)| * M), ?_⟩
  refine ae_restrict_of_forall_mem measurableSet_Ioo fun s hs r hr ↦ ?_
  have hev : (fun u ↦ oneParamKernel w u s * w u s) =ᶠ[𝓝 r]
      fun u ↦ (-σ * s) * (1 + s * u) ^ (-σ - 1) * karpSitnikDensity q a b s :=
    Filter.eventuallyEq_of_mem (isOpen_Ioi.mem_nhds (hc.trans_le hr.1)) fun u hu ↦ hrew s hs u hu
  have hd : HasDerivAt (fun u ↦ (-σ * s) * (1 + s * u) ^ (-σ - 1) * karpSitnikDensity q a b s)
      ((σ * (σ + 1) * s ^ 2) * (1 + s * r) ^ (-σ - 2) * karpSitnikDensity q a b s) r := by
    have hd1 := ((hasDerivAt_rpow_one_add_mul hs (hc.trans_le hr.1) (-σ - 1)).const_mul
      (-σ * s)).mul_const (karpSitnikDensity q a b s)
    convert hd1 using 1
    ring_nf
  rw [hev.deriv_eq, hd.deriv]
  simp only [Pi.smul_apply, smul_eq_mul]
  have hpos : 0 < 1 + s * r := one_add_mul_pos_of_Ioo hs (hc.trans_le hr.1)
  simp_rw [abs_mul, abs_pow]
  rw [abs_of_pos hs.1, abs_of_pos (Real.rpow_pos_of_pos hpos (-σ - 2)),
    abs_of_pos (karpSitnikDensity_pos hab hs)]
  have hs2 : s ^ 2 ≤ 1 := by nlinarith [hs.1, hs.2]
  have h2 : |σ| * |σ + 1| * s ^ 2 * (1 + s * r) ^ (-σ - 2) ≤ |σ| * |σ + 1| * M := by
    rw [← abs_mul]
    exact mul_le_mul (mul_le_of_le_one_right (abs_nonneg _) hs2) (hM r hr s hs)
      (Real.rpow_pos_of_pos hpos (-σ - 2)).le (abs_nonneg _)
  exact mul_le_mul_of_nonneg_right h2 (karpSitnikDensity_nonneg hab hs)

private theorem monotonicitySignOn_neg_mul_div_one_add {σ : ℝ} (hσ : σ ≠ 0)
    {x : ℝ} (hx : -1 < x) :
    (MonotoneOn (fun s : ℝ ↦ -σ * s / (1 + s * x)) (Set.Ioo (0 : ℝ) 1) ∨
      AntitoneOn (fun s : ℝ ↦ -σ * s / (1 + s * x)) (Set.Ioo (0 : ℝ) 1)) ∧
      monotonicitySignOn (Set.Ioo (0 : ℝ) 1) (fun s : ℝ ↦ -σ * s / (1 + s * x)) = -sgn σ := by
  have hJ_nontriv : (Set.Ioo (0 : ℝ) 1).Nontrivial :=
    ⟨1 / 4, by norm_num, 3 / 4, by norm_num, by norm_num⟩
  have hdiff : ∀ s₁ ∈ Set.Ioo (0 : ℝ) 1, ∀ s₂ ∈ Set.Ioo (0 : ℝ) 1,
      -σ * s₂ / (1 + s₂ * x) - -σ * s₁ / (1 + s₁ * x) =
        -σ * (s₂ - s₁) / ((1 + s₂ * x) * (1 + s₁ * x)) := by
    intro s₁ hs₁ s₂ hs₂
    have h1 : 1 + s₁ * x ≠ 0 := (one_add_mul_pos_of_Ioo hs₁ hx).ne'
    have h2 : 1 + s₂ * x ≠ 0 := (one_add_mul_pos_of_Ioo hs₂ hx).ne'
    have h1' : 1 + x * s₁ ≠ 0 := by linarith [one_add_mul_pos_of_Ioo hs₁ hx]
    have h2' : 1 + x * s₂ ≠ 0 := by linarith [one_add_mul_pos_of_Ioo hs₂ hx]
    field_simp [h1, h2, h1', h2']
    ring
  rcases lt_or_gt_of_ne hσ with hσ_neg | hσ_pos
  · have hmono : StrictMonoOn (fun s : ℝ ↦ -σ * s / (1 + s * x)) (Set.Ioo (0 : ℝ) 1) := by
      intro s₁ hs₁ s₂ hs₂ hlt
      rw [← sub_pos, hdiff s₁ hs₁ s₂ hs₂]
      exact div_pos (mul_pos (neg_pos.mpr hσ_neg) (sub_pos.mpr hlt))
        (mul_pos (one_add_mul_pos_of_Ioo hs₂ hx) (one_add_mul_pos_of_Ioo hs₁ hx))
    rw [sgn_of_neg hσ_neg, neg_neg]
    exact ⟨Or.inl hmono.monotoneOn, monotonicitySignOn_of_strictMonoOn hJ_nontriv hmono⟩
  · have hanti : StrictAntiOn (fun s : ℝ ↦ -σ * s / (1 + s * x)) (Set.Ioo (0 : ℝ) 1) := by
      intro s₁ hs₁ s₂ hs₂ hlt
      rw [← sub_neg, hdiff s₁ hs₁ s₂ hs₂]
      exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (neg_lt_zero.mpr hσ_pos) (sub_pos.mpr hlt))
        (mul_pos (one_add_mul_pos_of_Ioo hs₂ hx) (one_add_mul_pos_of_Ioo hs₁ hx))
    rw [sgn_of_pos hσ_pos]
    exact ⟨Or.inr hanti.antitoneOn, monotonicitySignOn_of_strictAntiOn hJ_nontriv hanti⟩

/-- Two-parameter Karp–Sitnik Stieltjes weight $w_{x, \delta}(s) =
(1 + s x)^{-\sigma}\,\rho_q(\mathbf{a} + \delta; \mathbf{b} + \delta; s)$ on $(0, 1)$. -/
@[nolint defsWithUnderscore]
noncomputable def karpSitnikWeight (q : ℕ) (σ : ℝ) (a b : Fin (q + 1) → ℝ) (x δ s : ℝ) : ℝ :=
  (1 + s * x) ^ (-σ) * karpSitnikDensity q (fun k ↦ a k + δ) (fun k ↦ b k + δ) s

/-- Unfolding identity for `karpSitnikWeight`. -/
theorem karpSitnikWeight_def (q : ℕ) (σ : ℝ) (a b : Fin (q + 1) → ℝ) (x δ s : ℝ) :
    karpSitnikWeight q σ a b x δ s =
      (1 + s * x) ^ (-σ) * karpSitnikDensity q (fun k ↦ a k + δ) (fun k ↦ b k + δ) s := by
  unfold karpSitnikWeight; rfl

/-- Application-level simp lemma for `karpSitnikWeight`. -/
@[simp, grind =]
theorem karpSitnikWeight_apply (q : ℕ) (σ : ℝ) (a b : Fin (q + 1) → ℝ) (x δ s : ℝ) :
    karpSitnikWeight q σ a b x δ s =
      (1 + s * x) ^ (-σ) * karpSitnikDensity q (fun k ↦ a k + δ) (fun k ↦ b k + δ) s :=
  karpSitnikWeight_def q σ a b x δ s

/-- **Karp–Sitnik Quotient Sign Rule (Theorem 1 of Karp–Sitnik 2009 / Subsection 3.2)**:
for $0 < a_k < b_k$, $\delta > 0$, $\sigma \in \mathbb{R}$, and $x > -1$,
$$-\mathrm{sgn}(\sigma)\,\partial_x
\frac{\int_0^1 (1 + s x)^{-\sigma}\,\rho_q(\mathbf{a} + \delta; \mathbf{b} + \delta; s)\,
\mathrm{d}s}
     {\int_0^1 (1 + s x)^{-\sigma}\,\rho_q(\mathbf{a}; \mathbf{b}; s)\,\mathrm{d}s} \ge 0.$$ -/
theorem karpSitnikStieltjes_quotient_sign_rule {q : ℕ} (σ : ℝ)
    {a b : Fin (q + 1) → ℝ} (hab : ∀ k : Fin (q + 1), 0 < a k ∧ a k < b k)
    {δ : ℝ} (hδ : 0 < δ) {x : ℝ} (hx : -1 < x) :
    0 ≤ -sgn σ * deriv (fun t ↦
      karpSitnikStieltjes q σ (fun k ↦ a k + δ) (fun k ↦ b k + δ) t /
        karpSitnikStieltjes q σ a b t) x := by
  by_cases hσ : σ = 0
  · rw [hσ]; simp
  have hab_δ : ∀ k : Fin (q + 1), 0 < a k + δ ∧ a k + δ < b k + δ := fun k ↦
    ⟨by linarith [(hab k).1], by linarith [(hab k).2]⟩
  have hab_0 : ∀ k : Fin (q + 1), 0 < a k + 0 ∧ a k + 0 < b k + 0 := fun k ↦ by simpa using hab k
  have hk_val : ∀ (δ' : ℝ), (∀ k : Fin (q + 1), 0 < a k + δ' ∧ a k + δ' < b k + δ') →
      ∀ s ∈ Set.Ioo (0 : ℝ) 1,
        lambdaKernel (karpSitnikWeight q σ a b) x δ' s = -σ * s / (1 + s * x) :=
    fun δ' hab' s hs ↦ by rw [lambdaKernel_def]; exact oneParamKernel_karpSitnik_eq σ hab' hx hs
  have hk : ∀ s ∈ Set.Ioo (0 : ℝ) 1,
      lambdaKernel (karpSitnikWeight q σ a b) x δ s =
        lambdaKernel (karpSitnikWeight q σ a b) x 0 s := fun s hs ↦ by
    rw [hk_val δ hab_δ s hs, hk_val 0 hab_0 s hs]
  obtain ⟨hk_mono0, hk_sign0⟩ := monotonicitySignOn_neg_mul_div_one_add hσ hx
  have hk_congr : EqOn (lambdaKernel (karpSitnikWeight q σ a b) x δ)
      (fun s : ℝ ↦ -σ * s / (1 + s * x)) (Set.Ioo (0 : ℝ) 1) :=
    fun s hs ↦ hk_val δ hab_δ s hs
  have hk_mono : MonotoneOn (lambdaKernel (karpSitnikWeight q σ a b) x δ) (Set.Ioo (0 : ℝ) 1) ∨
      AntitoneOn (lambdaKernel (karpSitnikWeight q σ a b) x δ) (Set.Ioo (0 : ℝ) 1) :=
    hk_mono0.imp (fun hm ↦ hm.congr hk_congr.symm) (fun ha ↦ ha.congr hk_congr.symm)
  have hk_sign :
      monotonicitySignOn (Set.Ioo (0 : ℝ) 1) (lambdaKernel (karpSitnikWeight q σ a b) x δ) =
        -sgn σ := by
    rw [← hk_sign0, monotonicitySignOn_def, monotonicitySignOn_def]
    have hmeq : MonotoneOn (lambdaKernel (karpSitnikWeight q σ a b) x δ) (Set.Ioo (0 : ℝ) 1) ↔
        MonotoneOn (fun s : ℝ ↦ -σ * s / (1 + s * x)) (Set.Ioo (0 : ℝ) 1) :=
      ⟨fun h ↦ h.congr hk_congr, fun h ↦ h.congr hk_congr.symm⟩
    have haeq : AntitoneOn (lambdaKernel (karpSitnikWeight q σ a b) x δ) (Set.Ioo (0 : ℝ) 1) ↔
        AntitoneOn (fun s : ℝ ↦ -σ * s / (1 + s * x)) (Set.Ioo (0 : ℝ) 1) :=
      ⟨fun h ↦ h.congr hk_congr, fun h ↦ h.congr hk_congr.symm⟩
    classical
    simp only [hmeq, haeq]
  let Cδ : ℝ := ∏ k : Fin (q + 1),
    (Real.Gamma (b k + δ) * Real.Gamma (a k)) / (Real.Gamma (a k + δ) * Real.Gamma (b k))
  have hCδ_pos : 0 < Cδ := Finset.prod_pos fun k _ ↦ div_pos
    (mul_pos (Real.Gamma_pos_of_pos (by linarith [(hab k).1, (hab k).2]))
      (Real.Gamma_pos_of_pos (hab k).1))
    (mul_pos (Real.Gamma_pos_of_pos (by linarith [(hab k).1]))
      (Real.Gamma_pos_of_pos ((hab k).1.trans (hab k).2)))
  have hl_congr : EqOn (weightRatio (karpSitnikWeight q σ a b) x δ 0)
      (fun s : ℝ ↦ Cδ * s ^ δ) (Set.Ioo (0 : ℝ) 1) := by
    intro s hs
    rw [weightRatio_apply, karpSitnikWeight_apply, karpSitnikWeight_apply,
      karpSitnikDensity_shift q hab δ hs,
      show (fun k : Fin (q + 1) ↦ a k + 0) = a from funext fun _ ↦ add_zero _,
      show (fun k : Fin (q + 1) ↦ b k + 0) = b from funext fun _ ↦ add_zero _]
    dsimp only [Cδ]
    field_simp [(Real.rpow_pos_of_pos (one_add_mul_pos_of_Ioo hs hx) (-σ)).ne',
      (karpSitnikDensity_pos hab hs).ne']
  have hl_smono : StrictMonoOn (weightRatio (karpSitnikWeight q σ a b) x δ 0)
      (Set.Ioo (0 : ℝ) 1) := fun s₁ hs₁ s₂ hs₂ hlt ↦ by
    rw [hl_congr hs₁, hl_congr hs₂]
    exact mul_lt_mul_of_pos_left (Real.rpow_lt_rpow hs₁.1.le hlt hδ) hCδ_pos
  have hl_sign :
      monotonicitySignOn (Set.Ioo (0 : ℝ) 1)
        (weightRatio (karpSitnikWeight q σ a b) x δ 0) = 1 :=
    monotonicitySignOn_of_strictMonoOn
      ⟨1 / 4, by norm_num, 3 / 4, by norm_num, by norm_num⟩ hl_smono
  have hrule := oneKernel_quotient_sign_rule measurableSet_Ioo (by simp) isOpen_Ioi
    (hasParamRegularity_karpSitnik σ hab_δ) (hasParamRegularity_karpSitnik σ hab_0)
    hx hk hk_mono (Or.inl hl_smono.monotoneOn)
  rw [hk_sign, hl_sign, mul_one] at hrule
  have hquot_eq :
      (fun r ↦ weightIntegral volume (Set.Ioo (0 : ℝ) 1) (karpSitnikWeight q σ a b) r δ /
        weightIntegral volume (Set.Ioo (0 : ℝ) 1) (karpSitnikWeight q σ a b) r 0) =
      fun t ↦ karpSitnikStieltjes q σ (fun k ↦ a k + δ) (fun k ↦ b k + δ) t /
        karpSitnikStieltjes q σ a b t := by
    ext t
    simp only [weightIntegral_def, karpSitnikWeight_apply, karpSitnikStieltjes_apply, add_zero]
  rwa [hquot_eq] at hrule

/-- Hypergeometric form of Karp–Sitnik Theorem 1 on $(-1, 1)$ for all real $\sigma$,
$0 < a_k < b_k$, and $\delta > 0$:
$$-\mathrm{sgn}(\sigma)\,\partial_x
  \frac{{}_{q+2}F_{q+1}(\sigma, \mathbf{a} + \delta; \mathbf{b} + \delta; -x)}
       {{}_{q+2}F_{q+1}(\sigma, \mathbf{a}; \mathbf{b}; -x)} \ge 0.$$ -/
theorem generalized_karpSitnik_quotient_sign_rule {q : ℕ} (σ : ℝ)
    {a b : Fin (q + 1) → ℝ} (hab : ∀ k : Fin (q + 1), 0 < a k ∧ a k < b k)
    {δ : ℝ} (hδ : 0 < δ) {x : ℝ} (hx : x ∈ Set.Ioo (-1 : ℝ) 1) :
    0 ≤ -sgn σ * deriv (fun t ↦
      Hypergeometric.generalized (Fin.cons σ (fun k ↦ a k + δ)) (fun k ↦ b k + δ) (-t) /
        Hypergeometric.generalized (Fin.cons σ a) b (-t)) x := by
  have hab_δ : ∀ k : Fin (q + 1), 0 < a k + δ ∧ a k + δ < b k + δ := fun k ↦
    ⟨by linarith [(hab k).1], by linarith [(hab k).2]⟩
  have hev : (fun t ↦
      Hypergeometric.generalized (Fin.cons σ (fun k ↦ a k + δ)) (fun k ↦ b k + δ) (-t) /
        Hypergeometric.generalized (Fin.cons σ a) b (-t)) =ᶠ[𝓝 x]
      fun t ↦
        karpSitnikStieltjes q σ (fun k ↦ a k + δ) (fun k ↦ b k + δ) t /
          karpSitnikStieltjes q σ a b t :=
    Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hx) fun t ht ↦ by
      rw [karpSitnikStieltjes_eq_generalized σ hab_δ (abs_lt.mpr ht),
        karpSitnikStieltjes_eq_generalized σ hab (abs_lt.mpr ht)]
  have hrule := karpSitnikStieltjes_quotient_sign_rule σ hab hδ hx.1
  rwa [hev.deriv_eq]

/-- Nonnegativity of the second log-derivative
$\partial_x^2 \log \int_0^1 (1 + s x)^{-\sigma}\,\rho_q(\mathbf{a}; \mathbf{b}; s)\,\mathrm{d}s$
for $\sigma > 0$ and $x > -1$ (Subsection 3.2 via the variance rule). -/
theorem deriv_deriv_log_karpSitnikStieltjes_nonneg {q : ℕ} {σ : ℝ} (hσ : 0 < σ)
    {a b : Fin (q + 1) → ℝ} (hab : ∀ k : Fin (q + 1), 0 < a k ∧ a k < b k)
    {x : ℝ} (hx : -1 < x) :
    0 ≤ deriv (deriv (fun t ↦ Real.log (karpSitnikStieltjes q σ a b t))) x := by
  let w : ℝ → ℝ → ℝ := fun r s ↦ (1 + s * r) ^ (-σ) * karpSitnikDensity q a b s
  have hid := deriv_deriv_log_oneParamIntegral_eq_variance_add_integral
    measurableSet_Ioo (by simp) isOpen_Ioi
    (hasParamRegularity_karpSitnik σ hab) (hasDerivDomination_kernel_mul_karpSitnik σ hab) hx
  have h_eq : (fun t ↦ Real.log (oneParamIntegral volume (Set.Ioo (0 : ℝ) 1) w t)) =
      fun t ↦ Real.log (karpSitnikStieltjes q σ a b t) := by
    ext t; simp only [oneParamIntegral_def, karpSitnikStieltjes_apply, w]
  rw [h_eq] at hid; rw [hid]
  have hmem : ∀ᵐ s ∂(oneParamLaw volume (Set.Ioo (0 : ℝ) 1) w x), s ∈ Set.Ioo (0 : ℝ) 1 := by
    rw [ae_iff]; exact oneParamLaw_compl_eq_zero measurableSet_Ioo w x
  refine add_nonneg (variance_nonneg _ _) (integral_nonneg_of_ae (hmem.mono fun s hs ↦ ?_))
  dsimp only; rw [deriv_oneParamKernel_karpSitnik_eq σ hab hx hs]
  exact div_nonneg (mul_nonneg hσ.le (sq_nonneg s)) (sq_nonneg _)

/-- Log-convexity of `karpSitnikStieltjes q σ a b` on $(-1, \infty)$ for $\sigma > 0$
(Subsection 3.2). -/
theorem convexOn_log_karpSitnikStieltjes {q : ℕ} {σ : ℝ} (hσ : 0 < σ)
    {a b : Fin (q + 1) → ℝ} (hab : ∀ k : Fin (q + 1), 0 < a k ∧ a k < b k) :
    ConvexOn ℝ (Set.Ioi (-1 : ℝ)) (fun t ↦ Real.log (karpSitnikStieltjes q σ a b t)) := by
  let w : ℝ → ℝ → ℝ := fun r s ↦ (1 + s * r) ^ (-σ) * karpSitnikDensity q a b s
  have hconv := convexOn_log_oneParamIntegral_of_deriv_kernel_nonneg measurableSet_Ioo
    (by simp) isOpen_Ioi (convex_Ioi _) (hasParamRegularity_karpSitnik σ hab)
    (hasDerivDomination_kernel_mul_karpSitnik σ hab) fun r hr s hs ↦ by
      rw [deriv_oneParamKernel_karpSitnik_eq σ hab hr hs]
      exact div_nonneg (mul_nonneg hσ.le (sq_nonneg s)) (sq_nonneg _)
  have h_eq : (fun t ↦ Real.log (oneParamIntegral volume (Set.Ioo (0 : ℝ) 1) w t)) =
      fun t ↦ Real.log (karpSitnikStieltjes q σ a b t) := by
    ext t; simp only [oneParamIntegral_def, karpSitnikStieltjes_apply, w]
  rwa [h_eq] at hconv

end KarpSitnikSignRuleAndConvexity

end Papers.arxiv_2607_02511
