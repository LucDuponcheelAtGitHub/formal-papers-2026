/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benito J. González, Emilio R. Negrín, "A
   new equivalence to the Riemann Hypothesis by means of the Salem integral equation",
   arXiv:2604.15396 (v1), https://arxiv.org/abs/2604.15396. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2604_15396.Equivalence

import PaperLib.Analysis.Fourier.WienerTauberian
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.MeasureTheory.Function.JacobianOneDim

/-!
# Salem's 1953 Equivalence and the Final Consequence

This module formalizes Salem's 1953 theorem (*Sur une proposition équivalente à l'hypothèse de
Riemann*, *C. R. Acad. Sci. Paris* **236** (1953), 1127–1128) and the concluding equivalence
("A consequence", lines 129–143) of Benito J. González and Emilio R. Negrín, *"A new equivalence
to the Riemann Hypothesis by means of the Salem integral equation"* (`arXiv:2604.15396v1`, 2026):

* `Papers.arxiv_2604_15396.salemBoundedCondition_of_riemannHypothesis`: under the Riemann
  Hypothesis, for every $0 < \delta < 1$ with $\delta \ne 1/2$, any bounded measurable function
  $f : (0, \infty) \to \mathbb{C}$ solving $\int_0^\infty \frac{t^{\delta-1}}{e^{xt}+1} f(t)\,
  \mathrm{d}t = 0$ for all $x > 0$ vanishes almost everywhere on $(0, \infty)$ (proved via the
  logarithmic change of variables $t = e^u$ and Wiener's $L^1(\mathbb{R})$ Tauberian theorem).
* `Papers.arxiv_2604_15396.salem_1953_equivalence`: Salem's 1953 theorem — the Riemann
  Hypothesis holds if and only if for every $1/2 < \delta < 1$, `SalemBoundedCondition δ` holds.
* `Papers.arxiv_2604_15396.riemannHypothesis_iff_forall_ne_half_salemBoundedCondition`: the
  Riemann Hypothesis holds if and only if for every $0 < \delta < 1$ with $\delta \ne 1/2$,
  `SalemBoundedCondition δ` holds.
* `Papers.arxiv_2604_15396.forall_ne_half_salemBoundedCondition_iff_salemModeCondition`:
  concluding equivalence of the paper — for $0 < \delta < 1$ with $\delta \ne 1/2$, bounded
  measurable uniqueness for the Salem integral equation holds for all such $\delta$ if and only if
  there are no pure-imaginary power solutions $f(t) = t^{i\gamma}$ ($\gamma \in \mathbb{R}$) for
  all such $\delta$.
-/

public section

open Filter MeasureTheory Set Topology
open scoped ContDiff FourierTransform

namespace Papers.arxiv_2604_15396

private lemma comp_exp_ae_eq_of_ae_eq_Ioi {f f₀ : ℝ → ℂ}
    (hae : f =ᵐ[volume.restrict (Ioi 0)] f₀) :
    (fun u : ℝ ↦ f (Real.exp u)) =ᵐ[volume] fun u : ℝ ↦ f₀ (Real.exp u) := by
  let S : Set ℝ := {t : ℝ | t ∈ Ioi (0 : ℝ) ∧ f t ≠ f₀ t}
  have hS_zero : volume S = 0 := by
    have hsub : {t : ℝ | f t ≠ f₀ t} ∩ Ioi (0 : ℝ) = S := by
      ext t
      simp [S, and_comm]
    rw [← hsub]
    have hae' : (volume.restrict (Ioi (0 : ℝ))) {t : ℝ | ¬f t = f₀ t} = 0 := ae_iff.mp hae
    rwa [Measure.restrict_apply' measurableSet_Ioi] at hae'
  obtain ⟨E, hSE, hE_meas, hE_zero⟩ := exists_measurable_superset_of_null hS_zero
  have hE_ind_ae : E.indicator (1 : ℝ → ℝ) =ᵐ[volume] 0 := by
    rw [Filter.EventuallyEq, ae_iff]
    have hsub : {t : ℝ | ¬E.indicator (1 : ℝ → ℝ) t = 0} ⊆ E := by
      intro t ht
      by_contra hnot
      exact ht (Set.indicator_of_notMem hnot _)
    exact measure_mono_null hsub hE_zero
  have hint_Ioi : ∫ t : ℝ in Real.exp '' univ, E.indicator (1 : ℝ → ℝ) t = 0 := by
    rw [Set.image_univ, Real.range_exp]
    exact integral_eq_zero_of_ae (hE_ind_ae.filter_mono ae_restrict_le)
  rw [integral_image_eq_integral_abs_deriv_smul MeasurableSet.univ
    (fun u _ ↦ (Real.hasDerivAt_exp u).hasDerivWithinAt) Real.exp_injective.injOn,
    setIntegral_univ] at hint_Ioi
  have hint_E_Ioi : IntegrableOn (E.indicator (1 : ℝ → ℝ)) (Real.exp '' univ) volume := by
    rw [IntegrableOn]
    exact (integrable_zero ℝ ℝ _).congr (hE_ind_ae.filter_mono ae_restrict_le).symm
  have hint_u : Integrable (fun u : ℝ ↦ |Real.exp u| • E.indicator (1 : ℝ → ℝ) (Real.exp u))
      volume := by
    rw [← integrableOn_univ, ← integrableOn_image_iff_integrableOn_abs_deriv_smul MeasurableSet.univ
      (fun u _ ↦ (Real.hasDerivAt_exp u).hasDerivWithinAt) Real.exp_injective.injOn]
    exact hint_E_Ioi
  have hae_u : ∀ᵐ u : ℝ ∂volume,
      |Real.exp u| • E.indicator (1 : ℝ → ℝ) (Real.exp u) = 0 := by
    refine (integral_eq_zero_iff_of_nonneg (fun u ↦ ?_) hint_u).mp hint_Ioi
    rw [smul_eq_mul]
    exact mul_nonneg (abs_nonneg _) (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)
  filter_upwards [hae_u] with u hu
  rw [smul_eq_mul, mul_eq_zero] at hu
  rcases hu with hexp0 | hind0
  · exact absurd (abs_eq_zero.mp hexp0) (Real.exp_pos u).ne'
  · have hnotE : Real.exp u ∉ E := fun hmem ↦ by simp [hmem] at hind0
    have hnotS : Real.exp u ∉ S := fun hmem ↦ hnotE (hSE hmem)
    by_contra hne
    exact hnotS ⟨Real.exp_pos u, hne⟩

private lemma aestronglyMeasurable_comp_exp {f : ℝ → ℂ}
    (hf : AEStronglyMeasurable f (volume.restrict (Ioi 0))) :
    AEStronglyMeasurable (fun u : ℝ ↦ f (Real.exp u)) volume :=
  (hf.aemeasurable.measurable_mk.comp Real.measurable_exp).aestronglyMeasurable.congr
    (comp_exp_ae_eq_of_ae_eq_Ioi hf.aemeasurable.ae_eq_mk).symm

private lemma ae_eq_zero_Ioi_of_comp_exp_ae_eq_zero {f : ℝ → ℂ}
    (hf : AEStronglyMeasurable f (volume.restrict (Ioi 0)))
    (hcomp : (fun u : ℝ ↦ f (Real.exp u)) =ᵐ[volume] 0) :
    f =ᵐ[volume.restrict (Ioi 0)] 0 := by
  let f₀ : ℝ → ℂ := hf.aemeasurable.mk f
  have hf₀_meas : Measurable f₀ := hf.aemeasurable.measurable_mk
  have hae : f =ᵐ[volume.restrict (Ioi 0)] f₀ := hf.aemeasurable.ae_eq_mk
  have hcomp₀ : (fun u : ℝ ↦ f₀ (Real.exp u)) =ᵐ[volume] 0 :=
    (comp_exp_ae_eq_of_ae_eq_Ioi hae).symm.trans hcomp
  let A : Set ℝ := {t : ℝ | t ∈ Ioi (0 : ℝ) ∧ f₀ t ≠ 0}
  have hA_meas : MeasurableSet A :=
    measurableSet_Ioi.inter (hf₀_meas (measurableSet_singleton 0)).compl
  have hA_zero : volume A = 0 := by
    have hunion : A = ⋃ n : ℕ, (A ∩ Ioc (1 / ((n : ℝ) + 1)) ((n : ℝ) + 1)) := by
      ext t
      simp only [A, mem_iUnion, mem_inter_iff, mem_Ioi, mem_Ioc]
      constructor
      · rintro ⟨ht0, hne⟩
        obtain ⟨n1, hn1⟩ := exists_nat_gt t
        obtain ⟨n2, hn2⟩ := exists_nat_gt t⁻¹
        refine ⟨max n1 n2, ⟨ht0, hne⟩, ?_, ?_⟩
        · have hpos : (0 : ℝ) < (max n1 n2 : ℕ) + 1 := by positivity
          rw [div_lt_iff₀ hpos]
          have hle : t⁻¹ < (max n1 n2 : ℕ) + 1 := by
            have : (n2 : ℝ) ≤ (max n1 n2 : ℕ) := Nat.cast_le.mpr (le_max_right n1 n2)
            linarith
          calc
            1 = t * t⁻¹ := (mul_inv_cancel₀ ht0.ne').symm
            _ < t * ((max n1 n2 : ℕ) + 1) := mul_lt_mul_of_pos_left hle ht0
        · have : (n1 : ℝ) ≤ (max n1 n2 : ℕ) := Nat.cast_le.mpr (le_max_left n1 n2)
          linarith
      · rintro ⟨_, hA, _, _⟩
        exact hA
    rw [hunion]
    refine measure_iUnion_null fun n ↦ ?_
    let An : Set ℝ := A ∩ Ioc (1 / ((n : ℝ) + 1)) ((n : ℝ) + 1)
    have hAn_meas : MeasurableSet An := hA_meas.inter measurableSet_Ioc
    have hAn_fin : volume An < ⊤ :=
      (measure_mono Set.inter_subset_right).trans_lt (by simp)
    have hae_An : ∀ᵐ u : ℝ ∂volume,
        |Real.exp u| • An.indicator (1 : ℝ → ℝ) (Real.exp u) = 0 := by
      filter_upwards [hcomp₀] with u hu
      have hnotAn : Real.exp u ∉ An := fun ⟨⟨_, hne0⟩, _⟩ ↦ hne0 hu
      simp [hnotAn]
    have hint_An : ∫ t : ℝ in Real.exp '' univ, An.indicator (1 : ℝ → ℝ) t = 0 := by
      rw [integral_image_eq_integral_abs_deriv_smul MeasurableSet.univ
        (fun u _ ↦ (Real.hasDerivAt_exp u).hasDerivWithinAt) Real.exp_injective.injOn,
        setIntegral_univ]
      exact integral_eq_zero_of_ae hae_An
    rw [Set.image_univ, Real.range_exp, integral_indicator_one hAn_meas] at hint_An
    have hinter : An ∩ Ioi (0 : ℝ) = An := Set.inter_eq_left.mpr fun _ ht ↦ ht.1.1
    rw [Measure.real_def, Measure.restrict_apply' measurableSet_Ioi, hinter] at hint_An
    exact ((ENNReal.toReal_eq_zero_iff (volume An)).mp hint_An).resolve_right hAn_fin.ne
  have hf₀_ae : f₀ =ᵐ[volume.restrict (Ioi 0)] 0 := by
    have hsub : {t : ℝ | f₀ t ≠ 0} ∩ Ioi (0 : ℝ) = A := by
      ext t
      simp [A, and_comm]
    rw [Filter.EventuallyEq, ae_iff, Measure.restrict_apply' measurableSet_Ioi]
    change volume ({t : ℝ | ¬f₀ t = 0} ∩ Ioi (0 : ℝ)) = 0
    rw [hsub]
    exact hA_zero
  exact hae.trans hf₀_ae

private lemma fermiMellinKernel_sub_mul_eq (δ v u : ℝ) (f : ℝ → ℂ) :
    fermiMellinKernel δ (u - v) * f (Real.exp u) =
      (Real.exp (-δ * v) : ℂ) * (|Real.exp u| •
        ((Real.exp u : ℂ) ^ ((δ : ℂ) - 1) /
          (Complex.exp ((Real.exp (-v) : ℂ) * (Real.exp u : ℂ)) + 1) * f (Real.exp u))) := by
  have hne : (Real.exp u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.exp_pos u).ne'
  have hpow : (Real.exp u : ℂ) * (Real.exp u : ℂ) ^ ((δ : ℂ) - 1) = (Real.exp (δ * u) : ℂ) := by
    conv_lhs => enter [1]; rw [← Complex.cpow_one (Real.exp u : ℂ)]
    rw [← Complex.cpow_add _ _ hne, add_sub_cancel,
      Complex.cpow_def_of_ne_zero hne, ← Complex.ofReal_log (Real.exp_pos u).le,
      Real.log_exp]
    norm_cast
    rw [mul_comm]
  have hexp_mul : (Real.exp (-v) : ℂ) * (Real.exp u : ℂ) = (Real.exp (u - v) : ℂ) := by
    rw [← Complex.ofReal_mul, ← Real.exp_add]
    congr 2
    ring
  have hexp_δ : (Real.exp (δ * (u - v)) : ℂ) =
      (Real.exp (-δ * v) : ℂ) * (Real.exp (δ * u) : ℂ) := by
    rw [← Complex.ofReal_mul, ← Real.exp_add]
    congr 2
    ring
  rw [abs_of_pos (Real.exp_pos u), Complex.real_smul, ← mul_assoc, ← mul_assoc, ← mul_div_assoc,
    mul_assoc (Real.exp (-δ * v) : ℂ), hpow, hexp_mul, fermiMellinKernel_def]
  simp only [Complex.ofReal_div, Complex.ofReal_add, Complex.ofReal_exp, Complex.ofReal_one, hexp_δ]

/-- Under the Riemann Hypothesis, for every $0 < \delta < 1$ with $\delta \ne 1/2$, any bounded
measurable function $f : \mathbb{R} \to \mathbb{C}$ satisfying
$\int_0^\infty \frac{t^{\delta - 1}}{e^{xt} + 1} f(t)\,\mathrm{d}t = 0$ for all $x > 0$ vanishes
almost everywhere on $(0, \infty)$. -/
theorem salemBoundedCondition_of_riemannHypothesis (hRH : RiemannHypothesis)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (hne : δ ≠ 1 / 2) :
    SalemBoundedCondition δ := by
  have hCS := riemannHypothesis_iff_criticalStripRiemannHypothesis.mp hRH
  intro f hf_meas ⟨M, hM⟩ hsol
  let K : ℝ → ℂ := fermiMellinKernel δ
  let ϕ : ℝ → ℂ := fun u ↦ f (Real.exp u)
  have hK_int : Integrable K volume := integrable_fermiMellinKernel hδ0
  have hK_smooth : ContDiff ℝ ∞ (𝓕 K) := contDiff_fourier_fermiMellinKernel hδ0
  have hK_ne : ∀ ξ : ℝ, 𝓕 K ξ ≠ 0 := by
    intro ξ
    rw [fourier_fermiMellinKernel hδ0 ξ]
    set s : ℂ := (δ : ℂ) - 2 * Real.pi * ξ * Complex.I
    have hs0 : 0 < s.re := by simp [s, hδ0]
    have hs1 : s.re < 1 := by simp [s, hδ1]
    refine mul_ne_zero (Complex.Gamma_ne_zero_of_re_pos hs0) ?_
    rw [ne_eq, dirichletEta_eq_zero_iff_riemannZeta_eq_zero hs1]
    intro hζ
    have hre := hCS s hs0 hs1 hζ
    have hs_re : s.re = δ := by simp [s]
    exact hne (hs_re ▸ hre)
  have hϕ_meas : AEStronglyMeasurable ϕ volume := aestronglyMeasurable_comp_exp hf_meas
  have hϕ_bdd : ∃ M' : ℝ, ∀ u : ℝ, ‖ϕ u‖ ≤ M' :=
    ⟨M, fun u ↦ hM (Real.exp u) (Real.exp_pos u)⟩
  have hconv : ∀ v : ℝ, ∫ u : ℝ, K (u - v) * ϕ u = 0 := by
    intro v
    have hchg := integral_image_eq_integral_abs_deriv_smul MeasurableSet.univ
      (fun u _ ↦ (Real.hasDerivAt_exp u).hasDerivWithinAt) Real.exp_injective.injOn
      (fun t : ℝ ↦ (t : ℂ) ^ ((δ : ℂ) - 1) /
        (Complex.exp ((Real.exp (-v) : ℂ) * t) + 1) * f t)
    rw [Set.image_univ, Real.range_exp, setIntegral_univ] at hchg
    have hzero_v : salemIntegral δ f (Real.exp (-v)) = 0 := hsol (Real.exp (-v)) (Real.exp_pos _)
    rw [salemIntegral_def] at hzero_v
    dsimp only at hzero_v
    rw [hchg] at hzero_v
    calc
      ∫ u : ℝ, K (u - v) * ϕ u
        = ∫ u : ℝ, (Real.exp (-δ * v) : ℂ) * (|Real.exp u| •
            ((Real.exp u : ℂ) ^ ((δ : ℂ) - 1) /
              (Complex.exp ((Real.exp (-v) : ℂ) * (Real.exp u : ℂ)) + 1) * f (Real.exp u))) := by
          refine integral_congr_ae (.of_forall fun u ↦ ?_)
          exact fermiMellinKernel_sub_mul_eq δ v u f
      _ = (Real.exp (-δ * v) : ℂ) * ∫ u : ℝ, |Real.exp u| •
            ((Real.exp u : ℂ) ^ ((δ : ℂ) - 1) /
              (Complex.exp ((Real.exp (-v) : ℂ) * (Real.exp u : ℂ)) + 1) * f (Real.exp u)) :=
          integral_const_mul _ _
      _ = (Real.exp (-δ * v) : ℂ) * 0 := by rw [hzero_v]
      _ = 0 := mul_zero _
  have hϕ_ae : ϕ =ᵐ[volume] 0 :=
    hK_int.ae_eq_zero_of_integral_sub_mul_eq_zero hK_smooth hK_ne hϕ_meas hϕ_bdd hconv
  exact ae_eq_zero_Ioi_of_comp_exp_ae_eq_zero hf_meas hϕ_ae

/-- **Salem's 1953 Equivalence** (*C. R. Acad. Sci. Paris* **236** (1953), 1127–1128): the
Riemann Hypothesis holds if and only if for every $1/2 < \delta < 1$, the only bounded measurable
function $f(t)$ on $(0, \infty)$ satisfying
$\int_0^\infty \frac{t^{\delta - 1}}{e^{xt} + 1} f(t)\,\mathrm{d}t = 0$ for all $x > 0$ is
$f = 0$ almost everywhere. -/
theorem salem_1953_equivalence :
    RiemannHypothesis ↔
      ∀ δ : ℝ, 1 / 2 < δ → δ < 1 → SalemBoundedCondition δ := by
  constructor
  · intro hRH δ hgt hlt
    exact salemBoundedCondition_of_riemannHypothesis hRH (by linarith) hlt (by linarith)
  · intro hbdd
    rw [riemannHypothesis_iff_forall_gt_half_salemModeCondition]
    intro δ hgt hlt
    exact salemBoundedCondition_imp_salemModeCondition (hbdd δ hgt hlt)

/-- Full-strip version of Salem's equivalence: the Riemann Hypothesis holds if and only if for
every $0 < \delta < 1$ with $\delta \ne 1/2$, `SalemBoundedCondition δ` holds. -/
theorem riemannHypothesis_iff_forall_ne_half_salemBoundedCondition :
    RiemannHypothesis ↔
      ∀ δ : ℝ, 0 < δ → δ < 1 → δ ≠ 1 / 2 → SalemBoundedCondition δ := by
  constructor
  · intro hRH δ hδ0 hδ1 hne
    exact salemBoundedCondition_of_riemannHypothesis hRH hδ0 hδ1 hne
  · intro hbdd
    rw [riemannHypothesis_iff_forall_ne_half_salemModeCondition]
    intro δ hδ0 hδ1 hne
    exact salemBoundedCondition_imp_salemModeCondition (hbdd δ hδ0 hδ1 hne)

/-- **Concluding Equivalence** ("A consequence", González–Negrín, `arXiv:2604.15396v1`, 2026):
for $0 < \delta < 1$ with $\delta \ne 1/2$, bounded measurable uniqueness for the Salem integral
equation holds for all such $\delta$ if and only if there are no pure-imaginary power solutions
$f(t) = t^{i\gamma}$ ($t \in (0, \infty)$, $\gamma \in \mathbb{R}$) for all such $\delta$. -/
theorem forall_ne_half_salemBoundedCondition_iff_salemModeCondition :
    (∀ δ : ℝ, 0 < δ → δ < 1 → δ ≠ 1 / 2 → SalemBoundedCondition δ) ↔
      (∀ δ : ℝ, 0 < δ → δ < 1 → δ ≠ 1 / 2 → SalemModeCondition δ) :=
  riemannHypothesis_iff_forall_ne_half_salemBoundedCondition.symm.trans
    riemannHypothesis_iff_forall_ne_half_salemModeCondition

end Papers.arxiv_2604_15396
