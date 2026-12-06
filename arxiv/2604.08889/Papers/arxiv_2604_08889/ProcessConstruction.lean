module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Osvaldo Angtuncio Hernández, Oscar
   Peralta, "Matrix Representations for Scale Functions of Spectrally Negative Lévy Processes
   with Rational Jumps", arXiv:2604.08889v1, https://arxiv.org/abs/2604.08889. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Distributions.MatrixExponentialExt
public import PaperLib.Probability.LevyProcess.Basic
public import PaperLib.Probability.LevyProcess.CanonicalScaleFunction
public import PaperLib.Probability.LevyProcess.ScaleFunctionExistence
public import PaperLib.Probability.LevyProcess.SpectrallyOneSided
public import Papers.arxiv_2604_08889.Defs

import PaperLib.Analysis.LaplaceTransform.LerchLaplaceUniqueness
import PaperLib.Probability.BrownianMotion.WienerHopfExt
import PaperLib.Probability.FunctionalLimit.BrownianGluing
import PaperLib.Probability.FunctionalLimit.Donsker
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Probability.Independence.Basic
import Mathlib.Topology.UniformSpace.UniformConvergence

/-!
# Concrete Spectrally Negative Lévy Processes with Matrix-Exponential Jumps

This module constructs concrete bounded-variation and unbounded-variation spectrally negative Lévy
processes (`eqnXTrajectories`) with matrix-exponential jumps for Angtuncio Hernández and Peralta,
*Matrix Representations for Scale Functions of Spectrally Negative Lévy Processes with Rational
Jumps* (arXiv:2604.08889v1), proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2604_08889.isSubordinatorLevyMeasure_smul_matrixExpMeasure`: the scaled
  matrix-exponential measure `λ • matrixExpMeasure α T t` is a subordinator Lévy measure.
* `Papers.arxiv_2604_08889.hasLaplaceExponent_drift_sub_of_hasZeroDriftSubordinatorLaw`:
  subtracting a driftless subordinator from linear drift `d * t` produces a spectrally negative
  Lévy process with the Lévy–Khintchine Laplace exponent.
* `Papers.arxiv_2604_08889.hasLaplaceExponent_prod_add`: independent sum of two spectrally
  negative Lévy processes on the product space has Laplace exponent `ψ₁ + ψ₂`.
* `Papers.arxiv_2604_08889.exists_meLevyProcess_bv`,
  `Papers.arxiv_2604_08889.exists_meLevyProcess_uv`: existence of concrete bounded-variation and
  unbounded-variation spectrally negative Lévy processes (`eqnXTrajectories`) with
  matrix-exponential jumps and `q`-scale functions for every `q ≥ 0` (agreeing with
  `canonicalScaleFunction` for `q > 0`).
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set TopologicalSpace
open scoped ENNReal Matrix NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2604_08889

/-- For any `λ : ℝ` and any matrix-exponential representation `(α, T, t)`, the scaled measure
`λ • matrixExpMeasure α T t` is a subordinator Lévy measure. -/
theorem isSubordinatorLevyMeasure_smul_matrixExpMeasure {ι : Type*} [Fintype ι] [DecidableEq ι]
    (lam : ℝ) {α : ι → ℝ} {T : Matrix ι ι ℝ} {t : ι → ℝ}
    (hME : IsMatrixExponentialRep α T t) :
    IsSubordinatorLevyMeasure (ENNReal.ofReal lam • matrixExpMeasure α T t) := by
  have : IsProbabilityMeasure (matrixExpMeasure α T t) := hME.isProbabilityMeasure
  set Q : Measure ℝ := ENNReal.ofReal lam • matrixExpMeasure α T t
  have hQ_univ : Q univ < ∞ := by
    simp [Q, ENNReal.ofReal_lt_top]
  have hIic : Q (Iic 0) = 0 := by
    simp [Q, matrixExpMeasure_Iic_zero]
  have hzero : Q {0} = 0 :=
    measure_mono_null (singleton_subset_iff.mpr (le_rfl : (0 : ℝ) ∈ Iic 0)) hIic
  rw [isSubordinatorLevyMeasure_iff, isSpectrallyPositiveLevyMeasure_iff, isLevyMeasure_iff]
  refine ⟨⟨⟨hzero, ?_⟩, hIic⟩, ?_⟩
  · refine lt_of_le_of_lt (lintegral_mono (g := fun _ ↦ (1 : ℝ≥0∞)) fun x ↦ ?_) ?_
    · exact ENNReal.ofReal_le_one.mpr (min_le_right _ _)
    · simpa using hQ_univ
  · refine lt_of_le_of_lt (setLIntegral_mono' (g := fun _ ↦ (1 : ℝ≥0∞)) measurableSet_Ioo
        fun x hx ↦ ?_) ?_
    · exact ENNReal.ofReal_le_one.mpr hx.2.le
    · simpa using (measure_mono (subset_univ (Ioo (0 : ℝ) 1))).trans_lt hQ_univ

/-- Any driftless subordinator `S` with Lévy measure `Q` yields a spectrally negative Lévy process
`d * t - S_t` with Laplace exponent `w ↦ d * w - ∫_{x > 0} (1 - e^{-w x}) dQ`. -/
theorem hasLaplaceExponent_drift_sub_of_hasZeroDriftSubordinatorLaw {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {S : ℝ → Ω → ℝ} {Q : Measure ℝ}
    (h : HasZeroDriftSubordinatorLaw P S Q) (d : ℝ) :
    HasLaplaceExponent P (fun t ω ↦ d * t - S t ω)
      (fun w ↦ d * w - ∫ x in Ioi (0 : ℝ), (1 - Real.exp (-w * x)) ∂Q) := by
  have := h.1.isLevyProcess.isProbabilityMeasure
  have hneg : IsSpectrallyNegativeLevyProcess P (fun t ω ↦ -S t ω) :=
    isSpectrallyNegativeLevyProcess_neg_iff.mpr h.1.isSpectrallyPositiveLevyProcess
  have hlevy : IsLevyProcess P (fun t ω ↦ d * t - S t ω) := by
    have hadd := isLevyProcess_add_mul_const hneg.1 d
    convert hadd using 1
    ext t ω; simp [smul_eq_mul]; ring
  have hsn : IsSpectrallyNegativeLevyProcess P (fun t ω ↦ d * t - S t ω) := by
    rw [isSpectrallyNegativeLevyProcess_iff]
    refine ⟨hlevy, fun ω ↦ ?_⟩
    rw [isSpectrallyNegativePath_iff]
    refine ⟨hlevy.isCadlag ω, fun t ht ↦ ?_⟩
    have hlimS := tendsto_pathLeftLim (f := fun s ↦ S s ω) (h.1.isLevyProcess.isCadlag ω) ht
    have hlimD : Tendsto (fun s : ℝ ↦ d * s) (𝓝[<] t) (𝓝 (d * t)) :=
      ((continuous_const.mul continuous_id).tendsto t).mono_left nhdsWithin_le_nhds
    have hlim : Tendsto (fun s : ℝ ↦ d * s - S s ω) (𝓝[<] t)
        (𝓝 (d * t - pathLeftLim (S · ω) t)) := hlimD.sub hlimS
    rw [pathLeftLim_eq_of_tendsto ht hlim]
    have hjump := (isSpectrallyPositivePath_iff.mp
      ((isSpectrallyPositiveLevyProcess_iff.mp h.1.isSpectrallyPositiveLevyProcess).2 ω)).2 ht
    linarith
  rw [hasLaplaceExponent_iff]
  refine ⟨hsn, fun t ht w hw ↦ ?_⟩
  have hexp_eq (ω : Ω) : Real.exp (w * (d * t - S t ω)) =
      Real.exp (w * d * t) * Real.exp (-w * S t ω) := by
    rw [← Real.exp_add]; congr 1; ring
  have hint : Integrable (fun ω ↦ Real.exp (w * (d * t - S t ω))) P := by
    have hm : Measurable (fun ω ↦ Real.exp (w * (d * t - S t ω))) :=
      Real.continuous_exp.measurable.comp
        (measurable_const.mul (measurable_const.sub (h.1.isLevyProcess.measurable_eval ht)))
    refine Integrable.of_bound hm.aestronglyMeasurable (Real.exp (w * d * t))
      (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (Real.exp_nonneg _), hexp_eq]
    refine mul_le_of_le_one_right (Real.exp_nonneg _) ?_
    rw [Real.exp_le_one_iff]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hw) (h.1.nonneg ω ht)
  refine ⟨hint, ?_⟩
  simp_rw [hexp_eq]
  rw [integral_const_mul, h.2.2 ht hw, ← Real.exp_add]
  congr 1; ring

private lemma lintegral_pi_prod_eq_prod :
    ∀ (n : ℕ) (μ : Fin n → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)]
      (f : Fin n → ℝ → ℝ≥0∞) (_ : ∀ i, Measurable (f i)),
      ∫⁻ x : Fin n → ℝ, ∏ i : Fin n, f i (x i) ∂(Measure.pi μ) =
        ∏ i : Fin n, ∫⁻ y : ℝ, f i y ∂(μ i)
  | 0, μ, _, f, _ => by
      have : IsProbabilityMeasure (Measure.pi μ) := Measure.pi.instIsProbabilityMeasure μ
      simp
  | n + 1, μ, hμ, f, hf => by
      have : ∀ j : Fin n, IsProbabilityMeasure (μ (Fin.succAbove 0 j)) :=
        fun j ↦ hμ (Fin.succAbove 0 j)
      have hmp := (MeasureTheory.measurePreserving_piFinSuccAbove μ 0).symm
      have hmeas_prod : Measurable (fun x : Fin (n + 1) → ℝ ↦ ∏ i : Fin (n + 1), f i (x i)) :=
        Finset.measurable_prod _ fun i _ ↦ (hf i).comp (measurable_pi_apply i)
      rw [← hmp.map_eq, lintegral_map hmeas_prod hmp.measurable]
      have hprod_eq (p : ℝ × (Fin n → ℝ)) :
          ∏ i : Fin (n + 1), f i ((MeasurableEquiv.piFinSuccAbove (fun _ ↦ ℝ) 0).symm p i) =
            f 0 p.1 * ∏ j : Fin n, f j.succ (p.2 j) := by
        rw [Fin.prod_univ_succ]
        simp [MeasurableEquiv.piFinSuccAbove]
      simp_rw [hprod_eq]
      have hm1 : Measurable (fun p : ℝ × (Fin n → ℝ) ↦ f 0 p.1) := (hf 0).comp measurable_fst
      have hm2 : Measurable (fun p : ℝ × (Fin n → ℝ) ↦ ∏ j : Fin n, f j.succ (p.2 j)) :=
        Finset.measurable_prod _ fun j _ ↦ (hf j.succ).comp ((measurable_pi_apply j).comp
          measurable_snd)
      have hmul : Measurable (fun p : ℝ × (Fin n → ℝ) ↦
          f 0 p.1 * ∏ j : Fin n, f j.succ (p.2 j)) := hm1.mul hm2
      rw [lintegral_prod _ hmul.aemeasurable]
      have hm_inner : Measurable (fun y : Fin n → ℝ ↦ ∏ j : Fin n, f j.succ (y j)) :=
        Finset.measurable_prod _ fun j _ ↦ (hf j.succ).comp (measurable_pi_apply j)
      simp_rw [lintegral_const_mul _ hm_inner]
      rw [lintegral_mul_const _ (hf 0),
        lintegral_pi_prod_eq_prod n (fun j ↦ μ (Fin.succAbove 0 j))
          (fun j ↦ f j.succ) (fun j ↦ hf j.succ), Fin.prod_univ_succ]
      rfl

private lemma map_add_pi_prod_eq_pi_map_add {n : ℕ} (μ₁ μ₂ : Fin n → Measure ℝ)
    [∀ i, IsProbabilityMeasure (μ₁ i)] [∀ i, IsProbabilityMeasure (μ₂ i)] :
    ((Measure.pi μ₁).prod (Measure.pi μ₂)).map
        (fun q : (Fin n → ℝ) × (Fin n → ℝ) ↦ fun i : Fin n ↦ q.1 i + q.2 i) =
      Measure.pi (fun i : Fin n ↦ ((μ₁ i).prod (μ₂ i)).map (fun p : ℝ × ℝ ↦ p.1 + p.2)) := by
  have : IsProbabilityMeasure (Measure.pi μ₁) := Measure.pi.instIsProbabilityMeasure μ₁
  have : IsProbabilityMeasure (Measure.pi μ₂) := Measure.pi.instIsProbabilityMeasure μ₂
  have hadd_m : Measurable fun p : ℝ × ℝ ↦ p.1 + p.2 := measurable_fst.add measurable_snd
  have : ∀ i, IsProbabilityMeasure (((μ₁ i).prod (μ₂ i)).map (fun p : ℝ × ℝ ↦ p.1 + p.2)) :=
    fun i ↦ (Measure.isProbabilityMeasure_map_iff hadd_m.aemeasurable).mpr inferInstance
  let Φ : (Fin n → ℝ) × (Fin n → ℝ) → (Fin n → ℝ) := fun q i ↦ q.1 i + q.2 i
  have hΦ : Measurable Φ := measurable_pi_iff.mpr fun i ↦
    ((measurable_pi_apply i).comp measurable_fst).add ((measurable_pi_apply i).comp measurable_snd)
  refine (Measure.pi_eq fun S hS ↦ ?_).symm
  rw [Measure.map_apply hΦ (MeasurableSet.univ_pi hS),
    Measure.prod_apply (hΦ (MeasurableSet.univ_pi hS))]
  have hslice (x : Fin n → ℝ) :
      Prod.mk x ⁻¹' (Φ ⁻¹' Set.univ.pi S) = Set.univ.pi (fun i ↦ (fun z ↦ x i + z) ⁻¹' S i) := by
    ext y; simp [Φ]
  simp_rw [hslice, Measure.pi_pi]
  have hf_meas (i : Fin n) : Measurable (fun u : ℝ ↦ μ₂ i ((fun z ↦ u + z) ⁻¹' S i)) := by
    have hset : MeasurableSet ((fun p : ℝ × ℝ ↦ p.1 + p.2) ⁻¹' S i) := hadd_m (hS i)
    exact measurable_measure_prodMk_left hset
  rw [lintegral_pi_prod_eq_prod n μ₁ _ hf_meas]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [Measure.map_apply hadd_m (hS i), Measure.prod_apply (hadd_m (hS i))]
  rfl

/-- Independent sum of two spectrally negative Lévy processes on the product probability space
`P₁.prod P₂` has Laplace exponent `ψ₁ + ψ₂`. -/
theorem hasLaplaceExponent_prod_add {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {P₁ : Measure Ω₁} {P₂ : Measure Ω₂} {L₁ : ℝ → Ω₁ → ℝ} {L₂ : ℝ → Ω₂ → ℝ}
    {ψ₁ ψ₂ : ℝ → ℝ} (h₁ : HasLaplaceExponent P₁ L₁ ψ₁) (h₂ : HasLaplaceExponent P₂ L₂ ψ₂) :
    HasLaplaceExponent (P₁.prod P₂) (fun t p ↦ L₁ t p.1 + L₂ t p.2) (fun w ↦ ψ₁ w + ψ₂ w) := by
  have := h₁.isProbabilityMeasure
  have := h₂.isProbabilityMeasure
  have hL₁ := h₁.isLevyProcess
  have hL₂ := h₂.isLevyProcess
  let L : ℝ → Ω₁ × Ω₂ → ℝ := fun t p ↦ L₁ t p.1 + L₂ t p.2
  have hmeas : ∀ ⦃t : ℝ⦄, 0 ≤ t → Measurable (L t) := fun t ht ↦
    ((hL₁.measurable_eval ht).comp measurable_fst).add
      ((hL₂.measurable_eval ht).comp measurable_snd)
  have hzero : ∀ p, L 0 p = 0 := fun p ↦ by simp [L, hL₁.zero_apply p.1, hL₂.zero_apply p.2]
  have hind : HasIndepIncrements (fun t : ℝ≥0 ↦ L t) (P₁.prod P₂) := by
    intro n τ hτ
    let Δ₁ (i : Fin n) (ω₁ : Ω₁) : ℝ := L₁ (τ i.succ : ℝ) ω₁ - L₁ (τ i.castSucc : ℝ) ω₁
    let Δ₂ (i : Fin n) (ω₂ : Ω₂) : ℝ := L₂ (τ i.succ : ℝ) ω₂ - L₂ (τ i.castSucc : ℝ) ω₂
    have hΔ₁_m (i : Fin n) : Measurable (Δ₁ i) :=
      (hL₁.measurable_eval (τ i.succ).2).sub (hL₁.measurable_eval (τ i.castSucc).2)
    have hΔ₂_m (i : Fin n) : Measurable (Δ₂ i) :=
      (hL₂.measurable_eval (τ i.succ).2).sub (hL₂.measurable_eval (τ i.castSucc).2)
    have hΔsum_m (i : Fin n) : Measurable (fun p : Ω₁ × Ω₂ ↦ Δ₁ i p.1 + Δ₂ i p.2) :=
      ((hΔ₁_m i).comp measurable_fst).add ((hΔ₂_m i).comp measurable_snd)
    have hrew : (fun i : Fin n ↦ fun p : Ω₁ × Ω₂ ↦ L (τ i.succ : ℝ) p - L (τ i.castSucc : ℝ) p) =
        fun i p ↦ Δ₁ i p.1 + Δ₂ i p.2 := by
      ext i p; simp only [L, Δ₁, Δ₂]; ring
    rw [hrew, iIndepFun_iff_map_fun_eq_pi_map fun i ↦ (hΔsum_m i).aemeasurable]
    have h1_pi := (iIndepFun_iff_map_fun_eq_pi_map fun i ↦ (hΔ₁_m i).aemeasurable).mp
      (hL₁.hasIndepIncrements n τ hτ)
    have h2_pi := (iIndepFun_iff_map_fun_eq_pi_map fun i ↦ (hΔ₂_m i).aemeasurable).mp
      (hL₂.hasIndepIncrements n τ hτ)
    let X₁ : Ω₁ → Fin n → ℝ := fun ω₁ i ↦ Δ₁ i ω₁
    let X₂ : Ω₂ → Fin n → ℝ := fun ω₂ i ↦ Δ₂ i ω₂
    have hX₁ : Measurable X₁ := measurable_pi_iff.mpr hΔ₁_m
    have hX₂ : Measurable X₂ := measurable_pi_iff.mpr hΔ₂_m
    let Φ : (Fin n → ℝ) × (Fin n → ℝ) → (Fin n → ℝ) := fun q i ↦ q.1 i + q.2 i
    have hΦ : Measurable Φ := measurable_pi_iff.mpr fun i ↦
      ((measurable_pi_apply i).comp measurable_fst).add
        ((measurable_pi_apply i).comp measurable_snd)
    have : ∀ i, IsProbabilityMeasure (P₁.map (Δ₁ i)) :=
      fun i ↦ (Measure.isProbabilityMeasure_map_iff (hΔ₁_m i).aemeasurable).mpr inferInstance
    have : ∀ i, IsProbabilityMeasure (P₂.map (Δ₂ i)) :=
      fun i ↦ (Measure.isProbabilityMeasure_map_iff (hΔ₂_m i).aemeasurable).mpr inferInstance
    have hcomp_lhs : (fun p : Ω₁ × Ω₂ ↦ fun i : Fin n ↦ Δ₁ i p.1 + Δ₂ i p.2) =
        Φ ∘ Prod.map X₁ X₂ := rfl
    have hadd_m : Measurable fun p : ℝ × ℝ ↦ p.1 + p.2 := measurable_fst.add measurable_snd
    rw [hcomp_lhs, ← Measure.map_map hΦ (hX₁.prodMap hX₂),
      ← Measure.map_prod_map P₁ P₂ hX₁ hX₂, h1_pi, h2_pi,
      map_add_pi_prod_eq_pi_map_add (fun i ↦ P₁.map (Δ₁ i)) (fun i ↦ P₂.map (Δ₂ i))]
    congr 1
    ext i
    rw [Measure.map_prod_map P₁ P₂ (hΔ₁_m i) (hΔ₂_m i),
      Measure.map_map hadd_m ((hΔ₁_m i).prodMap (hΔ₂_m i))]
    rfl
  have hstat : ∀ ⦃s t : ℝ⦄, 0 ≤ s → s ≤ t →
      (P₁.prod P₂).map (fun p ↦ L t p - L s p) = (P₁.prod P₂).map (L (t - s)) := by
    intro s t hs hst
    have hadd_m : Measurable fun p : ℝ × ℝ ↦ p.1 + p.2 := measurable_fst.add measurable_snd
    have hsub : (fun p : Ω₁ × Ω₂ ↦ L t p - L s p) =
        (fun q : ℝ × ℝ ↦ q.1 + q.2) ∘
          Prod.map (fun ω₁ ↦ L₁ t ω₁ - L₁ s ω₁) (fun ω₂ ↦ L₂ t ω₂ - L₂ s ω₂) := by
      ext p; dsimp only [L, Function.comp_apply, Prod.map]; ring
    have hm1 : Measurable (fun ω₁ ↦ L₁ t ω₁ - L₁ s ω₁) :=
      (hL₁.measurable_eval (hs.trans hst)).sub (hL₁.measurable_eval hs)
    have hm2 : Measurable (fun ω₂ ↦ L₂ t ω₂ - L₂ s ω₂) :=
      (hL₂.measurable_eval (hs.trans hst)).sub (hL₂.measurable_eval hs)
    rw [hsub, ← Measure.map_map hadd_m (hm1.prodMap hm2),
      ← Measure.map_prod_map P₁ P₂ hm1 hm2,
      hL₁.map_sub_eq hs hst, hL₂.map_sub_eq hs hst,
      Measure.map_prod_map P₁ P₂ (hL₁.measurable_eval (sub_nonneg.mpr hst))
        (hL₂.measurable_eval (sub_nonneg.mpr hst)),
      Measure.map_map hadd_m
        ((hL₁.measurable_eval (sub_nonneg.mpr hst)).prodMap
          (hL₂.measurable_eval (sub_nonneg.mpr hst)))]
    rfl
  have hsc : ∀ ⦃t : ℝ⦄, 0 ≤ t → ∀ ⦃ε : ℝ⦄, 0 < ε →
      Tendsto (fun s ↦ (P₁.prod P₂) {p | ε < ‖L s p - L t p‖}) (𝓝[Ici 0] t) (𝓝 0) := by
    intro t ht ε hε
    have h1 := hL₁.tendsto_measure_norm_sub_gt ht (half_pos hε)
    have h2 := hL₂.tendsto_measure_norm_sub_gt ht (half_pos hε)
    have hsum : Tendsto (fun s ↦ P₁ {ω₁ | ε / 2 < ‖L₁ s ω₁ - L₁ t ω₁‖} +
        P₂ {ω₂ | ε / 2 < ‖L₂ s ω₂ - L₂ t ω₂‖}) (𝓝[Ici 0] t) (𝓝 0) := by
      simpa using h1.add h2
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
      (fun _ ↦ bot_le) (fun s ↦ ?_)
    have hsub : {p : Ω₁ × Ω₂ | ε < ‖L s p - L t p‖} ⊆
        ({ω₁ | ε / 2 < ‖L₁ s ω₁ - L₁ t ω₁‖} ×ˢ (univ : Set Ω₂)) ∪
          ((univ : Set Ω₁) ×ˢ {ω₂ | ε / 2 < ‖L₂ s ω₂ - L₂ t ω₂‖}) := by
      intro p hp
      simp only [L, mem_ofPred_eq, mem_union, mem_prod, mem_univ, and_true, true_and] at hp ⊢
      have htri : ‖(L₁ s p.1 + L₂ s p.2) - (L₁ t p.1 + L₂ t p.2)‖ ≤
          ‖L₁ s p.1 - L₁ t p.1‖ + ‖L₂ s p.2 - L₂ t p.2‖ := by
        rw [show (L₁ s p.1 + L₂ s p.2) - (L₁ t p.1 + L₂ t p.2) =
            (L₁ s p.1 - L₁ t p.1) + (L₂ s p.2 - L₂ t p.2) by ring]
        exact norm_add_le _ _
      by_contra hnot
      push Not at hnot
      linarith [hnot.1, hnot.2]
    exact (measure_mono hsub).trans ((measure_union_le _ _).trans (by
      simp [Measure.prod_prod]))
  have hlevy : IsLevyProcess (P₁.prod P₂) L :=
    ⟨⟨inferInstance, hmeas, ae_of_all _ hzero, hind, hstat, hsc⟩,
      fun p ↦ (hL₁.isCadlag p.1).add (hL₂.isCadlag p.2), hzero⟩
  have hsn : IsSpectrallyNegativeLevyProcess (P₁.prod P₂) L := by
    rw [isSpectrallyNegativeLevyProcess_iff]
    refine ⟨hlevy, fun p ↦ ?_⟩
    rw [isSpectrallyNegativePath_iff]
    refine ⟨hlevy.isCadlag p, fun t ht ↦ ?_⟩
    have hlim : Tendsto (fun r ↦ L r p) (𝓝[<] t)
        (𝓝 (pathLeftLim (fun r ↦ L₁ r p.1) t + pathLeftLim (fun r ↦ L₂ r p.2) t)) :=
      (tendsto_pathLeftLim (f := fun r ↦ L₁ r p.1) (hL₁.isCadlag p.1) ht).add
        (tendsto_pathLeftLim (f := fun r ↦ L₂ r p.2) (hL₂.isCadlag p.2) ht)
    rw [pathLeftLim_eq_of_tendsto ht hlim]
    have hj1 := (isSpectrallyNegativePath_iff.mp
      ((isSpectrallyNegativeLevyProcess_iff.mp h₁.isSpectrallyNegativeLevyProcess).2 p.1)).2 ht
    have hj2 := (isSpectrallyNegativePath_iff.mp
      ((isSpectrallyNegativeLevyProcess_iff.mp h₂.isSpectrallyNegativeLevyProcess).2 p.2)).2 ht
    exact add_le_add hj1 hj2
  rw [hasLaplaceExponent_iff]
  refine ⟨hsn, fun t ht w hw ↦ ?_⟩
  have hexp (p : Ω₁ × Ω₂) : Real.exp (w * (L₁ t p.1 + L₂ t p.2)) =
      Real.exp (w * L₁ t p.1) * Real.exp (w * L₂ t p.2) := by
    rw [mul_add, Real.exp_add]
  simp_rw [hexp]
  refine ⟨(h₁.integrable_exp ht hw).mul_prod (h₂.integrable_exp ht hw), ?_⟩
  rw [integral_prod_mul (fun ω₁ ↦ Real.exp (w * L₁ t ω₁)) (fun ω₂ ↦ Real.exp (w * L₂ t ω₂)),
    h₁.integral_exp_eq ht hw, h₂.integral_exp_eq ht hw, ← Real.exp_add, ← mul_add]

private lemma integral_Ioi_one_sub_exp_smul_matrixExpMeasure {ι : Type*} [Fintype ι]
    [DecidableEq ι] {lam : ℝ} (hlam : 0 < lam) {α : ι → ℝ} {T : Matrix ι ι ℝ} {t : ι → ℝ}
    (hME : IsMatrixExponentialRep α T t) {w : ℝ} (hw : 0 ≤ w) :
    -(∫ x in Ioi (0 : ℝ), (1 - Real.exp (-w * x)) ∂(ENNReal.ofReal lam • matrixExpMeasure α T t)) =
      lam * (matrixExpLST α T t w - 1) := by
  have : IsProbabilityMeasure (matrixExpMeasure α T t) := hME.isProbabilityMeasure
  rw [Measure.restrict_smul, integral_smul_measure, ENNReal.toReal_ofReal hlam.le, smul_eq_mul]
  have hrestrict : (matrixExpMeasure α T t).restrict (Ioi 0) = matrixExpMeasure α T t :=
    Measure.restrict_eq_self_of_ae_mem (ae_pos_matrixExpMeasure α T t)
  rw [hrestrict]
  have hint_exp : Integrable (fun x : ℝ ↦ Real.exp (-w * x)) (matrixExpMeasure α T t) := by
    have hm : Measurable (fun x : ℝ ↦ Real.exp (-w * x)) :=
      Real.continuous_exp.measurable.comp (measurable_const.mul measurable_id)
    refine Integrable.of_bound hm.aestronglyMeasurable 1 ?_
    filter_upwards [ae_pos_matrixExpMeasure α T t] with x hx
    rw [Real.norm_of_nonneg (Real.exp_nonneg _), Real.exp_le_one_iff]
    nlinarith
  rw [integral_sub (integrable_const 1) hint_exp, integral_const, probReal_univ, smul_eq_mul,
    one_mul, hME.integral_exp_neg_mul_matrixExpMeasure hw]
  ring

private lemma measurable_of_continuousOn_Ici_zero {f : ℝ → ℝ}
    (hf_zero : ∀ x < 0, f x = 0) (hf_cont : ContinuousOn f (Ici 0)) :
    Measurable f := by
  have hEq : f = (Ici (0 : ℝ)).indicator (fun x ↦ f (max x 0)) := by
    ext x
    by_cases hx : (0 : ℝ) ≤ x
    · simp [Set.indicator_of_mem (mem_Ici.mpr hx), max_eq_left hx]
    · simp [Set.indicator_of_notMem (mt mem_Ici.mp hx), hf_zero x (not_le.mp hx)]
  rw [hEq]
  exact (hf_cont.comp_continuous (continuous_id.max continuous_const)
    (fun x ↦ le_max_right x 0)).measurable.indicator measurableSet_Ici

private lemma intervalIntegrable_mul_comp_sub_loc {f g : ℝ → ℝ} (hf : ContinuousOn f (Ici 0))
    (hg : ContinuousOn g (Ici 0)) {a b x : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hbx : b ≤ x) :
    IntervalIntegrable (fun y ↦ f y * g (x - y)) volume a b := by
  refine ((hf.mono ?_).mul
    (hg.comp (continuous_const.sub continuous_id).continuousOn ?_)).intervalIntegrable
  · intro y hy; rw [uIcc_of_le hab] at hy; exact ha.trans hy.1
  · intro y hy; rw [uIcc_of_le hab] at hy; exact sub_nonneg.mpr (hy.2.trans hbx)

private lemma continuousOn_conv_Ici_loc {f g : ℝ → ℝ} (hf : ContinuousOn f (Ici 0))
    (hg : ContinuousOn g (Ici 0)) :
    ContinuousOn (fun x ↦ ∫ y in (0 : ℝ)..x, f y * g (x - y)) (Ici 0) := by
  intro x₀ hx₀
  set M : ℝ := x₀ + 1
  have hM_pos : 0 < M := by linarith [mem_Ici.mp hx₀]
  obtain ⟨Bf, hBf⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hf.mono (fun _ hy ↦ hy.1) : ContinuousOn f (Icc 0 M))
  obtain ⟨Bg, hBg⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hg.mono (fun _ hy ↦ hy.1) : ContinuousOn g (Icc 0 M))
  set B : ℝ := max (max Bf Bg) 1
  have hB_pos : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hfb : ∀ y ∈ Icc 0 M, ‖f y‖ ≤ B := fun y hy ↦
    (hBf y hy).trans ((le_max_left Bf Bg).trans (le_max_left _ _))
  have hgb : ∀ y ∈ Icc 0 M, ‖g y‖ ≤ B := fun y hy ↦
    (hBg y hy).trans ((le_max_right Bf Bg).trans (le_max_left _ _))
  have huc : UniformContinuousOn g (Icc 0 M) :=
    isCompact_Icc.uniformContinuousOn_of_continuous (hg.mono fun _ hy ↦ hy.1)
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  obtain ⟨δ₁, hδ₁, hδ₁_spec⟩ := Metric.uniformContinuousOn_iff.mp huc
    (ε / (2 * (M + 1) * B)) (by positivity)
  set δ : ℝ := min (min δ₁ 1) (ε / (2 * B * B))
  have hδ_pos : 0 < δ := lt_min (lt_min hδ₁ zero_lt_one) (by positivity)
  have hdiff : ∀ ⦃a b : ℝ⦄, a ∈ Icc 0 M → b ∈ Icc 0 M → a ≤ b → b - a < δ →
      ‖(∫ y in (0 : ℝ)..b, f y * g (b - y)) - ∫ y in (0 : ℝ)..a, f y * g (a - y)‖ < ε := by
    intro a b ha hb hab hba
    have hi_ab := intervalIntegrable_mul_comp_sub_loc hf hg ha.1 hab le_rfl
    have hi_0a_b := intervalIntegrable_mul_comp_sub_loc hf hg le_rfl ha.1 hab
    have hi_0a_a := intervalIntegrable_mul_comp_sub_loc hf hg le_rfl ha.1 le_rfl
    rw [← intervalIntegral.integral_add_adjacent_intervals hi_0a_b hi_ab,
      add_sub_right_comm, ← intervalIntegral.integral_sub hi_0a_b hi_0a_a]
    have hnorm1 : ‖∫ y in (0 : ℝ)..a, (f y * g (b - y) - f y * g (a - y))‖ ≤
        (ε / (2 * (M + 1))) * |a - 0| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun y hy ↦ ?_
      rw [uIoc_of_le ha.1] at hy
      have hyM : y ∈ Icc 0 M := ⟨hy.1.le, hy.2.trans ha.2⟩
      have hbyM : b - y ∈ Icc 0 M := ⟨by linarith [hy.2], by linarith [hb.2, hy.1]⟩
      have hayM : a - y ∈ Icc 0 M := ⟨by linarith [hy.2], by linarith [ha.2, hy.1]⟩
      have hdist : dist (b - y) (a - y) < δ₁ := by
        rw [Real.dist_eq, show (b - y) - (a - y) = b - a by ring,
          abs_of_nonneg (sub_nonneg.mpr hab)]
        exact hba.trans_le ((min_le_left _ _).trans (min_le_left _ _))
      have hg_diff : ‖g (b - y) - g (a - y)‖ ≤ ε / (2 * (M + 1) * B) := by
        rw [← dist_eq_norm]; exact (hδ₁_spec _ hbyM _ hayM hdist).le
      calc ‖f y * g (b - y) - f y * g (a - y)‖
          = ‖f y‖ * ‖g (b - y) - g (a - y)‖ := by rw [← mul_sub, norm_mul]
        _ ≤ B * (ε / (2 * (M + 1) * B)) :=
            mul_le_mul (hfb y hyM) hg_diff (norm_nonneg _) hB_pos.le
        _ = ε / (2 * (M + 1)) := by field_simp [hB_pos.ne']
    have hnorm2 : ‖∫ y in a..b, f y * g (b - y)‖ ≤ (B * B) * |b - a| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun y hy ↦ ?_
      rw [uIoc_of_le hab] at hy
      have hyM : y ∈ Icc 0 M := ⟨ha.1.trans hy.1.le, hy.2.trans hb.2⟩
      have hbyM : b - y ∈ Icc 0 M := ⟨by linarith [hy.2], by linarith [hb.2, ha.1, hy.1]⟩
      rw [norm_mul]
      exact mul_le_mul (hfb y hyM) (hgb _ hbyM) (norm_nonneg _) hB_pos.le
    have h1_lt : (ε / (2 * (M + 1))) * |a - 0| < ε / 2 := by
      rw [sub_zero, abs_of_nonneg ha.1]
      have ha_lt : a < M + 1 := lt_of_le_of_lt ha.2 (lt_add_one M)
      calc (ε / (2 * (M + 1))) * a < (ε / (2 * (M + 1))) * (M + 1) :=
            mul_lt_mul_of_pos_left ha_lt (by positivity)
        _ = ε / 2 := by field_simp [(by linarith : M + 1 ≠ 0)]
    have h2_lt : (B * B) * |b - a| < ε / 2 := by
      rw [abs_of_nonneg (sub_nonneg.mpr hab)]
      calc (B * B) * (b - a) < (B * B) * (ε / (2 * B * B)) :=
            mul_lt_mul_of_pos_left (hba.trans_le (min_le_right _ _)) (by positivity)
        _ = ε / 2 := by field_simp [hB_pos.ne']
    exact (norm_add_le _ _).trans_lt (by linarith)
  refine ⟨δ, hδ_pos, fun x hx hxd ↦ ?_⟩
  rw [Real.dist_eq] at hxd ⊢
  have hxM : x ∈ Icc 0 M := ⟨hx, by
    have h1 : x - x₀ < 1 := (abs_lt.mp (hxd.trans_le
      ((min_le_left _ _).trans (min_le_right _ _)))).2
    linarith⟩
  have hx₀M : x₀ ∈ Icc 0 M := ⟨hx₀, by linarith⟩
  rcases le_total x₀ x with hle | hle
  · rw [← Real.norm_eq_abs]
    exact hdiff hx₀M hxM hle (by rwa [abs_of_nonneg (sub_nonneg.mpr hle)] at hxd)
  · rw [abs_sub_comm, ← Real.norm_eq_abs]
    exact hdiff hxM hx₀M hle (by rwa [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle)] at hxd)

private lemma laplace_conv_eq_loc {f g : ℝ → ℝ} (hf_zero : ∀ x < 0, f x = 0)
    (hg_zero : ∀ x < 0, g x = 0) (hf_nn : ∀ x, 0 ≤ f x) (hg_nn : ∀ x, 0 ≤ g x)
    (hf_cont : ContinuousOn f (Ici 0)) (hg_cont : ContinuousOn g (Ici 0)) {w : ℝ}
    (hf_int : IntegrableOn (fun y ↦ Real.exp (-w * y) * f y) (Ioi 0) volume)
    (hg_int : IntegrableOn (fun y ↦ Real.exp (-w * y) * g y) (Ioi 0) volume) :
    let C : ℝ → ℝ := fun x ↦ ∫ y in (0 : ℝ)..x, f y * g (x - y)
    IntegrableOn (fun x ↦ Real.exp (-w * x) * C x) (Ioi 0) volume ∧
      ∫ x in Ioi (0 : ℝ), Real.exp (-w * x) * C x =
        (∫ y in Ioi (0 : ℝ), Real.exp (-w * y) * f y) *
          (∫ z in Ioi (0 : ℝ), Real.exp (-w * z) * g z) := by
  intro C
  have hf_m : Measurable f := measurable_of_continuousOn_Ici_zero hf_zero hf_cont
  have hg_m : Measurable g := measurable_of_continuousOn_Ici_zero hg_zero hg_cont
  let H (x y : ℝ) : ℝ≥0∞ :=
    if y < x then ENNReal.ofReal (Real.exp (-w * x) * (f y * g (x - y))) else 0
  have hH_m : Measurable (Function.uncurry H) :=
    Measurable.ite (measurableSet_lt measurable_snd measurable_fst)
      (ENNReal.measurable_ofReal.comp
        ((by fun_prop : Measurable fun p : ℝ × ℝ ↦ Real.exp (-w * p.1)).mul
          ((hf_m.comp measurable_snd).mul (hg_m.comp (measurable_fst.sub measurable_snd)))))
      measurable_const
  have hlhs_x (x : ℝ) (hx : 0 < x) :
      ∫⁻ y in Ioi (0 : ℝ), H x y = ENNReal.ofReal (Real.exp (-w * x) * C x) := by
    have hind : (fun y ↦ H x y) = (Iio x).indicator
        (fun y ↦ ENNReal.ofReal (Real.exp (-w * x) * (f y * g (x - y)))) := by
      ext y; by_cases hy : y < x <;> simp [H, hy]
    have hIoo : Iio x ∩ Ioi (0 : ℝ) = Ioo 0 x := by ext y; simp [and_comm]
    have hi_Ioc : IntegrableOn (fun y ↦ Real.exp (-w * x) * (f y * g (x - y)))
        (Ioc 0 x) volume :=
      (intervalIntegrable_mul_comp_sub_loc hf_cont hg_cont le_rfl hx.le le_rfl).1.const_mul _
    rw [hind, setLIntegral_indicator measurableSet_Iio, hIoo,
      Measure.restrict_congr_set Ioo_ae_eq_Ioc,
      ← ofReal_integral_eq_lintegral_ofReal hi_Ioc
        (ae_of_all _ fun y ↦ mul_nonneg (Real.exp_nonneg _) (mul_nonneg (hf_nn y) (hg_nn _))),
      integral_const_mul, ← intervalIntegral.integral_of_le hx.le]
  have hIf : ∫⁻ y in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-w * y) * f y) =
      ENNReal.ofReal (∫ y in Ioi (0 : ℝ), Real.exp (-w * y) * f y) :=
    (ofReal_integral_eq_lintegral_ofReal hf_int
      (ae_of_all _ fun y ↦ mul_nonneg (Real.exp_nonneg _) (hf_nn y))).symm
  have hIg : ∫⁻ z in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-w * z) * g z) =
      ENNReal.ofReal (∫ z in Ioi (0 : ℝ), Real.exp (-w * z) * g z) :=
    (ofReal_integral_eq_lintegral_ofReal hg_int
      (ae_of_all _ fun z ↦ mul_nonneg (Real.exp_nonneg _) (hg_nn z))).symm
  have hrhs_y (y : ℝ) (hy : 0 < y) :
      ∫⁻ x in Ioi (0 : ℝ), H x y = ENNReal.ofReal (Real.exp (-w * y) * f y) *
        ∫⁻ z in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-w * z) * g z) := by
    have hind : (fun x ↦ H x y) = (Ioi y).indicator
        (fun x ↦ ENNReal.ofReal (Real.exp (-w * x) * (f y * g (x - y)))) := by
      ext x; by_cases hx : y < x <;> simp [H, hx]
    have hIoi : Ioi y ∩ Ioi (0 : ℝ) = Ioi y := inter_eq_left.mpr fun _ hx ↦ hy.trans hx
    rw [hind, setLIntegral_indicator measurableSet_Ioi, hIoi,
      ← lintegral_indicator measurableSet_Ioi, ← lintegral_add_left_eq_self _ y,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← lintegral_indicator measurableSet_Ioi]
    refine lintegral_congr fun z ↦ ?_
    by_cases hz : 0 < z
    · have hyz : y < y + z := lt_add_of_pos_right y hz
      simp only [Set.indicator_apply, mem_Ioi, hyz, hz, ↓reduceIte, add_sub_cancel_left]
      rw [← ENNReal.ofReal_mul (mul_nonneg (Real.exp_nonneg _) (hf_nn y))]
      congr 1
      rw [show -w * (y + z) = -w * y + -w * z by ring, Real.exp_add]; ring
    · have hyz : ¬ y < y + z := by linarith
      simp [hyz, hz]
  have hlin_eq : ∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-w * x) * C x) =
      ENNReal.ofReal ((∫ y in Ioi (0 : ℝ), Real.exp (-w * y) * f y) *
        (∫ z in Ioi (0 : ℝ), Real.exp (-w * z) * g z)) := by
    rw [← setLIntegral_congr_fun measurableSet_Ioi hlhs_x,
      lintegral_lintegral_swap hH_m.aemeasurable,
      setLIntegral_congr_fun measurableSet_Ioi hrhs_y,
      lintegral_mul_const' _ _ (hIg ▸ ENNReal.ofReal_ne_top), hIf, hIg,
      ← ENNReal.ofReal_mul (setIntegral_nonneg measurableSet_Ioi fun _ _ ↦
        mul_nonneg (Real.exp_nonneg _) (hf_nn _))]
  have hC_nn : ∀ x ∈ Ioi (0 : ℝ), 0 ≤ Real.exp (-w * x) * C x := fun x hx ↦
    mul_nonneg (Real.exp_nonneg _)
      (intervalIntegral.integral_nonneg hx.out.le fun y _ ↦ mul_nonneg (hf_nn y) (hg_nn _))
  have hC_meas : AEStronglyMeasurable (fun x ↦ Real.exp (-w * x) * C x)
      (volume.restrict (Ioi (0 : ℝ))) :=
    ((Continuous.continuousOn (by fun_prop)).mul
      ((continuousOn_conv_Ici_loc hf_cont hg_cont).mono Ioi_subset_Ici_self)).aestronglyMeasurable
      measurableSet_Ioi
  have hC_int : IntegrableOn (fun x ↦ Real.exp (-w * x) * C x) (Ioi 0) volume := by
    refine ⟨hC_meas, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx; exact hC_nn x hx), hlin_eq]
    exact ENNReal.ofReal_lt_top
  refine ⟨hC_int, (ENNReal.ofReal_eq_ofReal_iff
    (setIntegral_nonneg measurableSet_Ioi hC_nn)
    (mul_nonneg (setIntegral_nonneg measurableSet_Ioi fun _ _ ↦
        mul_nonneg (Real.exp_nonneg _) (hf_nn _))
      (setIntegral_nonneg measurableSet_Ioi fun _ _ ↦
        mul_nonneg (Real.exp_nonneg _) (hg_nn _)))).mp ?_⟩
  rw [ofReal_integral_eq_lintegral_ofReal hC_int (by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx; exact hC_nn x hx), hlin_eq]

private lemma canonicalScaleFunction_renewal_of_lt {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {L : ℝ → Ω → ℝ} {ψ : ℝ → ℝ} (h : HasLaplaceExponent P L ψ)
    (htop : Tendsto ψ atTop atTop) {r s x : ℝ} (hr : 0 < r) (hrs : r < s) (hx : 0 ≤ x) :
    canonicalScaleFunction P L ψ s x =
      canonicalScaleFunction P L ψ r x +
        (s - r) * ∫ y in (0 : ℝ)..x,
          canonicalScaleFunction P L ψ r y * canonicalScaleFunction P L ψ s (x - y) := by
  have hs : 0 < s := hr.trans hrs
  set Wr := canonicalScaleFunction P L ψ r
  set Ws := canonicalScaleFunction P L ψ s
  have hWr : IsScaleFunction ψ r Wr := isScaleFunction_canonicalScaleFunction h htop hr
  have hWs : IsScaleFunction ψ s Ws := isScaleFunction_canonicalScaleFunction h htop hs
  let C (t : ℝ) : ℝ := ∫ y in (0 : ℝ)..t, Wr y * Ws (t - y)
  let R (t : ℝ) : ℝ := Wr t + (s - r) * C t
  have hR_cont : ContinuousOn R (Ici 0) :=
    hWr.continuousOn.add
      (continuousOn_const.mul (continuousOn_conv_Ici_loc hWr.continuousOn hWs.continuousOn))
  have hΦ_lt : laplaceRightInverse ψ r < laplaceRightInverse ψ s :=
    laplaceRightInverse_strictMono h.continuousOn_psi h.psi_zero htop hr.le hs.le hrs
  have hlap_R : ∀ w > laplaceRightInverse ψ s,
      IntegrableOn (fun t ↦ Real.exp (-w * t) * R t) (Ioi 0) volume ∧
        ∫ t in Ioi (0 : ℝ), Real.exp (-w * t) * R t = (ψ w - s)⁻¹ := by
    intro w hw
    have hwr : laplaceRightInverse ψ r < w := hΦ_lt.trans hw
    have hψ_gt : s < ψ w := psi_gt_of_gt_laplaceRightInverse h.psi_zero htop hs.le hw
    have hconv := laplace_conv_eq_loc (fun _ ht ↦ hWr.eq_zero_of_neg ht)
      (fun _ ht ↦ hWs.eq_zero_of_neg ht) hWr.nonneg hWs.nonneg hWr.continuousOn hWs.continuousOn
      (hWr.integrableOn_exp_mul hwr) (hWs.integrableOn_exp_mul hw)
    have hsplit : (fun t ↦ Real.exp (-w * t) * R t) =
        fun t ↦ Real.exp (-w * t) * Wr t + (s - r) * (Real.exp (-w * t) * C t) := by
      ext t; dsimp only [R]; ring
    have hint_R : IntegrableOn (fun t ↦ Real.exp (-w * t) * R t) (Ioi 0) volume := by
      rw [hsplit]
      exact (hWr.integrableOn_exp_mul hwr).add (hconv.1.const_mul _)
    refine ⟨hint_R, ?_⟩
    rw [hsplit, integral_add (hWr.integrableOn_exp_mul hwr) (hconv.1.const_mul _),
      integral_const_mul, hconv.2, hWr.integral_exp_mul hwr, hWs.integral_exp_mul hw]
    have hψr_ne : ψ w - r ≠ 0 := (sub_pos.mpr (hrs.trans hψ_gt)).ne'
    have hψs_ne : ψ w - s ≠ 0 := (sub_pos.mpr hψ_gt).ne'
    field_simp [hψr_ne, hψs_ne]
    ring
  set s₀ : ℝ := laplaceRightInverse ψ s + 1
  have hs₀ : laplaceRightInverse ψ s < s₀ := lt_add_one _
  have hneg : ∀ (f : ℝ → ℝ) (u : ℝ),
      (fun t : ℝ ↦ Real.exp (-(u * t)) * f t) = fun t ↦ Real.exp (-u * t) * f t := fun _ _ ↦ by
    ext t; simp [neg_mul]
  have hEqOn : EqOn Ws R (Ioi 0) :=
    eq_of_laplace_eq_of_continuousOn
      (hWs.continuousOn.mono Ioi_subset_Ici_self)
      (hR_cont.mono Ioi_subset_Ici_self)
      (by simpa only [hneg] using hWs.integrableOn_exp_mul hs₀)
      (by simpa only [hneg] using (hlap_R s₀ hs₀).1)
      fun u hu ↦ by
        have hlt : laplaceRightInverse ψ s < u := hs₀.trans_le hu
        simpa only [hneg] using (hWs.integral_exp_mul hlt).trans (hlap_R u hlt).2.symm
  rcases eq_or_lt_of_le hx with rfl | hpos
  · have htW : Tendsto Ws (𝓝[>] (0 : ℝ)) (𝓝 (Ws 0)) :=
      (hWs.continuousOn 0 self_mem_Ici).mono_left (nhdsWithin_mono 0 Ioi_subset_Ici_self)
    have htR : Tendsto R (𝓝[>] (0 : ℝ)) (𝓝 (R 0)) :=
      (hR_cont 0 self_mem_Ici).mono_left (nhdsWithin_mono 0 Ioi_subset_Ici_self)
    exact tendsto_nhds_unique htW (htR.congr' (eventually_nhdsWithin_of_forall fun _ hy ↦
      (hEqOn hy).symm))
  · exact hEqOn hpos

private lemma canonicalScaleFunction_mono_rate {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {L : ℝ → Ω → ℝ} {ψ : ℝ → ℝ} (h : HasLaplaceExponent P L ψ)
    (htop : Tendsto ψ atTop atTop) {r s : ℝ} (hr : 0 < r) (hrs : r ≤ s) (x : ℝ) :
    canonicalScaleFunction P L ψ r x ≤ canonicalScaleFunction P L ψ s x := by
  rcases eq_or_lt_of_le hrs with rfl | hlt
  · exact le_rfl
  · rcases lt_or_ge x 0 with hx | hx
    · simp [canonicalScaleFunction_of_neg _ _ _ _ hx]
    · rw [canonicalScaleFunction_renewal_of_lt h htop hr hlt hx]
      refine le_add_of_nonneg_right (mul_nonneg (sub_pos.mpr hlt).le
        (intervalIntegral.integral_nonneg hx fun y _ ↦ ?_))
      exact mul_nonneg (canonicalScaleFunction_nonneg h htop hr y)
        (canonicalScaleFunction_nonneg h htop (hr.trans hlt) (x - y))

private lemma canonicalScaleFunction_sub_le_of_le_one {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {L : ℝ → Ω → ℝ} {ψ : ℝ → ℝ} (h : HasLaplaceExponent P L ψ)
    (htop : Tendsto ψ atTop atTop) {r s M x : ℝ} (hr : 0 < r) (hrs : r ≤ s) (hs1 : s ≤ 1)
    (hx0 : 0 ≤ x) (hxM : x ≤ M) :
    canonicalScaleFunction P L ψ s x - canonicalScaleFunction P L ψ r x ≤
      (s - r) * M * (canonicalScaleFunction P L ψ 1 M) ^ 2 := by
  rcases eq_or_lt_of_le hrs with rfl | hlt
  · simp
  · have hM : 0 ≤ M := hx0.trans hxM
    rw [canonicalScaleFunction_renewal_of_lt h htop hr hlt hx0, add_sub_cancel_left]
    have hmono1 := monotoneOn_canonicalScaleFunction h htop one_pos
    have hint_le : ∫ y in (0 : ℝ)..x,
        canonicalScaleFunction P L ψ r y * canonicalScaleFunction P L ψ s (x - y) ≤
          x * (canonicalScaleFunction P L ψ 1 M) ^ 2 := by
      have hi : IntervalIntegrable (fun y ↦ canonicalScaleFunction P L ψ r y *
          canonicalScaleFunction P L ψ s (x - y)) volume 0 x :=
        intervalIntegrable_mul_comp_sub_loc
          (isScaleFunction_canonicalScaleFunction h htop hr).continuousOn
          (isScaleFunction_canonicalScaleFunction h htop (hr.trans hlt)).continuousOn
          le_rfl hx0 le_rfl
      refine (intervalIntegral.integral_mono_on hx0 hi
        (intervalIntegrable_const (c := (canonicalScaleFunction P L ψ 1 M) ^ 2))
        fun y hy ↦ ?_).trans_eq (by simp)
      have hr_le : canonicalScaleFunction P L ψ r y ≤ canonicalScaleFunction P L ψ 1 M :=
        (canonicalScaleFunction_mono_rate h htop hr (hlt.le.trans hs1) y).trans
          (hmono1 hy.1 hM (hy.2.trans hxM))
      have hs_le : canonicalScaleFunction P L ψ s (x - y) ≤ canonicalScaleFunction P L ψ 1 M :=
        (canonicalScaleFunction_mono_rate h htop (hr.trans hlt) hs1 (x - y)).trans
          (hmono1 (sub_nonneg.mpr hy.2) hM (by linarith [hy.1]))
      rw [sq]
      exact mul_le_mul hr_le hs_le (canonicalScaleFunction_nonneg h htop (hr.trans hlt) _)
        (canonicalScaleFunction_nonneg h htop one_pos M)
    have hmul := mul_le_mul_of_nonneg_left hint_le (sub_pos.mpr hlt).le
    have hMx : x * (canonicalScaleFunction P L ψ 1 M) ^ 2 ≤
        M * (canonicalScaleFunction P L ψ 1 M) ^ 2 :=
      mul_le_mul_of_nonneg_right hxM (sq_nonneg _)
    nlinarith [sub_pos.mpr hlt]

/-- Unconditional existence of a `0`-scale function `W₀` for any spectrally negative Lévy
process whose Laplace exponent diverges at `+∞`. -/
theorem exists_isScaleFunction_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {L : ℝ → Ω → ℝ} {ψ : ℝ → ℝ} (h : HasLaplaceExponent P L ψ)
    (htop : Tendsto ψ atTop atTop) :
    ∃ W₀ : ℝ → ℝ, IsScaleFunction ψ 0 W₀ := by
  let rSeq (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  have hr_pos (n : ℕ) : 0 < rSeq n := by positivity
  have hr_le_one (n : ℕ) : rSeq n ≤ 1 := by
    rw [div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hr_anti : Antitone rSeq := fun m n hmn ↦
    one_div_le_one_div_of_le (by positivity) (by gcongr)
  let Wn (n : ℕ) (x : ℝ) : ℝ := canonicalScaleFunction P L ψ (rSeq n) x
  have hWn_anti (x : ℝ) : Antitone (fun n ↦ Wn n x) := fun m n hmn ↦
    canonicalScaleFunction_mono_rate h htop (hr_pos n) (hr_anti hmn) x
  have hWn_bdd (x : ℝ) : BddBelow (range (fun n ↦ Wn n x)) :=
    ⟨0, by rintro _ ⟨n, rfl⟩; exact canonicalScaleFunction_nonneg h htop (hr_pos n) x⟩
  let W₀ (x : ℝ) : ℝ := ⨅ n : ℕ, Wn n x
  have hW₀_lim (x : ℝ) : Tendsto (fun n ↦ Wn n x) atTop (𝓝 (W₀ x)) :=
    tendsto_atTop_ciInf (hWn_anti x) (hWn_bdd x)
  have hW₀_neg : ∀ x < 0, W₀ x = 0 := fun x hx ↦ by
    have h0 : (fun n ↦ Wn n x) = fun _ ↦ (0 : ℝ) := funext fun n ↦
      canonicalScaleFunction_of_neg P L ψ (rSeq n) hx
    exact tendsto_nhds_unique (hW₀_lim x) (h0 ▸ tendsto_const_nhds)
  have hW₀_nn : ∀ x ≥ 0, 0 ≤ W₀ x := fun x _ ↦
    le_ciInf fun n ↦ canonicalScaleFunction_nonneg h htop (hr_pos n) x
  have hW₀_cont : ContinuousOn W₀ (Ici 0) := by
    intro x hx
    set M : ℝ := x + 1
    have hM_nn : 0 ≤ M := by linarith [mem_Ici.mp hx]
    have huni : TendstoUniformlyOn Wn W₀ atTop (Icc 0 M) := by
      rw [Metric.tendstoUniformlyOn_iff]
      intro ε hε
      set C : ℝ := (canonicalScaleFunction P L ψ 1 M) ^ 2
      have hC_nn : 0 ≤ C := sq_nonneg _
      have hr0 : Tendsto rSeq atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      filter_upwards [hr0.eventually (Iio_mem_nhds
        (show (0 : ℝ) < ε / (M * C + 1) by positivity))] with n hn y hy
      have hbound (m : ℕ) (hm : n ≤ m) :
          0 ≤ Wn n y - Wn m y ∧ Wn n y - Wn m y ≤ rSeq n * M * C := by
        refine ⟨sub_nonneg.mpr (hWn_anti y hm), ?_⟩
        calc Wn n y - Wn m y
            ≤ (rSeq n - rSeq m) * M * C :=
              canonicalScaleFunction_sub_le_of_le_one h htop (hr_pos m) (hr_anti hm)
                (hr_le_one n) hy.1 hy.2
          _ ≤ rSeq n * M * C := by
              have hrm : 0 ≤ rSeq m := (hr_pos m).le
              nlinarith [mul_nonneg hM_nn hC_nn]
      have hlim_sub : Tendsto (fun m ↦ Wn n y - Wn m y) atTop (𝓝 (Wn n y - W₀ y)) :=
        tendsto_const_nhds.sub (hW₀_lim y)
      have h0_le : 0 ≤ Wn n y - W₀ y := ge_of_tendsto hlim_sub
        (eventually_atTop.mpr ⟨n, fun m hm ↦ (hbound m hm).1⟩)
      have hle_bd : Wn n y - W₀ y ≤ rSeq n * M * C := le_of_tendsto hlim_sub
        (eventually_atTop.mpr ⟨n, fun m hm ↦ (hbound m hm).2⟩)
      rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg h0_le]
      have h1 : rSeq n < ε / (M * C + 1) := hn
      rw [lt_div_iff₀ (by positivity)] at h1
      have hrn_nn : 0 ≤ rSeq n := (hr_pos n).le
      nlinarith
    have hcont_Icc : ContinuousOn W₀ (Icc 0 M) :=
      huni.continuousOn (eventually_atTop.mpr ⟨0, fun n _ ↦
        (isScaleFunction_canonicalScaleFunction h htop (hr_pos n)).continuousOn.mono
          (show Icc (0 : ℝ) M ⊆ Ici 0 from fun _ hy ↦ hy.1)⟩).frequently
    refine (hcont_Icc x ⟨hx, by linarith⟩).mono_of_mem_nhdsWithin ?_
    exact mem_nhdsWithin.mpr ⟨Ioo (-1) M, isOpen_Ioo, ⟨by linarith [mem_Ici.mp hx], by linarith⟩,
      fun y ⟨hy1, hy2⟩ ↦ ⟨hy2, hy1.2.le⟩⟩
  refine ⟨W₀, le_rfl, hW₀_neg, hW₀_nn, hW₀_cont, fun w hw ↦ ?_⟩
  have hΦ_cont := (continuousOn_laplaceRightInverse h.convexOn_psi h.continuousOn_psi
    h.psi_zero htop 0 self_mem_Ici).tendsto
  have hΦ_ev : ∀ᶠ r in 𝓝[Ici (0 : ℝ)] 0, laplaceRightInverse ψ r < w :=
    hΦ_cont (Iio_mem_nhds hw)
  have hr0 : Tendsto rSeq atTop (𝓝[Ici (0 : ℝ)] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
      Eventually.of_forall fun n ↦ (hr_pos n).le⟩
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hr0.eventually hΦ_ev)
  have hWN_scale : IsScaleFunction ψ (rSeq N) (Wn N) :=
    isScaleFunction_canonicalScaleFunction h htop (hr_pos N)
  have hWN_int := hWN_scale.integrableOn_exp_mul (hN N le_rfl)
  have hint_W₀ : IntegrableOn (fun y ↦ Real.exp (-w * y) * W₀ y) (Ioi 0) volume := by
    refine hWN_int.mono' ?_ ?_
    · exact ((Continuous.continuousOn (by fun_prop)).mul
        (hW₀_cont.mono Ioi_subset_Ici_self)).aestronglyMeasurable measurableSet_Ioi
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with y (hy : 0 < y)
      have h0 : 0 ≤ W₀ y := hW₀_nn y hy.le
      have hle : W₀ y ≤ Wn N y := ciInf_le (hWn_bdd y) N
      rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_nonneg _) h0)]
      exact mul_le_mul_of_nonneg_left hle (Real.exp_nonneg _)
  refine ⟨hint_W₀, ?_⟩
  have hlim_int : Tendsto (fun k ↦ ∫ y in Ioi (0 : ℝ), Real.exp (-w * y) * Wn (k + N) y)
      atTop (𝓝 (∫ y in Ioi (0 : ℝ), Real.exp (-w * y) * W₀ y)) := by
    refine tendsto_integral_of_dominated_convergence (fun y ↦ Real.exp (-w * y) * Wn N y)
      (fun k ↦ ((Continuous.continuousOn (by fun_prop)).mul
        ((isScaleFunction_canonicalScaleFunction h htop (hr_pos (k + N))).continuousOn.mono
          Ioi_subset_Ici_self)).aestronglyMeasurable measurableSet_Ioi)
      hWN_int (fun k ↦ ?_) ?_
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with y (hy : 0 < y)
      have h0 : 0 ≤ Wn (k + N) y := canonicalScaleFunction_nonneg h htop (hr_pos (k + N)) y
      rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_nonneg _) h0)]
      exact mul_le_mul_of_nonneg_left (hWn_anti y (Nat.le_add_left N k)) (Real.exp_nonneg _)
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with y _
      exact tendsto_const_nhds.mul ((hW₀_lim y).comp (tendsto_add_atTop_nat N))
  have hlim_val : Tendsto (fun k ↦ (ψ w - rSeq (k + N))⁻¹) atTop (𝓝 (ψ w - 0)⁻¹) := by
    have hψ_gt : 0 < ψ w := psi_gt_of_gt_laplaceRightInverse h.psi_zero htop le_rfl hw
    have hr_sub : Tendsto (fun k ↦ ψ w - rSeq (k + N)) atTop (𝓝 (ψ w - 0)) :=
      tendsto_const_nhds.sub (tendsto_one_div_add_atTop_nhds_zero_nat.comp
        (tendsto_add_atTop_nat N))
    exact hr_sub.inv₀ (by simpa using hψ_gt.ne')
  have hEqk : ∀ k : ℕ, ∫ y in Ioi (0 : ℝ), Real.exp (-w * y) * Wn (k + N) y =
      (ψ w - rSeq (k + N))⁻¹ := fun k ↦
    (isScaleFunction_canonicalScaleFunction h htop (hr_pos (k + N))).integral_exp_mul
      (hN (k + N) (Nat.le_add_left N k))
  simpa only [sub_zero] using
    tendsto_nhds_unique hlim_int (hlim_val.congr fun k ↦ (hEqk k).symm)

/-- **Existence of a concrete bounded-variation ME Lévy process (`eqnXTrajectories`, `σ = 0`)**:
for any `d > 0`, `λ > 0`, and matrix-exponential representation `(α, T, t)`, there exists a
probability space `(Ω, P)` and spectrally negative Lévy process `X` with Laplace exponent
`meLaplaceExponent d 0 lam α T t`, admitting a `q`-scale function `W` for every `q ≥ 0` (which
coincides with `canonicalScaleFunction` whenever `q > 0`). -/
theorem exists_meLevyProcess_bv {ι : Type*} [Fintype ι] [DecidableEq ι]
    {d lam : ℝ} (hd : 0 < d) (hlam : 0 < lam)
    {α : ι → ℝ} {T : Matrix ι ι ℝ} {t : ι → ℝ} (hME : IsMatrixExponentialRep α T t) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (X : ℝ → Ω → ℝ),
      IsProbabilityMeasure P ∧
      HasLaplaceExponent P X (meLaplaceExponent d 0 lam α T t) ∧
      ∀ ⦃q : ℝ⦄, 0 ≤ q →
        ∃ W : ℝ → ℝ, IsScaleFunction (meLaplaceExponent d 0 lam α T t) q W ∧
          (0 < q → W = canonicalScaleFunction P X (meLaplaceExponent d 0 lam α T t) q) := by
  let Q : Measure ℝ := ENNReal.ofReal lam • matrixExpMeasure α T t
  have hQ : IsSubordinatorLevyMeasure Q := isSubordinatorLevyMeasure_smul_matrixExpMeasure lam hME
  have : SigmaFinite Q := sigmaFinite_of_isLevyMeasure hQ.1.1
  let P : Measure (Measure (ℝ × ℝ)) := ((volume.restrict (Ioi (0 : ℝ))).prod Q).poissonLaw
  let X : ℝ → Measure (ℝ × ℝ) → ℝ := fun s ω ↦ d * s - prmSubordinator Q s ω
  have hsub := hasZeroDriftSubordinatorLaw_prmSubordinator hQ
  have hraw := hasLaplaceExponent_drift_sub_of_hasZeroDriftSubordinatorLaw hsub d
  have hψ_eq : ∀ w ≥ (0 : ℝ),
      d * w - ∫ x in Ioi (0 : ℝ), (1 - Real.exp (-w * x)) ∂Q =
        meLaplaceExponent d 0 lam α T t w := fun w hw ↦ by
    rw [meLaplaceExponent_apply]
    have hi := integral_Ioi_one_sub_exp_smul_matrixExpMeasure hlam hME hw
    dsimp only [Q]
    linarith
  have hX : HasLaplaceExponent P X (meLaplaceExponent d 0 lam α T t) := by
    rw [hasLaplaceExponent_iff] at hraw ⊢
    refine ⟨hraw.1, fun s hs w hw ↦ ?_⟩
    obtain ⟨hint, heq⟩ := hraw.2 hs hw
    exact ⟨hint, heq.trans (by rw [hψ_eq w hw])⟩
  have htop : Tendsto (meLaplaceExponent d 0 lam α T t) atTop atTop :=
    tendsto_meLaplaceExponent_atTop (Or.inl ⟨rfl, hd⟩) lam α T t
  refine ⟨Measure (ℝ × ℝ), inferInstance, P, X, hX.isProbabilityMeasure, hX, fun q hq ↦ ?_⟩
  rcases eq_or_lt_of_le hq with rfl | hq_pos
  · obtain ⟨W₀, hW₀⟩ := exists_isScaleFunction_zero hX htop
    exact ⟨W₀, hW₀, fun h0 ↦ absurd h0 (lt_irrefl 0)⟩
  · exact ⟨canonicalScaleFunction P X (meLaplaceExponent d 0 lam α T t) q,
      isScaleFunction_canonicalScaleFunction hX htop hq_pos, fun _ ↦ rfl⟩

/-- **Existence of a concrete unbounded-variation ME Lévy process (`eqnXTrajectories`, `σ > 0`)**:
for any `d ∈ ℝ`, `σ > 0`, `λ > 0`, and matrix-exponential representation `(α, T, t)`, there exists
a probability space `(Ω, P)` and spectrally negative Lévy process `X` (realized on the product of
canonical Wiener space and the PRM subordinator space) with Laplace exponent
`meLaplaceExponent d σ lam α T t`, admitting a `q`-scale function `W` for every `q ≥ 0` (which
coincides with `canonicalScaleFunction` whenever `q > 0`). -/
theorem exists_meLevyProcess_uv {ι : Type*} [Fintype ι] [DecidableEq ι]
    (d : ℝ) {σ lam : ℝ} (hσ : 0 < σ) (hlam : 0 < lam)
    {α : ι → ℝ} {T : Matrix ι ι ℝ} {t : ι → ℝ} (hME : IsMatrixExponentialRep α T t) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (X : ℝ → Ω → ℝ),
      IsProbabilityMeasure P ∧
      HasLaplaceExponent P X (meLaplaceExponent d σ lam α T t) ∧
      ∀ ⦃q : ℝ⦄, 0 ≤ q →
        ∃ W : ℝ → ℝ, IsScaleFunction (meLaplaceExponent d σ lam α T t) q W ∧
          (0 < q → W = canonicalScaleFunction P X (meLaplaceExponent d σ lam α T t) q) := by
  let Q : Measure ℝ := ENNReal.ofReal lam • matrixExpMeasure α T t
  have hQ : IsSubordinatorLevyMeasure Q := isSubordinatorLevyMeasure_smul_matrixExpMeasure lam hME
  have : SigmaFinite Q := sigmaFinite_of_isLevyMeasure hQ.1.1
  let P₁ : Measure (ℕ → C(unitInterval, ℝ)) := stdWienerInfinitePi
  let P₂ : Measure (Measure (ℝ × ℝ)) := ((volume.restrict (Ioi (0 : ℝ))).prod Q).poissonLaw
  let L₁ : ℝ → (ℕ → C(unitInterval, ℝ)) → ℝ := driftedBrownianReal d σ gluedWienerProcess
  let L₂ : ℝ → Measure (ℝ × ℝ) → ℝ := fun s ω ↦ 0 * s - prmSubordinator Q s ω
  have h₁ : HasLaplaceExponent P₁ L₁ (fun w ↦ d * w + (1 / 2) * σ ^ 2 * w ^ 2) :=
    isBrownianReal_gluedWienerProcess.hasLaplaceExponent_driftedBrownianReal
      measurable_gluedWienerProcess continuous_gluedWienerProcess gluedWienerProcess_zero d σ
  have h₂_raw := hasLaplaceExponent_drift_sub_of_hasZeroDriftSubordinatorLaw
    (hasZeroDriftSubordinatorLaw_prmSubordinator hQ) 0
  have hsum := hasLaplaceExponent_prod_add h₁ h₂_raw
  have hψ_eq : ∀ w ≥ (0 : ℝ),
      (d * w + (1 / 2) * σ ^ 2 * w ^ 2) +
        (0 * w - ∫ x in Ioi (0 : ℝ), (1 - Real.exp (-w * x)) ∂Q) =
        meLaplaceExponent d σ lam α T t w := fun w hw ↦ by
    rw [meLaplaceExponent_apply]
    have hi := integral_Ioi_one_sub_exp_smul_matrixExpMeasure hlam hME hw
    dsimp only [Q]
    linarith
  have hX : HasLaplaceExponent (P₁.prod P₂) (fun s p ↦ L₁ s p.1 + L₂ s p.2)
      (meLaplaceExponent d σ lam α T t) := by
    rw [hasLaplaceExponent_iff] at hsum ⊢
    refine ⟨hsum.1, fun s hs w hw ↦ ?_⟩
    obtain ⟨hint, heq⟩ := hsum.2 hs hw
    exact ⟨hint, heq.trans (by rw [hψ_eq w hw])⟩
  have htop : Tendsto (meLaplaceExponent d σ lam α T t) atTop atTop :=
    tendsto_meLaplaceExponent_atTop (Or.inr hσ.ne') lam α T t
  refine ⟨(ℕ → C(unitInterval, ℝ)) × Measure (ℝ × ℝ), inferInstance, P₁.prod P₂,
    fun s p ↦ L₁ s p.1 + L₂ s p.2, hX.isProbabilityMeasure, hX, fun q hq ↦ ?_⟩
  rcases eq_or_lt_of_le hq with rfl | hq_pos
  · obtain ⟨W₀, hW₀⟩ := exists_isScaleFunction_zero hX htop
    exact ⟨W₀, hW₀, fun h0 ↦ absurd h0 (lt_irrefl 0)⟩
  · exact ⟨canonicalScaleFunction (P₁.prod P₂) (fun s p ↦ L₁ s p.1 + L₂ s p.2)
        (meLaplaceExponent d σ lam α T t) q,
      isScaleFunction_canonicalScaleFunction hX htop hq_pos, fun _ ↦ rfl⟩

end Papers.arxiv_2604_08889
