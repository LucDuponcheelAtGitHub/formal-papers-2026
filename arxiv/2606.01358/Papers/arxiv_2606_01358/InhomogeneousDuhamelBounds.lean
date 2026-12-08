module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pierre Germain, Joonhyun La, Angeliki
   Menegaki, "A review on the kinetic theory of oscillator chains", arXiv:2606.01358 (v1),
   https://arxiv.org/abs/2606.01358. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_01358.Prerequisites.Analysis.PDE.PhononBoltzmann
public import Papers.arxiv_2606_01358.InhomogeneousDispersiveEstimates
public import Papers.arxiv_2606_01358.WeightedCollisionBounds

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Integral.Prod
import Papers.arxiv_2606_01358.CollisionalInvariants
import Papers.arxiv_2606_01358.LinearizedOperator
import Papers.arxiv_2606_01358.LinearizedOperatorL2

/-!
# Space-Time Dispersive Norm, Trilinear Duhamel Bounds, and Clean Initial Representative

Formalizes the four-component space-time dispersive norm `InhomDispBound`, the trilinear Duhamel
operator `duhamelTril`, its telescoping decomposition `duhamelTril_diag_sub`, the closed trilinear
Duhamel estimate `inhomDispBound_duhamelTril` with $\sqrt{1 + T}$ growth, and the clean measurable
initial-data representative `exists_clean_initial_rep` for unconditional $\varepsilon^{-4}$-lifespan
local well-posedness of the spatially inhomogeneous kinetic FPUT equation (Section 8.1, Theorem 9
of Pierre Germain, Joonhyun La, and Angeliki Menegaki, *A review on the kinetic theory of
oscillator chains*, `arXiv:2606.01358v1`) under standard Lean axioms.
-/

public section
noncomputable section

open Set Filter Topology MeasureTheory PhononBoltzmann
open scoped ENNReal NNReal

namespace Papers.arxiv_2606_01358

private abbrev Torus := AddCircle (2 * Real.pi)
local notation "μB" => brillouinMeasure
local instance instFactTwoPiPosInhomDuh : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
local instance instFactOneLeTwoInhomDuh : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

/-! ### 4. Spacetime Dispersive Norm `InhomDispBound`, `duhamelTril`, and Clean Initial Rep -/

section SpacetimeDuhamel

/-- Four-component space-time dispersive norm bound on $[0, T]$ for the inhomogeneous kinetic FPUT
iteration. -/
def InhomDispBound (T : ℝ) (u : ℝ → ℝ → AddCircle (2 * Real.pi) → ℝ) (R : ℝ) : Prop :=
  0 ≤ R ∧
    Measurable (fun q : ℝ × ℝ × AddCircle (2 * Real.pi) ↦ u q.1 q.2.1 q.2.2) ∧
    (∀ t ∈ Icc 0 T, ∀ x ξ, fputDispersion ξ ^ (1 / 2 : ℝ) * |u t x ξ| ≤ R) ∧
    (∀ t ∈ Icc 0 T,
      ∫⁻ p : ℝ × AddCircle (2 * Real.pi), ‖u t p.1 p.2‖ₑ ∂(volume.prod brillouinMeasure) ≤
        ENNReal.ofReal R) ∧
    (∀ t ∈ Icc 0 T,
      ENNReal.ofReal ((1 + t) ^ (1 / 2 : ℝ)) *
        eLpNorm (fun x : ℝ ↦ dispHalfL1 (u t x)) 2 volume ≤ ENNReal.ofReal R) ∧
    (∀ t ∈ Icc 0 T, ∀ x : ℝ,
      ENNReal.ofReal ((1 + t) ^ (1 / 2 : ℝ)) * dispHalfL1 (u t x) ≤ ENNReal.ofReal R)

theorem inhomDispBound_def (T : ℝ) (u : ℝ → ℝ → AddCircle (2 * Real.pi) → ℝ) (R : ℝ) :
    InhomDispBound T u R ↔
      0 ≤ R ∧
        Measurable (fun q : ℝ × ℝ × AddCircle (2 * Real.pi) ↦ u q.1 q.2.1 q.2.2) ∧
        (∀ t ∈ Icc 0 T, ∀ x ξ, fputDispersion ξ ^ (1 / 2 : ℝ) * |u t x ξ| ≤ R) ∧
        (∀ t ∈ Icc 0 T,
          ∫⁻ p : ℝ × AddCircle (2 * Real.pi), ‖u t p.1 p.2‖ₑ ∂(volume.prod brillouinMeasure) ≤
            ENNReal.ofReal R) ∧
        (∀ t ∈ Icc 0 T,
          ENNReal.ofReal ((1 + t) ^ (1 / 2 : ℝ)) *
            eLpNorm (fun x : ℝ ↦ dispHalfL1 (u t x)) 2 volume ≤ ENNReal.ofReal R) ∧
        (∀ t ∈ Icc 0 T, ∀ x : ℝ,
          ENNReal.ofReal ((1 + t) ^ (1 / 2 : ℝ)) * dispHalfL1 (u t x) ≤ ENNReal.ofReal R) :=
  Iff.rfl

private lemma measurable_dispHalfL1_slice {u : ℝ → ℝ → Torus → ℝ}
    (hu : Measurable (fun q : ℝ × ℝ × Torus ↦ u q.1 q.2.1 q.2.2)) (t : ℝ) :
    Measurable (fun x : ℝ ↦ dispHalfL1 (u t x)) := by
  have hm : Measurable (fun p : ℝ × Torus ↦
      ENNReal.ofReal (fputDispersion p.2 ^ (1 / 2 : ℝ)) * ‖u t p.1 p.2‖ₑ) :=
    (ENNReal.measurable_ofReal.comp
      ((measurable_fputDispersion.comp measurable_snd).pow_const (1 / 2 : ℝ))).mul
      ((hu.comp (measurable_const.prodMk (measurable_fst.prodMk measurable_snd))).eNorm)
  rw [show (fun x : ℝ ↦ dispHalfL1 (u t x)) = fun x ↦
      ∫⁻ ξ : Torus, ENNReal.ofReal (fputDispersion ξ ^ (1 / 2 : ℝ)) * ‖u t x ξ‖ₑ ∂μB from
    funext fun _ ↦ dispHalfL1_def _]
  exact hm.lintegral_prod_right'

private lemma eLpNorm_two_add_le_ennreal {f g : ℝ → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g) :
    eLpNorm (fun x ↦ f x + g x) 2 volume ≤ eLpNorm f 2 volume + eLpNorm g 2 volume := by
  have hfg : Measurable (fun x ↦ f x + g x) := hf.add hg
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
      hfg.stronglyMeasurable.aestronglyMeasurable,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
      hf.stronglyMeasurable.aestronglyMeasurable,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
      hg.stronglyMeasurable.aestronglyMeasurable]
  simp only [ENNReal.toReal_ofNat, one_div, eNorm_eq_self]
  simpa only [Pi.add_apply, one_div] using
    ENNReal.lintegral_Lp_add_le hf.aemeasurable hg.aemeasurable one_le_two

private lemma eLpNorm_two_mono_ennreal {f g : ℝ → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g)
    (h : ∀ x, f x ≤ g x) : eLpNorm f 2 volume ≤ eLpNorm g 2 volume := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
      hf.stronglyMeasurable.aestronglyMeasurable,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
      hg.stronglyMeasurable.aestronglyMeasurable]
  simp only [ENNReal.toReal_ofNat, one_div, eNorm_eq_self]
  exact ENNReal.rpow_le_rpow (lintegral_mono fun x ↦ ENNReal.rpow_le_rpow (h x) (by norm_num))
    (by positivity)

/-- Monotonicity of `InhomDispBound` in the radius parameter `R`. -/
theorem InhomDispBound.mono {T R₁ R₂ : ℝ} {u : ℝ → ℝ → AddCircle (2 * Real.pi) → ℝ}
    (hR : R₁ ≤ R₂) (hu : InhomDispBound T u R₁) : InhomDispBound T u R₂ := by
  rcases hu with ⟨hR₁, hm, h1, h2, h3, h4⟩
  have hof : ENNReal.ofReal R₁ ≤ ENNReal.ofReal R₂ := ENNReal.ofReal_le_ofReal hR
  exact ⟨hR₁.trans hR, hm, fun t ht x ξ ↦ (h1 t ht x ξ).trans hR,
    fun t ht ↦ (h2 t ht).trans hof, fun t ht ↦ (h3 t ht).trans hof,
    fun t ht x ↦ (h4 t ht x).trans hof⟩

/-- Negation invariance of `InhomDispBound`. -/
theorem InhomDispBound.neg {T R : ℝ} {u : ℝ → ℝ → AddCircle (2 * Real.pi) → ℝ}
    (hu : InhomDispBound T u R) : InhomDispBound T (-u) R := by
  rcases hu with ⟨hR, hm, h1, h2, h3, h4⟩
  refine ⟨hR, hm.neg, fun t ht x ξ ↦ ?_, fun t ht ↦ ?_, fun t ht ↦ ?_, fun t ht x ↦ ?_⟩
  · simpa using h1 t ht x ξ
  · simpa using h2 t ht
  · simpa [show ∀ x, (-u) t x = -(u t x) from fun _ ↦ rfl] using h3 t ht
  · simpa [show (-u) t x = -(u t x) from rfl] using h4 t ht x

/-- Subadditivity of `InhomDispBound` under pointwise addition. -/
theorem InhomDispBound.add {T R₁ R₂ : ℝ} {u v : ℝ → ℝ → AddCircle (2 * Real.pi) → ℝ}
    (hu : InhomDispBound T u R₁) (hv : InhomDispBound T v R₂) :
    InhomDispBound T (u + v) (R₁ + R₂) := by
  rcases hu with ⟨hR₁, hmu, hu1, hu2, hu3, hu4⟩
  rcases hv with ⟨hR₂, hmv, hv1, hv2, hv3, hv4⟩
  have hmuv : Measurable (fun q : ℝ × ℝ × Torus ↦ (u + v) q.1 q.2.1 q.2.2) := hmu.add hmv
  refine ⟨add_nonneg hR₁ hR₂, hmuv, fun t ht x ξ ↦ ?_, fun t ht ↦ ?_, fun t ht ↦ ?_,
    fun t ht x ↦ ?_⟩
  · have hnn : 0 ≤ fputDispersion ξ ^ (1 / 2 : ℝ) := Real.rpow_nonneg (fputDispersion_nonneg ξ) _
    calc fputDispersion ξ ^ (1 / 2 : ℝ) * |(u + v) t x ξ|
        ≤ fputDispersion ξ ^ (1 / 2 : ℝ) * (|u t x ξ| + |v t x ξ|) :=
          mul_le_mul_of_nonneg_left (abs_add_le _ _) hnn
      _ = fputDispersion ξ ^ (1 / 2 : ℝ) * |u t x ξ| +
            fputDispersion ξ ^ (1 / 2 : ℝ) * |v t x ξ| := mul_add _ _ _
      _ ≤ R₁ + R₂ := add_le_add (hu1 t ht x ξ) (hv1 t ht x ξ)
  · have hmu_t : Measurable (fun p : ℝ × Torus ↦ ‖u t p.1 p.2‖ₑ) :=
      (hmu.comp (measurable_const.prodMk (measurable_fst.prodMk measurable_snd))).eNorm
    calc ∫⁻ p : ℝ × Torus, ‖(u + v) t p.1 p.2‖ₑ ∂(volume.prod μB)
        ≤ ∫⁻ p : ℝ × Torus, (‖u t p.1 p.2‖ₑ + ‖v t p.1 p.2‖ₑ) ∂(volume.prod μB) :=
          lintegral_mono fun p ↦ eNorm_add_le _ _
      _ = (∫⁻ p : ℝ × Torus, ‖u t p.1 p.2‖ₑ ∂(volume.prod μB)) +
            ∫⁻ p : ℝ × Torus, ‖v t p.1 p.2‖ₑ ∂(volume.prod μB) := lintegral_add_left hmu_t _
      _ ≤ ENNReal.ofReal R₁ + ENNReal.ofReal R₂ := add_le_add (hu2 t ht) (hv2 t ht)
      _ = ENNReal.ofReal (R₁ + R₂) := (ENNReal.ofReal_add hR₁ hR₂).symm
  · have hmu_d := measurable_dispHalfL1_slice hmu t
    have hmv_d := measurable_dispHalfL1_slice hmv t
    have hmuv_d := measurable_dispHalfL1_slice hmuv t
    have hle : eLpNorm (fun x : ℝ ↦ dispHalfL1 ((u + v) t x)) 2 volume ≤
        eLpNorm (fun x : ℝ ↦ dispHalfL1 (u t x)) 2 volume +
          eLpNorm (fun x : ℝ ↦ dispHalfL1 (v t x)) 2 volume :=
      (eLpNorm_two_mono_ennreal hmuv_d (hmu_d.add hmv_d) fun x ↦
        dispHalfL1_add_le (hmu.comp (measurable_const.prodMk
          (measurable_const.prodMk measurable_id)))).trans (eLpNorm_two_add_le_ennreal hmu_d hmv_d)
    calc ENNReal.ofReal ((1 + t) ^ (1 / 2 : ℝ)) *
            eLpNorm (fun x : ℝ ↦ dispHalfL1 ((u + v) t x)) 2 volume
        ≤ ENNReal.ofReal ((1 + t) ^ (1 / 2 : ℝ)) *
            (eLpNorm (fun x : ℝ ↦ dispHalfL1 (u t x)) 2 volume +
              eLpNorm (fun x : ℝ ↦ dispHalfL1 (v t x)) 2 volume) :=
          mul_le_mul_of_nonneg_left hle zero_le
      _ = ENNReal.ofReal ((1 + t) ^ (1 / 2 : ℝ)) *
            eLpNorm (fun x : ℝ ↦ dispHalfL1 (u t x)) 2 volume +
          ENNReal.ofReal ((1 + t) ^ (1 / 2 : ℝ)) *
            eLpNorm (fun x : ℝ ↦ dispHalfL1 (v t x)) 2 volume := mul_add _ _ _
      _ ≤ ENNReal.ofReal R₁ + ENNReal.ofReal R₂ := add_le_add (hu3 t ht) (hv3 t ht)
      _ = ENNReal.ofReal (R₁ + R₂) := (ENNReal.ofReal_add hR₁ hR₂).symm
  · have hmux : Measurable (u t x) :=
      hmu.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))
    calc ENNReal.ofReal ((1 + t) ^ (1 / 2 : ℝ)) * dispHalfL1 ((u + v) t x)
        ≤ ENNReal.ofReal ((1 + t) ^ (1 / 2 : ℝ)) * (dispHalfL1 (u t x) + dispHalfL1 (v t x)) :=
          mul_le_mul_of_nonneg_left (dispHalfL1_add_le hmux) zero_le
      _ = ENNReal.ofReal ((1 + t) ^ (1 / 2 : ℝ)) * dispHalfL1 (u t x) +
            ENNReal.ofReal ((1 + t) ^ (1 / 2 : ℝ)) * dispHalfL1 (v t x) := mul_add _ _ _
      _ ≤ ENNReal.ofReal R₁ + ENNReal.ofReal R₂ := add_le_add (hu4 t ht x) (hv4 t ht x)
      _ = ENNReal.ofReal (R₁ + R₂) := (ENNReal.ofReal_add hR₁ hR₂).symm

/-- Subadditivity of `InhomDispBound` under pointwise subtraction. -/
theorem InhomDispBound.sub {T R₁ R₂ : ℝ} {u v : ℝ → ℝ → AddCircle (2 * Real.pi) → ℝ}
    (hu : InhomDispBound T u R₁) (hv : InhomDispBound T v R₂) :
    InhomDispBound T (u - v) (R₁ + R₂) := by
  simpa only [sub_eq_add_neg] using hu.add hv.neg

/-- `InhomDispBound T u R` controls `inhomogeneousSolutionENorm u t` by `3 * R` for `t ∈ [0, T]`.
-/
theorem InhomDispBound.inhomogeneousSolutionENorm_le {T R : ℝ}
    {u : ℝ → ℝ → AddCircle (2 * Real.pi) → ℝ} (hu : InhomDispBound T u R)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    inhomogeneousSolutionENorm u t ≤ ENNReal.ofReal (3 * R) := by
  rcases hu with ⟨hR, hmu, hu1, hu2, hu3, _⟩
  rw [inhomogeneousSolutionENorm_def]
  have hmt : Measurable (Function.uncurry (u t)) :=
    hmu.comp (measurable_const.prodMk (measurable_fst.prodMk measurable_snd))
  have ht1 : eLpNorm (fun p : ℝ × Torus ↦ fputDispersion p.2 ^ (1 / 2 : ℝ) * u t p.1 p.2)
      ⊤ (volume.prod μB) ≤ ENNReal.ofReal R := by
    have hm1 : Measurable (fun p : ℝ × Torus ↦ fputDispersion p.2 ^ (1 / 2 : ℝ) * u t p.1 p.2) :=
      ((measurable_fputDispersion.comp measurable_snd).pow_const _).mul hmt
    refine (eLpNorm_le_of_ae_bound (C := R) hm1.aestronglyMeasurable
      (Eventually.of_forall fun p ↦ ?_)).trans (by simp)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg (fputDispersion_nonneg _) _)]
    exact hu1 t ht p.1 p.2
  have ht2 : eLpNorm (Function.uncurry (u t)) 1 (volume.prod μB) ≤ ENNReal.ofReal R := by
    rw [eLpNorm_one_eq_lintegral_eNorm hmt.aestronglyMeasurable]; exact hu2 t ht
  have ht3 : ENNReal.ofReal ((1 + t) ^ (1 / 2 : ℝ)) *
      eLpNorm (fun x : ℝ ↦ eLpNorm (fun ξ ↦ fputDispersion ξ ^ (1 / 2 : ℝ) * u t x ξ) 1 μB)
        2 volume ≤ ENNReal.ofReal R := by
    have heq : (fun x : ℝ ↦ eLpNorm (fun ξ ↦ fputDispersion ξ ^ (1 / 2 : ℝ) * u t x ξ) 1 μB) =
        fun x : ℝ ↦ dispHalfL1 (u t x) := funext fun x ↦
      (dispHalfL1_eq_eLpNorm_one
        (hmt.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable).symm
    rw [heq]; exact hu3 t ht
  calc _ ≤ ENNReal.ofReal R + ENNReal.ofReal R + ENNReal.ofReal R :=
        add_le_add (add_le_add ht1 ht2) ht3
    _ = ENNReal.ofReal (3 * R) := by
        rw [← ENNReal.ofReal_add hR hR, ← ENNReal.ofReal_add (add_nonneg hR hR) hR]; congr 1; ring

/-- Trilinear Duhamel integral along free phonon characteristics. -/
def duhamelTril (u v w : ℝ → ℝ → AddCircle (2 * Real.pi) → ℝ)
    (t x : ℝ) (ξ : AddCircle (2 * Real.pi)) : ℝ :=
  ∫ s in (0 : ℝ)..t,
    fputCollisionTrilinear
      (u s (x - (t - s) * fputGroupVelocity ξ))
      (v s (x - (t - s) * fputGroupVelocity ξ))
      (w s (x - (t - s) * fputGroupVelocity ξ)) ξ

theorem duhamelTril_def (u v w : ℝ → ℝ → AddCircle (2 * Real.pi) → ℝ)
    (t x : ℝ) (ξ : AddCircle (2 * Real.pi)) :
    duhamelTril u v w t x ξ =
      ∫ s in (0 : ℝ)..t,
        fputCollisionTrilinear
          (u s (x - (t - s) * fputGroupVelocity ξ))
          (v s (x - (t - s) * fputGroupVelocity ξ))
          (w s (x - (t - s) * fputGroupVelocity ξ)) ξ := by rfl

@[simp, grind =] theorem duhamelTril_zero_time (u v w : ℝ → ℝ → AddCircle (2 * Real.pi) → ℝ)
    (x : ℝ) (ξ : AddCircle (2 * Real.pi)) : duhamelTril u v w 0 x ξ = 0 := by
  simp [duhamelTril_def]

@[simp, grind =] theorem duhamelTril_zero_freq (u v w : ℝ → ℝ → AddCircle (2 * Real.pi) → ℝ)
    (t x : ℝ) : duhamelTril u v w t x 0 = 0 := by
  rw [duhamelTril_def]
  have hz : ∀ s, fputCollisionTrilinear (u s x) (v s x) (w s x) 0 = 0 := fun s ↦ by
    rw [fputCollisionTrilinear_def]
    simp [fputCollisionTrilinearIntegrand_def, fputDispersion_zero]
  simp [fputGroupVelocity_zero, hz]

private lemma measurable_fputCollisionTrilinear_triple {u v w : ℝ → ℝ → Torus → ℝ}
    (hu : Measurable (fun q : ℝ × ℝ × Torus ↦ u q.1 q.2.1 q.2.2))
    (hv : Measurable (fun q : ℝ × ℝ × Torus ↦ v q.1 q.2.1 q.2.2))
    (hw : Measurable (fun q : ℝ × ℝ × Torus ↦ w q.1 q.2.1 q.2.2)) :
    Measurable (fun q : ℝ × ℝ × Torus ↦
      fputCollisionTrilinear (u q.1 q.2.1) (v q.1 q.2.1) (w q.1 q.2.1) q.2.2) := by
  have hm_int : Measurable (fun p : (ℝ × ℝ × Torus) × Torus ↦
      fputCollisionTrilinearIntegrand (u p.1.1 p.1.2.1) (v p.1.1 p.1.2.1)
        (w p.1.1 p.1.2.1) p.1.2.2 p.2) := by
    have hm_t : Measurable (fun p : (ℝ × ℝ × Torus) × Torus ↦ p.1.1) :=
      measurable_fst.comp measurable_fst
    have hm_y : Measurable (fun p : (ℝ × ℝ × Torus) × Torus ↦ p.1.2.1) :=
      measurable_fst.comp (measurable_snd.comp measurable_fst)
    have hm_0 : Measurable (fun p : (ℝ × ℝ × Torus) × Torus ↦ p.1.2.2) :=
      measurable_snd.comp (measurable_snd.comp measurable_fst)
    have hm_2 : Measurable (fun p : (ℝ × ℝ × Torus) × Torus ↦ p.2) := measurable_snd
    have hm_1 : Measurable (fun p : (ℝ × ℝ × Torus) × Torus ↦ fputResonantMap p.1.2.2 p.2) :=
      measurable_uncurry_fputResonantMap.comp (hm_0.prodMk hm_2)
    have hm_3 : Measurable (fun p : (ℝ × ℝ × Torus) × Torus ↦ fputFourthFreq p.1.2.2 p.2) :=
      measurable_uncurry_fputFourthFreq.comp (hm_0.prodMk hm_2)
    have hm_W : Measurable (fun p : (ℝ × ℝ × Torus) × Torus ↦ fputResonantWeight p.1.2.2 p.2) :=
      measurable_uncurry_fputResonantWeight.comp (hm_0.prodMk hm_2)
    have hu0 := hu.comp (hm_t.prodMk (hm_y.prodMk hm_0))
    have hu1 := hu.comp (hm_t.prodMk (hm_y.prodMk hm_1))
    have hv1 := hv.comp (hm_t.prodMk (hm_y.prodMk hm_1))
    have hv2 := hv.comp (hm_t.prodMk (hm_y.prodMk hm_2))
    have hw2 := hw.comp (hm_t.prodMk (hm_y.prodMk hm_2))
    have hw3 := hw.comp (hm_t.prodMk (hm_y.prodMk hm_3))
    rw [show (fun p : (ℝ × ℝ × Torus) × Torus ↦ fputCollisionTrilinearIntegrand (u p.1.1 p.1.2.1)
        (v p.1.1 p.1.2.1) (w p.1.1 p.1.2.1) p.1.2.2 p.2) = fun p ↦
        fputResonantWeight p.1.2.2 p.2 *
          (u p.1.1 p.1.2.1 (fputResonantMap p.1.2.2 p.2) * v p.1.1 p.1.2.1 p.2 *
              w p.1.1 p.1.2.1 (fputFourthFreq p.1.2.2 p.2) +
            u p.1.1 p.1.2.1 p.1.2.2 * v p.1.1 p.1.2.1 p.2 *
              w p.1.1 p.1.2.1 (fputFourthFreq p.1.2.2 p.2) -
            u p.1.1 p.1.2.1 p.1.2.2 * v p.1.1 p.1.2.1 (fputResonantMap p.1.2.2 p.2) *
              w p.1.1 p.1.2.1 p.2 -
            u p.1.1 p.1.2.1 p.1.2.2 * v p.1.1 p.1.2.1 (fputResonantMap p.1.2.2 p.2) *
              w p.1.1 p.1.2.1 (fputFourthFreq p.1.2.2 p.2)) from
      funext fun p ↦ by rw [fputCollisionTrilinearIntegrand_def, fputResonantWeight_def]]
    fun_prop
  exact (show (fun q : ℝ × ℝ × Torus ↦
      fputCollisionTrilinear (u q.1 q.2.1) (v q.1 q.2.1) (w q.1 q.2.1) q.2.2) = fun q ↦
      ∫ ξ₂, fputCollisionTrilinearIntegrand (u q.1 q.2.1) (v q.1 q.2.1) (w q.1 q.2.1) q.2.2 ξ₂
        ∂μB from funext fun q ↦ fputCollisionTrilinear_def _ _ _ _) ▸
    hm_int.stronglyMeasurable.integral_prod_right'.measurable

/-- Joint measurability of `duhamelTril u v w` on $\mathbb{R} \times \mathbb{R} \times \mathbb{T}$.
-/
theorem measurable_duhamelTril {u v w : ℝ → ℝ → AddCircle (2 * Real.pi) → ℝ}
    (hu : Measurable (fun q : ℝ × ℝ × AddCircle (2 * Real.pi) ↦ u q.1 q.2.1 q.2.2))
    (hv : Measurable (fun q : ℝ × ℝ × AddCircle (2 * Real.pi) ↦ v q.1 q.2.1 q.2.2))
    (hw : Measurable (fun q : ℝ × ℝ × AddCircle (2 * Real.pi) ↦ w q.1 q.2.1 q.2.2)) :
    Measurable (fun q : ℝ × ℝ × AddCircle (2 * Real.pi) ↦ duhamelTril u v w q.1 q.2.1 q.2.2) := by
  set Q : ℝ × ℝ × Torus → ℝ := fun q ↦
    fputCollisionTrilinear (u q.1 q.2.1) (v q.1 q.2.1) (w q.1 q.2.1) q.2.2
  have hQ : Measurable Q := measurable_fputCollisionTrilinear_triple hu hv hw
  have hm_t : Measurable (fun p : (ℝ × ℝ × Torus) × ℝ ↦ p.1.1) := measurable_fst.comp measurable_fst
  have hm_x : Measurable (fun p : (ℝ × ℝ × Torus) × ℝ ↦ p.1.2.1) :=
    measurable_fst.comp (measurable_snd.comp measurable_fst)
  have hm_ξ : Measurable (fun p : (ℝ × ℝ × Torus) × ℝ ↦ p.1.2.2) :=
    measurable_snd.comp (measurable_snd.comp measurable_fst)
  have hm_s : Measurable (fun p : (ℝ × ℝ × Torus) × ℝ ↦ p.2) := measurable_snd
  have hm_arg : Measurable (fun p : (ℝ × ℝ × Torus) × ℝ ↦
      Q (p.2, p.1.2.1 - (p.1.1 - p.2) * fputGroupVelocity p.1.2.2, p.1.2.2)) :=
    hQ.comp (hm_s.prodMk ((hm_x.sub ((hm_t.sub hm_s).mul
      (measurable_fputGroupVelocity.comp hm_ξ))).prodMk hm_ξ))
  have hs1 : MeasurableSet {p : (ℝ × ℝ × Torus) × ℝ | (0 : ℝ) < p.2 ∧ p.2 ≤ p.1.1} :=
    (measurableSet_lt measurable_const hm_s).inter (measurableSet_le hm_s hm_t)
  have hs2 : MeasurableSet {p : (ℝ × ℝ × Torus) × ℝ | p.1.1 < p.2 ∧ p.2 ≤ (0 : ℝ)} :=
    (measurableSet_lt hm_t hm_s).inter (measurableSet_le hm_s measurable_const)
  have hm1 : Measurable (fun q : ℝ × ℝ × Torus ↦ ∫ s in Ioc (0 : ℝ) q.1,
      Q (s, q.2.1 - (q.1 - s) * fputGroupVelocity q.2.2, q.2.2)) := by
    have heq : (fun q : ℝ × ℝ × Torus ↦ ∫ s in Ioc (0 : ℝ) q.1,
        Q (s, q.2.1 - (q.1 - s) * fputGroupVelocity q.2.2, q.2.2)) = fun q ↦
        ∫ s, ({p : (ℝ × ℝ × Torus) × ℝ | (0 : ℝ) < p.2 ∧ p.2 ≤ p.1.1}).indicator
          (fun p ↦ Q (p.2, p.1.2.1 - (p.1.1 - p.2) * fputGroupVelocity p.1.2.2, p.1.2.2))
          (q, s) ∂volume := funext fun q ↦ by
      rw [← integral_indicator measurableSet_Ioc]
      refine integral_congr_ae (Eventually.of_forall fun s ↦ ?_)
      by_cases h : (0 : ℝ) < s ∧ s ≤ q.1 <;> simp [h]
    rw [heq]; exact (hm_arg.indicator hs1).stronglyMeasurable.integral_prod_right'.measurable
  have hm2 : Measurable (fun q : ℝ × ℝ × Torus ↦ ∫ s in Ioc q.1 (0 : ℝ),
      Q (s, q.2.1 - (q.1 - s) * fputGroupVelocity q.2.2, q.2.2)) := by
    have heq : (fun q : ℝ × ℝ × Torus ↦ ∫ s in Ioc q.1 (0 : ℝ),
        Q (s, q.2.1 - (q.1 - s) * fputGroupVelocity q.2.2, q.2.2)) = fun q ↦
        ∫ s, ({p : (ℝ × ℝ × Torus) × ℝ | p.1.1 < p.2 ∧ p.2 ≤ (0 : ℝ)}).indicator
          (fun p ↦ Q (p.2, p.1.2.1 - (p.1.1 - p.2) * fputGroupVelocity p.1.2.2, p.1.2.2))
          (q, s) ∂volume := funext fun q ↦ by
      rw [← integral_indicator measurableSet_Ioc]
      refine integral_congr_ae (Eventually.of_forall fun s ↦ ?_)
      by_cases h : q.1 < s ∧ s ≤ (0 : ℝ) <;> simp [h]
    rw [heq]; exact (hm_arg.indicator hs2).stronglyMeasurable.integral_prod_right'.measurable
  have hsub : (fun q : ℝ × ℝ × Torus ↦ duhamelTril u v w q.1 q.2.1 q.2.2) = fun q ↦
      (∫ s in Ioc (0 : ℝ) q.1, Q (s, q.2.1 - (q.1 - s) * fputGroupVelocity q.2.2, q.2.2)) -
        ∫ s in Ioc q.1 (0 : ℝ), Q (s, q.2.1 - (q.1 - s) * fputGroupVelocity q.2.2, q.2.2) :=
    funext fun q ↦ by rw [duhamelTril_def]; rfl
  rw [hsub]; exact hm1.sub hm2

private lemma dispHalfL1_le_div_sqrt {T R : ℝ} {u : ℝ → ℝ → Torus → ℝ}
    (hu : InhomDispBound T u R) {s : ℝ} (hs : s ∈ Icc 0 T) (y : ℝ) :
    dispHalfL1 (u s y) ≤ ENNReal.ofReal (R / Real.sqrt (1 + s)) := by
  have h1s : 0 < 1 + s := by linarith [hs.1]
  have hsq : 0 < Real.sqrt (1 + s) := Real.sqrt_pos.mpr h1s
  have h4 := hu.2.2.2.2.2 s hs y
  rw [← Real.sqrt_eq_rpow] at h4
  have hne0 : ENNReal.ofReal (Real.sqrt (1 + s)) ≠ 0 := (ENNReal.ofReal_pos.mpr hsq).ne'
  rw [← ENNReal.mul_le_mul_iff_right hne0 ENNReal.ofReal_ne_top]
  refine h4.trans_eq ?_
  rw [← ENNReal.ofReal_mul hsq.le, mul_div_cancel₀ _ hsq.ne']

private lemma eLpNorm_dispHalfL1_le_div_sqrt {T R : ℝ} {u : ℝ → ℝ → Torus → ℝ}
    (hu : InhomDispBound T u R) {s : ℝ} (hs : s ∈ Icc 0 T) :
    eLpNorm (fun x : ℝ ↦ dispHalfL1 (u s x)) 2 volume ≤ ENNReal.ofReal (R / Real.sqrt (1 + s)) := by
  have h1s : 0 < 1 + s := by linarith [hs.1]
  have hsq : 0 < Real.sqrt (1 + s) := Real.sqrt_pos.mpr h1s
  have h3 := hu.2.2.2.2.1 s hs
  rw [← Real.sqrt_eq_rpow] at h3
  have hne0 : ENNReal.ofReal (Real.sqrt (1 + s)) ≠ 0 := (ENNReal.ofReal_pos.mpr hsq).ne'
  rw [← ENNReal.mul_le_mul_iff_right hne0 ENNReal.ofReal_ne_top]
  refine h3.trans_eq ?_
  rw [← ENNReal.ofReal_mul hsq.le, mul_div_cancel₀ _ hsq.ne']

private lemma enorm_Q_le_of_inhomDispBound {T R_u R_v R_w : ℝ} {u v w : ℝ → ℝ → Torus → ℝ}
    (hu : InhomDispBound T u R_u) (hv : InhomDispBound T v R_v) (hw : InhomDispBound T w R_w)
    {s : ℝ} (hs : s ∈ Icc 0 T) (y : ℝ) (ξ : Torus) :
    ‖fputCollisionTrilinear (u s y) (v s y) (w s y) ξ‖ₑ ≤
      ENNReal.ofReal (6 * R_u * R_v * R_w / Real.sqrt (1 + s)) := by
  have hmu : Measurable (u s y) :=
    hu.2.1.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))
  have hmv : Measurable (v s y) :=
    hv.2.1.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))
  have hmw : Measurable (w s y) :=
    hw.2.1.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))
  have h1 := abs_fputCollisionTrilinear_le hmu hmv hmw hu.1 hv.1 hw.1
    (hu.2.2.1 s hs y) (hv.2.2.1 s hs y) (hw.2.2.1 s hs y) ξ
  have hdu := dispHalfL1_le_div_sqrt hu hs y
  have hdv := dispHalfL1_le_div_sqrt hv hs y
  have hdw := dispHalfL1_le_div_sqrt hw hs y
  have hsq : 0 < Real.sqrt (1 + s) := Real.sqrt_pos.mpr (by linarith [hs.1])
  have hRu := hu.1; have hRv := hv.1; have hRw := hw.1
  calc ‖fputCollisionTrilinear (u s y) (v s y) (w s y) ξ‖ₑ
      ≤ ENNReal.ofReal 2 * (ENNReal.ofReal (R_u / Real.sqrt (1 + s)) * ENNReal.ofReal (R_v * R_w) +
          ENNReal.ofReal R_u * ENNReal.ofReal (R_v / Real.sqrt (1 + s)) * ENNReal.ofReal R_w +
          ENNReal.ofReal (R_u * R_v) * ENNReal.ofReal (R_w / Real.sqrt (1 + s))) :=
        h1.trans (mul_le_mul_of_nonneg_left (add_le_add (add_le_add
          (mul_le_mul_of_nonneg_right hdu zero_le)
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdv zero_le) zero_le))
          (mul_le_mul_of_nonneg_left hdw zero_le)) zero_le)
    _ = ENNReal.ofReal (6 * R_u * R_v * R_w / Real.sqrt (1 + s)) := by
        rw [← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ R_u / Real.sqrt (1 + s)),
          ← ENNReal.ofReal_mul hRu,
          ← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ R_u * (R_v / Real.sqrt (1 + s))),
          ← ENNReal.ofReal_mul (mul_nonneg hRu hRv),
          ← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_mul zero_le_two]
        congr 1; ring

private lemma intervalIntegrable_duhamel_arg {T R_u R_v R_w : ℝ} {u v w : ℝ → ℝ → Torus → ℝ}
    (hu : InhomDispBound T u R_u) (hv : InhomDispBound T v R_v) (hw : InhomDispBound T w R_w)
    {t : ℝ} (ht : t ∈ Icc 0 T) (x : ℝ) (ξ : Torus) :
    IntervalIntegrable (fun s ↦ fputCollisionTrilinear
        (u s (x - (t - s) * fputGroupVelocity ξ))
        (v s (x - (t - s) * fputGroupVelocity ξ))
        (w s (x - (t - s) * fputGroupVelocity ξ)) ξ) volume 0 t := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1]
  have hQ := measurable_fputCollisionTrilinear_triple hu.2.1 hv.2.1 hw.2.1
  have hm : Measurable (fun s : ℝ ↦ fputCollisionTrilinear
      (u s (x - (t - s) * fputGroupVelocity ξ))
      (v s (x - (t - s) * fputGroupVelocity ξ))
      (w s (x - (t - s) * fputGroupVelocity ξ)) ξ) :=
    hQ.comp (measurable_id.prodMk ((measurable_const.sub ((measurable_const.sub measurable_id).mul
      measurable_const)).prodMk measurable_const))
  refine (integrableOn_const (C := 6 * R_u * R_v * R_w) (hs := measure_Ioc_lt_top.ne)).mono'
    hm.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
  have hs_cc : s ∈ Icc 0 T := ⟨hs.1.le, hs.2.trans ht.2⟩
  have he := enorm_Q_le_of_inhomDispBound hu hv hw hs_cc (x - (t - s) * fputGroupVelocity ξ) ξ
  have h1 : (1 : ℝ) ≤ Real.sqrt (1 + s) := Real.one_le_sqrt.mpr (by linarith [hs.1])
  have hRu := hu.1; have hRv := hv.1; have hRw := hw.1
  rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_le_ofReal_iff (by positivity)] at he
  rw [Real.norm_eq_abs]
  exact he.trans (div_le_self (by positivity) h1)

/-- Trilinear telescoping decomposition for `duhamelTril g g g - duhamelTril h h h` on $[0, T]$. -/
theorem duhamelTril_diag_sub {T R : ℝ} {g h : ℝ → ℝ → AddCircle (2 * Real.pi) → ℝ}
    (hg : InhomDispBound T g R) (hh : InhomDispBound T h R)
    {t : ℝ} (ht : t ∈ Icc 0 T) (x : ℝ) (ξ : AddCircle (2 * Real.pi)) :
    duhamelTril g g g t x ξ - duhamelTril h h h t x ξ =
      duhamelTril (g - h) g g t x ξ + duhamelTril h (g - h) g t x ξ +
        duhamelTril h h (g - h) t x ξ := by
  have hgh : InhomDispBound T (g - h) (R + R) := hg.sub hh
  have hi_g := intervalIntegrable_duhamel_arg hg hg hg ht x ξ
  have hi_h := intervalIntegrable_duhamel_arg hh hh hh ht x ξ
  have hi_1 := intervalIntegrable_duhamel_arg hgh hg hg ht x ξ
  have hi_2 := intervalIntegrable_duhamel_arg hh hgh hg ht x ξ
  have hi_3 := intervalIntegrable_duhamel_arg hh hh hgh ht x ξ
  simp only [duhamelTril_def]
  rw [← intervalIntegral.integral_sub hi_g hi_h, ← intervalIntegral.integral_add hi_1 hi_2,
    ← intervalIntegral.integral_add (hi_1.add hi_2) hi_3]
  refine intervalIntegral.integral_congr fun s hs ↦ ?_
  rw [uIcc_of_le ht.1] at hs
  have hsT : s ∈ Icc 0 T := ⟨hs.1, hs.2.trans ht.2⟩
  set y := x - (t - s) * fputGroupVelocity ξ
  have hmg : Measurable (g s y) :=
    hg.2.1.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))
  have hmh : Measurable (h s y) :=
    hh.2.1.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))
  have hmgh : Measurable ((g - h) s y) := hmg.sub hmh
  have hdg : dispHalfL1 (g s y) < ⊤ :=
    (dispHalfL1_le_div_sqrt hg hsT y).trans_lt ENNReal.ofReal_lt_top
  have hdh : dispHalfL1 (h s y) < ⊤ :=
    (dispHalfL1_le_div_sqrt hh hsT y).trans_lt ENNReal.ofReal_lt_top
  have hdgh : dispHalfL1 ((g - h) s y) < ⊤ :=
    (dispHalfL1_le_div_sqrt hgh hsT y).trans_lt ENNReal.ofReal_lt_top
  have h_ig := integrable_fputCollisionTrilinearIntegrand hmg hmg hmg hg.1 hg.1 hg.1
    (hg.2.2.1 s hsT y) (hg.2.2.1 s hsT y) (hg.2.2.1 s hsT y) hdg hdg hdg ξ
  have h_ih := integrable_fputCollisionTrilinearIntegrand hmh hmh hmh hh.1 hh.1 hh.1
    (hh.2.2.1 s hsT y) (hh.2.2.1 s hsT y) (hh.2.2.1 s hsT y) hdh hdh hdh ξ
  have h_i1 := integrable_fputCollisionTrilinearIntegrand hmgh hmg hmg hgh.1 hg.1 hg.1
    (hgh.2.2.1 s hsT y) (hg.2.2.1 s hsT y) (hg.2.2.1 s hsT y) hdgh hdg hdg ξ
  have h_i2 := integrable_fputCollisionTrilinearIntegrand hmh hmgh hmg hh.1 hgh.1 hg.1
    (hh.2.2.1 s hsT y) (hgh.2.2.1 s hsT y) (hg.2.2.1 s hsT y) hdh hdgh hdg ξ
  have h_i3 := integrable_fputCollisionTrilinearIntegrand hmh hmh hmgh hh.1 hh.1 hgh.1
    (hh.2.2.1 s hsT y) (hh.2.2.1 s hsT y) (hgh.2.2.1 s hsT y) hdh hdh hdgh ξ
  have h_i12 : Integrable (fun ξ₂ ↦
      fputCollisionTrilinearIntegrand ((g - h) s y) (g s y) (g s y) ξ ξ₂ +
        fputCollisionTrilinearIntegrand (h s y) ((g - h) s y) (g s y) ξ ξ₂) μB := h_i1.add h_i2
  simp only [fputCollisionTrilinear_def]
  rw [← integral_sub h_ig h_ih, ← integral_add h_i1 h_i2, ← integral_add h_i12 h_i3]
  refine integral_congr_ae (Eventually.of_forall fun ξ₂ ↦ ?_)
  simp only [fputCollisionTrilinearIntegrand_def, Pi.sub_apply]; ring

/-- Universal constant for the closed trilinear Duhamel estimate on `InhomDispBound`. -/
def inhomTrilConst : ℝ := 48 * Real.sqrt (2 * Real.pi)

theorem inhomTrilConst_def : inhomTrilConst = 48 * Real.sqrt (2 * Real.pi) := by rfl

theorem inhomTrilConst_pos : 0 < inhomTrilConst := by
  rw [inhomTrilConst_def]; positivity

private lemma lintegral_dispHalfL1_le_L1 {T R : ℝ} {u : ℝ → ℝ → Torus → ℝ}
    (hu : InhomDispBound T u R) {s : ℝ} (hs : s ∈ Icc 0 T) :
    ∫⁻ y : ℝ, dispHalfL1 (u s y) ∂volume ≤ ENNReal.ofReal R := by
  have hm : Measurable (fun p : ℝ × Torus ↦
      ENNReal.ofReal (fputDispersion p.2 ^ (1 / 2 : ℝ)) * ‖u s p.1 p.2‖ₑ) :=
    (ENNReal.measurable_ofReal.comp
      ((measurable_fputDispersion.comp measurable_snd).pow_const (1 / 2 : ℝ))).mul
      ((hu.2.1.comp (measurable_const.prodMk (measurable_fst.prodMk measurable_snd))).eNorm)
  rw [show (fun y : ℝ ↦ dispHalfL1 (u s y)) = fun y ↦ ∫⁻ ξ,
      ENNReal.ofReal (fputDispersion ξ ^ (1 / 2 : ℝ)) * ‖u s y ξ‖ₑ ∂μB from
    funext fun y ↦ dispHalfL1_def _, ← lintegral_prod _ hm.aemeasurable]
  refine (lintegral_mono fun p ↦ ?_).trans (hu.2.2.2.1 s hs)
  have hw1 : ENNReal.ofReal (fputDispersion p.2 ^ (1 / 2 : ℝ)) ≤ 1 :=
    ENNReal.ofReal_le_one.mpr (Real.rpow_le_one (fputDispersion_nonneg _)
      (fputDispersion_le_one _) (by positivity))
  exact (mul_le_mul_of_nonneg_right hw1 zero_le).trans_eq (one_mul _)

private lemma lintegral_dispHalfL1_mul_le {T R₁ R₂ : ℝ} {u v : ℝ → ℝ → Torus → ℝ}
    (hu : InhomDispBound T u R₁) (hv : InhomDispBound T v R₂) {s : ℝ} (hs : s ∈ Icc 0 T) :
    ∫⁻ y : ℝ, dispHalfL1 (u s y) * dispHalfL1 (v s y) ∂volume ≤
      ENNReal.ofReal (R₁ * R₂ / (1 + s)) := by
  have hmu := measurable_dispHalfL1_slice hu.2.1 s
  have hmv := measurable_dispHalfL1_slice hv.2.1 s
  have hcs := ENNReal.lintegral_mul_le_Lp_mul_Lq (μ := volume) Real.HolderConjugate.two_two
    hmu.aemeasurable hmv.aemeasurable
  have heq : ∀ {f : ℝ → ℝ≥0∞}, Measurable f →
      (∫⁻ y, f y ^ (2 : ℝ) ∂volume) ^ (1 / 2 : ℝ) = eLpNorm f 2 volume := fun {f} hf ↦ by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
      hf.stronglyMeasurable.aestronglyMeasurable]
    simp only [ENNReal.toReal_ofNat, one_div, eNorm_eq_self]
  rw [heq hmu, heq hmv] at hcs
  have h1s : 0 ≤ 1 + s := by linarith [hs.1]
  have hR₁ := hu.1; have hR₂ := hv.1
  calc ∫⁻ y : ℝ, dispHalfL1 (u s y) * dispHalfL1 (v s y) ∂volume
      ≤ ENNReal.ofReal (R₁ / Real.sqrt (1 + s)) * ENNReal.ofReal (R₂ / Real.sqrt (1 + s)) :=
        hcs.trans (mul_le_mul' (eLpNorm_dispHalfL1_le_div_sqrt hu hs)
          (eLpNorm_dispHalfL1_le_div_sqrt hv hs))
    _ = ENNReal.ofReal (R₁ * R₂ / (1 + s)) := by
        rw [← ENNReal.ofReal_mul (by positivity)]
        congr 1; rw [div_mul_div_comm, Real.mul_self_sqrt h1s]

private lemma lintegral_add3_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f₁ f₂ f₃ : α → ℝ≥0∞} (h1 : Measurable f₁) (h2 : Measurable f₂) {a₁ a₂ a₃ : ℝ≥0∞}
    (ht1 : ∫⁻ x, f₁ x ∂μ ≤ a₁) (ht2 : ∫⁻ x, f₂ x ∂μ ≤ a₂) (ht3 : ∫⁻ x, f₃ x ∂μ ≤ a₃) :
    ∫⁻ x, (f₁ x + f₂ x + f₃ x) ∂μ ≤ a₁ + a₂ + a₃ := by
  have h12 : Measurable (fun x ↦ f₁ x + f₂ x) := h1.add h2
  rw [lintegral_add_left h12, lintegral_add_left h1]
  exact add_le_add (add_le_add ht1 ht2) ht3

private lemma lintegral_Q_prod_le {T R_u R_v R_w : ℝ} {u v w : ℝ → ℝ → Torus → ℝ}
    (hu : InhomDispBound T u R_u) (hv : InhomDispBound T v R_v) (hw : InhomDispBound T w R_w)
    {s : ℝ} (hs : s ∈ Icc 0 T) :
    ∫⁻ p : ℝ × Torus, ‖fputCollisionTrilinear (u s p.1) (v s p.1) (w s p.1) p.2‖ₑ
        ∂(volume.prod μB) ≤
      ENNReal.ofReal (6 * R_u * R_v * R_w / (1 + s)) := by
  have hQ : Measurable (fun p : ℝ × Torus ↦
      fputCollisionTrilinear (u s p.1) (v s p.1) (w s p.1) p.2) :=
    (measurable_fputCollisionTrilinear_triple hu.2.1 hv.2.1 hw.2.1).comp
      (measurable_const.prodMk (measurable_fst.prodMk measurable_snd))
  rw [lintegral_prod _ hQ.eNorm.aemeasurable]
  have hmu : ∀ y, Measurable (u s y) := fun y ↦
    hu.2.1.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))
  have hmv : ∀ y, Measurable (v s y) := fun y ↦
    hv.2.1.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))
  have hmw : ∀ y, Measurable (w s y) := fun y ↦
    hw.2.1.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))
  have hdu := measurable_dispHalfL1_slice hu.2.1 s
  have hdv := measurable_dispHalfL1_slice hv.2.1 s
  have hdw := measurable_dispHalfL1_slice hw.2.1 s
  have h1s : 0 ≤ 1 + s := by linarith [hs.1]
  have hRu := hu.1; have hRv := hv.1; have hRw := hw.1
  have hmS1 : Measurable (fun y ↦ ENNReal.ofReal R_u * dispHalfL1 (v s y) * dispHalfL1 (w s y)) :=
    (measurable_const.mul hdv).mul hdw
  have hmS2 : Measurable (fun y ↦ dispHalfL1 (u s y) * ENNReal.ofReal R_v * dispHalfL1 (w s y)) :=
    (hdu.mul measurable_const).mul hdw
  calc ∫⁻ y : ℝ, ∫⁻ ξ : Torus, ‖fputCollisionTrilinear (u s y) (v s y) (w s y) ξ‖ₑ ∂μB ∂volume
      ≤ ∫⁻ y : ℝ, ENNReal.ofReal 2 * (ENNReal.ofReal R_u * dispHalfL1 (v s y) * dispHalfL1 (w s y) +
          dispHalfL1 (u s y) * ENNReal.ofReal R_v * dispHalfL1 (w s y) +
          dispHalfL1 (u s y) * dispHalfL1 (v s y) * ENNReal.ofReal R_w) ∂volume :=
        lintegral_mono fun y ↦ lintegral_fputCollisionTrilinear_le (hmu y) (hmv y) (hmw y)
          hRu hRv hRw (hu.2.2.1 s hs y) (hv.2.2.1 s hs y) (hw.2.2.1 s hs y)
    _ ≤ ENNReal.ofReal 2 * (ENNReal.ofReal R_u * (∫⁻ y, dispHalfL1 (v s y) * dispHalfL1 (w s y)) +
          ENNReal.ofReal R_v * (∫⁻ y, dispHalfL1 (u s y) * dispHalfL1 (w s y)) +
          ENNReal.ofReal R_w * (∫⁻ y, dispHalfL1 (u s y) * dispHalfL1 (v s y))) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine mul_le_mul_of_nonneg_left (lintegral_add3_le hmS1 hmS2 ?_ ?_ ?_) zero_le
        · rw [show (fun y ↦ ENNReal.ofReal R_u * dispHalfL1 (v s y) * dispHalfL1 (w s y)) =
              fun y ↦ ENNReal.ofReal R_u * (dispHalfL1 (v s y) * dispHalfL1 (w s y)) by
              ext y; rw [mul_assoc], lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        · rw [show (fun y ↦ dispHalfL1 (u s y) * ENNReal.ofReal R_v * dispHalfL1 (w s y)) =
              fun y ↦ ENNReal.ofReal R_v * (dispHalfL1 (u s y) * dispHalfL1 (w s y)) by
              ext y; ring, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        · rw [show (fun y ↦ dispHalfL1 (u s y) * dispHalfL1 (v s y) * ENNReal.ofReal R_w) =
              fun y ↦ ENNReal.ofReal R_w * (dispHalfL1 (u s y) * dispHalfL1 (v s y)) by
              ext y; ring, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ ≤ ENNReal.ofReal 2 * (ENNReal.ofReal R_u * ENNReal.ofReal (R_v * R_w / (1 + s)) +
          ENNReal.ofReal R_v * ENNReal.ofReal (R_u * R_w / (1 + s)) +
          ENNReal.ofReal R_w * ENNReal.ofReal (R_u * R_v / (1 + s))) :=
        mul_le_mul_of_nonneg_left (add_le_add (add_le_add
          (mul_le_mul_of_nonneg_left (lintegral_dispHalfL1_mul_le hv hw hs) zero_le)
          (mul_le_mul_of_nonneg_left (lintegral_dispHalfL1_mul_le hu hw hs) zero_le))
          (mul_le_mul_of_nonneg_left (lintegral_dispHalfL1_mul_le hu hv hs) zero_le)) zero_le
    _ = ENNReal.ofReal (6 * R_u * R_v * R_w / (1 + s)) := by
        rw [← ENNReal.ofReal_mul hRu, ← ENNReal.ofReal_mul hRv, ← ENNReal.ofReal_mul hRw,
          ← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_mul zero_le_two]
        congr 1; ring

private lemma lintegral_eLpNorm_two_Q_le {T R_u R_v R_w : ℝ} {u v w : ℝ → ℝ → Torus → ℝ}
    (hu : InhomDispBound T u R_u) (hv : InhomDispBound T v R_v) (hw : InhomDispBound T w R_w)
    {s : ℝ} (hs : s ∈ Icc 0 T) :
    ∫⁻ y : ℝ, eLpNorm (fputCollisionTrilinear (u s y) (v s y) (w s y)) 2 μB ∂volume ≤
      ENNReal.ofReal (6 * R_u * R_v * R_w / Real.sqrt (1 + s)) := by
  have hmu : ∀ y, Measurable (u s y) := fun y ↦
    hu.2.1.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))
  have hmv : ∀ y, Measurable (v s y) := fun y ↦
    hv.2.1.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))
  have hmw : ∀ y, Measurable (w s y) := fun y ↦
    hw.2.1.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))
  have hdu := measurable_dispHalfL1_slice hu.2.1 s
  have hdv := measurable_dispHalfL1_slice hv.2.1 s
  have hdw := measurable_dispHalfL1_slice hw.2.1 s
  set P : ℝ → ℝ≥0∞ := fun y ↦
    dispHalfL1 (u s y) * ENNReal.ofReal (R_v * R_w) +
      ENNReal.ofReal R_u * dispHalfL1 (v s y) * ENNReal.ofReal R_w +
      ENNReal.ofReal (R_u * R_v) * dispHalfL1 (w s y)
  set S : ℝ → ℝ≥0∞ := fun y ↦
    ENNReal.ofReal R_u * dispHalfL1 (v s y) * dispHalfL1 (w s y) +
      dispHalfL1 (u s y) * ENNReal.ofReal R_v * dispHalfL1 (w s y) +
      dispHalfL1 (u s y) * dispHalfL1 (v s y) * ENNReal.ofReal R_w
  have hmP : Measurable P := by fun_prop
  have hmS : Measurable S := by fun_prop
  have hRu := hu.1; have hRv := hv.1; have hRw := hw.1
  have h1s : 0 ≤ 1 + s := by linarith [hs.1]
  have hmP1 : Measurable (fun y ↦ dispHalfL1 (u s y) * ENNReal.ofReal (R_v * R_w)) :=
    hdu.mul measurable_const
  have hmP2 : Measurable (fun y ↦ ENNReal.ofReal R_u * dispHalfL1 (v s y) * ENNReal.ofReal R_w) :=
    (measurable_const.mul hdv).mul measurable_const
  have hmS1 : Measurable (fun y ↦ ENNReal.ofReal R_u * dispHalfL1 (v s y) * dispHalfL1 (w s y)) :=
    (measurable_const.mul hdv).mul hdw
  have hmS2 : Measurable (fun y ↦ dispHalfL1 (u s y) * ENNReal.ofReal R_v * dispHalfL1 (w s y)) :=
    (hdu.mul measurable_const).mul hdw
  have hP_int : ∫⁻ y, P y ∂volume ≤ ENNReal.ofReal (3 * R_u * R_v * R_w) := by
    calc ∫⁻ y, P y ∂volume
        ≤ (∫⁻ y, dispHalfL1 (u s y)) * ENNReal.ofReal (R_v * R_w) +
            ENNReal.ofReal R_u * (∫⁻ y, dispHalfL1 (v s y)) * ENNReal.ofReal R_w +
            ENNReal.ofReal (R_u * R_v) * (∫⁻ y, dispHalfL1 (w s y)) := by
          refine lintegral_add3_le hmP1 hmP2 ?_ ?_ ?_
          · rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
          · rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top,
              lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          · rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      _ ≤ ENNReal.ofReal R_u * ENNReal.ofReal (R_v * R_w) +
            ENNReal.ofReal R_u * ENNReal.ofReal R_v * ENNReal.ofReal R_w +
            ENNReal.ofReal (R_u * R_v) * ENNReal.ofReal R_w :=
          add_le_add (add_le_add
            (mul_le_mul_of_nonneg_right (lintegral_dispHalfL1_le_L1 hu hs) zero_le)
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
              (lintegral_dispHalfL1_le_L1 hv hs) zero_le) zero_le))
            (mul_le_mul_of_nonneg_left (lintegral_dispHalfL1_le_L1 hw hs) zero_le)
      _ = ENNReal.ofReal (3 * R_u * R_v * R_w) := by
          rw [← ENNReal.ofReal_mul hRu, ← ENNReal.ofReal_mul hRu,
            ← ENNReal.ofReal_mul (mul_nonneg hRu hRv),
            ← ENNReal.ofReal_add (by positivity) (by positivity),
            ← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1; ring
  have hS_int : ∫⁻ y, S y ∂volume ≤ ENNReal.ofReal (3 * R_u * R_v * R_w / (1 + s)) := by
    calc ∫⁻ y, S y ∂volume
        ≤ ENNReal.ofReal R_u * (∫⁻ y, dispHalfL1 (v s y) * dispHalfL1 (w s y)) +
            ENNReal.ofReal R_v * (∫⁻ y, dispHalfL1 (u s y) * dispHalfL1 (w s y)) +
            ENNReal.ofReal R_w * (∫⁻ y, dispHalfL1 (u s y) * dispHalfL1 (v s y)) := by
          refine lintegral_add3_le hmS1 hmS2 ?_ ?_ ?_
          · rw [show (fun y ↦ ENNReal.ofReal R_u * dispHalfL1 (v s y) * dispHalfL1 (w s y)) =
                fun y ↦ ENNReal.ofReal R_u * (dispHalfL1 (v s y) * dispHalfL1 (w s y)) by
                ext y; rw [mul_assoc], lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          · rw [show (fun y ↦ dispHalfL1 (u s y) * ENNReal.ofReal R_v * dispHalfL1 (w s y)) =
                fun y ↦ ENNReal.ofReal R_v * (dispHalfL1 (u s y) * dispHalfL1 (w s y)) by
                ext y; ring, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          · rw [show (fun y ↦ dispHalfL1 (u s y) * dispHalfL1 (v s y) * ENNReal.ofReal R_w) =
                fun y ↦ ENNReal.ofReal R_w * (dispHalfL1 (u s y) * dispHalfL1 (v s y)) by
                ext y; ring, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      _ ≤ ENNReal.ofReal R_u * ENNReal.ofReal (R_v * R_w / (1 + s)) +
            ENNReal.ofReal R_v * ENNReal.ofReal (R_u * R_w / (1 + s)) +
            ENNReal.ofReal R_w * ENNReal.ofReal (R_u * R_v / (1 + s)) :=
          add_le_add (add_le_add
            (mul_le_mul_of_nonneg_left (lintegral_dispHalfL1_mul_le hv hw hs) zero_le)
            (mul_le_mul_of_nonneg_left (lintegral_dispHalfL1_mul_le hu hw hs) zero_le))
            (mul_le_mul_of_nonneg_left (lintegral_dispHalfL1_mul_le hu hv hs) zero_le)
      _ = ENNReal.ofReal (3 * R_u * R_v * R_w / (1 + s)) := by
          rw [← ENNReal.ofReal_mul hRu, ← ENNReal.ofReal_mul hRv, ← ENNReal.ofReal_mul hRw,
            ← ENNReal.ofReal_add (by positivity) (by positivity),
            ← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1; ring
  have hcs := ENNReal.lintegral_mul_le_Lp_mul_Lq (μ := volume) Real.HolderConjugate.two_two
    (hmP.pow_const (1 / 2 : ℝ)).aemeasurable (hmS.pow_const (1 / 2 : ℝ)).aemeasurable
  have hpow2 : ∀ (f : ℝ → ℝ≥0∞), (fun y ↦ (f y ^ (1 / 2 : ℝ)) ^ (2 : ℝ)) = f := fun f ↦
    funext fun y ↦ by rw [← ENNReal.rpow_mul, show (1 / 2 : ℝ) * 2 =
      1 by norm_num, ENNReal.rpow_one]
  rw [hpow2 P, hpow2 S] at hcs
  calc ∫⁻ y : ℝ, eLpNorm (fputCollisionTrilinear (u s y) (v s y) (w s y)) 2 μB ∂volume
      ≤ ∫⁻ y : ℝ, ENNReal.ofReal 2 * (P y ^ (1 / 2 : ℝ) * S y ^ (1 / 2 : ℝ)) ∂volume :=
        lintegral_mono fun y ↦
          (eLpNorm_two_fputCollisionTrilinear_le (hmu y) (hmv y) (hmw y)
            hRu hRv hRw (hu.2.2.1 s hs y) (hv.2.2.1 s hs y) (hw.2.2.1 s hs y)).trans_eq
            (mul_assoc _ _ _)
    _ = ENNReal.ofReal 2 * ∫⁻ y : ℝ, P y ^ (1 / 2 : ℝ) * S y ^ (1 / 2 : ℝ) ∂volume :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal 2 *
          ((∫⁻ y, P y ∂volume) ^ (1 / 2 : ℝ) * (∫⁻ y, S y ∂volume) ^ (1 / 2 : ℝ)) :=
        mul_le_mul_of_nonneg_left hcs zero_le
    _ ≤ ENNReal.ofReal 2 * (ENNReal.ofReal (3 * R_u * R_v * R_w) ^ (1 / 2 : ℝ) *
          ENNReal.ofReal (3 * R_u * R_v * R_w / (1 + s)) ^ (1 / 2 : ℝ)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul' (ENNReal.rpow_le_rpow hP_int (by positivity))
          (ENNReal.rpow_le_rpow hS_int (by positivity))) zero_le
    _ = ENNReal.ofReal (6 * R_u * R_v * R_w / Real.sqrt (1 + s)) := by
        rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
          ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
          ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow, Real.sqrt_div (by positivity),
          ← ENNReal.ofReal_mul (Real.sqrt_nonneg _), ← ENNReal.ofReal_mul zero_le_two]
        congr 1
        rw [mul_div_assoc', Real.mul_self_sqrt (by positivity)]; ring

/-- Closed trilinear Duhamel estimate on `InhomDispBound` with growth $\sqrt{1 + T}$. -/
theorem inhomDispBound_duhamelTril {T R_u R_v R_w : ℝ}
    {u v w : ℝ → ℝ → AddCircle (2 * Real.pi) → ℝ}
    (hT : 0 ≤ T) (hu : InhomDispBound T u R_u) (hv : InhomDispBound T v R_v)
    (hw : InhomDispBound T w R_w) :
    InhomDispBound T (duhamelTril u v w) (inhomTrilConst * Real.sqrt (1 +
      T) * R_u * R_v * R_w) := by
  have hRu := hu.1; have hRv := hv.1; have hRw := hw.1
  have h1T : 0 ≤ 1 + T := by linarith
  have h2pi_ge : (1 : ℝ) ≤ Real.sqrt (2 * Real.pi) :=
    Real.one_le_sqrt.mpr (by linarith [Real.two_le_pi])
  have hK_ge48 : (48 : ℝ) ≤ inhomTrilConst := by
    rw [inhomTrilConst_def]; linarith [h2pi_ge]
  have hK_ge12 : (12 : ℝ) ≤ inhomTrilConst := by linarith
  have hR_nn : 0 ≤ inhomTrilConst * Real.sqrt (1 + T) * R_u * R_v * R_w := by
    have := inhomTrilConst_pos; positivity
  set Q : ℝ → ℝ → Torus → ℝ := fun s y ξ ↦ fputCollisionTrilinear (u s y) (v s y) (w s y) ξ
  have hQ_m : Measurable (fun q : ℝ × ℝ × Torus ↦ Q q.1 q.2.1 q.2.2) :=
    measurable_fputCollisionTrilinear_triple hu.2.1 hv.2.1 hw.2.1
  have hdu_enorm : ∀ {t : ℝ}, t ∈ Icc 0 T → ∀ x ξ,
      ‖duhamelTril u v w t x ξ‖ₑ ≤
        ∫⁻ s in Ioc (0 : ℝ) t, ‖Q s (x - (t - s) * fputGroupVelocity ξ) ξ‖ₑ ∂volume := by
    intro t ht x ξ
    rw [duhamelTril_def, intervalIntegral.integral_of_le ht.1]
    exact eNorm_integral_le_lintegral_eNorm _
  refine ⟨hR_nn, measurable_duhamelTril hu.2.1 hv.2.1 hw.2.1, ?_, ?_, ?_, ?_⟩
  · -- (1) Weighted L^∞ bound
    intro t ht x ξ
    have hw1 : fputDispersion ξ ^ (1 / 2 : ℝ) ≤ 1 :=
      Real.rpow_le_one (fputDispersion_nonneg ξ) (fputDispersion_le_one ξ) (by positivity)
    have hnn : 0 ≤ fputDispersion ξ ^ (1 / 2 : ℝ) := Real.rpow_nonneg (fputDispersion_nonneg ξ) _
    have habs_le : |duhamelTril u v w t x ξ| ≤ 12 * Real.sqrt (1 + T) * R_u * R_v * R_w := by
      have he : ‖duhamelTril u v w t x ξ‖ₑ ≤
          ENNReal.ofReal (12 * Real.sqrt (1 + T) * R_u * R_v * R_w) := by
        calc ‖duhamelTril u v w t x ξ‖ₑ
            ≤ ∫⁻ s in Ioc (0 : ℝ) t, ENNReal.ofReal (6 * R_u * R_v * R_w) *
                ENNReal.ofReal (1 / Real.sqrt (1 + s)) ∂volume := by
              refine (hdu_enorm ht x ξ).trans (setLIntegral_mono' measurableSet_Ioc fun s hs ↦ ?_)
              have hsT : s ∈ Icc 0 T := ⟨hs.1.le, hs.2.trans ht.2⟩
              refine (enorm_Q_le_of_inhomDispBound hu hv hw hsT _ ξ).trans_eq ?_
              rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
          _ = ENNReal.ofReal (6 * R_u * R_v * R_w) *
                ∫⁻ s in Ioc (0 : ℝ) t, ENNReal.ofReal (1 / Real.sqrt (1 + s)) ∂volume :=
              lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
          _ ≤ ENNReal.ofReal (6 * R_u * R_v * R_w) * ENNReal.ofReal (2 * Real.sqrt (1 + t)) :=
              mul_le_mul_of_nonneg_left (lintegral_inv_sqrt_one_add_le ht.1) zero_le
          _ ≤ ENNReal.ofReal (6 * R_u * R_v * R_w) * ENNReal.ofReal (2 * Real.sqrt (1 + T)) :=
              mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal (by
                gcongr; exact ht.2)) zero_le
          _ = ENNReal.ofReal (12 * Real.sqrt (1 + T) * R_u * R_v * R_w) := by
              rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
      rwa [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_le_ofReal_iff (by positivity)] at he
    calc fputDispersion ξ ^ (1 / 2 : ℝ) * |duhamelTril u v w t x ξ|
        ≤ 1 * |duhamelTril u v w t x ξ| := mul_le_mul_of_nonneg_right hw1 (abs_nonneg _)
      _ = |duhamelTril u v w t x ξ| := one_mul _
      _ ≤ 12 * Real.sqrt (1 + T) * R_u * R_v * R_w := habs_le
      _ ≤ inhomTrilConst * Real.sqrt (1 + T) * R_u * R_v * R_w := by gcongr
  · -- (2) L^1_{x, ξ} bound
    intro t ht
    have hm_ker : Measurable (fun q : (ℝ × Torus) × ℝ ↦
        ‖Q q.2 (q.1.1 - (t - q.2) * fputGroupVelocity q.1.2) q.1.2‖ₑ) :=
      (hQ_m.comp (measurable_snd.prodMk (((measurable_fst.comp measurable_fst).sub
        ((measurable_const.sub measurable_snd).mul
          (measurable_fputGroupVelocity.comp (measurable_snd.comp measurable_fst)))).prodMk
        (measurable_snd.comp measurable_fst)))).eNorm
    calc ∫⁻ p : ℝ × Torus, ‖duhamelTril u v w t p.1 p.2‖ₑ ∂(volume.prod μB)
        ≤ ∫⁻ p : ℝ × Torus, ∫⁻ s in Ioc (0 : ℝ) t,
            ‖Q s (p.1 - (t - s) * fputGroupVelocity p.2) p.2‖ₑ ∂volume ∂(volume.prod μB) :=
          lintegral_mono fun p ↦ hdu_enorm ht p.1 p.2
      _ = ∫⁻ s in Ioc (0 : ℝ) t, ∫⁻ p : ℝ × Torus,
            ‖Q s (p.1 - (t - s) * fputGroupVelocity p.2) p.2‖ₑ ∂(volume.prod μB) ∂volume :=
          lintegral_lintegral_swap hm_ker.aemeasurable
      _ = ∫⁻ s in Ioc (0 : ℝ) t, ∫⁻ p : ℝ × Torus, ‖Q s p.1 p.2‖ₑ ∂(volume.prod μB) ∂volume := by
          refine setLIntegral_congr_fun measurableSet_Ioc fun s _ ↦ ?_
          have hQs : Measurable (fun p : ℝ × Torus ↦ ‖Q s p.1 p.2‖ₑ) :=
            (hQ_m.comp (measurable_const.prodMk (measurable_fst.prodMk measurable_snd))).eNorm
          exact (measurePreserving_transportShear (t - s)).lintegral_comp hQs
      _ ≤ ∫⁻ s in Ioc (0 : ℝ) t, ENNReal.ofReal (6 * R_u * R_v * R_w) *
            ENNReal.ofReal (1 / (1 + s)) ∂volume := by
          refine setLIntegral_mono' measurableSet_Ioc fun s hs ↦ ?_
          refine (lintegral_Q_prod_le hu hv hw ⟨hs.1.le, hs.2.trans ht.2⟩).trans_eq ?_
          rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
      _ = ENNReal.ofReal (6 * R_u * R_v * R_w) *
            ∫⁻ s in Ioc (0 : ℝ) t, ENNReal.ofReal (1 / (1 + s)) ∂volume :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal (6 * R_u * R_v * R_w) * ENNReal.ofReal (2 * Real.sqrt (1 + t)) :=
          mul_le_mul_of_nonneg_left (lintegral_inv_one_add_le ht.1) zero_le
      _ ≤ ENNReal.ofReal (inhomTrilConst * Real.sqrt (1 + T) * R_u * R_v * R_w) := by
          rw [← ENNReal.ofReal_mul (by positivity)]
          apply ENNReal.ofReal_le_ofReal
          have hst : Real.sqrt (1 + t) ≤ Real.sqrt (1 + T) := Real.sqrt_le_sqrt (by linarith [ht.2])
          have : 6 * R_u * R_v * R_w * (2 * Real.sqrt (1 + t)) =
              12 * Real.sqrt (1 + t) * R_u * R_v * R_w := by ring
          rw [this]; gcongr
  · -- (3) L^2_x dispersive norm of dispHalfL1
    intro t ht
    set F : ℝ → ℝ → ℝ≥0∞ := fun s x ↦ ∫⁻ ξ : Torus,
      ENNReal.ofReal (fputDispersion ξ ^ (1 / 2 : ℝ)) *
        ‖Q s (x - (t - s) * fputGroupVelocity ξ) ξ‖ₑ ∂μB
    have hm_integrand : Measurable (fun p : (ℝ × ℝ) × Torus ↦
        ENNReal.ofReal (fputDispersion p.2 ^ (1 / 2 : ℝ)) *
          ‖Q p.1.1 (p.1.2 - (t - p.1.1) * fputGroupVelocity p.2) p.2‖ₑ) :=
      (ENNReal.measurable_ofReal.comp
        ((measurable_fputDispersion.comp measurable_snd).pow_const _)).mul
        ((hQ_m.comp ((measurable_fst.comp measurable_fst).prodMk
          (((measurable_snd.comp measurable_fst).sub
            ((measurable_const.sub (measurable_fst.comp measurable_fst)).mul
              (measurable_fputGroupVelocity.comp measurable_snd))).prodMk measurable_snd))).eNorm)
    have hmF : Measurable (Function.uncurry F) := hm_integrand.lintegral_prod_right'
    have hdisp_le : ∀ x : ℝ, dispHalfL1 (duhamelTril u v w t x) ≤
        ∫⁻ s in Ioc (0 : ℝ) t, F s x ∂volume := fun x ↦ by
      rw [dispHalfL1_def]
      have hmx : Measurable (fun p : Torus × ℝ ↦
          ENNReal.ofReal (fputDispersion p.1 ^ (1 / 2 : ℝ)) *
            ‖Q p.2 (x - (t - p.2) * fputGroupVelocity p.1) p.1‖ₑ) :=
        hm_integrand.comp ((measurable_snd.prodMk measurable_const).prodMk measurable_fst)
      calc ∫⁻ ξ : Torus, ENNReal.ofReal (fputDispersion ξ ^ (1 / 2 : ℝ)) *
              ‖duhamelTril u v w t x ξ‖ₑ ∂μB
          ≤ ∫⁻ ξ : Torus, ENNReal.ofReal (fputDispersion ξ ^ (1 / 2 : ℝ)) *
              ∫⁻ s in Ioc (0 : ℝ) t, ‖Q s (x - (t - s) * fputGroupVelocity ξ) ξ‖ₑ ∂volume ∂μB :=
            lintegral_mono fun ξ ↦ mul_le_mul_of_nonneg_left (hdu_enorm ht x ξ) zero_le
        _ = ∫⁻ ξ : Torus, ∫⁻ s in Ioc (0 : ℝ) t, ENNReal.ofReal (fputDispersion ξ ^ (1 / 2 : ℝ)) *
              ‖Q s (x - (t - s) * fputGroupVelocity ξ) ξ‖ₑ ∂volume ∂μB :=
            lintegral_congr fun ξ ↦ (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).symm
        _ = ∫⁻ s in Ioc (0 : ℝ) t, F s x ∂volume := lintegral_lintegral_swap hmx.aemeasurable
    have hm_lhs := measurable_dispHalfL1_slice (measurable_duhamelTril hu.2.1 hv.2.1 hw.2.1) t
    have hm_rhs : Measurable (fun x : ℝ ↦ ∫⁻ s in Ioc (0 : ℝ) t, F s x ∂volume) :=
      (hmF.comp measurable_swap).lintegral_prod_right'
    have hmink : eLpNorm (fun x : ℝ ↦ dispHalfL1 (duhamelTril u v w t x)) 2 volume ≤
        ∫⁻ s in Ioc (0 : ℝ) t, eLpNorm (F s) 2 volume ∂volume :=
      (eLpNorm_two_mono_ennreal hm_lhs hm_rhs hdisp_le).trans
        (eLpNorm_two_lintegral_le (μ := volume.restrict (Ioc 0 t)) (ν := volume) hmF)
    have hslice : ∀ s ∈ Ioo (0 : ℝ) t,
        eLpNorm (F s) 2 volume ≤ ENNReal.ofReal (12 * R_u * R_v * R_w) *
          ENNReal.ofReal (1 / (Real.sqrt (t - s) * Real.sqrt (1 + s))) := by
      intro s hs
      have hτ : 0 < t - s := sub_pos.mpr hs.2
      have hQs_m : Measurable (Function.uncurry (Q s)) :=
        hQ_m.comp (measurable_const.prodMk (measurable_fst.prodMk measurable_snd))
      have hFs_eq : F s = fun x ↦ eLpNorm (fun ξ ↦ fputDispersion ξ ^ (1 / 2 : ℝ) *
          freePhononTransport (t - s) (Q s) x ξ) 1 μB := funext fun x ↦ by
        have hm_tr : Measurable (fun ξ ↦ freePhononTransport (t - s) (Q s) x ξ) := by
          rw [show (fun ξ ↦ freePhononTransport (t - s) (Q s) x ξ) = fun ξ ↦
              Q s (x - (t - s) * fputGroupVelocity ξ) ξ from
            funext fun _ ↦ freePhononTransport_def _ _ _ _]
          exact hQs_m.comp ((measurable_const.sub (measurable_const.mul
            measurable_fputGroupVelocity)).prodMk measurable_id)
        rw [← dispHalfL1_eq_eLpNorm_one hm_tr.aestronglyMeasurable, dispHalfL1_def]
        exact lintegral_congr fun ξ ↦ by rw [freePhononTransport_def]
      have hdisp := eLpNorm_freePhononTransport_l2_l1_le hτ hQs_m.aestronglyMeasurable
      have hm_y2 : Measurable (fun y : ℝ ↦ eLpNorm (Q s y) 2 μB) := by
        have heq : (fun y : ℝ ↦ eLpNorm (Q s y) 2 μB) = fun y ↦
            (∫⁻ ξ : Torus, ‖Q s y ξ‖ₑ ^ (2 : ℝ) ∂μB) ^ (1 / 2 : ℝ) := funext fun y ↦ by
          have hmy : Measurable (Q s y) := hQs_m.comp (measurable_const.prodMk measurable_id)
          rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
            hmy.aestronglyMeasurable]
          simp only [ENNReal.toReal_ofNat, one_div]
        rw [heq]; exact ((hQs_m.eNorm.pow_const (2 : ℝ)).lintegral_prod_right').pow_const _
      have hl1_eq : eLpNorm (fun y : ℝ ↦ eLpNorm (Q s y) 2 μB) 1 volume =
          ∫⁻ y : ℝ, eLpNorm (Q s y) 2 μB ∂volume := by
        rw [eLpNorm_one_eq_lintegral_eNorm hm_y2.stronglyMeasurable.aestronglyMeasurable]
        simp only [eNorm_eq_self]
      rw [hFs_eq]
      refine hdisp.trans ?_
      rw [hl1_eq]
      refine (mul_le_mul_of_nonneg_left
        (lintegral_eLpNorm_two_Q_le hu hv hw ⟨hs.1.le, hs.2.le.trans ht.2⟩) zero_le).trans_eq ?_
      rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      congr 1; ring
    have hL2_le : eLpNorm (fun x : ℝ ↦ dispHalfL1 (duhamelTril u v w t x)) 2 volume ≤
        ENNReal.ofReal (48 * R_u * R_v * R_w) := by
      calc eLpNorm (fun x : ℝ ↦ dispHalfL1 (duhamelTril u v w t x)) 2 volume
          ≤ ∫⁻ s in Ioo (0 : ℝ) t, eLpNorm (F s) 2 volume ∂volume := by
            rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc]; exact hmink
        _ ≤ ∫⁻ s in Ioo (0 : ℝ) t, ENNReal.ofReal (12 * R_u * R_v * R_w) *
              ENNReal.ofReal (1 / (Real.sqrt (t - s) * Real.sqrt (1 + s))) ∂volume :=
            setLIntegral_mono' measurableSet_Ioo hslice
        _ = ENNReal.ofReal (12 * R_u * R_v * R_w) *
              ∫⁻ s in Ioc (0 : ℝ) t,
                ENNReal.ofReal (1 / (Real.sqrt (t - s) * Real.sqrt (1 + s))) ∂volume := by
            rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
              Measure.restrict_congr_set Ioo_ae_eq_Ioc]
        _ ≤ ENNReal.ofReal (12 * R_u * R_v * R_w) * ENNReal.ofReal 4 :=
            mul_le_mul_of_nonneg_left (lintegral_inv_sqrt_sub_mul_sqrt_one_add_le ht.1) zero_le
        _ = ENNReal.ofReal (48 * R_u * R_v * R_w) := by
            rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
    calc ENNReal.ofReal ((1 + t) ^ (1 / 2 : ℝ)) *
            eLpNorm (fun x : ℝ ↦ dispHalfL1 (duhamelTril u v w t x)) 2 volume
        ≤ ENNReal.ofReal (Real.sqrt (1 + T)) * ENNReal.ofReal (48 * R_u * R_v * R_w) := by
          rw [← Real.sqrt_eq_rpow]
          exact mul_le_mul' (ENNReal.ofReal_le_ofReal (Real.sqrt_le_sqrt (by linarith [ht.2])))
            hL2_le
      _ = ENNReal.ofReal (48 * Real.sqrt (1 + T) * R_u * R_v * R_w) := by
          rw [← ENNReal.ofReal_mul (Real.sqrt_nonneg _)]; congr 1; ring
      _ ≤ ENNReal.ofReal (inhomTrilConst * Real.sqrt (1 + T) * R_u * R_v * R_w) :=
          ENNReal.ofReal_le_ofReal (by gcongr)
  · -- (4) Pointwise-in-x dispersive norm of dispHalfL1
    intro t ht x
    set P : ℝ → ℝ → ℝ≥0∞ := fun s y ↦
      dispHalfL1 (u s y) * ENNReal.ofReal (R_v * R_w) +
        ENNReal.ofReal R_u * dispHalfL1 (v s y) * ENNReal.ofReal R_w +
        ENNReal.ofReal (R_u * R_v) * dispHalfL1 (w s y)
    have hP_m : ∀ s, Measurable (P s) := fun s ↦ by
      have hdu := measurable_dispHalfL1_slice hu.2.1 s
      have hdv := measurable_dispHalfL1_slice hv.2.1 s
      have hdw := measurable_dispHalfL1_slice hw.2.1 s
      fun_prop
    have hP_l2 : ∀ s ∈ Icc 0 T, eLpNorm (P s) 2 volume ≤
        ENNReal.ofReal (3 * R_u * R_v * R_w / Real.sqrt (1 + s)) := fun s hs ↦ by
      have hdu := measurable_dispHalfL1_slice hu.2.1 s
      have hdv := measurable_dispHalfL1_slice hv.2.1 s
      have hdw := measurable_dispHalfL1_slice hw.2.1 s
      have hsc : ∀ (c : ℝ≥0∞) (f : ℝ → ℝ≥0∞), Measurable f →
          eLpNorm (fun y ↦ c * f y) 2 volume = c * eLpNorm f 2 volume := fun c f hf ↦ by
        have hcf : Measurable (fun y ↦ c * f y) := measurable_const.mul hf
        rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
            hcf.stronglyMeasurable.aestronglyMeasurable,
          eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
            hf.stronglyMeasurable.aestronglyMeasurable]
        simp only [ENNReal.toReal_ofNat, one_div, eNorm_eq_self,
          ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2)]
        rw [lintegral_const_mul _ (hf.pow_const (2 : ℝ)),
          ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
          show (2 : ℝ) * (2 : ℝ)⁻¹ = 1 by norm_num, ENNReal.rpow_one]
      have hmA : Measurable (fun y ↦ dispHalfL1 (u s y) * ENNReal.ofReal (R_v * R_w)) :=
        hdu.mul measurable_const
      have hmB : Measurable (fun y ↦ ENNReal.ofReal R_u * dispHalfL1 (v s y) * ENNReal.ofReal R_w)
        :=
        (measurable_const.mul hdv).mul measurable_const
      have hmAB : Measurable (fun y ↦ dispHalfL1 (u s y) * ENNReal.ofReal (R_v * R_w) +
          ENNReal.ofReal R_u * dispHalfL1 (v s y) * ENNReal.ofReal R_w) := hmA.add hmB
      have hmC : Measurable (fun y ↦ ENNReal.ofReal (R_u * R_v) * dispHalfL1 (w s y)) :=
        measurable_const.mul hdw
      have h1 := eLpNorm_two_add_le_ennreal hmAB hmC
      have h2 := eLpNorm_two_add_le_ennreal hmA hmB
      have htA : eLpNorm (fun y ↦ dispHalfL1 (u s y) * ENNReal.ofReal (R_v * R_w)) 2 volume ≤
          ENNReal.ofReal (R_v * R_w) * ENNReal.ofReal (R_u / Real.sqrt (1 + s)) := by
        rw [show (fun y ↦ dispHalfL1 (u s y) * ENNReal.ofReal (R_v * R_w)) =
            fun y ↦ ENNReal.ofReal (R_v * R_w) * dispHalfL1 (u s y) by ext y; ring,
          hsc _ _ hdu]
        exact mul_le_mul_of_nonneg_left (eLpNorm_dispHalfL1_le_div_sqrt hu hs) zero_le
      have htB : eLpNorm (fun y ↦ ENNReal.ofReal R_u * dispHalfL1 (v s y) * ENNReal.ofReal R_w)
          2 volume ≤
          ENNReal.ofReal (R_u * R_w) * ENNReal.ofReal (R_v / Real.sqrt (1 + s)) := by
        rw [show (fun y ↦ ENNReal.ofReal R_u * dispHalfL1 (v s y) * ENNReal.ofReal R_w) =
            fun y ↦ ENNReal.ofReal (R_u * R_w) * dispHalfL1 (v s y) by
              ext y; rw [ENNReal.ofReal_mul hRu]; ring, hsc _ _ hdv]
        exact mul_le_mul_of_nonneg_left (eLpNorm_dispHalfL1_le_div_sqrt hv hs) zero_le
      have htC : eLpNorm (fun y ↦ ENNReal.ofReal (R_u * R_v) * dispHalfL1 (w s y)) 2 volume ≤
          ENNReal.ofReal (R_u * R_v) * ENNReal.ofReal (R_w / Real.sqrt (1 + s)) := by
        rw [hsc _ _ hdw]
        exact mul_le_mul_of_nonneg_left (eLpNorm_dispHalfL1_le_div_sqrt hw hs) zero_le
      calc eLpNorm (P s) 2 volume
          ≤ ENNReal.ofReal (R_v * R_w) * ENNReal.ofReal (R_u / Real.sqrt (1 + s)) +
              ENNReal.ofReal (R_u * R_w) * ENNReal.ofReal (R_v / Real.sqrt (1 + s)) +
              ENNReal.ofReal (R_u * R_v) * ENNReal.ofReal (R_w / Real.sqrt (1 + s)) :=
            h1.trans (add_le_add (h2.trans (add_le_add htA htB)) htC)
        _ = ENNReal.ofReal (3 * R_u * R_v * R_w / Real.sqrt (1 + s)) := by
            rw [← ENNReal.ofReal_mul (mul_nonneg hRv hRw),
              ← ENNReal.ofReal_mul (mul_nonneg hRu hRw),
              ← ENNReal.ofReal_mul (mul_nonneg hRu hRv),
              ← ENNReal.ofReal_add (by positivity) (by positivity),
              ← ENNReal.ofReal_add (by positivity) (by positivity)]
            congr 1; ring
    have hmx : Measurable (fun p : Torus × ℝ ↦ ENNReal.ofReal (fputDispersion p.1 ^ (1 / 2 : ℝ)) *
        ‖Q p.2 (x - (t - p.2) * fputGroupVelocity p.1) p.1‖ₑ) :=
      (ENNReal.measurable_ofReal.comp
        ((measurable_fputDispersion.comp measurable_fst).pow_const _)).mul
        ((hQ_m.comp (measurable_snd.prodMk ((measurable_const.sub
          ((measurable_const.sub measurable_snd).mul
            (measurable_fputGroupVelocity.comp measurable_fst))).prodMk measurable_fst))).eNorm)
    have hdisp_x : dispHalfL1 (duhamelTril u v w t x) ≤
        ENNReal.ofReal (48 * Real.sqrt (2 * Real.pi) * R_u * R_v * R_w) := by
      calc dispHalfL1 (duhamelTril u v w t x)
          ≤ ∫⁻ ξ : Torus, ∫⁻ s in Ioc (0 : ℝ) t, ENNReal.ofReal (fputDispersion ξ ^ (1 / 2 : ℝ)) *
              ‖Q s (x - (t - s) * fputGroupVelocity ξ) ξ‖ₑ ∂volume ∂μB := by
            rw [dispHalfL1_def]
            refine lintegral_mono fun ξ ↦ ?_
            rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
            exact mul_le_mul_of_nonneg_left (hdu_enorm ht x ξ) zero_le
        _ = ∫⁻ s in Ioo (0 : ℝ) t, ∫⁻ ξ : Torus, ENNReal.ofReal (fputDispersion ξ ^ (1 / 2 : ℝ)) *
              ‖Q s (x - (t - s) * fputGroupVelocity ξ) ξ‖ₑ ∂μB ∂volume := by
            rw [lintegral_lintegral_swap hmx.aemeasurable,
              Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
        _ ≤ ∫⁻ s in Ioo (0 : ℝ) t, ENNReal.ofReal 2 *
              ∫⁻ ξ : Torus, ENNReal.ofReal (fputDispersion ξ ^ (1 / 2 : ℝ)) *
                P s (x - (t - s) * fputGroupVelocity ξ) ∂μB ∂volume := by
            refine setLIntegral_mono' measurableSet_Ioo fun s hs ↦ ?_
            rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
            refine lintegral_mono fun ξ ↦ ?_
            have hsT : s ∈ Icc 0 T := ⟨hs.1.le, hs.2.le.trans ht.2⟩
            have hmu_y : Measurable (u s (x - (t - s) * fputGroupVelocity ξ)) :=
              hu.2.1.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))
            have hmv_y : Measurable (v s (x - (t - s) * fputGroupVelocity ξ)) :=
              hv.2.1.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))
            have hmw_y : Measurable (w s (x - (t - s) * fputGroupVelocity ξ)) :=
              hw.2.1.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))
            have hle := abs_fputCollisionTrilinear_le hmu_y hmv_y hmw_y hRu hRv hRw
              (hu.2.2.1 s hsT _) (hv.2.2.1 s hsT _) (hw.2.2.1 s hsT _) ξ
            calc ENNReal.ofReal (fputDispersion ξ ^ (1 / 2 : ℝ)) *
                    ‖Q s (x - (t - s) * fputGroupVelocity ξ) ξ‖ₑ
                ≤ ENNReal.ofReal (fputDispersion ξ ^ (1 / 2 : ℝ)) *
                    (ENNReal.ofReal 2 * P s (x - (t - s) * fputGroupVelocity ξ)) :=
                  mul_le_mul_of_nonneg_left hle zero_le
              _ = _ := by ring
        _ ≤ ∫⁻ s in Ioo (0 : ℝ) t, ENNReal.ofReal (12 * Real.sqrt (2 * Real.pi) * R_u * R_v * R_w) *
              ENNReal.ofReal (1 / (Real.sqrt (t - s) * Real.sqrt (1 + s))) ∂volume := by
            refine setLIntegral_mono' measurableSet_Ioo fun s hs ↦ ?_
            have hτ : 0 < t - s := sub_pos.mpr hs.2
            have hsT : s ∈ Icc 0 T := ⟨hs.1.le, hs.2.le.trans ht.2⟩
            have hstep := lintegral_disp_rpow_half_mul_transport_le hτ x (hP_m s)
            calc ENNReal.ofReal 2 * ∫⁻ ξ : Torus, ENNReal.ofReal (fputDispersion ξ ^ (1 / 2 : ℝ)) *
                    P s (x - (t - s) * fputGroupVelocity ξ) ∂μB
                ≤ ENNReal.ofReal 2 * (ENNReal.ofReal (2 * Real.sqrt (2 * Real.pi) /
                    Real.sqrt (t - s)) * ENNReal.ofReal (3 * R_u * R_v * R_w / Real.sqrt (1 +
                      s))) :=
                  mul_le_mul_of_nonneg_left (hstep.trans (mul_le_mul_of_nonneg_left (hP_l2 s hsT)
                    zero_le)) zero_le
              _ = ENNReal.ofReal (12 * Real.sqrt (2 * Real.pi) * R_u * R_v * R_w) *
                    ENNReal.ofReal (1 / (Real.sqrt (t - s) * Real.sqrt (1 + s))) := by
                  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul zero_le_two,
                    ← ENNReal.ofReal_mul (by positivity)]
                  congr 1; ring
        _ = ENNReal.ofReal (12 * Real.sqrt (2 * Real.pi) * R_u * R_v * R_w) *
              ∫⁻ s in Ioc (0 : ℝ) t,
                ENNReal.ofReal (1 / (Real.sqrt (t - s) * Real.sqrt (1 + s))) ∂volume := by
            rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
              Measure.restrict_congr_set Ioo_ae_eq_Ioc]
        _ ≤ ENNReal.ofReal (12 * Real.sqrt (2 * Real.pi) * R_u * R_v * R_w) * ENNReal.ofReal 4 :=
            mul_le_mul_of_nonneg_left (lintegral_inv_sqrt_sub_mul_sqrt_one_add_le ht.1) zero_le
        _ = ENNReal.ofReal (48 * Real.sqrt (2 * Real.pi) * R_u * R_v * R_w) := by
            rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
    calc ENNReal.ofReal ((1 + t) ^ (1 / 2 : ℝ)) * dispHalfL1 (duhamelTril u v w t x)
        ≤ ENNReal.ofReal (Real.sqrt (1 + T)) *
            ENNReal.ofReal (48 * Real.sqrt (2 * Real.pi) * R_u * R_v * R_w) := by
          rw [← Real.sqrt_eq_rpow]
          exact mul_le_mul' (ENNReal.ofReal_le_ofReal (Real.sqrt_le_sqrt (by linarith [ht.2])))
            hdisp_x
      _ = ENNReal.ofReal (inhomTrilConst * Real.sqrt (1 + T) * R_u * R_v * R_w) := by
          rw [← ENNReal.ofReal_mul (Real.sqrt_nonneg _), inhomTrilConst_def]; congr 1; ring

/-- Universal constant for the linear free-transport bound on `InhomDispBound`. -/
def inhomLinConst : ℝ := 20

theorem inhomLinConst_def : inhomLinConst = 20 := by rfl

theorem inhomLinConst_pos : 0 < inhomLinConst := by rw [inhomLinConst_def]; norm_num

private lemma essSup_eq_iSup_lp_prob {μ : Measure Torus} [IsProbabilityMeasure μ]
    {h : Torus → ℝ≥0∞} (hh : Measurable h) :
    essSup h μ =
      ⨆ n : ℕ, (∫⁻ ξ, h ξ ^ ((n + 1 : ℕ) : ℝ) ∂μ) ^ (1 / ((n + 1 : ℕ) : ℝ)) := by
  set S := ⨆ n : ℕ, (∫⁻ ξ, h ξ ^ ((n + 1 : ℕ) : ℝ) ∂μ) ^ (1 / ((n + 1 : ℕ) : ℝ))
  refine le_antisymm ?_ (iSup_le fun n ↦ ?_)
  · by_cases htop : S = ⊤
    · rw [htop]; exact le_top
    refine essSup_le_of_ae_le S ?_
    by_contra hnot
    have hpos : 0 < μ {ξ | S < h ξ} := by
      change ¬(∀ᵐ ξ ∂μ, h ξ ≤ S) at hnot
      rw [ae_iff] at hnot
      exact pos_iff_ne_zero.mpr (by simpa [not_le] using hnot)
    have hunion : {ξ | S < h ξ} = ⋃ k : ℕ, {ξ | S + (((k + 1 : ℕ) : ℝ≥0∞))⁻¹ ≤ h ξ} := by
      ext ξ; simp only [mem_ofPred_eq, mem_iUnion]
      constructor
      · intro hlt
        obtain ⟨k, hk⟩ := ENNReal.exists_inv_nat_lt (tsub_pos_of_lt hlt).ne'
        refine ⟨k, ?_⟩
        have hle : (((k + 1 : ℕ) : ℝ≥0∞))⁻¹ ≤ h ξ - S :=
          (ENNReal.inv_le_inv.mpr (Nat.cast_le.mpr (Nat.le_succ k))).trans hk.le
        exact (add_le_add le_rfl hle).trans (by rw [add_tsub_cancel_of_le hlt.le])
      · rintro ⟨k, hk⟩
        have hinv_pos : (0 : ℝ≥0∞) < (((k + 1 : ℕ) : ℝ≥0∞))⁻¹ :=
          ENNReal.inv_pos.mpr (ENNReal.natCast_ne_top _)
        exact (ENNReal.lt_add_right htop hinv_pos.ne').trans_le hk
    have hex : ∃ k : ℕ, 0 < μ {ξ | S + (((k + 1 : ℕ) : ℝ≥0∞))⁻¹ ≤ h ξ} := by
      by_contra hall; push Not at hall
      have h0 : μ {ξ | S < h ξ} = 0 := by
        rw [hunion]; exact measure_iUnion_null fun k ↦ le_antisymm (hall k) zero_le
      exact hpos.ne' h0
    obtain ⟨k, hk_pos⟩ := hex
    set E := {ξ | S + (((k + 1 : ℕ) : ℝ≥0∞))⁻¹ ≤ h ξ}
    set c := S + (((k + 1 : ℕ) : ℝ≥0∞))⁻¹
    have hE_m : MeasurableSet E := measurableSet_le measurable_const hh
    have hE_lt : μ E < ⊤ := (measure_mono (subset_univ E)).trans_lt (by simp)
    have hc_gt : S < c :=
      ENNReal.lt_add_right htop (ENNReal.inv_pos.mpr (ENNReal.natCast_ne_top _)).ne'
    have hbd : ∀ n : ℕ, c * (μ E) ^ (1 / ((n + 1 : ℕ) : ℝ)) ≤ S := fun n ↦ by
      have hp : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
      have h1 : c ^ ((n + 1 : ℕ) : ℝ) * μ E ≤ ∫⁻ ξ, h ξ ^ ((n + 1 : ℕ) : ℝ) ∂μ := by
        rw [← setLIntegral_const]
        exact (setLIntegral_mono' hE_m fun ξ hξ ↦
          ENNReal.rpow_le_rpow hξ hp.le).trans (setLIntegral_le_lintegral E _)
      calc c * (μ E) ^ (1 / ((n + 1 : ℕ) : ℝ))
          = (c ^ ((n + 1 : ℕ) : ℝ) * μ E) ^ (1 / ((n + 1 : ℕ) : ℝ)) := by
            rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
              mul_one_div_cancel hp.ne', ENNReal.rpow_one]
        _ ≤ (∫⁻ ξ, h ξ ^ ((n + 1 : ℕ) : ℝ) ∂μ) ^ (1 / ((n + 1 : ℕ) : ℝ)) :=
            ENNReal.rpow_le_rpow h1 (by positivity)
        _ ≤ S := le_iSup (fun m : ℕ ↦
            (∫⁻ ξ, h ξ ^ ((m + 1 : ℕ) : ℝ) ∂μ) ^ (1 / ((m + 1 : ℕ) : ℝ))) n
    have htend : Tendsto (fun n : ℕ ↦ c * (μ E) ^ (1 / ((n + 1 : ℕ) : ℝ))) atTop (𝓝 (c * 1)) := by
      have h0 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n + 1 : ℕ) : ℝ)) atTop (𝓝 0) := by
        simpa only [Nat.cast_add, Nat.cast_one] using tendsto_one_div_add_atTop_nhds_zero_nat
      have hr_pos : 0 < (μ E).toReal := ENNReal.toReal_pos hk_pos.ne' hE_lt.ne
      have hreal : Tendsto (fun n : ℕ ↦ (μ E).toReal ^ (1 / ((n + 1 : ℕ) : ℝ)))
          atTop (𝓝 ((μ E).toReal ^ (0 : ℝ))) :=
        (Real.continuousAt_const_rpow hr_pos.ne').tendsto.comp h0
      rw [Real.rpow_zero] at hreal
      have hrp : Tendsto (fun n : ℕ ↦ (μ E) ^ (1 / ((n + 1 : ℕ) : ℝ))) atTop (𝓝 1) := by
        have hof := ENNReal.continuous_ofReal.continuousAt.tendsto.comp hreal
        rw [ENNReal.ofReal_one] at hof
        refine hof.congr fun n ↦ ?_
        rw [Function.comp_apply, ← ENNReal.ofReal_rpow_of_nonneg hr_pos.le (by positivity),
          ENNReal.ofReal_toReal hE_lt.ne]
      have hc_top : c ≠ ⊤ :=
        ENNReal.add_ne_top.mpr ⟨htop,
          ENNReal.inv_ne_top.mpr (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k))⟩
      exact ENNReal.Tendsto.const_mul hrp (Or.inr hc_top)
    have hle : c * 1 ≤ S := le_of_tendsto htend (Eventually.of_forall hbd)
    rw [mul_one] at hle
    exact not_lt.mpr hle hc_gt
  · have hp : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    calc (∫⁻ ξ, h ξ ^ ((n + 1 : ℕ) : ℝ) ∂μ) ^ (1 / ((n + 1 : ℕ) : ℝ))
        ≤ (∫⁻ _ : Torus, (essSup h μ) ^ ((n + 1 : ℕ) : ℝ) ∂μ) ^ (1 / ((n + 1 : ℕ) : ℝ)) :=
          ENNReal.rpow_le_rpow (lintegral_mono_ae ((ae_le_essSup (f := h) (μ := μ)).mono
            fun ξ hξ ↦ ENNReal.rpow_le_rpow hξ hp.le)) (by positivity)
      _ = essSup h μ := by
          rw [lintegral_const, measure_univ, mul_one, ← ENNReal.rpow_mul,
            mul_one_div_cancel hp.ne', ENNReal.rpow_one]

private lemma measurable_eLpNorm_top_brillouin {K : ℝ × Torus → ℝ} (hK : Measurable K) :
    Measurable (fun x : ℝ ↦ eLpNorm (fun ξ : Torus ↦ K (x, ξ)) ⊤ μB) := by
  have h2pi : (0 : NNReal) < Real.toNNReal (2 * Real.pi) :=
    Real.toNNReal_pos.mpr Real.two_pi_pos
  set c : NNReal := (Real.toNNReal (2 * Real.pi))⁻¹
  have hc0 : c ≠ 0 := inv_ne_zero h2pi.ne'
  set μ₀ : Measure Torus := c • μB
  have : IsProbabilityMeasure μ₀ := ⟨by
    simp only [μ₀, smul_apply, brillouinMeasure_univ, ENNReal.smul_def, smul_eq_mul,
      ENNReal.ofReal, c]
    rw [← ENNReal.coe_mul, inv_mul_cancel₀ h2pi.ne', ENNReal.coe_one]⟩
  have heq : (fun x : ℝ ↦ eLpNorm (fun ξ : Torus ↦ K (x, ξ)) ⊤ μB) = fun x ↦
      ⨆ n : ℕ, (∫⁻ ξ : Torus, ‖K (x, ξ)‖ₑ ^ ((n + 1 : ℕ) : ℝ) ∂μ₀) ^ (1 / ((n + 1 : ℕ) : ℝ)) := by
    ext x
    have hKx : Measurable (fun ξ : Torus ↦ K (x, ξ)) :=
      hK.comp (measurable_const.prodMk measurable_id)
    rw [eLpNorm_exponent_top, ← eLpNormEssSup_smul_measure hc0, eLpNormEssSup]
    · exact essSup_eq_iSup_lp_prob hKx.eNorm
    · exact hKx.aestronglyMeasurable
  rw [heq]
  exact Measurable.iSup fun n ↦
    ((hK.eNorm.pow_const ((n + 1 : ℕ) : ℝ)).lintegral_prod_right').pow_const _

private lemma inhomogeneousInitialENorm_congr_ae {F₁ F₂ : ℝ → Torus → ℝ}
    (h : Function.uncurry F₁ =ᵐ[volume.prod μB] Function.uncurry F₂) :
    inhomogeneousInitialENorm F₁ = inhomogeneousInitialENorm F₂ := by
  rw [inhomogeneousInitialENorm_def, inhomogeneousInitialENorm_def]
  have h1 : (fun p : ℝ × Torus ↦ fputDispersion p.2 ^ (1 / 2 : ℝ) * F₁ p.1 p.2) =ᵐ[volume.prod μB]
      fun p : ℝ × Torus ↦ fputDispersion p.2 ^ (1 / 2 : ℝ) * F₂ p.1 p.2 :=
    h.mono fun p hp ↦ congrArg (fputDispersion p.2 ^ (1 / 2 : ℝ) * ·) hp
  have h3 : (fun x : ℝ ↦ eLpNorm (fun ξ ↦ fputDispersion ξ ^ (-(1 / 2 : ℝ)) * F₁ x ξ) ⊤ μB)
      =ᵐ[volume]
      fun x : ℝ ↦ eLpNorm (fun ξ ↦ fputDispersion ξ ^ (-(1 / 2 : ℝ)) * F₂ x ξ) ⊤ μB :=
    (Measure.ae_ae_of_ae_prod h).mono fun x hx ↦
      eLpNorm_congr_ae (hx.mono fun ξ hξ ↦ congrArg (fputDispersion ξ ^ (-(1 / 2 : ℝ)) * ·) hξ)
  have h4 : (fun x : ℝ ↦ eLpNorm (F₁ x) 2 μB) =ᵐ[volume] fun x : ℝ ↦ eLpNorm (F₂ x) 2 μB :=
    (Measure.ae_ae_of_ae_prod h).mono fun x hx ↦ eLpNorm_congr_ae hx
  rw [eLpNorm_congr_ae h1, eLpNorm_congr_ae h, eLpNorm_congr_ae h3, eLpNorm_congr_ae h4]

/-- Existence of a jointly measurable initial-data representative `F₀ =ᵐ F` whose free transport
satisfies `InhomDispBound T (fun t ↦ freePhononTransport t F₀) (inhomLinConst * ε)` for all
$T \ge 0$. -/
theorem exists_clean_initial_rep {F : ℝ → AddCircle (2 * Real.pi) → ℝ}
    (hF : AEStronglyMeasurable (Function.uncurry F) (volume.prod brillouinMeasure))
    {ε : ℝ} (hε : 0 < ε) (hnorm : inhomogeneousInitialENorm F ≤ ENNReal.ofReal ε) :
    ∃ F₀ : ℝ → AddCircle (2 * Real.pi) → ℝ,
      Measurable (Function.uncurry F₀) ∧
      Function.uncurry F₀ =ᵐ[volume.prod brillouinMeasure] Function.uncurry F ∧
      ∀ T : ℝ, 0 ≤ T → InhomDispBound T (fun t ↦ freePhononTransport t F₀) (inhomLinConst * ε) := by
  set G : ℝ × Torus → ℝ := hF.mk (Function.uncurry F)
  have hGm : Measurable G := hF.stronglyMeasurable_mk.measurable
  have hFG : Function.uncurry F =ᵐ[volume.prod μB] G := hF.ae_eq_mk
  set K : ℝ × Torus → ℝ := fun p ↦ fputDispersion p.2 ^ (-(1 / 2 : ℝ)) * G p
  have hKm : Measurable K := ((measurable_fputDispersion.comp measurable_snd).pow_const _).mul hGm
  set M : ℝ → ℝ≥0∞ := fun x ↦ eLpNorm (fun ξ ↦ K (x, ξ)) ⊤ μB
  have hMm : Measurable M := measurable_eLpNorm_top_brillouin hKm
  have hI₁ : eLpNorm (fun p : ℝ × Torus ↦ fputDispersion p.2 ^ (1 / 2 : ℝ) * G p) ⊤
      (volume.prod μB) ≤ ENNReal.ofReal ε := by
    have heq := eLpNorm_congr_ae (p := ⊤) (hFG.mono fun p hp ↦
      congrArg (fputDispersion p.2 ^ (1 / 2 : ℝ) * ·) hp)
    rw [← heq]
    have hle : eLpNorm (fun p : ℝ × Torus ↦ fputDispersion p.2 ^ (1 / 2 : ℝ) * F p.1 p.2) ⊤
        (volume.prod μB) ≤ inhomogeneousInitialENorm F := by
      rw [inhomogeneousInitialENorm_def]; exact le_self_add.trans (le_self_add.trans le_self_add)
    exact hle.trans hnorm
  have hI₃ : eLpNorm M 2 volume ≤ ENNReal.ofReal ε := by
    have hM_ae : (fun x : ℝ ↦ eLpNorm (fun ξ ↦ fputDispersion ξ ^ (-(1 / 2 : ℝ)) * F x ξ) ⊤ μB)
        =ᵐ[volume] M := (Measure.ae_ae_of_ae_prod hFG).mono fun x hx ↦
      eLpNorm_congr_ae (hx.mono fun ξ hξ ↦ congrArg (fputDispersion ξ ^ (-(1 / 2 : ℝ)) * ·) hξ)
    rw [← eLpNorm_congr_ae hM_ae]
    have hle : eLpNorm (fun x : ℝ ↦ eLpNorm (fun ξ ↦ fputDispersion ξ ^ (-(1 / 2 : ℝ)) * F x ξ)
        ⊤ μB) 2 volume ≤ inhomogeneousInitialENorm F := by
      rw [inhomogeneousInitialENorm_def]; exact le_add_self.trans le_self_add
    exact hle.trans hnorm
  have hGabs : Measurable (fun p : ℝ × Torus ↦ |G p|) := continuous_abs.measurable.comp hGm
  set S : Set (ℝ × Torus) := {p | fputDispersion p.2 ^ (1 / 2 : ℝ) * |G p| ≤ ε ∧
    ENNReal.ofReal (fputDispersion p.2 ^ (-(1 / 2 : ℝ)) * |G p|) ≤ M p.1 ∧ M p.1 < ⊤}
  have hSm : MeasurableSet S := by
    have h1 : MeasurableSet {p : ℝ × Torus | fputDispersion p.2 ^ (1 / 2 : ℝ) * |G p| ≤ ε} :=
      measurableSet_le (((measurable_fputDispersion.comp measurable_snd).pow_const _).mul
        hGabs) measurable_const
    have h2 : MeasurableSet {p : ℝ × Torus |
        ENNReal.ofReal (fputDispersion p.2 ^ (-(1 / 2 : ℝ)) * |G p|) ≤ M p.1} :=
      measurableSet_le (ENNReal.measurable_ofReal.comp
        (((measurable_fputDispersion.comp measurable_snd).pow_const _).mul hGabs))
        (hMm.comp measurable_fst)
    have h3 : MeasurableSet {p : ℝ × Torus | M p.1 < ⊤} :=
      measurableSet_lt (hMm.comp measurable_fst) measurable_const
    exact h1.inter (h2.inter h3)
  set F₀ : ℝ → Torus → ℝ := fun x ξ ↦ if (x, ξ) ∈ S then G (x, ξ) else 0
  have hF₀m : Measurable (Function.uncurry F₀) :=
    Measurable.ite hSm hGm measurable_const
  have hae_S : ∀ᵐ p : ℝ × Torus ∂(volume.prod μB), p ∈ S := by
    have hc1 : ∀ᵐ p : ℝ × Torus ∂(volume.prod μB), fputDispersion p.2 ^ (1 / 2 : ℝ) * |G p| ≤
      ε := by
      filter_upwards [ae_le_eLpNormEssSup (f := fun p : ℝ × Torus ↦
        fputDispersion p.2 ^ (1 / 2 : ℝ) * G p) (μ := volume.prod μB)] with p hp
      have hle := (hp.trans eLpNormEssSup_le_eLpNorm_top).trans hI₁
      rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_le_ofReal_iff hε.le, abs_mul,
        abs_of_nonneg (Real.rpow_nonneg (fputDispersion_nonneg _) _)] at hle
      exact hle
    have hc2 : ∀ᵐ p : ℝ × Torus ∂(volume.prod μB),
        ENNReal.ofReal (fputDispersion p.2 ^ (-(1 / 2 : ℝ)) * |G p|) ≤ M p.1 := by
      have hm2 : MeasurableSet {p : ℝ × Torus |
          ENNReal.ofReal (fputDispersion p.2 ^ (-(1 / 2 : ℝ)) * |G p|) ≤ M p.1} :=
        measurableSet_le (ENNReal.measurable_ofReal.comp
          (((measurable_fputDispersion.comp measurable_snd).pow_const _).mul hGabs))
          (hMm.comp measurable_fst)
      rw [Measure.ae_prod_iff_ae_ae hm2]
      refine Eventually.of_forall fun x ↦ ?_
      filter_upwards [ae_le_eLpNormEssSup (f := fun ξ ↦ K (x, ξ)) (μ := μB)] with ξ hξ
      have hle := hξ.trans eLpNormEssSup_le_eLpNorm_top
      simpa only [K, Real.eNorm_eq_ofReal_abs, abs_mul,
        abs_of_nonneg (Real.rpow_nonneg (fputDispersion_nonneg _) _)] using hle
    have hc3_x : ∀ᵐ x : ℝ ∂volume, M x < ⊤ := by
      have hfin : ∫⁻ x : ℝ, M x ^ (2 : ℝ) ∂volume < ⊤ := by
        have h2 := hI₃
        rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
          hMm.stronglyMeasurable.aestronglyMeasurable] at h2
        simp only [ENNReal.toReal_ofNat, one_div, eNorm_eq_self] at h2
        have hpow := ENNReal.rpow_le_rpow h2 (by norm_num : (0 : ℝ) ≤ 2)
        rw [← ENNReal.rpow_mul, show (2 : ℝ)⁻¹ * 2 = 1 by norm_num, ENNReal.rpow_one] at hpow
        exact hpow.trans_lt (ENNReal.rpow_lt_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top)
      have hae_lt := ae_lt_top (hMm.pow_const (2 : ℝ)) hfin.ne
      exact hae_lt.mono fun x hx ↦ by
        by_contra hnot; rw [not_lt, top_le_iff] at hnot
        rw [hnot, ENNReal.top_rpow_of_pos (by norm_num)] at hx
        exact lt_irrefl ⊤ hx
    have hc3 : ∀ᵐ p : ℝ × Torus ∂(volume.prod μB), M p.1 < ⊤ :=
      Measure.quasiMeasurePreserving_fst.ae hc3_x
    filter_upwards [hc1, hc2, hc3] with p h1 h2 h3
    exact ⟨h1, h2, h3⟩
  have hF₀_G : Function.uncurry F₀ =ᵐ[volume.prod μB] G :=
    hae_S.mono fun ⟨x, ξ⟩ hp ↦ by simp [F₀, hp]
  have hF₀_ae : Function.uncurry F₀ =ᵐ[volume.prod μB] Function.uncurry F :=
    hF₀_G.trans hFG.symm
  refine ⟨F₀, hF₀m, hF₀_ae, fun T hT ↦ ?_⟩
  have h1_le_C : (1 : ℝ) ≤ inhomLinConst := by rw [inhomLinConst_def]; norm_num
  have hsqrt2_le : Real.sqrt 2 ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  have hsqrtpi_le : Real.sqrt Real.pi ≤ 2 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith [Real.pi_lt_four]⟩
  have h2pi_sqrt2 : 2 * Real.pi * Real.sqrt 2 ≤ inhomLinConst := by
    rw [inhomLinConst_def]; nlinarith [Real.pi_lt_four, Real.pi_pos, hsqrt2_le]
  have h4sqrt2 : 4 * Real.sqrt 2 ≤ inhomLinConst := by
    rw [inhomLinConst_def]; linarith [hsqrt2_le]
  have h1_2pi : 1 + 2 * Real.sqrt Real.pi ≤ inhomLinConst := by
    rw [inhomLinConst_def]; linarith [hsqrtpi_le]
  have hm_tr : Measurable (fun q : ℝ × ℝ × Torus ↦ freePhononTransport q.1 F₀ q.2.1 q.2.2) := by
    rw [show (fun q : ℝ × ℝ × Torus ↦ freePhononTransport q.1 F₀ q.2.1 q.2.2) = fun q ↦
        Function.uncurry F₀ (q.2.1 - q.1 * fputGroupVelocity q.2.2, q.2.2) from
      funext fun q ↦ freePhononTransport_def _ _ _ _]
    exact hF₀m.comp (((measurable_fst.comp measurable_snd).sub
      (measurable_fst.mul (measurable_fputGroupVelocity.comp
        (measurable_snd.comp measurable_snd)))).prodMk (measurable_snd.comp measurable_snd))
  refine ⟨mul_nonneg inhomLinConst_pos.le hε.le, hm_tr, ?_, ?_, ?_, ?_⟩
  · -- (1) Pointwise ω^(1/2) |S(t) F₀| ≤ ε ≤ C_lin * ε
    intro t _ x ξ
    dsimp only
    rw [freePhononTransport_def]
    have hpt : fputDispersion ξ ^ (1 / 2 : ℝ) * |F₀ (x - t * fputGroupVelocity ξ) ξ| ≤ ε := by
      dsimp only [F₀]
      split_ifs with hs
      · exact hs.1
      · simp [hε.le]
    exact hpt.trans (by nlinarith)
  · -- (2) L^1_{x, ξ} conservation
    intro t _
    dsimp only
    have hm_t : Measurable (Function.uncurry (freePhononTransport t F₀)) :=
      hm_tr.comp (measurable_const.prodMk (measurable_fst.prodMk measurable_snd))
    rw [show (∫⁻ p : ℝ × AddCircle (2 * Real.pi), ‖freePhononTransport t F₀ p.1 p.2‖ₑ
        ∂(volume.prod μB)) =
        ∫⁻ p : ℝ × AddCircle (2 * Real.pi), ‖Function.uncurry (freePhononTransport t F₀) p‖ₑ
        ∂(volume.prod μB) from rfl,
      ← eLpNorm_one_eq_lintegral_eNorm hm_t.aestronglyMeasurable,
      eLpNorm_freePhononTransport_eq t 1 hF₀m.aestronglyMeasurable, eLpNorm_congr_ae hF₀_ae]
    have hI₂ : eLpNorm (Function.uncurry F) 1 (volume.prod μB) ≤ ENNReal.ofReal ε := by
      have hle : eLpNorm (Function.uncurry F) 1 (volume.prod μB) ≤ inhomogeneousInitialENorm F := by
        rw [inhomogeneousInitialENorm_def]; exact le_add_self.trans (le_self_add.trans le_self_add)
      exact hle.trans hnorm
    exact hI₂.trans (ENNReal.ofReal_le_ofReal (by nlinarith))
  · -- (3) L^2_x dispersive norm via `inhomogeneousSolutionENorm_freePhononTransport_le`
    intro t ht
    have hm_t : Measurable (Function.uncurry (freePhononTransport t F₀)) :=
      hm_tr.comp (measurable_const.prodMk (measurable_fst.prodMk measurable_snd))
    have heq : (fun x : ℝ ↦ dispHalfL1 (freePhononTransport t F₀ x)) = fun x : ℝ ↦
        eLpNorm (fun ξ ↦ fputDispersion ξ ^ (1 / 2 : ℝ) * freePhononTransport t F₀ x ξ) 1 μB :=
      funext fun x ↦ dispHalfL1_eq_eLpNorm_one
        (hm_t.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
    rw [heq]
    have h3_le : ENNReal.ofReal ((1 + t) ^ (1 / 2 : ℝ)) *
        eLpNorm (fun x : ℝ ↦ eLpNorm (fun ξ ↦ fputDispersion ξ ^ (1 / 2 : ℝ) *
          freePhononTransport t F₀ x ξ) 1 μB) 2 volume ≤
        inhomogeneousSolutionENorm (fun s ↦ freePhononTransport s F₀) t := by
      rw [inhomogeneousSolutionENorm_def]; exact le_add_self
    calc _ ≤ ENNReal.ofReal (1 + 2 * Real.sqrt Real.pi) * inhomogeneousInitialENorm F₀ :=
          h3_le.trans (inhomogeneousSolutionENorm_freePhononTransport_le ht.1
            hF₀m.aestronglyMeasurable)
      _ = ENNReal.ofReal (1 + 2 * Real.sqrt Real.pi) * inhomogeneousInitialENorm F := by
          rw [inhomogeneousInitialENorm_congr_ae hF₀_ae]
      _ ≤ ENNReal.ofReal (1 + 2 * Real.sqrt Real.pi) * ENNReal.ofReal ε :=
          mul_le_mul_of_nonneg_left hnorm zero_le
      _ = ENNReal.ofReal ((1 + 2 * Real.sqrt Real.pi) * ε) :=
          (ENNReal.ofReal_mul (by positivity)).symm
      _ ≤ ENNReal.ofReal (inhomLinConst * ε) :=
          ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right h1_2pi hε.le)
  · -- (4) Pointwise-in-x dispersive norm
    intro t ht x
    rcases le_or_gt t 1 with ht1 | ht1
    · have hdisp_le : dispHalfL1 (freePhononTransport t F₀ x) ≤
      ENNReal.ofReal (2 * Real.pi * ε) := by
        rw [dispHalfL1_def]
        calc ∫⁻ ξ : Torus, ENNReal.ofReal (fputDispersion ξ ^ (1 / 2 : ℝ)) *
                ‖freePhononTransport t F₀ x ξ‖ₑ ∂μB
            ≤ ∫⁻ _ : Torus, ENNReal.ofReal ε ∂μB := lintegral_mono fun ξ ↦ by
              rw [freePhononTransport_def, Real.eNorm_eq_ofReal_abs,
                ← ENNReal.ofReal_mul (Real.rpow_nonneg (fputDispersion_nonneg _) _)]
              apply ENNReal.ofReal_le_ofReal
              dsimp only [F₀]; split_ifs with hs
              · exact hs.1
              · simp [hε.le]
          _ = ENNReal.ofReal (2 * Real.pi * ε) := by
              rw [lintegral_const, brillouinMeasure_univ, ← ENNReal.ofReal_mul hε.le, mul_comm]
      calc ENNReal.ofReal ((1 + t) ^ (1 / 2 : ℝ)) * dispHalfL1 (freePhononTransport t F₀ x)
          ≤ ENNReal.ofReal (Real.sqrt 2) * ENNReal.ofReal (2 * Real.pi * ε) := by
            rw [← Real.sqrt_eq_rpow]
            exact mul_le_mul' (ENNReal.ofReal_le_ofReal (Real.sqrt_le_sqrt (by linarith))) hdisp_le
        _ = ENNReal.ofReal (2 * Real.pi * Real.sqrt 2 * ε) := by
            rw [← ENNReal.ofReal_mul (Real.sqrt_nonneg _)]; congr 1; ring
        _ ≤ ENNReal.ofReal (inhomLinConst * ε) :=
            ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right h2pi_sqrt2 hε.le)
    · have ht_pos : 0 < t := by linarith
      have hdisp_le : dispHalfL1 (freePhononTransport t F₀ x) ≤
          ENNReal.ofReal (4 / Real.sqrt t) * ENNReal.ofReal ε := by
        rw [dispHalfL1_def]
        have hpt : ∀ ξ : Torus, ENNReal.ofReal (fputDispersion ξ ^ (1 / 2 : ℝ)) *
            ‖freePhononTransport t F₀ x ξ‖ₑ ≤
            ENNReal.ofReal (fputDispersion ξ) * M (x - t * fputGroupVelocity ξ) := fun ξ ↦ by
          rw [freePhononTransport_def]
          rcases eq_or_ne ξ 0 with rfl | hξ
          · simp [fputDispersion_zero]
          have hω : 0 < fputDispersion ξ := (fputDispersion_pos_iff ξ).mpr hξ
          dsimp only [F₀]; split_ifs with hs
          · have hmul : fputDispersion ξ ^ (1 / 2 : ℝ) * |G (x - t * fputGroupVelocity ξ, ξ)| =
                fputDispersion ξ * (fputDispersion ξ ^ (-(1 / 2 : ℝ)) *
                  |G (x - t * fputGroupVelocity ξ, ξ)|) := by
              rw [← mul_assoc, show fputDispersion ξ * fputDispersion ξ ^ (-(1 / 2 : ℝ)) =
                fputDispersion ξ ^ (1 : ℝ) * fputDispersion ξ ^ (-(1 / 2 : ℝ)) by
                  rw [Real.rpow_one], ← Real.rpow_add hω]; norm_num
            rw [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_mul (Real.rpow_nonneg hω.le _), hmul,
              ENNReal.ofReal_mul hω.le]
            exact mul_le_mul_of_nonneg_left hs.2.1 zero_le
          · simp
        exact (lintegral_mono hpt).trans
          ((lintegral_disp_mul_transport_le ht_pos x hMm).trans
            (mul_le_mul_of_nonneg_left hI₃ zero_le))
      have h1t : Real.sqrt (1 + t) ≤ Real.sqrt 2 * Real.sqrt t := by
        rw [← Real.sqrt_mul zero_le_two]; exact Real.sqrt_le_sqrt (by linarith)
      have hst : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht_pos
      calc ENNReal.ofReal ((1 + t) ^ (1 / 2 : ℝ)) * dispHalfL1 (freePhononTransport t F₀ x)
          ≤ ENNReal.ofReal (Real.sqrt (1 + t)) *
              (ENNReal.ofReal (4 / Real.sqrt t) * ENNReal.ofReal ε) := by
            rw [← Real.sqrt_eq_rpow]
            exact mul_le_mul_of_nonneg_left hdisp_le zero_le
        _ = ENNReal.ofReal (Real.sqrt (1 + t) * (4 / Real.sqrt t) * ε) := by
            rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.sqrt_nonneg _),
              ← ENNReal.ofReal_mul (by positivity)]
        _ ≤ ENNReal.ofReal (4 * Real.sqrt 2 * ε) := by
            apply ENNReal.ofReal_le_ofReal
            have hprod : Real.sqrt (1 + t) * (4 / Real.sqrt t) ≤ 4 * Real.sqrt 2 :=
              (mul_le_mul_of_nonneg_right h1t (by positivity)).trans_eq
                (by field_simp [hst.ne'])
            exact mul_le_mul_of_nonneg_right hprod hε.le
        _ ≤ ENNReal.ofReal (inhomLinConst * ε) :=
            ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right h4sqrt2 hε.le)

end SpacetimeDuhamel

end Papers.arxiv_2606_01358

end
end
