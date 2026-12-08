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
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.MeasureTheory.Function.L2Space

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Papers.arxiv_2606_01358.LinearizedOperator

/-!
# Bulk/Edge Region Decomposition, Gram Matrix Invertibility, and Integrating-Factor Bounds

Formalizes the technical setup and estimates from Section 8.4 (Lemma 8.8)
of Pierre Germain, Joonhyun La, and Angeliki Menegaki, *A review on the kinetic theory of
oscillator chains* (`arXiv:2606.01358v1`), under standard Lean axioms:

* Time bracket `timeBracket`, edge/bulk splitting (`edgeSet`, `bulkSet`) of
  `AddCircle (2 * Real.pi)` with measure and dispersion bounds (`brillouinMeasure_edgeSet_le`,
  `fputDispersion_ge_on_bulkSet`, `fputDispersion_le_on_edgeSet`), and bulk/edge energy functionals
  (`bulkL2EnergySq`, `edgeL2EnergySq`, `edgeEssSupNorm`).
* Restricted Gram matrix `gramMatrixSet`, positive definiteness on the full Brillouin torus
  (`gramMatrixSet_univ_posDef`), and uniform invertibility and inverse-entry bounds on the bulk
  region for all sufficiently large times (`exists_bulkGramMatrix_inv_bound`).
* Integrating-factor exponential-power integral bound (`exists_exp_integral_rpow_bound`).
-/

public section
noncomputable section

open Set Filter Topology MeasureTheory PhononBoltzmann
open scoped ENNReal NNReal InnerProductSpace Matrix

namespace Papers.arxiv_2606_01358

private abbrev T := AddCircle (2 * Real.pi)
local instance instFactTwoPiPosPdb : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

/-! ### 1. Time Bracket, Edge/Bulk Regions, and Energy Functionals -/

section BulkEdgeRegions

/-- Time bracket $\langle t \rangle = 10 + |t|$. -/
def timeBracket (t : ℝ) : ℝ := 10 + |t|

theorem timeBracket_def : timeBracket = fun t : ℝ ↦ 10 + |t| := by rfl
@[simp, grind =] theorem timeBracket_apply (t : ℝ) : timeBracket t = 10 + |t| := by rfl

theorem ten_le_timeBracket (t : ℝ) : 10 ≤ timeBracket t := by
  rw [timeBracket_apply]; linarith [abs_nonneg t]

theorem timeBracket_pos (t : ℝ) : 0 < timeBracket t := by linarith [ten_le_timeBracket t]
theorem timeBracket_nonneg (t : ℝ) : 0 ≤ timeBracket t := (timeBracket_pos t).le

theorem timeBracket_eq_of_nonneg {t : ℝ} (ht : 0 ≤ t) : timeBracket t = 10 + t := by
  rw [timeBracket_apply, abs_of_nonneg ht]

/-- Edge region $\mathcal{E}_{t,\alpha}$ near the acoustic singularities $0$ and $2\pi$. -/
def edgeSet (t α : ℝ) : Set (AddCircle (2 * Real.pi)) :=
  {ξ | toIcoTwoPi ξ < timeBracket t ^ (-α) ∨
    2 * Real.pi - timeBracket t ^ (-α) < toIcoTwoPi ξ}

/-- Bulk region $\mathcal{B}_{t,\alpha} = \mathcal{E}_{t,\alpha}^c$. -/
def bulkSet (t α : ℝ) : Set (AddCircle (2 * Real.pi)) := (edgeSet t α)ᶜ

theorem edgeSet_def (t α : ℝ) :
    edgeSet t α = {ξ : AddCircle (2 * Real.pi) | toIcoTwoPi ξ < timeBracket t ^ (-α) ∨
      2 * Real.pi - timeBracket t ^ (-α) < toIcoTwoPi ξ} := by rfl

theorem bulkSet_def (t α : ℝ) : bulkSet t α = (edgeSet t α)ᶜ := by rfl

@[simp, grind =] theorem mem_edgeSet_iff (t α : ℝ) (ξ : AddCircle (2 * Real.pi)) :
    ξ ∈ edgeSet t α ↔ toIcoTwoPi ξ < timeBracket t ^ (-α) ∨
      2 * Real.pi - timeBracket t ^ (-α) < toIcoTwoPi ξ := by rfl

@[simp, grind =] theorem mem_bulkSet_iff (t α : ℝ) (ξ : AddCircle (2 * Real.pi)) :
    ξ ∈ bulkSet t α ↔ timeBracket t ^ (-α) ≤ toIcoTwoPi ξ ∧
      toIcoTwoPi ξ ≤ 2 * Real.pi - timeBracket t ^ (-α) := by
  rw [bulkSet_def, Set.mem_compl_iff, mem_edgeSet_iff, not_or, not_lt, not_lt]

theorem measurableSet_edgeSet (t α : ℝ) : MeasurableSet (edgeSet t α) := by
  rw [show edgeSet t α = toIcoTwoPi ⁻¹'
      (Iio (timeBracket t ^ (-α)) ∪ Ioi (2 * Real.pi - timeBracket t ^ (-α))) by
    ext ξ; simp [mem_edgeSet_iff]]
  exact (measurableSet_Iio.union measurableSet_Ioi).preimage measurable_toIcoTwoPi

theorem measurableSet_bulkSet (t α : ℝ) : MeasurableSet (bulkSet t α) :=
  (measurableSet_edgeSet t α).compl

theorem compl_edgeSet (t α : ℝ) : (edgeSet t α)ᶜ = bulkSet t α := by rfl
theorem compl_bulkSet (t α : ℝ) : (bulkSet t α)ᶜ = edgeSet t α := by rw [bulkSet_def, compl_compl]
theorem disjoint_edgeSet_bulkSet (t α : ℝ) : Disjoint (edgeSet t α) (bulkSet t α) := by
  rw [bulkSet_def]; exact disjoint_compl_right
theorem edgeSet_union_bulkSet (t α : ℝ) : edgeSet t α ∪ bulkSet t α = Set.univ := by
  rw [bulkSet_def]; exact Set.union_compl_self _

/-- Measure bound $|\mathcal{E}_{t,\alpha}| \le 2 \langle t \rangle^{-\alpha}$ under
`brillouinMeasure`. -/
theorem brillouinMeasure_edgeSet_le (t α : ℝ) :
    brillouinMeasure (edgeSet t α) ≤ ENNReal.ofReal (2 * timeBracket t ^ (-α)) := by
  set r := timeBracket t ^ (-α)
  have hr_nn : 0 ≤ r := Real.rpow_nonneg (timeBracket_nonneg t) _
  rw [← lintegral_indicator_one (measurableSet_edgeSet t α),
    lintegral_brillouinMeasure_eq_setLIntegral_Ioo _ 0, zero_add]
  have hmono : ∫⁻ x in Ioo 0 (2 * Real.pi), (edgeSet t α).indicator (1 : T → ℝ≥0∞) (x : T) ∂volume ≤
      ∫⁻ x : ℝ, (Ioo 0 r).indicator (1 : ℝ → ℝ≥0∞) x +
        (Ioo (2 * Real.pi - r) (2 * Real.pi)).indicator (1 : ℝ → ℝ≥0∞) x ∂volume := by
    refine (setLIntegral_mono' measurableSet_Ioo fun x hx ↦ ?_).trans
      (setLIntegral_le_lintegral _ _)
    by_cases hmem : (x : T) ∈ edgeSet t α
    · rw [Set.indicator_of_mem hmem, Pi.one_apply]
      have hx_rep := toIcoTwoPi_coe_of_mem (⟨hx.1.le, hx.2⟩ : x ∈ Ico 0 (2 * Real.pi))
      rw [mem_edgeSet_iff, hx_rep] at hmem
      rcases hmem with h1 | h2
      · rw [Set.indicator_of_mem (⟨hx.1, h1⟩ : x ∈ Ioo 0 r), Pi.one_apply]; exact le_self_add
      · rw [Set.indicator_of_mem (s := Ioo (2 * Real.pi - r) (2 * Real.pi)) ⟨h2, hx.2⟩,
          Pi.one_apply]; exact le_add_self
    · rw [Set.indicator_of_notMem hmem]; exact bot_le
  refine hmono.trans_eq ?_
  rw [lintegral_add_left (measurable_one.indicator measurableSet_Ioo),
    lintegral_indicator_one measurableSet_Ioo, lintegral_indicator_one measurableSet_Ioo,
    Real.volume_Ioo, Real.volume_Ioo, sub_zero, show 2 * Real.pi - (2 * Real.pi - r) = r by ring,
    ← ENNReal.ofReal_add hr_nn hr_nn, show r + r = 2 * r by ring]

/-- Real-valued measure bound $|\mathcal{E}_{t,\alpha}| \le 2 \langle t \rangle^{-\alpha}$. -/
theorem brillouinMeasure_real_edgeSet_le (t α : ℝ) :
    brillouinMeasure.real (edgeSet t α) ≤ 2 * timeBracket t ^ (-α) := by
  have hr_nn : 0 ≤ 2 * timeBracket t ^ (-α) :=
    mul_nonneg zero_le_two (Real.rpow_nonneg (timeBracket_nonneg t) _)
  rw [Measure.real]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (brillouinMeasure_edgeSet_le t α)).trans_eq
    (ENNReal.toReal_ofReal hr_nn)

private lemma two_le_pi_pdb : (2 : ℝ) ≤ Real.pi := by
  linarith [Real.sin_le (by linarith [Real.pi_pos] : 0 ≤ Real.pi / 2), Real.sin_pi_div_two]

/-- Lower bound $\omega(\xi) \ge \pi^{-1} \langle t \rangle^{-\alpha}$ on $\mathcal{B}_{t,\alpha}$
for $\alpha \ge 0$. -/
theorem fputDispersion_ge_on_bulkSet {t α : ℝ} (hα : 0 ≤ α) {ξ : AddCircle (2 * Real.pi)}
    (hξ : ξ ∈ bulkSet t α) : (1 / Real.pi) * timeBracket t ^ (-α) ≤ fputDispersion ξ := by
  set r := timeBracket t ^ (-α); set x := toIcoTwoPi ξ
  have hr_pi : r ≤ 2 * Real.pi := (Real.rpow_le_one_of_one_le_of_nonpos
    (by linarith [ten_le_timeBracket t]) (neg_nonpos.mpr hα)).trans (by linarith [two_le_pi_pdb])
  obtain ⟨hx_ge, hx_le⟩ := (mem_bulkSet_iff t α ξ).mp hξ
  rw [fputDispersion_eq_sin_half]
  rcases le_or_gt x Real.pi with hpi | hpi
  · have hsin := Real.mul_le_sin (x := x / 2)
      (by linarith [Real.rpow_nonneg (timeBracket_nonneg t) (-α)]) (by linarith)
    have hmul : (1 / Real.pi) * r ≤ (1 / Real.pi) * x :=
      mul_le_mul_of_nonneg_left hx_ge (by positivity)
    linarith [show (1 / Real.pi) * x = 2 / Real.pi * (x / 2) by ring]
  · have hlt := toIcoTwoPi_lt_two_pi ξ
    have hsin := Real.mul_le_sin (x := (2 * Real.pi - x) / 2) (by linarith) (by linarith)
    rw [show (2 * Real.pi - x) / 2 = Real.pi - x / 2 by ring, Real.sin_pi_sub] at hsin
    have hmul : (1 / Real.pi) * r ≤ (1 / Real.pi) * (2 * Real.pi - x) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    linarith [show (1 / Real.pi) * (2 * Real.pi - x) = 2 / Real.pi * (Real.pi - x / 2) by ring,
      hr_pi]

/-- Upper bound $\omega(\xi) \le \frac{1}{2} \langle t \rangle^{-\alpha}$ on
$\mathcal{E}_{t,\alpha}$ for $\alpha \ge 0$. -/
theorem fputDispersion_le_on_edgeSet {t α : ℝ} (hα : 0 ≤ α) {ξ : AddCircle (2 * Real.pi)}
    (hξ : ξ ∈ edgeSet t α) : fputDispersion ξ ≤ (1 / 2 : ℝ) * timeBracket t ^ (-α) := by
  set r := timeBracket t ^ (-α); set x := toIcoTwoPi ξ
  have hr_pi : r ≤ 2 * Real.pi := (Real.rpow_le_one_of_one_le_of_nonpos
    (by linarith [ten_le_timeBracket t]) (neg_nonpos.mpr hα)).trans (by linarith [two_le_pi_pdb])
  have hx_nn := toIcoTwoPi_nonneg ξ; have hx_lt := toIcoTwoPi_lt_two_pi ξ
  rw [fputDispersion_eq_sin_half]
  rcases (mem_edgeSet_iff t α ξ).mp hξ with h1 | h2
  · exact (Real.sin_le (by linarith)).trans (by linarith)
  · have hsin := Real.sin_le (x := (2 * Real.pi - x) / 2) (by linarith)
    rw [show (2 * Real.pi - x) / 2 = Real.pi - x / 2 by ring, Real.sin_pi_sub] at hsin
    linarith [hr_pi]

/-- Bulk $L^2$ energy functional $m(t) = \int_{\mathcal{B}_{t,\alpha}} |g(t,\xi)|^2\,\mathrm{d}\xi$.
-/
def bulkL2EnergySq (α : ℝ) (g : ℝ → AddCircle (2 * Real.pi) → ℝ) (t : ℝ) : ℝ :=
  ∫ ξ in bulkSet t α, |g t ξ| ^ 2 ∂brillouinMeasure

theorem bulkL2EnergySq_def (α : ℝ) (g : ℝ → AddCircle (2 * Real.pi) → ℝ) :
    bulkL2EnergySq α g = fun t ↦ ∫ ξ in bulkSet t α, |g t ξ| ^ 2 ∂brillouinMeasure := by rfl

@[simp, grind =] theorem bulkL2EnergySq_apply (α : ℝ) (g : ℝ → AddCircle (2 * Real.pi) → ℝ)
    (t : ℝ) : bulkL2EnergySq α g t = ∫ ξ in bulkSet t α, |g t ξ| ^ 2 ∂brillouinMeasure := by rfl

theorem bulkL2EnergySq_nonneg (α : ℝ) (g : ℝ → AddCircle (2 * Real.pi) → ℝ) (t : ℝ) :
    0 ≤ bulkL2EnergySq α g t := by
  rw [bulkL2EnergySq_apply]; exact integral_nonneg fun _ ↦ sq_nonneg _

/-- Edge $L^2$ energy functional $n(t) = \int_{\mathcal{E}_{t,\alpha}} |g(t,\xi)|^2\,\mathrm{d}\xi$.
-/
def edgeL2EnergySq (α : ℝ) (g : ℝ → AddCircle (2 * Real.pi) → ℝ) (t : ℝ) : ℝ :=
  ∫ ξ in edgeSet t α, |g t ξ| ^ 2 ∂brillouinMeasure

theorem edgeL2EnergySq_def (α : ℝ) (g : ℝ → AddCircle (2 * Real.pi) → ℝ) :
    edgeL2EnergySq α g = fun t ↦ ∫ ξ in edgeSet t α, |g t ξ| ^ 2 ∂brillouinMeasure := by rfl

@[simp, grind =] theorem edgeL2EnergySq_apply (α : ℝ) (g : ℝ → AddCircle (2 * Real.pi) → ℝ)
    (t : ℝ) : edgeL2EnergySq α g t = ∫ ξ in edgeSet t α, |g t ξ| ^ 2 ∂brillouinMeasure := by rfl

theorem edgeL2EnergySq_nonneg (α : ℝ) (g : ℝ → AddCircle (2 * Real.pi) → ℝ) (t : ℝ) :
    0 ≤ edgeL2EnergySq α g t := by
  rw [edgeL2EnergySq_apply]; exact integral_nonneg fun _ ↦ sq_nonneg _

/-- Edge essential-supremum functional $q(t) = \| \mathbf{1}_{\mathcal{E}_{t,\alpha}} g(t)
\|_{L^\infty(\mathbb{T})}$. -/
def edgeEssSupNorm (α : ℝ) (g : ℝ → AddCircle (2 * Real.pi) → ℝ) (t : ℝ) : ℝ :=
  (eLpNorm ((edgeSet t α).indicator (g t)) ⊤ brillouinMeasure).toReal

theorem edgeEssSupNorm_def (α : ℝ) (g : ℝ → AddCircle (2 * Real.pi) → ℝ) :
    edgeEssSupNorm α g =
      fun t ↦ (eLpNorm ((edgeSet t α).indicator (g t)) ⊤ brillouinMeasure).toReal := by rfl

@[simp, grind =] theorem edgeEssSupNorm_apply (α : ℝ) (g : ℝ → AddCircle (2 * Real.pi) → ℝ)
    (t : ℝ) : edgeEssSupNorm α g t =
      (eLpNorm ((edgeSet t α).indicator (g t)) ⊤ brillouinMeasure).toReal := by rfl

theorem edgeEssSupNorm_nonneg (α : ℝ) (g : ℝ → AddCircle (2 * Real.pi) → ℝ) (t : ℝ) :
    0 ≤ edgeEssSupNorm α g t := ENNReal.toReal_nonneg

/-- Edge $L^2$ energy bound $n(t) \le 2 \langle t \rangle^{-\alpha} q(t)^2$. -/
theorem edgeL2EnergySq_le (α : ℝ) {g : ℝ → AddCircle (2 * Real.pi) → ℝ} {t : ℝ}
    (hg : MemLp (g t) ⊤ brillouinMeasure) :
    edgeL2EnergySq α g t ≤ 2 * timeBracket t ^ (-α) * edgeEssSupNorm α g t ^ 2 := by
  have hind := hg.indicator (measurableSet_edgeSet t α).nullMeasurableSet
  have hae_ess : ∀ᵐ ξ ∂brillouinMeasure, |((edgeSet t α).indicator (g t)) ξ| ≤
      edgeEssSupNorm α g t := by
    filter_upwards [ae_le_eLpNormEssSup (f := (edgeSet t α).indicator (g t))
      (μ := brillouinMeasure)] with ξ hξ
    have hle := hξ.trans eLpNormEssSup_le_eLpNorm_top
    rwa [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_toReal hind.eLpNorm_lt_top.ne,
      ← edgeEssSupNorm_apply α g t, ENNReal.ofReal_le_ofReal_iff (edgeEssSupNorm_nonneg α g t)] at
      hle
  have hae_rest : ∀ᵐ ξ ∂(brillouinMeasure.restrict (edgeSet t α)),
      |g t ξ| ^ 2 ≤ edgeEssSupNorm α g t ^ 2 := by
    filter_upwards [ae_restrict_of_ae hae_ess,
      ae_restrict_mem (measurableSet_edgeSet t α)] with ξ hξ hmem
    rw [Set.indicator_of_mem hmem] at hξ; exact pow_le_pow_left₀ (abs_nonneg _) hξ 2
  have hint_sq : IntegrableOn (fun ξ ↦ |g t ξ| ^ 2) (edgeSet t α) brillouinMeasure :=
    (integrable_const (edgeEssSupNorm α g t ^ 2)).mono'
      ((continuous_abs.comp_aestronglyMeasurable
        (hg.aestronglyMeasurable.mono_measure Measure.restrict_le_self)).pow 2)
      (hae_rest.mono fun ξ hξ ↦ by rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hξ)
  rw [edgeL2EnergySq_apply]
  calc ∫ ξ in edgeSet t α, |g t ξ| ^ 2 ∂brillouinMeasure
      ≤ ∫ _ in edgeSet t α, edgeEssSupNorm α g t ^ 2 ∂brillouinMeasure :=
        integral_mono_ae hint_sq (integrable_const _) hae_rest
    _ = brillouinMeasure.real (edgeSet t α) * edgeEssSupNorm α g t ^ 2 := by
        rw [setIntegral_const, smul_eq_mul]
    _ ≤ (2 * timeBracket t ^ (-α)) * edgeEssSupNorm α g t ^ 2 :=
        mul_le_mul_of_nonneg_right (brillouinMeasure_real_edgeSet_le t α) (sq_nonneg _)

/-- Total energy splitting $m(t) + n(t) = \int_{\mathbb{T}} |g(t,\xi)|^2\,\mathrm{d}\xi$. -/
theorem bulkL2EnergySq_add_edgeL2EnergySq_eq (α : ℝ) {g : ℝ → AddCircle (2 * Real.pi) → ℝ}
    {t : ℝ} (hg : MemLp (g t) 2 brillouinMeasure) :
    bulkL2EnergySq α g t + edgeL2EnergySq α g t = ∫ ξ, |g t ξ| ^ 2 ∂brillouinMeasure := by
  have hint : Integrable (fun ξ ↦ |g t ξ| ^ 2) brillouinMeasure := by
    simpa only [sq_abs] using hg.integrable_sq
  rw [bulkL2EnergySq_apply, edgeL2EnergySq_apply, bulkSet_def, add_comm]
  exact integral_add_compl (measurableSet_edgeSet t α) hint

/-- Total energy splitting expressed as $m(t) + n(t) = \|u\|_{L^2}^2$. -/
theorem bulkL2EnergySq_add_edgeL2EnergySq_eq_norm_sq (α : ℝ)
    {g : ℝ → AddCircle (2 * Real.pi) → ℝ} {t : ℝ} (u : Lp ℝ 2 brillouinMeasure)
    (hu : (u : AddCircle (2 * Real.pi) → ℝ) =ᵐ[brillouinMeasure] g t) :
    bulkL2EnergySq α g t + edgeL2EnergySq α g t = ‖u‖ ^ 2 := by
  rw [bulkL2EnergySq_add_edgeL2EnergySq_eq α ((Lp.memLp u).ae_eq hu),
    ← real_inner_self_eq_norm_sq u, MeasureTheory.L2.inner_def]
  refine integral_congr_ae (hu.symm.mono fun ξ hξ ↦ ?_)
  dsimp only; rw [RCLike.inner_apply, conj_trivial, hξ, sq_abs, sq]

end BulkEdgeRegions

/-! ### 2. Bulk Gram Matrix Invertibility and Uniform Inverse Bound -/

section BulkGramMatrix

/-- Gram matrix $G_S$ of $\{\mathfrak{f}_{\beta,\gamma}, \omega \mathfrak{f}_{\beta,\gamma}\}$ on a
measurable subset $S \subseteq \mathbb{T}$. -/
def gramMatrixSet (β γ : ℝ) (S : Set (AddCircle (2 * Real.pi))) : Matrix (Fin 2) (Fin 2) ℝ :=
  let φ₁ := rayleighJeans fputDispersion β γ; let φ₂ := fun ξ ↦ fputDispersion ξ * φ₁ ξ
  ![![∫ ξ in S, φ₁ ξ * φ₁ ξ ∂brillouinMeasure, ∫ ξ in S, φ₁ ξ * φ₂ ξ ∂brillouinMeasure],
    ![∫ ξ in S, φ₂ ξ * φ₁ ξ ∂brillouinMeasure, ∫ ξ in S, φ₂ ξ * φ₂ ξ ∂brillouinMeasure]]

theorem gramMatrixSet_def (β γ : ℝ) (S : Set (AddCircle (2 * Real.pi))) :
    gramMatrixSet β γ S =
      let φ₁ := rayleighJeans fputDispersion β γ; let φ₂ := fun ξ ↦ fputDispersion ξ * φ₁ ξ
      ![![∫ ξ in S, φ₁ ξ * φ₁ ξ ∂brillouinMeasure, ∫ ξ in S, φ₁ ξ * φ₂ ξ ∂brillouinMeasure],
        ![∫ ξ in S, φ₂ ξ * φ₁ ξ ∂brillouinMeasure, ∫ ξ in S, φ₂ ξ * φ₂ ξ ∂brillouinMeasure]] :=
  by rfl

@[simp, grind =] theorem gramMatrixSet_zero_zero (β γ : ℝ)
    (S : Set (AddCircle (2 * Real.pi))) : gramMatrixSet β γ S 0 0 =
      ∫ ξ in S, rayleighJeans fputDispersion β γ ξ *
        rayleighJeans fputDispersion β γ ξ ∂brillouinMeasure := by rfl

@[simp, grind =] theorem gramMatrixSet_zero_one (β γ : ℝ)
    (S : Set (AddCircle (2 * Real.pi))) : gramMatrixSet β γ S 0 1 =
      ∫ ξ in S, rayleighJeans fputDispersion β γ ξ *
        (fputDispersion ξ * rayleighJeans fputDispersion β γ ξ) ∂brillouinMeasure := by rfl

@[simp, grind =] theorem gramMatrixSet_one_zero (β γ : ℝ)
    (S : Set (AddCircle (2 * Real.pi))) : gramMatrixSet β γ S 1 0 =
      ∫ ξ in S, (fputDispersion ξ * rayleighJeans fputDispersion β γ ξ) *
        rayleighJeans fputDispersion β γ ξ ∂brillouinMeasure := by rfl

@[simp, grind =] theorem gramMatrixSet_one_one (β γ : ℝ)
    (S : Set (AddCircle (2 * Real.pi))) : gramMatrixSet β γ S 1 1 =
      ∫ ξ in S, (fputDispersion ξ * rayleighJeans fputDispersion β γ ξ) *
        (fputDispersion ξ * rayleighJeans fputDispersion β γ ξ) ∂brillouinMeasure := by rfl

theorem gramMatrixSet_isHermitian (β γ : ℝ) (S : Set (AddCircle (2 * Real.pi))) :
    (gramMatrixSet β γ S).IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.conjTranspose_apply, star_trivial, Fin.zero_eta, Fin.isValue, Fin.mk_one,
      gramMatrixSet_zero_zero, gramMatrixSet_zero_one, gramMatrixSet_one_zero,
      gramMatrixSet_one_one] <;>
    exact integral_congr_ae (Eventually.of_forall fun ξ ↦ mul_comm _ _)

/-- Positive definiteness of the full-torus Gram matrix $G_{\mathbb{T}}$. -/
theorem gramMatrixSet_univ_posDef {β γ : ℝ} (hpos : ∀ ξ, 0 < β * fputDispersion ξ + γ) :
    (gramMatrixSet β γ Set.univ).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (gramMatrixSet_isHermitian β γ Set.univ)
    fun v hv ↦ ?_
  set φ₁L2 := rayleighJeansL2 β γ hpos; set φ₂L2 := dispMulRayleighJeansL2 β γ hpos
  have hw_ne : v 0 • φ₁L2 + v 1 • φ₂L2 ≠ 0 := fun h0 ↦ hv <| funext <| by
    have hli := (Fintype.linearIndependent_iff.mp (rayleighJeansL2_linearIndependent hpos)) v
    rw [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_zero] at hli
    exact hli h0
  have hinner : ∀ (u₁ u₂ : Lp ℝ 2 brillouinMeasure) (f₁ f₂ : T → ℝ),
      (u₁ : T → ℝ) =ᵐ[brillouinMeasure] f₁ → (u₂ : T → ℝ) =ᵐ[brillouinMeasure] f₂ →
      ⟪u₁, u₂⟫_ℝ = ∫ ξ in Set.univ, f₁ ξ * f₂ ξ ∂brillouinMeasure := fun u₁ u₂ f₁ f₂ hu₁ hu₂ ↦ by
    rw [setIntegral_univ, MeasureTheory.L2.inner_def]
    exact integral_congr_ae (hu₁.mp (hu₂.mono fun ξ h2 h1 ↦ by
      simp only [RCLike.inner_apply, conj_trivial, h1, h2, mul_comm]))
  have h00 := hinner φ₁L2 φ₁L2 _ _ (rayleighJeansL2_coeFn β γ hpos) (rayleighJeansL2_coeFn β γ hpos)
  have h01 := hinner φ₁L2 φ₂L2 _ _ (rayleighJeansL2_coeFn β γ hpos)
    (dispMulRayleighJeansL2_coeFn β γ hpos)
  have h10 := hinner φ₂L2 φ₁L2 _ _ (dispMulRayleighJeansL2_coeFn β γ hpos)
    (rayleighJeansL2_coeFn β γ hpos)
  have h11 := hinner φ₂L2 φ₂L2 _ _ (dispMulRayleighJeansL2_coeFn β γ hpos)
    (dispMulRayleighJeansL2_coeFn β γ hpos)
  have hquad : star v ⬝ᵥ (gramMatrixSet β γ Set.univ *ᵥ v) =
      ⟪v 0 • φ₁L2 + v 1 • φ₂L2, v 0 • φ₁L2 + v 1 • φ₂L2⟫_ℝ := by
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, star_trivial, Fin.isValue,
      gramMatrixSet_zero_zero, gramMatrixSet_zero_one, gramMatrixSet_one_zero,
      gramMatrixSet_one_one, ← h00, ← h01, ← h10, ← h11, inner_add_left, inner_add_right,
      inner_smul_left, inner_smul_right, conj_trivial]; ring
  rw [hquad, real_inner_self_eq_norm_sq]; exact sq_pos_of_pos (norm_pos_iff.mpr hw_ne)

private def gramBasis (β γ : ℝ) : Fin 2 → T → ℝ
  | 0 => rayleighJeans fputDispersion β γ
  | 1 => fun ξ ↦ fputDispersion ξ * rayleighJeans fputDispersion β γ ξ

private lemma gramMatrixSet_eq_integral (β γ : ℝ) (S : Set T) (i j : Fin 2) :
    gramMatrixSet β γ S i j =
      ∫ ξ in S, gramBasis β γ i ξ * gramBasis β γ j ξ ∂brillouinMeasure := by
  fin_cases i <;> fin_cases j <;> rfl

private lemma posDef_fin_two_of_zero_zero_pos_of_det_pos {M : Matrix (Fin 2) (Fin 2) ℝ}
    (hH : M.IsHermitian) (h00 : 0 < M 0 0) (hdet : 0 < M.det) : M.PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hH fun x hx ↦ ?_
  have hsym : M 1 0 = M 0 1 := by simpa only [star_trivial] using hH.apply 0 1
  have hq : M 0 0 * (star x ⬝ᵥ (M *ᵥ x)) =
      (M 0 0 * x 0 + M 0 1 * x 1) ^ 2 + M.det * x 1 ^ 2 := by
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, star_trivial, Fin.isValue,
      Matrix.det_fin_two, hsym]; ring
  refine pos_of_mul_pos_right ?_ h00.le
  rw [hq]
  by_cases hx1 : x 1 = 0
  · have hx0 : x 0 ≠ 0 := fun h0 ↦ hx (by ext i; fin_cases i <;> simp [h0, hx1])
    rw [hx1, mul_zero, add_zero, zero_pow two_ne_zero, mul_zero, add_zero]
    exact sq_pos_of_ne_zero (mul_ne_zero h00.ne' hx0)
  · positivity

/-- Uniform bulk Gram matrix positive definiteness, invertibility, and inverse entry/operator
bounds for all sufficiently large times $t \ge T_0$. -/
theorem exists_bulkGramMatrix_inv_bound {β γ α : ℝ}
    (hpos : ∀ ξ, 0 < β * fputDispersion ξ + γ) (hα : 0 < α) :
    ∃ T₀ C_G : ℝ, 0 ≤ T₀ ∧ 0 < C_G ∧ ∀ t : ℝ, T₀ ≤ t →
      (gramMatrixSet β γ (bulkSet t α)).PosDef ∧
      IsUnit (gramMatrixSet β γ (bulkSet t α)) ∧
      (∀ i j : Fin 2, |(gramMatrixSet β γ (bulkSet t α))⁻¹ i j| ≤ C_G) ∧
      (∀ v : Fin 2 → ℝ, ∀ i : Fin 2,
        |((gramMatrixSet β γ (bulkSet t α))⁻¹ *ᵥ v) i| ≤ C_G * (|v 0| + |v 1|)) := by
  obtain ⟨cf, Cf, hcf, _, hfb⟩ := exists_bounds_rayleighJeans_fput hpos
  have hCf0 : 0 < Cf := (hcf.trans_le (hfb 0).1).trans_le (hfb 0).2
  have hbasis_c : ∀ i : Fin 2, Continuous (gramBasis β γ i) := fun i ↦ by
    fin_cases i
    · exact rayleighJeans_fput_continuous hpos
    · exact continuous_fputDispersion.mul (rayleighJeans_fput_continuous hpos)
  have hbasis_bd : ∀ i : Fin 2, ∀ ξ : T, 0 ≤ gramBasis β γ i ξ ∧ gramBasis β γ i ξ ≤ Cf :=
    fun i ξ ↦ by
      fin_cases i
      · exact ⟨(hcf.trans_le (hfb ξ).1).le, (hfb ξ).2⟩
      · have hnn : 0 ≤ rayleighJeans fputDispersion β γ ξ := (hcf.trans_le (hfb ξ).1).le
        exact ⟨mul_nonneg (fputDispersion_nonneg ξ) hnn,
          (mul_le_mul (fputDispersion_le_one ξ) (hfb ξ).2 hnn zero_le_one).trans_eq (one_mul _)⟩
  set G₀ := gramMatrixSet β γ Set.univ; have hG₀_pd := gramMatrixSet_univ_posDef hpos
  have hG₀_00 : 0 < G₀ 0 0 := by
    have h1 := hG₀_pd.dotProduct_mulVec_pos (show (![1, 0] : Fin 2 → ℝ) ≠ 0 by
      intro h0; simpa using congrFun h0 0)
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, star_trivial, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, zero_mul, add_zero, mul_one, one_mul]
      at h1
    exact h1
  have hG₀_sym : G₀ 1 0 = G₀ 0 1 := by
    simpa only [star_trivial] using (gramMatrixSet_isHermitian β γ Set.univ).apply 0 1
  have hdet₀ : 0 < G₀.det := by
    have h2 := hG₀_pd.dotProduct_mulVec_pos (show (![-G₀ 0 1, G₀ 0 0] : Fin 2 → ℝ) ≠ 0 by
      intro h0; have := congrFun h0 1; simp at this; linarith)
    have hid : star ![-G₀ 0 1, G₀ 0 0] ⬝ᵥ (G₀ *ᵥ ![-G₀ 0 1, G₀ 0 0]) = G₀ 0 0 * G₀.det := by
      simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, star_trivial, Fin.isValue,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.det_fin_two, hG₀_sym]; ring
    rw [hid] at h2; exact pos_of_mul_pos_right h2 hG₀_00.le
  set M₀ : ℝ := max (G₀ 0 0) (max (G₀ 0 1) (G₀ 1 1))
  have hM₀_pos : 0 < M₀ := hG₀_00.trans_le (le_max_left _ _)
  have hG₀_bd : ∀ i j : Fin 2, 0 ≤ G₀ i j ∧ G₀ i j ≤ M₀ := fun i j ↦ by
    refine ⟨by dsimp only [G₀]; rw [gramMatrixSet_eq_integral]; exact integral_nonneg fun ξ ↦
      mul_nonneg (hbasis_bd i ξ).1 (hbasis_bd j ξ).1, ?_⟩
    fin_cases i <;> fin_cases j
    · exact le_max_left _ _
    · exact (le_max_left _ _).trans (le_max_right _ _)
    · change G₀ 1 0 ≤ M₀; rw [hG₀_sym]; exact (le_max_left _ _).trans (le_max_right _ _)
    · exact (le_max_right _ _).trans (le_max_right _ _)
  set δ : ℝ := min (G₀ 0 0 / 2) (G₀.det / (8 * M₀))
  have hδ : 0 < δ := lt_min (half_pos hG₀_00) (div_pos hdet₀ (by positivity))
  set T₀ : ℝ := max 0 ((2 * Cf ^ 2 / δ) ^ (1 / α)); set C_G : ℝ := (2 / G₀.det) * M₀
  refine ⟨T₀, C_G, le_max_left _ _, by positivity, fun t ht ↦ ?_⟩
  have hr_le : timeBracket t ^ (-α) ≤ δ / (2 * Cf ^ 2) := by
    have hbase : (2 * Cf ^ 2 / δ) ^ (1 / α) ≤ timeBracket t := by
      rw [timeBracket_eq_of_nonneg ((le_max_left _ _).trans ht)]
      linarith [(le_max_right _ _).trans ht]
    have hr := Real.rpow_le_rpow_of_nonpos (by positivity) hbase (neg_nonpos.mpr hα.le)
    rwa [← Real.rpow_mul (by positivity), show (1 / α) * (-α) = -1 by field_simp [hα.ne'],
      Real.rpow_neg_one, inv_div] at hr
  set G_t := gramMatrixSet β γ (bulkSet t α); set E_t := gramMatrixSet β γ (edgeSet t α)
  have hsplit : ∀ i j : Fin 2, G_t i j + E_t i j = G₀ i j := fun i j ↦ by
    dsimp only [G_t, E_t, G₀]
    rw [gramMatrixSet_eq_integral, gramMatrixSet_eq_integral, gramMatrixSet_eq_integral,
      setIntegral_univ, bulkSet_def, add_comm]
    exact integral_add_compl (measurableSet_edgeSet t α)
      (((hbasis_c i).mul (hbasis_c j)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))
  have hE_bd : ∀ i j : Fin 2, 0 ≤ E_t i j ∧ E_t i j ≤ δ := fun i j ↦ by
    dsimp only [E_t]; rw [gramMatrixSet_eq_integral]
    refine ⟨integral_nonneg fun ξ ↦ mul_nonneg (hbasis_bd i ξ).1 (hbasis_bd j ξ).1, ?_⟩
    have hmono := integral_mono_of_nonneg
      (ae_of_all _ fun ξ ↦ mul_nonneg (hbasis_bd i ξ).1 (hbasis_bd j ξ).1)
      (integrable_const (Cf ^ 2) :
        IntegrableOn (fun _ ↦ Cf ^ 2) (edgeSet t α) brillouinMeasure)
      (ae_of_all _ fun ξ ↦ (mul_le_mul (hbasis_bd i ξ).2 (hbasis_bd j ξ).2
        (hbasis_bd j ξ).1 hCf0.le).trans_eq (sq Cf).symm)
    rw [setIntegral_const, smul_eq_mul] at hmono
    calc ∫ ξ in edgeSet t α, gramBasis β γ i ξ * gramBasis β γ j ξ ∂brillouinMeasure
        ≤ brillouinMeasure.real (edgeSet t α) * Cf ^ 2 := hmono
      _ ≤ (2 * (δ / (2 * Cf ^ 2))) * Cf ^ 2 := mul_le_mul_of_nonneg_right
          ((brillouinMeasure_real_edgeSet_le t α).trans (mul_le_mul_of_nonneg_left hr_le
            zero_le_two)) (sq_nonneg Cf)
      _ = δ := by field_simp [hCf0.ne']
  have hGt_bd : ∀ i j : Fin 2, 0 ≤ G_t i j ∧ G_t i j ≤ M₀ := fun i j ↦
    ⟨by dsimp only [G_t]; rw [gramMatrixSet_eq_integral]; exact integral_nonneg fun ξ ↦
      mul_nonneg (hbasis_bd i ξ).1 (hbasis_bd j ξ).1,
     by linarith [hsplit i j, (hE_bd i j).1, (hG₀_bd i j).2]⟩
  have hGt_00 : 0 < G_t 0 0 := by
    have hδ0 : δ ≤ G₀ 0 0 / 2 := min_le_left _ _; linarith [hsplit 0 0, (hE_bd 0 0).2]
  have hdet_gt : G₀.det / 2 ≤ G_t.det := by
    have hdiff_eq : G₀.det - G_t.det =
        E_t 0 0 * G₀ 1 1 + G_t 0 0 * E_t 1 1 - E_t 0 1 * G₀ 1 0 - G_t 0 1 * E_t 1 0 := by
      simp only [Matrix.det_fin_two]; rw [← hsplit 0 0, ← hsplit 0 1, ← hsplit 1 0, ← hsplit 1 1]
      ring
    have hm : ∀ x y : ℝ, 0 ≤ x → x ≤ δ → 0 ≤ y → y ≤ M₀ → |x * y| ≤ δ * M₀ :=
      fun x y hx0 hx hy0 hy ↦
        (abs_of_nonneg (mul_nonneg hx0 hy0)).symm ▸ mul_le_mul hx hy hy0 hδ.le
    have h1 := hm _ _ (hE_bd 0 0).1 (hE_bd 0 0).2 (hG₀_bd 1 1).1 (hG₀_bd 1 1).2
    have h2 := hm _ _ (hE_bd 1 1).1 (hE_bd 1 1).2 (hGt_bd 0 0).1 (hGt_bd 0 0).2
    have h3 := hm _ _ (hE_bd 0 1).1 (hE_bd 0 1).2 (hG₀_bd 1 0).1 (hG₀_bd 1 0).2
    have h4 := hm _ _ (hE_bd 1 0).1 (hE_bd 1 0).2 (hGt_bd 0 1).1 (hGt_bd 0 1).2
    rw [mul_comm] at h2 h4
    have ha := abs_sub (E_t 0 0 * G₀ 1 1 + G_t 0 0 * E_t 1 1 - E_t 0 1 * G₀ 1 0) (G_t 0 1 * E_t 1 0)
    have hb := abs_sub (E_t 0 0 * G₀ 1 1 + G_t 0 0 * E_t 1 1) (E_t 0 1 * G₀ 1 0)
    have hc := abs_add_le (E_t 0 0 * G₀ 1 1) (G_t 0 0 * E_t 1 1)
    have hmul_det : 4 * (δ * M₀) ≤ G₀.det / 2 :=
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (min_le_right _ _) hM₀_pos.le)
        (by norm_num)).trans_eq (by field_simp [hM₀_pos.ne']; norm_num)
    have hdiff : |G₀.det - G_t.det| ≤ G₀.det / 2 := by rw [hdiff_eq]; linarith
    linarith [(abs_le.mp hdiff).2]
  have hdet_pos : 0 < G_t.det := (half_pos hdet₀).trans_le hdet_gt
  have hinv_bd : ∀ i j : Fin 2, |G_t⁻¹ i j| ≤ C_G := fun i j ↦ by
    rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv, abs_mul,
      abs_of_pos (inv_pos.mpr hdet_pos)]
    have hadj : |G_t.adjugate i j| ≤ M₀ := by
      rw [Matrix.adjugate_fin_two]; fin_cases i <;> fin_cases j
      · change |G_t 1 1| ≤ M₀; rw [abs_of_nonneg (hGt_bd 1 1).1]; exact (hGt_bd 1 1).2
      · change |-G_t 0 1| ≤ M₀; rw [abs_neg, abs_of_nonneg (hGt_bd 0 1).1]; exact (hGt_bd 0 1).2
      · change |-G_t 1 0| ≤ M₀; rw [abs_neg, abs_of_nonneg (hGt_bd 1 0).1]; exact (hGt_bd 1 0).2
      · change |G_t 0 0| ≤ M₀; rw [abs_of_nonneg (hGt_bd 0 0).1]; exact (hGt_bd 0 0).2
    exact mul_le_mul (by rw [← one_div, div_le_div_iff₀ hdet_pos hdet₀]; linarith) hadj
      (abs_nonneg _) (by positivity)
  refine ⟨posDef_fin_two_of_zero_zero_pos_of_det_pos (gramMatrixSet_isHermitian β γ (bulkSet t α))
    hGt_00 hdet_pos, (Matrix.isUnit_iff_isUnit_det G_t).mpr (Ne.isUnit hdet_pos.ne'), hinv_bd,
    fun v i ↦ ?_⟩
  rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  calc |G_t⁻¹ i 0 * v 0 + G_t⁻¹ i 1 * v 1|
      ≤ |G_t⁻¹ i 0| * |v 0| + |G_t⁻¹ i 1| * |v 1| := by
        simpa only [abs_mul] using abs_add_le (G_t⁻¹ i 0 * v 0) (G_t⁻¹ i 1 * v 1)
    _ ≤ C_G * |v 0| + C_G * |v 1| := add_le_add
        (mul_le_mul_of_nonneg_right (hinv_bd i 0) (abs_nonneg _))
        (mul_le_mul_of_nonneg_right (hinv_bd i 1) (abs_nonneg _))
    _ = C_G * (|v 0| + |v 1|) := by ring

end BulkGramMatrix

/-! ### 3. Integrating-Factor Integral Asymptotic -/

section IntegratingFactor

/-- Exponential-power integrating-factor bound: for $a > 0$, $c > 0$, and $b \in \mathbb{R}$,
$e^{-c \langle t \rangle^a} \int_0^t e^{c \langle s \rangle^a} \langle s \rangle^b\,\mathrm{d}s
\lesssim_{a,b,c} \langle t \rangle^{b - a + 1}$ for all $t \ge 0$. -/
theorem exists_exp_integral_rpow_bound {a c : ℝ} (ha : 0 < a) (hc : 0 < c) (b : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 0 ≤ t →
      Real.exp (-c * timeBracket t ^ a) *
          ∫ s in (0 : ℝ)..t, Real.exp (c * timeBracket s ^ a) * timeBracket s ^ b ≤
        C * timeBracket t ^ (b - a + 1) := by
  let f : ℝ → ℝ := fun s ↦ Real.exp (c * timeBracket s ^ a) * timeBracket s ^ b
  let F : ℝ → ℝ := fun s ↦ Real.exp (c * (10 + s) ^ a) * (10 + s) ^ (b - a + 1)
  let F' : ℝ → ℝ := fun s ↦ Real.exp (c * (10 + s) ^ a) * (10 + s) ^ b *
    (c * a + (b - a + 1) * (10 + s) ^ (-a))
  have hf_cont : Continuous f := by
    have htb_c : Continuous timeBracket := continuous_const.add continuous_abs
    have htb_ne : ∀ s : ℝ, timeBracket s ≠ 0 := fun s ↦ (timeBracket_pos s).ne'
    exact (Real.continuous_exp.comp (continuous_const.mul
      (htb_c.rpow continuous_const fun s ↦ Or.inl (htb_ne s)))).mul
      (htb_c.rpow continuous_const fun s ↦ Or.inl (htb_ne s))
  have hF_deriv : ∀ s : ℝ, 0 ≤ s → HasDerivAt F (F' s) s := fun s hs ↦ by
    have hu_pos : 0 < 10 + s := by linarith
    have hu : HasDerivAt (fun x : ℝ ↦ 10 + x) 1 s := by
      simpa using (hasDerivAt_id' s).const_add (10 : ℝ)
    have hpow_a : HasDerivAt (fun x : ℝ ↦ (10 + x) ^ a) (a * (10 + s) ^ (a - 1)) s :=
      ((Real.hasDerivAt_rpow_const (p := a) (Or.inl hu_pos.ne')).comp s hu).congr_deriv (mul_one _)
    have hpow_b : HasDerivAt (fun x : ℝ ↦ (10 + x) ^ (b - a + 1))
        ((b - a + 1) * (10 + s) ^ (b - a + 1 - 1)) s :=
      ((Real.hasDerivAt_rpow_const (p := b - a + 1) (Or.inl hu_pos.ne')).comp s hu).congr_deriv
        (mul_one _)
    refine (((hpow_a.const_mul c).exp).mul hpow_b).congr_deriv ?_
    have hp1 : (10 + s) ^ (a - 1) * (10 + s) ^ (b - a + 1) = (10 + s) ^ b := by
      rw [← Real.rpow_add hu_pos]; congr 1; ring
    have hp2 : (10 + s) ^ (b - a + 1 - 1) = (10 + s) ^ b * (10 + s) ^ (-a) := by
      rw [← Real.rpow_add hu_pos]; congr 1; ring
    dsimp only [F']
    linear_combination Real.exp (c * (10 + s) ^ a) * (c * a * hp1 + (b - a + 1) * hp2)
  set S₀ : ℝ := max 0 (((2 * (|b - a + 1| + 1)) / (c * a)) ^ (1 / a))
  have hS₀_nn : 0 ≤ S₀ := le_max_left _ _
  have hF'_ge : ∀ s : ℝ, S₀ ≤ s → (c * a / 2) * f s ≤ F' s := fun s hs ↦ by
    have hu_pos : 0 < 10 + s := by linarith [hS₀_nn.trans hs]
    have hpow_le : (10 + s) ^ (-a) ≤ (c * a) / (2 * (|b - a + 1| + 1)) := by
      have h1 := Real.rpow_le_rpow_of_nonpos (by positivity)
        ((le_max_right _ _).trans (hs.trans (by linarith : s ≤ 10 + s))) (neg_nonpos.mpr ha.le)
      rwa [← Real.rpow_mul (by positivity), show (1 / a) * (-a) = -1 by field_simp [ha.ne'],
        Real.rpow_neg_one, inv_div] at h1
    have habs_le : |(b - a + 1) * (10 + s) ^ (-a)| ≤ c * a / 2 := by
      rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos hu_pos _)]
      calc |b - a + 1| * (10 + s) ^ (-a)
          ≤ (|b - a + 1| + 1) * ((c * a) / (2 * (|b - a + 1| + 1))) :=
            mul_le_mul (by linarith) hpow_le (Real.rpow_nonneg hu_pos.le _) (by positivity)
        _ = c * a / 2 := by field_simp [(by positivity : 0 < |b - a + 1| + 1).ne']
    dsimp only [f, F']; rw [timeBracket_eq_of_nonneg (hS₀_nn.trans hs)]
    calc (c * a / 2) * (Real.exp (c * (10 + s) ^ a) * (10 + s) ^ b)
        = Real.exp (c * (10 + s) ^ a) * (10 + s) ^ b * (c * a / 2) := by ring
      _ ≤ Real.exp (c * (10 + s) ^ a) * (10 + s) ^ b *
            (c * a + (b - a + 1) * (10 + s) ^ (-a)) :=
          mul_le_mul_of_nonneg_left (by linarith [(abs_le.mp habs_le).1]) (by positivity)
  set M₀ : ℝ := ∫ s in (0 : ℝ)..S₀, f s
  have hM₀_nn : 0 ≤ M₀ := intervalIntegral.integral_nonneg hS₀_nn fun s _ ↦ by
    dsimp only [f]; exact mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg (timeBracket_nonneg s) _)
  have hint_bd : ∀ t : ℝ, 0 ≤ t → ∫ s in (0 : ℝ)..t, f s ≤ M₀ + (2 / (c * a)) * F t :=
    fun t ht ↦ by
      have hF_nn : 0 ≤ F t := by dsimp only [F]; positivity
      by_cases hts : t ≤ S₀
      · exact (intervalIntegral.integral_mono_interval le_rfl ht hts (ae_of_all _ fun s ↦ by
          dsimp only [f]; exact mul_nonneg (Real.exp_pos _).le
            (Real.rpow_nonneg (timeBracket_nonneg s) _)) (hf_cont.intervalIntegrable 0 S₀)).trans
          (le_add_of_nonneg_right (mul_nonneg (by positivity) hF_nn))
      · push Not at hts
        have hadj : ∫ s in (0 : ℝ)..t, f s = M₀ + ∫ s in S₀..t, f s :=
          (intervalIntegral.integral_add_adjacent_intervals
            (hf_cont.intervalIntegrable 0 S₀) (hf_cont.intervalIntegrable S₀ t)).symm
        have hu_c : ContinuousOn (fun x : ℝ ↦ 10 + x) (Set.Icc S₀ t) :=
          continuousOn_const.add continuousOn_id
        have hu_ne : ∀ s ∈ Set.Icc S₀ t, (10 + s : ℝ) ≠ 0 := fun s hs ↦ by linarith [hS₀_nn, hs.1]
        have hF'_cont : ContinuousOn F' (Set.Icc S₀ t) :=
          ((Real.continuous_exp.comp_continuousOn (continuousOn_const.mul
            (hu_c.rpow_const fun s hs ↦ Or.inl (hu_ne s hs)))).mul
            (hu_c.rpow_const fun s hs ↦ Or.inl (hu_ne s hs))).mul
            (continuousOn_const.add (continuousOn_const.mul
              (hu_c.rpow_const fun s hs ↦ Or.inl (hu_ne s hs))))
        have hftc : ∫ s in S₀..t, F' s = F t - F S₀ :=
          intervalIntegral.integral_eq_sub_of_hasDerivAt
            (fun s hs ↦ hF_deriv s (hS₀_nn.trans ((Set.uIcc_of_le hts.le ▸ hs).1)))
            (hF'_cont.intervalIntegrable_of_Icc hts.le)
        have hmono_st : (c * a / 2) * ∫ s in S₀..t, f s ≤ F t - F S₀ := by
          rw [← intervalIntegral.integral_const_mul, ← hftc]
          exact intervalIntegral.integral_mono_on hts.le
            ((hf_cont.const_mul (c * a / 2)).intervalIntegrable S₀ t)
            (hF'_cont.intervalIntegrable_of_Icc hts.le) fun s hs ↦ hF'_ge s hs.1
        have hFS₀_nn : 0 ≤ F S₀ := by dsimp only [F]; positivity
        have htail : ∫ s in S₀..t, f s ≤ (2 / (c * a)) * F t := by
          have h1 : (c * a / 2) * ∫ s in S₀..t, f s ≤ F t := by linarith
          calc ∫ s in S₀..t, f s = (2 / (c * a)) * ((c * a / 2) * ∫ s in S₀..t, f s) := by
                field_simp [hc.ne', ha.ne']
            _ ≤ (2 / (c * a)) * F t := mul_le_mul_of_nonneg_left h1 (by positivity)
        rw [hadj]; exact add_le_add le_rfl htail
  obtain ⟨N, hN⟩ := exists_nat_ge (-(b - a + 1) / a)
  have hNa : -(b - a + 1) ≤ (N : ℝ) * a := (div_le_iff₀ ha).mp hN
  set C₁ : ℝ := M₀ * (N.factorial : ℝ) / c ^ N
  refine ⟨C₁ + 2 / (c * a), by positivity, fun t ht ↦ ?_⟩
  have htb_eq : timeBracket t = 10 + t := timeBracket_eq_of_nonneg ht
  have htb_ge1 : 1 ≤ timeBracket t := by linarith [ten_le_timeBracket t]
  have htb_pos : 0 < timeBracket t := timeBracket_pos t
  have hexp_inv : Real.exp (-c * timeBracket t ^ a) ≤
      ((N.factorial : ℝ) / c ^ N) * timeBracket t ^ (b - a + 1) := by
    have hpow_le : timeBracket t ^ (-(b - a + 1)) ≤ (timeBracket t ^ a) ^ N := by
      calc timeBracket t ^ (-(b - a + 1))
          ≤ timeBracket t ^ ((N : ℝ) * a) := Real.rpow_le_rpow_of_exponent_le htb_ge1 hNa
        _ = (timeBracket t ^ a) ^ (N : ℝ) := by rw [mul_comm, Real.rpow_mul htb_pos.le]
        _ = (timeBracket t ^ a) ^ N := Real.rpow_natCast _ N
    have hlow : (c ^ N / (N.factorial : ℝ)) * timeBracket t ^ (-(b - a + 1)) ≤
        Real.exp (c * timeBracket t ^ a) := by
      calc (c ^ N / (N.factorial : ℝ)) * timeBracket t ^ (-(b - a + 1))
          ≤ (c ^ N / (N.factorial : ℝ)) * (timeBracket t ^ a) ^ N :=
            mul_le_mul_of_nonneg_left hpow_le (by positivity)
        _ = (c * timeBracket t ^ a) ^ N / (N.factorial : ℝ) := by rw [mul_pow, div_mul_eq_mul_div]
        _ ≤ Real.exp (c * timeBracket t ^ a) :=
            Real.pow_div_factorial_le_exp (c * timeBracket t ^ a) (by positivity) N
    have hinv := inv_anti₀ (by positivity : 0 < (c ^ N / (N.factorial : ℝ)) *
      timeBracket t ^ (-(b - a + 1))) hlow
    rw [show -c * timeBracket t ^ a = -(c * timeBracket t ^ a) by ring, Real.exp_neg]
    refine hinv.trans_eq ?_
    rw [mul_inv, inv_div, ← Real.rpow_neg htb_pos.le, neg_neg]
  have hexp_M₀ : Real.exp (-c * timeBracket t ^ a) * M₀ ≤ C₁ * timeBracket t ^ (b - a + 1) := by
    calc Real.exp (-c * timeBracket t ^ a) * M₀
        ≤ (((N.factorial : ℝ) / c ^ N) * timeBracket t ^ (b - a + 1)) * M₀ :=
          mul_le_mul_of_nonneg_right hexp_inv hM₀_nn
      _ = C₁ * timeBracket t ^ (b - a + 1) := by dsimp only [C₁]; ring
  have hexp_F : Real.exp (-c * timeBracket t ^ a) * ((2 / (c * a)) * F t) =
      (2 / (c * a)) * timeBracket t ^ (b - a + 1) := by
    dsimp only [F]; rw [← htb_eq]
    calc Real.exp (-c * timeBracket t ^ a) *
          ((2 / (c * a)) * (Real.exp (c * timeBracket t ^ a) * timeBracket t ^ (b - a + 1)))
        = (2 / (c * a)) * ((Real.exp (-c * timeBracket t ^ a) * Real.exp (c * timeBracket t ^ a)) *
            timeBracket t ^ (b - a + 1)) := by ring
      _ = (2 / (c * a)) * timeBracket t ^ (b - a + 1) := by
          rw [← Real.exp_add, show -c * timeBracket t ^ a + c * timeBracket t ^ a = 0 by ring,
            Real.exp_zero, one_mul]
  calc Real.exp (-c * timeBracket t ^ a) * ∫ s in (0 : ℝ)..t, f s
      ≤ Real.exp (-c * timeBracket t ^ a) * (M₀ + (2 / (c * a)) * F t) :=
        mul_le_mul_of_nonneg_left (hint_bd t ht) (Real.exp_pos _).le
    _ = Real.exp (-c * timeBracket t ^ a) * M₀ +
          Real.exp (-c * timeBracket t ^ a) * ((2 / (c * a)) * F t) := by ring
    _ ≤ C₁ * timeBracket t ^ (b - a + 1) + (2 / (c * a)) * timeBracket t ^ (b - a + 1) :=
        add_le_add hexp_M₀ hexp_F.le
    _ = (C₁ + 2 / (c * a)) * timeBracket t ^ (b - a + 1) := by ring

end IntegratingFactor

end Papers.arxiv_2606_01358

end
end
