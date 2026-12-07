module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yifei Xiong, Nianqiao Phyllis Ju, Vinayak
   Rao, "Statistical Properties of Nonparametric MLE under Laplace Noise", arXiv:2608.25997,
   https://arxiv.org/abs/2608.25997. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.Support
public import Papers.arxiv_2608_25997.Model

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.MeasureTheory.Measure.Dirac

/-!
# NPMLE Support Characterization and Support Reduction

Formalizes Section 3.1 and Appendix A of Xiong, Ju, and Rao (`arXiv:2608.25997`):
1. Interval projection `projIcc`, `support_subset_Icc`, and convex combinations `convexComb` on
   `WassersteinIcc 1 a₁ a₂`.
2. General & Laplace gradient characterization (Lemma 3.1).
3. Support reduction (Theorem 3.2, Corollary 3.3).
4. Radial kernel witnesses (Remark): `laplaceKernel`, `paretoKernel`, and `stretchedExpKernel`.

## Source correspondence

* `main.tex` (`arXiv:2608.25997`, `CC BY 4.0`):
  Lemma 3.1 (L195–205, proof L762–797), Theorem 3.2 (L211–252), Corollary 3.3 (L256–266,
  proof L801–854), and Remark (L268–274).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal MeasureTheory NNReal Topology

namespace Papers.arxiv_2608_25997

/-! ### 1. Interval projection and convex combinations in `WassersteinIcc` -/

section ProjectionAndConvexComb

/-- Metric projection `Π_{[a₁, a₂]}(x) = max a₁ (min x a₂)` onto `[a₁, a₂]` (for `a₁ ≤ a₂`). -/
def projIcc (a₁ a₂ x : ℝ) : ℝ := max a₁ (min x a₂)

/-- Definitional unfolding of `projIcc`. -/
theorem projIcc_def (a₁ a₂ x : ℝ) : projIcc a₁ a₂ x = max a₁ (min x a₂) := by rfl

/-- When `a₁ ≤ a₂`, `projIcc a₁ a₂ x` belongs to `Set.Icc a₁ a₂`. -/
theorem projIcc_mem_Icc {a₁ a₂ : ℝ} (h : a₁ ≤ a₂) (x : ℝ) :
    projIcc a₁ a₂ x ∈ Set.Icc a₁ a₂ := ⟨le_max_left _ _, max_le h (min_le_right _ _)⟩

/-- `projIcc a₁ a₂` fixes points already in `Set.Icc a₁ a₂`. -/
theorem projIcc_eq_self {a₁ a₂ x : ℝ} (hx : x ∈ Set.Icc a₁ a₂) : projIcc a₁ a₂ x = x := by
  rw [projIcc_def, min_eq_left hx.2, max_eq_right hx.1]

/-- For `x ≤ a₁ ≤ a₂`, `projIcc a₁ a₂ x = a₁`. -/
@[simp] theorem projIcc_eq_left {a₁ a₂ x : ℝ} (h : a₁ ≤ a₂) (hx : x ≤ a₁) :
    projIcc a₁ a₂ x = a₁ := by rw [projIcc_def, min_eq_left (hx.trans h), max_eq_left hx]

/-- For `a₁ ≤ a₂ ≤ x`, `projIcc a₁ a₂ x = a₂`. -/
@[simp] theorem projIcc_eq_right {a₁ a₂ x : ℝ} (h : a₁ ≤ a₂) (hx : a₂ ≤ x) :
    projIcc a₁ a₂ x = a₂ := by rw [projIcc_def, min_eq_right hx, max_eq_right h]

/-- Strict lower-bound characterization for `projIcc a₁ a₂ x`. -/
theorem lt_projIcc_iff {a₁ a₂ x y : ℝ} : y < projIcc a₁ a₂ x ↔ y < a₁ ∨ (y < x ∧ y < a₂) := by
  rw [projIcc_def, lt_max_iff, lt_min_iff]

/-- Strict upper-bound characterization for `projIcc a₁ a₂ x`. -/
theorem projIcc_lt_iff {a₁ a₂ x y : ℝ} : projIcc a₁ a₂ x < y ↔ a₁ < y ∧ (x < y ∨ a₂ < y) := by
  rw [projIcc_def, max_lt_iff, min_lt_iff]

/-- Every law in `MeasureTheory.WassersteinIcc p a₁ a₂` has support contained in `[a₁, a₂]`. -/
theorem support_subset_Icc {p : ℝ≥0∞} {a₁ a₂ : ℝ} (g : MeasureTheory.WassersteinIcc p a₁ a₂) :
    g.toMeasure.support ⊆ Set.Icc a₁ a₂ :=
  Measure.support_subset_of_isClosed isClosed_Icc g.ae_mem_Icc

private def convexCombProba {a₁ a₂ : ℝ} (g₁ g₂ : MeasureTheory.WassersteinIcc 1 a₁ a₂)
    (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) : ProbabilityMeasure ℝ :=
  ⟨ENNReal.ofReal (1 - t) • g₁.toMeasure + ENNReal.ofReal t • g₂.toMeasure, ⟨by
    simp only [add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one]
    rw [← ENNReal.ofReal_add (sub_nonneg.mpr ht.2) ht.1, sub_add_cancel, ENNReal.ofReal_one]⟩⟩

/-- Convex combination `(1 - t) g₁ + t g₂` in `MeasureTheory.WassersteinIcc 1 a₁ a₂`. -/
def convexComb {a₁ a₂ : ℝ} (g₁ g₂ : MeasureTheory.WassersteinIcc 1 a₁ a₂) (t : ℝ)
    (ht : t ∈ Set.Icc (0 : ℝ) 1) : MeasureTheory.WassersteinIcc 1 a₁ a₂ :=
  let pμ : ProbabilityMeasure ℝ := convexCombProba g₁ g₂ t ht
  have hcompl : (pμ : Measure ℝ) (Set.Icc a₁ a₂)ᶜ = 0 := by
    have h0₁ : g₁.toMeasure (Set.Icc a₁ a₂)ᶜ = 0 := ae_iff.mp g₁.ae_mem_Icc
    have h0₂ : g₂.toMeasure (Set.Icc a₁ a₂)ᶜ = 0 := ae_iff.mp g₂.ae_mem_Icc
    change (ENNReal.ofReal (1 - t) • g₁.toMeasure + ENNReal.ofReal t • g₂.toMeasure)
      (Set.Icc a₁ a₂)ᶜ = 0
    rw [add_apply, smul_apply, smul_apply, h0₁, h0₂, smul_zero, smul_zero, add_zero]
  have hmom := TauCeti.hasFiniteMoment_of_ae_mem_of_isBounded a₁
    (Metric.isBounded_Icc a₁ a₂) (ae_iff.mpr hcompl)
  MeasureTheory.WassersteinIcc.mk (TauCeti.WassersteinSpace.mk pμ hmom) <| by
    rw [MeasureTheory.mem_wassersteinIccSet_iff,
      congrArg ProbabilityMeasure.toMeasure (TauCeti.WassersteinSpace.coe_mk pμ hmom)]
    exact hcompl

/-- Underlying Borel measure of `convexComb`. -/
@[simp] theorem toMeasure_convexComb {a₁ a₂ : ℝ} (g₁ g₂ : MeasureTheory.WassersteinIcc 1 a₁ a₂)
    (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    (convexComb g₁ g₂ t ht).toMeasure =
      ENNReal.ofReal (1 - t) • g₁.toMeasure + ENNReal.ofReal t • g₂.toMeasure := by
  dsimp only [convexComb]
  rw [MeasureTheory.WassersteinIcc.toMeasure_mk, TauCeti.WassersteinSpace.coe_mk]; rfl

/-- Integration against `convexComb g₁ g₂ t ht` splits linearly. -/
theorem integral_convexComb {a₁ a₂ : ℝ} (g₁ g₂ : MeasureTheory.WassersteinIcc 1 a₁ a₂)
    (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) {f : ℝ → ℝ}
    (hf₁ : Integrable f g₁.toMeasure) (hf₂ : Integrable f g₂.toMeasure) :
    ∫ x, f x ∂(convexComb g₁ g₂ t ht).toMeasure =
      (1 - t) * ∫ x, f x ∂g₁.toMeasure + t * ∫ x, f x ∂g₂.toMeasure := by
  rw [toMeasure_convexComb, integral_add_measure (hf₁.smul_measure ENNReal.ofReal_ne_top)
    (hf₂.smul_measure ENNReal.ofReal_ne_top), integral_smul_measure, integral_smul_measure,
    ENNReal.toReal_ofReal (sub_nonneg.mpr ht.2), ENNReal.toReal_ofReal ht.1]
  simp [smul_eq_mul]

end ProjectionAndConvexComb

/-! ### 2. General radial-kernel NPMLE framework and support characterization -/

section SupportCharacterization

/-- Mixture density `m_g(x) = ∫ θ, φ(|x - θ|) dg(θ)` for radial kernel `φ` and mixing `g`. -/
def radialMixtureDensity {a₁ a₂ : ℝ} (φ : ℝ → ℝ)
    (g : MeasureTheory.WassersteinIcc 1 a₁ a₂) (x : ℝ) : ℝ := ∫ θ, φ |x - θ| ∂g.toMeasure

/-- Definitional unfolding of `radialMixtureDensity`. -/
theorem radialMixtureDensity_def {a₁ a₂ : ℝ} (φ : ℝ → ℝ)
    (g : MeasureTheory.WassersteinIcc 1 a₁ a₂) (x : ℝ) :
    radialMixtureDensity φ g x = ∫ θ, φ |x - θ| ∂g.toMeasure := by rfl

private lemma laplaceKernel_abs (b z : ℝ) : laplaceKernel b |z| = laplaceKernel b z := by
  rcases le_total 0 z with hz | hz
  · rw [abs_of_nonneg hz]
  · rw [abs_of_nonpos hz, laplaceKernel_neg]

/-- Specializing `radialMixtureDensity` to `laplaceKernel b` recovers `mixtureDensity b`. -/
theorem radialMixtureDensity_laplaceKernel {a : ℝ} (b : ℝ)
    (g : MeasureTheory.WassersteinIcc 1 (-a) a) (x : ℝ) :
    radialMixtureDensity (laplaceKernel b) g x = mixtureDensity b g x := by
  simp only [radialMixtureDensity_def, mixtureDensity_def, laplaceKernel_abs]

/-- `radialMixtureDensity` evaluated at a Dirac mass `δ_μ`. -/
@[simp] theorem radialMixtureDensity_dirac {a₁ a₂ : ℝ} (φ : ℝ → ℝ) {μ : ℝ}
    (hμ : μ ∈ Set.Icc a₁ a₂) (x : ℝ) :
    radialMixtureDensity φ (MeasureTheory.WassersteinIcc.dirac μ hμ) x = φ |x - μ| := by
  rw [radialMixtureDensity_def, MeasureTheory.WassersteinIcc.toMeasure_dirac, integral_dirac]

private lemma measurable_radialKernel_of_continuousOn_Ioi {φ : ℝ → ℝ}
    (hφ : ContinuousOn φ (Set.Ioi 0)) (x : ℝ) : Measurable (fun θ : ℝ ↦ φ |x - θ|) := by
  have hcont : ContinuousOn (fun θ : ℝ ↦ φ |x - θ|) ({x}ᶜ) :=
    hφ.comp (continuous_abs.comp (continuous_const.sub continuous_id)).continuousOn
      fun θ hθ ↦ Set.mem_Ioi.mpr (abs_pos.mpr (sub_ne_zero.mpr
        (Ne.symm (Set.mem_compl_singleton_iff.mp hθ))))
  exact hcont.measurable_of_countable_compl (by simp)

private lemma radialKernel_lower_bound {a₁ a₂ : ℝ} {φ : ℝ → ℝ}
    (hφ_pos : ∀ t ∈ Set.Ici (0 : ℝ), 0 < φ t) (hφ_c2 : ContDiffOn ℝ 2 φ (Set.Ioi 0))
    (hφ'_neg : ∀ t ∈ Set.Ioi (0 : ℝ), deriv φ t < 0) (x : ℝ) :
    ∃ c_min : ℝ, 0 < c_min ∧ ∀ θ ∈ Set.Icc a₁ a₂, c_min ≤ φ |x - θ| := by
  have hanti : StrictAntiOn φ (Set.Ioi 0) := strictAntiOn_of_deriv_neg (convex_Ioi 0)
    hφ_c2.continuousOn fun t ht ↦ hφ'_neg t (interior_subset ht)
  let M : ℝ := max |x - a₁| |x - a₂| + 1
  have hM_pos : 0 < M := by positivity
  refine ⟨min (φ 0) (φ M), lt_min (hφ_pos 0 le_rfl) (hφ_pos M hM_pos.le), fun θ hθ ↦ ?_⟩
  rcases eq_or_lt_of_le (abs_nonneg (x - θ)) with h0 | hpos
  · exact (min_le_left _ _).trans_eq (by rw [← h0])
  · have hle : |x - θ| ≤ M := by
      have hbd : |x - θ| ≤ max |x - a₁| |x - a₂| := abs_le.mpr
        ⟨by linarith [hθ.2, neg_le_abs (x - a₂), le_max_right |x - a₁| |x - a₂|],
         by linarith [hθ.1, le_abs_self (x - a₁), le_max_left |x - a₁| |x - a₂|]⟩
      linarith
    rcases eq_or_lt_of_le hle with heq | hlt
    · exact (min_le_right _ _).trans_eq (congrArg φ heq.symm)
    · exact (min_le_right _ _).trans (hanti hpos hM_pos hlt).le

private lemma radialKernel_bddAbove_of_bddAbove_Ioc {φ : ℝ → ℝ}
    (hφ_c2 : ContDiffOn ℝ 2 φ (Set.Ioi 0)) (hφ'_neg : ∀ t ∈ Set.Ioi (0 : ℝ), deriv φ t < 0)
    (hbdd : BddAbove (φ '' Set.Ioc 0 1)) : ∃ M_top : ℝ, ∀ t : ℝ, 0 ≤ t → φ t ≤ M_top := by
  obtain ⟨B, hB⟩ := hbdd
  have hanti : StrictAntiOn φ (Set.Ioi 0) := strictAntiOn_of_deriv_neg (convex_Ioi 0)
    hφ_c2.continuousOn fun t ht ↦ hφ'_neg t (interior_subset ht)
  refine ⟨max (φ 0) (max B (φ 1)), fun t ht ↦ ?_⟩
  rcases eq_or_lt_of_le ht with rfl | hpos
  · exact le_max_left _ _
  · by_cases hle1 : t ≤ 1
    · exact (hB ⟨t, ⟨hpos, hle1⟩, rfl⟩).trans ((le_max_left _ _).trans (le_max_right _ _))
    · exact (hanti zero_lt_one hpos (lt_of_not_ge hle1)).le.trans
        ((le_max_right _ _).trans (le_max_right _ _))

private lemma radialKernel_bddAbove_Icc_of_notMem_Icc {a₁ a₂ : ℝ} {φ : ℝ → ℝ}
    (hφ_c2 : ContDiffOn ℝ 2 φ (Set.Ioi 0)) (hφ'_neg : ∀ t ∈ Set.Ioi (0 : ℝ), deriv φ t < 0)
    {x : ℝ} (hx : x ∉ Set.Icc a₁ a₂) : ∃ M_top : ℝ, ∀ θ ∈ Set.Icc a₁ a₂, φ |x - θ| ≤ M_top := by
  have hanti : StrictAntiOn φ (Set.Ioi 0) := strictAntiOn_of_deriv_neg (convex_Ioi 0)
    hφ_c2.continuousOn fun t ht ↦ hφ'_neg t (interior_subset ht)
  let δ : ℝ := if x < a₁ then a₁ - x else x - a₂
  have hδ_pos : 0 < δ := by
    dsimp only [δ]; split_ifs with h1
    · linarith
    · have h2 : a₂ < x := by
        rw [Set.mem_Icc, not_and_or, not_le, not_le] at hx
        exact hx.elim (fun h ↦ absurd h h1) id
      linarith
  refine ⟨φ δ, fun θ hθ ↦ ?_⟩
  have hδ_le : δ ≤ |x - θ| := by
    dsimp only [δ]; split_ifs with h1
    · rw [abs_of_neg (by linarith [hθ.1]), neg_sub]; linarith [hθ.1]
    · have h2 : a₂ < x := by
        rw [Set.mem_Icc, not_and_or, not_le, not_le] at hx
        exact hx.elim (fun h ↦ absurd h h1) id
      rw [abs_of_pos (by linarith [hθ.2])]; linarith [hθ.2]
  exact hanti.antitoneOn hδ_pos (hδ_pos.trans_le hδ_le) hδ_le

/-- Linearity of `radialMixtureDensity` under `convexComb`. -/
theorem radialMixtureDensity_convexComb {a₁ a₂ : ℝ} {φ : ℝ → ℝ}
    (g₁ g₂ : MeasureTheory.WassersteinIcc 1 a₁ a₂) (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) (x : ℝ)
    (h₁ : Integrable (fun θ ↦ φ |x - θ|) g₁.toMeasure)
    (h₂ : Integrable (fun θ ↦ φ |x - θ|) g₂.toMeasure) :
    radialMixtureDensity φ (convexComb g₁ g₂ t ht) x =
      (1 - t) * radialMixtureDensity φ g₁ x + t * radialMixtureDensity φ g₂ x :=
  integral_convexComb g₁ g₂ t ht h₁ h₂

/-- Strict positivity of `radialMixtureDensity` for strictly positive integrable radial kernels. -/
theorem radialMixtureDensity_pos {a₁ a₂ : ℝ} {φ : ℝ → ℝ}
    (hφ_pos : ∀ t ∈ Set.Ici (0 : ℝ), 0 < φ t) (hφ_c2 : ContDiffOn ℝ 2 φ (Set.Ioi 0))
    (hφ'_neg : ∀ t ∈ Set.Ioi (0 : ℝ), deriv φ t < 0)
    (g : MeasureTheory.WassersteinIcc 1 a₁ a₂) (x : ℝ)
    (hint : Integrable (fun θ ↦ φ |x - θ|) g.toMeasure) :
    0 < radialMixtureDensity φ g x := by
  obtain ⟨c_min, hc_pos, hc_le⟩ := radialKernel_lower_bound hφ_pos hφ_c2 hφ'_neg x
  have hae : ∀ᵐ θ ∂g.toMeasure, c_min ≤ φ |x - θ| := by
    filter_upwards [g.ae_mem_Icc] with θ hθ; exact hc_le θ hθ
  exact lt_of_lt_of_le hc_pos <| by
    simpa [radialMixtureDensity_def] using integral_mono_ae (integrable_const _) hint hae

/-- Radial mixture log-likelihood `ℓ_n(g) = ∑ i, log (radialMixtureDensity φ g (X i))`. -/
def radialLogLik {n : ℕ} {a₁ a₂ : ℝ} (φ : ℝ → ℝ) (X : Fin n → ℝ)
    (g : MeasureTheory.WassersteinIcc 1 a₁ a₂) : ℝ :=
  ∑ i : Fin n, Real.log (radialMixtureDensity φ g (X i))

/-- Definitional unfolding of `radialLogLik`. -/
theorem radialLogLik_def {n : ℕ} {a₁ a₂ : ℝ} (φ : ℝ → ℝ) (X : Fin n → ℝ)
    (g : MeasureTheory.WassersteinIcc 1 a₁ a₂) :
    radialLogLik φ X g = ∑ i : Fin n, Real.log (radialMixtureDensity φ g (X i)) := by rfl

/-- Specializing `radialLogLik` to `laplaceKernel b` recovers `laplaceLogLik b`. -/
theorem radialLogLik_laplaceKernel {n : ℕ} {a : ℝ} (b : ℝ) (X : Fin n → ℝ)
    (g : MeasureTheory.WassersteinIcc 1 (-a) a) :
    radialLogLik (laplaceKernel b) X g = laplaceLogLik b X g := by
  simp only [radialLogLik_def, laplaceLogLik_def, radialMixtureDensity_laplaceKernel]

/-- Predicate asserting that `g` is an NPMLE for radial kernel `φ` over `WassersteinIcc 1 a₁ a₂`. -/
def IsGeneralNPMLE {n : ℕ} {a₁ a₂ : ℝ} (φ : ℝ → ℝ) (X : Fin n → ℝ)
    (g : MeasureTheory.WassersteinIcc 1 a₁ a₂) : Prop :=
  ∀ g' : MeasureTheory.WassersteinIcc 1 a₁ a₂, radialLogLik φ X g' ≤ radialLogLik φ X g

/-- Definitional unfolding of `IsGeneralNPMLE`. -/
theorem isGeneralNPMLE_def {n : ℕ} {a₁ a₂ : ℝ} (φ : ℝ → ℝ) (X : Fin n → ℝ)
    (g : MeasureTheory.WassersteinIcc 1 a₁ a₂) :
    IsGeneralNPMLE φ X g =
      ∀ g' : MeasureTheory.WassersteinIcc 1 a₁ a₂, radialLogLik φ X g' ≤ radialLogLik φ X g := by
  rfl

/-- Characterization of `IsGeneralNPMLE`. -/
@[simp] theorem isGeneralNPMLE_iff {n : ℕ} {a₁ a₂ : ℝ} (φ : ℝ → ℝ) (X : Fin n → ℝ)
    (g : MeasureTheory.WassersteinIcc 1 a₁ a₂) :
    IsGeneralNPMLE φ X g ↔
      ∀ g' : MeasureTheory.WassersteinIcc 1 a₁ a₂, radialLogLik φ X g' ≤ radialLogLik φ X g := by
  rfl

/-- Equivalence between `IsNPMLE` and `IsGeneralNPMLE` for `laplaceKernel b`. -/
theorem isNPMLE_iff_isGeneralNPMLE {n : ℕ} {a : ℝ} (b : ℝ) (X : Fin n → ℝ)
    (g : MeasureTheory.WassersteinIcc 1 (-a) a) :
    IsNPMLE b X g ↔ IsGeneralNPMLE (laplaceKernel b) X g := by
  simp only [isNPMLE_iff, isGeneralNPMLE_iff, radialLogLik_laplaceKernel]

private lemma not_isGeneralNPMLE_of_not_bddAbove_of_mem_Icc {n : ℕ} {a₁ a₂ : ℝ} {φ : ℝ → ℝ}
    {X : Fin n → ℝ} {gHat : MeasureTheory.WassersteinIcc 1 a₁ a₂} (ha_lt : a₁ < a₂)
    (hφ_pos : ∀ t ∈ Set.Ici (0 : ℝ), 0 < φ t) (hφ_c2 : ContDiffOn ℝ 2 φ (Set.Ioi 0))
    (hφ'_neg : ∀ t ∈ Set.Ioi (0 : ℝ), deriv φ t < 0) (hnbdd : ¬ BddAbove (φ '' Set.Ioc 0 1))
    {i₀ : Fin n} (hXi₀ : X i₀ ∈ Set.Icc a₁ a₂) (hnpmle : IsGeneralNPMLE φ X gHat) : False := by
  have hanti : StrictAntiOn φ (Set.Ioi 0) := strictAntiOn_of_deriv_neg (convex_Ioi 0)
    hφ_c2.continuousOn fun t ht ↦ hφ'_neg t (interior_subset ht)
  let M_all : ℝ := Finset.univ.sup' ⟨i₀, Finset.mem_univ _⟩ (fun j ↦ max |X j - a₁| |X j - a₂|) + 1
  have hsup_nn : 0 ≤ Finset.univ.sup' ⟨i₀, Finset.mem_univ _⟩
      (fun j ↦ max |X j - a₁| |X j - a₂|) :=
    ((abs_nonneg _).trans (le_max_left _ _)).trans (Finset.le_sup' _ (Finset.mem_univ i₀))
  have hM_pos : 0 < M_all := by linarith
  let c_min : ℝ := min (φ 0) (φ M_all)
  have hc_pos : 0 < c_min := lt_min (hφ_pos 0 le_rfl) (hφ_pos M_all hM_pos.le)
  have hc_le : ∀ (j : Fin n) {μ : ℝ}, μ ∈ Set.Icc a₁ a₂ → c_min ≤ φ |X j - μ| := fun j μ hμ ↦ by
    rcases eq_or_lt_of_le (abs_nonneg (X j - μ)) with h0 | hpos
    · exact (min_le_left _ _).trans_eq (by rw [← h0])
    · have hj_le := Finset.le_sup' (fun k : Fin n ↦ max |X k - a₁| |X k - a₂|) (Finset.mem_univ j)
      have hbd : |X j - μ| ≤ M_all := by
        have h1 : |X j - μ| ≤ max |X j - a₁| |X j - a₂| := abs_le.mpr
          ⟨by linarith [hμ.2, neg_le_abs (X j - a₂), le_max_right |X j - a₁| |X j - a₂|],
           by linarith [hμ.1, le_abs_self (X j - a₁), le_max_left |X j - a₁| |X j - a₂|]⟩
        linarith
      exact (min_le_right _ _).trans (hanti.antitoneOn hpos hM_pos hbd)
  let L_star : ℝ := radialLogLik φ X gHat
  let C_other : ℝ := ((n - 1 : ℕ) : ℝ) * Real.log c_min
  let target : ℝ := Real.exp (L_star - C_other + 1)
  have hnot_upper : ¬ (∀ y ∈ φ '' Set.Ioc 0 1, y ≤ target) := fun hu ↦ hnbdd ⟨target, hu⟩
  push Not at hnot_upper
  obtain ⟨_, ⟨t₁, ht₁, rfl⟩, ht₁_gt⟩ := hnot_upper
  let δ : ℝ := min t₁ ((a₂ - a₁) / 2)
  have hδ_pos : 0 < δ := lt_min ht₁.1 (div_pos (sub_pos.mpr ha_lt) two_pos)
  have hδ_le_t₁ : δ ≤ t₁ := min_le_left _ _
  have h2δ : 2 * δ ≤ a₂ - a₁ := by linarith [min_le_right t₁ ((a₂ - a₁) / 2)]
  let μ : ℝ := if X i₀ + δ ≤ a₂ then X i₀ + δ else X i₀ - δ
  have hμ_mem : μ ∈ Set.Icc a₁ a₂ := by
    dsimp only [μ]; split_ifs with hcase
    · exact ⟨by linarith [hXi₀.1], hcase⟩
    · have hgt : a₂ < X i₀ + δ := lt_of_not_ge hcase
      exact ⟨by linarith, by linarith [hXi₀.2]⟩
  have hdist : |X i₀ - μ| = δ := by
    dsimp only [μ]; split_ifs with hcase
    · simp only [sub_add_cancel_left, abs_neg, abs_of_pos hδ_pos]
    · simp only [sub_sub_cancel, abs_of_pos hδ_pos]
  have hφ_gt : target < φ |X i₀ - μ| :=
    lt_of_lt_of_le ht₁_gt (hdist ▸ hanti.antitoneOn hδ_pos ht₁.1 hδ_le_t₁)
  have hlog_i0 : L_star - C_other + 1 < Real.log (φ |X i₀ - μ|) := by
    simpa [target] using Real.log_lt_log (Real.exp_pos _) hφ_gt
  have hlog_other : C_other ≤ ∑ j ∈ Finset.univ.erase i₀, Real.log (φ |X j - μ|) := by
    have hcard : (Finset.univ.erase i₀ : Finset (Fin n)).card = n - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]
    calc C_other = ∑ _j ∈ Finset.univ.erase i₀, Real.log c_min := by
          rw [Finset.sum_const, nsmul_eq_mul, hcard]
      _ ≤ ∑ j ∈ Finset.univ.erase i₀, Real.log (φ |X j - μ|) :=
          Finset.sum_le_sum fun j _ ↦ Real.log_le_log hc_pos (hc_le j hμ_mem)
  have hlik_lt : L_star < radialLogLik φ X (MeasureTheory.WassersteinIcc.dirac μ hμ_mem) := by
    rw [radialLogLik_def]
    simp_rw [radialMixtureDensity_dirac]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀)]
    linarith
  exact hlik_lt.not_ge (hnpmle (MeasureTheory.WassersteinIcc.dirac μ hμ_mem))

private lemma radialKernel_integrable_and_pos_of_isGeneralNPMLE {n : ℕ} {a₁ a₂ : ℝ} {φ : ℝ → ℝ}
    {X : Fin n → ℝ} {gHat : MeasureTheory.WassersteinIcc 1 a₁ a₂}
    (hφ_pos : ∀ t ∈ Set.Ici (0 : ℝ), 0 < φ t) (hφ_c2 : ContDiffOn ℝ 2 φ (Set.Ioi 0))
    (hφ'_neg : ∀ t ∈ Set.Ioi (0 : ℝ), deriv φ t < 0) (hnpmle : IsGeneralNPMLE φ X gHat)
    (i : Fin n) :
    (∃ M : ℝ, ∀ θ ∈ Set.Icc a₁ a₂, φ |X i - θ| ≤ M) ∧
      ∀ g : MeasureTheory.WassersteinIcc 1 a₁ a₂,
        Integrable (fun θ ↦ φ |X i - θ|) g.toMeasure ∧ 0 < radialMixtureDensity φ g (X i) := by
  have hbdd_Icc : ∃ M : ℝ, ∀ θ ∈ Set.Icc a₁ a₂, φ |X i - θ| ≤ M := by
    rcases eq_or_lt_of_le gHat.le with ha_eq | ha_lt
    · refine ⟨φ |X i - a₁|, fun θ hθ ↦ ?_⟩
      have heq : θ = a₁ := le_antisymm (ha_eq ▸ hθ.2) hθ.1
      rw [heq]
    · by_cases hbdd : BddAbove (φ '' Set.Ioc 0 1)
      · obtain ⟨M, hM⟩ := radialKernel_bddAbove_of_bddAbove_Ioc hφ_c2 hφ'_neg hbdd
        exact ⟨M, fun θ _ ↦ hM _ (abs_nonneg _)⟩
      · by_cases hXi : X i ∈ Set.Icc a₁ a₂
        · exact absurd (not_isGeneralNPMLE_of_not_bddAbove_of_mem_Icc ha_lt hφ_pos hφ_c2 hφ'_neg
            hbdd hXi hnpmle) False.elim
        · exact radialKernel_bddAbove_Icc_of_notMem_Icc hφ_c2 hφ'_neg hXi
  obtain ⟨M, hM⟩ := hbdd_Icc
  refine ⟨⟨M, hM⟩, fun g ↦ ?_⟩
  have hint : Integrable (fun θ ↦ φ |X i - θ|) g.toMeasure := by
    refine Integrable.of_bound
      (measurable_radialKernel_of_continuousOn_Ioi hφ_c2.continuousOn (X i)).aestronglyMeasurable
      M ?_
    filter_upwards [g.ae_mem_Icc] with θ hθ
    rw [Real.norm_of_nonneg (hφ_pos _ (abs_nonneg _)).le]
    exact hM θ hθ
  exact ⟨hint, radialMixtureDensity_pos hφ_pos hφ_c2 hφ'_neg g (X i) hint⟩

/-- Directional derivative gradient function `D_g(μ) = (1/n) ∑ i, φ(|X_i - μ|) / m_g(X_i)`. -/
def generalGradientFunc {n : ℕ} {a₁ a₂ : ℝ} (φ : ℝ → ℝ) (X : Fin n → ℝ)
    (g : MeasureTheory.WassersteinIcc 1 a₁ a₂) (μ : ℝ) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i : Fin n, φ |X i - μ| / radialMixtureDensity φ g (X i)

/-- Definitional unfolding of `generalGradientFunc`. -/
theorem generalGradientFunc_def {n : ℕ} {a₁ a₂ : ℝ} (φ : ℝ → ℝ) (X : Fin n → ℝ)
    (g : MeasureTheory.WassersteinIcc 1 a₁ a₂) :
    generalGradientFunc φ X g =
      fun μ ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, φ |X i - μ| / radialMixtureDensity φ g (X i) := by rfl

/-- Pointwise evaluation of `generalGradientFunc`. -/
theorem generalGradientFunc_apply {n : ℕ} {a₁ a₂ : ℝ} (φ : ℝ → ℝ) (X : Fin n → ℝ)
    (g : MeasureTheory.WassersteinIcc 1 a₁ a₂) (μ : ℝ) :
    generalGradientFunc φ X g μ =
      (n : ℝ)⁻¹ * ∑ i : Fin n, φ |X i - μ| / radialMixtureDensity φ g (X i) := by rfl

/-- Gradient function `D_g(μ) = (1/n) ∑ i, f_b(X_i - μ) / m_g(X_i)` for the Laplace NPMLE. -/
def gradientFunc {n : ℕ} {a : ℝ} (b : ℝ) (X : Fin n → ℝ)
    (g : MeasureTheory.WassersteinIcc 1 (-a) a) (μ : ℝ) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i : Fin n, laplaceKernel b (X i - μ) / mixtureDensity b g (X i)

/-- Definitional unfolding of `gradientFunc`. -/
theorem gradientFunc_def {n : ℕ} {a : ℝ} (b : ℝ) (X : Fin n → ℝ)
    (g : MeasureTheory.WassersteinIcc 1 (-a) a) :
    gradientFunc b X g =
      fun μ ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, laplaceKernel b (X i - μ) / mixtureDensity b g (X i) := by
  rfl

/-- Pointwise evaluation of `gradientFunc`. -/
theorem gradientFunc_apply {n : ℕ} {a : ℝ} (b : ℝ) (X : Fin n → ℝ)
    (g : MeasureTheory.WassersteinIcc 1 (-a) a) (μ : ℝ) :
    gradientFunc b X g μ =
      (n : ℝ)⁻¹ * ∑ i : Fin n, laplaceKernel b (X i - μ) / mixtureDensity b g (X i) := by rfl

/-- Specializing `generalGradientFunc` to `laplaceKernel b` recovers `gradientFunc b`. -/
theorem generalGradientFunc_laplaceKernel {n : ℕ} {a : ℝ} (b : ℝ) (X : Fin n → ℝ)
    (g : MeasureTheory.WassersteinIcc 1 (-a) a) (μ : ℝ) :
    generalGradientFunc (laplaceKernel b) X g μ = gradientFunc b X g μ := by
  simp only [generalGradientFunc_apply, gradientFunc_apply, laplaceKernel_abs,
    radialMixtureDensity_laplaceKernel]

/-- Continuity of `generalGradientFunc φ X g` on `ℝ` when `φ` is continuous on `[0, ∞)`. -/
theorem continuous_generalGradientFunc {n : ℕ} {a₁ a₂ : ℝ} {φ : ℝ → ℝ}
    (hφ_cont : ContinuousOn φ (Set.Ici 0)) (X : Fin n → ℝ)
    (g : MeasureTheory.WassersteinIcc 1 a₁ a₂) : Continuous (generalGradientFunc φ X g) := by
  rw [generalGradientFunc_def]
  exact continuous_const.mul (continuous_finsetSum _ fun i _ ↦
    (hφ_cont.comp_continuous (continuous_abs.comp (continuous_const.sub continuous_id))
      fun _ ↦ abs_nonneg _).div_const _)

/-- Continuity of `gradientFunc b X g` on `ℝ`. -/
theorem continuous_gradientFunc {n : ℕ} {a : ℝ} (b : ℝ) (X : Fin n → ℝ)
    (g : MeasureTheory.WassersteinIcc 1 (-a) a) : Continuous (gradientFunc b X g) := by
  simpa only [show generalGradientFunc (laplaceKernel b) X g = gradientFunc b X g from
    funext (generalGradientFunc_laplaceKernel b X g)] using
    continuous_generalGradientFunc (continuous_laplaceKernel b).continuousOn X g

/-- Smoothness `C^2((0, ∞))` of `laplaceKernel b`. -/
theorem contDiffOn_laplaceKernel (b : ℝ) : ContDiffOn ℝ 2 (laplaceKernel b) (Set.Ioi 0) := by
  by_cases hb : 0 < b
  · exact (by fun_prop : ContDiff ℝ 2 (fun t : ℝ ↦ (2 * b)⁻¹ * Real.exp (-t / b))).contDiffOn.congr
      fun t (ht : 0 < t) ↦ by rw [laplaceKernel_of_pos hb, abs_of_pos ht]
  · exact (contDiffOn_const : ContDiffOn ℝ 2 (fun _ : ℝ ↦ (0 : ℝ)) (Set.Ioi 0)).congr
      fun t _ ↦ laplaceKernel_of_nonpos (not_lt.mp hb) t

/-- First derivative of `laplaceKernel b` on `(0, ∞)` when `b > 0`. -/
theorem deriv_laplaceKernel {b t : ℝ} (hb : 0 < b) (ht : t ∈ Set.Ioi (0 : ℝ)) :
    deriv (laplaceKernel b) t = -(2 * b ^ 2)⁻¹ * Real.exp (-t / b) := by
  have hd : HasDerivAt (fun y : ℝ ↦ (2 * b)⁻¹ * Real.exp (-y / b))
      (-(2 * b ^ 2)⁻¹ * Real.exp (-t / b)) t := by
    convert ((by simpa [div_eq_mul_inv] using (hasDerivAt_id t).fun_neg.div_const b :
      HasDerivAt (fun y : ℝ ↦ -y / b) (-b⁻¹) t).exp).const_mul (2 * b)⁻¹ using 1
    field_simp [hb.ne']
  exact (hd.congr_of_eventuallyEq <| by
    filter_upwards [Ioi_mem_nhds ht] with y (hy : 0 < y)
    rw [laplaceKernel_of_pos hb, abs_of_pos hy]).deriv

/-- Second derivative of `laplaceKernel b` on `(0, ∞)` when `b > 0`. -/
theorem deriv2_laplaceKernel {b t : ℝ} (hb : 0 < b) (ht : t ∈ Set.Ioi (0 : ℝ)) :
    deriv (deriv (laplaceKernel b)) t = (2 * b ^ 3)⁻¹ * Real.exp (-t / b) := by
  have hd : HasDerivAt (fun y : ℝ ↦ -(2 * b ^ 2)⁻¹ * Real.exp (-y / b))
      ((2 * b ^ 3)⁻¹ * Real.exp (-t / b)) t := by
    convert ((by simpa [div_eq_mul_inv] using (hasDerivAt_id t).fun_neg.div_const b :
      HasDerivAt (fun y : ℝ ↦ -y / b) (-b⁻¹) t).exp).const_mul (-(2 * b ^ 2)⁻¹) using 1
    field_simp [hb.ne']
  exact (hd.congr_of_eventuallyEq <| by
    filter_upwards [Ioi_mem_nhds ht] with y hy; exact deriv_laplaceKernel hb hy).deriv

private lemma deriv_laplaceKernel_neg {b t : ℝ} (hb : 0 < b) (ht : t ∈ Set.Ioi (0 : ℝ)) :
    deriv (laplaceKernel b) t < 0 := by
  rw [deriv_laplaceKernel hb ht, neg_mul, neg_lt_zero]; positivity

/-- The expectation of `generalGradientFunc φ X g` under `g` is `1`. -/
theorem integral_generalGradientFunc {n : ℕ} {a₁ a₂ : ℝ} {φ : ℝ → ℝ} (hn : 0 < n)
    (hφ_pos : ∀ t ∈ Set.Ici (0 : ℝ), 0 < φ t) (hφ_c2 : ContDiffOn ℝ 2 φ (Set.Ioi 0))
    (hφ'_neg : ∀ t ∈ Set.Ioi (0 : ℝ), deriv φ t < 0)
    (X : Fin n → ℝ) (g : MeasureTheory.WassersteinIcc 1 a₁ a₂)
    (hint : ∀ i, Integrable (fun θ ↦ φ |X i - θ|) g.toMeasure) :
    ∫ μ, generalGradientFunc φ X g μ ∂g.toMeasure = 1 := by
  simp_rw [generalGradientFunc_apply]
  rw [integral_const_mul, integral_finsetSum _ fun i _ ↦ (hint i).div_const _]
  have hterm : ∀ i : Fin n,
      ∫ μ, φ |X i - μ| / radialMixtureDensity φ g (X i) ∂g.toMeasure = 1 := fun i ↦ by
    rw [integral_div, ← radialMixtureDensity_def,
      div_self (radialMixtureDensity_pos hφ_pos hφ_c2 hφ'_neg g (X i) (hint i)).ne']
  simp_rw [hterm, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one]
  exact inv_mul_cancel₀ (Nat.cast_pos.mpr hn).ne'

/-- The expectation of `gradientFunc b X g` under `g` is `1` when `n > 0` and `b > 0`. -/
theorem integral_gradientFunc {n : ℕ} {a b : ℝ} (hn : 0 < n) (hb : 0 < b) (X : Fin n → ℝ)
    (g : MeasureTheory.WassersteinIcc 1 (-a) a) :
    ∫ μ, gradientFunc b X g μ ∂g.toMeasure = 1 := by
  have hint : ∀ i : Fin n, Integrable (fun θ ↦ laplaceKernel b |X i - θ|) g.toMeasure := fun i ↦
    Integrable.of_bound
      ((continuous_laplaceKernel b).comp
        (continuous_abs.comp (continuous_const.sub continuous_id))).aestronglyMeasurable
      (2 * b)⁻¹ (ae_of_all _ fun θ ↦ by
        rw [Real.norm_of_nonneg (laplaceKernel_nonneg b _)]; exact laplaceKernel_le hb _)
  simpa only [generalGradientFunc_laplaceKernel] using integral_generalGradientFunc hn
    (fun t _ ↦ laplaceKernel_pos hb t) (contDiffOn_laplaceKernel b)
    (fun _ ht ↦ deriv_laplaceKernel_neg hb ht) X g hint

private lemma hasDerivAt_log_combo_gen {n : ℕ} (yStar y : Fin n → ℝ)
    (hyStar : ∀ i, 0 < yStar i) :
    HasDerivAt (fun t : ℝ ↦ ∑ i : Fin n, Real.log ((1 - t) * yStar i + t * y i))
      (∑ i : Fin n, (yStar i)⁻¹ * y i - ∑ i : Fin n, (yStar i)⁻¹ * yStar i) 0 := by
  have ht : ∀ i : Fin n, HasDerivAt (fun t : ℝ ↦ Real.log ((1 - t) * yStar i + t * y i))
      ((yStar i)⁻¹ * y i - (yStar i)⁻¹ * yStar i) 0 := fun i ↦ by
    have h1 : HasDerivAt (fun t : ℝ ↦ (1 - t) * yStar i) (-yStar i) 0 := by
      simpa using ((hasDerivAt_const 0 (1 : ℝ)).fun_sub (hasDerivAt_id 0)).mul_const (yStar i)
    have hl : HasDerivAt (fun t : ℝ ↦ (1 - t) * yStar i + t * y i) (y i - yStar i) 0 := by
      convert h1.fun_add (by simpa using (hasDerivAt_id 0).mul_const (y i)) using 1; ring
    have hval : (1 - (0 : ℝ)) * yStar i + (0 : ℝ) * y i = yStar i := by ring
    convert hl.log (by rw [hval]; exact (hyStar i).ne') using 1
    rw [hval]; field_simp [(hyStar i).ne']
  simpa using HasDerivAt.fun_sum fun i _ ↦ ht i

private lemma deriv_nonpos_of_isMaxOn_unit_gen {f : ℝ → ℝ} {d : ℝ} (hf : HasDerivAt f d 0)
    (hmax : ∀ t ∈ Set.Icc (0 : ℝ) 1, f t ≤ f 0) : d ≤ 0 := by
  have ht0 : Filter.Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1)) Filter.atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
      Filter.Eventually.of_forall fun k ↦ ne_of_gt (by positivity)⟩
  have hten : Filter.Tendsto (fun k : ℕ ↦ (f (1 / ((k : ℝ) + 1)) - f 0) / (1 / ((k : ℝ) + 1)))
      Filter.atTop (𝓝 d) := ((hasDerivAt_iff_tendsto_slope.mp hf).comp ht0).congr fun k ↦ by
    simp [Function.comp_apply, slope_def_field]
  refine le_of_tendsto hten (Filter.Eventually.of_forall fun k ↦ ?_)
  have hk_pos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
  have hk_le : (1 : ℝ) / ((k : ℝ) + 1) ≤ 1 := by
    rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hmax _ ⟨hk_pos.le, hk_le⟩)) hk_pos.le

/-- First-order optimality bound `D_{gHat}(μ) ≤ 1` for every `μ ∈ [a₁, a₂]` at a general
radial-kernel NPMLE. -/
theorem generalGradientFunc_le_one_of_isGeneralNPMLE {n : ℕ} {a₁ a₂ : ℝ} {φ : ℝ → ℝ}
    {X : Fin n → ℝ} {gHat : MeasureTheory.WassersteinIcc 1 a₁ a₂}
    (hn : 0 < n) (hφ_pos : ∀ t ∈ Set.Ici (0 : ℝ), 0 < φ t)
    (hφ_c2 : ContDiffOn ℝ 2 φ (Set.Ioi 0)) (hφ'_neg : ∀ t ∈ Set.Ioi (0 : ℝ), deriv φ t < 0)
    (hnpmle : IsGeneralNPMLE φ X gHat) {μ : ℝ} (hμ : μ ∈ Set.Icc a₁ a₂) :
    generalGradientFunc φ X gHat μ ≤ 1 := by
  let yStar : Fin n → ℝ := fun i ↦ radialMixtureDensity φ gHat (X i)
  let y : Fin n → ℝ := fun i ↦ φ |X i - μ|
  have hker : ∀ i, Integrable (fun θ ↦ φ |X i - θ|) gHat.toMeasure ∧ 0 < yStar i := fun i ↦
    (radialKernel_integrable_and_pos_of_isGeneralNPMLE hφ_pos hφ_c2 hφ'_neg hnpmle i).2 gHat
  have hyStar_pos : ∀ i, 0 < yStar i := fun i ↦ (hker i).2
  have hcomb : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      (∑ i : Fin n, Real.log ((1 - t) * yStar i + t * y i)) ≤
        ∑ i : Fin n, Real.log (yStar i) := by
    intro t ht
    have hdirac_int : ∀ i, Integrable (fun θ ↦ φ |X i - θ|)
        (MeasureTheory.WassersteinIcc.dirac (p := 1) μ hμ).toMeasure := fun i ↦ by
      rw [MeasureTheory.WassersteinIcc.toMeasure_dirac]
      exact integrable_dirac eNorm_lt_top
    have hcc : ∀ i, radialMixtureDensity φ
        (convexComb gHat (MeasureTheory.WassersteinIcc.dirac μ hμ) t ht) (X i) =
        (1 - t) * yStar i + t * y i := fun i ↦ by
      rw [radialMixtureDensity_convexComb _ _ _ _ _ (hker i).1 (hdirac_int i),
        radialMixtureDensity_dirac]
    simpa only [radialLogLik_def, hcc] using
      hnpmle (convexComb gHat (MeasureTheory.WassersteinIcc.dirac μ hμ) t ht)
  have hle0 := deriv_nonpos_of_isMaxOn_unit_gen (hasDerivAt_log_combo_gen yStar y hyStar_pos)
    (by simpa using hcomb)
  have hsum1 : ∑ i : Fin n, (yStar i)⁻¹ * yStar i = (n : ℝ) := by
    have h1 : ∀ i : Fin n, (yStar i)⁻¹ * yStar i = 1 := fun i ↦ inv_mul_cancel₀ (hyStar_pos i).ne'
    simp_rw [h1, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one]
  rw [hsum1, sub_nonpos] at hle0; rw [generalGradientFunc_apply]
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  calc (n : ℝ)⁻¹ * ∑ i : Fin n, φ |X i - μ| / radialMixtureDensity φ gHat (X i)
      = (n : ℝ)⁻¹ * ∑ i : Fin n, (yStar i)⁻¹ * y i := by
        congr 1; exact Finset.sum_congr rfl fun i _ ↦ by simp only [y, yStar, div_eq_inv_mul]
    _ ≤ (n : ℝ)⁻¹ * (n : ℝ) := mul_le_mul_of_nonneg_left hle0 (inv_nonneg.mpr hn_pos.le)
    _ = 1 := inv_mul_cancel₀ hn_pos.ne'

/-- First-order optimality bound `D_{gHat}(μ) ≤ 1` for every `μ ∈ [-a, a]` at a Laplace NPMLE. -/
theorem gradientFunc_le_one_of_isNPMLE {n : ℕ} {a b : ℝ} (hn : 0 < n) (hb : 0 < b)
    {X : Fin n → ℝ} {gHat : MeasureTheory.WassersteinIcc 1 (-a) a}
    (hnpmle : IsNPMLE b X gHat) {μ : ℝ} (hμ : μ ∈ Set.Icc (-a) a) :
    gradientFunc b X gHat μ ≤ 1 := by
  rw [← generalGradientFunc_laplaceKernel]
  exact generalGradientFunc_le_one_of_isGeneralNPMLE hn (fun t _ ↦ laplaceKernel_pos hb t)
    (contDiffOn_laplaceKernel b) (fun _ ht ↦ deriv_laplaceKernel_neg hb ht)
    ((isNPMLE_iff_isGeneralNPMLE b X gHat).mp hnpmle) hμ

/-- Almost-everywhere equality `generalGradientFunc φ X gHat μ = 1` under `gHat`. -/
theorem ae_generalGradientFunc_eq_one_of_isGeneralNPMLE {n : ℕ} {a₁ a₂ : ℝ} {φ : ℝ → ℝ}
    {X : Fin n → ℝ} {gHat : MeasureTheory.WassersteinIcc 1 a₁ a₂}
    (hn : 0 < n) (hφ_pos : ∀ t ∈ Set.Ici (0 : ℝ), 0 < φ t)
    (hφ_c2 : ContDiffOn ℝ 2 φ (Set.Ioi 0)) (hφ'_neg : ∀ t ∈ Set.Ioi (0 : ℝ), deriv φ t < 0)
    (hnpmle : IsGeneralNPMLE φ X gHat) :
    ∀ᵐ μ ∂gHat.toMeasure, generalGradientFunc φ X gHat μ = 1 := by
  let D := generalGradientFunc φ X gHat
  have hker : ∀ i, Integrable (fun θ ↦ φ |X i - θ|) gHat.toMeasure := fun i ↦
    ((radialKernel_integrable_and_pos_of_isGeneralNPMLE hφ_pos hφ_c2 hφ'_neg hnpmle i).2 gHat).1
  have hD_int : Integrable D gHat.toMeasure :=
    (integrable_finsetSum Finset.univ fun i _ ↦ (hker i).div_const _).const_mul _
  have hnn : 0 ≤ᵐ[gHat.toMeasure] fun μ ↦ 1 - D μ := by
    filter_upwards [gHat.ae_mem_Icc] with μ hμ
    exact sub_nonneg.mpr
      (generalGradientFunc_le_one_of_isGeneralNPMLE hn hφ_pos hφ_c2 hφ'_neg hnpmle hμ)
  have hint0 : ∫ μ, (1 - D μ) ∂gHat.toMeasure = 0 := by
    rw [integral_sub (integrable_const _) hD_int, integral_const,
      integral_generalGradientFunc hn hφ_pos hφ_c2 hφ'_neg X gHat hker]
    simp [smul_eq_mul]
  have hae0 := (integral_eq_zero_iff_of_nonneg_ae hnn ((integrable_const _).sub hD_int)).mp hint0
  filter_upwards [hae0] with μ hμ; exact (sub_eq_zero.mp hμ).symm

/-- Almost-everywhere equality `gradientFunc b X gHat μ = 1` under a Laplace NPMLE `gHat`. -/
theorem ae_gradientFunc_eq_one_of_isNPMLE {n : ℕ} {a b : ℝ} (hn : 0 < n) (hb : 0 < b)
    {X : Fin n → ℝ} {gHat : MeasureTheory.WassersteinIcc 1 (-a) a} (hnpmle : IsNPMLE b X gHat) :
    ∀ᵐ μ ∂gHat.toMeasure, gradientFunc b X gHat μ = 1 := by
  simpa only [generalGradientFunc_laplaceKernel] using
    ae_generalGradientFunc_eq_one_of_isGeneralNPMLE hn (fun t _ ↦ laplaceKernel_pos hb t)
      (contDiffOn_laplaceKernel b) (fun _ ht ↦ deriv_laplaceKernel_neg hb ht)
      ((isNPMLE_iff_isGeneralNPMLE b X gHat).mp hnpmle)

/-- Support equality `generalGradientFunc φ X gHat μ = 1` at continuity points
`μ ∈ gHat.toMeasure.support`. -/
theorem generalGradientFunc_eq_one_of_mem_support {n : ℕ} {a₁ a₂ : ℝ} {φ : ℝ → ℝ}
    {X : Fin n → ℝ} {gHat : MeasureTheory.WassersteinIcc 1 a₁ a₂}
    (hn : 0 < n) (hφ_pos : ∀ t ∈ Set.Ici (0 : ℝ), 0 < φ t)
    (hφ_c2 : ContDiffOn ℝ 2 φ (Set.Ioi 0)) (hφ'_neg : ∀ t ∈ Set.Ioi (0 : ℝ), deriv φ t < 0)
    (hnpmle : IsGeneralNPMLE φ X gHat) {μ : ℝ} (hμ : μ ∈ gHat.toMeasure.support)
    (hcont : ContinuousAt (generalGradientFunc φ X gHat) μ) :
    generalGradientFunc φ X gHat μ = 1 := by
  have hle := generalGradientFunc_le_one_of_isGeneralNPMLE hn hφ_pos hφ_c2 hφ'_neg hnpmle
    (support_subset_Icc gHat hμ)
  by_contra hne
  have hlt : generalGradientFunc φ X gHat μ < 1 := lt_of_le_of_ne hle hne
  have hnhds : {y : ℝ | generalGradientFunc φ X gHat y < 1} ∈ 𝓝 μ :=
    hcont.eventually (gt_mem_nhds hlt)
  obtain ⟨U, hU_sub, hU_open, hμU⟩ := mem_nhds_iff.mp hnhds
  have hU_pos : 0 < gHat.toMeasure U :=
    (Measure.mem_support_iff_forall μ).mp hμ U (hU_open.mem_nhds hμU)
  have hU_zero : gHat.toMeasure {y : ℝ | generalGradientFunc φ X gHat y < 1} = 0 :=
    measure_mono_null (fun y (hy : generalGradientFunc φ X gHat y < 1) ↦ hy.ne)
      (ae_iff.mp (ae_generalGradientFunc_eq_one_of_isGeneralNPMLE hn hφ_pos hφ_c2 hφ'_neg hnpmle))
  exact (hU_pos.trans_le (measure_mono hU_sub)).ne' hU_zero

/-- Support equality `gradientFunc b X gHat μ = 1` for `μ ∈ gHat.toMeasure.support`. -/
theorem gradientFunc_eq_one_of_mem_support {n : ℕ} {a b : ℝ} (hn : 0 < n) (hb : 0 < b)
    {X : Fin n → ℝ} {gHat : MeasureTheory.WassersteinIcc 1 (-a) a}
    (hnpmle : IsNPMLE b X gHat) {μ : ℝ} (hμ : μ ∈ gHat.toMeasure.support) :
    gradientFunc b X gHat μ = 1 := by
  have hcont : ContinuousAt (generalGradientFunc (laplaceKernel b) X gHat) μ := by
    rw [show generalGradientFunc (laplaceKernel b) X gHat = gradientFunc b X gHat from
      funext (generalGradientFunc_laplaceKernel b X gHat)]
    exact (continuous_gradientFunc b X gHat).continuousAt
  rw [← generalGradientFunc_laplaceKernel]
  exact generalGradientFunc_eq_one_of_mem_support hn (fun t _ ↦ laplaceKernel_pos hb t)
    (contDiffOn_laplaceKernel b) (fun _ ht ↦ deriv_laplaceKernel_neg hb ht)
    ((isNPMLE_iff_isGeneralNPMLE b X gHat).mp hnpmle) hμ hcont

/-- Support characterization for general radial-kernel NPMLEs away from sample points:
`gHat.toMeasure.support \ Set.range (projIcc a₁ a₂ ∘ X) ⊆ argmax_{μ ∈ [a₁, a₂]} D_{gHat}(μ)`. -/
theorem support_subset_argmax_generalGradientFunc {n : ℕ} {a₁ a₂ : ℝ} {φ : ℝ → ℝ}
    {X : Fin n → ℝ} {gHat : MeasureTheory.WassersteinIcc 1 a₁ a₂}
    (hn : 0 < n) (hφ_pos : ∀ t ∈ Set.Ici (0 : ℝ), 0 < φ t)
    (hφ_c2 : ContDiffOn ℝ 2 φ (Set.Ioi 0)) (hφ'_neg : ∀ t ∈ Set.Ioi (0 : ℝ), deriv φ t < 0)
    (hnpmle : IsGeneralNPMLE φ X gHat) :
    gHat.toMeasure.support \ Set.range (fun i : Fin n ↦ projIcc a₁ a₂ (X i)) ⊆
      {μ ∈ Set.Icc a₁ a₂ | IsMaxOn (generalGradientFunc φ X gHat) (Set.Icc a₁ a₂) μ} := by
  rintro μ ⟨hμ, hnot⟩
  have hμ_mem := support_subset_Icc gHat hμ
  have hX_ne : ∀ i, X i ≠ μ := fun i hi ↦ hnot ⟨i, by dsimp; rw [hi, projIcc_eq_self hμ_mem]⟩
  have hcont : ContinuousAt (generalGradientFunc φ X gHat) μ := by
    rw [generalGradientFunc_def]
    refine (continuousAt_const.mul (tendsto_finsetSum Finset.univ fun i _ ↦ ?_))
    have hcomp : ContinuousAt (fun y : ℝ ↦ |X i - y|) μ :=
      (continuous_abs.comp (continuous_const.sub continuous_id)).continuousAt
    have hφ_at : ContinuousAt φ |X i - μ| :=
      hφ_c2.continuousOn.continuousAt
        (isOpen_Ioi.mem_nhds (abs_pos.mpr (sub_ne_zero.mpr (hX_ne i))))
    exact (hφ_at.comp_of_eq hcomp rfl).div_const _
  exact ⟨hμ_mem, fun _ hy ↦
    (generalGradientFunc_eq_one_of_mem_support hn hφ_pos hφ_c2 hφ'_neg hnpmle hμ hcont).symm ▸
      generalGradientFunc_le_one_of_isGeneralNPMLE hn hφ_pos hφ_c2 hφ'_neg hnpmle hy⟩

/-- Support characterization (Lemma 3.1) for the Laplace NPMLE:
`gHat.toMeasure.support ⊆ argmax_{μ ∈ [-a, a]} D_{gHat}(μ)`. -/
theorem support_subset_argmax_gradientFunc {n : ℕ} {a b : ℝ} (hn : 0 < n) (hb : 0 < b)
    {X : Fin n → ℝ} {gHat : MeasureTheory.WassersteinIcc 1 (-a) a} (hnpmle : IsNPMLE b X gHat) :
    gHat.toMeasure.support ⊆
      {μ ∈ Set.Icc (-a) a | IsMaxOn (gradientFunc b X gHat) (Set.Icc (-a) a) μ} :=
  fun _ hμ ↦ ⟨support_subset_Icc gHat hμ, fun _ hy ↦
    (gradientFunc_eq_one_of_mem_support hn hb hnpmle hμ).symm ▸
      gradientFunc_le_one_of_isNPMLE hn hb hnpmle hy⟩

end SupportCharacterization

/-! ### 3. Support reduction for convex radial kernels and Laplace NPMLE -/

section SupportReduction

private lemma contDiffOn_two_hasDerivAt {φ : ℝ → ℝ} (hφ_c2 : ContDiffOn ℝ 2 φ (Set.Ioi 0)) :
    (∀ t ∈ Set.Ioi (0 : ℝ), HasDerivAt φ (deriv φ t) t) ∧
      (∀ t ∈ Set.Ioi (0 : ℝ), HasDerivAt (deriv φ) (deriv (deriv φ) t) t) := by
  have h1 := hφ_c2.differentiableOn (by simp)
  have h2 := (hφ_c2.deriv_of_isOpen isOpen_Ioi
    (by decide : (1 : WithTop ℕ∞) + 1 ≤ 2)).differentiableOn (by simp)
  exact ⟨fun t ht ↦ ((h1 t ht).differentiableAt (isOpen_Ioi.mem_nhds ht)).hasDerivAt,
    fun t ht ↦ ((h2 t ht).differentiableAt (isOpen_Ioi.mem_nhds ht)).hasDerivAt⟩

private lemma hasDerivAt_comp_abs_sub_of_lt {g g' : ℝ → ℝ} {X₀ x : ℝ}
    (hg : ∀ t ∈ Set.Ioi (0 : ℝ), HasDerivAt g (g' t) t) (hXx : X₀ < x) :
    HasDerivAt (fun y ↦ g |X₀ - y|) (g' |X₀ - x|) x := by
  have hlin : HasDerivAt (fun y : ℝ ↦ y - X₀) 1 x := by simpa using (hasDerivAt_id x).sub_const X₀
  have hd : HasDerivAt (fun y ↦ g (y - X₀)) (g' |X₀ - x|) x := by
    rw [abs_sub_comm, abs_of_pos (sub_pos.mpr hXx)]
    simpa only [Function.comp_def, mul_one] using (hg (x - X₀) (sub_pos.mpr hXx)).comp x hlin
  exact hd.congr_of_eventuallyEq <| by
    filter_upwards [Ioi_mem_nhds hXx] with y (hy : X₀ < y)
    rw [abs_sub_comm, abs_of_pos (sub_pos.mpr hy)]

private lemma hasDerivAt_comp_abs_sub_of_gt {g g' : ℝ → ℝ} {X₀ x : ℝ}
    (hg : ∀ t ∈ Set.Ioi (0 : ℝ), HasDerivAt g (g' t) t) (hxX : x < X₀) :
    HasDerivAt (fun y ↦ g |X₀ - y|) (-g' |X₀ - x|) x := by
  have hlin : HasDerivAt (fun y ↦ X₀ - y) (-1) x := by
    simpa using (hasDerivAt_const x X₀).fun_sub (hasDerivAt_id x)
  have hd : HasDerivAt (fun y ↦ g (X₀ - y)) (-g' |X₀ - x|) x := by
    rw [abs_of_pos (sub_pos.mpr hxX)]
    simpa only [Function.comp_def, mul_neg, mul_one] using
      (hg (X₀ - x) (sub_pos.mpr hxX)).comp x hlin
  exact hd.congr_of_eventuallyEq <| by
    filter_upwards [Iio_mem_nhds hxX] with y (hy : y < X₀)
    rw [abs_of_pos (sub_pos.mpr hy)]

private lemma hasDerivAt_signed_comp_abs_sub {g g' : ℝ → ℝ} {X₀ μ δ x : ℝ}
    (hg : ∀ t ∈ Set.Ioi (0 : ℝ), HasDerivAt g (g' t) t) (hne : X₀ ≠ μ)
    (hδ : δ ≤ |X₀ - μ|) (hx : x ∈ Set.Ioo (μ - δ) (μ + δ)) :
    HasDerivAt (fun y ↦ g |X₀ - y|) ((if μ < X₀ then (-1 : ℝ) else 1) * g' |X₀ - x|) x ∧
      HasDerivAt (fun y ↦ (if μ < X₀ then (-1 : ℝ) else 1) * g |X₀ - y|) (g' |X₀ - x|) x := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hXx : X₀ < x := by
      rw [abs_of_neg (sub_neg.mpr hlt), neg_sub] at hδ; linarith [hx.1]
    have hd := hasDerivAt_comp_abs_sub_of_lt hg hXx
    rw [ite_eq_right (fun h ↦ absurd h hlt.not_gt), one_mul]
    exact ⟨hd, by simpa using hd.const_mul 1⟩
  · have hxX : x < X₀ := by rw [abs_of_pos (sub_pos.mpr hgt)] at hδ; linarith [hx.2]
    have hd := hasDerivAt_comp_abs_sub_of_gt hg hxX
    rw [ite_eq_left hgt]; exact ⟨by simpa using hd, by simpa using hd.const_mul (-1)⟩

/-- Support reduction for strictly decreasing, strictly convex radial kernels
(Corollary 3.3): every NPMLE `gHat` over `[a₁, a₂]` has support contained
in `{Π_{[a₁, a₂]}(X_1), ..., Π_{[a₁, a₂]}(X_n)}`. -/
theorem support_subset_proj_of_isGeneralNPMLE {n : ℕ} {a₁ a₂ : ℝ} {φ : ℝ → ℝ}
    {X : Fin n → ℝ} {gHat : MeasureTheory.WassersteinIcc 1 a₁ a₂}
    (hn : 0 < n) (hφ_pos : ∀ t ∈ Set.Ici (0 : ℝ), 0 < φ t)
    (hφ_c2 : ContDiffOn ℝ 2 φ (Set.Ioi 0))
    (hφ'_neg : ∀ t ∈ Set.Ioi (0 : ℝ), deriv φ t < 0)
    (hφ''_pos : ∀ t ∈ Set.Ioi (0 : ℝ), 0 < deriv (deriv φ) t)
    (hnpmle : IsGeneralNPMLE φ X gHat) :
    gHat.toMeasure.support ⊆ Set.range (fun i : Fin n ↦ projIcc a₁ a₂ (X i)) := by
  obtain ⟨hφ_d1, hφ_d2⟩ := contDiffOn_two_hasDerivAt hφ_c2
  let D := generalGradientFunc φ X gHat
  let c : Fin n → ℝ := fun i ↦ (n : ℝ)⁻¹ / radialMixtureDensity φ gHat (X i)
  have hc_pos : ∀ i, 0 < c i := fun i ↦ div_pos (inv_pos.mpr (Nat.cast_pos.mpr hn))
    ((radialKernel_integrable_and_pos_of_isGeneralNPMLE hφ_pos hφ_c2 hφ'_neg hnpmle i).2 gHat).2
  have hD_eq : D = fun x ↦ ∑ i : Fin n, c i * φ |X i - x| := funext fun x ↦ by
    simp only [D, generalGradientFunc_apply, c, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hD_contOn_of_ne : ∀ S : Set ℝ, (∀ x ∈ S, ∀ i : Fin n, X i ≠ x) → ContinuousOn D S :=
    fun S hne ↦ by
      rw [hD_eq]
      exact continuousOn_finsetSum Finset.univ fun i _ ↦ continuousOn_const.mul <|
        (hφ_c2.continuousOn.comp
          (continuous_abs.comp (continuous_const.sub continuous_id)).continuousOn
          fun x hx ↦ Set.mem_Ioi.mpr (abs_pos.mpr (sub_ne_zero.mpr (hne x hx i))))
  let i₀ : Fin n := ⟨0, hn⟩; intro μ hμ
  have hμ_mem := support_subset_Icc gHat hμ
  by_contra hnot
  have hmax := (support_subset_argmax_generalGradientFunc hn hφ_pos hφ_c2 hφ'_neg hnpmle
    ⟨hμ, hnot⟩).2
  have hne_proj : ∀ i, projIcc a₁ a₂ (X i) ≠ μ := fun i hi ↦ hnot ⟨i, hi⟩
  rcases eq_or_lt_of_le hμ_mem.1 with hμ_eq_left | hlt_left
  · have hX_gt : ∀ i, a₁ < X i := fun i ↦ by
      by_contra! hle; exact hne_proj i ((projIcc_eq_left gHat.le hle).trans hμ_eq_left)
    have ha_lt : a₁ < a₂ := lt_of_lt_of_le (lt_of_le_of_ne (projIcc_mem_Icc gHat.le (X i₀)).1
      (fun heq ↦ hne_proj i₀ (heq.symm.trans hμ_eq_left))) (projIcc_mem_Icc gHat.le (X i₀)).2
    let b_hi := min a₂ (Finset.univ.inf' ⟨i₀, Finset.mem_univ _⟩ X)
    have hb_hi_gt : a₁ < b_hi := lt_min ha_lt ((Finset.lt_inf'_iff _).mpr fun i _ ↦ hX_gt i)
    have hb_hi_le : ∀ i, b_hi ≤ X i := fun i ↦
      (min_le_right _ _).trans (Finset.inf'_le X (Finset.mem_univ i))
    have hD_cont_left : ContinuousOn D (Set.Icc a₁ ((a₁ + b_hi) / 2)) :=
      hD_contOn_of_ne _ fun x hx i ↦ by linarith [hx.2, hb_hi_le i]
    have hDx₁ : D a₁ < D ((a₁ + b_hi) / 2) :=
      (strictMonoOn_of_deriv_pos (convex_Icc a₁ ((a₁ + b_hi) / 2)) hD_cont_left
        fun x hx ↦ by
          rw [interior_Icc] at hx
          have hxX : ∀ i, x < X i := fun i ↦ hx.2.trans (by linarith [hb_hi_le i])
          have hd : HasDerivAt D (∑ i : Fin n, c i * (-deriv φ |X i - x|)) x := by
            simpa only [hD_eq] using
              HasDerivAt.fun_sum fun i _ ↦ (hasDerivAt_comp_abs_sub_of_gt hφ_d1 (hxX i)).const_mul _
          rw [hd.deriv]
          exact Finset.sum_pos (fun i _ ↦ mul_pos (hc_pos i) (neg_pos.mpr
            (hφ'_neg |X i - x| (abs_pos.mpr (sub_ne_zero.mpr (hxX i).ne')))))
            ⟨i₀, Finset.mem_univ _⟩) ⟨le_rfl, by linarith⟩ ⟨by linarith, le_rfl⟩ (by linarith)
    have hle₁ : D ((a₁ + b_hi) / 2) ≤ D μ :=
      hmax ⟨by linarith, by linarith [min_le_left a₂ (Finset.univ.inf' ⟨i₀, Finset.mem_univ _⟩ X)]⟩
    rw [← hμ_eq_left] at hle₁; exact hDx₁.not_ge hle₁
  · rcases eq_or_lt_of_le hμ_mem.2 with hμ_eq_right | hlt_right
    · have hX_lt : ∀ i, X i < a₂ := fun i ↦ by
        by_contra! hge; exact hne_proj i ((projIcc_eq_right gHat.le hge).trans hμ_eq_right.symm)
      let a_lo := max a₁ (Finset.univ.sup' ⟨i₀, Finset.mem_univ _⟩ X)
      have ha_lo_lt : a_lo < a₂ :=
        max_lt (hμ_eq_right ▸ hlt_left) ((Finset.sup'_lt_iff _).mpr fun i _ ↦ hX_lt i)
      have hX_le : ∀ i, X i ≤ a_lo := fun i ↦
        (Finset.le_sup' X (Finset.mem_univ i)).trans (le_max_right _ _)
      have hD_cont_right : ContinuousOn D (Set.Icc ((a_lo + a₂) / 2) a₂) :=
        hD_contOn_of_ne _ fun x hx i ↦ by linarith [hx.1, hX_le i]
      have hDx₀ : D a₂ < D ((a_lo + a₂) / 2) :=
        (strictAntiOn_of_deriv_neg (convex_Icc ((a_lo + a₂) / 2) a₂) hD_cont_right
          fun x hx ↦ by
            rw [interior_Icc] at hx
            have hXx : ∀ i, X i < x := fun i ↦ (hX_le i).trans_lt (by linarith [hx.1])
            have hd : HasDerivAt D (∑ i : Fin n, c i * deriv φ |X i - x|) x := by
              simpa only [hD_eq] using HasDerivAt.fun_sum fun i _ ↦
                (hasDerivAt_comp_abs_sub_of_lt hφ_d1 (hXx i)).const_mul _
            rw [hd.deriv]
            exact Finset.sum_neg (fun i _ ↦ mul_neg_of_pos_of_neg (hc_pos i)
              (hφ'_neg |X i - x| (abs_pos.mpr (sub_ne_zero.mpr (hXx i).ne))))
              ⟨i₀, Finset.mem_univ _⟩) ⟨le_rfl, by linarith⟩ ⟨by linarith, le_rfl⟩ (by linarith)
      have hle₀ : D ((a_lo + a₂) / 2) ≤ D μ := hmax
        ⟨by linarith [le_max_left a₁ (Finset.univ.sup' ⟨i₀, Finset.mem_univ _⟩ X)], by linarith⟩
      rw [hμ_eq_right] at hle₀; exact hDx₀.not_ge hle₀
    · have hX_ne : ∀ i, X i ≠ μ := fun i hi ↦ hne_proj i (by rw [hi, projIcc_eq_self hμ_mem])
      let δ := min (min (μ - a₁) (a₂ - μ))
        (Finset.univ.inf' ⟨i₀, Finset.mem_univ _⟩ fun i ↦ |X i - μ|)
      have hδ_pos : 0 < δ := lt_min (lt_min (sub_pos.mpr hlt_left) (sub_pos.mpr hlt_right))
        ((Finset.lt_inf'_iff _).mpr fun i _ ↦ abs_pos.mpr (sub_ne_zero.mpr (hX_ne i)))
      have hδ1 : δ ≤ μ - a₁ := (min_le_left _ _).trans (min_le_left _ _)
      have hδ2 : δ ≤ a₂ - μ := (min_le_left _ _).trans (min_le_right _ _)
      have hδ_dist : ∀ i, δ ≤ |X i - μ| := fun i ↦
        (min_le_right _ _).trans (Finset.inf'_le _ (Finset.mem_univ i))
      let I := Set.Ioo (μ - δ) (μ + δ)
      let D' : ℝ → ℝ := fun x ↦
        ∑ i : Fin n, c i * ((if μ < X i then (-1 : ℝ) else 1) * deriv φ |X i - x|)
      have hD_cont_I : ContinuousOn D I := hD_contOn_of_ne I fun x hx i heq ↦ by
        have hlt : |X i - μ| < δ := by
          rw [heq]; exact abs_sub_lt_iff.mpr ⟨by linarith [hx.2], by linarith [hx.1]⟩
        exact hlt.not_ge (hδ_dist i)
      have hD''_pos : ∀ x ∈ interior I, 0 < (deriv^[2] D) x := fun x hx ↦ by
        rw [isOpen_Ioo.interior_eq] at hx
        have hev : deriv D =ᶠ[𝓝 x] D' := by
          filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
          have hd : HasDerivAt D (D' y) y := by
            simpa only [hD_eq] using HasDerivAt.fun_sum fun i _ ↦
              (hasDerivAt_signed_comp_abs_sub hφ_d1 (hX_ne i) (hδ_dist i) hy).1.const_mul (c i)
          exact hd.deriv
        have hd2 : HasDerivAt D' (∑ i : Fin n, c i * deriv (deriv φ) |X i - x|) x :=
          HasDerivAt.fun_sum fun i _ ↦
            (hasDerivAt_signed_comp_abs_sub hφ_d2 (hX_ne i) (hδ_dist i) hx).2.const_mul (c i)
        change 0 < deriv (deriv D) x
        rw [hev.deriv_eq, hd2.deriv]
        exact Finset.sum_pos (fun i _ ↦ mul_pos (hc_pos i) (hφ''_pos |X i - x|
          (abs_pos.mpr (sub_ne_zero.mpr fun heq ↦ (show |X i - μ| < δ by
            rw [heq]; exact abs_sub_lt_iff.mpr ⟨by linarith [hx.2], by linarith [hx.1]⟩).not_ge
              (hδ_dist i))))) ⟨i₀, Finset.mem_univ _⟩
      have hconv := strictConvexOn_of_deriv2_pos (convex_Ioo (μ - δ) (μ + δ)) hD_cont_I hD''_pos
      have hx₁ : μ - δ / 2 ∈ I := ⟨by linarith, by linarith⟩
      have hx₂ : μ + δ / 2 ∈ I := ⟨by linarith, by linarith⟩
      have hlt_mid := hconv.2 hx₁ hx₂ (by linarith)
        (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
      rw [show (1 / 2 : ℝ) • (μ - δ / 2) + (1 / 2 : ℝ) • (μ + δ / 2) = μ by
        simp only [smul_eq_mul]; ring, smul_eq_mul, smul_eq_mul] at hlt_mid
      have h1 : D (μ - δ / 2) ≤ D μ := hmax ⟨by linarith [hx₁.1], by linarith [hx₁.2]⟩
      have h2 : D (μ + δ / 2) ≤ D μ := hmax ⟨by linarith [hx₂.1], by linarith [hx₂.2]⟩
      linarith

/-- Support reduction (Theorem 3.2): every Laplace NPMLE `gHat` over `[-a, a]`
has support contained in `{Π_{[-a, a]}(X_1), ..., Π_{[-a, a]}(X_n)}`. -/
theorem support_subset_proj_of_isNPMLE {n : ℕ} {a b : ℝ} (hn : 0 < n) (hb : 0 < b)
    {X : Fin n → ℝ} {gHat : MeasureTheory.WassersteinIcc 1 (-a) a} (hnpmle : IsNPMLE b X gHat) :
    gHat.toMeasure.support ⊆ Set.range (fun i : Fin n ↦ projIcc (-a) a (X i)) := by
  refine support_subset_proj_of_isGeneralNPMLE hn (fun t _ ↦ laplaceKernel_pos hb t)
    (contDiffOn_laplaceKernel b) ?_ ?_ ((isNPMLE_iff_isGeneralNPMLE b X gHat).mp hnpmle)
  · intro t ht; rw [deriv_laplaceKernel hb ht, neg_mul, neg_lt_zero]; positivity
  · intro t ht; rw [deriv2_laplaceKernel hb ht]; positivity

/-- Almost-everywhere membership of the latent variable in the projected observation set under any
Laplace NPMLE. -/
theorem ae_mem_range_proj_of_isNPMLE {n : ℕ} {a b : ℝ} (hn : 0 < n) (hb : 0 < b)
    {X : Fin n → ℝ} {gHat : MeasureTheory.WassersteinIcc 1 (-a) a} (hnpmle : IsNPMLE b X gHat) :
    ∀ᵐ θ ∂gHat.toMeasure, θ ∈ Set.range (fun i : Fin n ↦ projIcc (-a) a (X i)) := by
  filter_upwards [Measure.support_mem_ae (μ := gHat.toMeasure)] with θ hθ
  exact support_subset_proj_of_isNPMLE hn hb hnpmle hθ

/-- Existence of a Laplace NPMLE supported inside the projected observation set when `0 < n`,
`0 ≤ a`, and `0 < b`. -/
theorem exists_isNPMLE_supportedOn_proj {n : ℕ} {a b : ℝ} (hn : 0 < n) (ha : 0 ≤ a) (hb : 0 < b)
    (X : Fin n → ℝ) :
    ∃ gHat : MeasureTheory.WassersteinIcc 1 (-a) a, IsNPMLE b X gHat ∧
      gHat.toMeasure.support ⊆ Set.range (fun i : Fin n ↦ projIcc (-a) a (X i)) := by
  obtain ⟨gHat, hnpmle⟩ := exists_isNPMLE ha hb X
  exact ⟨gHat, hnpmle, support_subset_proj_of_isNPMLE hn hb hnpmle⟩

/-- Any Laplace NPMLE equals a finite mixture supported on the distinct projected observations
`s := Finset.univ.image (fun i : Fin n ↦ projIcc (-a) a (X i))`. -/
theorem eq_finsetMixture_proj_of_isNPMLE {n : ℕ} {a b : ℝ} (hn : 0 < n) (hb : 0 < b)
    {X : Fin n → ℝ} {gHat : MeasureTheory.WassersteinIcc 1 (-a) a} (hnpmle : IsNPMLE b X gHat) :
    let s : Finset ℝ := Finset.univ.image (fun i : Fin n ↦ projIcc (-a) a (X i))
    ∃ (θ : Fin s.card → Set.Icc (-a) a) (w : Fin s.card → ℝ)
      (hw0 : ∀ j, 0 ≤ w j) (hw1 : ∑ j, w j = 1),
      (∀ j, (θ j : ℝ) ∈ s) ∧ gHat = finsetMixture θ w hw0 hw1 := by
  intro s
  have hae : ∀ᵐ θ ∂gHat.toMeasure, θ ∈ s := by
    filter_upwards [ae_mem_range_proj_of_isNPMLE hn hb hnpmle] with θ ⟨i, hi⟩
    exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, hi⟩
  obtain ⟨w0, hw0_sum, hμ_eq⟩ := TauCeti.exists_eq_sum_smul_dirac_of_ae_mem_finset hae
  let e : Fin s.card ≃ s := s.equivFin.symm
  have hs_mem : ∀ j : Fin s.card, (e j : ℝ) ∈ Set.Icc (-a) a := fun j ↦ by
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (e j).2
    rw [← hi]; exact projIcc_mem_Icc (by linarith [gHat.le]) (X i)
  let θ : Fin s.card → Set.Icc (-a) a := fun j ↦ ⟨(e j : ℝ), hs_mem j⟩
  let w : Fin s.card → ℝ := fun j ↦ (w0 (e j) : ℝ)
  have hw0 : ∀ j, 0 ≤ w j := fun j ↦ (w0 (e j)).2
  have hw1 : ∑ j, w j = 1 := by
    calc ∑ j : Fin s.card, (w0 (e j) : ℝ) = ∑ x : s, (w0 x : ℝ) :=
          Fintype.sum_equiv e _ _ fun _ ↦ rfl
      _ = ((∑ x : s, w0 x : ℝ≥0) : ℝ) := by push_cast; rfl
      _ = 1 := by rw [hw0_sum, NNReal.coe_one]
  refine ⟨θ, w, hw0, hw1, fun j ↦ (e j).2, MeasureTheory.WassersteinIcc.toMeasure_injective ?_⟩
  rw [toMeasure_finsetMixture, hμ_eq]
  change ∑ x : s, (w0 x : ℝ≥0∞) • Measure.dirac (x : ℝ) =
    ∑ j : Fin s.card, ENNReal.ofReal (w0 (e j) : ℝ) • Measure.dirac (e j : ℝ)
  refine (Fintype.sum_equiv e _ _ fun j ↦ ?_).symm; rw [ENNReal.ofReal_coe_nnreal]

end SupportReduction

/-! ### 4. Radial kernel witnesses (Remark) -/

section KernelWitnesses

/-- Pareto radial kernel `φ(t) = C * (1 + t) ^ (-p)`. -/
def paretoKernel (C p t : ℝ) : ℝ := C * (1 + t) ^ (-p)

/-- Definitional unfolding of `paretoKernel`. -/
theorem paretoKernel_def (C p t : ℝ) : paretoKernel C p t = C * (1 + t) ^ (-p) := by rfl

/-- Strict positivity of `paretoKernel C p` on `[0, ∞)` when `C > 0`. -/
theorem paretoKernel_pos {C p t : ℝ} (hC : 0 < C) (ht : t ∈ Set.Ici (0 : ℝ)) :
    0 < paretoKernel C p t :=
  mul_pos hC (Real.rpow_pos_of_pos (by linarith [Set.mem_Ici.mp ht]) (-p))

/-- Continuity of `paretoKernel C p` on `[0, ∞)`. -/
theorem continuousOn_paretoKernel (C p : ℝ) : ContinuousOn (paretoKernel C p) (Set.Ici 0) := by
  rw [show paretoKernel C p = fun t : ℝ ↦ C * (1 + t) ^ (-p) from funext (paretoKernel_def C p)]
  exact continuousOn_const.fun_mul ((continuousOn_const.fun_add continuousOn_id).rpow_const
    fun t ht ↦ Or.inl (by linarith [Set.mem_Ici.mp ht] : 1 + t ≠ 0))

/-- Smoothness `C^2((0, ∞))` of `paretoKernel C p`. -/
theorem contDiffOn_paretoKernel (C p : ℝ) : ContDiffOn ℝ 2 (paretoKernel C p) (Set.Ioi 0) := by
  rw [show paretoKernel C p = fun t : ℝ ↦ C * (1 + t) ^ (-p) from funext (paretoKernel_def C p)]
  exact contDiffOn_const.mul ((contDiffOn_const.add contDiffOn_id).rpow_const_of_ne
    fun t ht ↦ by dsimp; linarith [Set.mem_Ioi.mp ht])

/-- First derivative of `paretoKernel C p` on `(0, ∞)`. -/
theorem deriv_paretoKernel {C p t : ℝ} (ht : t ∈ Set.Ioi (0 : ℝ)) :
    deriv (paretoKernel C p) t = -C * p * (1 + t) ^ (-p - 1) := by
  have hlin : HasDerivAt (fun y : ℝ ↦ 1 + y) 1 t := by
    simpa using (hasDerivAt_const t (1 : ℝ)).fun_add (hasDerivAt_id t)
  have hpow := hlin.rpow_const (p := -p) (Or.inl (by linarith [Set.mem_Ioi.mp ht] : 1 + t ≠ 0))
  have hd : HasDerivAt (fun y : ℝ ↦ C * (1 + y) ^ (-p)) (-C * p * (1 + t) ^ (-p - 1)) t := by
    convert hpow.const_mul C using 1; ring
  rw [show paretoKernel C p = fun y : ℝ ↦ C * (1 + y) ^ (-p) from funext (paretoKernel_def C p)]
  exact hd.deriv

/-- Strict negativity of `deriv (paretoKernel C p)` on `(0, ∞)` for `C > 0`, `p > 0`. -/
theorem deriv_paretoKernel_neg {C p t : ℝ} (hC : 0 < C) (hp : 0 < p) (ht : t ∈ Set.Ioi (0 : ℝ)) :
    deriv (paretoKernel C p) t < 0 := by
  rw [deriv_paretoKernel ht]
  have hr : 0 < (1 + t) ^ (-p - 1) := Real.rpow_pos_of_pos (by linarith [Set.mem_Ioi.mp ht]) _
  nlinarith [mul_pos hC hp]

/-- Second derivative of `paretoKernel C p` on `(0, ∞)`. -/
theorem deriv2_paretoKernel {C p t : ℝ} (ht : t ∈ Set.Ioi (0 : ℝ)) :
    deriv (deriv (paretoKernel C p)) t = C * p * (p + 1) * (1 + t) ^ (-p - 2) := by
  have hlin : HasDerivAt (fun y : ℝ ↦ 1 + y) 1 t := by
    simpa using (hasDerivAt_const t (1 : ℝ)).fun_add (hasDerivAt_id t)
  have hpow := hlin.rpow_const (p := -p - 1) (Or.inl (by linarith [Set.mem_Ioi.mp ht] : 1 + t ≠ 0))
  have hd : HasDerivAt (fun y : ℝ ↦ -C * p * (1 + y) ^ (-p - 1))
      (C * p * (p + 1) * (1 + t) ^ (-p - 2)) t := by
    convert hpow.const_mul (-C * p) using 1; rw [show -p - 1 - 1 = -p - 2 by ring]; ring
  exact (hd.congr_of_eventuallyEq <| by
    filter_upwards [Ioi_mem_nhds ht] with y hy; exact deriv_paretoKernel hy).deriv

/-- Strict positivity of `deriv (deriv (paretoKernel C p))` on `(0, ∞)` for `C > 0`, `p > 0`. -/
theorem deriv2_paretoKernel_pos {C p t : ℝ} (hC : 0 < C) (hp : 0 < p) (ht : t ∈ Set.Ioi (0 : ℝ)) :
    0 < deriv (deriv (paretoKernel C p)) t := by
  rw [deriv2_paretoKernel ht]
  have hr : 0 < (1 + t) ^ (-p - 2) := Real.rpow_pos_of_pos (by linarith [Set.mem_Ioi.mp ht]) _
  positivity

/-- Support reduction for the Pareto radial kernel `C * (1 + |z|) ^ (-p)` (`C > 0`, `p > 1`). -/
theorem support_subset_proj_of_isGeneralNPMLE_pareto {n : ℕ} {a₁ a₂ C p : ℝ} (hn : 0 < n)
    (hC : 0 < C) (hp : 1 < p) {X : Fin n → ℝ} {gHat : MeasureTheory.WassersteinIcc 1 a₁ a₂}
    (hnpmle : IsGeneralNPMLE (paretoKernel C p) X gHat) :
    gHat.toMeasure.support ⊆ Set.range (fun i : Fin n ↦ projIcc a₁ a₂ (X i)) :=
  support_subset_proj_of_isGeneralNPMLE hn (fun _ ht ↦ paretoKernel_pos hC ht)
    (contDiffOn_paretoKernel C p)
    (fun _ ht ↦ deriv_paretoKernel_neg hC (zero_lt_one.trans hp) ht)
    (fun _ ht ↦ deriv2_paretoKernel_pos hC (zero_lt_one.trans hp) ht) hnpmle

/-- Stretched-exponential radial kernel `φ(t) = C * Real.exp (-(t ^ p))`. -/
def stretchedExpKernel (C p t : ℝ) : ℝ := C * Real.exp (-(t ^ p))

/-- Definitional unfolding of `stretchedExpKernel`. -/
theorem stretchedExpKernel_def (C p t : ℝ) :
    stretchedExpKernel C p t = C * Real.exp (-(t ^ p)) := by rfl

/-- Strict positivity of `stretchedExpKernel C p` for `C > 0`. -/
theorem stretchedExpKernel_pos {C p : ℝ} (hC : 0 < C) (t : ℝ) : 0 < stretchedExpKernel C p t :=
  mul_pos hC (Real.exp_pos _)

/-- Continuity of `stretchedExpKernel C p` on `[0, ∞)` for `p > 0`. -/
theorem continuousOn_stretchedExpKernel {C p : ℝ} (hp : 0 < p) :
    ContinuousOn (stretchedExpKernel C p) (Set.Ici 0) := by
  rw [show stretchedExpKernel C p = fun t : ℝ ↦ C * Real.exp (-(t ^ p)) from
    funext (stretchedExpKernel_def C p)]
  exact continuousOn_const.fun_mul
    ((continuousOn_id.rpow_const fun _ _ ↦ Or.inr hp.le).fun_neg.rexp)

/-- Smoothness `C^2((0, ∞))` of `stretchedExpKernel C p`. -/
theorem contDiffOn_stretchedExpKernel (C p : ℝ) :
    ContDiffOn ℝ 2 (stretchedExpKernel C p) (Set.Ioi 0) := by
  rw [show stretchedExpKernel C p = fun t : ℝ ↦ C * Real.exp (-(t ^ p)) from
    funext (stretchedExpKernel_def C p)]
  exact contDiffOn_const.mul (Real.contDiff_exp.comp_contDiffOn
    (ContDiffOn.neg (contDiffOn_id.rpow_const_of_ne fun t ht ↦ ne_of_gt (Set.mem_Ioi.mp ht))))

/-- First derivative of `stretchedExpKernel C p` on `(0, ∞)`. -/
theorem deriv_stretchedExpKernel {C p t : ℝ} (ht : t ∈ Set.Ioi (0 : ℝ)) :
    deriv (stretchedExpKernel C p) t = -C * p * t ^ (p - 1) * Real.exp (-(t ^ p)) := by
  have hpow : HasDerivAt (fun y : ℝ ↦ y ^ p) (1 * p * t ^ (p - 1)) t :=
    (hasDerivAt_id t).rpow_const (Or.inl (ne_of_gt (Set.mem_Ioi.mp ht)))
  have hd : HasDerivAt (fun y : ℝ ↦ C * Real.exp (-(y ^ p)))
      (-C * p * t ^ (p - 1) * Real.exp (-(t ^ p))) t := by
    convert (hpow.fun_neg.exp).const_mul C using 1; ring
  rw [show stretchedExpKernel C p = fun y : ℝ ↦ C * Real.exp (-(y ^ p)) from
    funext (stretchedExpKernel_def C p)]
  exact hd.deriv

/-- Strict negativity of `deriv (stretchedExpKernel C p)` on `(0, ∞)` for `C > 0`, `p > 0`. -/
theorem deriv_stretchedExpKernel_neg {C p t : ℝ} (hC : 0 < C) (hp : 0 < p)
    (ht : t ∈ Set.Ioi (0 : ℝ)) : deriv (stretchedExpKernel C p) t < 0 := by
  rw [deriv_stretchedExpKernel ht]
  have hr : 0 < t ^ (p - 1) := Real.rpow_pos_of_pos (Set.mem_Ioi.mp ht) _
  have he : 0 < Real.exp (-(t ^ p)) := Real.exp_pos _
  nlinarith [mul_pos (mul_pos hC hp) (mul_pos hr he)]

/-- Second derivative of `stretchedExpKernel C p` on `(0, ∞)`. -/
theorem deriv2_stretchedExpKernel {C p t : ℝ} (ht : t ∈ Set.Ioi (0 : ℝ)) :
    deriv (deriv (stretchedExpKernel C p)) t =
      C * p * t ^ (p - 2) * (p * t ^ p + (1 - p)) * Real.exp (-(t ^ p)) := by
  have ht_pos : 0 < t := Set.mem_Ioi.mp ht
  have hpow1 : HasDerivAt (fun y : ℝ ↦ y ^ (p - 1)) (1 * (p - 1) * t ^ (p - 1 - 1)) t :=
    (hasDerivAt_id t).rpow_const (Or.inl ht_pos.ne')
  have hpow : HasDerivAt (fun y : ℝ ↦ y ^ p) (1 * p * t ^ (p - 1)) t :=
    (hasDerivAt_id t).rpow_const (Or.inl ht_pos.ne')
  have hadd : t ^ (p - 1) * t ^ (p - 1) = t ^ (p - 2) * t ^ p := by
    rw [← Real.rpow_add ht_pos, ← Real.rpow_add ht_pos]; congr 1; ring
  have hd : HasDerivAt (fun y : ℝ ↦ -C * p * y ^ (p - 1) * Real.exp (-(y ^ p)))
      (C * p * t ^ (p - 2) * (p * t ^ p + (1 - p)) * Real.exp (-(t ^ p))) t := by
    convert (hpow1.const_mul (-C * p)).fun_mul hpow.fun_neg.exp using 1
    rw [show p - 1 - 1 = p - 2 by ring]; symm
    calc -C * p * (1 * (p - 1) * t ^ (p - 2)) * Real.exp (-(t ^ p)) +
          -C * p * t ^ (p - 1) * (Real.exp (-(t ^ p)) * -(1 * p * t ^ (p - 1)))
        = C * p * (-(p - 1) * t ^ (p - 2) + p * (t ^ (p - 1) * t ^ (p - 1))) *
            Real.exp (-(t ^ p)) := by ring
      _ = C * p * t ^ (p - 2) * (p * t ^ p + (1 - p)) * Real.exp (-(t ^ p)) := by
        rw [hadd]; ring
  exact (hd.congr_of_eventuallyEq <| by
    filter_upwards [Ioi_mem_nhds ht] with y hy; exact deriv_stretchedExpKernel hy).deriv

/-- Strict positivity of `deriv (deriv (stretchedExpKernel C p))` on `(0, ∞)` for `C > 0`,
`0 < p ≤ 1`. -/
theorem deriv2_stretchedExpKernel_pos {C p t : ℝ} (hC : 0 < C) (hp0 : 0 < p) (hp1 : p ≤ 1)
    (ht : t ∈ Set.Ioi (0 : ℝ)) : 0 < deriv (deriv (stretchedExpKernel C p)) t := by
  rw [deriv2_stretchedExpKernel ht]; have ht_pos : 0 < t := Set.mem_Ioi.mp ht
  have hr1 : 0 < t ^ (p - 2) := Real.rpow_pos_of_pos ht_pos _
  have hpos_factor : 0 < p * t ^ p + (1 - p) :=
    add_pos_of_pos_of_nonneg (mul_pos hp0 (Real.rpow_pos_of_pos ht_pos _)) (sub_nonneg.mpr hp1)
  have he : 0 < Real.exp (-(t ^ p)) := Real.exp_pos _; positivity

/-- Support reduction for the stretched-exponential radial kernel `C * exp(-|z|^p)`
(`C > 0`, `0 < p ≤ 1`). -/
theorem support_subset_proj_of_isGeneralNPMLE_stretchedExp {n : ℕ} {a₁ a₂ C p : ℝ} (hn : 0 < n)
    (hC : 0 < C) (hp0 : 0 < p) (hp1 : p ≤ 1) {X : Fin n → ℝ}
    {gHat : MeasureTheory.WassersteinIcc 1 a₁ a₂}
    (hnpmle : IsGeneralNPMLE (stretchedExpKernel C p) X gHat) :
    gHat.toMeasure.support ⊆ Set.range (fun i : Fin n ↦ projIcc a₁ a₂ (X i)) :=
  support_subset_proj_of_isGeneralNPMLE hn (fun t _ ↦ stretchedExpKernel_pos hC t)
    (contDiffOn_stretchedExpKernel C p)
    (fun _ ht ↦ deriv_stretchedExpKernel_neg hC hp0 ht)
    (fun _ ht ↦ deriv2_stretchedExpKernel_pos hC hp0 hp1 ht) hnpmle

/-- Concrete Pareto witness `paretoKernel 1 2` satisfies all four shape conditions of
Corollary 3.3 on `[0, ∞)`. -/
theorem paretoKernel_satisfies_shape_hyps :
    (∀ t ∈ Set.Ici (0 : ℝ), 0 < paretoKernel 1 2 t) ∧
      ContDiffOn ℝ 2 (paretoKernel 1 2) (Set.Ioi 0) ∧
      (∀ t ∈ Set.Ioi (0 : ℝ), deriv (paretoKernel 1 2) t < 0) ∧
      (∀ t ∈ Set.Ioi (0 : ℝ), 0 < deriv (deriv (paretoKernel 1 2)) t) :=
  ⟨fun _ ht ↦ paretoKernel_pos zero_lt_one ht, contDiffOn_paretoKernel 1 2,
    fun _ ht ↦ deriv_paretoKernel_neg zero_lt_one two_pos ht,
    fun _ ht ↦ deriv2_paretoKernel_pos zero_lt_one two_pos ht⟩

/-- Concrete stretched-exponential witness `stretchedExpKernel 1 (1 / 2)` satisfies all four
shape conditions of Corollary 3.3 on `[0, ∞)`. -/
theorem stretchedExpKernel_satisfies_shape_hyps :
    (∀ t ∈ Set.Ici (0 : ℝ), 0 < stretchedExpKernel 1 (1 / 2) t) ∧
      ContDiffOn ℝ 2 (stretchedExpKernel 1 (1 / 2)) (Set.Ioi 0) ∧
      (∀ t ∈ Set.Ioi (0 : ℝ), deriv (stretchedExpKernel 1 (1 / 2)) t < 0) ∧
      (∀ t ∈ Set.Ioi (0 : ℝ), 0 < deriv (deriv (stretchedExpKernel 1 (1 / 2))) t) :=
  ⟨fun t _ ↦ stretchedExpKernel_pos zero_lt_one t, contDiffOn_stretchedExpKernel 1 (1 / 2),
    fun _ ht ↦ deriv_stretchedExpKernel_neg zero_lt_one (by norm_num) ht,
    fun _ ht ↦ deriv2_stretchedExpKernel_pos zero_lt_one (by norm_num) (by norm_num) ht⟩

/-- Unconditional non-degenerate joint-hypothesis witness for
`support_subset_proj_of_isGeneralNPMLE` (Corollary 3.3) and
`support_subset_proj_of_isNPMLE` (Theorem 3.2) on `n = 2`, `[-1, 1]`,
and `X = ![-1, 1]`. -/
theorem exists_nontrivial_generalKernelSupport_witness :
    ∃ (n : ℕ) (a₁ a₂ : ℝ) (φ : ℝ → ℝ) (X : Fin n → ℝ)
      (gHat : MeasureTheory.WassersteinIcc 1 a₁ a₂),
      2 ≤ n ∧ a₁ < a₂ ∧ Nontrivial (MeasureTheory.WassersteinIcc 1 a₁ a₂) ∧
        (∀ t ∈ Set.Ici (0 : ℝ), 0 < φ t) ∧
        ContDiffOn ℝ 2 φ (Set.Ioi 0) ∧
        (∀ t ∈ Set.Ioi (0 : ℝ), deriv φ t < 0) ∧
        (∀ t ∈ Set.Ioi (0 : ℝ), 0 < deriv (deriv φ) t) ∧
        IsGeneralNPMLE φ X gHat := by
  obtain ⟨gHat, hnpmle⟩ := exists_isNPMLE (a := 1) zero_le_one zero_lt_one ![-1, 1]
  refine ⟨2, -1, 1, laplaceKernel 1, ![-1, 1], gHat, le_rfl, by norm_num,
    MeasureTheory.WassersteinIcc.nontrivial_of_lt 1 (by norm_num : (-1 : ℝ) < 1),
    fun t _ ↦ laplaceKernel_pos zero_lt_one t, contDiffOn_laplaceKernel 1, ?_, ?_,
    (isNPMLE_iff_isGeneralNPMLE 1 ![-1, 1] gHat).mp hnpmle⟩
  · intro t ht; rw [deriv_laplaceKernel zero_lt_one ht, neg_mul, neg_lt_zero]; positivity
  · intro t ht; rw [deriv2_laplaceKernel zero_lt_one ht]; positivity

end KernelWitnesses

end Papers.arxiv_2608_25997
