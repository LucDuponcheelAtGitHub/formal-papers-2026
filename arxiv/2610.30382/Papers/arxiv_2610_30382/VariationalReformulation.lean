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

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.SpecialFunctions.Arsinh
public import Papers.arxiv_2610_30382.Defs
public import Papers.arxiv_2610_30382.ExponentialAndLuce
import PaperLib.Analysis.Calculus.MonotoneDerivative
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Variational Reformulation and Explicit Lower Bounds (Section 3.4)

This module formalizes Section 3.4 of Borga and Dubach, *The longest increasing subsequences of
Luce permutations and permutons* (`arXiv:2610.30382`):

1. **Lemma 3.14 (`lem: variational reformulate`)**: the bijection
   $\phi \leftrightarrow u = F^{-1} \circ \phi$ between right-continuous non-decreasing curves
   $\phi : [0, 1) \to [0, 1)$ and $u : [0, 1) \to [0, \infty)$ preserves the variational
   functional (both as a real interval integral and as an extended-nonnegative Lebesgue integral),
   yielding `variationalConst_eq_sSup_scoreU` and `variationalConstENN_eq_iSup_scoreU`.
2. **General lower bound (`eq: lower bounds on Kf`)**: for non-increasing positive $C^1$ weights
   $f$ on $[0, 1)$, the explicit test curve `naiveCurveU f t = (f t)⁻¹ - (f 0)⁻¹` is admissible
   and has score $\int_0^1 \sqrt{(-f'(t) / f(t)) e^{f(t)/f(0) - 1}}\, dt$.
3. **Sukhatme lower bound**: for $f(t) = 1 - t$, the naive test curve gives
   $\frac{2}{\sqrt{e}} \int_0^1 e^{s^2 / 2}\, ds$ (together with the explicit curves $u_0$ and
   $\phi_0 = F \circ u_0$).
4. **Mallows lower bound and comparison with the Mueller–Starr constant $\mathcal{L}_\beta$**:
   for $f_\beta(t) = e^{-\beta t}$ ($\beta > 0$), the naive test curve gives
   $\sqrt{\beta / e} \int_0^1 e^{\frac{1}{2} e^{-\beta t}}\, dt > \sqrt{\beta / e}$, which yields
   $K(f_\beta) > \sqrt{\beta / e}$ and hence $K(f_\beta) > \mathcal{L}_\beta$ for every
   $\beta \ge 7$.
-/

public section

namespace Papers.arxiv_2610_30382

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology

/-! ### Private Transfer Helpers from `ContDiffOn` to Global Measurability -/

private noncomputable def clampWeight (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  if t ∈ Ico (0 : ℝ) 1 then f t else 1

private lemma clampWeight_of_mem {f : ℝ → ℝ} {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) :
    clampWeight f t = f t :=
  ite_eq_left ht

private lemma measurable_clampWeight {f : ℝ → ℝ} (hf_cont : ContinuousOn f (Ico 0 1)) :
    Measurable (clampWeight f) := by
  classical
  refine measurable_of_isOpen fun U hU ↦ ?_
  have hpre : clampWeight f ⁻¹' U =
      ((Ioo (0 : ℝ) 1 ∩ f ⁻¹' U) ∪ (if f 0 ∈ U then {(0 : ℝ)} else ∅)) ∪
        ((Ico (0 : ℝ) 1)ᶜ ∩ if (1 : ℝ) ∈ U then univ else ∅) := by
    ext t
    simp only [mem_preimage, mem_union, mem_inter_iff, mem_compl_iff, clampWeight]
    by_cases ht : t ∈ Ico (0 : ℝ) 1
    · rw [ite_eq_left ht]
      have hnot : ¬ (t ∉ Ico (0 : ℝ) 1 ∧ t ∈ if (1 : ℝ) ∈ U then (univ : Set ℝ) else ∅) :=
        fun h ↦ h.1 ht
      simp only [hnot, or_false]
      rcases eq_or_lt_of_le ht.1 with rfl | hpos
      · have hnot0 : ¬ ((0 : ℝ) ∈ Ioo (0 : ℝ) 1 ∧ f 0 ∈ U) := fun h ↦ lt_irrefl 0 h.1.1
        simp only [hnot0, false_or]
        by_cases h0 : f 0 ∈ U <;> simp [h0]
      · have hne : t ≠ 0 := hpos.ne'
        have hnot_sing : t ∉ (if f 0 ∈ U then ({(0 : ℝ)} : Set ℝ) else ∅) := by
          split_ifs <;> simp [hne]
        simp only [hnot_sing, or_false, mem_Ioo, hpos, ht.2, true_and]
    · rw [ite_eq_right ht]
      have hnot1 : ¬ (t ∈ Ioo (0 : ℝ) 1 ∧ f t ∈ U) := fun h ↦ ht ⟨h.1.1.le, h.1.2⟩
      have hnot2 : t ∉ (if f 0 ∈ U then ({(0 : ℝ)} : Set ℝ) else ∅) := by
        split_ifs
        · simp only [mem_singleton_iff]
          rintro rfl
          exact ht ⟨le_rfl, zero_lt_one⟩
        · exact notMem_empty t
      simp only [hnot1, hnot2, or_self, ht, not_false_eq_true, true_and]
      by_cases h1 : (1 : ℝ) ∈ U <;> simp [h1]
  rw [hpre]
  have h1 : MeasurableSet (Ioo (0 : ℝ) 1 ∩ f ⁻¹' U) :=
    ((hf_cont.mono Ioo_subset_Ico_self).isOpen_inter_preimage isOpen_Ioo hU).measurableSet
  have h2 : MeasurableSet (if f 0 ∈ U then ({(0 : ℝ)} : Set ℝ) else ∅) := by
    split_ifs
    · exact measurableSet_singleton 0
    · exact MeasurableSet.empty
  have h3 : MeasurableSet ((Ico (0 : ℝ) 1)ᶜ ∩ if (1 : ℝ) ∈ U then univ else ∅) := by
    refine measurableSet_Ico.compl.inter ?_
    split_ifs
    · exact MeasurableSet.univ
    · exact MeasurableSet.empty
  exact (h1.union h2).union h3

private lemma clampWeight_pos {f : ℝ → ℝ} (hf_pos : ∀ t ∈ Ico (0 : ℝ) 1, 0 < f t) :
    ∀ t ∈ Ico (0 : ℝ) 1, 0 < clampWeight f t := fun t ht ↦ by
  rw [clampWeight_of_mem ht]
  exact hf_pos t ht

private lemma luceCdf_clampWeight (f : ℝ → ℝ) : luceCdf (clampWeight f) = luceCdf f := by
  funext x
  rw [luceCdf_def, luceCdf_def]
  congr 1
  rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one,
    setIntegral_congr_set Ioo_ae_eq_Ioc.symm, setIntegral_congr_set Ioo_ae_eq_Ioc.symm]
  exact setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ by
    rw [clampWeight_of_mem ⟨ht.1.le, ht.2⟩]

private lemma luceCdfInv_clampWeight (f : ℝ → ℝ) : luceCdfInv (clampWeight f) = luceCdfInv f := by
  funext y
  rw [luceCdfInv_def, luceCdfInv_def, luceCdf_clampWeight]

private lemma integral_clampWeight_exp (f : ℝ → ℝ) (x : ℝ) :
    ∫ t in (0 : ℝ)..1, clampWeight f t * Real.exp (-clampWeight f t * x) =
      ∫ t in (0 : ℝ)..1, f t * Real.exp (-f t * x) := by
  rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one,
    setIntegral_congr_set Ioo_ae_eq_Ioc.symm, setIntegral_congr_set Ioo_ae_eq_Ioc.symm]
  exact setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ by
    rw [clampWeight_of_mem ⟨ht.1.le, ht.2⟩]

private lemma luceCdf_lt_one_of_measurable {g : ℝ → ℝ} (hg_meas : Measurable g)
    (hg_pos : ∀ t ∈ Ico (0 : ℝ) 1, 0 < g t) {x : ℝ} (hx : 0 ≤ x) :
    luceCdf g x < 1 := by
  have hx1 : 0 ≤ x + 1 := by linarith
  have hlt : luceCdf g x < luceCdf g (x + 1) :=
    strictMonoOn_luceCdf hg_meas hg_pos hx hx1 (by linarith)
  have hle : luceCdf g (x + 1) ≤ 1 := by
    refine ge_of_tendsto (tendsto_luceCdf_atTop hg_meas hg_pos) ?_
    filter_upwards [eventually_ge_atTop (x + 1)] with z hz
    exact (strictMonoOn_luceCdf hg_meas hg_pos).monotoneOn hx1 (hx1.trans hz) hz
  exact hlt.trans_le hle

private lemma continuousWithinAt_luceCdfInv_Ico {g : ℝ → ℝ} (hg_meas : Measurable g)
    (hg_pos : ∀ t ∈ Ico (0 : ℝ) 1, 0 < g t) {y : ℝ} (hy : y ∈ Ico (0 : ℝ) 1) :
    ContinuousWithinAt (luceCdfInv g) (Ico 0 1) y := by
  rcases eq_or_lt_of_le hy.1 with rfl | hypos
  · have hzero : luceCdfInv g 0 = 0 := by
      simpa only [luceCdf_zero] using luceCdfInv_luceCdf hg_meas hg_pos le_rfl
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    let δ := luceCdf g (ε / 2)
    have hδ_pos : 0 < δ := by
      dsimp only [δ]
      rw [← luceCdf_zero g]
      exact strictMonoOn_luceCdf hg_meas hg_pos le_rfl (half_pos hε).le (half_pos hε)
    have hδ_lt : δ < 1 := luceCdf_lt_one_of_measurable hg_meas hg_pos (half_pos hε).le
    refine ⟨δ, hδ_pos, fun y' hy' hdist ↦ ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hy'.1] at hdist
    have hnn : 0 ≤ luceCdfInv g y' := luceCdfInv_nonneg hg_meas hg_pos hy'
    have hlt : luceCdfInv g y' < ε / 2 := by
      rw [← luceCdfInv_luceCdf hg_meas hg_pos (half_pos hε).le]
      exact strictMonoOn_luceCdfInv hg_meas hg_pos hy' ⟨hδ_pos.le, hδ_lt⟩ hdist
    rw [hzero, Real.dist_eq, sub_zero, abs_of_nonneg hnn]
    linarith
  · exact (hasDerivAt_luceCdfInv hg_meas hg_pos ⟨hypos, hy.2⟩).continuousAt.continuousWithinAt

private lemma nhdsWithin_Ico_eq_Ici {t : ℝ} (ht : t < 1) :
    𝓝[Ico t 1] t = 𝓝[Ici t] t := by
  rw [show Ico t 1 = Iio 1 ∩ Ici t by ext x; simp [and_comm]]
  exact nhdsWithin_inter_of_mem (nhdsWithin_le_nhds (Iio_mem_nhds ht))

/-! ### 1. Variational Reformulation (Lemma 3.14) -/

/-- **Lemma 3.14 (forward curve correspondence)**: if $\phi : [0, 1) \to [0, 1)$ is
right-continuous and non-decreasing, then $u = F^{-1} \circ \phi : [0, 1) \to [0, \infty)$ is
right-continuous, non-decreasing, and nonnegative. -/
theorem isRightContNonnegCurve_comp_luceCdfInv {f : ℝ → ℝ}
    (hf_c1 : ContDiffOn ℝ 1 f (Ico 0 1)) (hf_pos : ∀ t ∈ Ico (0 : ℝ) 1, 0 < f t)
    {φ : ℝ → ℝ} (hφ : IsRightContMonoCurve 1 1 φ) :
    IsRightContNonnegCurve (luceCdfInv f ∘ φ) := by
  obtain ⟨hφ_mono, hφ_mem, hφ_rc⟩ := (isRightContMonoCurve_iff 1 1 φ).mp hφ
  let g := clampWeight f
  have hg_meas : Measurable g := measurable_clampWeight hf_c1.continuousOn
  have hg_pos : ∀ t ∈ Ico (0 : ℝ) 1, 0 < g t := clampWeight_pos hf_pos
  have hinv : luceCdfInv f = luceCdfInv g := (luceCdfInv_clampWeight f).symm
  rw [hinv, isRightContNonnegCurve_iff]
  refine ⟨?_, ?_, ?_⟩
  · intro s hs t ht hst
    exact (strictMonoOn_luceCdfInv hg_meas hg_pos).monotoneOn
      (hφ_mem s hs) (hφ_mem t ht) (hφ_mono hs ht hst)
  · intro t ht
    exact luceCdfInv_nonneg hg_meas hg_pos (hφ_mem t ht)
  · intro t ht
    have hcont_inv : ContinuousWithinAt (luceCdfInv g) (Ico 0 1) (φ t) :=
      continuousWithinAt_luceCdfInv_Ico hg_meas hg_pos (hφ_mem t ht)
    have hcont_φ : ContinuousWithinAt φ (Ico t 1) t :=
      (hφ_rc t ht).mono Ico_subset_Ici_self
    have hmaps : MapsTo φ (Ico t 1) (Ico 0 1) := fun s hs ↦
      hφ_mem s ⟨ht.1.trans hs.1, hs.2⟩
    have hcomp : ContinuousWithinAt (luceCdfInv g ∘ φ) (Ico t 1) t :=
      hcont_inv.comp hcont_φ hmaps
    rwa [ContinuousWithinAt, nhdsWithin_Ico_eq_Ici ht.2] at hcomp

/-- **Lemma 3.14 (inverse curve correspondence)**: if $u : [0, 1) \to [0, \infty)$ is
right-continuous and non-decreasing, then $\phi = F \circ u : [0, 1) \to [0, 1)$ is
right-continuous and non-decreasing. -/
theorem isRightContMonoCurve_comp_luceCdf {f : ℝ → ℝ}
    (hf_c1 : ContDiffOn ℝ 1 f (Ico 0 1)) (hf_pos : ∀ t ∈ Ico (0 : ℝ) 1, 0 < f t)
    {u : ℝ → ℝ} (hu : IsRightContNonnegCurve u) :
    IsRightContMonoCurve 1 1 (luceCdf f ∘ u) := by
  obtain ⟨hu_mono, hu_nn, hu_rc⟩ := (isRightContNonnegCurve_iff u).mp hu
  let g := clampWeight f
  have hg_meas : Measurable g := measurable_clampWeight hf_c1.continuousOn
  have hg_pos : ∀ t ∈ Ico (0 : ℝ) 1, 0 < g t := clampWeight_pos hf_pos
  have hcdf : luceCdf f = luceCdf g := (luceCdf_clampWeight f).symm
  rw [hcdf, isRightContMonoCurve_iff]
  refine ⟨?_, ?_, ?_⟩
  · intro s hs t ht hst
    exact (strictMonoOn_luceCdf hg_meas hg_pos).monotoneOn
      (hu_nn s hs) (hu_nn t ht) (hu_mono hs ht hst)
  · intro t ht
    refine ⟨?_, luceCdf_lt_one_of_measurable hg_meas hg_pos (hu_nn t ht)⟩
    rw [Function.comp_apply, ← luceCdf_zero g]
    exact (strictMonoOn_luceCdf hg_meas hg_pos).monotoneOn le_rfl (hu_nn t ht) (hu_nn t ht)
  · intro t ht
    have hcont_F : ContinuousWithinAt (luceCdf g) (Ici 0) (u t) :=
      continuousOn_luceCdf hg_meas hg_pos (u t) (hu_nn t ht)
    have hcont_u : ContinuousWithinAt u (Ico t 1) t :=
      (hu_rc t ht).mono Ico_subset_Ici_self
    have hmaps : MapsTo u (Ico t 1) (Ici 0) := fun s hs ↦
      hu_nn s ⟨ht.1.trans hs.1, hs.2⟩
    have hcomp : ContinuousWithinAt (luceCdf g ∘ u) (Ico t 1) t :=
      hcont_F.comp hcont_u hmaps
    rwa [ContinuousWithinAt, nhdsWithin_Ico_eq_Ici ht.2] at hcomp

private lemma ae_hasDerivAt_of_isRightContMonoCurve {φ : ℝ → ℝ}
    (hφ : IsRightContMonoCurve 1 1 φ) :
    ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) 1), HasDerivAt φ (deriv φ t) t ∧ 0 ≤ deriv φ t := by
  obtain ⟨hφ_mono, hφ_mem, _⟩ := (isRightContMonoCurve_iff 1 1 φ).mp hφ
  let φExt : ℝ → ℝ := fun t ↦ if t < 1 then φ t else 1
  have hmono : MonotoneOn φExt (Icc 0 1) := by
    intro s hs t ht hst
    dsimp only [φExt]
    split_ifs with hs1 ht1 ht1
    · exact hφ_mono ⟨hs.1, hs1⟩ ⟨ht.1, ht1⟩ hst
    · exact (hφ_mem s ⟨hs.1, hs1⟩).2.le
    · linarith
    · exact le_rfl
  filter_upwards [PaperLib.MonotoneOn.ae_hasDerivAt_Ioo hmono zero_le_one,
      ae_restrict_mem measurableSet_Ioo]
    with t ht_deriv ht_mem
  have heq : φExt =ᶠ[𝓝 t] φ := by
    filter_upwards [Iio_mem_nhds ht_mem.2] with s hs
    exact ite_eq_left hs
  have hderiv : HasDerivAt φ (deriv φExt t) t := ht_deriv.1.congr_of_eventuallyEq heq.symm
  rw [heq.deriv_eq] at hderiv ht_deriv
  exact ⟨hderiv, ht_deriv.2⟩

private lemma ae_integrand_eq_scoreU {f : ℝ → ℝ}
    (hf_c1 : ContDiffOn ℝ 1 f (Ico 0 1)) (hf_pos : ∀ t ∈ Ico (0 : ℝ) 1, 0 < f t)
    {φ : ℝ → ℝ} (hφ : IsRightContMonoCurve 1 1 φ) :
    ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) 1),
      deriv φ t * luceDensity f (t, φ t) =
        f t * deriv (luceCdfInv f ∘ φ) t * Real.exp (-f t * (luceCdfInv f ∘ φ) t) := by
  obtain ⟨hφ_mono, hφ_mem, _⟩ := (isRightContMonoCurve_iff 1 1 φ).mp hφ
  let g := clampWeight f
  have hg_meas : Measurable g := measurable_clampWeight hf_c1.continuousOn
  have hg_pos : ∀ t ∈ Ico (0 : ℝ) 1, 0 < g t := clampWeight_pos hf_pos
  have hinv_eq : luceCdfInv f = luceCdfInv g := (luceCdfInv_clampWeight f).symm
  have hchain : ∀ {t : ℝ}, t ∈ Ioo (0 : ℝ) 1 → 0 < φ t → HasDerivAt φ (deriv φ t) t →
      deriv φ t * luceDensity f (t, φ t) =
        f t * deriv (luceCdfInv f ∘ φ) t * Real.exp (-f t * (luceCdfInv f ∘ φ) t) := by
    intro t ht hφ_pos hφ_deriv
    have hφ_in : φ t ∈ Ioo (0 : ℝ) 1 := ⟨hφ_pos, (hφ_mem t ⟨ht.1.le, ht.2⟩).2⟩
    have hF_inv : HasDerivAt (luceCdfInv f)
        (∫ s in (0 : ℝ)..1, f s * Real.exp (-f s * luceCdfInv f (φ t)))⁻¹ (φ t) := by
      rw [hinv_eq, ← integral_clampWeight_exp f]
      exact hasDerivAt_luceCdfInv hg_meas hg_pos hφ_in
    have hcomp : HasDerivAt (luceCdfInv f ∘ φ)
        ((∫ s in (0 : ℝ)..1, f s * Real.exp (-f s * luceCdfInv f (φ t)))⁻¹ * deriv φ t) t :=
      hF_inv.comp t hφ_deriv
    rw [hcomp.deriv, luceDensity_def, Function.comp_apply, div_eq_mul_inv]
    ring
  let Z : Set ℝ := {t ∈ Ioo (0 : ℝ) 1 | φ t = 0}
  by_cases hZ : Z.Nonempty
  · let t₀ : ℝ := sSup Z
    have hZ_bdd : BddAbove Z := ⟨1, fun s hs ↦ hs.1.2.le⟩
    have hne : ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) 1), t ≠ t₀ := by
      rw [ae_iff]
      refine measure_mono_null (t := {t₀}) (fun t ht ↦ by simpa using ht) ?_
      rw [Measure.restrict_apply (measurableSet_singleton t₀)]
      exact measure_mono_null inter_subset_left (measure_singleton t₀)
    filter_upwards [ae_hasDerivAt_of_isRightContMonoCurve hφ, ae_restrict_mem measurableSet_Ioo,
      hne] with t ht_deriv ht_mem ht_ne
    rcases lt_or_gt_of_ne ht_ne with hlt | hgt
    · obtain ⟨s, hsZ, hts⟩ := (lt_csSup_iff hZ_bdd hZ).mp hlt
      have hφ_zero : φ =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) := by
        filter_upwards [Ioo_mem_nhds ht_mem.1 hts] with r hr
        have hr_mem : r ∈ Ico (0 : ℝ) 1 := ⟨hr.1.le, hr.2.trans hsZ.1.2⟩
        have hle : φ r ≤ 0 := hsZ.2 ▸ hφ_mono hr_mem ⟨hsZ.1.1.le, hsZ.1.2⟩ hr.2.le
        exact le_antisymm hle (hφ_mem r hr_mem).1
      have hu_const : (luceCdfInv f ∘ φ) =ᶠ[𝓝 t] fun _ ↦ luceCdfInv f 0 :=
        hφ_zero.mono fun r hr ↦ by simp [hr]
      rw [hφ_zero.deriv_eq, hu_const.deriv_eq, deriv_const, deriv_const, zero_mul, mul_zero,
        zero_mul]
    · have hφ_pos : 0 < φ t := by
        rcases eq_or_lt_of_le (hφ_mem t ⟨ht_mem.1.le, ht_mem.2⟩).1 with h0 | hpos
        · exact absurd (le_csSup hZ_bdd ⟨ht_mem, h0.symm⟩) (not_le_of_gt hgt)
        · exact hpos
      exact hchain ht_mem hφ_pos ht_deriv.1
  · filter_upwards [ae_hasDerivAt_of_isRightContMonoCurve hφ, ae_restrict_mem measurableSet_Ioo]
      with t ht_deriv ht_mem
    have hφ_pos : 0 < φ t := by
      rcases eq_or_lt_of_le (hφ_mem t ⟨ht_mem.1.le, ht_mem.2⟩).1 with h0 | hpos
      · exact absurd ⟨t, ht_mem, h0.symm⟩ hZ
      · exact hpos
    exact hchain ht_mem hφ_pos ht_deriv.1

/-- **Lemma 3.14 (extended-nonnegative integral identity)**: for every right-continuous
non-decreasing $\phi : [0, 1) \to [0, 1)$, the Lebesgue integral of
$\sqrt{\phi'(t) \rho_f(t, \phi(t))}$ over $(0, 1)$ agrees with the reformulated $u$-integral for
$u = F^{-1} \circ \phi$. -/
theorem lintegral_variational_eq_lintegral_scoreU {f : ℝ → ℝ}
    (hf_c1 : ContDiffOn ℝ 1 f (Ico 0 1)) (hf_pos : ∀ t ∈ Ico (0 : ℝ) 1, 0 < f t)
    {φ : ℝ → ℝ} (hφ : IsRightContMonoCurve 1 1 φ) :
    ∫⁻ t in Ioo (0 : ℝ) 1, ENNReal.ofReal (Real.sqrt (deriv φ t * luceDensity f (t, φ t))) =
      ∫⁻ t in Ioo (0 : ℝ) 1, ENNReal.ofReal
        (Real.sqrt (f t * deriv (luceCdfInv f ∘ φ) t * Real.exp (-f t * (luceCdfInv f ∘ φ) t))) :=
  lintegral_congr_ae
    ((ae_integrand_eq_scoreU hf_c1 hf_pos hφ).mono fun _ ht ↦ by dsimp only; rw [ht])

/-- **Lemma 3.14 (real integral identity)**: for every right-continuous non-decreasing
$\phi : [0, 1) \to [0, 1)$,
`variationalIntegral (luceDensity f) 1 φ = variationalScoreU f (luceCdfInv f ∘ φ)`. -/
theorem variationalIntegral_eq_variationalScoreU {f : ℝ → ℝ}
    (hf_c1 : ContDiffOn ℝ 1 f (Ico 0 1)) (hf_pos : ∀ t ∈ Ico (0 : ℝ) 1, 0 < f t)
    {φ : ℝ → ℝ} (hφ : IsRightContMonoCurve 1 1 φ) :
    variationalIntegral (luceDensity f) 1 φ = variationalScoreU f (luceCdfInv f ∘ φ) := by
  rw [variationalIntegral_def, variationalScoreU_def, intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_of_le zero_le_one, setIntegral_congr_set Ioo_ae_eq_Ioc.symm,
    setIntegral_congr_set Ioo_ae_eq_Ioc.symm]
  exact integral_congr_ae
    ((ae_integrand_eq_scoreU hf_c1 hf_pos hφ).mono fun _ ht ↦ by dsimp only; rw [ht])

private lemma eqOn_luceCdfInv_comp_luceCdf {f : ℝ → ℝ}
    (hf_c1 : ContDiffOn ℝ 1 f (Ico 0 1)) (hf_pos : ∀ t ∈ Ico (0 : ℝ) 1, 0 < f t)
    {u : ℝ → ℝ} (hu : IsRightContNonnegCurve u) :
    EqOn (luceCdfInv f ∘ (luceCdf f ∘ u)) u (Ioo 0 1) := by
  obtain ⟨_, hu_nn, _⟩ := (isRightContNonnegCurve_iff u).mp hu
  let g := clampWeight f
  have hg_meas : Measurable g := measurable_clampWeight hf_c1.continuousOn
  have hg_pos : ∀ t ∈ Ico (0 : ℝ) 1, 0 < g t := clampWeight_pos hf_pos
  intro t ht
  simp only [Function.comp_apply, ← luceCdf_clampWeight f, ← luceCdfInv_clampWeight f]
  exact luceCdfInv_luceCdf hg_meas hg_pos (hu_nn t ⟨ht.1.le, ht.2⟩)

private lemma deriv_luceCdfInv_comp_luceCdf_eq {f : ℝ → ℝ}
    (hf_c1 : ContDiffOn ℝ 1 f (Ico 0 1)) (hf_pos : ∀ t ∈ Ico (0 : ℝ) 1, 0 < f t)
    {u : ℝ → ℝ} (hu : IsRightContNonnegCurve u) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    deriv (luceCdfInv f ∘ (luceCdf f ∘ u)) t = deriv u t := by
  have heq : (luceCdfInv f ∘ (luceCdf f ∘ u)) =ᶠ[𝓝 t] u := by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
    exact eqOn_luceCdfInv_comp_luceCdf hf_c1 hf_pos hu hs
  exact heq.deriv_eq

/-- **Lemma 3.14 (`lem: variational reformulate`, `ℝ≥0∞` form)**:
the extended-nonnegative variational constant `variationalConstENN (luceDensity f) 1 1` equals the
supremum over right-continuous non-decreasing curves $u : [0, 1) \to [0, \infty)$ of
$\int_0^1 \sqrt{f(t) u'(t) e^{-f(t) u(t)}}\, dt$. -/
theorem variationalConstENN_eq_iSup_scoreU {f : ℝ → ℝ}
    (hf_c1 : ContDiffOn ℝ 1 f (Ico 0 1)) (hf_pos : ∀ t ∈ Ico (0 : ℝ) 1, 0 < f t) :
    variationalConstENN (luceDensity f) 1 1 =
      ⨆ (u : ℝ → ℝ) (_ : IsRightContNonnegCurve u),
        ∫⁻ t in Ioo (0 : ℝ) 1,
          ENNReal.ofReal (Real.sqrt (f t * deriv u t * Real.exp (-f t * u t))) := by
  rw [variationalConstENN_def]
  apply le_antisymm
  · refine iSup₂_le fun φ hφ ↦ ?_
    rw [lintegral_variational_eq_lintegral_scoreU hf_c1 hf_pos hφ]
    exact le_iSup₂_of_le (luceCdfInv f ∘ φ)
      (isRightContNonnegCurve_comp_luceCdfInv hf_c1 hf_pos hφ) le_rfl
  · refine iSup₂_le fun u hu ↦ ?_
    have hφ := isRightContMonoCurve_comp_luceCdf hf_c1 hf_pos hu
    refine le_iSup₂_of_le (luceCdf f ∘ u) hφ ?_
    rw [lintegral_variational_eq_lintegral_scoreU hf_c1 hf_pos hφ]
    refine (setLIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_).ge
    rw [eqOn_luceCdfInv_comp_luceCdf hf_c1 hf_pos hu ht,
      deriv_luceCdfInv_comp_luceCdf_eq hf_c1 hf_pos hu ht]

/-- **Lemma 3.14 (`lem: variational reformulate`, real form)**:
whenever $K(f) < \infty$ (i.e., `variationalConstENN (luceDensity f) 1 1 ≠ ⊤`), the set of
reformulated scores is bounded above and
$$K(f) = \sup_{u : [0, 1) \nearrow [0, \infty)} \int_0^1 \sqrt{f(t) u'(t) e^{-f(t) u(t)}}\, dt.$$ -/
theorem variationalConst_eq_sSup_scoreU {f : ℝ → ℝ}
    (hf_c1 : ContDiffOn ℝ 1 f (Ico 0 1)) (hf_pos : ∀ t ∈ Ico (0 : ℝ) 1, 0 < f t)
    (hfin : variationalConstENN (luceDensity f) 1 1 ≠ ⊤) :
    BddAbove {v : ℝ | ∃ u : ℝ → ℝ, IsRightContNonnegCurve u ∧ v = variationalScoreU f u} ∧
    variationalConst f =
      sSup {v : ℝ | ∃ u : ℝ → ℝ, IsRightContNonnegCurve u ∧ v = variationalScoreU f u} := by
  refine ⟨?_, ?_⟩
  · refine ⟨(variationalConstENN (luceDensity f) 1 1).toReal, ?_⟩
    rintro _ ⟨u, hu, rfl⟩
    rw [← ENNReal.ofReal_le_iff_le_toReal hfin, variationalConstENN_eq_iSup_scoreU hf_c1 hf_pos]
    refine (?_ : ENNReal.ofReal (variationalScoreU f u) ≤
        ∫⁻ t in Ioo (0 : ℝ) 1,
          ENNReal.ofReal (Real.sqrt (f t * deriv u t * Real.exp (-f t * u t)))).trans
      (le_iSup₂_of_le u hu le_rfl)
    rw [variationalScoreU_def, intervalIntegral.integral_of_le zero_le_one,
      setIntegral_congr_set Ioo_ae_eq_Ioc.symm]
    by_cases hint : IntegrableOn
        (fun t ↦ Real.sqrt (f t * deriv u t * Real.exp (-f t * u t))) (Ioo (0 : ℝ) 1)
    · exact (ofReal_integral_eq_lintegral_ofReal hint
        (Eventually.of_forall fun _ ↦ Real.sqrt_nonneg _)).le
    · rw [integral_undef hint, ENNReal.ofReal_zero]
      exact zero_le
  · rw [variationalConst_def]
    congr 1
    ext v
    simp only [mem_ofPred_eq]
    constructor
    · rintro ⟨φ, hφ, rfl⟩
      exact ⟨luceCdfInv f ∘ φ, isRightContNonnegCurve_comp_luceCdfInv hf_c1 hf_pos hφ,
        variationalIntegral_eq_variationalScoreU hf_c1 hf_pos hφ⟩
    · rintro ⟨u, hu, rfl⟩
      refine ⟨luceCdf f ∘ u, isRightContMonoCurve_comp_luceCdf hf_c1 hf_pos hu, ?_⟩
      rw [variationalIntegral_eq_variationalScoreU hf_c1 hf_pos
        (isRightContMonoCurve_comp_luceCdf hf_c1 hf_pos hu), variationalScoreU_def,
        variationalScoreU_def, intervalIntegral.integral_of_le zero_le_one,
        intervalIntegral.integral_of_le zero_le_one, setIntegral_congr_set Ioo_ae_eq_Ioc.symm,
        setIntegral_congr_set Ioo_ae_eq_Ioc.symm]
      refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
      rw [eqOn_luceCdfInv_comp_luceCdf hf_c1 hf_pos hu ht,
        deriv_luceCdfInv_comp_luceCdf_eq hf_c1 hf_pos hu ht]

/-! ### 2. General Lower Bound via the Naive Test Curve `u₀ = 1/f - 1/f(0)` -/

/-- The explicit test curve $u_0(t) = \frac{1}{f(t)} - \frac{1}{f(0)}$ used in Section 3.4 to
derive tractable lower bounds on $K(f)$. -/
noncomputable def naiveCurveU (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  (f t)⁻¹ - (f 0)⁻¹

lemma naiveCurveU_def (f : ℝ → ℝ) (t : ℝ) :
    naiveCurveU f t = (f t)⁻¹ - (f 0)⁻¹ := by rfl

/-- For a positive non-increasing $C^1$ weight function $f$ on $[0, 1)$, `naiveCurveU f` is an
admissible right-continuous non-decreasing nonnegative curve on $[0, 1)$. -/
theorem isRightContNonnegCurve_naiveCurveU {f : ℝ → ℝ}
    (hf_c1 : ContDiffOn ℝ 1 f (Ico 0 1)) (hf_pos : ∀ t ∈ Ico (0 : ℝ) 1, 0 < f t)
    (hf_anti : AntitoneOn f (Ico 0 1)) :
    IsRightContNonnegCurve (naiveCurveU f) := by
  rw [isRightContNonnegCurve_iff]
  refine ⟨?_, ?_, ?_⟩
  · intro s hs t ht hst
    simp only [naiveCurveU_def]
    exact sub_le_sub_right (inv_anti₀ (hf_pos t ht) (hf_anti hs ht hst)) _
  · intro t ht
    simp only [naiveCurveU_def, sub_nonneg]
    exact inv_anti₀ (hf_pos t ht) (hf_anti ⟨le_rfl, zero_lt_one⟩ ht ht.1)
  · intro t ht
    have hcont_f : ContinuousWithinAt f (Ico t 1) t :=
      (hf_c1.continuousOn t ht).mono (fun s hs ↦ ⟨ht.1.trans hs.1, hs.2⟩)
    have hcont_u : ContinuousWithinAt (naiveCurveU f) (Ico t 1) t :=
      (hcont_f.inv₀ (hf_pos t ht).ne').sub continuousWithinAt_const
    rwa [ContinuousWithinAt, nhdsWithin_Ico_eq_Ici ht.2] at hcont_u

/-- **Section 3.4 (`eq: lower bounds on Kf`)**: evaluating the reformulated variational functional
at $u_0(t) = \frac{1}{f(t)} - \frac{1}{f(0)}$ yields
$A(u_0) = \int_0^1 \sqrt{\frac{-f'(t)}{f(t)} e^{\frac{f(t)}{f(0)} - 1}}\, dt$. -/
theorem variationalScoreU_naiveCurveU {f : ℝ → ℝ}
    (hf_c1 : ContDiffOn ℝ 1 f (Ico 0 1)) (hf_pos : ∀ t ∈ Ico (0 : ℝ) 1, 0 < f t) :
    variationalScoreU f (naiveCurveU f) =
      ∫ t in (0 : ℝ)..1, Real.sqrt ((-deriv f t / f t) * Real.exp (f t / f 0 - 1)) := by
  rw [variationalScoreU_def, intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_of_le zero_le_one, setIntegral_congr_set Ioo_ae_eq_Ioc.symm,
    setIntegral_congr_set Ioo_ae_eq_Ioc.symm]
  have hf_diff : DifferentiableOn ℝ f (Ico 0 1) := hf_c1.differentiableOn (by norm_num)
  have hf0_ne : f 0 ≠ 0 := (hf_pos 0 ⟨le_rfl, zero_lt_one⟩).ne'
  refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
  have hft_ne : f t ≠ 0 := (hf_pos t ⟨ht.1.le, ht.2⟩).ne'
  have hdt : HasDerivAt f (deriv f t) t :=
    (hf_diff.differentiableAt (Ico_mem_nhds ht.1 ht.2)).hasDerivAt
  have hdu : HasDerivAt (naiveCurveU f) (-(deriv f t) / (f t) ^ 2) t := by
    convert (hdt.inv hft_ne).sub_const (f 0)⁻¹ using 1
    funext x
    rfl
  rw [hdu.deriv, naiveCurveU_def]
  congr 1
  have h1 : f t * (-(deriv f t) / (f t) ^ 2) = -deriv f t / f t := by
    field_simp [hft_ne]
  have h2 : -f t * ((f t)⁻¹ - (f 0)⁻¹) = f t / f 0 - 1 := by
    field_simp [hft_ne, hf0_ne]
    ring
  rw [h1, h2]

/-! ### 3. Sukhatme Lower Bound -/

private lemma sqrt_exp_eq (x : ℝ) : Real.sqrt (Real.exp x) = Real.exp (x / 2) := by
  rw [← Real.sqrt_sq (Real.exp_pos (x / 2)).le, ← Real.exp_nat_mul]
  congr 2
  ring

/-- For the Sukhatme weight $f(t) = 1 - t$, the naive test curve is $u_0(t) = \frac{t}{1 - t}$. -/
theorem sukhatme_naiveCurveU {t : ℝ} (ht : t ≠ 1) :
    naiveCurveU (fun s ↦ 1 - s) t = t / (1 - t) := by
  have hne : 1 - t ≠ 0 := sub_ne_zero.mpr ht.symm
  rw [naiveCurveU_def]
  simp only [sub_zero, inv_one]
  field_simp [hne]
  ring

/-- For the Sukhatme weight $f(t) = 1 - t$, the corresponding curve in $[0, 1)^2$ is
$\phi_0(t) = F(u_0(t)) = 1 - \frac{1 - t}{t} \bigl(1 - e^{-\frac{t}{1 - t}}\bigr)$ for
$t \in (0, 1)$. -/
theorem sukhatme_naiveCurvePhi {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    luceCdf (fun s ↦ 1 - s) (naiveCurveU (fun s ↦ 1 - s) t) =
      1 - ((1 - t) / t) * (1 - Real.exp (-(t / (1 - t)))) := by
  have h1t : 0 < 1 - t := sub_pos.mpr ht.2
  rw [sukhatme_naiveCurveU ht.2.ne, sukhatme_luceCdf (div_pos ht.1 h1t)]
  field_simp [ht.1.ne', h1t.ne']
  ring

/-- **Section 3.4 (Sukhatme lower bound)**: for $f(t) = 1 - t$,
$$A(u_0) = \frac{2}{\sqrt{e}} \int_0^1 e^{s^2 / 2}\, ds.$$ -/
theorem variationalScoreU_sukhatme_naiveCurve :
    variationalScoreU (fun t ↦ 1 - t) (naiveCurveU (fun t ↦ 1 - t)) =
      (2 / Real.sqrt (Real.exp 1)) * ∫ s in (0 : ℝ)..1, Real.exp (s ^ 2 / 2) := by
  have hf_c1 : ContDiffOn ℝ 1 (fun t : ℝ ↦ 1 - t) (Ico 0 1) := by fun_prop
  have hf_pos : ∀ t ∈ Ico (0 : ℝ) 1, 0 < 1 - t := fun t ht ↦ sub_pos.mpr ht.2
  rw [variationalScoreU_naiveCurveU hf_c1 hf_pos]
  let g : ℝ → ℝ := fun t ↦ Real.sqrt ((1 / (1 - t)) * Real.exp (-t))
  have hsimp : ∫ t in (0 : ℝ)..1,
      Real.sqrt ((-deriv (fun s : ℝ ↦ 1 - s) t / (1 - t)) * Real.exp ((1 - t) / (1 - 0) - 1)) =
      ∫ t in (0 : ℝ)..1, g t := by
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    have hd : deriv (fun s : ℝ ↦ 1 - s) t = -1 := by
      simp
    rw [hd]
    simp only [g, neg_neg, sub_zero, div_one, sub_sub_cancel_left]
  rw [hsimp]
  have hsub := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonpos
    (a := (0 : ℝ)) (b := (1 : ℝ)) (f := fun s : ℝ ↦ 1 - s ^ 2) (f' := fun s : ℝ ↦ -2 * s)
    (g := g) (by fun_prop)
    (fun s _ ↦ by
      have h1 : HasDerivAt (fun x : ℝ ↦ 1 - x ^ 2) (-(2 * s ^ (2 - 1))) s :=
        (hasDerivAt_pow 2 s).const_sub 1
      convert h1 using 1
      ring)
    (fun s hs ↦ by
      rw [min_eq_left zero_le_one, max_eq_right zero_le_one] at hs
      linarith [hs.1])
  norm_num at hsub
  rw [intervalIntegral.integral_symm 0 1] at hsub
  have hpos_int : ∫ t in (0 : ℝ)..1, g t = ∫ s in (0 : ℝ)..1, g (1 - s ^ 2) * (2 * s) := by
    linarith
  rw [hpos_int, ← intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_of_le zero_le_one, setIntegral_congr_set Ioo_ae_eq_Ioc.symm,
    setIntegral_congr_set Ioo_ae_eq_Ioc.symm]
  refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
  dsimp only [g]
  have hs_pos : 0 < s := hs.1
  have hsub_eq : 1 - (1 - s ^ 2) = s ^ 2 := by ring
  have hneg_eq : -(1 - s ^ 2) = s ^ 2 - 1 := by ring
  rw [hsub_eq, hneg_eq, Real.sqrt_mul (by positivity), Real.sqrt_div zero_le_one, Real.sqrt_one,
    Real.sqrt_sq hs_pos.le, sqrt_exp_eq, sqrt_exp_eq]
  have hexp_split : Real.exp ((s ^ 2 - 1) / 2) = Real.exp (s ^ 2 / 2) / Real.exp (1 / 2) := by
    rw [← Real.exp_sub]
    congr 1
    ring
  rw [hexp_split]
  field_simp [hs_pos.ne', (Real.exp_pos (1 / 2 : ℝ)).ne']

/-! ### 4. Mallows Lower Bound and Comparison with the Mueller–Starr Constant -/

/-- The Mueller–Starr constant
$\mathcal{L}_\beta = \beta^{-1/2} \mathrm{arsinh}(\sqrt{e^\beta - 1})$ for the longest increasing
subsequence of Mallows permutations (`main.tex:485, 1894`). -/
noncomputable def mallowsLISConst (β : ℝ) : ℝ :=
  (Real.sqrt β)⁻¹ * Real.arsinh (Real.sqrt (Real.exp β - 1))

lemma mallowsLISConst_def (β : ℝ) :
    mallowsLISConst β = (Real.sqrt β)⁻¹ * Real.arsinh (Real.sqrt (Real.exp β - 1)) := by rfl

/-- **Section 3.4 (Mallows naive score)**: for $f_\beta(t) = e^{-\beta t}$ ($\beta > 0$),
$$A(u_0) = \sqrt{\frac{\beta}{e}} \int_0^1 e^{\frac{1}{2} e^{-\beta t}}\, dt.$$ -/
theorem variationalScoreU_mallows_naiveCurve {β : ℝ} (hβ : 0 < β) :
    variationalScoreU (fun t ↦ Real.exp (-β * t)) (naiveCurveU (fun t ↦ Real.exp (-β * t))) =
      Real.sqrt (β / Real.exp 1) *
        ∫ t in (0 : ℝ)..1, Real.exp ((1 / 2 : ℝ) * Real.exp (-β * t)) := by
  have hf_c1 : ContDiffOn ℝ 1 (fun t : ℝ ↦ Real.exp (-β * t)) (Ico 0 1) := by fun_prop
  have hf_pos : ∀ t ∈ Ico (0 : ℝ) 1, 0 < Real.exp (-β * t) := fun _ _ ↦ Real.exp_pos _
  rw [variationalScoreU_naiveCurveU hf_c1 hf_pos, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  have hd : HasDerivAt (fun s : ℝ ↦ Real.exp (-β * s)) (Real.exp (-β * t) * (-β)) t := by
    have hlin : HasDerivAt (fun s : ℝ ↦ -β * s) (-β) t := by
      simpa using (hasDerivAt_id t).const_mul (-β)
    exact hlin.exp
  rw [hd.deriv]
  simp only [mul_zero, Real.exp_zero, div_one]
  have hquot : -(Real.exp (-β * t) * -β) / Real.exp (-β * t) = β := by
    field_simp [(Real.exp_pos (-β * t)).ne']
  have hexp_sub : Real.exp (Real.exp (-β * t) - 1) =
      Real.exp (Real.exp (-β * t)) / Real.exp 1 := Real.exp_sub _ _
  rw [hquot, hexp_sub, show β * (Real.exp (Real.exp (-β * t)) / Real.exp 1) =
      (β / Real.exp 1) * Real.exp (Real.exp (-β * t)) by ring,
    Real.sqrt_mul (div_nonneg hβ.le (Real.exp_pos 1).le), sqrt_exp_eq]
  congr 2
  ring

/-- For every $\beta > 0$, the Mallows naive score strictly exceeds $\sqrt{\beta / e}$. -/
theorem sqrt_div_exp_lt_variationalScoreU_mallows {β : ℝ} (hβ : 0 < β) :
    Real.sqrt (β / Real.exp 1) <
      variationalScoreU (fun t ↦ Real.exp (-β * t)) (naiveCurveU (fun t ↦ Real.exp (-β * t))) := by
  rw [variationalScoreU_mallows_naiveCurve hβ]
  have hsqrt_pos : 0 < Real.sqrt (β / Real.exp 1) :=
    Real.sqrt_pos.mpr (div_pos hβ (Real.exp_pos 1))
  have hc_gt : 1 < Real.exp ((1 / 2 : ℝ) * Real.exp (-β)) :=
    Real.one_lt_exp_iff.mpr (by positivity)
  have hint_ge : Real.exp ((1 / 2 : ℝ) * Real.exp (-β)) ≤
      ∫ t in (0 : ℝ)..1, Real.exp ((1 / 2 : ℝ) * Real.exp (-β * t)) := by
    have hconst : Real.exp ((1 / 2 : ℝ) * Real.exp (-β)) =
        ∫ _t in (0 : ℝ)..1, Real.exp ((1 / 2 : ℝ) * Real.exp (-β)) := by simp
    rw [hconst]
    refine intervalIntegral.integral_mono_on zero_le_one
      (Continuous.intervalIntegrable (by fun_prop) 0 1)
      (Continuous.intervalIntegrable (by fun_prop) 0 1) fun t ht ↦ ?_
    refine Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num))
    nlinarith [ht.2]
  have hint_gt : 1 < ∫ t in (0 : ℝ)..1, Real.exp ((1 / 2 : ℝ) * Real.exp (-β * t)) :=
    hc_gt.trans_le hint_ge
  calc
    Real.sqrt (β / Real.exp 1) = Real.sqrt (β / Real.exp 1) * 1 := (mul_one _).symm
    _ < Real.sqrt (β / Real.exp 1) *
        ∫ t in (0 : ℝ)..1, Real.exp ((1 / 2 : ℝ) * Real.exp (-β * t)) :=
      mul_lt_mul_of_pos_left hint_gt hsqrt_pos

private lemma ae_hasDerivAt_of_isRightContNonnegCurve {u : ℝ → ℝ}
    (hu : IsRightContNonnegCurve u) :
    ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) 1), HasDerivAt u (deriv u t) t ∧ 0 ≤ deriv u t := by
  obtain ⟨hu_mono, _, _⟩ := (isRightContNonnegCurve_iff u).mp hu
  let s : ℕ → Set ℝ := fun n ↦ Ioo (0 : ℝ) (1 - 1 / ((n : ℝ) + 2))
  have hunion : ⋃ n : ℕ, s n = Ioo (0 : ℝ) 1 := by
    ext t
    simp only [mem_iUnion, mem_Ioo, s]
    refine ⟨fun ⟨n, h1, h2⟩ ↦ ⟨h1, by linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 2) by positivity]⟩,
      fun ⟨ht0, ht1⟩ ↦ ?_⟩
    obtain ⟨n, hn⟩ := exists_nat_gt (1 - t)⁻¹
    refine ⟨n, ht0, ?_⟩
    have h1t : 0 < 1 - t := sub_pos.mpr ht1
    have hlt : 1 / ((n : ℝ) + 2) < 1 - t := by
      rw [div_lt_iff₀ (by positivity)]
      calc
        (1 : ℝ) = (1 - t) * (1 - t)⁻¹ := (mul_inv_cancel₀ h1t.ne').symm
        _ < (1 - t) * ((n : ℝ) + 2) := mul_lt_mul_of_pos_left (by linarith) h1t
    linarith
  rw [← hunion, ae_restrict_iUnion_iff]
  intro n
  have hle : (0 : ℝ) ≤ 1 - 1 / ((n : ℝ) + 2) := by
    have h1 := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2)
      (by linarith [Nat.cast_nonneg (α := ℝ) n] : (2 : ℝ) ≤ (n : ℝ) + 2)
    linarith
  have hsub : Icc (0 : ℝ) (1 - 1 / ((n : ℝ) + 2)) ⊆ Ico 0 1 := fun t ht ↦
    ⟨ht.1, by linarith [ht.2, show (0 : ℝ) < 1 / ((n : ℝ) + 2) by positivity]⟩
  exact PaperLib.MonotoneOn.ae_hasDerivAt_Ioo (hu_mono.mono hsub) hle

private lemma sqrt_le_add_one {x : ℝ} (hx : 0 ≤ x) : Real.sqrt x ≤ x + 1 := by
  rcases le_total x 1 with hle | hge
  · exact (Real.sqrt_le_sqrt hle).trans (by rw [Real.sqrt_one]; linarith)
  · have hsq : x ≤ x ^ 2 := by nlinarith
    have h1 : Real.sqrt x ≤ x := (Real.sqrt_le_sqrt hsq).trans (by rw [Real.sqrt_sq hx])
    linarith

private lemma lintegral_scoreU_mallows_le {β : ℝ} (hβ : 0 < β) {u : ℝ → ℝ}
    (hu : IsRightContNonnegCurve u) :
    ∫⁻ t in Ioo (0 : ℝ) 1,
      ENNReal.ofReal (Real.sqrt (Real.exp (-β * t) * deriv u t *
        Real.exp (-Real.exp (-β * t) * u t))) ≤ ENNReal.ofReal (Real.exp β + 1) := by
  obtain ⟨hu_mono, hu_nn, _⟩ := (isRightContNonnegCurve_iff u).mp hu
  let f : ℝ → ℝ := fun t ↦ Real.exp (-β * t)
  let lam : ℝ := Real.exp (-β)
  have hlam_pos : 0 < lam := Real.exp_pos _
  let g : ℝ → ℝ := fun t ↦ if t < 1 then -Real.exp (-lam * u t) else 0
  have hg_mono : MonotoneOn g (Icc 0 1) := by
    intro s hs t ht hst
    dsimp only [g]
    split_ifs with hs1 ht1 ht1
    · exact neg_le_neg (Real.exp_le_exp.mpr
        (by nlinarith [hu_mono ⟨hs.1, hs1⟩ ⟨ht.1, ht1⟩ hst]))
    · exact neg_nonpos.mpr (Real.exp_pos _).le
    · linarith
    · exact le_rfl
  have hg_clamped_mono : Monotone (fun t : ℝ ↦ g (max 0 (min t 1))) := fun s t hst ↦
    hg_mono ⟨le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩
      ⟨le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩
      (max_le_max_left 0 (min_le_min_right 1 hst))
  have hae_deriv : ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) 1),
      deriv g t = lam * deriv u t * Real.exp (-lam * u t) ∧ 0 ≤ deriv u t := by
    filter_upwards [ae_hasDerivAt_of_isRightContNonnegCurve hu,
      ae_restrict_mem measurableSet_Ioo] with t ht_deriv ht_mem
    have heq : g =ᶠ[𝓝 t] fun s ↦ -Real.exp (-lam * u s) := by
      filter_upwards [Iio_mem_nhds ht_mem.2] with s hs
      exact ite_eq_left hs
    have hd_neg : HasDerivAt (fun s ↦ -Real.exp (-lam * u s))
        (-((Real.exp (-lam * u t)) * (-lam * deriv u t))) t :=
      ((ht_deriv.1.const_mul (-lam)).exp).neg
    have hd_g : HasDerivAt g (lam * deriv u t * Real.exp (-lam * u t)) t := by
      convert hd_neg.congr_of_eventuallyEq heq using 1
      ring
    exact ⟨hd_g.deriv, ht_deriv.2⟩
  have hae_bound : ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) 1),
      Real.sqrt (f t * deriv u t * Real.exp (-f t * u t)) ≤ Real.exp β * deriv g t + 1 := by
    filter_upwards [hae_deriv, ae_restrict_mem measurableSet_Ioo] with t ⟨hdg, hdu⟩ ht_mem
    have hu_t : 0 ≤ u t := hu_nn t ⟨ht_mem.1.le, ht_mem.2⟩
    have hf_le_one : f t ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [ht_mem.1])
    have hlam_le_f : lam ≤ f t := Real.exp_le_exp.mpr (by nlinarith [ht_mem.2])
    have hprod_le : f t * deriv u t * Real.exp (-f t * u t) ≤
        deriv u t * Real.exp (-lam * u t) := by
      have hexp_le : Real.exp (-f t * u t) ≤ Real.exp (-lam * u t) :=
        Real.exp_le_exp.mpr (by nlinarith)
      calc
        f t * deriv u t * Real.exp (-f t * u t)
          ≤ 1 * deriv u t * Real.exp (-lam * u t) := by
            have h1 : f t * deriv u t ≤ 1 * deriv u t :=
              mul_le_mul_of_nonneg_right hf_le_one hdu
            exact mul_le_mul h1 hexp_le (Real.exp_pos _).le (by linarith)
        _ = deriv u t * Real.exp (-lam * u t) := by ring
    have hmul_eq : Real.exp β * deriv g t = deriv u t * Real.exp (-lam * u t) := by
      rw [hdg]
      have hinv : Real.exp β * lam = 1 := by
        dsimp only [lam]
        rw [← Real.exp_add]
        simp
      calc
        Real.exp β * (lam * deriv u t * Real.exp (-lam * u t))
          = (Real.exp β * lam) * (deriv u t * Real.exp (-lam * u t)) := by ring
        _ = deriv u t * Real.exp (-lam * u t) := by rw [hinv, one_mul]
    have hnn : 0 ≤ Real.exp β * deriv g t := by
      rw [hmul_eq]
      exact mul_nonneg hdu (Real.exp_pos _).le
    calc
      Real.sqrt (f t * deriv u t * Real.exp (-f t * u t))
        ≤ Real.sqrt (Real.exp β * deriv g t) := by
          rw [hmul_eq]
          exact Real.sqrt_le_sqrt hprod_le
      _ ≤ Real.exp β * deriv g t + 1 := sqrt_le_add_one hnn
  have hu_aem : AEMeasurable u (volume.restrict (Ioo (0 : ℝ) 1)) := by
    let uMeas : ℝ → ℝ := fun t ↦ -Real.exp β * Real.log (-g (max 0 (min t 1)))
    have hmeas : Measurable uMeas :=
      measurable_const.mul (hg_clamped_mono.measurable.neg.log)
    refine hmeas.aemeasurable.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    dsimp only [uMeas]
    rw [min_eq_left ht.2.le, max_eq_right ht.1.le]
    dsimp only [g]
    rw [ite_eq_left ht.2, neg_neg, Real.log_exp]
    have hinv : Real.exp β * lam = 1 := by
      dsimp only [lam]
      rw [← Real.exp_add]
      simp
    calc
      -Real.exp β * (-lam * u t) = (Real.exp β * lam) * u t := by ring
      _ = u t := by rw [hinv, one_mul]
  have hint_dom : IntegrableOn (fun t ↦ Real.exp β * deriv g t + 1) (Ioo (0 : ℝ) 1) :=
    ((PaperLib.MonotoneOn.integrableOn_deriv_Ioo hg_mono zero_le_one).const_mul (Real.exp β)).add
      (integrableOn_const (C := (1 : ℝ)) (hs := measure_Ioo_lt_top.ne))
  have hint_lhs : IntegrableOn
      (fun t ↦ Real.sqrt (f t * deriv u t * Real.exp (-f t * u t))) (Ioo (0 : ℝ) 1) := by
    have hf_meas : Measurable f := by fun_prop
    have haesm : AEStronglyMeasurable
        (fun t ↦ Real.sqrt (f t * deriv u t * Real.exp (-f t * u t)))
        (volume.restrict (Ioo (0 : ℝ) 1)) := by
      have hae_arg : AEMeasurable (fun t ↦ f t * deriv u t * Real.exp (-f t * u t))
          (volume.restrict (Ioo (0 : ℝ) 1)) :=
        ((hf_meas.aemeasurable.mul (measurable_deriv u).aemeasurable).mul
          ((hf_meas.neg.aemeasurable.mul hu_aem).exp))
      exact (Real.continuous_sqrt.measurable.comp_aemeasurable hae_arg).aestronglyMeasurable
    refine Integrable.mono' hint_dom haesm ?_
    filter_upwards [hae_bound] with t ht
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact ht
  have hg_sub : g 1 - g 0 ≤ 1 := by
    dsimp only [g]
    rw [ite_eq_right (lt_irrefl 1), ite_eq_left zero_lt_one, zero_sub, neg_neg]
    exact Real.exp_le_one_iff.mpr (by nlinarith [hu_nn 0 ⟨le_rfl, zero_lt_one⟩])
  have hint_le : ∫ t in Ioo (0 : ℝ) 1, Real.sqrt (f t * deriv u t * Real.exp (-f t * u t)) ≤
      Real.exp β + 1 := by
    calc
      ∫ t in Ioo (0 : ℝ) 1, Real.sqrt (f t * deriv u t * Real.exp (-f t * u t))
        ≤ ∫ t in Ioo (0 : ℝ) 1, (Real.exp β * deriv g t + 1) :=
          integral_mono_ae hint_lhs hint_dom hae_bound
      _ = Real.exp β * (∫ t in Ioo (0 : ℝ) 1, deriv g t) + 1 := by
          rw [integral_add
              ((PaperLib.MonotoneOn.integrableOn_deriv_Ioo hg_mono zero_le_one).const_mul
                (Real.exp β))
              (integrableOn_const (C := (1 : ℝ)) (hs := measure_Ioo_lt_top.ne)),
            integral_const_mul, setIntegral_const, smul_eq_mul, mul_one, Measure.real,
            Real.volume_Ioo, sub_zero, ENNReal.ofReal_one, ENNReal.toReal_one]
      _ = Real.exp β * (∫ t in (0 : ℝ)..1, deriv g t) + 1 := by
          rw [intervalIntegral.integral_of_le zero_le_one, setIntegral_congr_set Ioo_ae_eq_Ioc.symm]
      _ ≤ Real.exp β * (g 1 - g 0) + 1 := by
          have := PaperLib.MonotoneOn.intervalIntegral_deriv_le_sub hg_mono zero_le_one
          nlinarith [Real.exp_pos β]
      _ ≤ Real.exp β + 1 := by
          nlinarith [Real.exp_pos β]
  rw [← ofReal_integral_eq_lintegral_ofReal hint_lhs
    (Eventually.of_forall fun _ ↦ Real.sqrt_nonneg _)]
  exact ENNReal.ofReal_le_ofReal hint_le

/-- **Section 3.4 (Mallows constant bound)**: for every $\beta > 0$,
$\sqrt{\beta / e} < K(f_\beta)$. -/
theorem sqrt_div_exp_lt_variationalConst_mallows {β : ℝ} (hβ : 0 < β) :
    Real.sqrt (β / Real.exp 1) < variationalConst (fun t ↦ Real.exp (-β * t)) := by
  let f : ℝ → ℝ := fun t ↦ Real.exp (-β * t)
  have hf_c1 : ContDiffOn ℝ 1 f (Ico 0 1) := by fun_prop
  have hf_pos : ∀ t ∈ Ico (0 : ℝ) 1, 0 < f t := fun _ _ ↦ Real.exp_pos _
  have hf_anti : AntitoneOn f (Ico 0 1) := fun s _ t _ hst ↦
    Real.exp_le_exp.mpr (by nlinarith)
  have hfin : variationalConstENN (luceDensity f) 1 1 ≠ ⊤ := by
    rw [variationalConstENN_eq_iSup_scoreU hf_c1 hf_pos]
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top
      (iSup₂_le fun u hu ↦ lintegral_scoreU_mallows_le hβ hu)
  obtain ⟨hbdd, hEq⟩ := variationalConst_eq_sSup_scoreU hf_c1 hf_pos hfin
  rw [hEq]
  have hmem : variationalScoreU f (naiveCurveU f) ∈
      {v : ℝ | ∃ u : ℝ → ℝ, IsRightContNonnegCurve u ∧ v = variationalScoreU f u} :=
    ⟨naiveCurveU f, isRightContNonnegCurve_naiveCurveU hf_c1 hf_pos hf_anti, rfl⟩
  exact (sqrt_div_exp_lt_variationalScoreU_mallows hβ).trans_le (le_csSup hbdd hmem)

/-- **Section 3.4 (comparison with the Mueller–Starr constant $\mathcal{L}_\beta$)**:
for every $\beta \ge 7$, $\mathcal{L}_\beta < K(f_\beta)$, demonstrating in particular that the
Mallows-like Luce permuton and the Mallows permuton have different LIS constants. -/
theorem mallowsLISConst_lt_variationalConst_of_seven_le {β : ℝ} (hβ : 7 ≤ β) :
    mallowsLISConst β < variationalConst (fun t ↦ Real.exp (-β * t)) := by
  have hβ_pos : 0 < β := by linarith
  have hexp_gt_one : 1 < Real.exp β := Real.one_lt_exp_iff.mpr hβ_pos
  have harsinh_lt : Real.arsinh (Real.sqrt (Real.exp β - 1)) < Real.log 2 + β / 2 := by
    rw [Real.arsinh]
    have hsq : 1 + Real.sqrt (Real.exp β - 1) ^ 2 = Real.exp β := by
      rw [Real.sq_sqrt (by linarith)]
      ring
    rw [hsq]
    have hlt_sqrt : Real.sqrt (Real.exp β - 1) < Real.sqrt (Real.exp β) :=
      Real.sqrt_lt_sqrt (by linarith) (by linarith)
    have hsum_pos : 0 < Real.sqrt (Real.exp β - 1) + Real.sqrt (Real.exp β) := by
      have : 0 < Real.sqrt (Real.exp β) := Real.sqrt_pos.mpr (Real.exp_pos β)
      linarith [Real.sqrt_nonneg (Real.exp β - 1)]
    have hsum_lt : Real.sqrt (Real.exp β - 1) + Real.sqrt (Real.exp β) <
        2 * Real.exp (β / 2) := by
      rw [← sqrt_exp_eq β]
      linarith
    calc
      Real.log (Real.sqrt (Real.exp β - 1) + Real.sqrt (Real.exp β))
        < Real.log (2 * Real.exp (β / 2)) := Real.log_lt_log hsum_pos hsum_lt
      _ = Real.log 2 + β / 2 := by
        rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp]
  have hsqrt_e_lt : Real.sqrt (Real.exp 1) < (33 / 20 : ℝ) := by
    have he : Real.exp 1 < (33 / 20 : ℝ) ^ 2 := by
      have := Real.exp_one_lt_d9
      norm_num at this ⊢
      linarith
    have h1 := Real.sqrt_lt_sqrt (Real.exp_pos 1).le he
    rwa [Real.sqrt_sq (by norm_num)] at h1
  have hlog2_lt : Real.log 2 < (7 / 10 : ℝ) := by
    have := Real.log_two_lt_d9
    linarith
  have hdiv_lt : Real.log 2 + β / 2 < β / Real.sqrt (Real.exp 1) := by
    have h1 : Real.log 2 + β / 2 < β / (33 / 20 : ℝ) := by linarith
    have h2 : β / (33 / 20 : ℝ) < β / Real.sqrt (Real.exp 1) :=
      div_lt_div_of_pos_left hβ_pos (Real.sqrt_pos.mpr (Real.exp_pos 1)) hsqrt_e_lt
    exact h1.trans h2
  have hM_lt : mallowsLISConst β < Real.sqrt (β / Real.exp 1) := by
    rw [mallowsLISConst_def]
    have hsqrt_β_pos : 0 < Real.sqrt β := Real.sqrt_pos.mpr hβ_pos
    have hrhs : Real.sqrt (β / Real.exp 1) =
        (Real.sqrt β)⁻¹ * (β / Real.sqrt (Real.exp 1)) := by
      rw [Real.sqrt_div hβ_pos.le]
      have hsq : Real.sqrt β * Real.sqrt β = β := Real.mul_self_sqrt hβ_pos.le
      field_simp [hsqrt_β_pos.ne', (Real.sqrt_pos.mpr (Real.exp_pos 1)).ne']
      linarith
    rw [hrhs]
    exact mul_lt_mul_of_pos_left (harsinh_lt.trans hdiv_lt) (inv_pos.mpr hsqrt_β_pos)
  exact hM_lt.trans (sqrt_div_exp_lt_variationalConst_mallows hβ_pos)

end Papers.arxiv_2610_30382
