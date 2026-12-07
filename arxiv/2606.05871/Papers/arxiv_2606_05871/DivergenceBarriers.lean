module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ratan Bahadur Thapa, Ali Darijani, Jürgen
   Beyerer, Steffen Staab, "Compositional Boundaries for Density Fusion", arXiv:2606.05871 (v2),
   https://arxiv.org/abs/2606.05871, DOI: https://doi.org/10.1007/978-3-032-43514-9_9. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.FDivergence.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Topology.NhdsWithin
public import Papers.arxiv_2606_05871.Defs

import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Convex.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Decomposition.Lebesgue
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Analysis.Calculus.Taylor.Basic

/-!
# Local Square-Root Barriers for Smooth $f$-Divergences

Pairwise existence of segment-balancing roots for general continuous divergences and asymptotic
second-order analysis for smooth Csiszár / Ali–Silvey $f$-divergences on local probability density
perturbations $q_\varepsilon = p + \varepsilon h$.

## Main declarations

- `exists_segmentBalancing_of_continuous_div`: intermediate-value existence of an interior
  segment-balancing parameter $t^* \in (0, 1)$ for any divergence satisfying $D(p, q) = 0 \iff
  p = q$ and continuity along segments (`eq:phi`).
- `IsSmoothFDivergenceGen`: smoothness and strict local convexity conditions on an $f$-divergence
  generator ($f$ convex on $(0, \infty)$, $f(1) = f'(1) = 0$, $C^2$ at $1$, $f''(1) > 0$).
- `toReal_fDiv_densityMeasure`: finiteness and explicit Bochner integral representation
  $D_f(p \Vert q) = \int q \, f(p / q) \, \mathrm{d}\mu$ under uniform likelihood-ratio bounds.
- `qEps`, `pEpsSeg`: local perturbation $q_\varepsilon = p + \varepsilon h$ and segment
  $p_{\varepsilon, t} = [p, q_\varepsilon]_t$.
- `thm_f_local_square_root_exists`, `thm_f_local_square_root_tendsto`: existence of an interior
  $D_f$-balancing root $t_\varepsilon \in (0, 1)$ for small $\varepsilon > 0$ and convergence
  $t_\varepsilon \to \sqrt{b} / (\sqrt{a} + \sqrt{b})$ as $\varepsilon \downarrow 0$
  (`thm:f-local-square-root`).

## Source correspondence

- `main.tex`, Section 4 (`sec:divergence`), Equation `(eq:phi)`, Equation `(eq:f-divergence)`, and
  Theorem `\ref{thm:f-local-square-root}` (`eq:f-balance-local`, `eq:sqrt-local-limit`).
- `main.tex`, Appendix `app:proofs`, Proof of Theorem `\ref{thm:f-local-square-root}`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_05871

open Filter MeasureTheory
open scoped ENNReal Topology

section GeneralDivergenceBalance

/-- Pairwise intermediate-value existence of an interior segment-balancing root (`eq:phi`): if
$D(p, q) = 0 \iff p = q$, $p_a \ne p_b$, and $t \mapsto D(p_a, [p_a, p_b]_t)$ and
$t \mapsto D(p_b, [p_a, p_b]_t)$ are finite and continuous on $[0, 1]$, then there exists
$t^* \in (0, 1)$ balancing $w_a D(p_a, [p_a, p_b]_{t^*}) = w_b D(p_b, [p_a, p_b]_{t^*})$. -/
theorem exists_segmentBalancing_of_continuous_div {E : Type*} [AddCommGroup E] [Module ℝ E]
    {D : E → E → ℝ≥0∞} (hsep : ∀ p q : E, D p q = 0 ↔ p = q)
    {wa wb : ℝ} (hwa : 0 < wa) (hwb : 0 < wb) {pa pb : E} (hne : pa ≠ pb)
    (hfin_a : ∀ t ∈ Set.Icc (0 : ℝ) 1, D pa (segment pa pb t) ≠ ⊤)
    (hfin_b : ∀ t ∈ Set.Icc (0 : ℝ) 1, D pb (segment pa pb t) ≠ ⊤)
    (hcont_a : ContinuousOn (fun t ↦ (D pa (segment pa pb t)).toReal) (Set.Icc 0 1))
    (hcont_b : ContinuousOn (fun t ↦ (D pb (segment pa pb t)).toReal) (Set.Icc 0 1)) :
    ∃ t ∈ Set.Ioo (0 : ℝ) 1, IsSegmentBalancing D wa wb pa pb t := by
  let Φ : ℝ → ℝ := fun t ↦
    wa * (D pa (segment pa pb t)).toReal - wb * (D pb (segment pa pb t)).toReal
  have hDa_pos : 0 < (D pa pb).toReal := by
    refine ENNReal.toReal_pos ?_ (by simpa using hfin_a 1 ⟨zero_le_one, le_rfl⟩)
    intro h0
    exact hne ((hsep pa pb).mp h0)
  have hDb_pos : 0 < (D pb pa).toReal := by
    refine ENNReal.toReal_pos ?_ (by simpa using hfin_b 0 ⟨le_rfl, zero_le_one⟩)
    intro h0
    exact hne ((hsep pb pa).mp h0).symm
  have hΦ0 : Φ 0 < 0 := by
    dsimp [Φ]
    rw [segment_zero, (hsep pa pa).mpr rfl, ENNReal.toReal_zero, mul_zero, zero_sub]
    exact neg_lt_zero.mpr (mul_pos hwb hDb_pos)
  have hΦ1 : 0 < Φ 1 := by
    dsimp [Φ]
    rw [segment_one, (hsep pb pb).mpr rfl, ENNReal.toReal_zero, mul_zero, sub_zero]
    exact mul_pos hwa hDa_pos
  have hcont_Φ : ContinuousOn Φ (Set.Icc 0 1) :=
    (continuousOn_const.mul hcont_a).sub (continuousOn_const.mul hcont_b)
  obtain ⟨t, ht_ioo, ht_zero⟩ :=
    intermediate_value_Ioo (zero_le_one : (0 : ℝ) ≤ 1) hcont_Φ ⟨hΦ0, hΦ1⟩
  have ht_icc : t ∈ Set.Icc (0 : ℝ) 1 := Set.Ioo_subset_Icc_self ht_ioo
  refine ⟨t, ht_ioo, (isSegmentBalancing_iff D wa wb pa pb t).mpr
    ⟨ht_icc, hfin_a t ht_icc, hfin_b t ht_icc, ?_⟩⟩
  have heq : wa * (D pa (segment pa pb t)).toReal = wb * (D pb (segment pa pb t)).toReal :=
    sub_eq_zero.mp ht_zero
  have hof := congrArg ENNReal.ofReal heq
  rwa [ENNReal.ofReal_mul hwa.le, ENNReal.ofReal_mul hwb.le,
    ENNReal.ofReal_toReal (hfin_a t ht_icc), ENNReal.ofReal_toReal (hfin_b t ht_icc)] at hof

end GeneralDivergenceBalance

section SmoothGenerator

/-- A smooth $f$-divergence generator: convex on `(0, ∞)`, normalized by `f 1 = 0` and
`deriv f 1 = 0`, twice continuously differentiable at `1`, and strictly curved with
`0 < deriv (deriv f) 1`. -/
def IsSmoothFDivergenceGen (f : ℝ → ℝ) : Prop :=
  ConvexOn ℝ (Set.Ioi 0) f ∧ f 1 = 0 ∧ deriv f 1 = 0 ∧ ContDiffAt ℝ 2 f 1 ∧
    0 < deriv (deriv f) 1

/-- Definitional characterization of `IsSmoothFDivergenceGen`. -/
@[simp] theorem isSmoothFDivergenceGen_iff (f : ℝ → ℝ) :
    IsSmoothFDivergenceGen f ↔ ConvexOn ℝ (Set.Ioi 0) f ∧ f 1 = 0 ∧ deriv f 1 = 0 ∧
      ContDiffAt ℝ 2 f 1 ∧ 0 < deriv (deriv f) 1 := Iff.rfl

/-- A smooth $f$-divergence generator is nonnegative on `(0, ∞)`. -/
theorem IsSmoothFDivergenceGen.nonneg {f : ℝ → ℝ} (hf : IsSmoothFDivergenceGen f)
    {t : ℝ} (ht : 0 < t) : 0 ≤ f t := by
  have hdiff : DifferentiableAt ℝ f 1 := hf.2.2.2.1.differentiableAt (by norm_num)
  have hld : derivWithin f (Set.Iio 1) 1 = 0 := by
    rw [(hdiff.hasDerivAt.hasDerivWithinAt).derivWithin (uniqueDiffWithinAt_Iio 1), hf.2.2.1]
  have hmin : f 1 ≤ f t := hf.1.isMinOn_of_leftDeriv_eq_zero (by simp) hld ht
  rwa [hf.2.1] at hmin

/-- Uniform second-order Taylor remainder bound around `1` for a smooth $f$-divergence
generator. -/
theorem IsSmoothFDivergenceGen.taylor_bound {f : ℝ → ℝ} (hf : IsSmoothFDivergenceGen f)
    {η : ℝ} (hη : 0 < η) : ∃ δ > 0, ∀ y : ℝ, |y - 1| < δ →
      |f y - (deriv (deriv f) 1 / 2) * (y - 1) ^ 2| ≤ η * (y - 1) ^ 2 := by
  obtain ⟨r₀, hr₀_pos, hr₀⟩ := Metric.eventually_nhds_iff.mp (hf.2.2.2.1.eventually (by decide))
  let r : ℝ := r₀ / 2; have hr_pos : 0 < r := half_pos hr₀_pos
  have hcd : ∀ z ∈ Set.Icc (1 - r) (1 + r), ContDiffAt ℝ 2 f z := fun z hz ↦ by
    apply hr₀; rw [Real.dist_eq, abs_lt]; dsimp [r] at hz
    exact ⟨by linarith [hz.1], by linarith [hz.2]⟩
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := TauCeti.exists_pos_forall_abs_sub_taylorWithinEval_two_le hcd hη
  refine ⟨min r δ₁, lt_min hr_pos hδ₁_pos, fun y hy ↦ ?_⟩
  have hy_r : |y - 1| < r := lt_of_lt_of_le hy (min_le_left _ _)
  have hy_mem : y ∈ Set.Icc (1 - r) (1 + r) := by
    rw [abs_lt] at hy_r; exact ⟨by linarith, by linarith⟩
  have hbound := hδ₁ 1 ⟨by linarith, by linarith⟩ y hy_mem (lt_of_lt_of_le hy (min_le_right _ _))
  rw [TauCeti.taylorWithinEval_univ_two, hf.2.1, hf.2.2.1] at hbound; convert hbound using 2; ring

private lemma integrable_mul_f_div {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f : ℝ → ℝ} (hf : IsSmoothFDivergenceGen f) {p q : Ω → ℝ}
    (hp : IsPDF μ p) (hq : IsPosPDF μ q) {c C : ℝ} (hc_pos : 0 < c)
    (hbd : ∀ᵐ x ∂μ, c ≤ p x / q x ∧ p x / q x ≤ C) :
    Integrable (fun x ↦ q x * f (p x / q x)) μ := by
  obtain ⟨hp_meas, _, _⟩ := (isPDF_iff μ p).mp hp
  obtain ⟨hq_meas, hq_pos, _⟩ := (isPosPDF_iff μ q).mp hq
  have hf_cont : ContinuousOn f (Set.Ioi 0) := by simpa using hf.1.continuousOn_interior
  have hf_meas : Measurable ((Set.Ioi (0 : ℝ)).piecewise f 0) :=
    hf_cont.measurable_piecewise continuousOn_const measurableSet_Ioi
  have haesm : AEStronglyMeasurable (fun x ↦ q x * f (p x / q x)) μ :=
    (hq_meas.mul (hf_meas.comp_aemeasurable
      (hp_meas.aemeasurable.div hq_meas.aemeasurable)).aestronglyMeasurable).congr
      (hbd.mono fun x ⟨hcx, _⟩ ↦ by
        simp only [Pi.mul_apply, Function.comp_apply, Pi.div_apply]
        rw [Set.piecewise_eq_of_mem _ _ _ (lt_of_lt_of_le hc_pos hcx)])
  by_cases hne : (Set.Icc c C).Nonempty
  · obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (hf_cont.mono fun y hy ↦ lt_of_lt_of_le hc_pos hy.1)
    refine (hq.isPDF.integrable.const_mul (max M 0)).mono' haesm ?_
    filter_upwards [hq_pos, hbd] with x hqx ⟨hcx, hCx⟩
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos hqx, mul_comm]
    exact mul_le_mul_of_nonneg_right ((hM (p x / q x) ⟨hcx, hCx⟩).trans (le_max_left M 0)) hqx.le
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    refine (integrable_zero Ω ℝ μ).congr (hbd.mono fun x hx ↦ ?_)
    have hmem : p x / q x ∈ Set.Icc c C := hx; rw [hne] at hmem; exact False.elim hmem

/-- Under uniform positive lower and upper bounds on `p / q`, `InformationTheory.fDiv` between
`densityMeasure μ p` and `densityMeasure μ q` is finite and equals `∫ x, q x * f (p x / q x) ∂μ`.
-/
theorem toReal_fDiv_densityMeasure {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f : ℝ → ℝ} (hf : IsSmoothFDivergenceGen f) {p q : Ω → ℝ} (hp : IsPDF μ p) (hq : IsPosPDF μ q)
    (hbd : ∃ c C : ℝ, 0 < c ∧ ∀ᵐ x ∂μ, c ≤ p x / q x ∧ p x / q x ≤ C) :
    InformationTheory.fDiv f (densityMeasure μ p) (densityMeasure μ q) ≠ ⊤ ∧
      (InformationTheory.fDiv f (densityMeasure μ p) (densityMeasure μ q)).toReal =
        ∫ x, q x * f (p x / q x) ∂μ := by
  obtain ⟨c, C, hc_pos, hbd⟩ := hbd; obtain ⟨hp_meas, hp_nn, _⟩ := (isPDF_iff μ p).mp hp
  obtain ⟨hq_meas, hq_pos, _⟩ := (isPosPDF_iff μ q).mp hq
  have := hp.isProbabilityMeasure_densityMeasure
  have := hq.isPDF.isProbabilityMeasure_densityMeasure
  have hPQ : densityMeasure μ p ≪ densityMeasure μ q :=
    densityMeasure_absolutelyContinuous_of_pos hq_meas.aemeasurable hq_pos
  have ha0 : ∀ t > 0, (0 : ℝ) * (t - 1) ≤ f t := fun t ht ↦ by simpa using hf.nonneg ht
  have hratio_meas : AEMeasurable (fun x ↦ ENNReal.ofReal (p x / q x)) μ :=
    ENNReal.measurable_ofReal.comp_aemeasurable (hp_meas.aemeasurable.div hq_meas.aemeasurable)
  have hq_enn_meas : AEMeasurable (fun x ↦ ENNReal.ofReal (q x)) μ :=
    ENNReal.measurable_ofReal.comp_aemeasurable hq_meas.aemeasurable
  have hP_eq : densityMeasure μ p =
      (densityMeasure μ q).withDensity (fun x ↦ ENNReal.ofReal (p x / q x)) := by
    rw [densityMeasure_def, densityMeasure_def,
      ← MeasureTheory.withDensity_mul₀ hq_enn_meas hratio_meas]
    refine withDensity_congr_ae ?_; filter_upwards [hp_nn, hq_pos] with x _ hqx
    simp only [Pi.mul_apply]; rw [← ENNReal.ofReal_mul hqx.le, mul_div_cancel₀ _ hqx.ne']
  have hrn : (densityMeasure μ p).rnDeriv (densityMeasure μ q) =ᵐ[densityMeasure μ q]
      fun x ↦ ENNReal.ofReal (p x / q x) := by
    conv_lhs => rw [hP_eq]
    exact Measure.rnDeriv_withDensity₀ _
      (hratio_meas.mono_ac (densityMeasure_absolutelyContinuous μ q))
  have hsh_meas : AEMeasurable
      (fun x ↦ InformationTheory.fDivShifted f 0 (ENNReal.ofReal (p x / q x)).toReal) μ :=
    (InformationTheory.measurable_fDivShifted hf.1 0).comp_aemeasurable hratio_meas.ennreal_toReal
  have hlint_eq : InformationTheory.fDiv f (densityMeasure μ p) (densityMeasure μ q) =
      ∫⁻ x, ENNReal.ofReal (q x * f (p x / q x)) ∂μ := by
    rw [InformationTheory.fDiv_eq_lintegral_of_subgrad hf.1 hf.2.1 ha0 hPQ,
      lintegral_congr_ae
        (hrn.mono fun x hx ↦ congrArg (fun z ↦ InformationTheory.fDivShifted f 0 z.toReal) hx),
      densityMeasure_def, lintegral_withDensity_eq_lintegral_mul₀ hq_enn_meas hsh_meas]
    refine lintegral_congr_ae ?_; filter_upwards [hq_pos, hbd] with x hqx ⟨hcx, _⟩
    have hpos_r : 0 < p x / q x := lt_of_lt_of_le hc_pos hcx
    simp only [Pi.mul_apply, ENNReal.toReal_ofReal hpos_r.le]
    rw [InformationTheory.fDivShifted_of_pos f 0 hpos_r, zero_mul, sub_zero,
      ← ENNReal.ofReal_mul hqx.le]
  have hint_fn := integrable_mul_f_div hf hp hq hc_pos hbd
  have hnonneg : ∀ᵐ x ∂μ, 0 ≤ q x * f (p x / q x) := by
    filter_upwards [hq_pos, hbd] with x hqx ⟨hcx, _⟩
    exact mul_nonneg hqx.le (hf.nonneg (lt_of_lt_of_le hc_pos hcx))
  rw [hlint_eq, ← ofReal_integral_eq_lintegral_ofReal hint_fn hnonneg]
  exact ⟨ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal (integral_nonneg_of_ae hnonneg)⟩

end SmoothGenerator

section LocalPerturbations

/-- Additive local perturbation $q_\varepsilon(x) = p(x) + \varepsilon h(x)$. -/
@[expose] def qEps {Ω : Type*} (p h : Ω → ℝ) (ε : ℝ) (x : Ω) : ℝ := p x + ε * h x

/-- Definitional unfolding of `qEps`. -/
theorem qEps_def {Ω : Type*} (p h : Ω → ℝ) (ε : ℝ) : qEps p h ε = fun x ↦ p x + ε * h x := rfl

/-- Pointwise evaluation of `qEps`. -/
@[simp] theorem qEps_apply {Ω : Type*} (p h : Ω → ℝ) (ε : ℝ) (x : Ω) :
    qEps p h ε x = p x + ε * h x := rfl

/-- At `ε = 0`, `qEps p h 0` reduces to `p`. -/
@[simp] theorem qEps_zero {Ω : Type*} (p h : Ω → ℝ) : qEps p h 0 = p := by ext x; simp

/-- Along the zero perturbation `h = 0`, `qEps p 0 ε` equals `p`. -/
@[simp] theorem qEps_pert_zero {Ω : Type*} (p : Ω → ℝ) (ε : ℝ) : qEps p 0 ε = p := by ext x; simp

/-- Segment point $p_{\varepsilon, t} = [p, q_\varepsilon]_t = p + t \varepsilon h$. -/
@[expose] def pEpsSeg {Ω : Type*} (p h : Ω → ℝ) (ε t : ℝ) : Ω → ℝ := segment p (qEps p h ε) t

/-- Definitional unfolding of `pEpsSeg`. -/
theorem pEpsSeg_def {Ω : Type*} (p h : Ω → ℝ) (ε t : ℝ) :
    pEpsSeg p h ε t = segment p (qEps p h ε) t := rfl

/-- Pointwise evaluation of `pEpsSeg`. -/
@[simp] theorem pEpsSeg_apply {Ω : Type*} (p h : Ω → ℝ) (ε t : ℝ) (x : Ω) :
    pEpsSeg p h ε t x = p x + t * ε * h x := by simp [pEpsSeg, segment_def]; ring

/-- `pEpsSeg p h ε t` is the local perturbation `qEps p (t • h) ε`. -/
theorem pEpsSeg_eq_qEps {Ω : Type*} (p h : Ω → ℝ) (ε t : ℝ) :
    pEpsSeg p h ε t = qEps p (t • h) ε := by ext x; simp; ring

/-- A convex segment between two local perturbations `qEps p u ε` and `qEps p v ε` is
`qEps p (segment u v t) ε`. -/
theorem segment_qEps_eq_qEps {Ω : Type*} (p u v : Ω → ℝ) (ε t : ℝ) :
    segment (qEps p u ε) (qEps p v ε) t = qEps p (segment u v t) ε := by
  ext x; simp [segment_def]; ring

private lemma qEps_sandwich_of_abs_div_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {p u : Ω → ℝ} (hp : IsPosPDF μ p) {M ε : ℝ}
    (hu_bd : ∀ᵐ x ∂μ, |u x / p x| ≤ M) (hε_nn : 0 ≤ ε) (hεM : ε * M ≤ 1 / 4) :
    ∀ᵐ x ∂μ, (3 / 4 : ℝ) * p x ≤ qEps p u ε x ∧ qEps p u ε x ≤ (5 / 4 : ℝ) * p x := by
  obtain ⟨_, hp_pos, _⟩ := (isPosPDF_iff μ p).mp hp; filter_upwards [hp_pos, hu_bd] with x hpx hux
  rw [abs_div, abs_of_pos hpx, div_le_iff₀ hpx] at hux; obtain ⟨hlow, hhigh⟩ := abs_le.mp hux
  have h1 := mul_le_mul_of_nonneg_left hlow hε_nn; have h2 := mul_le_mul_of_nonneg_left hhigh hε_nn
  have h3 := mul_le_mul_of_nonneg_right hεM hpx.le; simp only [qEps_apply]; constructor <;> linarith

private lemma isPosPDF_qEps {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {p u : Ω → ℝ} (hp : IsPosPDF μ p) (hu_meas : AEStronglyMeasurable u μ)
    (hu_int : ∫ x, u x ∂μ = 0) {M ε : ℝ}
    (hu_bd : ∀ᵐ x ∂μ, |u x / p x| ≤ M) (hε_nn : 0 ≤ ε) (hεM : ε * M ≤ 1 / 4) :
    IsPosPDF μ (qEps p u ε) := by
  obtain ⟨hp_meas, hp_pos, hp_int⟩ := (isPosPDF_iff μ p).mp hp
  have hsand := qEps_sandwich_of_abs_div_le hp hu_bd hε_nn hεM
  have hu_int' : Integrable (fun x ↦ ε * u x) μ := by
    refine (hp.isPDF.integrable.const_mul (1 / 4 : ℝ)).mono' (hu_meas.const_mul ε) ?_
    filter_upwards [hp_pos, hsand] with x hpx ⟨hlow, hhigh⟩
    simp only [qEps_apply] at hlow hhigh; rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith
  rw [isPosPDF_iff]; refine ⟨hp_meas.add (hu_meas.const_mul ε), ?_, ?_⟩
  · filter_upwards [hp_pos, hsand] with x hpx ⟨_, _⟩; linarith
  · rw [qEps_def, integral_add hp.isPDF.integrable hu_int', integral_const_mul, hp_int, hu_int,
      mul_zero, add_zero]

private lemma integrable_sq_div_of_abs_div_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {p u : Ω → ℝ} (hp : IsPosPDF μ p) (hu_meas : AEStronglyMeasurable u μ)
    {M : ℝ} (hM : 0 ≤ M) (hu_bd : ∀ᵐ x ∂μ, |u x / p x| ≤ M) :
    Integrable (fun x ↦ (u x) ^ 2 / p x) μ := by
  obtain ⟨hp_meas, hp_pos, _⟩ := (isPosPDF_iff μ p).mp hp
  refine (hp.isPDF.integrable.const_mul (M ^ 2)).mono'
    ((hu_meas.pow 2).aemeasurable.div hp_meas.aemeasurable).aestronglyMeasurable ?_
  filter_upwards [hp_pos, hu_bd] with x hpx hux
  rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (sq_nonneg _) hpx.le)]
  have hsq : (u x / p x) ^ 2 ≤ M ^ 2 := by rw [sq_le_sq, abs_of_nonneg hM]; exact hux
  rw [show (u x) ^ 2 / p x = (u x / p x) ^ 2 * p x by field_simp [hpx.ne']]
  exact mul_le_mul_of_nonneg_right hsq hpx.le

private lemma pointwise_taylor_ratio_bound {f : ℝ → ℝ}
    {px ux vx ε M η₁ κ δ : ℝ} (hpx : 0 < px) (hε_pos : 0 < ε) (hM : 0 ≤ M)
    (hη₁ : 0 < η₁) (hκ : 0 < κ) (hux : |ux / px| ≤ M) (hvx : |vx / px| ≤ M)
    (hεM : ε * M ≤ 1 / 4) (hε_delta : (8 / 3 : ℝ) * M * ε < δ)
    (hδ : ∀ y : ℝ, |y - 1| < δ → |f y - κ * (y - 1) ^ 2| ≤ η₁ * (y - 1) ^ 2) :
    |(px + ε * vx) * f ((px + ε * ux) / (px + ε * vx)) - κ * ε ^ 2 * ((ux - vx) ^ 2 / px)| ≤
      ((5 / 4 : ℝ) * (16 / 9 : ℝ) * (4 * M ^ 2) * η₁ +
        κ * (16 / 3 : ℝ) * M ^ 3 * ε) * ε ^ 2 * px := by
  set ut : ℝ := ux / px; set vt : ℝ := vx / px
  have huv_abs : |ut - vt| ≤ 2 * M := (abs_sub _ _).trans (by linarith)
  have huv_sq : (ut - vt) ^ 2 ≤ 4 * M ^ 2 := by
    have hsq : (ut - vt) ^ 2 ≤ (2 * M) ^ 2 := by
      rw [← sq_abs, sq_le_sq, abs_of_nonneg (abs_nonneg _),
        abs_of_nonneg (mul_nonneg (by norm_num) hM)]; exact huv_abs
    linarith [show (2 * M) ^ 2 = 4 * M ^ 2 by ring]
  have hden_ge : (3 / 4 : ℝ) ≤ 1 + ε * vt := by
    have := mul_le_mul_of_nonneg_left (abs_le.mp hvx).1 hε_pos.le; linarith
  have hden_le : 1 + ε * vt ≤ (5 / 4 : ℝ) := by
    have := mul_le_mul_of_nonneg_left (abs_le.mp hvx).2 hε_pos.le; linarith
  have hden_pos : 0 < 1 + ε * vt := by linarith
  set r : ℝ := (px + ε * ux) / (px + ε * vx)
  have hr_eq : r = (1 + ε * ut) / (1 + ε * vt) := by dsimp [r, ut, vt]; field_simp [hpx.ne']
  have hr_sub : r - 1 = ε * (ut - vt) / (1 + ε * vt) := by
    rw [hr_eq]; field_simp [hden_pos.ne']; ring
  have hr_abs : |r - 1| ≤ (4 / 3 : ℝ) * ε * |ut - vt| := by
    rw [hr_sub, abs_div, abs_mul, abs_of_pos hε_pos, abs_of_pos hden_pos, div_le_iff₀ hden_pos]
    linarith [mul_le_mul_of_nonneg_left hden_ge (show 0 ≤ ε * |ut - vt| by positivity)]
  have hr_lt_delta : |r - 1| < δ :=
    lt_of_le_of_lt (hr_abs.trans (by nlinarith [show (0 : ℝ) ≤ (4 / 3) * ε by positivity])) hε_delta
  have hr_sq : (r - 1) ^ 2 ≤ (16 / 9 : ℝ) * ε ^ 2 * (ut - vt) ^ 2 := by
    have h1 : (r - 1) ^ 2 ≤ ((4 / 3 : ℝ) * ε * |ut - vt|) ^ 2 := by
      rw [← sq_abs, sq_le_sq, abs_of_nonneg (abs_nonneg _),
        abs_of_nonneg (mul_nonneg (mul_nonneg (by norm_num) hε_pos.le) (abs_nonneg _))]
      exact hr_abs
    calc _ ≤ ((4 / 3 : ℝ) * ε * |ut - vt|) ^ 2 := h1
      _ = (16 / 9 : ℝ) * ε ^ 2 * (ut - vt) ^ 2 := by rw [mul_pow, mul_pow, sq_abs]; ring
  have hrem_id : (1 + ε * vt) * (r - 1) ^ 2 - ε ^ 2 * (ut - vt) ^ 2 =
      -(ε ^ 3 * vt * (ut - vt) ^ 2) / (1 + ε * vt) := by
    rw [hr_sub]; field_simp [hden_pos.ne']; ring
  have hrem_abs : |(1 + ε * vt) * (r - 1) ^ 2 - ε ^ 2 * (ut - vt) ^ 2| ≤
      (16 / 3 : ℝ) * M ^ 3 * ε ^ 3 := by
    rw [hrem_id, abs_div, abs_neg, abs_mul, abs_mul, abs_of_pos (pow_pos hε_pos 3),
      abs_sq, abs_of_pos hden_pos, div_le_iff₀ hden_pos]
    have hnum : ε ^ 3 * |vt| * (ut - vt) ^ 2 ≤ 4 * M ^ 3 * ε ^ 3 := by
      calc _ ≤ ε ^ 3 * M * (4 * M ^ 2) := by gcongr
        _ = 4 * M ^ 3 * ε ^ 3 := by ring
    have hden_mul := mul_le_mul_of_nonneg_left hden_ge (show 0 ≤ (16 / 3 : ℝ) * M ^ 3 * ε ^ 3 by
      positivity)
    linarith
  have hfact : (px + ε * vx) * f r - κ * ε ^ 2 * ((ux - vx) ^ 2 / px) =
      px * ((1 + ε * vt) * (f r - κ * (r - 1) ^ 2) +
        κ * ((1 + ε * vt) * (r - 1) ^ 2 - ε ^ 2 * (ut - vt) ^ 2)) := by
    have h1 : px + ε * vx = px * (1 + ε * vt) := by dsimp [vt]; field_simp [hpx.ne']
    have h2 : (ux - vx) ^ 2 / px = px * (ut - vt) ^ 2 := by dsimp [ut, vt]; field_simp [hpx.ne']
    rw [h1, h2]; ring
  rw [hfact, abs_mul, abs_of_pos hpx, mul_comm _ px]; refine mul_le_mul_of_nonneg_left ?_ hpx.le
  have htri : |(1 + ε * vt) * (f r - κ * (r - 1) ^ 2) +
      κ * ((1 + ε * vt) * (r - 1) ^ 2 - ε ^ 2 * (ut - vt) ^ 2)| ≤
      (1 + ε * vt) * |f r - κ * (r - 1) ^ 2| +
        κ * |(1 + ε * vt) * (r - 1) ^ 2 - ε ^ 2 * (ut - vt) ^ 2| := by
    refine (abs_add_le _ _).trans_eq ?_; rw [abs_mul, abs_mul, abs_of_pos hden_pos, abs_of_pos hκ]
  have htaylor := hδ r hr_lt_delta
  have ht1 : (1 + ε * vt) * |f r - κ * (r - 1) ^ 2| ≤
      (5 / 4 : ℝ) * (16 / 9 : ℝ) * (4 * M ^ 2) * η₁ * ε ^ 2 := by
    calc _ ≤ (5 / 4 : ℝ) * (η₁ * (r - 1) ^ 2) := by gcongr
      _ ≤ (5 / 4 : ℝ) * (η₁ * ((16 / 9 : ℝ) * ε ^ 2 * (ut - vt) ^ 2)) := by gcongr
      _ ≤ (5 / 4 : ℝ) * (η₁ * ((16 / 9 : ℝ) * ε ^ 2 * (4 * M ^ 2))) := by gcongr
      _ = (5 / 4 : ℝ) * (16 / 9 : ℝ) * (4 * M ^ 2) * η₁ * ε ^ 2 := by ring
  have ht2 : κ * |(1 + ε * vt) * (r - 1) ^ 2 - ε ^ 2 * (ut - vt) ^ 2| ≤
      κ * (16 / 3 : ℝ) * M ^ 3 * ε * ε ^ 2 := by
    calc _ ≤ κ * ((16 / 3 : ℝ) * M ^ 3 * ε ^ 3) := by gcongr
      _ = κ * (16 / 3 : ℝ) * M ^ 3 * ε * ε ^ 2 := by ring
  linarith [htri]

/-- Uniform second-order asymptotic bound for $D_f(p + \varepsilon u \Vert p + \varepsilon v)$
with respect to $\frac{f''(1)}{2} \varepsilon^2 \int (u - v)^2 / p \, \mathrm{d}\mu$. -/
theorem uniform_fDiv_qEps_bound {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f : ℝ → ℝ} (hf : IsSmoothFDivergenceGen f) {p : Ω → ℝ}
    (hp : IsPosPDF μ p) {M : ℝ} (hM : 0 ≤ M) {η : ℝ} (hη : 0 < η) :
    ∃ ε₀ > 0, ∀ ε ∈ Set.Ioo (0 : ℝ) ε₀, ∀ u v : Ω → ℝ,
      AEStronglyMeasurable u μ → AEStronglyMeasurable v μ → ∫ x, u x ∂μ = 0 → ∫ x, v x ∂μ = 0 →
      (∀ᵐ x ∂μ, |u x / p x| ≤ M) → (∀ᵐ x ∂μ, |v x / p x| ≤ M) →
        IsPosPDF μ (qEps p u ε) ∧ IsPosPDF μ (qEps p v ε) ∧
        InformationTheory.fDiv f (densityMeasure μ (qEps p u ε))
          (densityMeasure μ (qEps p v ε)) ≠ ⊤ ∧
        |(InformationTheory.fDiv f (densityMeasure μ (qEps p u ε))
          (densityMeasure μ (qEps p v ε))).toReal -
          (deriv (deriv f) 1 / 2) * ε ^ 2 * ∫ x, (u x - v x) ^ 2 / p x ∂μ| ≤ η * ε ^ 2 := by
  let κ : ℝ := deriv (deriv f) 1 / 2; have hκ : 0 < κ := half_pos hf.2.2.2.2
  let c₁ : ℝ := (5 / 4 : ℝ) * (16 / 9 : ℝ) * (4 * M ^ 2); let c₂ : ℝ := κ * (16 / 3 : ℝ) * M ^ 3
  have hc₁ : 0 ≤ c₁ := by dsimp [c₁]; positivity
  let η₁ : ℝ := η / (2 * c₁ + 1); have hη₁ : 0 < η₁ := div_pos hη (by linarith)
  obtain ⟨δ, hδ_pos, hδ⟩ := hf.taylor_bound hη₁
  let d₁ : ℝ := 4 * (M + 1); let d₂ : ℝ := (8 / 3 : ℝ) * M + 1; let d₃ : ℝ := 2 * c₂ + 1
  have hd₁ : 0 < d₁ := by dsimp [d₁]; linarith
  have hd₂ : 0 < d₂ := by dsimp [d₂]; linarith
  have hd₃ : 0 < d₃ := by dsimp [d₃]; positivity
  refine ⟨min (1 / d₁) (min (δ / d₂) (η / d₃)),
    lt_min (div_pos zero_lt_one hd₁) (lt_min (div_pos hδ_pos hd₂) (div_pos hη hd₃)), ?_⟩
  intro ε hε u v hu_meas hv_meas hu_int hv_int hu_bd hv_bd
  have hε_pos : 0 < ε := hε.1
  have hεM : ε * M ≤ 1 / 4 := by
    have hmul : ε * d₁ < 1 := (lt_div_iff₀ hd₁).mp (lt_of_lt_of_le hε.2 (min_le_left _ _))
    dsimp [d₁] at hmul; nlinarith
  have hε_delta : (8 / 3 : ℝ) * M * ε < δ := by
    have hmul : ε * d₂ < δ :=
      (lt_div_iff₀ hd₂).mp (lt_of_lt_of_le hε.2 ((min_le_right _ _).trans (min_le_left _ _)))
    dsimp [d₂] at hmul; nlinarith
  have hc₂_eps : c₂ * ε ≤ η / 2 := by
    have hmul : ε * d₃ < η :=
      (lt_div_iff₀ hd₃).mp (lt_of_lt_of_le hε.2 ((min_le_right _ _).trans (min_le_right _ _)))
    dsimp [d₃] at hmul; linarith
  have hc₁_η₁ : c₁ * η₁ ≤ η / 2 := by
    dsimp [η₁]; rw [mul_div_assoc', div_le_div_iff₀ (by linarith) zero_lt_two]; nlinarith
  have hpu := isPosPDF_qEps hp hu_meas hu_int hu_bd hε_pos.le hεM
  have hpv := isPosPDF_qEps hp hv_meas hv_int hv_bd hε_pos.le hεM
  obtain ⟨_, hp_pos, hp_int⟩ := (isPosPDF_iff μ p).mp hp
  have hratio_bd : ∀ᵐ x ∂μ, (3 / 5 : ℝ) ≤ qEps p u ε x / qEps p v ε x ∧
      qEps p u ε x / qEps p v ε x ≤ (5 / 3 : ℝ) := by
    filter_upwards [hp_pos, qEps_sandwich_of_abs_div_le hp hu_bd hε_pos.le hεM,
      qEps_sandwich_of_abs_div_le hp hv_bd hε_pos.le hεM] with x _ ⟨hu_lo, hu_hi⟩ ⟨hv_lo, hv_hi⟩
    have hqv_pos : 0 < qEps p v ε x := by linarith
    exact ⟨(le_div_iff₀ hqv_pos).mpr (by linarith), (div_le_iff₀ hqv_pos).mpr (by linarith)⟩
  obtain ⟨hne_top, htoReal⟩ :=
    toReal_fDiv_densityMeasure hf hpu.isPDF hpv ⟨3 / 5, 5 / 3, by norm_num, hratio_bd⟩
  refine ⟨hpu, hpv, hne_top, ?_⟩; rw [htoReal]
  have huv_bd : ∀ᵐ x ∂μ, |(u x - v x) / p x| ≤ 2 * M :=
    hu_bd.mp (hv_bd.mono fun x hvx hux ↦ by rw [sub_div]; exact (abs_sub _ _).trans (by linarith))
  have hint_sq : Integrable (fun x ↦ (u x - v x) ^ 2 / p x) μ :=
    integrable_sq_div_of_abs_div_le hp (hu_meas.sub hv_meas) (by positivity) huv_bd
  have hint1 := integrable_mul_f_div hf hpu.isPDF hpv (by norm_num) hratio_bd
  have hpt : ∀ᵐ x ∂μ, ‖qEps p v ε x * f (qEps p u ε x / qEps p v ε x) -
      κ * ε ^ 2 * ((u x - v x) ^ 2 / p x)‖ ≤ (η * ε ^ 2) * p x := by
    filter_upwards [hp_pos, hu_bd, hv_bd] with x hpx hux hvx
    rw [Real.norm_eq_abs]; simp only [qEps_apply]
    have hscalar := pointwise_taylor_ratio_bound hpx hε_pos hM hη₁ hκ hux hvx hεM hε_delta hδ
    have hmul : (c₁ * η₁ + c₂ * ε) * (ε ^ 2 * p x) ≤ η * (ε ^ 2 * p x) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    dsimp [c₁, c₂] at hmul; linarith
  have hint_diff := norm_integral_le_of_norm_le (hp.isPDF.integrable.const_mul (η * ε ^ 2)) hpt
  rwa [integral_sub hint1 (hint_sq.const_mul (κ * ε ^ 2)), integral_const_mul,
    integral_const_mul, hp_int, mul_one, Real.norm_eq_abs] at hint_diff

private lemma abs_segment_div_le {Ω : Type*} {p u v : Ω → ℝ} {M t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) {x : Ω} (hu : |u x / p x| ≤ M) (hv : |v x / p x| ≤ M) :
    |segment u v t x / p x| ≤ M := by
  simp only [segment_def, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_div, mul_div_assoc]
  calc |(1 - t) * (u x / p x) + t * (v x / p x)|
      ≤ |(1 - t) * (u x / p x)| + |t * (v x / p x)| := abs_add_le _ _
    _ = (1 - t) * |u x / p x| + t * |v x / p x| := by
          rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr ht1), abs_of_nonneg ht0]
    _ ≤ (1 - t) * M + t * M := by nlinarith
    _ = M := by ring

private lemma qEps_segment_props {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f : ℝ → ℝ} (hf : IsSmoothFDivergenceGen f) {p u v : Ω → ℝ} (hp : IsPosPDF μ p)
    (hu_meas : AEStronglyMeasurable u μ) (hv_meas : AEStronglyMeasurable v μ)
    (hu_int : ∫ x, u x ∂μ = 0) (hv_int : ∫ x, v x ∂μ = 0) {M ε t : ℝ}
    (hu_bd : ∀ᵐ x ∂μ, |u x / p x| ≤ M) (hv_bd : ∀ᵐ x ∂μ, |v x / p x| ≤ M)
    (hε_pos : 0 < ε) (hεM : ε * M ≤ 1 / 4) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    AEStronglyMeasurable (segment u v t) μ ∧ (∫ x, segment u v t x ∂μ = 0) ∧
    (∀ᵐ x ∂μ, |segment u v t x / p x| ≤ M) ∧ IsPosPDF μ (qEps p (segment u v t) ε) ∧
    (∀ᵐ x ∂μ, (3 / 5 : ℝ) ≤ qEps p u ε x / qEps p (segment u v t) ε x ∧
      qEps p u ε x / qEps p (segment u v t) ε x ≤ (5 / 3 : ℝ)) ∧
    InformationTheory.fDiv f (densityMeasure μ (qEps p u ε))
      (densityMeasure μ (segment (qEps p u ε) (qEps p v ε) t)) ≠ ⊤ ∧
    (InformationTheory.fDiv f (densityMeasure μ (qEps p u ε))
      (densityMeasure μ (segment (qEps p u ε) (qEps p v ε) t))).toReal =
      ∫ x, qEps p (segment u v t) ε x *
        f (qEps p u ε x / qEps p (segment u v t) ε x) ∂μ := by
  obtain ⟨_, hp_pos, _⟩ := (isPosPDF_iff μ p).mp hp
  have hpu := isPosPDF_qEps hp hu_meas hu_int hu_bd hε_pos.le hεM
  have hpv := isPosPDF_qEps hp hv_meas hv_int hv_bd hε_pos.le hεM
  have hw_meas : AEStronglyMeasurable (segment u v t) μ := by
    rw [segment_def]; exact (hu_meas.const_smul (1 - t)).add (hv_meas.const_smul t)
  have hw_int : ∫ x, segment u v t x ∂μ = 0 := by
    have h1 : Integrable u μ := by simpa [qEps_def, hε_pos.ne'] using
      (hpu.isPDF.integrable.sub hp.isPDF.integrable).const_mul ε⁻¹
    have h2 : Integrable v μ := by simpa [qEps_def, hε_pos.ne'] using
      (hpv.isPDF.integrable.sub hp.isPDF.integrable).const_mul ε⁻¹
    rw [segment_def]; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [integral_add (h1.const_mul (1 - t)) (h2.const_mul t),
      integral_const_mul, integral_const_mul, hu_int, hv_int]; ring
  have hw_bd : ∀ᵐ x ∂μ, |segment u v t x / p x| ≤ M :=
    hu_bd.mp (hv_bd.mono fun x hvx hux ↦ abs_segment_div_le ht0 ht1 hux hvx)
  have hpw := isPosPDF_qEps hp hw_meas hw_int hw_bd hε_pos.le hεM
  have hratio : ∀ᵐ x ∂μ, (3 / 5 : ℝ) ≤ qEps p u ε x / qEps p (segment u v t) ε x ∧
      qEps p u ε x / qEps p (segment u v t) ε x ≤ (5 / 3 : ℝ) := by
    filter_upwards [hp_pos, qEps_sandwich_of_abs_div_le hp hu_bd hε_pos.le hεM,
      qEps_sandwich_of_abs_div_le hp hw_bd hε_pos.le hεM] with x _ ⟨hu_lo, hu_hi⟩ ⟨hw_lo, hw_hi⟩
    have hqw_pos : 0 < qEps p (segment u v t) ε x := by linarith
    exact ⟨(le_div_iff₀ hqw_pos).mpr (by linarith), (div_le_iff₀ hqw_pos).mpr (by linarith)⟩
  obtain ⟨hne, htoR⟩ :=
    toReal_fDiv_densityMeasure hf hpu.isPDF hpw ⟨3 / 5, 5 / 3, by norm_num, hratio⟩
  rw [← segment_qEps_eq_qEps p u v ε t] at hne
  conv_lhs at htoR => rw [← segment_qEps_eq_qEps p u v ε t]
  exact ⟨hw_meas, hw_int, hw_bd, hpw, hratio, hne, htoR⟩

private lemma continuousOn_toReal_fDiv_segment {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f : ℝ → ℝ} (hf : IsSmoothFDivergenceGen f) {p u v : Ω → ℝ}
    (hp : IsPosPDF μ p) (hu_meas : AEStronglyMeasurable u μ) (hv_meas : AEStronglyMeasurable v μ)
    (hu_int : ∫ x, u x ∂μ = 0) (hv_int : ∫ x, v x ∂μ = 0) {M ε : ℝ}
    (hu_bd : ∀ᵐ x ∂μ, |u x / p x| ≤ M) (hv_bd : ∀ᵐ x ∂μ, |v x / p x| ≤ M)
    (hε_pos : 0 < ε) (hεM : ε * M ≤ 1 / 4) : ContinuousOn
      (fun t ↦ (InformationTheory.fDiv f (densityMeasure μ (qEps p u ε))
        (densityMeasure μ (segment (qEps p u ε) (qEps p v ε) t))).toReal)
      (Set.Icc 0 1) := by
  obtain ⟨hp_meas, hp_pos, _⟩ := (isPosPDF_iff μ p).mp hp
  have hf_cont : ContinuousOn f (Set.Ioi 0) := by simpa using hf.1.continuousOn_interior
  obtain ⟨Mf, hMf⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hf_cont.mono fun y (hy : y ∈ Set.Icc (3 / 5 : ℝ) (5 / 3)) ↦ lt_of_lt_of_le (by norm_num)
      hy.1)
  have hsp := fun t (ht : t ∈ Set.Icc (0 : ℝ) 1) ↦
    qEps_segment_props hf hp hu_meas hv_meas hu_int hv_int hu_bd hv_bd hε_pos hεM ht.1 ht.2
  intro t₀ ht₀; rw [ContinuousWithinAt, (hsp t₀ ht₀).2.2.2.2.2.2]
  refine Filter.Tendsto.congr'
    (by filter_upwards [self_mem_nhdsWithin] with t ht; exact (hsp t ht).2.2.2.2.2.2.symm)
    (tendsto_integral_filter_of_dominated_convergence
      (fun x ↦ (5 / 4 : ℝ) * max Mf 0 * p x) ?_ ?_
      (hp.isPDF.integrable.const_mul ((5 / 4 : ℝ) * max Mf 0)) ?_)
  · filter_upwards [self_mem_nhdsWithin] with t ht
    obtain ⟨hw_meas, _, _, _, hratio, _, _⟩ := hsp t ht
    have hf_meas : Measurable ((Set.Ioi (0 : ℝ)).piecewise f 0) :=
      hf_cont.measurable_piecewise continuousOn_const measurableSet_Ioi
    exact ((hp_meas.add (hw_meas.const_mul ε)).mul
      (hf_meas.comp_aemeasurable ((hp_meas.add (hu_meas.const_mul ε)).aemeasurable.div
        (hp_meas.add (hw_meas.const_mul ε)).aemeasurable)).aestronglyMeasurable).congr
      (hratio.mono fun x ⟨hc, _⟩ ↦ by
        simp only [Pi.mul_apply, Function.comp_apply, Pi.div_apply]
        rw [Set.piecewise_eq_of_mem _ _ _ (lt_of_lt_of_le (by norm_num) hc)]; rfl)
  · filter_upwards [self_mem_nhdsWithin] with t ht
    obtain ⟨_, _, hw_bd, _, hratio, _, _⟩ := hsp t ht
    filter_upwards [hp_pos, qEps_sandwich_of_abs_div_le hp hw_bd hε_pos.le hεM, hratio] with
      x _ ⟨_, hw_hi⟩ ⟨hr_lo, hr_hi⟩
    have hqw_pos : 0 < qEps p (segment u v t) ε x := by linarith
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos hqw_pos]
    have hf_le : |f (qEps p u ε x / qEps p (segment u v t) ε x)| ≤ max Mf 0 := by
      rw [← Real.norm_eq_abs]; exact (hMf _ ⟨hr_lo, hr_hi⟩).trans (le_max_left Mf 0)
    nlinarith [le_max_right Mf 0]
  · filter_upwards [hp_pos, hu_bd, hv_bd] with x hpx hux hvx
    have hq_cont : Continuous (fun t : ℝ ↦ qEps p (segment u v t) ε x) := by
      simp only [qEps_apply, segment_def, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; fun_prop
    have hq_t0_pos : 0 < qEps p (segment u v t₀) ε x := by
      have hw_t0 := abs_segment_div_le ht₀.1 ht₀.2 hux hvx
      rw [abs_div, abs_of_pos hpx, div_le_iff₀ hpx] at hw_t0
      have := mul_le_mul_of_nonneg_left (abs_le.mp hw_t0).1 hε_pos.le
      simp only [qEps_apply]; nlinarith
    have hr_t0_pos : 0 < qEps p u ε x / qEps p (segment u v t₀) ε x := by
      rw [abs_div, abs_of_pos hpx, div_le_iff₀ hpx] at hux
      have := mul_le_mul_of_nonneg_left (abs_le.mp hux).1 hε_pos.le
      exact div_pos (by simp only [qEps_apply]; nlinarith) hq_t0_pos
    have hq_lim := (hq_cont.continuousAt (x := t₀)).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Set.Icc 0 1))
    exact hq_lim.mul ((hf_cont.continuousAt (Ioi_mem_nhds hr_t0_pos)).tendsto.comp
      ((tendsto_const_nhds (x := qEps p u ε x)).div hq_lim hq_t0_pos.ne'))

private lemma isSegmentBalancing_of_toReal {E : Type*} [AddCommGroup E] [Module ℝ E]
    {Δ : E → E → ℝ≥0∞} {wa wb : ℝ} (hwa : 0 ≤ wa) (hwb : 0 ≤ wb) {pa pb : E} {t : ℝ}
    (ht : 0 ≤ t ∧ t ≤ 1) (hne1 : Δ pa (segment pa pb t) ≠ ⊤) (hne2 : Δ pb (segment pa pb t) ≠ ⊤)
    (heq : wa * (Δ pa (segment pa pb t)).toReal = wb * (Δ pb (segment pa pb t)).toReal) :
    IsSegmentBalancing Δ wa wb pa pb t := by
  refine (isSegmentBalancing_iff Δ wa wb pa pb t).mpr ⟨ht, hne1, hne2, ?_⟩
  have hof := congrArg ENNReal.ofReal heq
  rwa [ENNReal.ofReal_mul hwa, ENNReal.ofReal_mul hwb,
    ENNReal.ofReal_toReal hne1, ENNReal.ofReal_toReal hne2] at hof

private lemma toReal_eq_of_isSegmentBalancing {E : Type*} [AddCommGroup E] [Module ℝ E]
    {Δ : E → E → ℝ≥0∞} {wa wb : ℝ} (hwa : 0 ≤ wa) (hwb : 0 ≤ wb) {pa pb : E} {t : ℝ}
    (hbal : IsSegmentBalancing Δ wa wb pa pb t) :
    (0 ≤ t ∧ t ≤ 1) ∧ wa * (Δ pa (segment pa pb t)).toReal =
      wb * (Δ pb (segment pa pb t)).toReal := by
  rcases (isSegmentBalancing_iff Δ wa wb pa pb t).mp hbal with ⟨ht, hne1, hne2, hof⟩
  rw [← ENNReal.ofReal_toReal hne1, ← ENNReal.ofReal_toReal hne2,
    ← ENNReal.ofReal_mul hwa, ← ENNReal.ofReal_mul hwb] at hof
  exact ⟨ht, (ENNReal.ofReal_eq_ofReal_iff
    (mul_nonneg hwa ENNReal.toReal_nonneg) (mul_nonneg hwb ENNReal.toReal_nonneg)).mp hof⟩

/-- Existence of a segment-balancing coefficient $t \in [0, 1]$ between two bounded local
perturbations $p + \varepsilon u$ and $p + \varepsilon v$. -/
theorem exists_segmentBalancing_any_qEps {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f : ℝ → ℝ} (hf : IsSmoothFDivergenceGen f) {p u v : Ω → ℝ}
    (hp : IsPosPDF μ p) (hu_meas : AEStronglyMeasurable u μ) (hv_meas : AEStronglyMeasurable v μ)
    (hu_int : ∫ x, u x ∂μ = 0) (hv_int : ∫ x, v x ∂μ = 0) {M ε : ℝ}
    (hu_bd : ∀ᵐ x ∂μ, |u x / p x| ≤ M) (hv_bd : ∀ᵐ x ∂μ, |v x / p x| ≤ M)
    (hε_pos : 0 < ε) (hεM : ε * M ≤ 1 / 4) {wa wb : ℝ} (hwa : 0 < wa) (hwb : 0 < wb) :
    ∃ t ∈ Set.Icc (0 : ℝ) 1, IsSegmentBalancing
      (fun p₁ p₂ ↦ InformationTheory.fDiv f (densityMeasure μ p₁) (densityMeasure μ p₂))
      wa wb (qEps p u ε) (qEps p v ε) t := by
  have hpu := isPosPDF_qEps hp hu_meas hu_int hu_bd hε_pos.le hεM
  have hpv := isPosPDF_qEps hp hv_meas hv_int hv_bd hε_pos.le hεM
  have := hpu.isPDF.isProbabilityMeasure_densityMeasure
  have := hpv.isPDF.isProbabilityMeasure_densityMeasure
  let Δ := fun p₁ p₂ ↦ InformationTheory.fDiv f (densityMeasure μ p₁) (densityMeasure μ p₂)
  let g : ℝ → ℝ := fun t ↦ wa * (Δ (qEps p u ε) (segment (qEps p u ε) (qEps p v ε) t)).toReal -
    wb * (Δ (qEps p v ε) (segment (qEps p u ε) (qEps p v ε) t)).toReal
  have hseg_symm : ∀ t : ℝ,
      segment (qEps p u ε) (qEps p v ε) t = segment (qEps p v ε) (qEps p u ε) (1 - t) :=
    fun t ↦ by ext x; simp [segment_def]; ring
  have hc1 :=
    continuousOn_toReal_fDiv_segment hf hp hu_meas hv_meas hu_int hv_int hu_bd hv_bd hε_pos hεM
  have hc2 :=
    continuousOn_toReal_fDiv_segment hf hp hv_meas hu_meas hv_int hu_int hv_bd hu_bd hε_pos hεM
  have hc2' : ContinuousOn
      (fun t ↦ (Δ (qEps p v ε) (segment (qEps p u ε) (qEps p v ε) t)).toReal) (Set.Icc 0 1) :=
    (hc2.comp ((continuous_const (y := (1 : ℝ))).sub continuous_id).continuousOn fun t ht ↦
      ⟨by dsimp; linarith [ht.2], by dsimp; linarith [ht.1]⟩).congr fun t _ ↦ by
        dsimp [Δ]; rw [hseg_symm]
  have hg0 : g 0 ≤ 0 := by
    dsimp [g, Δ]; rw [segment_zero, InformationTheory.fDiv_self hf.2.1]
    simp only [ENNReal.toReal_zero, mul_zero, zero_sub, Left.neg_nonpos_iff]
    exact mul_nonneg hwb.le ENNReal.toReal_nonneg
  have hg1 : 0 ≤ g 1 := by
    dsimp [g, Δ]; rw [segment_one, InformationTheory.fDiv_self hf.2.1]
    simp only [ENNReal.toReal_zero, mul_zero, sub_zero]
    exact mul_nonneg hwa.le ENNReal.toReal_nonneg
  obtain ⟨t, ht_mem, ht_zero⟩ := intermediate_value_Icc (zero_le_one : (0 : ℝ) ≤ 1)
    ((continuousOn_const.mul hc1).sub (continuousOn_const.mul hc2')) ⟨hg0, hg1⟩
  have hne1 := (qEps_segment_props hf hp hu_meas hv_meas hu_int hv_int hu_bd hv_bd
    hε_pos hεM ht_mem.1 ht_mem.2).2.2.2.2.2.1
  have hne2 := (qEps_segment_props hf hp hv_meas hu_meas hv_int hu_int hv_bd hu_bd
    hε_pos hεM (sub_nonneg.mpr ht_mem.2) (by linarith [ht_mem.1])).2.2.2.2.2.1
  rw [← hseg_symm t] at hne2
  exact ⟨t, ht_mem, isSegmentBalancing_of_toReal hwa.le hwb.le ht_mem hne1 hne2
    (sub_eq_zero.mp ht_zero)⟩

private lemma exists_segmentBalancing_qEps_of_bound {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {f : ℝ → ℝ} (hf : IsSmoothFDivergenceGen f) {p u v : Ω → ℝ}
    (hp : IsPosPDF μ p) (hu_meas : AEStronglyMeasurable u μ) (hv_meas : AEStronglyMeasurable v μ)
    (hu_int : ∫ x, u x ∂μ = 0) (hv_int : ∫ x, v x ∂μ = 0)
    (hI_pos : 0 < ∫ x, (u x - v x) ^ 2 / p x ∂μ) {M : ℝ} (hM : 0 ≤ M)
    (hu_bd : ∀ᵐ x ∂μ, |u x / p x| ≤ M) (hv_bd : ∀ᵐ x ∂μ, |v x / p x| ≤ M)
    {wa wb : ℝ} (hwa : 0 < wa) (hwb : 0 < wb) : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      IsPosPDF μ (qEps p u ε) ∧ IsPosPDF μ (qEps p v ε) ∧ ∃ t ∈ Set.Ioo (0 : ℝ) 1,
        IsSegmentBalancing
          (fun p₁ p₂ ↦ InformationTheory.fDiv f (densityMeasure μ p₁) (densityMeasure μ p₂))
          wa wb (qEps p u ε) (qEps p v ε) t := by
  let κ : ℝ := deriv (deriv f) 1 / 2; have hκ : 0 < κ := half_pos hf.2.2.2.2
  let I : ℝ := ∫ x, (u x - v x) ^ 2 / p x ∂μ
  let η : ℝ := κ * I / 2; have hη : 0 < η := half_pos (mul_pos hκ hI_pos)
  obtain ⟨ε₀, hε₀_pos, hε₀⟩ := uniform_fDiv_qEps_bound hf hp hM hη
  let d₁ : ℝ := 4 * (M + 1); have hd₁ : 0 < d₁ := by dsimp [d₁]; linarith
  filter_upwards [Ioo_mem_nhdsGT (lt_min hε₀_pos (div_pos zero_lt_one hd₁))] with ε hε
  have hε_pos : 0 < ε := hε.1
  have hεM : ε * M ≤ 1 / 4 := by
    have hmul : ε * d₁ < 1 := (lt_div_iff₀ hd₁).mp (lt_of_lt_of_le hε.2 (min_le_right _ _))
    dsimp [d₁] at hmul; nlinarith
  have hε_lt : ε < ε₀ := lt_of_lt_of_le hε.2 (min_le_left _ _)
  obtain ⟨hpu, hpv, _, hbd_uv⟩ :=
    hε₀ ε ⟨hε_pos, hε_lt⟩ u v hu_meas hv_meas hu_int hv_int hu_bd hv_bd
  obtain ⟨_, _, _, hbd_vu⟩ := hε₀ ε ⟨hε_pos, hε_lt⟩ v u hv_meas hu_meas hv_int hu_int hv_bd hu_bd
  have := hpu.isPDF.isProbabilityMeasure_densityMeasure
  have := hpv.isPDF.isProbabilityMeasure_densityMeasure
  have h2 : 0 < η * ε ^ 2 := mul_pos hη (sq_pos_of_pos hε_pos)
  have hpos_uv : 0 < (InformationTheory.fDiv f (densityMeasure μ (qEps p u ε))
      (densityMeasure μ (qEps p v ε))).toReal := by
    have h1 := (abs_le.mp hbd_uv).1; dsimp [η, κ, I] at h1 h2 ⊢; linarith
  have hpos_vu : 0 < (InformationTheory.fDiv f (densityMeasure μ (qEps p v ε))
      (densityMeasure μ (qEps p u ε))).toReal := by
    have hI_vu : ∫ x, (v x - u x) ^ 2 / p x ∂μ = I :=
      integral_congr_ae (ae_of_all μ fun x ↦ by dsimp [I]; ring)
    rw [hI_vu] at hbd_vu; have h1 := (abs_le.mp hbd_vu).1; dsimp [η, κ, I] at h1 h2 ⊢; linarith
  obtain ⟨t, ht_icc, hbal⟩ := exists_segmentBalancing_any_qEps hf hp hu_meas hv_meas
    hu_int hv_int hu_bd hv_bd hε_pos hεM hwa hwb
  have hbal_r := (toReal_eq_of_isSegmentBalancing hwa.le hwb.le hbal).2
  refine ⟨hpu, hpv, t, ⟨?_, ?_⟩, hbal⟩
  · refine lt_of_le_of_ne ht_icc.1 fun ht0 ↦ ?_; subst ht0
    rw [segment_zero, InformationTheory.fDiv_self hf.2.1, ENNReal.toReal_zero, mul_zero] at hbal_r
    linarith [mul_pos hwb hpos_vu]
  · refine lt_of_le_of_ne ht_icc.2 fun ht1 ↦ ?_; subst ht1
    rw [segment_one, InformationTheory.fDiv_self hf.2.1, ENNReal.toReal_zero, mul_zero] at hbal_r
    linarith [mul_pos hwa hpos_uv]

end LocalPerturbations

section LocalSquareRootBarrier

/-- Existence of an interior $D_f$-balancing parameter $t_\varepsilon \in (0, 1)$ along the segment
$[p, p + \varepsilon h]_t$ for all sufficiently small $\varepsilon > 0$ (`thm:f-local-square-root`,
first part). -/
theorem thm_f_local_square_root_exists {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f : ℝ → ℝ} (hf : IsSmoothFDivergenceGen f) {p h : Ω → ℝ}
    (hp : IsPosPDF μ p) (hh_meas : AEStronglyMeasurable h μ)
    (hh_int : ∫ x, h x ∂μ = 0) (hI_pos : 0 < ∫ x, (h x) ^ 2 / p x ∂μ)
    (hh_bd : ∃ M : ℝ, ∀ᵐ x ∂μ, |h x / p x| ≤ M) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      IsPosPDF μ (qEps p h ε) ∧ ∃ t ∈ Set.Ioo (0 : ℝ) 1,
        IsSegmentBalancing
          (fun p₁ p₂ ↦ InformationTheory.fDiv f (densityMeasure μ p₁) (densityMeasure μ p₂))
          a b p (qEps p h ε) t := by
  obtain ⟨M₀, hM₀⟩ := hh_bd; let M : ℝ := max M₀ 0; have hM : 0 ≤ M := le_max_right M₀ 0
  have hI0 : 0 < ∫ x, ((fun _ : Ω ↦ (0 : ℝ)) x - h x) ^ 2 / p x ∂μ := by
    convert hI_pos using 2; ext x; simp
  have hex := exists_segmentBalancing_qEps_of_bound hf hp
    (aestronglyMeasurable_const : AEStronglyMeasurable (fun _ : Ω ↦ (0 : ℝ)) μ) hh_meas
    (integral_zero Ω ℝ) hh_int hI0 hM
    (ae_of_all μ fun x ↦ by simp [zero_div, abs_zero, hM])
    (hM₀.mono fun x hx ↦ hx.trans (le_max_left M₀ 0)) ha hb
  have h0 : ∀ ε : ℝ, qEps p (fun _ : Ω ↦ (0 : ℝ)) ε = p := fun ε ↦ by ext x; simp
  filter_upwards [hex] with ε ⟨_, hpv, t, ht, hbal⟩
  rw [h0 ε] at hbal
  exact ⟨hpv, t, ht, hbal⟩

private lemma fDiv_qEps_ratio_bound {D I κ ε η : ℝ} (hκ : 0 < κ) (hε : 0 < ε)
    (hbd : |D - κ * ε ^ 2 * I| ≤ η * ε ^ 2) : |D / (κ * ε ^ 2) - I| ≤ η / κ := by
  have hκe2 : 0 < κ * ε ^ 2 := mul_pos hκ (sq_pos_of_pos hε)
  have hid : D / (κ * ε ^ 2) - I = (D - κ * ε ^ 2 * I) / (κ * ε ^ 2) := by field_simp [hκe2.ne']
  rw [hid, abs_div, abs_of_pos hκe2, div_le_iff₀ hκe2]
  have hrhs : η / κ * (κ * ε ^ 2) = η * ε ^ 2 := by field_simp [hκ.ne']
  rwa [hrhs]

private lemma quad_balance_ratio_bound {wa wb t D₁ D₂ I η : ℝ}
    (hwa : 0 < wa) (hwb : 0 < wb) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hI : 0 < I)
    (hD₁ : |D₁ - t ^ 2 * I| ≤ η) (hD₂ : |D₂ - (1 - t) ^ 2 * I| ≤ η) (hbal : wa * D₁ = wb * D₂) :
    |t - Real.sqrt wb / (Real.sqrt wa + Real.sqrt wb)| ≤
      ((wa + wb) / (Real.sqrt wa * Real.sqrt wb * I)) * η := by
  let sa : ℝ := Real.sqrt wa; let sb : ℝ := Real.sqrt wb
  have hsa : 0 < sa := Real.sqrt_pos.mpr hwa; have hsb : 0 < sb := Real.sqrt_pos.mpr hwb
  have hwa_sq : wa = sa ^ 2 := (Real.sq_sqrt hwa.le).symm
  have hwb_sq : wb = sb ^ 2 := (Real.sq_sqrt hwb.le).symm; let tStar : ℝ := sb / (sa + sb)
  have htStar_sub : 1 - tStar = sa / (sa + sb) := by
    dsimp [tStar]; field_simp [(add_pos hsa hsb).ne']; ring
  have hdiff_id : wa * t ^ 2 - wb * (1 - t) ^ 2 =
      (t - tStar) * (wa * (t + tStar) + wb * ((1 - t) + (1 - tStar))) := by
    have h1 : wa * t ^ 2 - wb * (1 - t) ^ 2 =
        wa * (t ^ 2 - tStar ^ 2) - wb * ((1 - t) ^ 2 - (1 - tStar) ^ 2) := by
      have hbalStar : wa * tStar ^ 2 = wb * (1 - tStar) ^ 2 := by
        rw [htStar_sub, hwa_sq, hwb_sq]; dsimp [tStar]; field_simp [(add_pos hsa hsb).ne']
      linarith
    rw [h1]; ring
  have hcoeff_ge : sa * sb ≤ wa * (t + tStar) + wb * ((1 - t) + (1 - tStar)) := by
    have h1 : wa * tStar + wb * (1 - tStar) = sa * sb := by
      rw [htStar_sub, hwa_sq, hwb_sq]; dsimp [tStar]; field_simp [(add_pos hsa hsb).ne']
    nlinarith [sub_nonneg.mpr ht1]
  have hcoeff_pos : 0 < wa * (t + tStar) + wb * ((1 - t) + (1 - tStar)) :=
    lt_of_lt_of_le (mul_pos hsa hsb) hcoeff_ge
  have hquad_I : |(wa * t ^ 2 - wb * (1 - t) ^ 2) * I| ≤ (wa + wb) * η := by
    have hid : (wa * t ^ 2 - wb * (1 - t) ^ 2) * I =
        wa * (t ^ 2 * I - D₁) + wb * (D₂ - (1 - t) ^ 2 * I) + (wa * D₁ - wb * D₂) := by ring
    rw [hid, sub_eq_zero.mpr hbal, add_zero]
    calc _ ≤ |wa * (t ^ 2 * I - D₁)| + |wb * (D₂ - (1 - t) ^ 2 * I)| := abs_add_le _ _
      _ = wa * |D₁ - t ^ 2 * I| + wb * |D₂ - (1 - t) ^ 2 * I| := by
            rw [abs_mul, abs_mul, abs_of_pos hwa, abs_of_pos hwb, abs_sub_comm (t ^ 2 * I)]
      _ ≤ wa * η + wb * η := by gcongr
      _ = (wa + wb) * η := by ring
  rw [hdiff_id, abs_mul, abs_mul, abs_of_pos hcoeff_pos, abs_of_pos hI] at hquad_I
  have hmul_le : (sa * sb * I) * |t - tStar| ≤ (wa + wb) * η := by
    calc (sa * sb * I) * |t - tStar|
        ≤ ((wa * (t + tStar) + wb * ((1 - t) + (1 - tStar))) * I) * |t - tStar| := by gcongr
      _ = |t - tStar| * (wa * (t + tStar) + wb * ((1 - t) + (1 - tStar))) * I := by ring
      _ ≤ (wa + wb) * η := hquad_I
  rw [div_mul_eq_mul_div, le_div_iff₀ (mul_pos (mul_pos hsa hsb) hI)]
  linarith [mul_comm (sa * sb * I) |t - tStar|]

/-- Convergence of any $D_f$-balancing root family $t_\varepsilon$ to the square-root ratio
$\sqrt{b} / (\sqrt{a} + \sqrt{b})$ as $\varepsilon \downarrow 0$ (`thm:f-local-square-root`,
second part). -/
theorem thm_f_local_square_root_tendsto {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f : ℝ → ℝ} (hf : IsSmoothFDivergenceGen f) {p h : Ω → ℝ}
    (hp : IsPosPDF μ p) (hh_meas : AEStronglyMeasurable h μ)
    (hh_int : ∫ x, h x ∂μ = 0) (hI_pos : 0 < ∫ x, (h x) ^ 2 / p x ∂μ)
    (hh_bd : ∃ M : ℝ, ∀ᵐ x ∂μ, |h x / p x| ≤ M) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {t : ℝ → ℝ}
    (ht : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      IsSegmentBalancing
        (fun p₁ p₂ ↦ InformationTheory.fDiv f (densityMeasure μ p₁) (densityMeasure μ p₂))
        a b p (qEps p h ε) (t ε)) :
    Tendsto t (𝓝[>] 0) (𝓝 (Real.sqrt b / (Real.sqrt a + Real.sqrt b))) := by
  obtain ⟨M₀, hM₀⟩ := hh_bd; let M : ℝ := max M₀ 0; have hM : 0 ≤ M := le_max_right M₀ 0
  have hh_bd' : ∀ᵐ x ∂μ, |h x / p x| ≤ M := hM₀.mono fun x hx ↦ hx.trans (le_max_left M₀ 0)
  let κ : ℝ := deriv (deriv f) 1 / 2; have hκ : 0 < κ := half_pos hf.2.2.2.2
  let I : ℝ := ∫ x, (h x) ^ 2 / p x ∂μ; let C : ℝ := (a + b) / (Real.sqrt a * Real.sqrt b * I)
  have hC : 0 < C := div_pos (add_pos ha hb)
    (mul_pos (mul_pos (Real.sqrt_pos.mpr ha) (Real.sqrt_pos.mpr hb)) hI_pos)
  rw [Metric.tendsto_nhds]; intro δ hδ
  let η : ℝ := κ * (δ / (2 * C)); have hη : 0 < η := mul_pos hκ (div_pos hδ (by positivity))
  obtain ⟨ε₀, hε₀_pos, hε₀⟩ := uniform_fDiv_qEps_bound hf hp hM hη
  filter_upwards [ht, Ioo_mem_nhdsGT hε₀_pos] with ε hbal hε
  obtain ⟨⟨ht0, ht1⟩, hbal_r⟩ := toReal_eq_of_isSegmentBalancing ha.le hb.le hbal
  have hw_meas : AEStronglyMeasurable (t ε • h) μ := hh_meas.const_smul (t ε)
  have hw_int : ∫ x, (t ε • h) x ∂μ = 0 := by
    simp only [Pi.smul_apply, smul_eq_mul]; rw [integral_const_mul, hh_int, mul_zero]
  have hw_bd : ∀ᵐ x ∂μ, |(t ε • h) x / p x| ≤ M := hh_bd'.mono fun x hx ↦ by
    simp only [Pi.smul_apply, smul_eq_mul, mul_div_assoc, abs_mul, abs_of_nonneg ht0]
    nlinarith [abs_nonneg (h x / p x)]
  obtain ⟨_, _, _, hbd1⟩ := hε₀ ε hε 0 (t ε • h)
    (aestronglyMeasurable_const : AEStronglyMeasurable (0 : Ω → ℝ) μ) hw_meas
    (integral_zero Ω ℝ) hw_int (ae_of_all μ fun x ↦ by simp [hM]) hw_bd
  obtain ⟨_, _, _, hbd2⟩ := hε₀ ε hε h (t ε • h) hh_meas hw_meas hh_int hw_int hh_bd' hw_bd
  have hseg_eq : segment p (qEps p h ε) (t ε) = qEps p (t ε • h) ε := pEpsSeg_eq_qEps p h ε (t ε)
  rw [qEps_pert_zero, ← hseg_eq] at hbd1; rw [← hseg_eq] at hbd2
  have hI1 : ∫ x, ((0 : Ω → ℝ) x - (t ε • h) x) ^ 2 / p x ∂μ = (t ε) ^ 2 * I := by
    rw [show (fun x ↦ ((0 : Ω → ℝ) x - (t ε • h) x) ^ 2 / p x) =
      fun x ↦ (t ε) ^ 2 * ((h x) ^ 2 / p x) by ext x; simp; ring, integral_const_mul]
  have hI2 : ∫ x, (h x - (t ε • h) x) ^ 2 / p x ∂μ = (1 - t ε) ^ 2 * I := by
    rw [show (fun x ↦ (h x - (t ε • h) x) ^ 2 / p x) =
      fun x ↦ (1 - t ε) ^ 2 * ((h x) ^ 2 / p x) by ext x; simp; ring, integral_const_mul]
  rw [hI1] at hbd1; rw [hI2] at hbd2
  let D₁ : ℝ := (InformationTheory.fDiv f (densityMeasure μ p)
    (densityMeasure μ (segment p (qEps p h ε) (t ε)))).toReal / (κ * ε ^ 2)
  let D₂ : ℝ := (InformationTheory.fDiv f (densityMeasure μ (qEps p h ε))
    (densityMeasure μ (segment p (qEps p h ε) (t ε)))).toReal / (κ * ε ^ 2)
  have hbal_real : a * D₁ = b * D₂ := by
    dsimp [D₁, D₂]; rw [mul_div_assoc', mul_div_assoc', hbal_r]
  have hq := quad_balance_ratio_bound ha hb ht0 ht1 hI_pos
    (fDiv_qEps_ratio_bound hκ hε.1 hbd1) (fDiv_qEps_ratio_bound hκ hε.1 hbd2) hbal_real
  rw [Real.dist_eq]
  have hC_bound : C * (η / κ) < δ := by
    have h1 : C * (η / κ) = δ / 2 := by
      dsimp [C, η]; field_simp [hκ.ne', hC.ne']; rw [div_self hI_pos.ne']
    linarith
  exact lt_of_le_of_lt hq hC_bound

end LocalSquareRootBarrier

end Papers.arxiv_2606_05871
