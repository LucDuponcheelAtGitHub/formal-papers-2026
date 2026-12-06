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

public import Mathlib.Probability.Distributions.Exponential
public import PaperLib.Probability.BrownianMotion.WienerHopfExt
public import PaperLib.Probability.Distributions.MatrixExponentialExt
public import PaperLib.Probability.LevyProcess.Basic
public import PaperLib.Probability.LevyProcess.CanonicalScaleFunction
public import PaperLib.Probability.LevyProcess.ScaleFunctionExistence
public import PaperLib.Probability.LevyProcess.SpectrallyOneSided
public import Papers.arxiv_2604_08889.BoundedVariation
public import Papers.arxiv_2604_08889.Defs
public import Papers.arxiv_2604_08889.FirstHitting
public import Papers.arxiv_2604_08889.OrbitRAP
public import Papers.arxiv_2604_08889.PathResolvent
public import Papers.arxiv_2604_08889.UnboundedVariation

import Mathlib.Analysis.Convex.Slope
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.Basic
import PaperLib.Probability.LevyProcess.ReflectedScaleExit
import PaperLib.Probability.LevyProcess.ResolventDensity
import Papers.arxiv_2604_08889.PathHitting
import Papers.arxiv_2604_08889.ProcessConstruction
import TauCeti.Probability.Distributions.Exponential.Basic

/-!
# Path Decomposition, Ivanovs's Identity, and Brownian Wiener–Hopf Factorization

This module formalizes the probabilistic and path-decomposition results of Angtuncio Hernández and
Peralta, *Matrix Representations for Scale Functions of Spectrally Negative Lévy Processes with
Rational Jumps* (arXiv:2604.08889v1), proved under standard Lean axioms. The overshoot factorization
and two-stage exit representation are imported from `Papers.arxiv_2604_08889.PathHitting` and
`Papers.arxiv_2604_08889.FirstHitting`, and the `q > 0` resolvent-density counterparts from
`Papers.arxiv_2604_08889.PathResolvent`.

## Main declarations

* `Papers.arxiv_2604_08889.prob_exists_jump_hit_eq_zero`,
  `Papers.arxiv_2604_08889.prob_exists_meJump_hit_eq_zero`: almost sure impossibility of hitting
  a fixed level `-x` at any jump epoch when jumps are independent of pre-jump levels and have a
  Lebesgue (in particular, matrix-exponential) density.
* `Papers.arxiv_2604_08889.firstHittingTime_eq_twoStage_ae`: almost sure path-decomposition
  identity equating `firstHittingTime L {-x}` (`inf {t > 0 | L_t = -x}`) with the two-stage
  downcrossing-and-return time `τ^-_{-x} + τ^+_Z` for all `x ≥ 0`.
* `Papers.arxiv_2604_08889.hasLaw_ofReal_expMeasure`,
  `Papers.arxiv_2604_08889.prob_prod_lt_expClock_eq`,
  `Papers.arxiv_2604_08889.ivanovs_identity_expNeg`,
  `Papers.arxiv_2604_08889.ivanovs_identity`,
  `Papers.arxiv_2604_08889.bv_hitting_prob_eq`,
  `Papers.arxiv_2604_08889.uv_hitting_prob_eq`: Ivanovs's identity (`eq:Ivanovs_identity`) and
  the bounded-variation and unbounded-variation hitting-probability formulas
  (`eq:hitting_bv_final`, `eq:hitting_ubv`) for all `q ≥ 0` with `ψ'(Φ_q) > 0` and all `x ≥ 0`
  directly in terms of `P(τ_{-x} < e_q)` (together with `q`-resolvent density equivalents for
  `q > 0` in `PathResolvent`).
* `Papers.arxiv_2604_08889.whOmega_eq_brownianWienerHopfOmega`,
  `Papers.arxiv_2604_08889.whEta_eq_brownianWienerHopfEta`,
  `Papers.arxiv_2604_08889.theorem_wienerHopf_brownianMotion`: Brownian motion Wiener–Hopf
  factorization at stopping times (Theorem 5.3, `eq:wiener_hopf_factors`).
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set TopologicalSpace
open scoped ENNReal Matrix NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2604_08889

/-! ### 1. No-Exact-Hit-on-Jump Lemma -/

section NoJumpHit

/-- Every matrix-exponential measure is absolutely continuous with respect to Lebesgue measure. -/
theorem matrixExpMeasure_absolutelyContinuous_volume {ι : Type*} [Fintype ι] [DecidableEq ι]
    (α : ι → ℝ) (T : Matrix ι ι ℝ) (t : ι → ℝ) :
    matrixExpMeasure α T t ≪ volume := by
  rw [matrixExpMeasure_def]
  exact (withDensity_absolutelyContinuous _ _).trans Measure.restrict_le_self.absolutelyContinuous

/-- **No-exact-hit-on-jump lemma**: if each jump size `C n` is independent of the pre-jump
position `preJump n` and has a law absolutely continuous with respect to Lebesgue measure, then
for any fixed level `x : ℝ` the process almost surely never lands at `-x` at any jump epoch. -/
theorem prob_exists_jump_hit_eq_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (x : ℝ) {preJump C : ℕ → Ω → ℝ}
    (hpre : ∀ n, Measurable (preJump n)) (hC : ∀ n, Measurable (C n))
    (hindep : ∀ n, IndepFun (preJump n) (C n) P) (hac : ∀ n, P.map (C n) ≪ volume) :
    P {ω | ∃ n : ℕ, preJump n ω - C n ω = -x} = 0 := by
  have hunion : {ω | ∃ n : ℕ, preJump n ω - C n ω = -x} =
      ⋃ n : ℕ, {ω | preJump n ω - C n ω = -x} := by
    ext ω; simp
  rw [hunion]
  refine measure_iUnion_null fun n ↦ ?_
  let S : Set (ℝ × ℝ) := {p | p.1 - p.2 = -x}
  have hS : MeasurableSet S :=
    measurableSet_eq_fun (measurable_fst.sub measurable_snd) measurable_const
  have hpre_eq : {ω | preJump n ω - C n ω = -x} = (fun ω ↦ (preJump n ω, C n ω)) ⁻¹' S := rfl
  have hmap := (indepFun_iff_map_prod_eq_prod_map_map (hpre n).aemeasurable
    (hC n).aemeasurable).mp (hindep n)
  have : IsProbabilityMeasure (P.map (preJump n)) :=
    (Measure.isProbabilityMeasure_map_iff (hpre n).aemeasurable).mpr inferInstance
  have : IsProbabilityMeasure (P.map (C n)) :=
    (Measure.isProbabilityMeasure_map_iff (hC n).aemeasurable).mpr inferInstance
  rw [hpre_eq, ← Measure.map_apply ((hpre n).prodMk (hC n)) hS, hmap, Measure.prod_apply hS]
  have hslice : ∀ u : ℝ, Prod.mk u ⁻¹' S = {u + x} := fun u ↦ by
    ext y; simp only [S, mem_preimage, mem_ofPred_eq, mem_singleton_iff]
    constructor <;> intro h <;> linarith
  simp_rw [hslice]
  have hzero : ∀ u : ℝ, P.map (C n) {u + x} = 0 := fun u ↦ hac n Real.volume_singleton
  simp [hzero]

/-- Matrix-exponential specialization of `prob_exists_jump_hit_eq_zero`: when each jump size `C n`
is independent of `preJump n` and has law `matrixExpMeasure α T t`, the process almost surely
never hits `-x` upon a jump. -/
theorem prob_exists_meJump_hit_eq_zero {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    [DecidableEq ι] {P : Measure Ω} [IsProbabilityMeasure P] (x : ℝ) {preJump C : ℕ → Ω → ℝ}
    {α : ι → ℝ} {T : Matrix ι ι ℝ} {t : ι → ℝ}
    (hpre : ∀ n, Measurable (preJump n)) (hC : ∀ n, Measurable (C n))
    (hindep : ∀ n, IndepFun (preJump n) (C n) P)
    (hlaw : ∀ n, P.map (C n) = matrixExpMeasure α T t) :
    P {ω | ∃ n : ℕ, preJump n ω - C n ω = -x} = 0 :=
  prob_exists_jump_hit_eq_zero x hpre hC hindep fun n ↦
    hlaw n ▸ matrixExpMeasure_absolutelyContinuous_volume α T t

end NoJumpHit

/-! ### 2. Ivanovs's Identity (`q ≥ 0`) and Direct Hitting-Probability Formulas -/

section IvanovsHittingIdentity

private lemma deriv_le_secant_of_convexOn {ψ : ℝ → ℝ} (hconv : ConvexOn ℝ (Ici 0) ψ)
    {a b da : ℝ} (ha : 0 ≤ a) (hab : a < b) (hda : HasDerivAt ψ da a) :
    da ≤ (ψ b - ψ a) / (b - a) := by
  let u : ℕ → ℝ := fun n ↦ a + (b - a) / ((n : ℝ) + 2)
  have hu_gt : ∀ n : ℕ, a < u n := fun n ↦
    lt_add_of_pos_right a (div_pos (sub_pos.mpr hab) (by positivity))
  have hu_lt : ∀ n : ℕ, u n < b := fun n ↦ by
    have hlt : (b - a) / ((n : ℝ) + 2) < b - a :=
      div_lt_self (sub_pos.mpr hab) (by linarith [Nat.cast_nonneg (α := ℝ) n])
    dsimp only [u]; linarith
  have hle : ∀ n : ℕ, (ψ (u n) - ψ a) / (u n - a) ≤ (ψ b - ψ a) / (b - a) := fun n ↦ by
    have hslope := hconv.slope_mono_adjacent ha (ha.trans hab.le) (hu_gt n) (hu_lt n)
    have hd1 : 0 < u n - a := sub_pos.mpr (hu_gt n)
    have hd2 : 0 < b - u n := sub_pos.mpr (hu_lt n)
    have hba : 0 < b - a := sub_pos.mpr hab
    rw [div_le_div_iff₀ hd1 hd2] at hslope
    rw [div_le_div_iff₀ hd1 hba]
    nlinarith
  have hu_tendsto : Tendsto u atTop (𝓝[≠] a) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun n ↦ (hu_gt n).ne'⟩
    have h0 : Tendsto (fun n : ℕ ↦ (b - a) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (2 : ℝ))))
    simpa [u] using tendsto_const_nhds.add h0
  exact le_of_tendsto (hda.tendsto_slope.comp hu_tendsto)
    (Eventually.of_forall fun n ↦ by simpa only [Function.comp_apply, slope_def_field] using hle n)

private lemma secant_le_deriv_of_convexOn {ψ : ℝ → ℝ} (hconv : ConvexOn ℝ (Ici 0) ψ)
    {a b db : ℝ} (ha : 0 ≤ a) (hab : a < b) (hdb : HasDerivAt ψ db b) :
    (ψ b - ψ a) / (b - a) ≤ db := by
  let u : ℕ → ℝ := fun n ↦ b - (b - a) / ((n : ℝ) + 2)
  have hu_gt : ∀ n : ℕ, a < u n := fun n ↦ by
    have hlt : (b - a) / ((n : ℝ) + 2) < b - a :=
      div_lt_self (sub_pos.mpr hab) (by linarith [Nat.cast_nonneg (α := ℝ) n])
    dsimp only [u]; linarith
  have hu_lt : ∀ n : ℕ, u n < b := fun n ↦
    sub_lt_self b (div_pos (sub_pos.mpr hab) (by positivity))
  have hle : ∀ n : ℕ, (ψ b - ψ a) / (b - a) ≤ (ψ (u n) - ψ b) / (u n - b) := fun n ↦ by
    have hslope := hconv.slope_mono_adjacent ha (ha.trans hab.le) (hu_gt n) (hu_lt n)
    have hd1 : 0 < u n - a := sub_pos.mpr (hu_gt n)
    have hd2 : 0 < b - u n := sub_pos.mpr (hu_lt n)
    have hba : 0 < b - a := sub_pos.mpr hab
    rw [div_le_div_iff₀ hd1 hd2] at hslope
    have heq : (ψ (u n) - ψ b) / (u n - b) = (ψ b - ψ (u n)) / (b - u n) := by
      have hne : u n - b ≠ 0 := sub_ne_zero.mpr (hu_lt n).ne
      field_simp; ring
    rw [heq, div_le_div_iff₀ hba hd2]
    nlinarith
  have hu_tendsto : Tendsto u atTop (𝓝[≠] b) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun n ↦ (hu_lt n).ne⟩
    have h0 : Tendsto (fun n : ℕ ↦ (b - a) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (2 : ℝ))))
    simpa [u] using tendsto_const_nhds.sub h0
  exact ge_of_tendsto (hdb.tendsto_slope.comp hu_tendsto)
    (Eventually.of_forall fun n ↦ by simpa only [Function.comp_apply, slope_def_field] using hle n)

private lemma tendsto_deriv_psi_laplaceRightInverse_nhdsGT {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {L : ℝ → Ω → ℝ} {ψ : ℝ → ℝ} (h : HasLaplaceExponent P L ψ)
    (htop : Tendsto ψ atTop atTop) (hderiv0 : 0 < deriv ψ (laplaceRightInverse ψ 0)) :
    Tendsto (fun r ↦ deriv ψ (laplaceRightInverse ψ r)) (𝓝[>] 0)
      (𝓝 (deriv ψ (laplaceRightInverse ψ 0))) := by
  set Φ₀ := laplaceRightInverse ψ 0
  have hΦ₀_nn : 0 ≤ Φ₀ := laplaceRightInverse_nonneg h.psi_zero htop le_rfl
  have hdiff0 : DifferentiableAt ℝ ψ Φ₀ :=
    by_contra fun hnd ↦ hderiv0.ne' (deriv_zero_of_not_differentiableAt hnd)
  have hd0 : HasDerivAt ψ (deriv ψ Φ₀) Φ₀ := hdiff0.hasDerivAt
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ, hδ, hδ_prop⟩ :=
    Metric.tendsto_nhdsWithin_nhds.mp hd0.tendsto_slope (ε / 2) (half_pos hε)
  set u := Φ₀ + δ / 2
  have hu_gt : Φ₀ < u := by dsimp only [u]; linarith
  have hu_dist : dist u Φ₀ < δ := by
    dsimp only [u]; rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos hδ)]; linarith
  have hu_slope : (ψ u - ψ Φ₀) / (u - Φ₀) < deriv ψ Φ₀ + ε / 2 := by
    have hd := hδ_prop hu_gt.ne' hu_dist
    rw [Real.dist_eq, slope_def_field, abs_lt] at hd
    exact sub_lt_iff_lt_add'.mp hd.2
  have hΦ_tend : Tendsto (laplaceRightInverse ψ) (𝓝[>] 0) (𝓝 Φ₀) :=
    ((continuousOn_laplaceRightInverse h.convexOn_psi h.continuousOn_psi h.psi_zero htop) 0
      le_rfl).tendsto.mono_left (nhdsWithin_mono _ Ioi_subset_Ici_self)
  have h_lt_u : ∀ᶠ r in 𝓝[>] (0 : ℝ), laplaceRightInverse ψ r < u :=
    hΦ_tend.eventually (gt_mem_nhds hu_gt)
  have hψΦ₀ : ψ Φ₀ = 0 := psi_laplaceRightInverse_eq h.continuousOn_psi h.psi_zero htop le_rfl
  have h_sec_tend :
      Tendsto (fun r : ℝ ↦ (ψ u - r) / (u - laplaceRightInverse ψ r)) (𝓝[>] 0)
        (𝓝 ((ψ u - ψ Φ₀) / (u - Φ₀))) := by
    rw [hψΦ₀]
    exact (tendsto_const_nhds.sub (tendsto_id.mono_left nhdsWithin_le_nhds)).div
      (tendsto_const_nhds.sub hΦ_tend) (sub_ne_zero.mpr hu_gt.ne')
  have h_bound : (ψ u - ψ Φ₀) / (u - Φ₀) < deriv ψ Φ₀ + ε :=
    calc (ψ u - ψ Φ₀) / (u - Φ₀) < deriv ψ Φ₀ + ε / 2 := hu_slope
      _ < deriv ψ Φ₀ + ε := by linarith
  have h_sec_lt :
      ∀ᶠ r in 𝓝[>] (0 : ℝ), (ψ u - r) / (u - laplaceRightInverse ψ r) < deriv ψ Φ₀ + ε :=
    h_sec_tend.eventually (gt_mem_nhds h_bound)
  filter_upwards [self_mem_nhdsWithin, h_lt_u, h_sec_lt] with r hr_pos hr_lt_u hr_sec
  have hΦ_lt : Φ₀ < laplaceRightInverse ψ r :=
    laplaceRightInverse_strictMono h.continuousOn_psi h.psi_zero htop le_rfl hr_pos.le hr_pos
  have hr_deriv : 0 < deriv ψ (laplaceRightInverse ψ r) :=
    (h.hasDerivAt_laplaceRightInverse htop hr_pos).1
  have hdiff_r : DifferentiableAt ℝ ψ (laplaceRightInverse ψ r) :=
    by_contra fun hnd ↦ hr_deriv.ne' (deriv_zero_of_not_differentiableAt hnd)
  have hdr : HasDerivAt ψ (deriv ψ (laplaceRightInverse ψ r)) (laplaceRightInverse ψ r) :=
    hdiff_r.hasDerivAt
  have hlow : deriv ψ Φ₀ ≤ deriv ψ (laplaceRightInverse ψ r) :=
    (deriv_le_secant_of_convexOn h.convexOn_psi hΦ₀_nn hΦ_lt hd0).trans
      (secant_le_deriv_of_convexOn h.convexOn_psi hΦ₀_nn hΦ_lt hdr)
  have hhigh : deriv ψ (laplaceRightInverse ψ r) < deriv ψ Φ₀ + ε := by
    have h1 := deriv_le_secant_of_convexOn h.convexOn_psi (hΦ₀_nn.trans hΦ_lt.le) hr_lt_u hdr
    rw [psi_laplaceRightInverse_eq h.continuousOn_psi h.psi_zero htop hr_pos.le] at h1
    exact h1.trans_lt hr_sec
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith, by linarith⟩

private lemma expNeg_ofReal_coe {y : ℝ} (hy : 0 ≤ y) :
    ((ENNReal.expNeg (ENNReal.ofReal y) : ℝ≥0) : ℝ) = Real.exp (-y) := by
  rw [ENNReal.ofReal_eq_coe_nnreal hy, ENNReal.expNeg_coe]
  exact Real.coe_toNNReal _ (Real.exp_nonneg _)

/-- Exponential-Laplace transform form of **Ivanovs's identity** (`eq:Ivanovs_identity`) for all
`q ≥ 0` with `ψ'(Φ_q) > 0` and all `x ≥ 0`:
`𝔼[1_{τ_{-x} < ∞} exp (-q τ_{-x})] = e^{Φ_q x} - ψ'(Φ_q) W^{(q)}(x)`. -/
theorem ivanovs_identity_expNeg {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {L : ℝ → Ω → ℝ} {ψ : ℝ → ℝ} (h : HasLaplaceExponent P L ψ)
    (htop : Tendsto ψ atTop atTop) {q : ℝ} (hq : 0 ≤ q)
    (hderiv : 0 < deriv ψ (laplaceRightInverse ψ q))
    {W : ℝ → ℝ} (hW : IsScaleFunction ψ q W) {x : ℝ} (hx : 0 ≤ x) :
    let Φq := laplaceRightInverse ψ q
    ∫ ω, (if firstHittingTime L {-x} ω ≠ ⊤
      then ((ENNReal.expNeg (ENNReal.ofReal q * firstHittingTime L {-x} ω) : ℝ≥0) : ℝ)
      else 0) ∂P =
      Real.exp (Φq * x) - deriv ψ Φq * W x := by
  have := h.isProbabilityMeasure
  have hL := h.isLevyProcess
  have hae_twoStage := firstHittingTime_eq_twoStage_ae h htop hx
  have h_pos : ∀ {r : ℝ}, 0 < r →
      ∫ ω, (if firstHittingTime L {-x} ω ≠ ⊤
        then ((ENNReal.expNeg (ENNReal.ofReal r * firstHittingTime L {-x} ω) : ℝ≥0) : ℝ)
        else 0) ∂P =
        Real.exp (laplaceRightInverse ψ r * x) -
          deriv ψ (laplaceRightInverse ψ r) * canonicalScaleFunction P L ψ r x := by
    intro r hr
    let τ := fun ω ↦ firstDownCrossing (L · ω) (-x)
    let Z := downCrossingOvershoot L x
    let σ := fun ω ↦
      firstUpCrossing (fun s ↦ L ((τ ω).toReal + s) ω - L (τ ω).toReal ω) (Z ω)
    have hcongr :
        (fun ω ↦ if firstHittingTime L {-x} ω ≠ ⊤
          then ((ENNReal.expNeg (ENNReal.ofReal r * firstHittingTime L {-x} ω) : ℝ≥0) : ℝ)
          else 0) =ᵐ[P]
          fun ω ↦ if τ ω ≠ ⊤
            then ((ENNReal.expNeg (ENNReal.ofReal r * (τ ω + σ ω)) : ℝ≥0) : ℝ)
            else 0 := by
      filter_upwards [hae_twoStage] with ω hω
      have hω' : firstHittingTime L {-x} ω = τ ω + σ ω := hω
      rw [hω']
      by_cases hτ : τ ω = ⊤
      · simp only [hτ, top_add, ne_eq, not_true_eq_false, ↓reduceIte]
      · by_cases hσ : σ ω = ⊤
        · have htop' : τ ω + σ ω = ⊤ := by simp only [hσ, add_top]
          have hr_ne : ENNReal.ofReal r ≠ 0 := (ENNReal.ofReal_pos.mpr hr).ne'
          simp only [htop', ne_eq, not_true_eq_false, ↓reduceIte, hτ, not_false_eq_true,
            ENNReal.mul_top hr_ne, ENNReal.expNeg_top, NNReal.coe_zero]
        · have hne' : τ ω + σ ω ≠ ⊤ := by simp only [ne_eq, ENNReal.add_eq_top, hτ, hσ, or_self,
            not_false_eq_true]
          simp only [hne', ne_eq, not_false_eq_true, ↓reduceIte, hτ]
    rw [integral_congr_ae hcongr, hitting_factor_overshoot h htop hr x,
      ivanovs_identity_overshoot_of_pos h htop hr hx]
  rcases hq.eq_or_lt with rfl | hq_pos
  · let r : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1)⁻¹
    have hr_pos : ∀ n : ℕ, 0 < r n := fun n ↦ by dsimp only [r]; positivity
    have hr_tendsto : Tendsto r atTop (𝓝[>] (0 : ℝ)) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall hr_pos⟩
      have h1 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa [r, one_div] using h1
    let F : ℕ → Ω → ℝ := fun n ω ↦
      if firstHittingTime L {-x} ω ≠ ⊤
      then ((ENNReal.expNeg (ENNReal.ofReal (r n) * firstHittingTime L {-x} ω) : ℝ≥0) : ℝ)
      else 0
    let F_lim : Ω → ℝ := fun ω ↦
      if firstHittingTime L {-x} ω ≠ ⊤
      then ((ENNReal.expNeg (ENNReal.ofReal 0 * firstHittingTime L {-x} ω) : ℝ≥0) : ℝ)
      else 0
    let twoStage : Ω → ℝ≥0∞ := fun ω ↦
      firstDownCrossing (L · ω) (-x) +
        firstUpCrossing (fun s ↦
          L ((firstDownCrossing (L · ω) (-x)).toReal + s) ω -
            L (firstDownCrossing (L · ω) (-x)).toReal ω)
          (downCrossingOvershoot L x ω)
    have hm_twoStage : Measurable twoStage := measurable_twoStage_firstHitting hL x
    have hF_meas : ∀ n : ℕ, AEStronglyMeasurable (F n) P := fun n ↦ by
      let G : Ω → ℝ := fun ω ↦
        if twoStage ω ≠ ⊤
        then ((ENNReal.expNeg (ENNReal.ofReal (r n) * twoStage ω) : ℝ≥0) : ℝ)
        else 0
      have hm_G : Measurable G := by
        have hm_set : MeasurableSet {ω : Ω | twoStage ω ≠ ⊤} :=
          (hm_twoStage (measurableSet_singleton ⊤)).compl
        exact Measurable.ite hm_set
          (NNReal.continuous_coe.measurable.comp
            (ENNReal.continuous_expNeg.measurable.comp
              (measurable_const.mul hm_twoStage)))
          measurable_const
      refine hm_G.aestronglyMeasurable.congr ?_
      filter_upwards [hae_twoStage] with ω hω
      dsimp only [G, F]
      have hω' : twoStage ω = firstHittingTime L {-x} ω := hω.symm
      rw [hω']
    have hF_bound : ∀ (n : ℕ) (ω : Ω), ‖F n ω‖ ≤ (1 : ℝ) := fun n ω ↦ by
      dsimp only [F]
      split_ifs
      · rw [Real.norm_of_nonneg (NNReal.coe_nonneg _)]
        exact NNReal.coe_le_one.mpr (ENNReal.expNeg_le_one _)
      · simp
    have hF_lim : ∀ᵐ ω ∂P, Tendsto (fun n ↦ F n ω) atTop (𝓝 (F_lim ω)) := by
      refine ae_of_all _ fun ω ↦ ?_
      by_cases hτ : firstHittingTime L {-x} ω = ⊤
      · simp [F, F_lim, hτ]
      · simp only [F, F_lim, ne_eq, hτ, not_false_eq_true, ↓reduceIte, ENNReal.ofReal_zero,
          zero_mul, ENNReal.expNeg_zero, NNReal.coe_one]
        have h_eq : ∀ n : ℕ,
            ((ENNReal.expNeg (ENNReal.ofReal (r n) * firstHittingTime L {-x} ω) : ℝ≥0) : ℝ) =
              Real.exp (-(r n * (firstHittingTime L {-x} ω).toReal)) := fun n ↦ by
          nth_rw 1 [← ENNReal.ofReal_toReal hτ]
          rw [← ENNReal.ofReal_mul (hr_pos n).le]
          exact expNeg_ofReal_coe (mul_nonneg (hr_pos n).le ENNReal.toReal_nonneg)
        simp_rw [h_eq]
        have h_exp : Tendsto (fun n ↦ -(r n * (firstHittingTime L {-x} ω).toReal))
            atTop (𝓝 0) := by
          have h0 : Tendsto r atTop (𝓝 0) := hr_tendsto.mono_right nhdsWithin_le_nhds
          simpa using (h0.mul_const (firstHittingTime L {-x} ω).toReal).neg
        have h_comp : Tendsto (fun n ↦ Real.exp (-(r n * (firstHittingTime L {-x} ω).toReal)))
            atTop (𝓝 (Real.exp 0)) := Real.continuous_exp.continuousAt.tendsto.comp h_exp
        simpa [Real.exp_zero] using h_comp
    have h_lhs : Tendsto (fun n ↦ ∫ ω, F n ω ∂P) atTop (𝓝 (∫ ω, F_lim ω ∂P)) :=
      tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ)) hF_meas
        (integrable_const (1 : ℝ)) (fun n ↦ ae_of_all _ (hF_bound n)) hF_lim
    have hΦ_lim : Tendsto (fun n ↦ laplaceRightInverse ψ (r n)) atTop
        (𝓝 (laplaceRightInverse ψ 0)) :=
      (((continuousOn_laplaceRightInverse h.convexOn_psi h.continuousOn_psi h.psi_zero htop) 0
        le_rfl).tendsto.mono_left (nhdsWithin_mono _ Ioi_subset_Ici_self)).comp hr_tendsto
    have hderiv_lim : Tendsto (fun n ↦ deriv ψ (laplaceRightInverse ψ (r n))) atTop
        (𝓝 (deriv ψ (laplaceRightInverse ψ 0))) :=
      (tendsto_deriv_psi_laplaceRightInverse_nhdsGT h htop hderiv).comp hr_tendsto
    have hW_lim : Tendsto (fun n ↦ canonicalScaleFunction P L ψ (r n) x) atTop (𝓝 (W x)) :=
      (tendsto_canonicalScaleFunction_nhdsGT h htop hW x).comp hr_tendsto
    have h_rhs : Tendsto (fun n ↦ ∫ ω, F n ω ∂P) atTop
        (𝓝 (Real.exp (laplaceRightInverse ψ 0 * x) -
          deriv ψ (laplaceRightInverse ψ 0) * W x)) := by
      simp_rw [show ∀ n, ∫ ω, F n ω ∂P = Real.exp (laplaceRightInverse ψ (r n) * x) -
          deriv ψ (laplaceRightInverse ψ (r n)) * canonicalScaleFunction P L ψ (r n) x from
        fun n ↦ h_pos (hr_pos n)]
      exact ((Real.continuous_exp.continuousAt.tendsto.comp
        (hΦ_lim.mul_const x)).sub (hderiv_lim.mul hW_lim))
    exact tendsto_nhds_unique h_lhs h_rhs
  · rw [h_pos hq_pos, eq_canonicalScaleFunction_of_isScaleFunction h htop hq_pos hW]

/-- Mapping an `Exp(q)`-distributed real random variable through `ENNReal.ofReal` yields an
`ENNReal.ofReal`-pushforward exponential clock law. -/
theorem hasLaw_ofReal_expMeasure {Ω' : Type*} [MeasurableSpace Ω'] {Pe : Measure Ω'}
    {q : ℝ} {E : Ω' → ℝ} (hE : HasLaw E (expMeasure q) Pe) :
    HasLaw (fun ω' ↦ ENNReal.ofReal (E ω')) ((expMeasure q).map ENNReal.ofReal) Pe :=
  (hasLaw_map ENNReal.measurable_ofReal.aemeasurable).fun_comp hE

/-- Independent exponential-clock bridge (`q ≥ 0`, with `e_0 = ∞` a.s.): for any measurable
`τ : Ω → ℝ≥0∞` and independent clock `eq : Ω' → ℝ≥0∞`,
`P ⊗ Pe (τ < eq) = 𝔼_P[1_{τ < ∞} exp (-q τ)]`. -/
theorem prob_prod_lt_expClock_eq {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} {Pe : Measure Ω'} [IsProbabilityMeasure Pe]
    {τ : Ω → ℝ≥0∞} (hτ : Measurable τ) {eq : Ω' → ℝ≥0∞} (heq_meas : Measurable eq)
    {q : ℝ} (hq : 0 ≤ q) (heq_zero : q = 0 → ∀ᵐ ω' ∂Pe, eq ω' = ⊤)
    (heq_pos : 0 < q → HasLaw eq ((expMeasure q).map ENNReal.ofReal) Pe) :
    (P.prod Pe).real {p : Ω × Ω' | τ p.1 < eq p.2} =
      ∫ ω, (if τ ω ≠ ⊤
        then ((ENNReal.expNeg (ENNReal.ofReal q * τ ω) : ℝ≥0) : ℝ)
        else 0) ∂P := by
  let S : Set (Ω × Ω') := {p | τ p.1 < eq p.2}
  have hS : MeasurableSet S :=
    measurableSet_lt (hτ.comp measurable_fst) (heq_meas.comp measurable_snd)
  let φ : Ω → ℝ := fun ω ↦
    if τ ω ≠ ⊤ then ((ENNReal.expNeg (ENNReal.ofReal q * τ ω) : ℝ≥0) : ℝ) else 0
  have hφ_nn : 0 ≤ᵐ[P] φ := ae_of_all _ fun ω ↦ by
    dsimp only [φ]
    split_ifs <;> positivity
  have hφ_meas : Measurable φ := by
    have hm_set : MeasurableSet {ω : Ω | τ ω ≠ ⊤} :=
      (hτ (measurableSet_singleton ⊤)).compl
    exact Measurable.ite hm_set
      (NNReal.continuous_coe.measurable.comp
        (ENNReal.continuous_expNeg.measurable.comp (measurable_const.mul hτ)))
      measurable_const
  have hslice : ∀ ω : Ω, ENNReal.ofReal (φ ω) = Pe {ω' | τ ω < eq ω'} := fun ω ↦ by
    by_cases hτ_top : τ ω = ⊤
    · simp [φ, hτ_top]
    · rcases hq.eq_or_lt with rfl | hq_pos
      · have hae_lt : ∀ᵐ ω' ∂Pe, τ ω < eq ω' := by
          filter_upwards [heq_zero rfl] with ω' hω'
          rw [hω']
          exact lt_top_iff_ne_top.mpr hτ_top
        have hPe1 : Pe {ω' | τ ω < eq ω'} = 1 := by
          have : {ω' | τ ω < eq ω'} =ᵐ[Pe] univ :=
            ae_iff.mpr (by simpa using ae_iff.mp hae_lt)
          rw [measure_congr this, measure_univ]
        simp [φ, hτ_top, hPe1]
      · set t := (τ ω).toReal
        have ht_nn : 0 ≤ t := ENNReal.toReal_nonneg
        have hτ_eq : τ ω = ENNReal.ofReal t := (ENNReal.ofReal_toReal hτ_top).symm
        have hPe_eq : Pe {ω' | τ ω < eq ω'} = (expMeasure q) (Ioi t) := by
          have hpre : {ω' | τ ω < eq ω'} = eq ⁻¹' Ioi (ENNReal.ofReal t) := by
            ext ω'; simp [hτ_eq]
          rw [hpre, ← Measure.map_apply heq_meas measurableSet_Ioi, (heq_pos hq_pos).map_eq,
            Measure.map_apply ENNReal.measurable_ofReal measurableSet_Ioi]
          congr 1
          ext u
          simp only [mem_preimage, mem_Ioi]
          exact ENNReal.ofReal_lt_ofReal_iff_of_nonneg ht_nn
        rw [hPe_eq, TauCeti.Probability.measure_Ioi_expMeasure hq_pos t]
        simp only [ht_nn, ↓reduceIte]
        dsimp only [φ]
        simp only [ne_eq, hτ_top, not_false_eq_true, ↓reduceIte]
        rw [hτ_eq, ← ENNReal.ofReal_mul hq, expNeg_ofReal_coe (mul_nonneg hq ht_nn)]
  rw [MeasureTheory.integral_eq_lintegral_of_nonneg_ae hφ_nn hφ_meas.aestronglyMeasurable]
  simp_rw [hslice]
  rw [measureReal_def, Measure.prod_apply hS]
  rfl

/-- **Ivanovs's identity (`eq:Ivanovs_identity`)** directly in terms of `P(τ_{-x} < e_q)` for
all `q ≥ 0` with `ψ'(Φ_q) > 0` and all `x ≥ 0`:
`W^{(q)}(x) = (ψ'(Φ_q))⁻¹ (e^{Φ_q x} - (P ⊗ Pe)(τ_{-x} < e_q))`. -/
theorem ivanovs_identity {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} {Pe : Measure Ω'} [IsProbabilityMeasure Pe]
    {L : ℝ → Ω → ℝ} {ψ : ℝ → ℝ} (h : HasLaplaceExponent P L ψ)
    (htop : Tendsto ψ atTop atTop) {q : ℝ} (hq : 0 ≤ q)
    (hderiv : 0 < deriv ψ (laplaceRightInverse ψ q))
    {W : ℝ → ℝ} (hW : IsScaleFunction ψ q W)
    {eq : Ω' → ℝ≥0∞} (heq_meas : Measurable eq)
    (heq_zero : q = 0 → ∀ᵐ ω' ∂Pe, eq ω' = ⊤)
    (heq_pos : 0 < q → HasLaw eq ((expMeasure q).map ENNReal.ofReal) Pe)
    {x : ℝ} (hx : 0 ≤ x) :
    let Φq := laplaceRightInverse ψ q
    W x = (deriv ψ Φq)⁻¹ *
      (Real.exp (Φq * x) -
        (P.prod Pe).real {p : Ω × Ω' | firstHittingTime L {-x} p.1 < eq p.2}) := by
  have := h.isProbabilityMeasure
  have hL := h.isLevyProcess
  let twoStage : Ω → ℝ≥0∞ := fun ω ↦
    firstDownCrossing (L · ω) (-x) +
      firstUpCrossing (fun s ↦
        L ((firstDownCrossing (L · ω) (-x)).toReal + s) ω -
          L (firstDownCrossing (L · ω) (-x)).toReal ω)
        (downCrossingOvershoot L x ω)
  have hae_twoStage := firstHittingTime_eq_twoStage_ae h htop hx
  have hae_prod : ∀ᵐ p ∂(P.prod Pe), firstHittingTime L {-x} p.1 = twoStage p.1 :=
    (Measure.quasiMeasurePreserving_fst (μ := P) (ν := Pe)).ae hae_twoStage
  have hset_eq : {p : Ω × Ω' | firstHittingTime L {-x} p.1 < eq p.2} =ᵐ[P.prod Pe]
      {p : Ω × Ω' | twoStage p.1 < eq p.2} := by
    filter_upwards [hae_prod] with p hp
    simp only [hp]
  have hprob_eq := prob_prod_lt_expClock_eq (P := P) (measurable_twoStage_firstHitting hL x)
    heq_meas hq heq_zero heq_pos
  have hcongr_int :
      (fun ω ↦ if twoStage ω ≠ ⊤
        then ((ENNReal.expNeg (ENNReal.ofReal q * twoStage ω) : ℝ≥0) : ℝ)
        else 0) =ᵐ[P]
        fun ω ↦ if firstHittingTime L {-x} ω ≠ ⊤
          then ((ENNReal.expNeg (ENNReal.ofReal q * firstHittingTime L {-x} ω) : ℝ≥0) : ℝ)
          else 0 := by
    filter_upwards [hae_twoStage] with ω hω
    have hω' : twoStage ω = firstHittingTime L {-x} ω := hω.symm
    rw [hω']
  rw [measureReal_congr hset_eq, hprob_eq, integral_congr_ae hcongr_int,
    ivanovs_identity_expNeg h htop hq hderiv hW hx]
  have hne : deriv ψ (laplaceRightInverse ψ q) ≠ 0 := hderiv.ne'
  field_simp
  ring

/-- **Bounded-variation hitting-probability identity `(5.5)` (`eq:hitting_bv_final`)** for all
`q ≥ 0` with `ψ'(Φ_q) > 0` and all `x ≥ 0`:
`P(τ_{-x} < e_q) = Ψ e^{G x} ν`. -/
theorem bv_hitting_prob_eq {Ω Ω' ι : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    [Fintype ι] [DecidableEq ι] {P : Measure Ω} {Pe : Measure Ω'} [IsProbabilityMeasure Pe]
    {L : ℝ → Ω → ℝ} {d lam q : ℝ} (hd : 0 < d) (hlam : 0 < lam) (hq : 0 ≤ q)
    {α : ι → ℝ} {T : Matrix ι ι ℝ} (hME : IsStandardizedMatrixExponentialRep α T)
    (hL : HasLaplaceExponent P L (meLaplaceExponent d 0 lam α T (-(T *ᵥ (1 : ι → ℝ)))))
    (hderiv :
      0 < deriv (meLaplaceExponent d 0 lam α T (-(T *ᵥ (1 : ι → ℝ))))
        (laplaceRightInverse (meLaplaceExponent d 0 lam α T (-(T *ᵥ (1 : ι → ℝ)))) q))
    {eq : Ω' → ℝ≥0∞} (heq_meas : Measurable eq)
    (heq_zero : q = 0 → ∀ᵐ ω' ∂Pe, eq ω' = ⊤)
    (heq_pos : 0 < q → HasLaw eq ((expMeasure q).map ENNReal.ofReal) Pe)
    {x : ℝ} (hx : 0 ≤ x) :
    (P.prod Pe).real {p : Ω × Ω' | firstHittingTime L {-x} p.1 < eq p.2} =
      bvPsiLim d lam q α T ⬝ᵥ
        (NormedSpace.exp (x • bvGenerator T (bvPsiLim d lam q α T)) *ᵥ
          bvNu d lam q α T) := by
  have htop := tendsto_meLaplaceExponent_atTop (d := d) (Or.inl ⟨rfl, hd⟩) lam α T
    (-(T *ᵥ (1 : ι → ℝ)))
  obtain ⟨W, hW⟩ :
      ∃ W : ℝ → ℝ, IsScaleFunction (meLaplaceExponent d 0 lam α T (-(T *ᵥ (1 : ι → ℝ)))) q W := by
    rcases hq.eq_or_lt with rfl | hq_pos
    · exact exists_isScaleFunction_zero hL htop
    · exact ⟨_, isScaleFunction_canonicalScaleFunction hL htop hq_pos⟩
  have h_iv := ivanovs_identity hL htop hq hderiv hW heq_meas heq_zero heq_pos hx
  have h_bv := (theorem_scaleFnBV hd hlam hq hME hderiv hW).1 x hx
  have hne : (deriv (meLaplaceExponent d 0 lam α T (-(T *ᵥ (1 : ι → ℝ))))
      (laplaceRightInverse (meLaplaceExponent d 0 lam α T (-(T *ᵥ (1 : ι → ℝ)))) q))⁻¹ ≠ 0 :=
    inv_ne_zero hderiv.ne'
  have h_eq := mul_left_cancel₀ hne (h_iv.symm.trans h_bv)
  linarith

/-- **Unbounded-variation hitting-probability identity `(5.10)` (`eq:hitting_ubv`)** for all
`q ≥ 0` with `ψ'(Φ_q) > 0` and all `x ≥ 0`:
`P(τ_{-x} < e_q) = (e_1^-)ᵀ e^{G x} V`. -/
theorem uv_hitting_prob_eq {Ω Ω' ι : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    [Fintype ι] [DecidableEq ι] {P : Measure Ω} {Pe : Measure Ω'} [IsProbabilityMeasure Pe]
    {L : ℝ → Ω → ℝ} {d σ lam q : ℝ} (hσ : 0 < σ) (hlam : 0 < lam) (hq : 0 ≤ q)
    {α : ι → ℝ} {T : Matrix ι ι ℝ} (hME : IsStandardizedMatrixExponentialRep α T)
    (hL : HasLaplaceExponent P L (meLaplaceExponent d σ lam α T (-(T *ᵥ (1 : ι → ℝ)))))
    (hderiv :
      0 < deriv (meLaplaceExponent d σ lam α T (-(T *ᵥ (1 : ι → ℝ))))
        (laplaceRightInverse (meLaplaceExponent d σ lam α T (-(T *ᵥ (1 : ι → ℝ)))) q))
    {eq : Ω' → ℝ≥0∞} (heq_meas : Measurable eq)
    (heq_zero : q = 0 → ∀ᵐ ω' ∂Pe, eq ω' = ⊤)
    (heq_pos : 0 < q → HasLaw eq ((expMeasure q).map ENNReal.ofReal) Pe)
    {x : ℝ} (hx : 0 ≤ x) :
    (P.prod Pe).real {p : Ω × Ω' | firstHittingTime L {-x} p.1 < eq p.2} =
      uvBasisE1 ι ⬝ᵥ
        (NormedSpace.exp (x • uvGenerator (uvALim d σ lam q α T) (uvBLim d σ lam q α T) T) *ᵥ
          uvVecV d σ lam q α T) := by
  have htop := tendsto_meLaplaceExponent_atTop (d := d) (Or.inr hσ.ne') lam α T
    (-(T *ᵥ (1 : ι → ℝ)))
  obtain ⟨W, hW⟩ :
      ∃ W : ℝ → ℝ, IsScaleFunction (meLaplaceExponent d σ lam α T (-(T *ᵥ (1 : ι → ℝ)))) q W := by
    rcases hq.eq_or_lt with rfl | hq_pos
    · exact exists_isScaleFunction_zero hL htop
    · exact ⟨_, isScaleFunction_canonicalScaleFunction hL htop hq_pos⟩
  have h_iv := ivanovs_identity hL htop hq hderiv hW heq_meas heq_zero heq_pos hx
  have h_uv := (theorem_scaleFnUV hσ hlam hq hME hderiv hW).1 x hx
  have hne : (deriv (meLaplaceExponent d σ lam α T (-(T *ᵥ (1 : ι → ℝ))))
      (laplaceRightInverse (meLaplaceExponent d σ lam α T (-(T *ᵥ (1 : ι → ℝ)))) q))⁻¹ ≠ 0 :=
    inv_ne_zero hderiv.ne'
  have h_eq := mul_left_cancel₀ hne (h_iv.symm.trans h_uv)
  linarith

end IvanovsHittingIdentity

/-! ### 3. Theorem 5.3: Wiener–Hopf Factorization for Brownian Motion -/

section BrownianWienerHopf

/-- Identification of the paper's downward Wiener–Hopf rate `whOmega` with
`ProbabilityTheory.brownianWienerHopfOmega`. -/
theorem whOmega_eq_brownianWienerHopfOmega {σ : ℝ} (hσ : σ ≠ 0) (d lam q : ℝ) :
    whOmega σ d lam q = brownianWienerHopfOmega d σ (lam + q) := by
  have hsub := whOmega_sub_whEta hσ d lam q
  have hadd := whOmega_add_whEta hσ d lam q
  rw [brownianWienerHopfOmega_apply]
  have h2 : 2 * whOmega σ d lam q =
      2 * ((Real.sqrt (d ^ 2 + 2 * σ ^ 2 * (lam + q)) + d) / σ ^ 2) := by
    calc 2 * whOmega σ d lam q
        = (whOmega σ d lam q + whEta σ d lam q) + (whOmega σ d lam q - whEta σ d lam q) := by ring
      _ = 2 * Real.sqrt (d ^ 2 + 2 * σ ^ 2 * (lam + q)) / σ ^ 2 + 2 * d / σ ^ 2 := by
            rw [hadd, hsub]
      _ = 2 * ((Real.sqrt (d ^ 2 + 2 * σ ^ 2 * (lam + q)) + d) / σ ^ 2) := by ring
  linarith

/-- Identification of the paper's upward Wiener–Hopf rate `whEta` with
`ProbabilityTheory.brownianWienerHopfEta`. -/
theorem whEta_eq_brownianWienerHopfEta {σ : ℝ} (hσ : σ ≠ 0) (d lam q : ℝ) :
    whEta σ d lam q = brownianWienerHopfEta d σ (lam + q) := by
  have hsub := whOmega_sub_whEta hσ d lam q
  have hadd := whOmega_add_whEta hσ d lam q
  rw [brownianWienerHopfEta_apply]
  have h2 : 2 * whEta σ d lam q =
      2 * ((Real.sqrt (d ^ 2 + 2 * σ ^ 2 * (lam + q)) - d) / σ ^ 2) := by
    calc 2 * whEta σ d lam q
        = (whOmega σ d lam q + whEta σ d lam q) - (whOmega σ d lam q - whEta σ d lam q) := by ring
      _ = 2 * Real.sqrt (d ^ 2 + 2 * σ ^ 2 * (lam + q)) / σ ^ 2 - 2 * d / σ ^ 2 := by
            rw [hadd, hsub]
      _ = 2 * ((Real.sqrt (d ^ 2 + 2 * σ ^ 2 * (lam + q)) - d) / σ ^ 2) := by ring
  linarith

/-- **Theorem 5.3 (Wiener–Hopf factorization for Brownian motion, `eq:wiener_hopf_factors`)**:
for a filtered Brownian motion `B` with continuous paths, drift `d`, volatility `σ ≠ 0`, an a.s.
finite stopping time `U`, and an independent `Exp(λ + q)` horizon `E` (`λ + q > 0`), the stage
drop `W_U - min_{[0, E]} W_{U + t}` and stage rise `W_{U + E} - min_{[0, E]} W_{U + t}` are
independent exponential random variables with rates `whOmega σ d lam q` and `whEta σ d lam q`,
and the pair is independent of the stopped `σ`-algebra `hU.measurableSpace`. -/
theorem theorem_wienerHopf_brownianMotion {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ}
    (hB : TauCeti.Probability.IsFilteredPreBrownianReal ℱ B P)
    (hcont : ∀ ω, Continuous (B · ω)) {U : Ω → WithTop ℝ≥0} (hU : IsStoppingTime ℱ U)
    (hU_fin : ∀ᵐ ω ∂P, U ω ≠ ⊤) (d : ℝ) {σ lam q : ℝ} (hσ : σ ≠ 0) (hlq : 0 < lam + q)
    {E : Ω → ℝ} (hE_meas : Measurable E) (hE : HasLaw E (expMeasure (lam + q)) P)
    (hindep : Indep (⨆ t, ℱ t) (MeasurableSpace.comap E inferInstance) P) :
    HasLaw (brownianStageDrop (driftedBrownian d σ B) U E) (expMeasure (whOmega σ d lam q)) P ∧
      HasLaw (brownianStageRise (driftedBrownian d σ B) U E) (expMeasure (whEta σ d lam q)) P ∧
      IndepFun (brownianStageDrop (driftedBrownian d σ B) U E)
        (brownianStageRise (driftedBrownian d σ B) U E) P ∧
      Indep
        (MeasurableSpace.comap
          (fun ω ↦ (brownianStageDrop (driftedBrownian d σ B) U E ω,
                    brownianStageRise (driftedBrownian d σ B) U E ω)) inferInstance)
        hU.measurableSpace P := by
  rw [whOmega_eq_brownianWienerHopfOmega hσ, whEta_eq_brownianWienerHopfEta hσ]
  exact ⟨hB.hasLaw_brownianStageDrop hcont hU hU_fin d hσ hlq hE_meas hE hindep,
    hB.hasLaw_brownianStageRise hcont hU hU_fin d hσ hlq hE_meas hE hindep,
    hB.indepFun_brownianStageDrop_rise hcont hU hU_fin d hσ hlq hE_meas hE hindep,
    (hB.hasLaw_and_indep_brownianStageDrop_prod_rise hcont hU hU_fin d hσ hlq hE_meas hE hindep).2⟩

/-- Natural-filtration specialization of `theorem_wienerHopf_brownianMotion`. -/
theorem theorem_wienerHopf_brownianMotion_natural {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P)
    (hmeas : ∀ t, Measurable (B t)) (hcont : ∀ ω, Continuous (B · ω))
    {U : Ω → WithTop ℝ≥0}
    (hU : IsStoppingTime (Filtration.natural B fun t ↦ (hmeas t).stronglyMeasurable) U)
    (hU_fin : ∀ᵐ ω ∂P, U ω ≠ ⊤) (d : ℝ) {σ lam q : ℝ} (hσ : σ ≠ 0) (hlq : 0 < lam + q)
    {E : Ω → ℝ} (hE_meas : Measurable E) (hE : HasLaw E (expMeasure (lam + q)) P)
    (hindep : IndepFun (fun ω t ↦ B t ω) E P) :
    HasLaw (brownianStageDrop (driftedBrownian d σ B) U E) (expMeasure (whOmega σ d lam q)) P ∧
      HasLaw (brownianStageRise (driftedBrownian d σ B) U E) (expMeasure (whEta σ d lam q)) P ∧
      IndepFun (brownianStageDrop (driftedBrownian d σ B) U E)
        (brownianStageRise (driftedBrownian d σ B) U E) P ∧
      Indep
        (MeasurableSpace.comap
          (fun ω ↦ (brownianStageDrop (driftedBrownian d σ B) U E ω,
                    brownianStageRise (driftedBrownian d σ B) U E ω)) inferInstance)
        hU.measurableSpace P := by
  let hsm : ∀ t, StronglyMeasurable (B t) := fun t ↦ (hmeas t).stronglyMeasurable
  have hfilt : TauCeti.Probability.IsFilteredPreBrownianReal (Filtration.natural B hsm) B P :=
    hB.toIsPreBrownianReal.isFilteredPreBrownianReal_natural hsm
  have hle : (⨆ t, Filtration.natural B hsm t) ≤
      MeasurableSpace.comap (fun ω t ↦ B t ω) inferInstance := by
    refine iSup_le fun t ↦ ?_
    rw [Filtration.natural_eq_comap]
    have hcomp : (fun ω (j : Set.Iic t) ↦ B j ω) =
        (fun (γ : ℝ≥0 → ℝ) (j : Set.Iic t) ↦ γ j) ∘ (fun ω u ↦ B u ω) := rfl
    rw [hcomp, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono
      (measurable_pi_iff.mpr fun j : Set.Iic t ↦ measurable_pi_apply j.1).comap_le
  exact theorem_wienerHopf_brownianMotion hfilt hcont hU hU_fin d hσ hlq hE_meas hE
    (indep_of_indep_of_le_left (IndepFun_iff_Indep _ _ _ |>.mp hindep) hle)

end BrownianWienerHopf

end Papers.arxiv_2604_08889
