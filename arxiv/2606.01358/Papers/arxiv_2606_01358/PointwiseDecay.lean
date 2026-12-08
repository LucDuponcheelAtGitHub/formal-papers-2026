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
public import Mathlib.MeasureTheory.Function.L2Space
public import Papers.arxiv_2606_01358.HydrodynamicIdentities
public import Papers.arxiv_2606_01358.LinearizedDuhamel
public import Papers.arxiv_2606_01358.LinearizedSemigroup
public import Papers.arxiv_2606_01358.PointwiseDecayBounds
public import Papers.arxiv_2606_01358.WeightedCollisionBounds

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Papers.arxiv_2606_01358.CollisionFreqAsymptotics
import Papers.arxiv_2606_01358.LinearizedOperator
import Papers.arxiv_2606_01358.LinearizedOperatorL2
import Papers.arxiv_2606_01358.LinearizedSpectralGap

/-!
# Pointwise Decay for the Linearized FPUT Semigroup (Lemmas 8.8, 8.10, Theorem 10, Theorem 7)

Formalizes the bulk energy ODE, pointwise Duhamel iteration steps, and the six-step iterative
pointwise decay estimate from Section 8.4 and Section 8.1 of Pierre Germain, Joonhyun La, and
Angeliki Menegaki, *A review on the kinetic theory of oscillator chains* (`arXiv:2606.01358v1`),
under standard Lean axioms:

* **Lemma 8.8** (`exists_bulkL2EnergySq_decay`, `exists_l2_decay_of_edge_bound`):
  bulk energy decay $m(t) \lesssim_\alpha \langle t \rangle^{2e-\alpha}$ and total $L^2$ decay
  $\|e^{tL} g_0\|_{L^2} \lesssim_\alpha \langle t \rangle^{e - \alpha/2}$ from edge $L^\infty$
  control $q(t) \le \langle t \rangle^e$ for $0 < \alpha < 3/5$.
* **Lemma 8.10** (`exists_pointwise_step_global`, `exists_pointwise_step_bulk`):
  global pointwise Duhamel bound $|g(t,\xi)| \le |g_0(\xi)| + C \omega(\xi)^{3/2}
  \langle t \rangle^{b+1+\delta}$ (for $b > -1$) and bulk pointwise bound
  $|g(t,\xi)| \le C \omega(\xi)^{-1/6} \langle t \rangle^{b+\delta}$ on $\mathcal{B}_{t,\alpha}$.
* **Theorem 10** (`fputLinearizedSemigroup_pointwise_decay`) and **Overview Theorem 7**
  (`overview_thm7_decay_linear_semigroup`,
  `fputLinearizedSemigroup_pointwise_decay_of_memWeighted`):
  $\|\omega^\mu e^{tL} g_0\|_{L^\infty} \le C \langle t \rangle^{-\frac{3}{5}(\mu+\nu)+\delta}
  \|\omega^{-\nu} g_0\|_{L^\infty}$ for all $\beta \ge 0$, $\gamma > 0$,
  $\mu, \nu \in [1/6, 1/2]$, and $\delta > 0$.
-/

public section
noncomputable section

open Set Filter Topology MeasureTheory PhononBoltzmann
open scoped ENNReal NNReal InnerProductSpace Matrix

namespace Papers.arxiv_2606_01358

private abbrev T := AddCircle (2 * Real.pi)
local notation "μB" => brillouinMeasure
local instance instFactTwoPiPosPd : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
local instance instFactOneLeTwoPd : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

private lemma hpos_pd {β γ : ℝ} (hβ : 0 ≤ β) (hγ : 0 < γ) :
    ∀ ξ : T, 0 < β * fputDispersion ξ + γ :=
  fun ξ ↦ add_pos_of_nonneg_of_pos (mul_nonneg hβ (fputDispersion_nonneg ξ)) hγ

/-! ### 1. Elementary Decay, Integral Cauchy–Schwarz, and Orthogonality Helpers -/

section Helpers

private lemma continuous_timeBracket : Continuous timeBracket := by
  rw [timeBracket_def]; exact continuous_const.add continuous_abs

private lemma one_le_const_mul_timeBracket_rpow {T_hi p t : ℝ} (hT : 0 ≤ T_hi) (ht : 0 ≤ t)
    (htT : t ≤ T_hi) : 1 ≤ max 1 ((10 + T_hi) ^ (-p)) * timeBracket t ^ p := by
  have htb_pos : 0 < timeBracket t := timeBracket_pos t
  have htb_le : timeBracket t ≤ 10 + T_hi := by rw [timeBracket_eq_of_nonneg ht]; linarith
  rcases le_or_gt 0 p with hp | hp
  · have h1 : 1 ≤ timeBracket t ^ p := Real.one_le_rpow (by linarith [ten_le_timeBracket t]) hp
    nlinarith [le_max_left (1 : ℝ) ((10 + T_hi) ^ (-p))]
  · have hmul := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos htb_pos htb_le hp.le)
      (Real.rpow_nonneg (by linarith : 0 ≤ 10 + T_hi) (-p))
    rw [← Real.rpow_add (by linarith : (0 : ℝ) < 10 + T_hi), neg_add_cancel, Real.rpow_zero] at hmul
    exact hmul.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg htb_pos.le p))

private lemma exists_exp_neg_rpow_le {a c : ℝ} (ha : 0 < a) (hc : 0 < c) (p : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 1 ≤ x → Real.exp (-c * x ^ a) ≤ C * x ^ p := by
  obtain ⟨N, hN⟩ := exists_nat_ge (-p / a)
  refine ⟨(N.factorial : ℝ) / c ^ N, by positivity, fun x hx ↦ ?_⟩
  have hx_pos : 0 < x := lt_of_lt_of_le zero_lt_one hx
  have hpow : x ^ (-p) ≤ (x ^ a) ^ N :=
    (Real.rpow_le_rpow_of_exponent_le hx ((div_le_iff₀ ha).mp hN)).trans_eq
      (by rw [mul_comm, Real.rpow_mul hx_pos.le, Real.rpow_natCast])
  have hlow : (c ^ N / (N.factorial : ℝ)) * x ^ (-p) ≤ Real.exp (c * x ^ a) :=
    ((mul_le_mul_of_nonneg_left hpow (by positivity)).trans_eq
      (by rw [mul_pow, div_mul_eq_mul_div])).trans
      (Real.pow_div_factorial_le_exp (c * x ^ a) (by positivity) N)
  have hinv := inv_anti₀ (by positivity : 0 < (c ^ N / (N.factorial : ℝ)) * x ^ (-p)) hlow
  rw [show -c * x ^ a = -(c * x ^ a) by ring, Real.exp_neg]
  exact hinv.trans_eq (by rw [mul_inv, inv_div, ← Real.rpow_neg hx_pos.le, neg_neg])

private lemma setIntegral_abs_sq_le {f : T → ℝ} (hf : MemLp f 2 μB) (S : Set T) :
    (∫ ξ in S, |f ξ| ∂μB) ^ 2 ≤ brillouinMeasure.real S * ∫ ξ in S, |f ξ| ^ 2 ∂μB := by
  have hint1 : IntegrableOn (fun ξ ↦ |f ξ|) S μB := (hf.integrable one_le_two).norm.integrableOn
  have hint2 : IntegrableOn (fun ξ ↦ |f ξ| ^ 2) S μB := by
    simpa only [sq_abs] using hf.integrable_sq.integrableOn
  set A := ∫ ξ in S, |f ξ| ^ 2 ∂μB; set B := ∫ ξ in S, |f ξ| ∂μB; set M := brillouinMeasure.real S
  by_cases hμ0 : μB S = 0
  · have hM0 : M = 0 := by dsimp only [M]; rw [Measure.real_def, hμ0, ENNReal.toReal_zero]
    have hB0 : B = 0 := by
      dsimp only [B]; rw [Measure.restrict_eq_zero.mpr hμ0, integral_zero_measure]
    rw [hB0, hM0]; norm_num
  · have hM_pos : 0 < M := ENNReal.toReal_pos hμ0 (measure_ne_top μB S)
    set r := B / M
    have hquad_nn : 0 ≤ ∫ ξ in S, (|f ξ| - r) ^ 2 ∂μB := integral_nonneg fun _ ↦ sq_nonneg _
    have hexpand : ∫ ξ in S, (|f ξ| - r) ^ 2 ∂μB = A - 2 * r * B + r ^ 2 * M := by
      have hsub : IntegrableOn (fun ξ ↦ |f ξ| ^ 2 - (2 * r) * |f ξ|) S μB :=
        hint2.sub (hint1.const_mul (2 * r))
      rw [show (fun ξ ↦ (|f ξ| - r) ^ 2) = fun ξ ↦ (|f ξ| ^ 2 - (2 * r) * |f ξ|) + r ^ 2 by
        ext ξ; ring, integral_add hsub (integrable_const _),
        integral_sub hint2 (hint1.const_mul (2 * r)), integral_const_mul, setIntegral_const,
        smul_eq_mul]
      dsimp only [A, B, M]; ring
    rw [hexpand] at hquad_nn
    have hmul := mul_nonneg hM_pos.le hquad_nn
    rw [show M * (A - 2 * r * B + r ^ 2 * M) = M * A - B ^ 2 by
      dsimp only [r]; field_simp [hM_pos.ne']; ring] at hmul
    linarith

private lemma edgeL2EnergySq_le_of_indicator {α t : ℝ} {g : ℝ → T → ℝ} {u : Lp ℝ 2 μB}
    (hg : g t = (u : T → ℝ)) (hmem : MemLp ((edgeSet t α).indicator (g t)) ⊤ μB) :
    edgeL2EnergySq α g t ≤ 2 * timeBracket t ^ (-α) * edgeEssSupNorm α g t ^ 2 := by
  have hae_ess : ∀ᵐ ξ ∂μB, |((edgeSet t α).indicator (g t)) ξ| ≤ edgeEssSupNorm α g t := by
    filter_upwards [ae_le_eLpNormEssSup (f := (edgeSet t α).indicator (g t)) (μ := μB)] with ξ hξ
    have hle := hξ.trans eLpNormEssSup_le_eLpNorm_top
    rwa [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_toReal hmem.eLpNorm_lt_top.ne,
      ← edgeEssSupNorm_apply α g t, ENNReal.ofReal_le_ofReal_iff (edgeEssSupNorm_nonneg α g t)]
      at hle
  have hae_rest : ∀ᵐ ξ ∂(brillouinMeasure.restrict (edgeSet t α)),
      |g t ξ| ^ 2 ≤ edgeEssSupNorm α g t ^ 2 := by
    filter_upwards [ae_restrict_of_ae hae_ess,
      ae_restrict_mem (measurableSet_edgeSet t α)] with ξ hξ hmem_e
    rw [Set.indicator_of_mem hmem_e] at hξ; exact pow_le_pow_left₀ (abs_nonneg _) hξ 2
  have hint_sq : IntegrableOn (fun ξ ↦ |g t ξ| ^ 2) (edgeSet t α) μB := by
    rw [hg]; simpa only [sq_abs] using (Lp.memLp u).integrable_sq.integrableOn
  rw [edgeL2EnergySq_apply]
  exact ((integral_mono_ae hint_sq (integrable_const _) hae_rest).trans_eq
    (by rw [setIntegral_const, smul_eq_mul])).trans
    (mul_le_mul_of_nonneg_right (brillouinMeasure_real_edgeSet_le t α) (sq_nonneg _))

private lemma brillouinMeasure_real_le_two_pi (S : Set T) :
    brillouinMeasure.real S ≤ 2 * Real.pi := by
  rw [Measure.real_def]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top
    ((measure_mono (subset_univ S)).trans_eq brillouinMeasure_univ)).trans_eq
    (ENNReal.toReal_ofReal Real.two_pi_pos.le)

/-- Characterization of orthogonality to `rayleighJeansSpanL2` via vanishing integrals against
$\mathfrak{f}_{\beta,\gamma}$ and $\omega \mathfrak{f}_{\beta,\gamma}$. -/
theorem mem_orthogonal_rayleighJeansSpanL2_iff_integrals {β γ : ℝ}
    (hpos : ∀ ξ, 0 < β * fputDispersion ξ + γ) (u : Lp ℝ 2 brillouinMeasure) :
    u ∈ (rayleighJeansSpanL2 β γ hpos)ᗮ ↔
      (∫ ξ, rayleighJeans fputDispersion β γ ξ *
          (u : AddCircle (2 * Real.pi) → ℝ) ξ ∂brillouinMeasure = 0) ∧
      (∫ ξ, fputDispersion ξ * rayleighJeans fputDispersion β γ ξ *
          (u : AddCircle (2 * Real.pi) → ℝ) ξ ∂brillouinMeasure = 0) := by
  have h0 : ⟪rayleighJeansL2 β γ hpos, u⟫_ℝ =
      ∫ ξ, rayleighJeans fputDispersion β γ ξ * (u : T → ℝ) ξ ∂μB := by
    rw [MeasureTheory.L2.inner_def]
    refine integral_congr_ae ((rayleighJeansL2_coeFn β γ hpos).mono fun ξ hξ ↦ ?_)
    dsimp only; rw [RCLike.inner_apply, conj_trivial, hξ, mul_comm]
  have h1 : ⟪dispMulRayleighJeansL2 β γ hpos, u⟫_ℝ =
      ∫ ξ, fputDispersion ξ * rayleighJeans fputDispersion β γ ξ * (u : T → ℝ) ξ ∂μB := by
    rw [MeasureTheory.L2.inner_def]
    refine integral_congr_ae ((dispMulRayleighJeansL2_coeFn β γ hpos).mono fun ξ hξ ↦ ?_)
    dsimp only; rw [RCLike.inner_apply, conj_trivial, hξ, mul_comm]
  rw [Submodule.mem_orthogonal, ← h0, ← h1]
  constructor
  · intro hu
    exact ⟨hu _ (mem_rayleighJeansSpanL2_iff.mpr ⟨1, 0, by simp⟩),
      hu _ (mem_rayleighJeansSpanL2_iff.mpr ⟨0, 1, by simp⟩)⟩
  · rintro ⟨hu0, hu1⟩ z hz
    obtain ⟨a, b, rfl⟩ := mem_rayleighJeansSpanL2_iff.mp hz
    rw [inner_add_left, inner_smul_left, inner_smul_left, hu0, hu1]; simp

end Helpers

/-! ### 2. Lemma 8.8: Bulk Energy ODE and $L^2$ Decay from Edge Control -/

section BulkEnergyODE

private def kernelBasis (β γ : ℝ) : Fin 2 → T → ℝ
  | 0 => rayleighJeans fputDispersion β γ
  | 1 => fun ξ ↦ fputDispersion ξ * rayleighJeans fputDispersion β γ ξ

private lemma integrable_lp_mul_bdd {u : Lp ℝ 2 μB} {φ : T → ℝ} {Cf : ℝ}
    (hφ_c : Continuous φ) (hφ_bd : ∀ ξ, 0 ≤ φ ξ ∧ φ ξ ≤ Cf) :
    Integrable (fun ξ ↦ (u : T → ℝ) ξ * φ ξ) μB :=
  (((Lp.memLp u).integrable one_le_two).norm.const_mul Cf).mono'
    ((Lp.aestronglyMeasurable u).mul hφ_c.aestronglyMeasurable)
    (Eventually.of_forall fun ξ ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hφ_bd ξ).1, mul_comm Cf]
      exact mul_le_mul_of_nonneg_left (hφ_bd ξ).2 (abs_nonneg _))

private lemma abs_setIntegral_mul_bdd_le {u : Lp ℝ 2 μB} {φ : T → ℝ} {Cf : ℝ}
    (hφ_c : Continuous φ) (hφ_bd : ∀ ξ, 0 ≤ φ ξ ∧ φ ξ ≤ Cf) (S : Set T) :
    |∫ ξ in S, (u : T → ℝ) ξ * φ ξ ∂μB| ≤ Cf * ∫ ξ in S, |(u : T → ℝ) ξ| ∂μB := by
  have hint_abs : IntegrableOn (fun ξ ↦ Cf * |(u : T → ℝ) ξ|) S μB :=
    (((Lp.memLp u).integrable one_le_two).norm.const_mul Cf).integrableOn
  have hint_m : IntegrableOn (fun ξ ↦ |(u : T → ℝ) ξ * φ ξ|) S μB :=
    (integrable_lp_mul_bdd hφ_c hφ_bd).norm.integrableOn
  calc |∫ ξ in S, (u : T → ℝ) ξ * φ ξ ∂μB|
      ≤ ∫ ξ in S, |(u : T → ℝ) ξ * φ ξ| ∂μB := abs_integral_le_integral_abs
    _ ≤ ∫ ξ in S, Cf * |(u : T → ℝ) ξ| ∂μB := integral_mono hint_m hint_abs fun ξ ↦ by
        rw [abs_mul, abs_of_nonneg (hφ_bd ξ).1, mul_comm Cf]
        exact mul_le_mul_of_nonneg_left (hφ_bd ξ).2 (abs_nonneg _)
    _ = Cf * ∫ ξ in S, |(u : T → ℝ) ξ| ∂μB := integral_const_mul _ _

private lemma bulk_dissipation_ineq {β γ α Cf C_G δ ca : ℝ} (hβ : 0 ≤ β) (hγ : 0 < γ)
    (hα0 : 0 < α) (hCf0 : 0 < Cf) (hC_G : 0 < C_G) (hδ : 0 < δ) (hca : 0 < ca)
    (hfb : ∀ ξ : T, 0 ≤ rayleighJeans fputDispersion β γ ξ ∧
      rayleighJeans fputDispersion β γ ξ ≤ Cf)
    (hprop85 : ∀ g : Lp ℝ 2 μB,
      (∀ φ ∈ rayleighJeansSpanL2 β γ (hpos_pd hβ hγ),
        ∫ ξ, fputCollisionFreq β γ ξ * ((g : T → ℝ) ξ * (φ : T → ℝ) ξ) ∂μB = 0) →
      δ * ∫ ξ, fputCollisionFreq β γ ξ * ((g : T → ℝ) ξ) ^ 2 ∂μB ≤
        -⟪fputLinearizedOpLp β γ (hpos_pd hβ hγ) g, g⟫_ℝ)
    (ha_bd : ∀ ξ : T, ca * fputDispersion ξ ^ (5 / 3 : ℝ) ≤ fputCollisionFreq β γ ξ)
    {s : ℝ} (hG_unit : IsUnit (gramMatrixSet β γ (bulkSet s α)))
    (hG_inv : ∀ v : Fin 2 → ℝ, ∀ i : Fin 2,
      |((gramMatrixSet β γ (bulkSet s α))⁻¹ *ᵥ v) i| ≤ C_G * (|v 0| + |v 1|))
    {w : Lp ℝ 2 μB} (hw_orth : w ∈ (rayleighJeansSpanL2 β γ (hpos_pd hβ hγ))ᗮ) :
    let K₁ : ℝ := 3 + 192 * Real.pi ^ 2 * C_G ^ 2 * Cf ^ 4
    let K₂ : ℝ := 192 * Real.pi * C_G ^ 2 * Cf ^ 4
    let c_ode : ℝ := 2 * δ * ca * (1 / Real.pi) ^ (5 / 3 : ℝ) / K₁
    c_ode * timeBracket s ^ (-(5 * α / 3)) *
        (bulkL2EnergySq α (fun _ ↦ (w : T → ℝ)) s -
          K₂ * timeBracket s ^ (-α) * edgeL2EnergySq α (fun _ ↦ (w : T → ℝ)) s) ≤
      -2 * ⟪fputLinearizedOpLp β γ (hpos_pd hβ hγ) w, w⟫_ℝ := by
  let hpos := hpos_pd hβ hγ
  have hbasis_c : ∀ i : Fin 2, Continuous (kernelBasis β γ i) := fun i ↦ by
    fin_cases i
    · exact rayleighJeans_fput_continuous hpos
    · exact continuous_fputDispersion.mul (rayleighJeans_fput_continuous hpos)
  have hbasis_bd : ∀ i : Fin 2, ∀ ξ : T, 0 ≤ kernelBasis β γ i ξ ∧ kernelBasis β γ i ξ ≤ Cf :=
    fun i ξ ↦ by
      fin_cases i
      · exact hfb ξ
      · exact ⟨mul_nonneg (fputDispersion_nonneg ξ) (hfb ξ).1,
          (mul_le_mul (fputDispersion_le_one ξ) (hfb ξ).2 (hfb ξ).1 zero_le_one).trans_eq
            (one_mul _)⟩
  have htb_pos : 0 < timeBracket s := timeBracket_pos s
  set g_perp := fputWeightedPerp β γ hβ hγ w
  obtain ⟨c₀, c₁, hc_eq, _, horth_a, hinner_eq, _⟩ := exists_weighted_kernel_decomp hβ hγ w
  set P : ℝ := ∫ ξ in bulkSet s α, |(g_perp : T → ℝ) ξ| ^ 2 ∂μB
  set n_s : ℝ := edgeL2EnergySq α (fun _ ↦ (w : T → ℝ)) s
  set m_s : ℝ := bulkL2EnergySq α (fun _ ↦ (w : T → ℝ)) s
  have hP_nn : 0 ≤ P := integral_nonneg fun _ ↦ sq_nonneg _
  set G_s := gramMatrixSet β γ (bulkSet s α)
  set v : Fin 2 → ℝ := fun i ↦
    -(∫ ξ in bulkSet s α, (g_perp : T → ℝ) ξ * kernelBasis β γ i ξ ∂μB +
      ∫ ξ in edgeSet s α, (w : T → ℝ) ξ * kernelBasis β γ i ξ ∂μB)
  have hw_sum_ae : (w : T → ℝ) =ᵐ[μB] fun ξ ↦
      (g_perp : T → ℝ) ξ + (c₀ * kernelBasis β γ 0 ξ + c₁ * kernelBasis β γ 1 ξ) := by
    have hdecomp : w = g_perp + (c₀ • rayleighJeansL2 β γ hpos +
        c₁ • dispMulRayleighJeansL2 β γ hpos) := by
      have : w - g_perp = c₀ • rayleighJeansL2 β γ hpos +
          c₁ • dispMulRayleighJeansL2 β γ hpos := hc_eq
      rw [← this]; abel
    filter_upwards [Lp.ext_iff.mp hdecomp,
      Lp.coeFn_add g_perp (c₀ • rayleighJeansL2 β γ hpos + c₁ • dispMulRayleighJeansL2 β γ hpos),
      Lp.coeFn_add (c₀ • rayleighJeansL2 β γ hpos) (c₁ • dispMulRayleighJeansL2 β γ hpos),
      Lp.coeFn_smul c₀ (rayleighJeansL2 β γ hpos),
      Lp.coeFn_smul c₁ (dispMulRayleighJeansL2 β γ hpos),
      rayleighJeansL2_coeFn β γ hpos, dispMulRayleighJeansL2_coeFn β γ hpos]
      with ξ h1 h2 h3 h4 h5 hf0 hf1
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h2 h3 h4 h5
    rw [h1, h2, h3, h4, h5, hf0, hf1]; rfl
  have hG_eq : G_s *ᵥ ![c₀, c₁] = v := by
    ext i
    have h0_int : ∫ ξ, (w : T → ℝ) ξ * kernelBasis β γ i ξ ∂μB = 0 := by
      have hpair := (mem_orthogonal_rayleighJeansSpanL2_iff_integrals hpos w).mp hw_orth
      fin_cases i
      · exact (integral_congr_ae (Eventually.of_forall fun _ ↦ mul_comm _ _)).trans hpair.1
      · exact (integral_congr_ae (Eventually.of_forall fun _ ↦ mul_comm _ _)).trans hpair.2
    have hsplit_i : ∫ ξ in bulkSet s α, (w : T → ℝ) ξ * kernelBasis β γ i ξ ∂μB +
        ∫ ξ in edgeSet s α, (w : T → ℝ) ξ * kernelBasis β γ i ξ ∂μB = 0 := by
      rw [bulkSet_def, add_comm, integral_add_compl (measurableSet_edgeSet s α)
        (integrable_lp_mul_bdd (hbasis_c i) (hbasis_bd i))]
      exact h0_int
    have hint_gp : IntegrableOn (fun ξ ↦ (g_perp : T → ℝ) ξ * kernelBasis β γ i ξ)
        (bulkSet s α) μB := (integrable_lp_mul_bdd (hbasis_c i) (hbasis_bd i)).integrableOn
    have hint_b : ∀ j : Fin 2, IntegrableOn
        (fun ξ ↦ kernelBasis β γ j ξ * kernelBasis β γ i ξ) (bulkSet s α) μB := fun j ↦
      (((hbasis_c j).mul (hbasis_c i)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)).integrableOn
    have hbulk_eq : ∫ ξ in bulkSet s α, (w : T → ℝ) ξ * kernelBasis β γ i ξ ∂μB =
        (∫ ξ in bulkSet s α, (g_perp : T → ℝ) ξ * kernelBasis β γ i ξ ∂μB) +
          (c₀ * ∫ ξ in bulkSet s α, kernelBasis β γ 0 ξ * kernelBasis β γ i ξ ∂μB +
            c₁ * ∫ ξ in bulkSet s α, kernelBasis β γ 1 ξ * kernelBasis β γ i ξ ∂μB) := by
      have hae_b : (fun ξ ↦ (w : T → ℝ) ξ * kernelBasis β γ i ξ)
          =ᵐ[brillouinMeasure.restrict (bulkSet s α)]
          fun ξ ↦ (g_perp : T → ℝ) ξ * kernelBasis β γ i ξ +
            (c₀ * (kernelBasis β γ 0 ξ * kernelBasis β γ i ξ) +
              c₁ * (kernelBasis β γ 1 ξ * kernelBasis β γ i ξ)) :=
        ae_restrict_of_ae (hw_sum_ae.mono fun ξ hξ ↦ by dsimp only; rw [hξ]; ring)
      have hlin : IntegrableOn (fun ξ ↦ c₀ * (kernelBasis β γ 0 ξ * kernelBasis β γ i ξ) +
          c₁ * (kernelBasis β γ 1 ξ * kernelBasis β γ i ξ)) (bulkSet s α) μB :=
        ((hint_b 0).const_mul c₀).add ((hint_b 1).const_mul c₁)
      rw [integral_congr_ae hae_b, integral_add hint_gp hlin,
        integral_add ((hint_b 0).const_mul c₀) ((hint_b 1).const_mul c₁),
        integral_const_mul, integral_const_mul]
    have hrow : (G_s *ᵥ ![c₀, c₁]) i =
        c₀ * ∫ ξ in bulkSet s α, kernelBasis β γ 0 ξ * kernelBasis β γ i ξ ∂μB +
          c₁ * ∫ ξ in bulkSet s α, kernelBasis β γ 1 ξ * kernelBasis β γ i ξ ∂μB := by
      rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      fin_cases i
      · simp only [G_s, Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
          gramMatrixSet_zero_zero, gramMatrixSet_zero_one, kernelBasis]
        rw [mul_comm _ c₀, mul_comm _ c₁]
        congr 2; exact integral_congr_ae (Eventually.of_forall fun _ ↦ mul_comm _ _)
      · simp only [G_s, Fin.mk_one, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
          gramMatrixSet_one_zero, gramMatrixSet_one_one, kernelBasis]
        rw [mul_comm _ c₀, mul_comm _ c₁]
        congr 2; exact integral_congr_ae (Eventually.of_forall fun _ ↦ mul_comm _ _)
    dsimp only [v]; linarith
  have hc_eq_inv : ![c₀, c₁] = G_s⁻¹ *ᵥ v := by
    rw [← hG_eq, Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul G_s ((Matrix.isUnit_iff_isUnit_det G_s).mp hG_unit),
      Matrix.one_mulVec]
  have hv_sq : ∀ i : Fin 2, |v i| ^ 2 ≤
      2 * Cf ^ 2 * (2 * Real.pi * P + 2 * timeBracket s ^ (-α) * n_s) := fun i ↦ by
    have hb1 := abs_setIntegral_mul_bdd_le (u := g_perp) (hbasis_c i) (hbasis_bd i) (bulkSet s α)
    have hb2 := abs_setIntegral_mul_bdd_le (u := w) (hbasis_c i) (hbasis_bd i) (edgeSet s α)
    have hcs_b : (∫ ξ in bulkSet s α, |(g_perp : T → ℝ) ξ| ∂μB) ^ 2 ≤ 2 * Real.pi * P :=
      (setIntegral_abs_sq_le (Lp.memLp g_perp) (bulkSet s α)).trans
        (mul_le_mul_of_nonneg_right (brillouinMeasure_real_le_two_pi _) hP_nn)
    have hcs_e : (∫ ξ in edgeSet s α, |(w : T → ℝ) ξ| ∂μB) ^ 2 ≤
        2 * timeBracket s ^ (-α) * n_s := by
      simpa only [n_s, edgeL2EnergySq_apply] using
        (setIntegral_abs_sq_le (Lp.memLp w) (edgeSet s α)).trans
          (mul_le_mul_of_nonneg_right (brillouinMeasure_real_edgeSet_le s α)
            (integral_nonneg fun _ ↦ sq_nonneg _))
    have hv_tri : |v i| ≤ Cf * ∫ ξ in bulkSet s α, |(g_perp : T → ℝ) ξ| ∂μB +
        Cf * ∫ ξ in edgeSet s α, |(w : T → ℝ) ξ| ∂μB := by
      dsimp only [v]; rw [abs_neg]; exact (abs_add_le _ _).trans (add_le_add hb1 hb2)
    have h1 := pow_le_pow_left₀ (abs_nonneg _) hv_tri 2
    nlinarith [sq_nonneg (Cf * ∫ ξ in bulkSet s α, |(g_perp : T → ℝ) ξ| ∂μB -
      Cf * ∫ ξ in edgeSet s α, |(w : T → ℝ) ξ| ∂μB), sq_nonneg Cf]
  have hc_sq : c₀ ^ 2 + c₁ ^ 2 ≤
      16 * C_G ^ 2 * Cf ^ 2 * (2 * Real.pi * P + 2 * timeBracket s ^ (-α) * n_s) := by
    have hc0_le : |c₀| ≤ C_G * (|v 0| + |v 1|) := by
      have h0 := congrFun hc_eq_inv 0; simp only [Matrix.cons_val_zero] at h0
      rw [h0]; exact hG_inv v 0
    have hc1_le : |c₁| ≤ C_G * (|v 0| + |v 1|) := by
      have h1 := congrFun hc_eq_inv 1; simp only [Matrix.cons_val_one, Matrix.cons_val_zero] at h1
      rw [h1]; exact hG_inv v 1
    have h0 : c₀ ^ 2 ≤ C_G ^ 2 * (|v 0| + |v 1|) ^ 2 := by
      rw [← sq_abs c₀, ← mul_pow]; exact pow_le_pow_left₀ (abs_nonneg _) hc0_le 2
    have h1 : c₁ ^ 2 ≤ C_G ^ 2 * (|v 0| + |v 1|) ^ 2 := by
      rw [← sq_abs c₁, ← mul_pow]; exact pow_le_pow_left₀ (abs_nonneg _) hc1_le 2
    nlinarith [sq_nonneg (|v 0| - |v 1|), hv_sq 0, hv_sq 1, sq_nonneg C_G]
  set K₁ : ℝ := 3 + 192 * Real.pi ^ 2 * C_G ^ 2 * Cf ^ 4
  set K₂ : ℝ := 192 * Real.pi * C_G ^ 2 * Cf ^ 4
  have hK₁_pos : 0 < K₁ := by positivity
  have hm_le_P : m_s ≤ K₁ * P + K₂ * timeBracket s ^ (-α) * n_s := by
    have hae_sq : ∀ᵐ ξ ∂(brillouinMeasure.restrict (bulkSet s α)),
        |(w : T → ℝ) ξ| ^ 2 ≤ 3 * |(g_perp : T → ℝ) ξ| ^ 2 + 3 * Cf ^ 2 * (c₀ ^ 2 + c₁ ^ 2) := by
      filter_upwards [ae_restrict_of_ae hw_sum_ae] with ξ hξ
      rw [hξ, sq_abs, sq_abs]
      have hbd_sq : ∀ (i : Fin 2) (c : ℝ), (c * kernelBasis β γ i ξ) ^ 2 ≤ Cf ^ 2 * c ^ 2 :=
        fun i c ↦ by
          rw [mul_pow, mul_comm (Cf ^ 2)]
          exact mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (hbasis_bd i ξ).1 (hbasis_bd i ξ).2 2) (sq_nonneg c)
      nlinarith [sq_nonneg ((g_perp : T → ℝ) ξ - c₀ * kernelBasis β γ 0 ξ),
        sq_nonneg (c₀ * kernelBasis β γ 0 ξ - c₁ * kernelBasis β γ 1 ξ),
        sq_nonneg (c₁ * kernelBasis β γ 1 ξ - (g_perp : T → ℝ) ξ), hbd_sq 0 c₀, hbd_sq 1 c₁]
    have hint_w2 : IntegrableOn (fun ξ ↦ |(w : T → ℝ) ξ| ^ 2) (bulkSet s α) μB := by
      simpa only [sq_abs] using (Lp.memLp w).integrable_sq.integrableOn
    have hint_p2 : IntegrableOn (fun ξ ↦ |(g_perp : T → ℝ) ξ| ^ 2) (bulkSet s α) μB := by
      simpa only [sq_abs] using (Lp.memLp g_perp).integrable_sq.integrableOn
    have hm_step : m_s ≤ 3 * P + 6 * Real.pi * Cf ^ 2 * (c₀ ^ 2 + c₁ ^ 2) := by
      have h1 : m_s ≤ 3 * P + brillouinMeasure.real (bulkSet s α) *
          (3 * Cf ^ 2 * (c₀ ^ 2 + c₁ ^ 2)) := by
        dsimp only [m_s]; rw [bulkL2EnergySq_apply]
        exact (integral_mono_ae hint_w2 ((hint_p2.const_mul 3).add (integrable_const _))
          hae_sq).trans_eq (by
          dsimp only [Pi.add_apply]
          rw [integral_add (hint_p2.const_mul 3) (integrable_const _), integral_const_mul,
            setIntegral_const, smul_eq_mul])
      have h2 := mul_le_mul_of_nonneg_right (brillouinMeasure_real_le_two_pi (bulkSet s α))
        (by positivity : 0 ≤ 3 * Cf ^ 2 * (c₀ ^ 2 + c₁ ^ 2))
      linarith
    have hpi_nn : 0 ≤ Real.pi := Real.pi_pos.le
    calc m_s ≤ 3 * P + 6 * Real.pi * Cf ^ 2 * (c₀ ^ 2 + c₁ ^ 2) := hm_step
      _ ≤ 3 * P + 6 * Real.pi * Cf ^ 2 *
            (16 * C_G ^ 2 * Cf ^ 2 * (2 * Real.pi * P + 2 * timeBracket s ^ (-α) * n_s)) := by
          gcongr
      _ = K₁ * P + K₂ * timeBracket s ^ (-α) * n_s := by dsimp only [K₁, K₂]; ring
  have hdiss_P : 2 * δ * ca * (1 / Real.pi) ^ (5 / 3 : ℝ) *
        timeBracket s ^ (-(5 * α / 3)) * P ≤ -2 * ⟪fputLinearizedOpLp β γ hpos w, w⟫_ℝ := by
    have hco := hprop85 g_perp horth_a
    have ha_lb_bulk : ∀ ξ ∈ bulkSet s α,
        ca * (1 / Real.pi) ^ (5 / 3 : ℝ) * timeBracket s ^ (-(5 * α / 3)) *
          |(g_perp : T → ℝ) ξ| ^ 2 ≤
        fputCollisionFreq β γ ξ * ((g_perp : T → ℝ) ξ) ^ 2 := fun ξ hξ ↦ by
      have hpow := Real.rpow_le_rpow (by positivity)
        (fputDispersion_ge_on_bulkSet hα0.le hξ) (by norm_num : (0 : ℝ) ≤ 5 / 3)
      rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg htb_pos.le _),
        ← Real.rpow_mul htb_pos.le, show -α * (5 / 3 : ℝ) = -(5 * α / 3) by ring] at hpow
      rw [sq_abs]
      exact mul_le_mul_of_nonneg_right
        (((mul_le_mul_of_nonneg_left hpow hca.le).trans (ha_bd ξ)).trans_eq' (by ring))
        (sq_nonneg _)
    obtain ⟨Ca_top, _, ha_top⟩ := exists_bound_fputCollisionFreq hpos
    have hint_a : Integrable (fun ξ ↦ fputCollisionFreq β γ ξ * ((g_perp : T → ℝ) ξ) ^ 2) μB :=
      ((Lp.memLp g_perp).integrable_sq.const_mul Ca_top).mono'
        ((fputCollisionFreq_continuous hpos).aestronglyMeasurable.mul
          ((Lp.aestronglyMeasurable g_perp).pow 2))
        (Eventually.of_forall fun ξ ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (fputCollisionFreq_nonneg hpos ξ)
            (sq_nonneg _))]
          exact mul_le_mul_of_nonneg_right (ha_top ξ) (sq_nonneg _))
    have hint_p2 : IntegrableOn (fun ξ ↦ |(g_perp : T → ℝ) ξ| ^ 2) (bulkSet s α) μB := by
      simpa only [sq_abs] using (Lp.memLp g_perp).integrable_sq.integrableOn
    have hbulk_a : ca * (1 / Real.pi) ^ (5 / 3 : ℝ) * timeBracket s ^ (-(5 * α / 3)) * P ≤
        ∫ ξ, fputCollisionFreq β γ ξ * ((g_perp : T → ℝ) ξ) ^ 2 ∂μB := by
      calc ca * (1 / Real.pi) ^ (5 / 3 : ℝ) * timeBracket s ^ (-(5 * α / 3)) * P
          = ∫ ξ in bulkSet s α, ca * (1 / Real.pi) ^ (5 / 3 : ℝ) *
              timeBracket s ^ (-(5 * α / 3)) * |(g_perp : T → ℝ) ξ| ^ 2 ∂μB :=
            (integral_const_mul _ _).symm
        _ ≤ ∫ ξ in bulkSet s α, fputCollisionFreq β γ ξ * ((g_perp : T → ℝ) ξ) ^ 2 ∂μB :=
            setIntegral_mono_on (hint_p2.const_mul _) hint_a.integrableOn
              (measurableSet_bulkSet s α) ha_lb_bulk
        _ ≤ ∫ ξ, fputCollisionFreq β γ ξ * ((g_perp : T → ℝ) ξ) ^ 2 ∂μB :=
            setIntegral_le_integral hint_a (Eventually.of_forall fun ξ ↦
              mul_nonneg (fputCollisionFreq_nonneg hpos ξ) (sq_nonneg _))
    have hstep := mul_le_mul_of_nonneg_left hbulk_a (by positivity : 0 ≤ 2 * δ)
    have hco2 : 2 * δ * ∫ ξ, fputCollisionFreq β γ ξ * ((g_perp : T → ℝ) ξ) ^ 2 ∂μB ≤
        -2 * ⟪fputLinearizedOpLp β γ hpos w, w⟫_ℝ := by linarith [hinner_eq]
    exact (le_of_eq (by ring)).trans (hstep.trans hco2)
  set c_ode : ℝ := 2 * δ * ca * (1 / Real.pi) ^ (5 / 3 : ℝ) / K₁
  have h2 := mul_le_mul_of_nonneg_left (by linarith : m_s - K₂ * timeBracket s ^ (-α) * n_s ≤
    K₁ * P) (mul_nonneg (by positivity : 0 ≤ c_ode) (Real.rpow_nonneg htb_pos.le (-(5 * α / 3))))
  exact (h2.trans_eq (by dsimp only [c_ode]; field_simp [hK₁_pos.ne'])).trans hdiss_P

/-- **Lemma 8.8** (`\label{lemm:ODEf for m}`, `arXiv:2606.01358v1`, Section 8.4, lines 2869–3001):
for $\beta \ge 0$, $\gamma > 0$, $0 < \alpha < 3/5$, and $e \in \mathbb{R}$, any solution
$g(t) = e^{tL} g_0$ with $g_0 \in (\mathrm{Ker}\,L)^\perp$, $\|g_0\|_{L^2} \le 1$, and edge
essential supremum $q(t) \le \langle t \rangle^e$ satisfies
$m(t) \le C \langle t \rangle^{2e - \alpha}$ for all $t \ge 0$. -/
theorem exists_bulkL2EnergySq_decay {β γ α e : ℝ} (hβ : 0 ≤ β) (hγ : 0 < γ)
    (hα0 : 0 < α) (hα : α < 3 / 5) :
    ∃ C : ℝ, 0 < C ∧ ∀ (g₀ : Lp ℝ 2 brillouinMeasure),
      g₀ ∈ (rayleighJeansSpanL2 β γ
        (fun ξ ↦ add_pos_of_nonneg_of_pos (mul_nonneg hβ (fputDispersion_nonneg ξ)) hγ))ᗮ →
      ‖g₀‖ ≤ 1 →
      (∀ t : ℝ, 0 ≤ t → MemLp ((edgeSet t α).indicator
        (fputLinearizedSemigroupLp β γ
          (fun ξ ↦ add_pos_of_nonneg_of_pos (mul_nonneg hβ (fputDispersion_nonneg ξ)) hγ)
          t g₀ : AddCircle (2 * Real.pi) → ℝ)) ⊤ brillouinMeasure) →
      (∀ t : ℝ, 0 ≤ t → edgeEssSupNorm α
        (fun s ↦ (fputLinearizedSemigroupLp β γ
          (fun ξ ↦ add_pos_of_nonneg_of_pos (mul_nonneg hβ (fputDispersion_nonneg ξ)) hγ)
          s g₀ : AddCircle (2 * Real.pi) → ℝ)) t ≤ timeBracket t ^ e) →
      ∀ t : ℝ, 0 ≤ t → bulkL2EnergySq α
        (fun s ↦ (fputLinearizedSemigroupLp β γ
          (fun ξ ↦ add_pos_of_nonneg_of_pos (mul_nonneg hβ (fputDispersion_nonneg ξ)) hγ)
          s g₀ : AddCircle (2 * Real.pi) → ℝ)) t ≤ C * timeBracket t ^ (2 * e - α) := by
  let hpos := hpos_pd hβ hγ
  obtain ⟨cf, Cf, hcf, hle_f, hfb⟩ := exists_bounds_rayleighJeans_fput hpos
  have hCf0 : 0 < Cf := hcf.trans_le hle_f
  obtain ⟨δ, hδ, hprop85⟩ := fputLinearizedOpLp_coercive_of_weighted_orthogonal hβ hγ
  obtain ⟨ca, _, hca, _, ha_bd⟩ := exists_fputCollisionFreq_asymptotics hpos
  obtain ⟨T₀, C_G, hT₀, hC_G, hGram⟩ := exists_bulkGramMatrix_inv_bound hpos hα0
  set K₁ : ℝ := 3 + 192 * Real.pi ^ 2 * C_G ^ 2 * Cf ^ 4
  set K₂ : ℝ := 192 * Real.pi * C_G ^ 2 * Cf ^ 4
  have hK₁_pos : 0 < K₁ := by positivity
  have hK₂_nn : 0 ≤ K₂ := by positivity
  set c_ode : ℝ := 2 * δ * ca * (1 / Real.pi) ^ (5 / 3 : ℝ) / K₁
  have hc_ode_pos : 0 < c_ode := by positivity
  set a_exp : ℝ := 1 - 5 * α / 3; have ha_exp_pos : 0 < a_exp := by dsimp only [a_exp]; linarith
  set c_I : ℝ := c_ode / a_exp; have hc_I_pos : 0 < c_I := by positivity
  set C_rhs : ℝ := 2 * c_ode * (1 + K₂); have hC_rhs_pos : 0 < C_rhs := by positivity
  obtain ⟨C_exp, hC_exp, hexp_bd⟩ := exists_exp_neg_rpow_le ha_exp_pos hc_I_pos (2 * e - α)
  obtain ⟨C_int, hC_int, hint_bd⟩ :=
    exists_exp_integral_rpow_bound ha_exp_pos hc_I_pos (2 * e - 8 * α / 3)
  set C_init : ℝ := max 1 ((10 + T₀) ^ (-(2 * e - α)))
  set C_final : ℝ := max C_init (C_exp * Real.exp (c_I * timeBracket T₀ ^ a_exp) + C_rhs * C_int)
  refine ⟨C_final, lt_of_lt_of_le (lt_of_lt_of_le zero_lt_one (le_max_left _ _)) (le_max_left _ _),
    fun g₀ hg₀_orth hg₀_norm hmem hq t ht ↦ ?_⟩
  let u : ℝ → Lp ℝ 2 μB := fun s ↦ fputLinearizedSemigroupLp β γ hpos s g₀
  let g : ℝ → T → ℝ := fun s ↦ (u s : T → ℝ); let E : ℝ → ℝ := fun s ↦ ‖u s‖ ^ 2
  have hE_le1 : ∀ s : ℝ, 0 ≤ s → E s ≤ 1 := fun s hs ↦ by
    have hns : ‖u s‖ ≤ 1 := (norm_fputLinearizedSemigroupLp_le hpos hs g₀).trans hg₀_norm
    dsimp only [E]; nlinarith [norm_nonneg (u s)]
  have hsplit_E : ∀ s : ℝ, bulkL2EnergySq α g s + edgeL2EnergySq α g s = E s := fun s ↦
    bulkL2EnergySq_add_edgeL2EnergySq_eq_norm_sq α (u s) EventuallyEq.rfl
  have hm_le_E : ∀ s : ℝ, bulkL2EnergySq α g s ≤ E s := fun s ↦ by
    linarith [hsplit_E s, edgeL2EnergySq_nonneg α g s]
  by_cases ht_le : t ≤ T₀
  · exact (hm_le_E t).trans ((hE_le1 t ht).trans ((one_le_const_mul_timeBracket_rpow hT₀ ht
      ht_le).trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (Real.rpow_nonneg (timeBracket_nonneg t) _))))
  · push Not at ht_le
    have hE_deriv : ∀ s : ℝ, HasDerivAt E (2 * ⟪fputLinearizedOpLp β γ hpos (u s), u s⟫_ℝ) s :=
      fun s ↦ by
        have hd := (hasDerivAt_fputLinearizedSemigroupLp_apply β γ hpos g₀ s).inner ℝ
          (hasDerivAt_fputLinearizedSemigroupLp_apply β γ hpos g₀ s)
        exact ((hd.congr_of_eventuallyEq (Eventually.of_forall fun r ↦
          (real_inner_self_eq_norm_sq (u r)).symm)).congr_deriv (by rw [real_inner_comm]; ring))
    have hu_cont : Continuous u := Continuous.clm_apply (continuous_iff_continuousAt.mpr fun s ↦
      (hasDerivAt_fputLinearizedSemigroupLp β γ hpos s).continuousAt) continuous_const
    have hE'_cont : Continuous (fun s ↦ 2 * ⟪fputLinearizedOpLp β γ hpos (u s), u s⟫_ℝ) :=
      continuous_const.mul (((fputLinearizedOpLp β γ hpos).continuous.comp hu_cont).inner hu_cont)
    have hode : ∀ s : ℝ, T₀ ≤ s →
        2 * ⟪fputLinearizedOpLp β γ hpos (u s), u s⟫_ℝ +
            c_ode * timeBracket s ^ (-(5 * α / 3)) * E s ≤
          C_rhs * timeBracket s ^ (2 * e - 8 * α / 3) := fun s hs ↦ by
      have hs0 : 0 ≤ s := hT₀.trans hs; have htb_pos : 0 < timeBracket s := timeBracket_pos s
      obtain ⟨_, hG_unit, _, hG_inv⟩ := hGram s hs
      have hdiss := bulk_dissipation_ineq hβ hγ hα0 hCf0 hC_G hδ hca
        (fun ξ ↦ ⟨(hcf.trans_le (hfb ξ).1).le, (hfb ξ).2⟩) hprop85 (fun ξ ↦ (ha_bd ξ).1)
        hG_unit hG_inv (fputLinearizedSemigroupLp_mem_orthogonal hpos s hg₀_orth)
      set n_s : ℝ := edgeL2EnergySq α g s; have hn_nn : 0 ≤ n_s := edgeL2EnergySq_nonneg α g s
      have hn_bd : n_s ≤ 2 * timeBracket s ^ (2 * e - α) := by
        have hq2 : edgeEssSupNorm α g s ^ 2 ≤ timeBracket s ^ (2 * e) :=
          (pow_le_pow_left₀ (edgeEssSupNorm_nonneg α g s) (hq s hs0) 2).trans_eq
            (by rw [← Real.rpow_natCast, ← Real.rpow_mul htb_pos.le]; congr 1; ring)
        exact ((edgeL2EnergySq_le_of_indicator (u := u s) rfl (hmem s hs0)).trans
          (mul_le_mul_of_nonneg_left hq2 (mul_nonneg zero_le_two
            (Real.rpow_nonneg htb_pos.le _)))).trans_eq
          (by rw [mul_assoc, ← Real.rpow_add htb_pos]; congr 2; ring)
      have h1K : 1 + K₂ * timeBracket s ^ (-α) ≤ 1 + K₂ := by
        nlinarith [Real.rpow_le_one_of_one_le_of_nonpos
          (by linarith [ten_le_timeBracket s] : 1 ≤ timeBracket s) (neg_nonpos.mpr hα0.le)]
      have hrhs_n : c_ode * timeBracket s ^ (-(5 * α / 3)) *
            ((1 + K₂ * timeBracket s ^ (-α)) * n_s) ≤
          C_rhs * timeBracket s ^ (2 * e - 8 * α / 3) := by
        have h53_nn : 0 ≤ timeBracket s ^ (-(5 * α / 3)) := Real.rpow_nonneg htb_pos.le _
        calc c_ode * timeBracket s ^ (-(5 * α / 3)) * ((1 + K₂ * timeBracket s ^ (-α)) * n_s)
            ≤ c_ode * timeBracket s ^ (-(5 * α / 3)) *
                ((1 + K₂) * (2 * timeBracket s ^ (2 * e - α))) := by gcongr
          _ = C_rhs * (timeBracket s ^ (-(5 * α / 3)) * timeBracket s ^ (2 * e - α)) := by
              dsimp only [C_rhs]; ring
          _ = C_rhs * timeBracket s ^ (2 * e - 8 * α / 3) := by
              rw [← Real.rpow_add htb_pos]; congr 2; ring
      have hm_eq : bulkL2EnergySq α (fun _ ↦ (u s : T → ℝ)) s = E s - n_s := by
        have h1 : bulkL2EnergySq α (fun _ ↦ (u s : T → ℝ)) s = bulkL2EnergySq α g s := by
          rw [bulkL2EnergySq_apply, bulkL2EnergySq_apply]
        linarith [hsplit_E s]
      have hn_eq : edgeL2EnergySq α (fun _ ↦ (u s : T → ℝ)) s = n_s := by
        rw [edgeL2EnergySq_apply]; exact (edgeL2EnergySq_apply α g s).symm
      rw [hm_eq, hn_eq] at hdiss; linarith
    let Φ : ℝ → ℝ := fun s ↦ Real.exp (c_I * (10 + s) ^ a_exp) * E s
    let Φ' : ℝ → ℝ := fun s ↦ Real.exp (c_I * (10 + s) ^ a_exp) *
      (2 * ⟪fputLinearizedOpLp β γ hpos (u s), u s⟫_ℝ +
        c_ode * (10 + s) ^ (-(5 * α / 3)) * E s)
    have hΦ_deriv : ∀ s ∈ uIcc T₀ t, HasDerivAt Φ (Φ' s) s := fun s hs ↦ by
      have hu_pos : 0 < 10 + s := by linarith [hT₀, (uIcc_of_le ht_le.le ▸ hs).1]
      have hu1 : HasDerivAt (fun r : ℝ ↦ 10 + r) 1 s := by
        simpa using (hasDerivAt_id' s).const_add (10 : ℝ)
      have hpow := ((Real.hasDerivAt_rpow_const (p := a_exp) (Or.inl hu_pos.ne')).comp s
        hu1).congr_deriv (mul_one _)
      refine (((hpow.const_mul c_I).exp).mul (hE_deriv s)).congr_deriv ?_
      have hca_eq : c_I * a_exp = c_ode := div_mul_cancel₀ c_ode ha_exp_pos.ne'
      dsimp only [Φ', Function.comp_apply]
      rw [show a_exp - 1 = -(5 * α / 3) by dsimp only [a_exp]; ring]
      linear_combination
        Real.exp (c_I * (10 + s) ^ a_exp) * (10 + s) ^ (-(5 * α / 3)) * E s * hca_eq
    have hΦ'_cont : ContinuousOn Φ' (Icc T₀ t) := by
      have hu_c : ContinuousOn (fun s : ℝ ↦ 10 + s) (Icc T₀ t) :=
        continuousOn_const.add continuousOn_id
      have hu_ne : ∀ s ∈ Icc T₀ t, (10 + s : ℝ) ≠ 0 := fun s hs ↦ by linarith [hT₀, hs.1]
      exact (Real.continuous_exp.comp_continuousOn (continuousOn_const.mul
        (hu_c.rpow_const fun s hs ↦ Or.inl (hu_ne s hs)))).mul
        (hE'_cont.continuousOn.add ((continuousOn_const.mul
          (hu_c.rpow_const fun s hs ↦ Or.inl (hu_ne s hs))).mul
          ((hu_cont.norm).pow 2).continuousOn))
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hΦ_deriv
      (hΦ'_cont.intervalIntegrable_of_Icc ht_le.le)
    let rhs : ℝ → ℝ := fun s ↦
      Real.exp (c_I * timeBracket s ^ a_exp) * timeBracket s ^ (2 * e - 8 * α / 3)
    have hrhs_cont : Continuous rhs :=
      (Real.continuous_exp.comp (continuous_const.mul
        (continuous_timeBracket.rpow continuous_const fun s ↦ Or.inl (timeBracket_pos s).ne'))).mul
        (continuous_timeBracket.rpow continuous_const fun s ↦ Or.inl (timeBracket_pos s).ne')
    have hΦ_le_int : Φ t - Φ T₀ ≤ C_rhs * ∫ s in (0 : ℝ)..t, rhs s := by
      rw [← hftc, ← intervalIntegral.integral_const_mul]
      refine (intervalIntegral.integral_mono_on ht_le.le
        (hΦ'_cont.intervalIntegrable_of_Icc ht_le.le)
        ((hrhs_cont.const_mul C_rhs).intervalIntegrable T₀ t) fun s hs ↦ ?_).trans
        (intervalIntegral.integral_mono_interval hT₀ ht_le.le le_rfl
          (ae_of_all _ fun s ↦ mul_nonneg hC_rhs_pos.le
            (mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg (timeBracket_nonneg s) _)))
          ((hrhs_cont.const_mul C_rhs).intervalIntegrable 0 t))
      have hs0 : 0 ≤ s := hT₀.trans hs.1
      dsimp only [Φ', rhs]; rw [timeBracket_eq_of_nonneg hs0]
      have h1 := hode s hs.1; rw [timeBracket_eq_of_nonneg hs0] at h1
      exact (mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le).trans_eq (by ring)
    have hE_bd : E t ≤ Real.exp (-c_I * timeBracket t ^ a_exp) * Φ T₀ +
        C_rhs * (Real.exp (-c_I * timeBracket t ^ a_exp) * ∫ s in (0 : ℝ)..t, rhs s) := by
      have hmul := mul_le_mul_of_nonneg_left (by linarith : Φ t ≤ Φ T₀ + C_rhs *
        ∫ s in (0 : ℝ)..t, rhs s) (Real.exp_pos (-c_I * timeBracket t ^ a_exp)).le
      have hcancel : Real.exp (-c_I * timeBracket t ^ a_exp) * Φ t = E t := by
        dsimp only [Φ]; rw [← timeBracket_eq_of_nonneg ht, ← mul_assoc, ← Real.exp_add,
          show -c_I * timeBracket t ^ a_exp + c_I * timeBracket t ^ a_exp = 0 by ring,
          Real.exp_zero, one_mul]
      linarith
    have hΦT₀_le : Φ T₀ ≤ Real.exp (c_I * timeBracket T₀ ^ a_exp) := by
      dsimp only [Φ]; rw [← timeBracket_eq_of_nonneg hT₀]
      exact (mul_le_mul_of_nonneg_left (hE_le1 T₀ hT₀) (Real.exp_pos _).le).trans_eq (mul_one _)
    have hterm1 : Real.exp (-c_I * timeBracket t ^ a_exp) * Φ T₀ ≤
        C_exp * Real.exp (c_I * timeBracket T₀ ^ a_exp) * timeBracket t ^ (2 * e - α) :=
      (mul_le_mul (hexp_bd (timeBracket t) (by linarith [ten_le_timeBracket t])) hΦT₀_le
        (mul_nonneg (Real.exp_pos _).le (sq_nonneg _))
        (mul_nonneg hC_exp.le (Real.rpow_nonneg (timeBracket_nonneg t) _))).trans_eq (by ring)
    have hterm2 : C_rhs * (Real.exp (-c_I * timeBracket t ^ a_exp) * ∫ s in (0 : ℝ)..t, rhs s) ≤
        C_rhs * C_int * timeBracket t ^ (2 * e - α) := by
      have hi := hint_bd t ht
      rw [show 2 * e - 8 * α / 3 - a_exp + 1 = 2 * e - α by dsimp only [a_exp]; ring] at hi
      exact (mul_le_mul_of_nonneg_left hi hC_rhs_pos.le).trans_eq (by ring)
    refine (hm_le_E t).trans ((by linarith : E t ≤
      (C_exp * Real.exp (c_I * timeBracket T₀ ^ a_exp) + C_rhs * C_int) *
        timeBracket t ^ (2 * e - α)).trans ?_)
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg (timeBracket_nonneg t) _)

/-- Scaled $L^2(\mathbb{T})$ decay corollary of Lemma 8.8: for any $g_0 \in L^\infty(\mathbb{T})$
with $g_0 \perp \mathrm{Ker}\,L$, $\|g_0\|_{L^2} \le M$, and $|e^{tL} g_0| \le M \langle t\rangle^e$
a.e. on $\mathcal{E}_{t,\alpha}$, we have $\|e^{tL} g_0\|_{L^2} \le C M \langle t \rangle^{e -
\alpha/2}$. -/
theorem exists_l2_decay_of_edge_bound {β γ α e : ℝ} (hβ : 0 ≤ β) (hγ : 0 < γ)
    (hα0 : 0 < α) (hα : α < 3 / 5) :
    ∃ C : ℝ, 0 < C ∧ ∀ (g₀ : Lp ℝ ⊤ brillouinMeasure) {M : ℝ}, 0 ≤ M →
      lpTopToTwo g₀ ∈ (rayleighJeansSpanL2 β γ
        (fun ξ ↦ add_pos_of_nonneg_of_pos (mul_nonneg hβ (fputDispersion_nonneg ξ)) hγ))ᗮ →
      ‖lpTopToTwo g₀‖ ≤ M →
      (∀ t : ℝ, 0 ≤ t → ∀ᵐ ξ ∂brillouinMeasure, ξ ∈ edgeSet t α →
        |(fputLinearizedSemigroupLinf β γ
          (fun ξ ↦ add_pos_of_nonneg_of_pos (mul_nonneg hβ (fputDispersion_nonneg ξ)) hγ)
          t g₀ : AddCircle (2 * Real.pi) → ℝ) ξ| ≤ M * timeBracket t ^ e) →
      ∀ t : ℝ, 0 ≤ t →
        ‖fputLinearizedSemigroupLp β γ
          (fun ξ ↦ add_pos_of_nonneg_of_pos (mul_nonneg hβ (fputDispersion_nonneg ξ)) hγ)
          t (lpTopToTwo g₀)‖ ≤ C * M * timeBracket t ^ (e - α / 2) := by
  let hpos := hpos_pd hβ hγ
  obtain ⟨C₀, hC₀, hlem88⟩ := exists_bulkL2EnergySq_decay (e := e) hβ hγ hα0 hα
  refine ⟨Real.sqrt (C₀ + 2), by positivity, fun g₀ M hM horth hnorm hedge t ht ↦ ?_⟩
  by_cases hM0 : M = 0
  · subst hM0; rw [norm_le_zero_iff.mp hnorm, map_zero, norm_zero, mul_zero, zero_mul]
  · have hM_pos : 0 < M := lt_of_le_of_ne hM (Ne.symm hM0)
    set u₀ : Lp ℝ ⊤ μB := M⁻¹ • g₀
    have hu₀_l2 : lpTopToTwo u₀ = M⁻¹ • lpTopToTwo g₀ := map_smul lpTopToTwo M⁻¹ g₀
    have hu₀_orth : lpTopToTwo u₀ ∈ (rayleighJeansSpanL2 β γ hpos)ᗮ := by
      rw [hu₀_l2]; exact Submodule.smul_mem _ _ horth
    have hu₀_norm : ‖lpTopToTwo u₀‖ ≤ 1 := by
      rw [hu₀_l2, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hM_pos)]
      exact (mul_le_mul_of_nonneg_left hnorm (inv_nonneg.mpr hM_pos.le)).trans_eq
        (inv_mul_cancel₀ hM_pos.ne')
    let g_u : ℝ → T → ℝ := fun r ↦ (fputLinearizedSemigroupLp β γ hpos r (lpTopToTwo u₀) : T → ℝ)
    have hae_u : ∀ s : ℝ, 0 ≤ s → ∀ᵐ ξ ∂μB,
        |((edgeSet s α).indicator (g_u s)) ξ| ≤ timeBracket s ^ e := fun s hs ↦ by
      have hcomm := (lpTopToTwo_fputLinearizedSemigroupLinf β γ hpos s u₀).symm
      have hsm : fputLinearizedSemigroupLinf β γ hpos s u₀ =
          M⁻¹ • fputLinearizedSemigroupLinf β γ hpos s g₀ := map_smul _ _ _
      filter_upwards [Lp.ext_iff.mp hcomm,
        lpTopToTwo_coeFn (fputLinearizedSemigroupLinf β γ hpos s u₀),
        Lp.ext_iff.mp hsm, Lp.coeFn_smul M⁻¹ (fputLinearizedSemigroupLinf β γ hpos s g₀),
        hedge s hs] with ξ h1 h2 h3 h4 h5
      by_cases hmem : ξ ∈ edgeSet s α
      · rw [Set.indicator_of_mem hmem]; simp only [Pi.smul_apply, smul_eq_mul] at h4
        dsimp only [g_u]; rw [h1, h2, h3, h4, abs_mul, abs_of_pos (inv_pos.mpr hM_pos)]
        exact (mul_le_mul_of_nonneg_left (h5 hmem) (inv_nonneg.mpr hM_pos.le)).trans_eq
          (by field_simp [hM_pos.ne'])
      · rw [Set.indicator_of_notMem hmem, abs_zero]; exact Real.rpow_nonneg (timeBracket_nonneg s) e
    have hmq : ∀ s : ℝ, 0 ≤ s →
        MemLp ((edgeSet s α).indicator (g_u s)) ⊤ μB ∧ edgeEssSupNorm α g_u s ≤ timeBracket s ^ e :=
      fun s hs ↦ by
        have h := memLp_top_of_ae_abs_le
          ((Lp.aestronglyMeasurable _).indicator (measurableSet_edgeSet s α))
          (Real.rpow_nonneg (timeBracket_nonneg s) e) (hae_u s hs)
        exact ⟨h.1, by rw [edgeEssSupNorm_apply]; exact h.2⟩
    have hbulk := hlem88 (lpTopToTwo u₀) hu₀_orth hu₀_norm (fun s hs ↦ (hmq s hs).1)
      (fun s hs ↦ (hmq s hs).2) t ht
    have hedge_sq : edgeL2EnergySq α g_u t ≤ 2 * timeBracket t ^ (2 * e - α) := by
      have h1 := edgeL2EnergySq_le_of_indicator (g := g_u) rfl (hmq t ht).1
      have hq2 : edgeEssSupNorm α g_u t ^ 2 ≤ timeBracket t ^ (2 * e) :=
        (pow_le_pow_left₀ (edgeEssSupNorm_nonneg α _ t) (hmq t ht).2 2).trans_eq
          (by rw [← Real.rpow_natCast, ← Real.rpow_mul (timeBracket_nonneg t)]; congr 1; ring)
      calc edgeL2EnergySq α g_u t ≤ 2 * timeBracket t ^ (-α) * timeBracket t ^ (2 * e) :=
            h1.trans (mul_le_mul_of_nonneg_left hq2
              (mul_nonneg zero_le_two (Real.rpow_nonneg (timeBracket_nonneg t) _)))
        _ = 2 * timeBracket t ^ (2 * e - α) := by
            rw [mul_assoc, ← Real.rpow_add (timeBracket_pos t)]; congr 2; ring
    have hnorm_sq : ‖fputLinearizedSemigroupLp β γ hpos t (lpTopToTwo u₀)‖ ^ 2 ≤
        (C₀ + 2) * timeBracket t ^ (2 * e - α) := by
      have hsp := bulkL2EnergySq_add_edgeL2EnergySq_eq_norm_sq α (g := g_u)
        (fputLinearizedSemigroupLp β γ hpos t (lpTopToTwo u₀)) EventuallyEq.rfl
      linarith
    have hnorm_u : ‖fputLinearizedSemigroupLp β γ hpos t (lpTopToTwo u₀)‖ ≤
        Real.sqrt (C₀ + 2) * timeBracket t ^ (e - α / 2) := by
      have hsq := Real.sqrt_le_sqrt hnorm_sq
      rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul (by positivity),
        Real.sqrt_eq_rpow (timeBracket t ^ (2 * e - α)),
        ← Real.rpow_mul (timeBracket_nonneg t),
        show (2 * e - α) * (1 / 2 : ℝ) = e - α / 2 by ring] at hsq
      exact hsq
    have hscale : fputLinearizedSemigroupLp β γ hpos t (lpTopToTwo g₀) =
        M • fputLinearizedSemigroupLp β γ hpos t (lpTopToTwo u₀) := by
      rw [hu₀_l2, map_smul, smul_smul, mul_inv_cancel₀ hM_pos.ne', one_smul]
    rw [hscale, norm_smul, Real.norm_eq_abs, abs_of_pos hM_pos]
    exact (mul_le_mul_of_nonneg_left hnorm_u hM_pos.le).trans_eq (by ring)

end BulkEnergyODE

/-! ### 3. Lemma 8.10: Global and Bulk Pointwise Duhamel Iteration Steps -/

section PointwiseSteps

private lemma exists_K_bound_of_l2_decay {β γ b δ : ℝ}
    (hpos : ∀ ξ, 0 < β * fputDispersion ξ + γ) (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (g₀ : Lp ℝ ⊤ μB), ‖g₀‖ ≤ 1 →
      (∀ s : ℝ, 0 ≤ s → ‖fputLinearizedSemigroupLp β γ hpos s (lpTopToTwo g₀)‖ ≤
        timeBracket s ^ b) →
      ∀ s : ℝ, 0 ≤ s → ∀ᵐ ξ ∂μB,
        |(fputLinearizedKLp β γ hpos
          (fputLinearizedSemigroupLp β γ hpos s (lpTopToTwo g₀)) : T → ℝ) ξ| ≤
          C * fputDispersion ξ ^ (3 / 2 : ℝ) * timeBracket s ^ (b + δ) := by
  obtain ⟨CK, hCK, hK⟩ := exists_fputLinearizedK_split_bound hpos
  obtain ⟨Cw, hCw, hweak⟩ := fputLinearizedSemigroup_weak_Linfty_bound hpos (half_pos hδ)
  set N : ℝ := max 2 (2 * (1 + δ / 2 - b))
  have hN_pos : 0 < N := lt_of_lt_of_le two_pos (le_max_left _ _)
  have hlog4pi_nn : 0 ≤ Real.log (4 * Real.pi) := Real.log_nonneg (by linarith [Real.pi_gt_three])
  set B₀ : ℝ := 1 + Real.log (4 * Real.pi) + N / (2 * δ); have hB₀_pos : 0 < B₀ := by positivity
  refine ⟨CK * (Cw + Real.sqrt B₀), by positivity, fun g₀ hg₀ hl2 s hs ↦ ?_⟩
  have htb_pos : 0 < timeBracket s := timeBracket_pos s
  have htb_ge1 : 1 ≤ timeBracket s := by linarith [ten_le_timeBracket s]
  set r := timeBracket s ^ (-N)
  have hr_mem : r ∈ Ioc (0 : ℝ) 1 := ⟨Real.rpow_pos_of_pos htb_pos (-N),
    Real.rpow_le_one_of_one_le_of_nonpos htb_ge1 (neg_nonpos.mpr hN_pos.le)⟩
  set M_s : ℝ := Cw * timeBracket s ^ (1 + δ / 2)
  have hM_nn : 0 ≤ M_s := mul_nonneg hCw.le (Real.rpow_nonneg htb_pos.le _)
  have hae_M : ∀ᵐ ξ ∂μB,
      |(fputLinearizedSemigroupLp β γ hpos s (lpTopToTwo g₀) : T → ℝ) ξ| ≤ M_s := by
    have hwn : ‖fputLinearizedSemigroupLinf β γ hpos s g₀‖ ≤ M_s :=
      (hweak g₀ hs).trans ((mul_le_mul_of_nonneg_left hg₀ hM_nn).trans_eq (mul_one _))
    rw [← lpTopToTwo_fputLinearizedSemigroupLinf β γ hpos s g₀]
    filter_upwards [lpTopToTwo_coeFn (fputLinearizedSemigroupLinf β γ hpos s g₀),
      ae_abs_le_norm_lpTop (fputLinearizedSemigroupLinf β γ hpos s g₀)] with ξ h1 h2
    rw [h1]; exact h2.trans hwn
  have hterm1 : Real.sqrt r * M_s ≤ Cw * timeBracket s ^ (b + δ) := by
    have hrt : Real.sqrt r = timeBracket s ^ (-N / 2) := by
      dsimp only [r]; rw [Real.sqrt_eq_rpow, ← Real.rpow_mul htb_pos.le]; congr 1; ring
    have hexp_le : -N / 2 + (1 + δ / 2) ≤ b + δ := by
      linarith [le_max_right 2 (2 * (1 + δ / 2 - b))]
    calc Real.sqrt r * M_s = Cw * timeBracket s ^ (-N / 2 + (1 + δ / 2)) := by
          rw [hrt, Real.rpow_add htb_pos]; dsimp only [M_s]; ring
      _ ≤ Cw * timeBracket s ^ (b + δ) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le htb_ge1 hexp_le) hCw.le
  have hterm2 : Real.sqrt (1 + Real.log (4 * Real.pi) + |Real.log r|) *
        ‖fputLinearizedSemigroupLp β γ hpos s (lpTopToTwo g₀)‖ ≤
      Real.sqrt B₀ * timeBracket s ^ (b + δ) := by
    have hlog_r : |Real.log r| = N * Real.log (timeBracket s) := by
      dsimp only [r]; rw [Real.log_rpow htb_pos, neg_mul, abs_neg,
        abs_of_nonneg (mul_nonneg hN_pos.le (Real.log_nonneg htb_ge1))]
    have hlog_x : N * Real.log (timeBracket s) ≤ (N / (2 * δ)) * timeBracket s ^ (2 * δ) := by
      have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos htb_pos (2 * δ))
      rw [Real.log_rpow htb_pos] at h1
      have h2 := mul_le_mul_of_nonneg_left (by linarith : 2 * δ * Real.log (timeBracket s) ≤
        timeBracket s ^ (2 * δ)) (by positivity : 0 ≤ N / (2 * δ))
      rwa [show N / (2 * δ) * (2 * δ * Real.log (timeBracket s)) =
        N * Real.log (timeBracket s) by field_simp [hδ.ne']] at h2
    have h1_le : (1 : ℝ) ≤ timeBracket s ^ (2 * δ) := Real.one_le_rpow htb_ge1 (by positivity)
    have hsum_le : 1 + Real.log (4 * Real.pi) + |Real.log r| ≤ B₀ * timeBracket s ^ (2 * δ) := by
      rw [hlog_r]; dsimp only [B₀]; nlinarith
    have hsqrt_le : Real.sqrt (1 + Real.log (4 * Real.pi) + |Real.log r|) ≤
        Real.sqrt B₀ * timeBracket s ^ δ :=
      (Real.sqrt_le_sqrt hsum_le).trans_eq (by
        rw [Real.sqrt_mul hB₀_pos.le, Real.sqrt_eq_rpow (timeBracket s ^ (2 * δ)),
          ← Real.rpow_mul htb_pos.le, show 2 * δ * (1 / 2 : ℝ) = δ by ring])
    exact (mul_le_mul hsqrt_le (hl2 s hs) (norm_nonneg _)
      (mul_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg htb_pos.le _))).trans_eq
      (by rw [Real.rpow_add htb_pos]; ring)
  filter_upwards [fputLinearizedKLp_coeFn β γ hpos
    (fputLinearizedSemigroupLp β γ hpos s (lpTopToTwo g₀))] with ξ hKξ
  rw [hKξ]
  exact ((hK (fputLinearizedSemigroupLp β γ hpos s (lpTopToTwo g₀)) hM_nn hae_M hr_mem ξ).trans
    (mul_le_mul_of_nonneg_left (add_le_add hterm1 hterm2)
      (mul_nonneg hCK.le (Real.rpow_nonneg (fputDispersion_nonneg ξ) _)))).trans_eq (by ring)

private lemma duhamel_of_l2_decay {β γ b δ : ℝ}
    (hpos : ∀ ξ, 0 < β * fputDispersion ξ + γ) (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (g₀ : Lp ℝ ⊤ μB), ‖g₀‖ ≤ 1 →
      (∀ s : ℝ, 0 ≤ s → ‖fputLinearizedSemigroupLp β γ hpos s (lpTopToTwo g₀)‖ ≤
        timeBracket s ^ b) →
      ∀ t : ℝ, 0 ≤ t → ∀ᵐ ξ ∂μB,
        |(fputLinearizedSemigroupLinf β γ hpos t g₀ : T → ℝ) ξ| ≤
          Real.exp (-t * fputCollisionFreq β γ ξ) * |(g₀ : T → ℝ) ξ| +
            C * fputDispersion ξ ^ (3 / 2 : ℝ) *
              ∫ s in (0 : ℝ)..t, Real.exp (-(t - s) * fputCollisionFreq β γ ξ) *
                timeBracket s ^ (b + δ) := by
  obtain ⟨CK', hCK', hKbd⟩ := exists_K_bound_of_l2_decay (b := b) hpos hδ
  refine ⟨CK', hCK', fun g₀ hg₀ hl2 t ht ↦ ?_⟩
  let B : ℝ → T → ℝ := fun s ξ ↦ CK' * fputDispersion ξ ^ (3 / 2 : ℝ) * timeBracket s ^ (b + δ)
  have hB_meas : Measurable (Function.uncurry B) :=
    (measurable_const.mul ((measurable_fputDispersion.comp measurable_snd).pow_const
      (3 / 2 : ℝ))).mul ((continuous_timeBracket.measurable.comp measurable_fst).pow_const (b + δ))
  have hB_nn : ∀ s ∈ Icc 0 t, ∀ ξ : T, 0 ≤ B s ξ := fun s _ ξ ↦
    mul_nonneg (mul_nonneg hCK'.le (Real.rpow_nonneg (fputDispersion_nonneg ξ) _))
      (Real.rpow_nonneg (timeBracket_nonneg s) _)
  set M_B : ℝ := CK' * max (10 ^ (b + δ)) (timeBracket t ^ (b + δ))
  have hB_bd : ∀ s ∈ Icc 0 t, ∀ ξ : T, B s ξ ≤ M_B := fun s hs ξ ↦ by
    have hω1 : fputDispersion ξ ^ (3 / 2 : ℝ) ≤ 1 :=
      Real.rpow_le_one (fputDispersion_nonneg ξ) (fputDispersion_le_one ξ) (by norm_num)
    have htb_s_le : timeBracket s ≤ timeBracket t := by
      rw [timeBracket_eq_of_nonneg hs.1, timeBracket_eq_of_nonneg ht]; linarith [hs.2]
    have hpow_le : timeBracket s ^ (b + δ) ≤ max (10 ^ (b + δ)) (timeBracket t ^ (b + δ)) := by
      rcases le_or_gt 0 (b + δ) with hp | hp
      · exact (Real.rpow_le_rpow (timeBracket_nonneg s) htb_s_le hp).trans (le_max_right _ _)
      · exact (Real.rpow_le_rpow_of_nonpos (by norm_num) (ten_le_timeBracket s) hp.le).trans
          (le_max_left _ _)
    exact (mul_le_mul (mul_le_mul_of_nonneg_left hω1 hCK'.le) hpow_le
      (Real.rpow_nonneg (timeBracket_nonneg s) _) (mul_nonneg hCK'.le zero_le_one)).trans_eq
      (by dsimp only [M_B]; ring)
  have hduh := duhamel_abs_ae_le_of_K_bound hpos ht (g₀ := lpTopToTwo g₀) (B := B) (M_B := M_B)
    hB_meas hB_nn hB_bd (fun s hs ↦ hKbd g₀ hg₀ hl2 s hs.1)
  filter_upwards [hduh, lpTopToTwo_coeFn (fputLinearizedSemigroupLinf β γ hpos t g₀),
    lpTopToTwo_coeFn g₀] with ξ hξ h1 h2
  rw [← lpTopToTwo_fputLinearizedSemigroupLinf β γ hpos t g₀, h1, h2] at hξ
  refine hξ.trans_eq ?_; congr 1
  rw [show (fun s ↦ Real.exp (-(t - s) * fputCollisionFreq β γ ξ) * B s ξ) = fun s ↦
    (CK' * fputDispersion ξ ^ (3 / 2 : ℝ)) * (Real.exp (-(t - s) * fputCollisionFreq β γ ξ) *
      timeBracket s ^ (b + δ)) by ext s; dsimp only [B]; ring, intervalIntegral.integral_const_mul]

/-- **Lemma 8.10(i)** (`\label{lem: Step 1 of the iteration}`, `arXiv:2606.01358v1`, Section 8.4,
lines 3066–3130): global pointwise Duhamel bound
$|e^{tL} g_0(\xi)| \le |g_0(\xi)| + C \omega(\xi)^{3/2} \langle t \rangle^{b+1+\delta}$ for
$b > -1$ and $\delta > 0$. -/
theorem exists_pointwise_step_global {β γ b δ : ℝ}
    (hpos : ∀ ξ, 0 < β * fputDispersion ξ + γ) (hb : -1 < b) (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (g₀ : Lp ℝ ⊤ brillouinMeasure), ‖g₀‖ ≤ 1 →
      (∀ s : ℝ, 0 ≤ s → ‖fputLinearizedSemigroupLp β γ hpos s (lpTopToTwo g₀)‖ ≤
        timeBracket s ^ b) →
      ∀ t : ℝ, 0 ≤ t → ∀ᵐ ξ ∂brillouinMeasure,
        |(fputLinearizedSemigroupLinf β γ hpos t g₀ : AddCircle (2 * Real.pi) → ℝ) ξ| ≤
          |(g₀ : AddCircle (2 * Real.pi) → ℝ) ξ| +
            C * fputDispersion ξ ^ (3 / 2 : ℝ) * timeBracket t ^ (b + 1 + δ) := by
  obtain ⟨CK', hCK', hduh⟩ := duhamel_of_l2_decay (b := b) hpos hδ
  have hp1 : 0 < b + 1 + δ := by linarith
  refine ⟨CK' / (b + 1 + δ), by positivity, fun g₀ hg₀ hl2 t ht ↦ ?_⟩
  have hint_pow : ∫ s in (0 : ℝ)..t, timeBracket s ^ (b + δ) ≤
      timeBracket t ^ (b + 1 + δ) / (b + 1 + δ) := by
    let F : ℝ → ℝ := fun s ↦ (10 + s) ^ (b + 1 + δ) / (b + 1 + δ)
    have hF_deriv : ∀ s ∈ uIcc (0 : ℝ) t, HasDerivAt F ((10 + s) ^ (b + δ)) s := fun s hs ↦ by
      have hu_pos : 0 < 10 + s := by linarith [(uIcc_of_le ht ▸ hs).1]
      have hu1 : HasDerivAt (fun r : ℝ ↦ 10 + r) 1 s := by
        simpa using (hasDerivAt_id' s).const_add (10 : ℝ)
      refine ((((Real.hasDerivAt_rpow_const (p := b + 1 + δ) (Or.inl hu_pos.ne')).comp s
        hu1).congr_deriv (mul_one _)).div_const (b + 1 + δ)).congr_deriv ?_
      rw [show b + 1 + δ - 1 = b + δ by ring]; field_simp [hp1.ne']
    have hf_cont : ContinuousOn (fun s : ℝ ↦ (10 + s) ^ (b + δ)) (Icc 0 t) :=
      (continuousOn_const.add continuousOn_id).rpow_const fun s hs ↦
        Or.inl (by dsimp only [Pi.add_apply, id_eq]; linarith [hs.1])
    have hcongr : ∫ s in (0 : ℝ)..t, timeBracket s ^ (b + δ) =
        ∫ s in (0 : ℝ)..t, (10 + s) ^ (b + δ) := intervalIntegral.integral_congr fun s hs ↦ by
      rw [timeBracket_eq_of_nonneg (uIcc_of_le ht ▸ hs).1]
    rw [hcongr, intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv
      (hf_cont.intervalIntegrable_of_Icc ht)]
    dsimp only [F]; rw [← timeBracket_eq_of_nonneg ht]
    linarith [show 0 ≤ (10 + 0 : ℝ) ^ (b + 1 + δ) / (b + 1 + δ) by positivity]
  filter_upwards [hduh g₀ hg₀ hl2 t ht] with ξ hξ
  have hexp0 : Real.exp (-t * fputCollisionFreq β γ ξ) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht)
      (fputCollisionFreq_nonneg hpos ξ))
  have hint_le : ∫ s in (0 : ℝ)..t,
        Real.exp (-(t - s) * fputCollisionFreq β γ ξ) * timeBracket s ^ (b + δ) ≤
      ∫ s in (0 : ℝ)..t, timeBracket s ^ (b + δ) := by
    have h2_c : Continuous (fun s : ℝ ↦ timeBracket s ^ (b + δ)) :=
      continuous_timeBracket.rpow continuous_const fun s ↦ Or.inl (timeBracket_pos s).ne'
    have h1_c : Continuous (fun s : ℝ ↦ Real.exp (-(t - s) * fputCollisionFreq β γ ξ) *
        timeBracket s ^ (b + δ)) :=
      (Real.continuous_exp.comp ((continuous_const.sub continuous_id).neg.mul continuous_const)).mul
        h2_c
    exact intervalIntegral.integral_mono_on ht (h1_c.intervalIntegrable 0 t)
      (h2_c.intervalIntegrable 0 t) fun s hs ↦
      (mul_le_mul_of_nonneg_right (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
        (neg_nonpos.mpr (sub_nonneg.mpr hs.2)) (fputCollisionFreq_nonneg hpos ξ)))
        (Real.rpow_nonneg (timeBracket_nonneg s) _)).trans_eq (one_mul _)
  exact (hξ.trans (add_le_add (mul_le_mul_of_nonneg_right hexp0 (abs_nonneg _))
    (mul_le_mul_of_nonneg_left (hint_le.trans hint_pow)
      (mul_nonneg hCK'.le (Real.rpow_nonneg (fputDispersion_nonneg ξ) _))))).trans_eq (by ring)

/-- **Lemma 8.10(ii)** (`\label{lem: Step 1 of the iteration}`, `arXiv:2606.01358v1`, Section 8.4,
lines 3134–3150): bulk pointwise Duhamel bound
$|e^{tL} g_0(\xi)| \le C \omega(\xi)^{-1/6} \langle t \rangle^{b+\delta}$ on
$\mathcal{B}_{t,\alpha}$ for $0 < \alpha < 3/5$, arbitrary $b \in \mathbb{R}$, and $\delta > 0$. -/
theorem exists_pointwise_step_bulk {β γ α b δ : ℝ} (hβ : 0 ≤ β) (hγ : 0 < γ)
    (hα0 : 0 < α) (hα : α < 3 / 5) (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (g₀ : Lp ℝ ⊤ brillouinMeasure), ‖g₀‖ ≤ 1 →
      (∀ s : ℝ, 0 ≤ s → ‖fputLinearizedSemigroupLp β γ
        (fun ξ ↦ add_pos_of_nonneg_of_pos (mul_nonneg hβ (fputDispersion_nonneg ξ)) hγ)
        s (lpTopToTwo g₀)‖ ≤ timeBracket s ^ b) →
      ∀ t : ℝ, 0 ≤ t → ∀ᵐ ξ ∂brillouinMeasure, ξ ∈ bulkSet t α →
        |(fputLinearizedSemigroupLinf β γ
          (fun ξ ↦ add_pos_of_nonneg_of_pos (mul_nonneg hβ (fputDispersion_nonneg ξ)) hγ)
          t g₀ : AddCircle (2 * Real.pi) → ℝ) ξ| ≤
          C * fputDispersion ξ ^ (-(1 / 6 : ℝ)) * timeBracket t ^ (b + δ) := by
  let hpos := hpos_pd hβ hγ
  obtain ⟨CK', hCK', hduh⟩ := duhamel_of_l2_decay (b := b) hpos hδ
  obtain ⟨ca, _, hca, _, ha_bd⟩ := exists_fputCollisionFreq_asymptotics hpos
  set c₁ : ℝ := ca * (1 / Real.pi) ^ (5 / 3 : ℝ); have hc₁_pos : 0 < c₁ := by positivity
  set a_exp : ℝ := 1 - 5 * α / 3; have ha_exp_pos : 0 < a_exp := by dsimp only [a_exp]; linarith
  set p_top : ℝ := max 0 (b + δ) + 1
  obtain ⟨Ce1, hCe1, hexp1⟩ := exists_exp_neg_rpow_le ha_exp_pos (half_pos hc₁_pos) (b + δ)
  obtain ⟨Ce2, hCe2, hexp2⟩ :=
    exists_exp_neg_rpow_le ha_exp_pos (by positivity : 0 < c₁ / 4) (b + δ - p_top)
  set C_sm1 : ℝ := max 1 ((10 + 10 : ℝ) ^ (-(b + δ))); set C_sm2 : ℝ := (20 : ℝ) ^ p_top * C_sm1
  set C_half2 : ℝ := CK' * (2 : ℝ) ^ |b + δ| / ca
  set C_final : ℝ := max C_sm1 Ce1 + CK' * max C_sm2 Ce2 + C_half2
  refine ⟨C_final, by positivity, fun g₀ hg₀ hl2 t ht ↦ ?_⟩
  have htb_pos : 0 < timeBracket t := timeBracket_pos t
  have htb_ge1 : 1 ≤ timeBracket t := by linarith [ten_le_timeBracket t]
  have htb_mul_a : timeBracket t * timeBracket t ^ (-(5 * α / 3)) = timeBracket t ^ a_exp := by
    nth_rw 1 [← Real.rpow_one (timeBracket t)]
    rw [← Real.rpow_add htb_pos, show (1 : ℝ) + -(5 * α / 3) = a_exp by dsimp only [a_exp]; ring]
  filter_upwards [hduh g₀ hg₀ hl2 t ht, ae_abs_le_norm_lpTop g₀] with ξ hξ hg₀_ξ hbulk
  have hω_ge := fputDispersion_ge_on_bulkSet hα0.le hbulk
  have hω_pos : 0 < fputDispersion ξ := lt_of_lt_of_le (by positivity) hω_ge
  have hω_le1 : fputDispersion ξ ≤ 1 := fputDispersion_le_one ξ
  have hω_m16_ge1 : 1 ≤ fputDispersion ξ ^ (-(1 / 6 : ℝ)) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos hω_pos hω_le1 (by norm_num)
  have hω_32_le1 : fputDispersion ξ ^ (3 / 2 : ℝ) ≤ 1 :=
    Real.rpow_le_one hω_pos.le hω_le1 (by norm_num)
  set aξ := fputCollisionFreq β γ ξ
  have ha_ge_ω : ca * fputDispersion ξ ^ (5 / 3 : ℝ) ≤ aξ := (ha_bd ξ).1
  have ha_pos : 0 < aξ := lt_of_lt_of_le (by positivity) ha_ge_ω
  have ha_ge_tb : c₁ * timeBracket t ^ (-(5 * α / 3)) ≤ aξ := by
    have hpow := Real.rpow_le_rpow (by positivity) hω_ge (by norm_num : (0 : ℝ) ≤ 5 / 3)
    rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg htb_pos.le _),
      ← Real.rpow_mul htb_pos.le, show -α * (5 / 3 : ℝ) = -(5 * α / 3) by ring] at hpow
    exact ((mul_le_mul_of_nonneg_left hpow hca.le).trans ha_ge_ω).trans_eq' (by dsimp [c₁]; ring)
  have hterm1 : Real.exp (-t * aξ) * |(g₀ : T → ℝ) ξ| ≤
      max C_sm1 Ce1 * fputDispersion ξ ^ (-(1 / 6 : ℝ)) * timeBracket t ^ (b + δ) := by
    have hexp_bd_t : Real.exp (-t * aξ) ≤ max C_sm1 Ce1 * timeBracket t ^ (b + δ) := by
      rcases le_or_gt t 10 with ht10 | ht10
      · exact (Real.exp_le_one_iff.mpr (by nlinarith [ha_pos.le])).trans
          ((one_le_const_mul_timeBracket_rpow (by norm_num) ht ht10).trans
            (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg htb_pos.le _)))
      · have hta_ge : (c₁ / 2) * timeBracket t ^ a_exp ≤ t * aξ := by
          rw [← htb_mul_a]
          exact (mul_le_mul (by rw [timeBracket_eq_of_nonneg ht]; linarith : timeBracket t / 2 ≤ t)
            ha_ge_tb (by positivity) ht).trans_eq' (by ring)
        exact ((Real.exp_le_exp.mpr (by linarith)).trans (hexp1 (timeBracket t) htb_ge1)).trans
          (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg htb_pos.le _))
    calc Real.exp (-t * aξ) * |(g₀ : T → ℝ) ξ| ≤ Real.exp (-t * aξ) :=
          (mul_le_mul_of_nonneg_left (hg₀_ξ.trans hg₀) (Real.exp_pos _).le).trans_eq (mul_one _)
      _ ≤ (max C_sm1 Ce1 * timeBracket t ^ (b + δ)) * fputDispersion ξ ^ (-(1 / 6 : ℝ)) :=
          hexp_bd_t.trans (le_mul_of_one_le_right
            (mul_nonneg (by positivity) (Real.rpow_nonneg htb_pos.le _)) hω_m16_ge1)
      _ = max C_sm1 Ce1 * fputDispersion ξ ^ (-(1 / 6 : ℝ)) * timeBracket t ^ (b + δ) := by ring
  have he_c : Continuous (fun s : ℝ ↦ Real.exp (-(t - s) * aξ)) :=
    Real.continuous_exp.comp ((continuous_const.sub continuous_id).neg.mul continuous_const)
  have hint_c : Continuous (fun s : ℝ ↦ Real.exp (-(t - s) * aξ) * timeBracket s ^ (b + δ)) :=
    he_c.mul (continuous_timeBracket.rpow continuous_const fun s ↦ Or.inl (timeBracket_pos s).ne')
  have hsplit_int : ∫ s in (0 : ℝ)..t, Real.exp (-(t - s) * aξ) * timeBracket s ^ (b + δ) =
      (∫ s in (0 : ℝ)..(t / 2), Real.exp (-(t - s) * aξ) * timeBracket s ^ (b + δ)) +
      (∫ s in (t / 2)..t, Real.exp (-(t - s) * aξ) * timeBracket s ^ (b + δ)) :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hint_c.intervalIntegrable 0 (t / 2)) (hint_c.intervalIntegrable (t / 2) t)).symm
  have hhalf1 : CK' * fputDispersion ξ ^ (3 / 2 : ℝ) *
        (∫ s in (0 : ℝ)..(t / 2), Real.exp (-(t - s) * aξ) * timeBracket s ^ (b + δ)) ≤
      CK' * max C_sm2 Ce2 * fputDispersion ξ ^ (-(1 / 6 : ℝ)) * timeBracket t ^ (b + δ) := by
    have hpt1 : ∀ s ∈ Icc (0 : ℝ) (t / 2),
        Real.exp (-(t - s) * aξ) * timeBracket s ^ (b + δ) ≤
          Real.exp (-(t / 2) * aξ) * timeBracket t ^ (max 0 (b + δ)) := fun s hs ↦ by
      have htb_s_le : timeBracket s ≤ timeBracket t := by
        rw [timeBracket_eq_of_nonneg hs.1, timeBracket_eq_of_nonneg ht]; linarith [hs.2]
      exact mul_le_mul (Real.exp_le_exp.mpr (by nlinarith [hs.2, ha_pos.le]))
        ((Real.rpow_le_rpow_of_exponent_le (by linarith [ten_le_timeBracket s])
          (le_max_right _ _)).trans (Real.rpow_le_rpow (timeBracket_nonneg s) htb_s_le
          (le_max_left _ _))) (Real.rpow_nonneg (timeBracket_nonneg s) _) (Real.exp_pos _).le
    have hint1_le : ∫ s in (0 : ℝ)..(t / 2), Real.exp (-(t - s) * aξ) * timeBracket s ^ (b + δ) ≤
        Real.exp (-(t / 2) * aξ) * timeBracket t ^ p_top := by
      have h1 := intervalIntegral.integral_mono_on (μ := volume) (by linarith)
        (hint_c.intervalIntegrable 0 (t / 2)) intervalIntegrable_const hpt1
      simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at h1
      have ht2_le : t / 2 ≤ timeBracket t := by rw [timeBracket_eq_of_nonneg ht]; linarith
      exact (h1.trans (mul_le_mul_of_nonneg_right ht2_le
        (mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg htb_pos.le _)))).trans_eq (by
        rw [show p_top = max 0 (b + δ) + 1 from rfl, Real.rpow_add htb_pos, Real.rpow_one]; ring)
    have hprod_le : Real.exp (-(t / 2) * aξ) * timeBracket t ^ p_top ≤
        max C_sm2 Ce2 * timeBracket t ^ (b + δ) := by
      rcases le_or_gt t 10 with ht10 | ht10
      · have htb_le20 : timeBracket t ≤ 20 := by rw [timeBracket_eq_of_nonneg ht]; linarith
        have hp_nn : 0 ≤ p_top := by dsimp only [p_top]; linarith [le_max_left (0 : ℝ) (b + δ)]
        have he1 := Real.exp_le_one_iff.mpr (show -(t / 2) * aξ ≤ 0 by nlinarith [ha_pos.le])
        calc Real.exp (-(t / 2) * aξ) * timeBracket t ^ p_top
            ≤ (20 : ℝ) ^ p_top * 1 := (mul_le_mul he1 (Real.rpow_le_rpow htb_pos.le htb_le20 hp_nn)
              (Real.rpow_nonneg htb_pos.le _) zero_le_one).trans_eq (by ring)
          _ ≤ (20 : ℝ) ^ p_top * (C_sm1 * timeBracket t ^ (b + δ)) :=
              mul_le_mul_of_nonneg_left (one_le_const_mul_timeBracket_rpow (by norm_num) ht ht10)
                (by positivity)
          _ ≤ max C_sm2 Ce2 * timeBracket t ^ (b + δ) :=
              (le_of_eq (by dsimp only [C_sm2]; ring)).trans (mul_le_mul_of_nonneg_right
                (le_max_left _ _) (Real.rpow_nonneg htb_pos.le _))
      · have hta_ge : (c₁ / 4) * timeBracket t ^ a_exp ≤ (t / 2) * aξ := by
          rw [← htb_mul_a]
          exact (mul_le_mul (by rw [timeBracket_eq_of_nonneg ht]; linarith :
            timeBracket t / 4 ≤ t / 2) ha_ge_tb (by positivity) (by linarith)).trans_eq' (by ring)
        exact ((mul_le_mul_of_nonneg_right ((Real.exp_le_exp.mpr (by linarith)).trans
          (hexp2 (timeBracket t) htb_ge1)) (Real.rpow_nonneg htb_pos.le _)).trans_eq
          (by rw [mul_assoc, ← Real.rpow_add htb_pos, sub_add_cancel])).trans
          (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg htb_pos.le _))
    have hint_nn : 0 ≤ ∫ s in (0 : ℝ)..(t / 2),
        Real.exp (-(t - s) * aξ) * timeBracket s ^ (b + δ) :=
      intervalIntegral.integral_nonneg (by linarith) fun s _ ↦
        mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg (timeBracket_nonneg s) _)
    calc CK' * fputDispersion ξ ^ (3 / 2 : ℝ) *
          (∫ s in (0 : ℝ)..(t / 2), Real.exp (-(t - s) * aξ) * timeBracket s ^ (b + δ))
        ≤ CK' * 1 * (max C_sm2 Ce2 * timeBracket t ^ (b + δ)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hω_32_le1 hCK'.le) (hint1_le.trans hprod_le)
            hint_nn (mul_nonneg hCK'.le zero_le_one)
      _ ≤ CK' * fputDispersion ξ ^ (-(1 / 6 : ℝ)) * (max C_sm2 Ce2 * timeBracket t ^ (b + δ)) := by
          have hnn : 0 ≤ max C_sm2 Ce2 * timeBracket t ^ (b + δ) :=
            mul_nonneg (by positivity) (Real.rpow_nonneg htb_pos.le _)
          gcongr
      _ = CK' * max C_sm2 Ce2 * fputDispersion ξ ^ (-(1 / 6 : ℝ)) * timeBracket t ^ (b + δ) := by
          ring
  have hhalf2 : CK' * fputDispersion ξ ^ (3 / 2 : ℝ) *
        (∫ s in (t / 2)..t, Real.exp (-(t - s) * aξ) * timeBracket s ^ (b + δ)) ≤
      C_half2 * fputDispersion ξ ^ (-(1 / 6 : ℝ)) * timeBracket t ^ (b + δ) := by
    have hpt2 : ∀ s ∈ Icc (t / 2) t,
        Real.exp (-(t - s) * aξ) * timeBracket s ^ (b + δ) ≤
          ((2 : ℝ) ^ |b + δ| * timeBracket t ^ (b + δ)) * Real.exp (-(t - s) * aξ) := fun s hs ↦ by
      have hs0 : 0 ≤ s := by linarith [hs.1]
      have htb_s_le : timeBracket s ≤ timeBracket t := by
        rw [timeBracket_eq_of_nonneg hs0, timeBracket_eq_of_nonneg ht]; linarith [hs.2]
      have htb_s_ge : timeBracket t / 2 ≤ timeBracket s := by
        rw [timeBracket_eq_of_nonneg hs0, timeBracket_eq_of_nonneg ht]; linarith [hs.1]
      have hpow_le : timeBracket s ^ (b + δ) ≤ (2 : ℝ) ^ |b + δ| * timeBracket t ^ (b + δ) := by
        rcases le_or_gt 0 (b + δ) with hp | hp
        · exact (Real.rpow_le_rpow (timeBracket_nonneg s) htb_s_le hp).trans
            (le_mul_of_one_le_left (Real.rpow_nonneg htb_pos.le _)
              (Real.one_le_rpow (by norm_num) (abs_nonneg _)))
        · have hle := Real.rpow_le_rpow_of_nonpos (half_pos htb_pos) htb_s_ge hp.le
          rw [div_eq_mul_inv, Real.mul_rpow htb_pos.le (by norm_num), Real.inv_rpow (by norm_num),
            ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), ← abs_of_neg hp, mul_comm] at hle
          exact hle
      rw [mul_comm]; exact mul_le_mul_of_nonneg_right hpow_le (Real.exp_pos _).le
    have hexp_int : ∫ s in (t / 2)..t, Real.exp (-(t - s) * aξ) ≤ 1 / aξ := by
      let F : ℝ → ℝ := fun s ↦ Real.exp (-(t - s) * aξ) / aξ
      have hFd : ∀ s ∈ uIcc (t / 2) t, HasDerivAt F (Real.exp (-(t - s) * aξ)) s := fun s _ ↦
        (((by simpa using ((hasDerivAt_id' s).const_sub t).neg.mul_const aξ :
          HasDerivAt (fun r : ℝ ↦ -(t - r) * aξ) aξ s).exp).div_const aξ).congr_deriv
            (by field_simp [ha_pos.ne'])
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hFd (he_c.intervalIntegrable (t / 2) t)]
      dsimp only [F]; rw [sub_self, neg_zero, zero_mul, Real.exp_zero]
      linarith [div_nonneg (Real.exp_pos (-(t - t / 2) * aξ)).le ha_pos.le]
    have hint2_le : ∫ s in (t / 2)..t, Real.exp (-(t - s) * aξ) * timeBracket s ^ (b + δ) ≤
        (2 : ℝ) ^ |b + δ| * timeBracket t ^ (b + δ) * (1 / aξ) := by
      have hmono := intervalIntegral.integral_mono_on (μ := volume) (by linarith)
        (hint_c.intervalIntegrable (t / 2) t) ((he_c.const_mul _).intervalIntegrable (t / 2) t) hpt2
      rw [intervalIntegral.integral_const_mul] at hmono
      exact hmono.trans (mul_le_mul_of_nonneg_left hexp_int
        (mul_nonneg (by positivity) (Real.rpow_nonneg htb_pos.le _)))
    have hω_div : fputDispersion ξ ^ (3 / 2 : ℝ) * (1 / aξ) ≤
        (1 / ca) * fputDispersion ξ ^ (-(1 / 6 : ℝ)) := by
      have hinv := one_div_le_one_div_of_le
        (mul_pos hca (Real.rpow_pos_of_pos hω_pos _)) ha_ge_ω
      calc fputDispersion ξ ^ (3 / 2 : ℝ) * (1 / aξ)
          ≤ fputDispersion ξ ^ (3 / 2 : ℝ) * (1 / (ca * fputDispersion ξ ^ (5 / 3 : ℝ))) :=
            mul_le_mul_of_nonneg_left hinv (Real.rpow_nonneg hω_pos.le _)
        _ = (1 / ca) * fputDispersion ξ ^ (-(1 / 6 : ℝ)) := by
            rw [show (-(1 / 6 : ℝ)) = 3 / 2 + -(5 / 3) by norm_num, Real.rpow_add hω_pos,
              Real.rpow_neg hω_pos.le]; field_simp [hca.ne']
    calc CK' * fputDispersion ξ ^ (3 / 2 : ℝ) *
          (∫ s in (t / 2)..t, Real.exp (-(t - s) * aξ) * timeBracket s ^ (b + δ))
        ≤ CK' * (2 : ℝ) ^ |b + δ| * timeBracket t ^ (b + δ) *
            (fputDispersion ξ ^ (3 / 2 : ℝ) * (1 / aξ)) :=
          (mul_le_mul_of_nonneg_left hint2_le
            (mul_nonneg hCK'.le (Real.rpow_nonneg hω_pos.le _))).trans_eq (by ring)
      _ ≤ CK' * (2 : ℝ) ^ |b + δ| * timeBracket t ^ (b + δ) *
            ((1 / ca) * fputDispersion ξ ^ (-(1 / 6 : ℝ))) :=
          mul_le_mul_of_nonneg_left hω_div
            (mul_nonneg (by positivity) (Real.rpow_nonneg htb_pos.le _))
      _ = C_half2 * fputDispersion ξ ^ (-(1 / 6 : ℝ)) * timeBracket t ^ (b + δ) := by
          dsimp only [C_half2]; ring
  rw [hsplit_int, mul_add] at hξ; dsimp only [C_final]; linarith

private lemma scaled_lpTop_hyps {β γ b : ℝ} {hpos : ∀ ξ, 0 < β * fputDispersion ξ + γ}
    {g₀ : Lp ℝ ⊤ μB} {A : ℝ} (hA : 0 < A) (hg₀ : ‖g₀‖ ≤ A)
    (hl2 : ∀ s : ℝ, 0 ≤ s → ‖fputLinearizedSemigroupLp β γ hpos s (lpTopToTwo g₀)‖ ≤
      A * timeBracket s ^ b) :
    ‖A⁻¹ • g₀‖ ≤ 1 ∧ ∀ s : ℝ, 0 ≤ s →
      ‖fputLinearizedSemigroupLp β γ hpos s (lpTopToTwo (A⁻¹ • g₀))‖ ≤ timeBracket s ^ b := by
  refine ⟨?_, fun s hs ↦ ?_⟩
  · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hA)]
    exact (mul_le_mul_of_nonneg_left hg₀ (inv_nonneg.mpr hA.le)).trans_eq (inv_mul_cancel₀ hA.ne')
  · rw [map_smul, map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hA)]
    exact (mul_le_mul_of_nonneg_left (hl2 s hs) (inv_nonneg.mpr hA.le)).trans_eq
      (by field_simp [hA.ne'])

private lemma exists_pointwise_step_global_scaled {β γ b δ : ℝ}
    (hpos : ∀ ξ, 0 < β * fputDispersion ξ + γ) (hb : -1 < b) (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (g₀ : Lp ℝ ⊤ μB) {A : ℝ}, 0 < A → ‖g₀‖ ≤ A →
      (∀ s : ℝ, 0 ≤ s → ‖fputLinearizedSemigroupLp β γ hpos s (lpTopToTwo g₀)‖ ≤
        A * timeBracket s ^ b) →
      ∀ t : ℝ, 0 ≤ t → ∀ᵐ ξ ∂μB,
        |(fputLinearizedSemigroupLinf β γ hpos t g₀ : T → ℝ) ξ| ≤
          |(g₀ : T → ℝ) ξ| + C * A * fputDispersion ξ ^ (3 / 2 : ℝ) *
            timeBracket t ^ (b + 1 + δ) := by
  obtain ⟨C, hC, hstep⟩ := exists_pointwise_step_global hpos hb hδ
  refine ⟨C, hC, fun g₀ A hA hg₀ hl2 t ht ↦ ?_⟩
  obtain ⟨hu₀_norm, hu₀_l2⟩ := scaled_lpTop_hyps hA hg₀ hl2
  have hsm_t : fputLinearizedSemigroupLinf β γ hpos t g₀ =
      A • fputLinearizedSemigroupLinf β γ hpos t (A⁻¹ • g₀) := by
    rw [map_smul, smul_smul, mul_inv_cancel₀ hA.ne', one_smul]
  filter_upwards [hstep (A⁻¹ • g₀) hu₀_norm hu₀_l2 t ht, Lp.ext_iff.mp hsm_t,
    Lp.coeFn_smul A (fputLinearizedSemigroupLinf β γ hpos t (A⁻¹ • g₀)),
    Lp.coeFn_smul A⁻¹ g₀] with ξ hξ h1 h2 h3
  simp only [Pi.smul_apply, smul_eq_mul] at h2 h3
  rw [h1, h2, abs_mul, abs_of_pos hA]
  have hmul := mul_le_mul_of_nonneg_left hξ hA.le
  rw [h3, abs_mul, abs_of_pos (inv_pos.mpr hA)] at hmul
  exact hmul.trans_eq (by field_simp [hA.ne'])

private lemma exists_pointwise_step_bulk_scaled {β γ α b δ : ℝ} (hβ : 0 ≤ β) (hγ : 0 < γ)
    (hα0 : 0 < α) (hα : α < 3 / 5) (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (g₀ : Lp ℝ ⊤ μB) {A : ℝ}, 0 < A → ‖g₀‖ ≤ A →
      (∀ s : ℝ, 0 ≤ s → ‖fputLinearizedSemigroupLp β γ (hpos_pd hβ hγ) s (lpTopToTwo g₀)‖ ≤
        A * timeBracket s ^ b) →
      ∀ t : ℝ, 0 ≤ t → ∀ᵐ ξ ∂μB, ξ ∈ bulkSet t α →
        |(fputLinearizedSemigroupLinf β γ (hpos_pd hβ hγ) t g₀ : T → ℝ) ξ| ≤
          C * A * fputDispersion ξ ^ (-(1 / 6 : ℝ)) * timeBracket t ^ (b + δ) := by
  let hpos := hpos_pd hβ hγ
  obtain ⟨C, hC, hstep⟩ := exists_pointwise_step_bulk (b := b) hβ hγ hα0 hα hδ
  refine ⟨C, hC, fun g₀ A hA hg₀ hl2 t ht ↦ ?_⟩
  obtain ⟨hu₀_norm, hu₀_l2⟩ := scaled_lpTop_hyps hA hg₀ hl2
  have hsm_t : fputLinearizedSemigroupLinf β γ hpos t g₀ =
      A • fputLinearizedSemigroupLinf β γ hpos t (A⁻¹ • g₀) := by
    rw [map_smul, smul_smul, mul_inv_cancel₀ hA.ne', one_smul]
  filter_upwards [hstep (A⁻¹ • g₀) hu₀_norm hu₀_l2 t ht, Lp.ext_iff.mp hsm_t,
    Lp.coeFn_smul A (fputLinearizedSemigroupLinf β γ hpos t (A⁻¹ • g₀))] with ξ hξ h1 h2 hbulk
  simp only [Pi.smul_apply, smul_eq_mul] at h2
  rw [h1, h2, abs_mul, abs_of_pos hA]
  exact (mul_le_mul_of_nonneg_left (hξ hbulk) hA.le).trans_eq (by ring)

end PointwiseSteps

/-! ### 4. Theorem 10 and Overview Theorem 7: Six-Step Iterative Pointwise Decay -/

section PointwiseDecayTheorem

private lemma edge_disp_rpow_le {t α p : ℝ} (hα : 0 ≤ α) (hp : 0 ≤ p) {ξ : T}
    (hξ : ξ ∈ edgeSet t α) : fputDispersion ξ ^ p ≤ timeBracket t ^ (-α * p) := by
  have hle : fputDispersion ξ ≤ timeBracket t ^ (-α) :=
    (fputDispersion_le_on_edgeSet hα hξ).trans
      (by linarith [Real.rpow_nonneg (timeBracket_nonneg t) (-α)])
  exact (Real.rpow_le_rpow (fputDispersion_nonneg ξ) hle hp).trans_eq
    (Real.rpow_mul (timeBracket_nonneg t) (-α) p).symm

private lemma edge_step_of_global {β γ α b δ₁ p e_out A C_s : ℝ}
    (hpos : ∀ ξ, 0 < β * fputDispersion ξ + γ) (hα : 0 ≤ α) (hp : 0 ≤ p)
    (hC_s : 0 ≤ C_s) (hA : 0 ≤ A) (he1 : -α * p ≤ e_out)
    (he2 : -α * (3 / 2 : ℝ) + (b + 1 + δ₁) ≤ e_out) {u₀ : Lp ℝ ⊤ μB}
    (hu₀ : ∀ᵐ ξ ∂μB, |(u₀ : T → ℝ) ξ| ≤ fputDispersion ξ ^ p)
    (hglob : ∀ s : ℝ, 0 ≤ s → ∀ᵐ ξ ∂μB,
      |(fputLinearizedSemigroupLinf β γ hpos s u₀ : T → ℝ) ξ| ≤
        |(u₀ : T → ℝ) ξ| + C_s * A * fputDispersion ξ ^ (3 / 2 : ℝ) *
          timeBracket s ^ (b + 1 + δ₁)) :
    ∀ s : ℝ, 0 ≤ s → ∀ᵐ ξ ∂μB, ξ ∈ edgeSet s α →
      |(fputLinearizedSemigroupLinf β γ hpos s u₀ : T → ℝ) ξ| ≤
        (1 + C_s * A) * timeBracket s ^ e_out := fun s hs ↦ by
  filter_upwards [hglob s hs, hu₀] with ξ hξ hu hmem
  have htb_ge1 : 1 ≤ timeBracket s := by linarith [ten_le_timeBracket s]
  have hu_e : |(u₀ : T → ℝ) ξ| ≤ timeBracket s ^ e_out :=
    (hu.trans (edge_disp_rpow_le hα hp hmem)).trans (Real.rpow_le_rpow_of_exponent_le htb_ge1 he1)
  have hprod : fputDispersion ξ ^ (3 / 2 : ℝ) * timeBracket s ^ (b + 1 + δ₁) ≤
      timeBracket s ^ e_out :=
    ((mul_le_mul_of_nonneg_right (edge_disp_rpow_le hα (by norm_num) hmem)
      (Real.rpow_nonneg (timeBracket_nonneg s) _)).trans_eq
      (Real.rpow_add (timeBracket_pos s) _ _).symm).trans
      (Real.rpow_le_rpow_of_exponent_le htb_ge1 he2)
  have hmul := mul_le_mul_of_nonneg_left hprod (mul_nonneg hC_s hA)
  linarith

private lemma pointwise_decay_unit {β γ μ ν δ : ℝ} (hβ : 0 ≤ β) (hγ : 0 < γ)
    (hμ : μ ∈ Icc (1 / 6 : ℝ) (1 / 2)) (hν : ν ∈ Icc (1 / 6 : ℝ) (1 / 2)) (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (u₀ : Lp ℝ ⊤ μB),
      lpTopToTwo u₀ ∈ (rayleighJeansSpanL2 β γ (hpos_pd hβ hγ))ᗮ →
      (∀ᵐ ξ ∂μB, |(u₀ : T → ℝ) ξ| ≤ fputDispersion ξ ^ ν) →
      ∀ t : ℝ, 0 ≤ t → ∀ᵐ ξ ∂μB,
        |(fputLinearizedSemigroupLinf β γ (hpos_pd hβ hγ) t u₀ : T → ℝ) ξ| ≤
          C * timeBracket t ^ (-(3 / 5 : ℝ) * (μ + ν) + δ) * fputDispersion ξ ^ (-μ) := by
  let hpos := hpos_pd hβ hγ
  set ε₀ : ℝ := min (1 / 100 : ℝ) (δ / 20)
  have hε₀_pos : 0 < ε₀ := lt_min (by norm_num) (by positivity)
  have hε₀_le : ε₀ ≤ 1 / 100 := min_le_left _ _; have hε₀_δ : ε₀ ≤ δ / 20 := min_le_right _ _
  set α : ℝ := 3 / 5 - ε₀
  have hα0 : 0 < α := by dsimp only [α]; linarith
  have hα : α < 3 / 5 := by dsimp only [α]; linarith
  set e₁ : ℝ := 1 + ε₀ - (3 / 2 : ℝ) * α; set b₁ : ℝ := e₁ - α / 2
  set e₂ : ℝ := b₁ + 1 + ε₀ - (3 / 2 : ℝ) * α; set b₂ : ℝ := e₂ - α / 2
  set e₃ : ℝ := -(3 / 5 : ℝ) * ν + (17 / 2 : ℝ) * ε₀; set b₃ : ℝ := e₃ - α / 2
  have hb₁_gt : -1 < b₁ := by dsimp only [b₁, e₁, α]; linarith
  have hb₂_gt : -1 < b₂ := by dsimp only [b₂, e₂, b₁, e₁, α]; linarith
  obtain ⟨C₁, hC₁, hstep1⟩ :=
    exists_pointwise_step_global_scaled (b := 0) hpos (by norm_num) hε₀_pos
  obtain ⟨C₂, hC₂, hstep2⟩ := exists_l2_decay_of_edge_bound (e := e₁) hβ hγ hα0 hα
  obtain ⟨C₃, hC₃, hstep3⟩ := exists_pointwise_step_global_scaled (b := b₁) hpos hb₁_gt hε₀_pos
  obtain ⟨C₄, hC₄, hstep4⟩ := exists_l2_decay_of_edge_bound (e := e₂) hβ hγ hα0 hα
  obtain ⟨C₅, hC₅, hstep5⟩ := exists_pointwise_step_global_scaled (b := b₂) hpos hb₂_gt hε₀_pos
  obtain ⟨C₆, hC₆, hstep6⟩ := exists_l2_decay_of_edge_bound (e := e₃) hβ hγ hα0 hα
  obtain ⟨C₇, hC₇, hstep7⟩ := exists_pointwise_step_bulk_scaled (b := b₃) hβ hγ hα0 hα hε₀_pos
  set A₀ : ℝ := Real.sqrt (2 * Real.pi)
  have hA₀_ge1 : 1 ≤ A₀ := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith [Real.pi_gt_three])
  have hA₀_pos : 0 < A₀ := lt_of_lt_of_le zero_lt_one hA₀_ge1
  set A₁ : ℝ := max A₀ (1 + C₁ * A₀); set A₂ : ℝ := max A₀ (C₂ * A₁)
  set A₃ : ℝ := max A₀ (1 + C₃ * A₂); set A₄ : ℝ := max A₀ (C₄ * A₃)
  set A₅ : ℝ := max A₀ (1 + C₅ * A₄); set A₆ : ℝ := max A₀ (C₆ * A₅)
  have hA₁ : 0 < A₁ := hA₀_pos.trans_le (le_max_left _ _)
  have hA₂ : 0 < A₂ := hA₀_pos.trans_le (le_max_left _ _)
  have hA₃ : 0 < A₃ := hA₀_pos.trans_le (le_max_left _ _)
  have hA₄ : 0 < A₄ := hA₀_pos.trans_le (le_max_left _ _)
  have hA₅ : 0 < A₅ := hA₀_pos.trans_le (le_max_left _ _)
  have hA₆ : 0 < A₆ := hA₀_pos.trans_le (le_max_left _ _)
  set C_final : ℝ := max A₅ (C₇ * A₆); have hCf_pos : 0 < C_final := hA₅.trans_le (le_max_left _ _)
  refine ⟨C_final, hCf_pos, fun u₀ hu₀_orth hu₀_ae_ν t ht ↦ ?_⟩
  have hu₀_ae_0 : ∀ᵐ ξ ∂μB, |(u₀ : T → ℝ) ξ| ≤ fputDispersion ξ ^ (0 : ℝ) :=
    hu₀_ae_ν.mono fun ξ hξ ↦ by
      rw [Real.rpow_zero]
      exact hξ.trans (Real.rpow_le_one (fputDispersion_nonneg ξ) (fputDispersion_le_one ξ)
        (by linarith [hν.1]))
  have hu₀_ae_16 : ∀ᵐ ξ ∂μB, |(u₀ : T → ℝ) ξ| ≤ fputDispersion ξ ^ (1 / 6 : ℝ) :=
    hu₀_ae_ν.mono fun ξ hξ ↦ hξ.trans <| by
      by_cases hω0 : fputDispersion ξ = 0
      · rw [hω0, Real.zero_rpow (by linarith [hν.1]), Real.zero_rpow (by norm_num)]
      · exact Real.rpow_le_rpow_of_exponent_ge
          (lt_of_le_of_ne (fputDispersion_nonneg ξ) (Ne.symm hω0)) (fputDispersion_le_one ξ) hν.1
  have hu₀_norm1 : ‖u₀‖ ≤ 1 := by
    rw [Lp.norm_def]
    exact (memLp_top_of_ae_abs_le (Lp.aestronglyMeasurable u₀) zero_le_one
      (hu₀_ae_0.mono fun ξ hξ ↦ by simpa [Real.rpow_zero] using hξ)).2
  have hu₀_normA₀ : ‖u₀‖ ≤ A₀ := hu₀_norm1.trans hA₀_ge1
  have hu₀_l2_A₀ : ‖lpTopToTwo u₀‖ ≤ A₀ :=
    (norm_lpTopToTwo_le u₀).trans ((mul_le_mul_of_nonneg_left hu₀_norm1 hA₀_pos.le).trans_eq
      (mul_one _))
  have hl2_0 : ∀ s : ℝ, 0 ≤ s →
      ‖fputLinearizedSemigroupLp β γ hpos s (lpTopToTwo u₀)‖ ≤ A₀ * timeBracket s ^ (0 : ℝ) :=
    fun s hs ↦ by
      rw [Real.rpow_zero, mul_one]
      exact (norm_fputLinearizedSemigroupLp_le hpos hs (lpTopToTwo u₀)).trans hu₀_l2_A₀
  have hedge1 : ∀ s : ℝ, 0 ≤ s → ∀ᵐ ξ ∂μB, ξ ∈ edgeSet s α →
      |(fputLinearizedSemigroupLinf β γ hpos s u₀ : T → ℝ) ξ| ≤ A₁ * timeBracket s ^ e₁ :=
    fun s hs ↦ (edge_step_of_global hpos hα0.le le_rfl hC₁.le hA₀_pos.le
      (by dsimp only [e₁, α]; linarith) (by dsimp only [e₁]; linarith)
      hu₀_ae_0 (hstep1 u₀ hA₀_pos hu₀_normA₀ hl2_0) s hs).mono fun ξ hξ hmem ↦
      (hξ hmem).trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
        (Real.rpow_nonneg (timeBracket_nonneg s) _))
  have hl2_1 : ∀ s : ℝ, 0 ≤ s →
      ‖fputLinearizedSemigroupLp β γ hpos s (lpTopToTwo u₀)‖ ≤ A₂ * timeBracket s ^ b₁ :=
    fun s hs ↦ (hstep2 u₀ hA₁.le hu₀_orth (hu₀_l2_A₀.trans (le_max_left _ _)) hedge1 s hs).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg (timeBracket_nonneg s) _))
  have hedge2 : ∀ s : ℝ, 0 ≤ s → ∀ᵐ ξ ∂μB, ξ ∈ edgeSet s α →
      |(fputLinearizedSemigroupLinf β γ hpos s u₀ : T → ℝ) ξ| ≤ A₃ * timeBracket s ^ e₂ :=
    fun s hs ↦ (edge_step_of_global hpos hα0.le (by norm_num) hC₃.le hA₂.le
      (by dsimp only [e₂, b₁, e₁, α]; linarith) (by dsimp only [e₂]; linarith)
      hu₀_ae_16 (hstep3 u₀ hA₂ (hu₀_normA₀.trans (le_max_left _ _)) hl2_1) s hs).mono
      fun ξ hξ hmem ↦ (hξ hmem).trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
        (Real.rpow_nonneg (timeBracket_nonneg s) _))
  have hl2_2 : ∀ s : ℝ, 0 ≤ s →
      ‖fputLinearizedSemigroupLp β γ hpos s (lpTopToTwo u₀)‖ ≤ A₄ * timeBracket s ^ b₂ :=
    fun s hs ↦ (hstep4 u₀ hA₃.le hu₀_orth (hu₀_l2_A₀.trans (le_max_left _ _)) hedge2 s hs).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg (timeBracket_nonneg s) _))
  have hedge3 : ∀ s : ℝ, 0 ≤ s → ∀ᵐ ξ ∂μB, ξ ∈ edgeSet s α →
      |(fputLinearizedSemigroupLinf β γ hpos s u₀ : T → ℝ) ξ| ≤ A₅ * timeBracket s ^ e₃ :=
    fun s hs ↦ (edge_step_of_global hpos hα0.le (by linarith [hν.1]) hC₅.le hA₄.le
      (by dsimp only [e₃, α]; nlinarith [hν.2])
      (by dsimp only [e₃, b₂, e₂, b₁, e₁, α]; linarith [hν.2])
      hu₀_ae_ν (hstep5 u₀ hA₄ (hu₀_normA₀.trans (le_max_left _ _)) hl2_2) s hs).mono
      fun ξ hξ hmem ↦ (hξ hmem).trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
        (Real.rpow_nonneg (timeBracket_nonneg s) _))
  have hl2_3 : ∀ s : ℝ, 0 ≤ s →
      ‖fputLinearizedSemigroupLp β γ hpos s (lpTopToTwo u₀)‖ ≤ A₆ * timeBracket s ^ b₃ :=
    fun s hs ↦ (hstep6 u₀ hA₅.le hu₀_orth (hu₀_l2_A₀.trans (le_max_left _ _)) hedge3 s hs).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg (timeBracket_nonneg s) _))
  have hbulk_t := hstep7 u₀ hA₆ (hu₀_normA₀.trans (le_max_left _ _)) hl2_3 t ht
  have htb_ge1 : 1 ≤ timeBracket t := by linarith [ten_le_timeBracket t]
  have htb_cmp : timeBracket t ^ (b₃ + ε₀) ≤ timeBracket t ^ (-(3 / 5 : ℝ) * (μ + ν) + δ) :=
    Real.rpow_le_rpow_of_exponent_le htb_ge1 (by dsimp only [b₃, e₃, α]; linarith [hμ.2])
  have htb_edge : timeBracket t ^ (-α * μ + e₃) ≤
      timeBracket t ^ (-(3 / 5 : ℝ) * (μ + ν) + δ) :=
    Real.rpow_le_rpow_of_exponent_le htb_ge1 (by dsimp only [e₃, α]; nlinarith [hμ.2])
  filter_upwards [hedge3 t ht, hbulk_t, ae_fputDispersion_pos] with ξ he_ξ hb_ξ hω_pos
  by_cases hmem : ξ ∈ edgeSet t α
  · have h1_le : fputDispersion ξ ^ μ *
          |(fputLinearizedSemigroupLinf β γ hpos t u₀ : T → ℝ) ξ| ≤
        C_final * timeBracket t ^ (-(3 / 5 : ℝ) * (μ + ν) + δ) :=
      ((mul_le_mul (edge_disp_rpow_le hα0.le (by linarith [hμ.1]) hmem) (he_ξ hmem)
        (abs_nonneg _) (Real.rpow_nonneg (timeBracket_nonneg t) _)).trans_eq
        (by rw [← mul_assoc, mul_comm (timeBracket t ^ (-α * μ)) A₅, mul_assoc,
          ← Real.rpow_add (timeBracket_pos t)])).trans
        (mul_le_mul (le_max_left _ _) htb_edge (Real.rpow_nonneg (timeBracket_nonneg t) _)
          hCf_pos.le)
    exact ((mul_le_mul_of_nonneg_left h1_le (Real.rpow_nonneg hω_pos.le _)).trans_eq'
      (by rw [← mul_assoc, ← Real.rpow_add hω_pos, neg_add_cancel, Real.rpow_zero,
        one_mul])).trans_eq (by ring)
  · have hω_cmp : fputDispersion ξ ^ (-(1 / 6 : ℝ)) ≤ fputDispersion ξ ^ (-μ) :=
      Real.rpow_le_rpow_of_exponent_ge hω_pos (fputDispersion_le_one ξ) (by linarith [hμ.1])
    exact ((hb_ξ (by rw [bulkSet_def]; exact hmem)).trans (mul_le_mul
      (mul_le_mul (le_max_right _ _) hω_cmp (Real.rpow_nonneg hω_pos.le _) hCf_pos.le) htb_cmp
      (Real.rpow_nonneg (timeBracket_nonneg t) _)
      (mul_nonneg hCf_pos.le (Real.rpow_nonneg hω_pos.le _)))).trans_eq (by ring)

/-- **Theorem 10** (`\label{theoremdecay}`, `arXiv:2606.01358v1`, Section 8.4, lines 3154–3208):
for $\beta \ge 0$, $\gamma > 0$, $\mu, \nu \in [1/6, 1/2]$, and $\delta > 0$, any initial datum
$g_0 \in \omega^\nu L^\infty(\mathbb{T})$ orthogonal to $\mathrm{Ker}\,L$ in $L^2(\mathbb{T})$
satisfies
$\|\omega^\mu e^{tL} g_0\|_{L^\infty} \le C \langle t \rangle^{-\frac{3}{5}(\mu+\nu)+\delta}
\|\omega^{-\nu} g_0\|_{L^\infty}$ for all $t \ge 0$.
(Note: `weightedLinftyNorm α f` is $\|\omega^{-\alpha} f\|_{L^\infty}$, so `weightedLinftyNorm (-μ)`
is $\|\omega^\mu (\cdot)\|_{L^\infty}$ and `weightedLinftyNorm ν` is
$\|\omega^{-\nu} (\cdot)\|_{L^\infty}$.) -/
theorem fputLinearizedSemigroup_pointwise_decay {β γ μ ν δ : ℝ}
    (hβ : 0 ≤ β) (hγ : 0 < γ)
    (hμ : μ ∈ Icc (1 / 6 : ℝ) (1 / 2)) (hν : ν ∈ Icc (1 / 6 : ℝ) (1 / 2)) (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (g₀ : Lp ℝ ⊤ brillouinMeasure),
      lpTopToTwo g₀ ∈ (rayleighJeansSpanL2 β γ
        (fun ξ ↦ add_pos_of_nonneg_of_pos (mul_nonneg hβ (fputDispersion_nonneg ξ)) hγ))ᗮ →
      MemWeightedLinfty ν (g₀ : AddCircle (2 * Real.pi) → ℝ) →
      ∀ t : ℝ, 0 ≤ t →
        MemWeightedLinfty (-μ) (fputLinearizedSemigroupLinf β γ
          (fun ξ ↦ add_pos_of_nonneg_of_pos (mul_nonneg hβ (fputDispersion_nonneg ξ)) hγ)
          t g₀ : AddCircle (2 * Real.pi) → ℝ) ∧
        weightedLinftyNorm (-μ) (fputLinearizedSemigroupLinf β γ
          (fun ξ ↦ add_pos_of_nonneg_of_pos (mul_nonneg hβ (fputDispersion_nonneg ξ)) hγ)
          t g₀ : AddCircle (2 * Real.pi) → ℝ) ≤
          C * timeBracket t ^ (-(3 / 5 : ℝ) * (μ + ν) + δ) *
            weightedLinftyNorm ν (g₀ : AddCircle (2 * Real.pi) → ℝ) := by
  let hpos := hpos_pd hβ hγ
  obtain ⟨C, hC, hunit⟩ := pointwise_decay_unit hβ hγ hμ hν hδ
  refine ⟨C, hC, fun g₀ horth hmem_ν t ht ↦ ?_⟩
  set M := weightedLinftyNorm ν (g₀ : T → ℝ)
  have hM_nn : 0 ≤ M := weightedLinftyNorm_nonneg ν _
  by_cases hM0 : M = 0
  · have hg₀_zero : g₀ = 0 := by
      ext1; filter_upwards [ae_abs_le_weightedLinftyNorm_mul_rpow hmem_ν,
        Lp.coeFn_zero ℝ ⊤ μB] with ξ h1 h2
      rw [h2]; simp only [Pi.zero_apply]; exact abs_nonpos_iff.mp (by simpa [M, hM0] using h1)
    have hsg0 : fputLinearizedSemigroupLinf β γ hpos t g₀ = 0 := by rw [hg₀_zero, map_zero]
    rw [hsg0]
    have h0_ae : ((0 : Lp ℝ ⊤ μB) : T → ℝ) =ᵐ[μB] (0 : T → ℝ) := Lp.coeFn_zero ℝ ⊤ μB
    refine ⟨(memWeightedLinfty_zero (-μ)).congr_ae h0_ae.symm, ?_⟩
    rw [weightedLinftyNorm_congr_ae h0_ae, weightedLinftyNorm_zero]
    exact mul_nonneg (mul_nonneg hC.le (Real.rpow_nonneg (timeBracket_nonneg t) _)) hM_nn
  · have hM_pos : 0 < M := lt_of_le_of_ne hM_nn (Ne.symm hM0)
    set u₀ : Lp ℝ ⊤ μB := M⁻¹ • g₀
    have hu₀_orth : lpTopToTwo u₀ ∈ (rayleighJeansSpanL2 β γ hpos)ᗮ := by
      rw [map_smul]; exact Submodule.smul_mem _ _ horth
    have hu₀_ae_ν : ∀ᵐ ξ ∂μB, |(u₀ : T → ℝ) ξ| ≤ fputDispersion ξ ^ ν := by
      filter_upwards [Lp.coeFn_smul M⁻¹ g₀,
        ae_abs_le_weightedLinftyNorm_mul_rpow hmem_ν] with ξ hsm hbd
      simp only [Pi.smul_apply, smul_eq_mul] at hsm
      rw [hsm, abs_mul, abs_of_pos (inv_pos.mpr hM_pos)]
      have hbd' : |(g₀ : T → ℝ) ξ| ≤ M * fputDispersion ξ ^ ν := hbd
      exact (mul_le_mul_of_nonneg_left hbd' (inv_nonneg.mpr hM_pos.le)).trans_eq
        (by field_simp [hM_pos.ne'])
    have hsm_t : fputLinearizedSemigroupLinf β γ hpos t g₀ =
        M • fputLinearizedSemigroupLinf β γ hpos t u₀ := by
      rw [map_smul, smul_smul, mul_inv_cancel₀ hM_pos.ne', one_smul]
    have hae_final : ∀ᵐ ξ ∂μB,
        |(fputLinearizedSemigroupLinf β γ hpos t g₀ : T → ℝ) ξ| ≤
          (C * timeBracket t ^ (-(3 / 5 : ℝ) * (μ + ν) + δ) * M) * fputDispersion ξ ^ (-μ) := by
      filter_upwards [hunit u₀ hu₀_orth hu₀_ae_ν t ht, Lp.ext_iff.mp hsm_t,
        Lp.coeFn_smul M (fputLinearizedSemigroupLinf β γ hpos t u₀)] with ξ hu_ξ h1 h2
      simp only [Pi.smul_apply, smul_eq_mul] at h2
      rw [h1, h2, abs_mul, abs_of_pos hM_pos]
      exact (mul_le_mul_of_nonneg_left hu_ξ hM_pos.le).trans_eq (by ring)
    exact weightedLinftyNorm_le_of_ae_bound (Lp.aestronglyMeasurable _)
      (mul_nonneg (mul_nonneg hC.le (Real.rpow_nonneg (timeBracket_nonneg t) _)) hM_nn) hae_final

/-- **Overview Theorem 7** (`\label{theo:decay linear semigr FPUT}`, `arXiv:2606.01358v1`,
Section 8.1, lines 2510–2515): polynomial pointwise decay of $e^{tL}$ in weighted $L^\infty$
spaces for all $\beta \ge 0$, $\gamma > 0$, $\mu, \nu \in [1/6, 1/2]$, and $\delta > 0$. -/
theorem overview_thm7_decay_linear_semigroup {β γ μ ν δ : ℝ}
    (hβ : 0 ≤ β) (hγ : 0 < γ)
    (hμ : μ ∈ Icc (1 / 6 : ℝ) (1 / 2)) (hν : ν ∈ Icc (1 / 6 : ℝ) (1 / 2)) (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (g₀ : Lp ℝ ⊤ brillouinMeasure),
      lpTopToTwo g₀ ∈ (rayleighJeansSpanL2 β γ
        (fun ξ ↦ add_pos_of_nonneg_of_pos (mul_nonneg hβ (fputDispersion_nonneg ξ)) hγ))ᗮ →
      MemWeightedLinfty ν (g₀ : AddCircle (2 * Real.pi) → ℝ) →
      ∀ t : ℝ, 0 ≤ t →
        weightedLinftyNorm (-μ) (fputLinearizedSemigroupLinf β γ
          (fun ξ ↦ add_pos_of_nonneg_of_pos (mul_nonneg hβ (fputDispersion_nonneg ξ)) hγ)
          t g₀ : AddCircle (2 * Real.pi) → ℝ) ≤
          C * timeBracket t ^ (-(3 / 5 : ℝ) * (μ + ν) + δ) *
            weightedLinftyNorm ν (g₀ : AddCircle (2 * Real.pi) → ℝ) := by
  obtain ⟨C, hC, hthm⟩ := fputLinearizedSemigroup_pointwise_decay hβ hγ hμ hν hδ
  exact ⟨C, hC, fun g₀ horth hmem t ht ↦ (hthm g₀ horth hmem t ht).2⟩

/-- Function-level corollary of Theorem 10 for raw functions $g_0 \in \omega^\nu L^\infty$
satisfying the two integral orthogonality conditions $\int \mathfrak{f} g_0 = 0$ and
$\int \omega \mathfrak{f} g_0 = 0$. -/
theorem fputLinearizedSemigroup_pointwise_decay_of_memWeighted {β γ μ ν δ : ℝ}
    (hβ : 0 ≤ β) (hγ : 0 < γ)
    (hμ : μ ∈ Icc (1 / 6 : ℝ) (1 / 2)) (hν : ν ∈ Icc (1 / 6 : ℝ) (1 / 2)) (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (g₀ : AddCircle (2 * Real.pi) → ℝ) (hg₀ : MemWeightedLinfty ν g₀),
      (∫ ξ, rayleighJeans fputDispersion β γ ξ * g₀ ξ ∂brillouinMeasure = 0) →
      (∫ ξ, fputDispersion ξ * rayleighJeans fputDispersion β γ ξ * g₀ ξ ∂brillouinMeasure = 0) →
      ∀ t : ℝ, 0 ≤ t →
        let u₀ : Lp ℝ ⊤ brillouinMeasure :=
          (hg₀.memLp_top_of_nonneg (by linarith [hν.1])).toLp g₀
        MemWeightedLinfty (-μ) (fputLinearizedSemigroupLinf β γ
          (fun ξ ↦ add_pos_of_nonneg_of_pos (mul_nonneg hβ (fputDispersion_nonneg ξ)) hγ)
          t u₀ : AddCircle (2 * Real.pi) → ℝ) ∧
        weightedLinftyNorm (-μ) (fputLinearizedSemigroupLinf β γ
          (fun ξ ↦ add_pos_of_nonneg_of_pos (mul_nonneg hβ (fputDispersion_nonneg ξ)) hγ)
          t u₀ : AddCircle (2 * Real.pi) → ℝ) ≤
          C * timeBracket t ^ (-(3 / 5 : ℝ) * (μ + ν) + δ) * weightedLinftyNorm ν g₀ := by
  let hpos := hpos_pd hβ hγ
  obtain ⟨C, hC, hthm⟩ := fputLinearizedSemigroup_pointwise_decay hβ hγ hμ hν hδ
  refine ⟨C, hC, fun g₀ hg₀ h0 h1 t ht ↦ ?_⟩
  let hm : MemLp g₀ ⊤ μB := hg₀.memLp_top_of_nonneg (by linarith [hν.1])
  let u₀ : Lp ℝ ⊤ μB := hm.toLp g₀
  have hae_u : (u₀ : T → ℝ) =ᵐ[μB] g₀ := MemLp.coeFn_toLp hm
  have hae_l2 : (lpTopToTwo u₀ : T → ℝ) =ᵐ[μB] g₀ := (lpTopToTwo_coeFn u₀).trans hae_u
  have horth : lpTopToTwo u₀ ∈ (rayleighJeansSpanL2 β γ hpos)ᗮ := by
    rw [mem_orthogonal_rayleighJeansSpanL2_iff_integrals]
    exact ⟨(integral_congr_ae (hae_l2.mono fun ξ hξ ↦ by rw [hξ])).trans h0,
      (integral_congr_ae (hae_l2.mono fun ξ hξ ↦ by rw [hξ])).trans h1⟩
  have hres := hthm u₀ horth (hg₀.congr_ae hae_u.symm) t ht
  rw [weightedLinftyNorm_congr_ae hae_u] at hres
  exact hres

end PointwiseDecayTheorem

end Papers.arxiv_2606_01358

end
end
