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

public import PaperLib.Probability.LevyProcess.Basic
public import PaperLib.Probability.LevyProcess.CanonicalScaleFunction
public import PaperLib.Probability.LevyProcess.ResolventDensity
public import PaperLib.Probability.LevyProcess.SpectrallyOneSided
public import Papers.arxiv_2604_08889.BoundedVariation
public import Papers.arxiv_2604_08889.Defs
public import Papers.arxiv_2604_08889.UnboundedVariation

import PaperLib.Probability.LevyProcess.ScaleFunctionExistence
import Papers.arxiv_2604_08889.OrbitRAP

/-!
# Resolvent-Density Formulation of Ivanovs's Identity (`q > 0`)

Supporting module for `Papers.arxiv_2604_08889.PathDecomposition` establishing the
`q`-resolvent-density form of Ivanovs's identity (`eq:Ivanovs_identity`) and the bounded- and
unbounded-variation hitting-probability formulas (`eq:hitting_bv_final`, `eq:hitting_ubv`) for
`q > 0`, proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2604_08889.leftResolventDensity`, `Papers.arxiv_2604_08889.resolventDensity_zero`,
  `Papers.arxiv_2604_08889.ivanovs_identity_leftResolvent`,
  `Papers.arxiv_2604_08889.leftResolventDensity_eq_resolventDensity_of_pos`,
  `Papers.arxiv_2604_08889.ivanovs_identity_resolvent`.
* `Papers.arxiv_2604_08889.bv_hitting_prob_eq_leftResolvent`,
  `Papers.arxiv_2604_08889.bv_hitting_prob_eq_resolvent`,
  `Papers.arxiv_2604_08889.uv_hitting_prob_eq_resolvent`.
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set TopologicalSpace
open scoped ENNReal Matrix NNReal Topology

namespace Papers.arxiv_2604_08889

/-! ### 2. Ivanovs's Identity and Hitting-Probability Representations -/

section IvanovsIdentity

/-- Strict-inequality (left-continuous) `q`-potential density
`u_{<}^{(q)}(x) = (Φ_q / q) e^{-Φ_q x} 𝔼[1_{I_{e_q} < x} e^{Φ_q I_{e_q}}]`.
On `(-∞, 0)` it agrees identically with `resolventDensity P L q Φq x`, while at `x = 0` it equals
the left limit `u^{(q)}(0-) = Φ'(q) - W^{(q)}(0)`. -/
def leftResolventDensity {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (L : ℝ → Ω → ℝ)
    (q Φq x : ℝ) : ℝ :=
  (Φq / q) * Real.exp (-Φq * x) *
    ∫ t in Ioi (0 : ℝ), q * Real.exp (-q * t) *
      ∫ ω, (if sInf ((L · ω) '' Icc 0 t) < x
        then Real.exp (Φq * sInf ((L · ω) '' Icc 0 t)) else 0) ∂P

theorem leftResolventDensity_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (L : ℝ → Ω → ℝ)
    (q Φq x : ℝ) :
    leftResolventDensity P L q Φq x =
      (Φq / q) * Real.exp (-Φq * x) *
        ∫ t in Ioi (0 : ℝ), q * Real.exp (-q * t) *
          ∫ ω, (if sInf ((L · ω) '' Icc 0 t) < x
            then Real.exp (Φq * sInf ((L · ω) '' Icc 0 t)) else 0) ∂P := by rfl

/-- Value of the resolvent density at `0`: `u^{(q)}(0) = (ψ'(Φ_q))⁻¹`. -/
theorem resolventDensity_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {L : ℝ → Ω → ℝ} {ψ : ℝ → ℝ} (h : HasLaplaceExponent P L ψ)
    (htop : Tendsto ψ atTop atTop) {q : ℝ} (hq : 0 < q) :
    resolventDensity P L q (laplaceRightInverse ψ q) 0 =
      (deriv ψ (laplaceRightInverse ψ q))⁻¹ := by
  set Φq := laplaceRightInverse ψ q
  have h1 := h.resolventDensity_of_pos htop hq zero_lt_one
  obtain ⟨_, hΦ_deriv⟩ := h.hasDerivAt_laplaceRightInverse htop hq
  rw [hΦ_deriv.deriv, mul_one] at h1
  have hrel : resolventDensity P L q Φq 1 =
      Real.exp (-Φq) * resolventDensity P L q Φq 0 := by
    rw [resolventDensity_def, resolventDensity_def]
    simp only [mul_one, mul_zero, Real.exp_zero, min_eq_left zero_le_one, min_self]
    ring
  rw [hrel] at h1
  exact mul_left_cancel₀ (Real.exp_ne_zero (-Φq)) (by linarith)

private lemma integral_exp_sInf_eq_inv_deriv {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {L : ℝ → Ω → ℝ} {ψ : ℝ → ℝ} (h : HasLaplaceExponent P L ψ)
    (htop : Tendsto ψ atTop atTop) {q : ℝ} (hq : 0 < q) :
    (laplaceRightInverse ψ q / q) *
      ∫ t in Ioi (0 : ℝ), q * Real.exp (-q * t) *
        ∫ ω, Real.exp (laplaceRightInverse ψ q * sInf ((L · ω) '' Icc 0 t)) ∂P =
      (deriv ψ (laplaceRightInverse ψ q))⁻¹ := by
  set Φq := laplaceRightInverse ψ q
  have h0 := resolventDensity_zero h htop hq
  rw [resolventDensity_def, mul_zero, Real.exp_zero, mul_one, min_self] at h0
  rw [← h0]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
  congr 1
  refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
  dsimp only
  rw [ite_eq_left_iff.mpr fun hn ↦ absurd (h.isLevyProcess.sInf_Icc_nonpos ht.out.le ω) hn]

private lemma integrable_sInf_ind_loc {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {L : ℝ → Ω → ℝ} (hL : IsLevyProcess P L) {Φq : ℝ} (hΦ : 0 ≤ Φq) {t : ℝ} (ht : 0 ≤ t)
    {A : Set ℝ} [DecidablePred (· ∈ A)] (hAm : MeasurableSet A) :
    Integrable (fun ω ↦ if sInf ((L · ω) '' Icc 0 t) ∈ A
      then Real.exp (Φq * sInf ((L · ω) '' Icc 0 t)) else 0) P := by
  have := hL.isProbabilityMeasure
  have hm := hL.measurable_sInf_Icc ht
  refine Integrable.of_bound
    ((Real.continuous_exp.measurable.comp (measurable_const.mul hm)).ite (hm hAm)
      measurable_const).aestronglyMeasurable 1 (ae_of_all _ fun ω ↦ ?_)
  split_ifs
  · rw [Real.norm_of_nonneg (Real.exp_nonneg _), Real.exp_le_one_iff]
    exact mul_nonpos_of_nonneg_of_nonpos hΦ (hL.sInf_Icc_nonpos ht ω)
  · simp

private lemma integrableOn_outer_sInf_ind_loc {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {L : ℝ → Ω → ℝ} (hL : IsLevyProcess P L) {q Φq : ℝ} (hq : 0 < q) (hΦ : 0 ≤ Φq)
    {A : Set ℝ} [DecidablePred (· ∈ A)] (hAm : MeasurableSet A) :
    IntegrableOn (fun t : ℝ ↦ q * Real.exp (-q * t) *
      ∫ ω, (if sInf ((L · ω) '' Icc 0 t) ∈ A
        then Real.exp (Φq * sInf ((L · ω) '' Icc 0 t)) else 0) ∂P) (Ioi 0) volume := by
  have := hL.isProbabilityMeasure
  have hdom : IntegrableOn (fun t : ℝ ↦ q * Real.exp (-q * t)) (Ioi 0) volume :=
    (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hq) 0).const_mul q
  have hF_meas : Measurable (fun p : Ω × ℝ ↦
      if sInf ((L · p.1) '' Icc 0 (max p.2 0)) ∈ A
        then Real.exp (Φq * sInf ((L · p.1) '' Icc 0 (max p.2 0))) else 0) :=
    (Real.continuous_exp.measurable.comp
      (measurable_const.mul hL.measurable_sInf_uncurry)).ite
      (hL.measurable_sInf_uncurry hAm) measurable_const
  have hint_meas : Measurable (fun t : ℝ ↦ ∫ ω,
      (if sInf ((L · ω) '' Icc 0 (max t 0)) ∈ A
        then Real.exp (Φq * sInf ((L · ω) '' Icc 0 (max t 0))) else 0) ∂P) := by
    have hnn : ∀ p : Ω × ℝ, 0 ≤ (if sInf ((L · p.1) '' Icc 0 (max p.2 0)) ∈ A
        then Real.exp (Φq * sInf ((L · p.1) '' Icc 0 (max p.2 0))) else 0) := fun _ ↦ by
      split_ifs <;> positivity
    convert ((ENNReal.measurable_ofReal.comp hF_meas).lintegral_prod_left' (μ := P)).ennreal_toReal
      using 1
    ext t; dsimp only [Function.comp_apply]
    have hint_t := integrable_sInf_ind_loc hL hΦ (le_max_right t 0) hAm
    rw [← ofReal_integral_eq_lintegral_ofReal hint_t (ae_of_all _ fun ω ↦ hnn (ω, t)),
      ENNReal.toReal_ofReal (integral_nonneg fun ω ↦ hnn (ω, t))]
  have haesm : AEStronglyMeasurable (fun t : ℝ ↦ q * Real.exp (-q * t) *
      ∫ ω, (if sInf ((L · ω) '' Icc 0 t) ∈ A
        then Real.exp (Φq * sInf ((L · ω) '' Icc 0 t)) else 0) ∂P)
      (volume.restrict (Ioi 0)) := by
    have hm_pre : Measurable (fun t : ℝ ↦ q * Real.exp (-q * t)) :=
      measurable_const.mul
        (Real.continuous_exp.measurable.comp (measurable_const.mul measurable_id))
    refine (hm_pre.mul hint_meas).aestronglyMeasurable.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    simp [max_eq_left ht.out.le]
  refine hdom.mono' haesm ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have hinner_nn : 0 ≤ ∫ ω, (if sInf ((L · ω) '' Icc 0 t) ∈ A
      then Real.exp (Φq * sInf ((L · ω) '' Icc 0 t)) else 0) ∂P :=
    integral_nonneg fun _ ↦ by split_ifs <;> positivity
  have hinner_le : (∫ ω, (if sInf ((L · ω) '' Icc 0 t) ∈ A
      then Real.exp (Φq * sInf ((L · ω) '' Icc 0 t)) else 0) ∂P) ≤ 1 := by
    calc (∫ ω, (if sInf ((L · ω) '' Icc 0 t) ∈ A
          then Real.exp (Φq * sInf ((L · ω) '' Icc 0 t)) else 0) ∂P)
        ≤ ∫ _, (1 : ℝ) ∂P := integral_mono (integrable_sInf_ind_loc hL hΦ ht.out.le hAm)
            (integrable_const 1) fun ω ↦ by
          split_ifs
          · rw [Real.exp_le_one_iff]
            exact mul_nonpos_of_nonneg_of_nonpos hΦ (hL.sInf_Icc_nonpos ht.out.le ω)
          · exact zero_le_one
      _ = 1 := by simp
  rw [Real.norm_of_nonneg (mul_nonneg (by positivity) hinner_nn)]
  exact mul_le_of_le_one_right (by positivity) hinner_le

/-- **Ivanovs's identity (`eq:Ivanovs_identity`) on `[0, ∞)`** via `leftResolventDensity`:
for every `q > 0`, `x ≥ 0`, and `q`-scale function `W`,
`W x = (ψ'(Φ_q))⁻¹ * (e^{Φ_q x} - ψ'(Φ_q) * leftResolventDensity P L q Φ_q (-x))`. -/
theorem ivanovs_identity_leftResolvent {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {L : ℝ → Ω → ℝ} {ψ : ℝ → ℝ} (h : HasLaplaceExponent P L ψ)
    (htop : Tendsto ψ atTop atTop) {q : ℝ} (hq : 0 < q) {W : ℝ → ℝ}
    (hW : IsScaleFunction ψ q W) {x : ℝ} (hx : 0 ≤ x) :
    let Φq := laplaceRightInverse ψ q
    W x = (deriv ψ Φq)⁻¹ *
      (Real.exp (Φq * x) - deriv ψ Φq * leftResolventDensity P L q Φq (-x)) := by
  intro Φq
  have hL := h.isLevyProcess
  have hΦ_pos : 0 < Φq := laplaceRightInverse_pos_of_pos h.continuousOn_psi h.psi_zero htop hq
  obtain ⟨hd_pos, _⟩ := h.hasDerivAt_laplaceRightInverse htop hq
  rw [eq_canonicalScaleFunction_of_isScaleFunction h htop hq hW, canonicalScaleFunction_def,
    ite_eq_right_iff.mpr (fun hlt ↦ absurd hlt (not_lt.mpr hx)), leftResolventDensity_def]
  have hneg : -Φq * -x = Φq * x := by ring
  rw [hneg]
  have hsum_inner (t : ℝ) (ht : 0 < t) :
      (∫ ω, (if -x ≤ sInf ((L · ω) '' Icc 0 t)
          then Real.exp (Φq * sInf ((L · ω) '' Icc 0 t)) else 0) ∂P) +
        (∫ ω, (if sInf ((L · ω) '' Icc 0 t) < -x
          then Real.exp (Φq * sInf ((L · ω) '' Icc 0 t)) else 0) ∂P) =
        ∫ ω, Real.exp (Φq * sInf ((L · ω) '' Icc 0 t)) ∂P := by
    rw [← integral_add
      (by simpa only [mem_Ici] using
        integrable_sInf_ind_loc hL hΦ_pos.le ht.le (A := Ici (-x)) measurableSet_Ici)
      (by simpa only [mem_Iio] using
        integrable_sInf_ind_loc hL hΦ_pos.le ht.le (A := Iio (-x)) measurableSet_Iio)]
    refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
    by_cases hle : -x ≤ sInf ((L · ω) '' Icc 0 t)
    · simp [hle, not_lt.mpr hle]
    · simp [hle, lt_of_not_ge hle]
  have hsum_outer :
      (∫ t in Ioi (0 : ℝ), q * Real.exp (-q * t) *
          ∫ ω, (if -x ≤ sInf ((L · ω) '' Icc 0 t)
            then Real.exp (Φq * sInf ((L · ω) '' Icc 0 t)) else 0) ∂P) +
        (∫ t in Ioi (0 : ℝ), q * Real.exp (-q * t) *
          ∫ ω, (if sInf ((L · ω) '' Icc 0 t) < -x
            then Real.exp (Φq * sInf ((L · ω) '' Icc 0 t)) else 0) ∂P) =
        ∫ t in Ioi (0 : ℝ), q * Real.exp (-q * t) *
          ∫ ω, Real.exp (Φq * sInf ((L · ω) '' Icc 0 t)) ∂P := by
    have hi1 : IntegrableOn (fun t ↦ q * Real.exp (-q * t) *
        ∫ ω, (if -x ≤ sInf ((L · ω) '' Icc 0 t)
          then Real.exp (Φq * sInf ((L · ω) '' Icc 0 t)) else 0) ∂P) (Ioi 0) volume := by
      simpa only [mem_Ici] using
        integrableOn_outer_sInf_ind_loc hL hq hΦ_pos.le (A := Ici (-x)) measurableSet_Ici
    have hi2 : IntegrableOn (fun t ↦ q * Real.exp (-q * t) *
        ∫ ω, (if sInf ((L · ω) '' Icc 0 t) < -x
          then Real.exp (Φq * sInf ((L · ω) '' Icc 0 t)) else 0) ∂P) (Ioi 0) volume := by
      simpa only [mem_Iio] using
        integrableOn_outer_sInf_ind_loc hL hq hΦ_pos.le (A := Iio (-x)) measurableSet_Iio
    rw [← integral_add hi1 hi2]
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
    rw [← mul_add, hsum_inner t ht]
  have htot := integral_exp_sInf_eq_inv_deriv h htop hq
  have hcomb :
      (Φq / q) * Real.exp (Φq * x) *
          (∫ t in Ioi (0 : ℝ), q * Real.exp (-q * t) *
            ∫ ω, (if -x ≤ sInf ((L · ω) '' Icc 0 t)
              then Real.exp (Φq * sInf ((L · ω) '' Icc 0 t)) else 0) ∂P) +
        (Φq / q) * Real.exp (Φq * x) *
          (∫ t in Ioi (0 : ℝ), q * Real.exp (-q * t) *
            ∫ ω, (if sInf ((L · ω) '' Icc 0 t) < -x
              then Real.exp (Φq * sInf ((L · ω) '' Icc 0 t)) else 0) ∂P) =
        (deriv ψ Φq)⁻¹ * Real.exp (Φq * x) := by
    rw [← mul_add, hsum_outer]
    set J := ∫ t in Ioi (0 : ℝ), q * Real.exp (-q * t) *
      ∫ ω, Real.exp (Φq * sInf ((L · ω) '' Icc 0 t)) ∂P
    calc (Φq / q) * Real.exp (Φq * x) * J
        = ((Φq / q) * J) * Real.exp (Φq * x) := by ring
      _ = (deriv ψ Φq)⁻¹ * Real.exp (Φq * x) := by rw [htot]
  have hne : deriv ψ Φq ≠ 0 := hd_pos.ne'
  rw [mul_sub, ← mul_assoc, inv_mul_cancel₀ hne, one_mul]
  linarith

/-- On `(-∞, 0)` (i.e. at `-x` for `x > 0`), `leftResolventDensity` and `resolventDensity`
coincide identically (continuity of `canonicalScaleFunction` forces `I_{e_q}` to have no atoms on
`(-∞, 0)`). -/
theorem leftResolventDensity_eq_resolventDensity_of_pos {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {L : ℝ → Ω → ℝ} {ψ : ℝ → ℝ} (h : HasLaplaceExponent P L ψ)
    (htop : Tendsto ψ atTop atTop) {q x : ℝ} (hq : 0 < q) (hx : 0 < x) :
    leftResolventDensity P L q (laplaceRightInverse ψ q) (-x) =
      resolventDensity P L q (laplaceRightInverse ψ q) (-x) := by
  have := h.isProbabilityMeasure
  have hL := h.isLevyProcess
  set Φq := laplaceRightInverse ψ q
  have hΦ_pos : 0 < Φq := laplaceRightInverse_pos_of_pos h.continuousOn_psi h.psi_zero htop hq
  obtain ⟨hd_pos, _⟩ := h.hasDerivAt_laplaceRightInverse htop hq
  have hW_scale := isScaleFunction_canonicalScaleFunction h htop hq
  -- Evaluate `W(y_n)` for `y_n = x - x / (n + 2) ↑ x` and take the limit
  let yn (n : ℕ) : ℝ := x - x / ((n : ℝ) + 2)
  have hyn_pos (n : ℕ) : 0 < yn n := by
    have h2 : (1 : ℝ) < (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hlt : x / ((n : ℝ) + 2) < x := div_lt_self hx h2
    dsimp [yn]; linarith
  have hyn_lt (n : ℕ) : yn n < x := by
    have : 0 < x / ((n : ℝ) + 2) := by positivity
    dsimp [yn]; linarith
  have hyn_lim : Tendsto yn atTop (𝓝 x) := by
    have h0 : Tendsto (fun n : ℕ ↦ x / ((n : ℝ) + 2)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / (((n + 1 : ℕ) : ℝ) + 1)) atTop (𝓝 0) :=
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
      have h1' : Tendsto (fun n : ℕ ↦ x * ((1 : ℝ) / (((n + 1 : ℕ) : ℝ) + 1))) atTop (𝓝 0) := by
        simpa using h1.const_mul x
      refine h1'.congr' (Eventually.of_forall fun n ↦ ?_)
      push_cast; ring
    simpa [yn] using tendsto_const_nhds.sub h0
  have hW_lim : Tendsto (fun n ↦ canonicalScaleFunction P L ψ q (yn n)) atTop
      (𝓝 (canonicalScaleFunction P L ψ q x)) := by
    have hcont := hW_scale.continuousOn.continuousWithinAt (show x ∈ Ici 0 from hx.le)
    refine hcont.tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨hyn_lim, ?_⟩)
    exact Eventually.of_forall fun n ↦ (hyn_pos n).le
  have hdom_lim : Tendsto (fun n ↦ canonicalScaleFunction P L ψ q (yn n)) atTop
      (𝓝 ((Φq / q) * Real.exp (Φq * x) *
        ∫ t in Ioi (0 : ℝ), q * Real.exp (-q * t) *
          ∫ ω, (if -x < sInf ((L · ω) '' Icc 0 t)
            then Real.exp (Φq * sInf ((L · ω) '' Icc 0 t)) else 0) ∂P)) := by
    have hrew (n : ℕ) : canonicalScaleFunction P L ψ q (yn n) =
        (Φq / q) * Real.exp (Φq * yn n) *
          ∫ t in Ioi (0 : ℝ), q * Real.exp (-q * t) *
            ∫ ω, (if -yn n ≤ sInf ((L · ω) '' Icc 0 t)
              then Real.exp (Φq * sInf ((L · ω) '' Icc 0 t)) else 0) ∂P := by
      rw [canonicalScaleFunction_def, ite_eq_right_iff.mpr fun hlt ↦
        absurd hlt (not_lt.mpr (hyn_pos n).le)]
    simp_rw [hrew]
    refine ((Real.continuous_exp.continuousAt.tendsto.comp
      (hyn_lim.const_mul Φq)).const_mul (Φq / q)).mul ?_
    refine tendsto_integral_of_dominated_convergence (fun t ↦ q * Real.exp (-q * t))
      (fun n ↦ (integrableOn_outer_sInf_ind_loc hL hq hΦ_pos.le
        (A := Ici (-yn n)) measurableSet_Ici).aestronglyMeasurable)
      ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hq) 0).const_mul q)
      (fun n ↦ by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        have hnn : 0 ≤ ∫ ω, (if -yn n ≤ sInf ((L · ω) '' Icc 0 t)
            then Real.exp (Φq * sInf ((L · ω) '' Icc 0 t)) else 0) ∂P :=
          integral_nonneg fun _ ↦ by split_ifs <;> positivity
        have hle1 : (∫ ω, (if -yn n ≤ sInf ((L · ω) '' Icc 0 t)
            then Real.exp (Φq * sInf ((L · ω) '' Icc 0 t)) else 0) ∂P) ≤ 1 := by
          calc _ ≤ ∫ _, (1 : ℝ) ∂P :=
                integral_mono (integrable_sInf_ind_loc hL hΦ_pos.le ht.out.le
                  (A := Ici (-yn n)) measurableSet_Ici) (integrable_const 1) fun ω ↦ by
                  split_ifs
                  · rw [Real.exp_le_one_iff]
                    exact mul_nonpos_of_nonneg_of_nonpos hΦ_pos.le (hL.sInf_Icc_nonpos ht.out.le ω)
                  · exact zero_le_one
            _ = 1 := by simp
        rw [Real.norm_of_nonneg (mul_nonneg (by positivity) hnn)]
        exact mul_le_of_le_one_right (by positivity) hle1) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    refine tendsto_const_nhds.mul ?_
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
      (fun n ↦ (integrable_sInf_ind_loc hL hΦ_pos.le ht.out.le
        (A := Ici (-yn n)) measurableSet_Ici).aestronglyMeasurable)
      (integrable_const 1)
      (fun n ↦ ae_of_all _ fun ω ↦ by
        split_ifs
        · rw [Real.norm_of_nonneg (Real.exp_nonneg _), Real.exp_le_one_iff]
          exact mul_nonpos_of_nonneg_of_nonpos hΦ_pos.le (hL.sInf_Icc_nonpos ht.out.le ω)
        · simp)
      (ae_of_all _ fun ω ↦ ?_)
    set I := sInf ((L · ω) '' Icc 0 t)
    by_cases hgt : -x < I
    · have hev : ∀ᶠ n in atTop, -yn n ≤ I := by
        have hneg_lim : Tendsto (fun n ↦ -yn n) atTop (𝓝 (-x)) := hyn_lim.neg
        exact (hneg_lim.eventually (Iio_mem_nhds hgt)).mono fun _ hlt ↦ hlt.le
      exact tendsto_const_nhds.congr' (hev.mono fun n hn ↦ by simp [hgt, hn])
    · have hle : I ≤ -x := not_lt.mp hgt
      have hev : ∀ n : ℕ, ¬ (-yn n ≤ I) := fun n ↦ by linarith [hyn_lt n]
      exact tendsto_const_nhds.congr' (Eventually.of_forall fun n ↦ by simp [hgt, hev n])
  have hW_strict : canonicalScaleFunction P L ψ q x =
      (Φq / q) * Real.exp (Φq * x) *
        ∫ t in Ioi (0 : ℝ), q * Real.exp (-q * t) *
          ∫ ω, (if -x < sInf ((L · ω) '' Icc 0 t)
            then Real.exp (Φq * sInf ((L · ω) '' Icc 0 t)) else 0) ∂P :=
    tendsto_nhds_unique hW_lim hdom_lim
  -- Add `resolventDensity` to `W(x)` and compare with `ivanovs_identity_leftResolvent`.
  have hsum_inner (t : ℝ) (ht : 0 < t) :
      (∫ ω, (if -x < sInf ((L · ω) '' Icc 0 t)
          then Real.exp (Φq * sInf ((L · ω) '' Icc 0 t)) else 0) ∂P) +
        (∫ ω, (if sInf ((L · ω) '' Icc 0 t) ≤ -x
          then Real.exp (Φq * sInf ((L · ω) '' Icc 0 t)) else 0) ∂P) =
        ∫ ω, Real.exp (Φq * sInf ((L · ω) '' Icc 0 t)) ∂P := by
    rw [← integral_add
      (by simpa only [mem_Ioi] using
        integrable_sInf_ind_loc hL hΦ_pos.le ht.le (A := Ioi (-x)) measurableSet_Ioi)
      (by simpa only [mem_Iic] using
        integrable_sInf_ind_loc hL hΦ_pos.le ht.le (A := Iic (-x)) measurableSet_Iic)]
    refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
    by_cases hgt : -x < sInf ((L · ω) '' Icc 0 t)
    · simp [hgt, not_le.mpr hgt]
    · simp [hgt, le_of_not_gt hgt]
  have hsum_outer :
      (∫ t in Ioi (0 : ℝ), q * Real.exp (-q * t) *
          ∫ ω, (if -x < sInf ((L · ω) '' Icc 0 t)
            then Real.exp (Φq * sInf ((L · ω) '' Icc 0 t)) else 0) ∂P) +
        (∫ t in Ioi (0 : ℝ), q * Real.exp (-q * t) *
          ∫ ω, (if sInf ((L · ω) '' Icc 0 t) ≤ -x
            then Real.exp (Φq * sInf ((L · ω) '' Icc 0 t)) else 0) ∂P) =
        ∫ t in Ioi (0 : ℝ), q * Real.exp (-q * t) *
          ∫ ω, Real.exp (Φq * sInf ((L · ω) '' Icc 0 t)) ∂P := by
    have hi1 : IntegrableOn (fun t ↦ q * Real.exp (-q * t) *
        ∫ ω, (if -x < sInf ((L · ω) '' Icc 0 t)
          then Real.exp (Φq * sInf ((L · ω) '' Icc 0 t)) else 0) ∂P) (Ioi 0) volume := by
      simpa only [mem_Ioi] using
        integrableOn_outer_sInf_ind_loc hL hq hΦ_pos.le (A := Ioi (-x)) measurableSet_Ioi
    have hi2 : IntegrableOn (fun t ↦ q * Real.exp (-q * t) *
        ∫ ω, (if sInf ((L · ω) '' Icc 0 t) ≤ -x
          then Real.exp (Φq * sInf ((L · ω) '' Icc 0 t)) else 0) ∂P) (Ioi 0) volume := by
      simpa only [mem_Iic] using
        integrableOn_outer_sInf_ind_loc hL hq hΦ_pos.le (A := Iic (-x)) measurableSet_Iic
    rw [← integral_add hi1 hi2]
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
    rw [← mul_add, hsum_inner t ht]
  have htot := integral_exp_sInf_eq_inv_deriv h htop hq
  have hres_sum : canonicalScaleFunction P L ψ q x + resolventDensity P L q Φq (-x) =
      (deriv ψ Φq)⁻¹ * Real.exp (Φq * x) := by
    rw [hW_strict, resolventDensity_def, min_eq_right (by linarith : -x ≤ 0),
      show -Φq * -x = Φq * x by ring, ← mul_add, hsum_outer]
    set J := ∫ t in Ioi (0 : ℝ), q * Real.exp (-q * t) *
      ∫ ω, Real.exp (Φq * sInf ((L · ω) '' Icc 0 t)) ∂P
    calc (Φq / q) * Real.exp (Φq * x) * J
        = ((Φq / q) * J) * Real.exp (Φq * x) := by ring
      _ = (deriv ψ Φq)⁻¹ * Real.exp (Φq * x) := by rw [htot]
  have hivan := ivanovs_identity_leftResolvent h htop hq hW_scale hx.le
  have hleft_sum : canonicalScaleFunction P L ψ q x + leftResolventDensity P L q Φq (-x) =
      (deriv ψ Φq)⁻¹ * Real.exp (Φq * x) := by
    have hne : deriv ψ Φq ≠ 0 := hd_pos.ne'
    dsimp only at hivan
    rw [hivan, mul_sub, ← mul_assoc, inv_mul_cancel₀ hne, one_mul]
    ring
  linarith

/-- **Ivanovs's identity (`eq:Ivanovs_identity`) on `(0, ∞)`**: for every spectrally negative Lévy
process `L` with Laplace exponent `ψ` diverging to `+∞`, `q > 0`, `x > 0`, and `q`-scale function
`W`, `W x = (ψ'(Φ_q))⁻¹ * (e^{Φ_q x} - ψ'(Φ_q) * u^{(q)}(-x))`. -/
theorem ivanovs_identity_resolvent {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {L : ℝ → Ω → ℝ} {ψ : ℝ → ℝ} (h : HasLaplaceExponent P L ψ)
    (htop : Tendsto ψ atTop atTop) {q : ℝ} (hq : 0 < q) {W : ℝ → ℝ}
    (hW : IsScaleFunction ψ q W) {x : ℝ} (hx : 0 < x) :
    let Φq := laplaceRightInverse ψ q
    W x = (deriv ψ Φq)⁻¹ *
      (Real.exp (Φq * x) - deriv ψ Φq * resolventDensity P L q Φq (-x)) := by
  intro Φq
  rw [← leftResolventDensity_eq_resolventDensity_of_pos h htop hq hx]
  exact ivanovs_identity_leftResolvent h htop hq hW hx.le

/-- **Bounded-variation hitting-probability identity `(5.5)`** (`eq:hitting_bv_final`) on `[0, ∞)`
via `leftResolventDensity`: `ψ'(Φ_q) u_{<}^{(q)}(-x) = Ψ e^{G x} ν`. -/
theorem bv_hitting_prob_eq_leftResolvent {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    [DecidableEq ι] {P : Measure Ω} {L : ℝ → Ω → ℝ} {d lam q : ℝ} (hd : 0 < d) (hlam : 0 < lam)
    (hq : 0 < q) {α : ι → ℝ} {T : Matrix ι ι ℝ} (hME : IsStandardizedMatrixExponentialRep α T)
    (hL : HasLaplaceExponent P L (meLaplaceExponent d 0 lam α T (-(T *ᵥ (1 : ι → ℝ)))))
    {x : ℝ} (hx : 0 ≤ x) :
    let ψ := meLaplaceExponent d 0 lam α T (-(T *ᵥ (1 : ι → ℝ)))
    let Φq := laplaceRightInverse ψ q
    deriv ψ Φq * leftResolventDensity P L q Φq (-x) =
      bvPsiLim d lam q α T ⬝ᵥ
        (NormedSpace.exp (x • bvGenerator T (bvPsiLim d lam q α T)) *ᵥ
          bvNu d lam q α T) := by
  intro ψ Φq
  have htop : Tendsto ψ atTop atTop :=
    tendsto_meLaplaceExponent_atTop (Or.inl ⟨rfl, hd⟩) lam α T (-(T *ᵥ (1 : ι → ℝ)))
  obtain ⟨hd_pos, _⟩ := hL.hasDerivAt_laplaceRightInverse htop hq
  have hW := isScaleFunction_canonicalScaleFunction hL htop hq
  have h1 := ivanovs_identity_leftResolvent hL htop hq hW hx
  have h2 := eq_bvScaleFunction_of_isScaleFunction hd hlam hq.le hME hd_pos hW hx
  rw [bvScaleFunction_of_nonneg d lam q α T hx] at h2
  dsimp only [ψ, Φq] at h1 h2 ⊢
  have heq : (deriv ψ Φq)⁻¹ *
        (Real.exp (Φq * x) - deriv ψ Φq * leftResolventDensity P L q Φq (-x)) =
      (deriv ψ Φq)⁻¹ * (Real.exp (Φq * x) -
        bvPsiLim d lam q α T ⬝ᵥ
          (NormedSpace.exp (x • bvGenerator T (bvPsiLim d lam q α T)) *ᵥ bvNu d lam q α T)) :=
    h1.symm.trans h2
  have hcancel := mul_left_cancel₀ (inv_ne_zero hd_pos.ne') heq
  linarith

/-- **Bounded-variation hitting-probability identity `(5.5)`** (`eq:hitting_bv_final`) on `(0, ∞)`
via `resolventDensity`: `ψ'(Φ_q) u^{(q)}(-x) = Ψ e^{G x} ν`. -/
theorem bv_hitting_prob_eq_resolvent {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι]
    {P : Measure Ω} {L : ℝ → Ω → ℝ} {d lam q : ℝ} (hd : 0 < d) (hlam : 0 < lam) (hq : 0 < q)
    {α : ι → ℝ} {T : Matrix ι ι ℝ} (hME : IsStandardizedMatrixExponentialRep α T)
    (hL : HasLaplaceExponent P L (meLaplaceExponent d 0 lam α T (-(T *ᵥ (1 : ι → ℝ)))))
    {x : ℝ} (hx : 0 < x) :
    let ψ := meLaplaceExponent d 0 lam α T (-(T *ᵥ (1 : ι → ℝ)))
    let Φq := laplaceRightInverse ψ q
    deriv ψ Φq * resolventDensity P L q Φq (-x) =
      bvPsiLim d lam q α T ⬝ᵥ
        (NormedSpace.exp (x • bvGenerator T (bvPsiLim d lam q α T)) *ᵥ
          bvNu d lam q α T) := by
  intro ψ Φq
  have htop : Tendsto ψ atTop atTop :=
    tendsto_meLaplaceExponent_atTop (Or.inl ⟨rfl, hd⟩) lam α T (-(T *ᵥ (1 : ι → ℝ)))
  rw [← leftResolventDensity_eq_resolventDensity_of_pos hL htop hq hx]
  exact bv_hitting_prob_eq_leftResolvent hd hlam hq hME hL hx.le

/-- **Unbounded-variation hitting-probability identity `(5.10)`** (`eq:hitting_ubv`) on `[0, ∞)`
via `resolventDensity`: `ψ'(Φ_q) u^{(q)}(-x) = (e_1^-)ᵀ e^{G x} V` for all `x ≥ 0` (including
`x = 0`, where both sides equal `1`). -/
theorem uv_hitting_prob_eq_resolvent {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι]
    {P : Measure Ω} {L : ℝ → Ω → ℝ} {d σ lam q : ℝ} (hσ : 0 < σ) (hlam : 0 < lam) (hq : 0 < q)
    {α : ι → ℝ} {T : Matrix ι ι ℝ} (hME : IsStandardizedMatrixExponentialRep α T)
    (hL : HasLaplaceExponent P L (meLaplaceExponent d σ lam α T (-(T *ᵥ (1 : ι → ℝ)))))
    {x : ℝ} (hx : 0 ≤ x) :
    let ψ := meLaplaceExponent d σ lam α T (-(T *ᵥ (1 : ι → ℝ)))
    let Φq := laplaceRightInverse ψ q
    deriv ψ Φq * resolventDensity P L q Φq (-x) =
      uvBasisE1 ι ⬝ᵥ
        (NormedSpace.exp (x • uvGenerator (uvALim d σ lam q α T) (uvBLim d σ lam q α T) T) *ᵥ
          uvVecV d σ lam q α T) := by
  intro ψ Φq
  have htop : Tendsto ψ atTop atTop :=
    tendsto_meLaplaceExponent_atTop (Or.inr hσ.ne') lam α T (-(T *ᵥ (1 : ι → ℝ)))
  obtain ⟨hd_pos, _⟩ := hL.hasDerivAt_laplaceRightInverse htop hq
  rcases eq_or_lt_of_le hx with rfl | hx_pos
  · rw [neg_zero, resolventDensity_zero hL htop hq, mul_inv_cancel₀ hd_pos.ne',
      zero_smul, NormedSpace.exp_zero, Matrix.one_mulVec]
    simp [uvBasisE1_def, uvVecV_def, dotProduct]
  · have hW := isScaleFunction_canonicalScaleFunction hL htop hq
    have h1 := ivanovs_identity_resolvent hL htop hq hW hx_pos
    have h2 := eq_uvScaleFunction_of_isScaleFunction hσ hlam hq.le hME hd_pos hW x hx
    rw [uvScaleFunction_of_nonneg d σ lam q α T hx] at h2
    dsimp only [ψ, Φq] at h1 h2 ⊢
    have heq : (deriv ψ Φq)⁻¹ * (Real.exp (Φq * x) - deriv ψ Φq * resolventDensity P L q Φq (-x)) =
        (deriv ψ Φq)⁻¹ * (Real.exp (Φq * x) -
          uvBasisE1 ι ⬝ᵥ
            (NormedSpace.exp
                (x • uvGenerator (uvALim d σ lam q α T) (uvBLim d σ lam q α T) T) *ᵥ
              uvVecV d σ lam q α T)) :=
      h1.symm.trans h2
    have hcancel := mul_left_cancel₀ (inv_ne_zero hd_pos.ne') heq
    linarith

end IvanovsIdentity

end Papers.arxiv_2604_08889
