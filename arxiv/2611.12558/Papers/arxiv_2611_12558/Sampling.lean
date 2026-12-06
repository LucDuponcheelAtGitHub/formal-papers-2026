module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Moritz Moeller, "Gelfand and sampling
   numbers of weighted Wiener spaces", arXiv:2611.12558 (v1), https://arxiv.org/abs/2611.12558.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2611_12558.SamplingAuxUpper
public import Papers.arxiv_2611_12558.LqGelfand

import Papers.arxiv_2611_12558.GelfandProps
import Papers.arxiv_2611_12558.HarmonicAndApprox

/-!
# Sampling Numbers of Weighted Wiener Spaces in $L_q(\mathbb{T}^d)$

This file formalizes the main sampling-number results from Section 7 (`sec:samp_Lq`) of
arXiv:2611.12558v1:
- `samplingWidthLp_wiener_gt_two` (`thm:samp_main`): for `2 ≤ q < ∞`, `0 < θ ≤ 2`, and
  `r > 1/2 - 1/q + (1 - 1/θ)_+`,
  `m^{-(r - 1 + 1/q + 1/θ)} (log m)^{(d-1)(r - 1/2 + 1/q)} ≲ ϱ_m(A^r_θ)_{L_q} ≲
    m^{-(r - 1 + 1/q + 1/θ)} (log m)^{(d-1) r + 3 (r - 1 + 1/q + 1/θ)}`.
- `samplingWidthLp_wiener_linfty` (`cor:samp_L_infty`): for `0 < θ ≤ 2` and `r > (1 - 1/θ)_+`,
  `m^{-(r - 1 + 1/θ)} (log m)^{(d-1) r} ≲ ϱ_m(A^r_θ)_{L_∞} ≲
    m^{-(r - 1 + 1/θ)} (log m)^{(d-1) r + 3 (r - 1 + 1/θ)}`.
- `samplingWidthLp_wiener_le_two` (final Corollary): for `1 ≤ q ≤ 2`, `1 ≤ θ ≤ 2`, and
  `r > 1 - 1/θ`,
  `m^{-(r - 1/2 + 1/θ)} (log m)^{(d-1) r} ≲ ϱ_m(A^r_θ)_{L_q} ≲
    m^{-(r - 1/2 + 1/θ)} (log m)^{(d-1) r + 3 (r - 1/2 + 1/θ)}`.
-/

noncomputable section

open MeasureTheory Filter Finset
open scoped ENNReal NNReal BigOperators

namespace Papers.arxiv_2611_12558

public section

/-! ### 1. Monotonicity, Finiteness, and Lower-Bound Comparison Lemmas -/

private theorem eSamplingWidthLp_lt_top {d : ℕ} {X : Type*}
    [AddCommGroup X] [Module ℂ X] [Norm X]
    (toCont : X →ₗ[ℂ] C(UnitAddTorus (Fin d), ℂ))
    (hB : ∃ B : ℝ, ∀ f : X, ‖f‖ ≤ 1 → ‖toCont f‖ ≤ B)
    (q : ℝ≥0∞) [Fact (1 ≤ q)] (m : ℕ) :
    PaperLib.UnitAddTorus.eSamplingWidthLp toCont q m < ⊤ := by
  obtain ⟨B, hB⟩ := hB
  refine lt_of_le_of_lt
    (PaperLib.UnitAddTorus.eSamplingWidthLp_le_of_forall toCont (fun _ ↦ 0) (fun _ ↦ 0)
      (c := ENNReal.ofReal (max B 0)) fun f hf ↦ ?_)
    ENNReal.ofReal_lt_top
  rw [sub_zero, Lp.eNorm_def,
    eLpNorm_congr_ae (ContinuousMap.coeFn_toLp (p := q) (μ := volume) (𝕜 := ℂ) (toCont f))]
  refine (eLpNorm_le_eLpNorm_of_exponent_le le_top).trans ?_
  rw [eLpNorm_exponent_top (toCont f).continuous.aestronglyMeasurable]
  refine eLpNormEssSup_le_of_ae_eNorm_bound (Filter.Eventually.of_forall fun x ↦ ?_)
  rw [← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal
    ((ContinuousMap.norm_coe_le_norm (toCont f) x).trans ((hB f hf).trans (le_max_left _ _)))

private theorem eSamplingWidthLp_antitone {d : ℕ} {X : Type*}
    [AddCommGroup X] [Module ℂ X] [Norm X]
    (toCont : X →ₗ[ℂ] C(UnitAddTorus (Fin d), ℂ))
    (q : ℝ≥0∞) [Fact (1 ≤ q)] :
    Antitone (PaperLib.UnitAddTorus.eSamplingWidthLp toCont q) := by
  intro m₁ m₂ hm
  rw [PaperLib.UnitAddTorus.eSamplingWidthLp_def, PaperLib.UnitAddTorus.eSamplingWidthLp_def]
  refine le_iInf₂ fun pts₁ R₁ ↦ ?_
  let pts₂ : Fin m₂ → UnitAddTorus (Fin d) := fun j ↦
    if hj : (j : ℕ) < m₁ then pts₁ ⟨j, hj⟩ else 0
  let R₂ : (Fin m₂ → ℂ) → Lp ℂ q (volume : Measure (UnitAddTorus (Fin d))) :=
    fun v ↦ R₁ (fun j : Fin m₁ ↦ v ⟨j.1, lt_of_lt_of_le j.2 hm⟩)
  refine iInf₂_le_of_le pts₂ R₂ (iSup_le fun f ↦ ?_)
  have hpts : (fun j : Fin m₁ ↦ toCont f.1 (pts₂ ⟨j.1, lt_of_lt_of_le j.2 hm⟩)) =
      fun j : Fin m₁ ↦ toCont f.1 (pts₁ j) := funext fun j ↦ by
    simp [pts₂, j.2]
  have hR : R₂ (fun j ↦ toCont f.1 (pts₂ j)) = R₁ (fun j ↦ toCont f.1 (pts₁ j)) := by
    dsimp [R₂]; rw [hpts]
  rw [hR]
  exact le_iSup (fun y : {y : X // ‖y‖ ≤ 1} ↦
    ‖ContinuousMap.toLp q (volume : Measure (UnitAddTorus (Fin d))) ℂ (toCont y.1) -
      R₁ (fun j ↦ toCont y.1 (pts₁ j))‖ₑ) f

private theorem samplingWidthLp_antitone {d : ℕ} {X : Type*}
    [AddCommGroup X] [Module ℂ X] [Norm X]
    (toCont : X →ₗ[ℂ] C(UnitAddTorus (Fin d), ℂ))
    (hB : ∃ B : ℝ, ∀ f : X, ‖f‖ ≤ 1 → ‖toCont f‖ ≤ B)
    (q : ℝ≥0∞) [Fact (1 ≤ q)] :
    Antitone (PaperLib.UnitAddTorus.samplingWidthLp toCont q) := by
  intro m₁ m₂ hm
  rw [PaperLib.UnitAddTorus.samplingWidthLp_def, PaperLib.UnitAddTorus.samplingWidthLp_def]
  exact ENNReal.toReal_mono (eSamplingWidthLp_lt_top toCont hB q m₁).ne
    (eSamplingWidthLp_antitone toCont q hm)

private theorem eSamplingWidthLp_le_of_exponent_le {d : ℕ} {X : Type*}
    [AddCommGroup X] [Module ℂ X] [Norm X]
    (toCont : X →ₗ[ℂ] C(UnitAddTorus (Fin d), ℂ)) {q₁ q₂ : ℝ≥0∞}
    [Fact (1 ≤ q₁)] [Fact (1 ≤ q₂)] (hq : q₁ ≤ q₂) (m : ℕ) :
    PaperLib.UnitAddTorus.eSamplingWidthLp toCont q₁ m ≤
      PaperLib.UnitAddTorus.eSamplingWidthLp toCont q₂ m := by
  rw [PaperLib.UnitAddTorus.eSamplingWidthLp_def, PaperLib.UnitAddTorus.eSamplingWidthLp_def]
  refine le_iInf₂ fun pts R₂ ↦ ?_
  let R₁ : (Fin m → ℂ) → Lp ℂ q₁ (volume : Measure (UnitAddTorus (Fin d))) :=
    fun v ↦ ((Lp.memLp (R₂ v)).mono_exponent hq).toLp (R₂ v)
  refine iInf₂_le_of_le pts R₁ (iSup_le fun f ↦ ?_)
  have hae1 :
      ((ContinuousMap.toLp q₁ volume ℂ (toCont f.1) - R₁ (fun j ↦ toCont f.1 (pts j)) :
        Lp ℂ q₁ volume) : UnitAddTorus (Fin d) → ℂ) =ᵐ[volume]
      ((ContinuousMap.toLp q₂ volume ℂ (toCont f.1) - R₂ (fun j ↦ toCont f.1 (pts j)) :
        Lp ℂ q₂ volume) : UnitAddTorus (Fin d) → ℂ) := by
    filter_upwards
      [Lp.coeFn_sub (ContinuousMap.toLp q₁ volume ℂ (toCont f.1))
          (R₁ (fun j ↦ toCont f.1 (pts j))),
        Lp.coeFn_sub (ContinuousMap.toLp q₂ volume ℂ (toCont f.1))
          (R₂ (fun j ↦ toCont f.1 (pts j))),
        ContinuousMap.coeFn_toLp (p := q₁) (μ := volume) (𝕜 := ℂ) (toCont f.1),
        ContinuousMap.coeFn_toLp (p := q₂) (μ := volume) (𝕜 := ℂ) (toCont f.1),
        ((Lp.memLp (R₂ (fun j ↦ toCont f.1 (pts j)))).mono_exponent hq).coeFn_toLp]
      with x hsub1 hsub2 h1 h2 hR
    rw [hsub1, hsub2, Pi.sub_apply, Pi.sub_apply, h1, h2, hR]
  have hle :
      ‖ContinuousMap.toLp q₁ volume ℂ (toCont f.1) -
          R₁ (fun j ↦ toCont f.1 (pts j))‖ₑ ≤
        ‖ContinuousMap.toLp q₂ volume ℂ (toCont f.1) -
          R₂ (fun j ↦ toCont f.1 (pts j))‖ₑ := by
    rw [Lp.eNorm_def, Lp.eNorm_def, eLpNorm_congr_ae hae1]
    exact eLpNorm_le_eLpNorm_of_exponent_le hq
  exact hle.trans (le_iSup (fun y : {y : X // ‖y‖ ≤ 1} ↦
    ‖ContinuousMap.toLp q₂ (volume : Measure (UnitAddTorus (Fin d))) ℂ (toCont y.1) -
      R₂ (fun j ↦ toCont y.1 (pts j))‖ₑ) f)

private theorem samplingWidthLp_le_of_exponent_le {d : ℕ} {X : Type*}
    [AddCommGroup X] [Module ℂ X] [Norm X]
    (toCont : X →ₗ[ℂ] C(UnitAddTorus (Fin d), ℂ))
    (hB : ∃ B : ℝ, ∀ f : X, ‖f‖ ≤ 1 → ‖toCont f‖ ≤ B) {q₁ q₂ : ℝ≥0∞}
    [Fact (1 ≤ q₁)] [Fact (1 ≤ q₂)] (hq : q₁ ≤ q₂) (m : ℕ) :
    PaperLib.UnitAddTorus.samplingWidthLp toCont q₁ m ≤
      PaperLib.UnitAddTorus.samplingWidthLp toCont q₂ m := by
  rw [PaperLib.UnitAddTorus.samplingWidthLp_def, PaperLib.UnitAddTorus.samplingWidthLp_def]
  exact ENNReal.toReal_mono (eSamplingWidthLp_lt_top toCont hB q₂ m).ne
    (eSamplingWidthLp_le_of_exponent_le toCont hq m)

private theorem norm_le_norm_toLp_top {d : ℕ} (g : C(UnitAddTorus (Fin d), ℂ)) :
    ‖g‖ ≤ ‖ContinuousMap.toLp ⊤ (volume : Measure (UnitAddTorus (Fin d))) ℂ g‖ := by
  refine (ContinuousMap.norm_le _ (norm_nonneg _)).mpr fun x ↦ ?_
  have hae : ∀ᵐ y ∂(volume : Measure (UnitAddTorus (Fin d))),
      ‖g y‖ ≤
        ‖ContinuousMap.toLp ⊤ (volume : Measure (UnitAddTorus (Fin d))) ℂ g‖ := by
    have h1 := ae_le_eLpNormEssSup
      (f := (ContinuousMap.toLp ⊤ (volume : Measure (UnitAddTorus (Fin d))) ℂ g :
        UnitAddTorus (Fin d) → ℂ))
      (μ := (volume : Measure (UnitAddTorus (Fin d))))
    have h2 : eLpNormEssSup
        (ContinuousMap.toLp ⊤ (volume : Measure (UnitAddTorus (Fin d))) ℂ g :
          UnitAddTorus (Fin d) → ℂ) volume =
        ‖ContinuousMap.toLp ⊤ (volume : Measure (UnitAddTorus (Fin d))) ℂ g‖ₑ := by
      rw [← eLpNorm_exponent_top
        (Lp.aestronglyMeasurable (ContinuousMap.toLp ⊤ volume ℂ g)), Lp.eNorm_def]
    filter_upwards [h1, ContinuousMap.coeFn_toLp (p := ⊤) (μ := volume) (𝕜 := ℂ) g]
      with y hy1 hy2
    rw [← hy2]
    have h3 : ‖(ContinuousMap.toLp ⊤ (volume : Measure (UnitAddTorus (Fin d))) ℂ g :
        UnitAddTorus (Fin d) → ℂ) y‖ₑ ≤
        ENNReal.ofReal
          ‖ContinuousMap.toLp ⊤ (volume : Measure (UnitAddTorus (Fin d))) ℂ g‖ := by
      rw [ofReal_norm, ← h2]
      exact hy1
    rwa [← ofReal_norm, ENNReal.ofReal_le_ofReal_iff (norm_nonneg _)] at h3
  have hU : IsOpen {y : UnitAddTorus (Fin d) |
      ‖ContinuousMap.toLp ⊤ (volume : Measure (UnitAddTorus (Fin d))) ℂ g‖ < ‖g y‖} :=
    isOpen_lt continuous_const g.continuous.norm
  have hnull : (volume : Measure (UnitAddTorus (Fin d))) {y |
      ‖ContinuousMap.toLp ⊤ (volume : Measure (UnitAddTorus (Fin d))) ℂ g‖ < ‖g y‖} =
      0 :=
    measure_mono_null (fun _ hy ↦ not_le.mpr hy) (ae_iff.mp hae)
  have hempty := hU.eq_empty_of_measure_zero hnull
  by_contra hlt
  have hmem : x ∈ {y : UnitAddTorus (Fin d) |
      ‖ContinuousMap.toLp ⊤ (volume : Measure (UnitAddTorus (Fin d))) ℂ g‖ < ‖g y‖} :=
    not_le.mp hlt
  rw [hempty] at hmem
  exact hmem

private theorem quasiGelfandNumber_wiener_le_samplingWidthLp {d : ℕ} {r : ℝ}
    {θ q : ℝ≥0∞} (hθ : 0 < θ) [Fact (1 ≤ q)] (hEmb : HasWeightedEmbedding θ 1 r)
    (m : ℕ) :
    (PaperLib.NormedSpace.quasiGelfandNumber (toLp d r hθ hEmb (q := q)) m).toReal ≤
      PaperLib.UnitAddTorus.samplingWidthLp (toCont d r hθ hEmb) q m := by
  obtain ⟨B, hB_pos, hB⟩ := exists_toCont_bound d r hθ hEmb
  have hB' : ∃ B' : ℝ,
      ∀ f : WeightedWienerSpace d r θ, ‖f‖ ≤ 1 → ‖toCont d r hθ hEmb f‖ ≤ B' :=
    ⟨B, fun f hf ↦ (hB f).trans (mul_le_of_le_one_right hB_pos.le hf)⟩
  have h1 := quasiGelfandNumber_le_eGelfandWidth (toLp d r hθ hEmb (q := q))
    (fun f ↦ (WeightedWienerSpace.isQuasiNorm hθ).norm_neg f) m
  have h2 := eGelfandWidth_wiener_le_eSamplingWidthLp d r hθ (q := q) hEmb m
  rw [PaperLib.UnitAddTorus.samplingWidthLp_def]
  exact ENNReal.toReal_mono (eSamplingWidthLp_lt_top (toCont d r hθ hEmb) hB' q m).ne
    (h1.trans h2)

private theorem quasiGelfandNumber_toCont_le_samplingWidthLp_top {d : ℕ} {r : ℝ}
    {θ : ℝ≥0∞} (hθ : 0 < θ) (hEmb : HasWeightedEmbedding θ 1 r) (m : ℕ) :
    (PaperLib.NormedSpace.quasiGelfandNumber (toCont d r hθ hEmb) m).toReal ≤
      PaperLib.UnitAddTorus.samplingWidthLp (toCont d r hθ hEmb) ⊤ m := by
  obtain ⟨B, hB_pos, hB⟩ := exists_toCont_bound d r hθ hEmb
  have hB' : ∃ B' : ℝ,
      ∀ f : WeightedWienerSpace d r θ, ‖f‖ ≤ 1 → ‖toCont d r hθ hEmb f‖ ≤ B' :=
    ⟨B, fun f hf ↦ (hB f).trans (mul_le_of_le_one_right hB_pos.le hf)⟩
  have hqn : PaperLib.NormedSpace.quasiGelfandNumber (toCont d r hθ hEmb) m ≤
      PaperLib.NormedSpace.quasiGelfandNumber (toLp d r hθ hEmb (q := ⊤)) m := by
    refine PaperLib.NormedSpace.le_quasiGelfandNumber_iff.mpr fun M hM ↦ ?_
    refine (PaperLib.NormedSpace.quasiGelfandNumber_le _ hM).trans ?_
    rw [PaperLib.NormedSpace.quasiSubmoduleENorm_def, PaperLib.NormedSpace.quasiSubmoduleENorm_def]
    refine iSup_le fun x ↦ le_trans
      (ENNReal.ofReal_le_ofReal (norm_le_norm_toLp_top (toCont d r hθ hEmb x.1))) ?_
    rw [← toLp_apply]
    exact le_iSup (fun y : {y : WeightedWienerSpace d r θ // y ∈ M ∧ ‖y‖ ≤ 1} ↦
      ENNReal.ofReal ‖toLp d r hθ hEmb (q := ⊤) y.1‖) x
  have h1 := quasiGelfandNumber_le_eGelfandWidth (toLp d r hθ hEmb (q := ⊤))
    (fun f ↦ (WeightedWienerSpace.isQuasiNorm hθ).norm_neg f) m
  have h2 := eGelfandWidth_wiener_le_eSamplingWidthLp d r hθ (q := ⊤) hEmb m
  rw [PaperLib.UnitAddTorus.samplingWidthLp_def]
  exact ENNReal.toReal_mono (eSamplingWidthLp_lt_top (toCont d r hθ hEmb) hB' ⊤ m).ne
    ((hqn.trans h1).trans h2)

/-! ### 2. Generic Sparse Fourier Sampling Upper Bound (`2 ≤ q ≤ ∞`) -/

private theorem log_ge_one_of_three_le {n : ℕ} (hn : 3 ≤ n) : 1 ≤ Real.log n := by
  have h1 : (5 / 6 : ℝ) < Real.exp (-1 / 6) := by
    linarith [Real.add_one_lt_exp (by norm_num : (-1 / 6 : ℝ) ≠ 0)]
  have h2 : Real.exp (1 / 6) < 6 / 5 := by
    rw [show (1 / 6 : ℝ) = -(-1 / 6) by ring, Real.exp_neg]
    exact inv_lt_of_inv_lt₀ (by norm_num) (by linarith)
  have h3 : Real.exp 1 < (6 / 5 : ℝ) ^ 6 := by
    rw [show (1 : ℝ) = ((6 : ℕ) : ℝ) * (1 / 6 : ℝ) by norm_num, Real.exp_nat_mul]
    exact pow_lt_pow_left₀ h2 (Real.exp_pos _).le (by norm_num)
  have hexp : Real.exp 1 < 3 := lt_trans h3 (by norm_num)
  calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
    _ ≤ Real.log n := Real.log_le_log (Real.exp_pos 1) (hexp.le.trans (by exact_mod_cast hn))

private theorem log_le_four_rpow_quarter {x : ℝ} (hx : 1 ≤ x) :
    Real.log x ≤ 4 * x ^ (1 / 4 : ℝ) := by
  have hx_pos : 0 < x := by linarith
  have hpow : (x ^ (1 / 4 : ℝ)) ^ 4 = x := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx_pos.le]
    norm_num
  have hlog_eq : Real.log x = 4 * Real.log (x ^ (1 / 4 : ℝ)) := by
    conv_lhs => rw [← hpow]
    rw [Real.log_pow]
    norm_num
  have hsub := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx_pos (1 / 4 : ℝ))
  linarith

private theorem samplingWidthLp_wiener_ge_two_upper {d : ℕ} (hd : 1 ≤ d) {r : ℝ}
    {θ q : ℝ≥0∞} (hθ : 0 < θ) (h2q : 2 ≤ q)
    (hr : max 0 (1 - PaperLib.NormedSpace.invExponent θ) < r) :
    have : Fact (1 ≤ q) := ⟨le_trans one_le_two h2q⟩
    let hEmb : HasWeightedEmbedding θ 1 r :=
      hasWeightedEmbedding_one_of_posPart_lt (by simpa [posPart_def, max_comm] using hr)
    AsympLe
      (fun m ↦ PaperLib.UnitAddTorus.samplingWidthLp (toCont d r hθ hEmb) q m)
      (fun m ↦ (m : ℝ) ^ (-(r - 1 + PaperLib.NormedSpace.invExponent q +
        PaperLib.NormedSpace.invExponent θ)) *
        (Real.log m) ^ (((d - 1 : ℕ) : ℝ) * r +
          3 * (r - 1 + PaperLib.NormedSpace.invExponent q +
            PaperLib.NormedSpace.invExponent θ))) := by
  intro _ hEmb
  obtain ⟨C₀, hC₀, C, hC, hMSU⟩ := samplingWidthLp_le_msu (K := quasiNormModulus θ) hd
  obtain ⟨B, hB_pos, hB⟩ := exists_toCont_bound d r hθ hEmb
  have hB' : ∃ B' : ℝ,
      ∀ f : WeightedWienerSpace d r θ, ‖f‖ ≤ 1 → ‖toCont d r hθ hEmb f‖ ≤ B' :=
    ⟨B, fun f hf ↦ (hB f).trans (mul_le_of_le_one_right hB_pos.le hf)⟩
  have hEmb0 : HasWeightedEmbedding θ 1 (r - 0) := by simpa using hEmb
  have hinv1 : PaperLib.NormedSpace.invExponent (1 : ℝ≥0∞) = 1 := by
    rw [PaperLib.NormedSpace.invExponent_of_ne_top ENNReal.one_ne_top]; norm_num
  have hbest_le : AsympLe
      (fun m ↦ (PaperLib.UnitAddTorus.eBestMTermWiener (toCont d r hθ hEmb) m).toReal)
      (fun m ↦ (m : ℝ) ^ (1 - PaperLib.NormedSpace.invExponent θ - r) *
        (Real.log m) ^ (((d - 1 : ℕ) : ℝ) * r)) := by
    have h1 : AsympLe
        (fun m ↦ (eBestMTermWienerTo d r hθ zero_lt_one hEmb0 m).toReal)
        (fun m ↦ (m : ℝ) ^ (PaperLib.NormedSpace.invExponent 1 -
          PaperLib.NormedSpace.invExponent θ - r) *
          (Real.log m) ^ (((d - 1 : ℕ) : ℝ) * r)) :=
      ((asympEq_iff _ _).mp
        (bestMTerm_wiener_asymp hd hθ zero_lt_one (by rwa [hinv1]))).1
    have h1' : AsympLe
        (fun m ↦ (eBestMTermWienerTo d r hθ zero_lt_one hEmb0 m).toReal)
        (fun m ↦ (m : ℝ) ^ (1 - PaperLib.NormedSpace.invExponent θ - r) *
          (Real.log m) ^ (((d - 1 : ℕ) : ℝ) * r)) := by
      simpa only [hinv1] using h1
    simpa only [← eBestMTermWiener_toCont_eq hθ hEmb hEmb0] using h1'
  obtain ⟨C₁, hC₁, m₁_best, hm₁_best⟩ := (asympLe_iff _ _).mp hbest_le
  have hcube_le := ((asympEq_iff _ _).mp (eBestTrigCubeApproxLinfty_wiener_asymp hd hθ hr)).1
  obtain ⟨C₂, hC₂, M₀_cube, hM₀_cube⟩ := (asympLe_iff _ _).mp hcube_le
  have hr_pos : 0 < r := lt_of_le_of_lt (le_max_left _ _) hr
  have hinv_nn : 0 ≤ PaperLib.NormedSpace.invExponent θ := by
    by_cases hθtop : θ = ⊤
    · simp [hθtop]
    · rw [PaperLib.NormedSpace.invExponent_of_ne_top hθtop]; positivity
  have h1_le_inv : θ ≤ 1 → 1 ≤ PaperLib.NormedSpace.invExponent θ := fun hθ1 ↦ by
    have hθtop : θ ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hθ1
    have hθt_pos : 0 < θ.toReal := ENNReal.toReal_pos hθ.ne' hθtop
    have hθt_le : θ.toReal ≤ 1 := by simpa using ENNReal.toReal_mono ENNReal.one_ne_top hθ1
    rw [PaperLib.NormedSpace.invExponent_of_ne_top hθtop]
    exact one_le_one_div hθt_pos hθt_le
  set α_num : ℝ := r + PaperLib.NormedSpace.invExponent θ - 1 / 2
  have hα_num_pos : 0 < α_num := by
    by_cases hθ1 : θ ≤ 1
    · have h1_le := h1_le_inv hθ1
      dsimp [α_num]; linarith
    · have h1_lt := lt_of_le_of_lt (le_max_right _ _) hr
      dsimp [α_num]; linarith
  set α_den : ℝ := if θ ≤ 1 then r else r - 1 + PaperLib.NormedSpace.invExponent θ
  have hα_den_pos : 0 < α_den := by
    dsimp [α_den]; split_ifs with hθ1
    · exact hr_pos
    · linarith [lt_of_le_of_lt (le_max_right _ _) hr]
  set κ : ℝ := α_num / α_den
  have hκ_pos : 0 < κ := div_pos hα_num_pos hα_den_pos
  set p : ℝ := PaperLib.NormedSpace.invExponent q
  set β : ℝ := r - 1 + p + PaperLib.NormedSpace.invExponent θ
  have hβ_pos : 0 < β := by
    have hp_nn : 0 ≤ p := by
      dsimp [p]
      by_cases hqtop : q = ⊤
      · simp [hqtop]
      · rw [PaperLib.NormedSpace.invExponent_of_ne_top hqtop]; positivity
    by_cases hθ1 : θ ≤ 1
    · have h1_le := h1_le_inv hθ1
      dsimp [β]; linarith
    · have h1_lt := lt_of_le_of_lt (le_max_right _ _) hr
      dsimp [β]; linarith
  set A : ℝ := 2 * (C₀ : ℝ) * (d : ℝ) * (1 + κ)
  have hA_ge1 : 1 ≤ A := by
    have hC₀_r : (1 : ℝ) ≤ C₀ := by exact_mod_cast hC₀
    have hd_r : (1 : ℝ) ≤ d := by exact_mod_cast hd
    have hcd : (1 : ℝ) ≤ (C₀ : ℝ) * d := one_le_mul_of_one_le_of_one_le hC₀_r hd_r
    have h2cd : (2 : ℝ) ≤ 2 * (C₀ : ℝ) * d := by linarith
    have h1k : (1 : ℝ) ≤ 1 + κ := by linarith
    exact le_trans (by norm_num) (mul_le_mul h2cd h1k zero_le_one (by positivity))
  have hA_pos : 0 < A := by linarith
  let M_fn : ℕ → ℕ := fun m ↦ Nat.ceil ((m : ℝ) ^ κ)
  let m₁ : ℕ := max (max m₁_best 3) (Nat.ceil ((max (M₀_cube : ℝ) 3) ^ (1 / κ)))
  have hm₁_3 : 3 ≤ m₁ := le_trans (le_max_right _ _) (le_max_left _ _)
  have hM_ge : ∀ m : ℕ, m₁ ≤ m → max M₀_cube 3 ≤ M_fn m := fun m hm ↦ by
    have h1 : ((max (M₀_cube : ℝ) 3) ^ (1 / κ)) ≤ (m : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast le_trans (le_max_right _ _) hm)
    have h2 : max (M₀_cube : ℝ) 3 ≤ (m : ℝ) ^ κ := by
      have hrp := Real.rpow_le_rpow (by positivity) h1 hκ_pos.le
      rwa [← Real.rpow_mul (by positivity), one_div_mul_cancel hκ_pos.ne',
        Real.rpow_one] at hrp
    have h3 : max (M₀_cube : ℝ) 3 ≤ (M_fn m : ℝ) := h2.trans (Nat.le_ceil _)
    have ha : M₀_cube ≤ M_fn m := by
      exact_mod_cast (le_max_left (M₀_cube : ℝ) 3).trans h3
    have hb : 3 ≤ M_fn m := by
      exact_mod_cast (le_max_right (M₀_cube : ℝ) 3).trans h3
    exact max_le ha hb
  have hm_step : ∀ m : ℕ, m₁ ≤ m →
      let n : ℕ := C₀ * Nat.ceil ((m : ℝ) * d * (Real.log m) ^ 2 * Real.log (M_fn m))
      (n : ℝ) ≤ A * (m : ℝ) * (Real.log m) ^ 3 ∧
      PaperLib.UnitAddTorus.samplingWidthLp (toCont d r hθ hEmb) q n ≤
        (C * (C₁ + C₂)) *
          ((m : ℝ) ^ (-β) * (Real.log m) ^ (((d - 1 : ℕ) : ℝ) * r)) := by
    intro m hm n
    have hm3 : 3 ≤ m := hm₁_3.trans hm
    have hm_pos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
    have hm_ge1 : (1 : ℝ) ≤ m := by exact_mod_cast (by omega : 1 ≤ m)
    have hlog_ge1 : 1 ≤ Real.log m := log_ge_one_of_three_le hm3
    have hM_max := hM_ge m hm
    have hM_cube : M₀_cube ≤ M_fn m := le_trans (le_max_left _ _) hM_max
    have hM3 : 3 ≤ M_fn m := le_trans (le_max_right _ _) hM_max
    have hM_pos : (0 : ℝ) < M_fn m := by exact_mod_cast (by omega : 0 < M_fn m)
    have hlogM_ge1 : 1 ≤ Real.log (M_fn m) := log_ge_one_of_three_le hM3
    have hM_le : (M_fn m : ℝ) ≤ 2 * (m : ℝ) ^ κ := by
      have h1 : (M_fn m : ℝ) ≤ (m : ℝ) ^ κ + 1 := (Nat.ceil_lt_add_one (by positivity)).le
      have h2 : 1 ≤ (m : ℝ) ^ κ := Real.one_le_rpow hm_ge1 hκ_pos.le
      linarith
    have hlogM_le : Real.log (M_fn m) ≤ (1 + κ) * Real.log m := by
      have h2m : (2 : ℝ) ≤ m := by exact_mod_cast (by omega : 2 ≤ m)
      calc Real.log (M_fn m) ≤ Real.log (2 * (m : ℝ) ^ κ) := Real.log_le_log hM_pos hM_le
        _ = Real.log 2 + Real.log ((m : ℝ) ^ κ) := Real.log_mul two_ne_zero (by positivity)
        _ = Real.log 2 + κ * Real.log m := by rw [Real.log_rpow hm_pos]
        _ ≤ Real.log m + κ * Real.log m :=
            add_le_add (Real.log_le_log zero_lt_two h2m) le_rfl
        _ = (1 + κ) * Real.log m := by ring
    have hn_le : (n : ℝ) ≤ A * (m : ℝ) * (Real.log m) ^ 3 := by
      have hd_r : (1 : ℝ) ≤ d := by exact_mod_cast hd
      have hmd : (1 : ℝ) ≤ (m : ℝ) * d := one_le_mul_of_one_le_of_one_le hm_ge1 hd_r
      have hmd2 : (1 : ℝ) ≤ (m : ℝ) * d * (Real.log m) ^ 2 :=
        one_le_mul_of_one_le_of_one_le hmd (by nlinarith)
      have hinner_ge1 : 1 ≤ (m : ℝ) * d * (Real.log m) ^ 2 * Real.log (M_fn m) :=
        one_le_mul_of_one_le_of_one_le hmd2 hlogM_ge1
      have hceil_le :
          (Nat.ceil ((m : ℝ) * d * (Real.log m) ^ 2 * Real.log (M_fn m)) : ℝ) ≤
            2 * ((m : ℝ) * d * (Real.log m) ^ 2 * Real.log (M_fn m)) := by
        linarith [Nat.ceil_lt_add_one (by positivity :
          0 ≤ (m : ℝ) * d * (Real.log m) ^ 2 * Real.log (M_fn m))]
      have hprod_le : (m : ℝ) * d * (Real.log m) ^ 2 * Real.log (M_fn m) ≤
          (m : ℝ) * d * (1 + κ) * (Real.log m) ^ 3 := by
        calc (m : ℝ) * d * (Real.log m) ^ 2 * Real.log (M_fn m)
            ≤ (m : ℝ) * d * (Real.log m) ^ 2 * ((1 + κ) * Real.log m) := by gcongr
          _ = (m : ℝ) * d * (1 + κ) * (Real.log m) ^ 3 := by ring
      calc (n : ℝ) = (C₀ : ℝ) *
              (Nat.ceil ((m : ℝ) * d * (Real.log m) ^ 2 * Real.log (M_fn m)) : ℝ) := by
            dsimp [n]; push_cast; ring
        _ ≤ (C₀ : ℝ) * (2 * ((m : ℝ) * d * (Real.log m) ^ 2 * Real.log (M_fn m))) := by
            gcongr
        _ ≤ (C₀ : ℝ) * (2 * ((m : ℝ) * d * (1 + κ) * (Real.log m) ^ 3)) := by gcongr
        _ = A * (m : ℝ) * (Real.log m) ^ 3 := by dsimp [A]; ring
    have heBest_fin : PaperLib.UnitAddTorus.eBestMTermWiener (toCont d r hθ hEmb) m ≠ ⊤ := by
      obtain ⟨C_e, hCe, hbe⟩ :=
        exists_embedSpace_bound d (r := r) (s := 0) hθ zero_lt_one hEmb0
      rw [PaperLib.UnitAddTorus.eBestMTermWiener_def]
      refine ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := C_e)) ?_
      have h1 := eBestMTermWiener_toCont_eq (d := d) hθ hEmb hEmb0 m
      rw [← PaperLib.UnitAddTorus.eBestMTermWiener_def]
      rw [h1, eBestMTermWienerTo_def]
      exact iSup_le fun f ↦ iInf_le_of_le ⟨0, by simp⟩ (by
        rw [map_zero, sub_zero]
        exact ENNReal.ofReal_le_ofReal ((hbe f.1).trans (mul_le_of_le_one_right hCe.le f.2)))
    have hcube_fin :
        PaperLib.UnitAddTorus.eBestTrigCubeApproxLinfty (toCont d r hθ hEmb) (M_fn m) ≠ ⊤ := by
      rw [PaperLib.UnitAddTorus.eBestTrigCubeApproxLinfty_def]
      refine ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := B)) (iSup_le fun f ↦
        iInf_le_of_le 0 ?_)
      have h0 : (∑ k ∈ PaperLib.UnitAddTorus.cubeFinset d (M_fn m),
          (0 : (Fin d → ℤ) → ℂ) k • UnitAddTorus.mFourier k) = 0 :=
        Finset.sum_eq_zero fun _ _ ↦ by simp [zero_smul]
      rw [h0, sub_zero, ← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal ((hB f.1).trans (mul_le_of_le_one_right hB_pos.le f.2))
    have hmsu :=
      hMSU (WeightedWienerSpace.isQuasiNorm hθ)
        (toCont d r hθ hEmb) hB' h2q hm3 hM3 heBest_fin hcube_fin
    have hm_best_ge : m₁_best ≤ m :=
      le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hm
    have hterm1 : (m : ℝ) ^ (-1 / 2 : ℝ) *
        (PaperLib.UnitAddTorus.eBestMTermWiener (toCont d r hθ hEmb) m).toReal ≤
        C₁ * ((m : ℝ) ^ (-α_num) * (Real.log m) ^ (((d - 1 : ℕ) : ℝ) * r)) := by
      have hb := hm₁_best m hm_best_ge
      calc (m : ℝ) ^ (-1 / 2 : ℝ) *
            (PaperLib.UnitAddTorus.eBestMTermWiener (toCont d r hθ hEmb) m).toReal
          ≤ (m : ℝ) ^ (-1 / 2 : ℝ) *
              (C₁ * ((m : ℝ) ^ (1 - PaperLib.NormedSpace.invExponent θ - r) *
                (Real.log m) ^ (((d - 1 : ℕ) : ℝ) * r))) := by gcongr
        _ = C₁ *
              (((m : ℝ) ^ (-1 / 2 : ℝ) * (m : ℝ) ^ (1 - PaperLib.NormedSpace.invExponent θ - r)) *
                (Real.log m) ^ (((d - 1 : ℕ) : ℝ) * r)) := by ring
        _ = C₁ * ((m : ℝ) ^ (-α_num) * (Real.log m) ^ (((d - 1 : ℕ) : ℝ) * r)) := by
            rw [← Real.rpow_add hm_pos,
              show -1 / 2 + (1 - PaperLib.NormedSpace.invExponent θ - r) = -α_num by
                dsimp [α_num]; ring]
    have hterm2 :
        (PaperLib.UnitAddTorus.eBestTrigCubeApproxLinfty (toCont d r hθ hEmb) (M_fn m)).toReal ≤
          C₂ * ((m : ℝ) ^ (-α_num) * (Real.log m) ^ (((d - 1 : ℕ) : ℝ) * r)) := by
      have hc := hM₀_cube (M_fn m) hM_cube
      have hc' :
          (PaperLib.UnitAddTorus.eBestTrigCubeApproxLinfty (toCont d r hθ hEmb) (M_fn m)).toReal ≤
            C₂ * (M_fn m : ℝ) ^ (-α_den) := by
        dsimp [α_den]; split_ifs with hθ1 <;> simpa [hθ1] using hc
      have hm_pow_le : (m : ℝ) ^ κ ≤ (M_fn m : ℝ) := Nat.le_ceil _
      have hM_rpow : (M_fn m : ℝ) ^ (-α_den) ≤ (m : ℝ) ^ (-α_num) := by
        have h1 := Real.rpow_le_rpow_of_nonpos (by positivity) hm_pow_le
          (neg_nonpos.mpr hα_den_pos.le)
        refine h1.trans_eq ?_
        rw [← Real.rpow_mul hm_pos.le]
        congr 1; dsimp [κ]; field_simp [hα_den_pos.ne']
      have hlog_pow1 : 1 ≤ (Real.log m) ^ (((d - 1 : ℕ) : ℝ) * r) :=
        Real.one_le_rpow hlog_ge1 (by positivity)
      calc (PaperLib.UnitAddTorus.eBestTrigCubeApproxLinfty (toCont d r hθ hEmb) (M_fn m)).toReal
          ≤ C₂ * (M_fn m : ℝ) ^ (-α_den) := hc'
        _ ≤ C₂ * (m : ℝ) ^ (-α_num) := mul_le_mul_of_nonneg_left hM_rpow hC₂.le
        _ ≤ C₂ * ((m : ℝ) ^ (-α_num) * (Real.log m) ^ (((d - 1 : ℕ) : ℝ) * r)) :=
            mul_le_mul_of_nonneg_left (le_mul_of_one_le_right (by positivity) hlog_pow1) hC₂.le
    refine ⟨hn_le, hmsu.trans ?_⟩
    calc C * (m : ℝ) ^ (1 / 2 - p) *
          ((m : ℝ) ^ (-1 / 2 : ℝ) *
              (PaperLib.UnitAddTorus.eBestMTermWiener (toCont d r hθ hEmb) m).toReal +
            (PaperLib.UnitAddTorus.eBestTrigCubeApproxLinfty (toCont d r hθ hEmb) (M_fn m)).toReal)
        ≤ C * (m : ℝ) ^ (1 / 2 - p) *
            (C₁ * ((m : ℝ) ^ (-α_num) * (Real.log m) ^ (((d - 1 : ℕ) : ℝ) * r)) +
              C₂ * ((m : ℝ) ^ (-α_num) * (Real.log m) ^ (((d - 1 : ℕ) : ℝ) * r))) := by
          gcongr
      _ = (C * (C₁ + C₂)) *
            (((m : ℝ) ^ (1 / 2 - p) * (m : ℝ) ^ (-α_num)) *
              (Real.log m) ^ (((d - 1 : ℕ) : ℝ) * r)) := by ring
      _ = (C * (C₁ + C₂)) *
            ((m : ℝ) ^ (-β) * (Real.log m) ^ (((d - 1 : ℕ) : ℝ) * r)) := by
          rw [← Real.rpow_add hm_pos,
            show 1 / 2 - p + -α_num = -β by dsimp [β, α_num]; ring]
  set k₀ : ℕ := max 3 (Nat.ceil ((64 * A * ((m₁ : ℝ) + 1)) ^ 4))
  set C_tot : ℝ := C * (C₁ + C₂) * (2 * A) ^ β
  refine (asympLe_iff _ _).mpr ⟨C_tot, by positivity, k₀, fun k hk ↦ ?_⟩
  have hk3 : 3 ≤ k := le_trans (le_max_left _ _) hk
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hk_ge1 : (1 : ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
  have hlogk_ge1 : 1 ≤ Real.log k := log_ge_one_of_three_le hk3
  have hlogk_pos : 0 < Real.log k := by linarith
  have hk_ceil : (64 * A * ((m₁ : ℝ) + 1)) ^ 4 ≤ (k : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast le_trans (le_max_right _ _) hk)
  have hk_qtr : 64 * A * ((m₁ : ℝ) + 1) ≤ (k : ℝ) ^ (1 / 4 : ℝ) := by
    have hrp := Real.rpow_le_rpow (by positivity) hk_ceil (by positivity : (0 : ℝ) ≤ 1 / 4)
    refine le_trans ?_ hrp
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    norm_num
  have hlogk_cubed : (Real.log k) ^ 3 ≤ 64 * (k : ℝ) ^ (3 / 4 : ℝ) := by
    have h1 := pow_le_pow_left₀ (by linarith) (log_le_four_rpow_quarter hk_ge1) 3
    refine h1.trans_eq ?_
    rw [mul_pow, ← Real.rpow_natCast ((k : ℝ) ^ (1 / 4 : ℝ)), ← Real.rpow_mul hk_pos.le]
    norm_num
  have hm_real_ge : (m₁ : ℝ) + 1 ≤ (k : ℝ) / (A * (Real.log k) ^ 3) := by
    rw [le_div_iff₀ (by positivity)]
    calc ((m₁ : ℝ) + 1) * (A * (Real.log k) ^ 3)
        = (A * ((m₁ : ℝ) + 1)) * (Real.log k) ^ 3 := by ring
      _ ≤ (A * ((m₁ : ℝ) + 1)) * (64 * (k : ℝ) ^ (3 / 4 : ℝ)) := by gcongr
      _ = (64 * A * ((m₁ : ℝ) + 1)) * (k : ℝ) ^ (3 / 4 : ℝ) := by ring
      _ ≤ (k : ℝ) ^ (1 / 4 : ℝ) * (k : ℝ) ^ (3 / 4 : ℝ) := by gcongr
      _ = (k : ℝ) := by rw [← Real.rpow_add hk_pos]; norm_num
  let m : ℕ := Nat.floor ((k : ℝ) / (A * (Real.log k) ^ 3))
  have hm1_lt : m₁ + 1 ≤ m := Nat.le_floor (by exact_mod_cast hm_real_ge)
  have hm_ge : m₁ ≤ m := by omega
  have hm_ge1 : 1 ≤ m := by omega
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm_ge1
  have hm_le_real : (m : ℝ) ≤ (k : ℝ) / (A * (Real.log k) ^ 3) :=
    Nat.floor_le (by positivity)
  have hm_le_k : m ≤ k := by
    have hden : 1 ≤ A * (Real.log k) ^ 3 := by
      have : 1 ≤ (Real.log k) ^ 3 := one_le_pow₀ hlogk_ge1
      nlinarith
    have h1 : (k : ℝ) / (A * (Real.log k) ^ 3) ≤ k := div_le_self hk_pos.le hden
    exact_mod_cast hm_le_real.trans h1
  have hm_low : (k : ℝ) / (2 * A * (Real.log k) ^ 3) ≤ (m : ℝ) := by
    have hlt : (k : ℝ) / (A * (Real.log k) ^ 3) < (m : ℝ) + 1 := Nat.lt_floor_add_one _
    have hm_r1 : (1 : ℝ) ≤ m := by exact_mod_cast hm_ge1
    have h2m : (k : ℝ) / (A * (Real.log k) ^ 3) ≤ 2 * (m : ℝ) := by linarith
    calc (k : ℝ) / (2 * A * (Real.log k) ^ 3)
        = ((k : ℝ) / (A * (Real.log k) ^ 3)) / 2 := by rw [div_div]; congr 1; ring
      _ ≤ (2 * (m : ℝ)) / 2 := div_le_div_of_nonneg_right h2m zero_le_two
      _ = (m : ℝ) := by ring
  obtain ⟨hn_le, hsamp_n⟩ := hm_step m hm_ge
  set n : ℕ := C₀ * Nat.ceil ((m : ℝ) * d * (Real.log m) ^ 2 * Real.log (M_fn m))
  have hlogm_le : Real.log m ≤ Real.log k :=
    Real.log_le_log hm_pos (by exact_mod_cast hm_le_k)
  have hlogm_nn : 0 ≤ Real.log m := Real.log_nonneg (by exact_mod_cast hm_ge1)
  have hn_le_k : n ≤ k := by
    have hn_r : (n : ℝ) ≤ k := by
      calc (n : ℝ)
          ≤ A * (m : ℝ) * (Real.log m) ^ 3 := hn_le
        _ ≤ A * ((k : ℝ) / (A * (Real.log k) ^ 3)) * (Real.log k) ^ 3 := by gcongr
        _ = (k : ℝ) := by field_simp [hA_pos.ne', hlogk_pos.ne']
    exact_mod_cast hn_r
  have hsamp_k : PaperLib.UnitAddTorus.samplingWidthLp (toCont d r hθ hEmb) q k ≤
      PaperLib.UnitAddTorus.samplingWidthLp (toCont d r hθ hEmb) q n :=
    samplingWidthLp_antitone (toCont d r hθ hEmb) hB' q hn_le_k
  have hm_pow_le : (m : ℝ) ^ (-β) ≤
      (2 * A) ^ β * ((k : ℝ) ^ (-β) * (Real.log k) ^ (3 * β)) := by
    have h1 := Real.rpow_le_rpow_of_nonpos (by positivity) hm_low (neg_nonpos.mpr hβ_pos.le)
    refine h1.trans_eq ?_
    have hsplit : (k : ℝ) / (2 * A * (Real.log k) ^ 3) =
        (2 * A)⁻¹ * ((k : ℝ) * ((Real.log k) ^ 3)⁻¹) := by
      field_simp [hA_pos.ne', hlogk_pos.ne']
    rw [hsplit, Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow hk_pos.le (by positivity), Real.inv_rpow (by positivity),
      Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity), neg_neg,
      ← Real.rpow_neg (by positivity), neg_neg, ← Real.rpow_natCast (Real.log k) 3,
      ← Real.rpow_mul hlogk_pos.le]
    push_cast; ring
  have hlog_pow_le : (Real.log m) ^ (((d - 1 : ℕ) : ℝ) * r) ≤
      (Real.log k) ^ (((d - 1 : ℕ) : ℝ) * r) :=
    Real.rpow_le_rpow hlogm_nn hlogm_le (by positivity)
  calc PaperLib.UnitAddTorus.samplingWidthLp (toCont d r hθ hEmb) q k
      ≤ PaperLib.UnitAddTorus.samplingWidthLp (toCont d r hθ hEmb) q n := hsamp_k
    _ ≤ (C * (C₁ + C₂)) *
          ((m : ℝ) ^ (-β) * (Real.log m) ^ (((d - 1 : ℕ) : ℝ) * r)) := hsamp_n
    _ ≤ (C * (C₁ + C₂)) * (((2 * A) ^ β * ((k : ℝ) ^ (-β) * (Real.log k) ^ (3 * β))) *
          (Real.log k) ^ (((d - 1 : ℕ) : ℝ) * r)) := by gcongr
    _ = C_tot * ((k : ℝ) ^ (-β) *
          ((Real.log k) ^ (((d - 1 : ℕ) : ℝ) * r) * (Real.log k) ^ (3 * β))) := by
        dsimp [C_tot]; ring
    _ = C_tot * ((k : ℝ) ^ (-β) *
          (Real.log k) ^ (((d - 1 : ℕ) : ℝ) * r + 3 * β)) := by
        rw [← Real.rpow_add hlogk_pos]

/-! ### 3. Main Sampling Theorems (`thm:samp_main`, `cor:samp_L_infty`, and $q \le 2$) -/

/-- **Theorem `thm:samp_main`**: for `2 ≤ q < ∞`, `0 < θ ≤ 2`, and
`r > 1/2 - 1/q + (1 - 1/θ)_+`,
`m^{-(r - 1 + 1/q + 1/θ)} (log m)^{(d-1)(r - 1/2 + 1/q)} ≲ ϱ_m(A^r_θ)_{L_q} ≲
m^{-(r - 1 + 1/q + 1/θ)} (log m)^{(d-1) r + 3 (r - 1 + 1/q + 1/θ)}`. -/
theorem samplingWidthLp_wiener_gt_two {d : ℕ} (hd : 1 ≤ d) {r : ℝ}
    {θ q : ℝ≥0∞} (hθ : 0 < θ) (hθ2 : θ ≤ 2) (h2q : 2 ≤ q) (hqtop : q ≠ ⊤)
    (hr : 1 / 2 - 1 / q.toReal + max 0 (1 - PaperLib.NormedSpace.invExponent θ) < r) :
    have : Fact (1 ≤ q) := ⟨le_trans one_le_two h2q⟩
    let hEmb : HasWeightedEmbedding θ 1 r :=
      hasWeightedEmbedding_one_of_posPart_lt (by
        have h2_le_qR : 2 ≤ q.toReal := by simpa using ENNReal.toReal_mono hqtop h2q
        have h12 : 0 ≤ 1 / 2 - 1 / q.toReal := by
          have : 1 / q.toReal ≤ 1 / 2 := one_div_le_one_div_of_le two_pos h2_le_qR
          linarith
        simpa [posPart_def, max_comm] using lt_of_le_of_lt (le_add_of_nonneg_left h12) hr)
    AsympLe
      (fun m ↦ (m : ℝ) ^ (-(r - 1 + 1 / q.toReal + PaperLib.NormedSpace.invExponent θ)) *
        (Real.log m) ^ (((d - 1 : ℕ) : ℝ) * (r - 1 / 2 + 1 / q.toReal)))
      (fun m ↦ PaperLib.UnitAddTorus.samplingWidthLp (toCont d r hθ hEmb) q m) ∧
    AsympLe
      (fun m ↦ PaperLib.UnitAddTorus.samplingWidthLp (toCont d r hθ hEmb) q m)
      (fun m ↦ (m : ℝ) ^ (-(r - 1 + 1 / q.toReal + PaperLib.NormedSpace.invExponent θ)) *
        (Real.log m) ^ (((d - 1 : ℕ) : ℝ) * r +
          3 * (r - 1 + 1 / q.toReal + PaperLib.NormedSpace.invExponent θ))) := by
  intro _ hEmb
  have h2_le_qR : 2 ≤ q.toReal := by simpa using ENNReal.toReal_mono hqtop h2q
  have h12 : 0 ≤ 1 / 2 - 1 / q.toReal := by
    have : 1 / q.toReal ≤ 1 / 2 := one_div_le_one_div_of_le two_pos h2_le_qR
    linarith
  have hr_max : max 0 (1 - PaperLib.NormedSpace.invExponent θ) < r := by linarith
  have hlo_eq : AsympEq
      (fun m ↦ (PaperLib.NormedSpace.quasiGelfandNumber (toLp d r hθ hEmb (q := q)) m).toReal)
      (fun m ↦ (m : ℝ) ^ (-(r - 1 + 1 / q.toReal + PaperLib.NormedSpace.invExponent θ)) *
        (Real.log m) ^ (((d - 1 : ℕ) : ℝ) * (r - 1 / 2 + 1 / q.toReal))) :=
    quasiGelfandNumber_wiener_lq_gt_two hd hθ hθ2 h2q hqtop hr
  have hlo_gel := ((asympEq_iff _ _).mp hlo_eq).2
  have hlo : AsympLe
      (fun m ↦ (m : ℝ) ^ (-(r - 1 + 1 / q.toReal + PaperLib.NormedSpace.invExponent θ)) *
        (Real.log m) ^ (((d - 1 : ℕ) : ℝ) * (r - 1 / 2 + 1 / q.toReal)))
      (fun m ↦ PaperLib.UnitAddTorus.samplingWidthLp (toCont d r hθ hEmb) q m) :=
    hlo_gel.trans (AsympLe.of_forall_le fun m ↦
      quasiGelfandNumber_wiener_le_samplingWidthLp hθ hEmb m)
  have hup : AsympLe
      (fun m ↦ PaperLib.UnitAddTorus.samplingWidthLp (toCont d r hθ hEmb) q m)
      (fun m ↦ (m : ℝ) ^ (-(r - 1 + PaperLib.NormedSpace.invExponent q +
        PaperLib.NormedSpace.invExponent θ)) *
        (Real.log m) ^ (((d - 1 : ℕ) : ℝ) * r +
          3 * (r - 1 + PaperLib.NormedSpace.invExponent q + PaperLib.NormedSpace.invExponent θ))) :=
    samplingWidthLp_wiener_ge_two_upper hd hθ h2q hr_max
  rw [PaperLib.NormedSpace.invExponent_of_ne_top hqtop] at hup
  exact ⟨hlo, hup⟩

/-- **Corollary `cor:samp_L_infty`**: for `0 < θ ≤ 2` and `r > (1 - 1/θ)_+`,
`m^{-(r - 1 + 1/θ)} (log m)^{(d-1) r} ≲ ϱ_m(A^r_θ)_{L_∞} ≲
m^{-(r - 1 + 1/θ)} (log m)^{(d-1) r + 3 (r - 1 + 1/θ)}`. -/
theorem samplingWidthLp_wiener_linfty {d : ℕ} (hd : 1 ≤ d) {r : ℝ}
    {θ : ℝ≥0∞} (hθ : 0 < θ) (hθ2 : θ ≤ 2)
    (hr : max 0 (1 - PaperLib.NormedSpace.invExponent θ) < r) :
    let hEmb : HasWeightedEmbedding θ 1 r :=
      hasWeightedEmbedding_one_of_posPart_lt (by simpa [posPart_def, max_comm] using hr)
    AsympLe
      (fun m ↦ (m : ℝ) ^ (-(r - 1 + PaperLib.NormedSpace.invExponent θ)) *
        (Real.log m) ^ (((d - 1 : ℕ) : ℝ) * r))
      (fun m ↦ PaperLib.UnitAddTorus.samplingWidthLp (toCont d r hθ hEmb) ⊤ m) ∧
    AsympLe
      (fun m ↦ PaperLib.UnitAddTorus.samplingWidthLp (toCont d r hθ hEmb) ⊤ m)
      (fun m ↦ (m : ℝ) ^ (-(r - 1 + PaperLib.NormedSpace.invExponent θ)) *
        (Real.log m) ^ (((d - 1 : ℕ) : ℝ) * r +
          3 * (r - 1 + PaperLib.NormedSpace.invExponent θ))) := by
  intro hEmb
  have hlo_eq : AsympEq
      (fun m ↦ (PaperLib.NormedSpace.quasiGelfandNumber (toCont d r hθ hEmb) m).toReal)
      (fun m ↦ (m : ℝ) ^ (-(r - 1 + PaperLib.NormedSpace.invExponent θ)) *
        (Real.log m) ^ (((d - 1 : ℕ) : ℝ) * r)) :=
    quasiGelfandNumber_wiener_linfty hd hθ hθ2 hr
  have hlo_gel := ((asympEq_iff _ _).mp hlo_eq).2
  have hlo : AsympLe
      (fun m ↦ (m : ℝ) ^ (-(r - 1 + PaperLib.NormedSpace.invExponent θ)) *
        (Real.log m) ^ (((d - 1 : ℕ) : ℝ) * r))
      (fun m ↦ PaperLib.UnitAddTorus.samplingWidthLp (toCont d r hθ hEmb) ⊤ m) :=
    hlo_gel.trans (AsympLe.of_forall_le fun m ↦
      quasiGelfandNumber_toCont_le_samplingWidthLp_top hθ hEmb m)
  have hup : AsympLe
      (fun m ↦ PaperLib.UnitAddTorus.samplingWidthLp (toCont d r hθ hEmb) ⊤ m)
      (fun m ↦
        (m : ℝ) ^ (-(r - 1 + PaperLib.NormedSpace.invExponent ⊤ +
          PaperLib.NormedSpace.invExponent θ)) *
          (Real.log m) ^ (((d - 1 : ℕ) : ℝ) * r +
            3 * (r - 1 + PaperLib.NormedSpace.invExponent ⊤ +
              PaperLib.NormedSpace.invExponent θ))) :=
    samplingWidthLp_wiener_ge_two_upper hd (q := ⊤) hθ le_top hr
  simp only [PaperLib.NormedSpace.invExponent_top, add_zero] at hup
  exact ⟨hlo, hup⟩

/-- **Final Corollary (`q ≤ 2`)**: for `1 ≤ q ≤ 2`, `1 ≤ θ ≤ 2`, and `r > 1 - 1/θ`,
`m^{-(r - 1/2 + 1/θ)} (log m)^{(d-1) r} ≲ ϱ_m(A^r_θ)_{L_q} ≲
m^{-(r - 1/2 + 1/θ)} (log m)^{(d-1) r + 3 (r - 1/2 + 1/θ)}`. -/
theorem samplingWidthLp_wiener_le_two {d : ℕ} (hd : 1 ≤ d) {r : ℝ}
    {θ q : ℝ≥0∞} (h1θ : 1 ≤ θ) (hθ2 : θ ≤ 2) (h1q : 1 ≤ q) (hq2 : q ≤ 2)
    (hr : 1 - PaperLib.NormedSpace.invExponent θ < r) :
    have : Fact (1 ≤ q) := ⟨h1q⟩
    let hEmb : HasWeightedEmbedding θ 1 r :=
      hasWeightedEmbedding_one_of_posPart_lt (by
        have h1_nn : 0 ≤ 1 - PaperLib.NormedSpace.invExponent θ := by
          have hle : PaperLib.NormedSpace.invExponent θ ≤ 1 := by
            by_cases hθtop : θ = ⊤
            · rw [hθtop, PaperLib.NormedSpace.invExponent_top]; norm_num
            · rw [PaperLib.NormedSpace.invExponent_of_ne_top hθtop]
              exact div_le_one_of_le₀
                (by simpa using ENNReal.toReal_mono hθtop h1θ) (by positivity)
          linarith
        simpa [posPart_def, max_eq_left h1_nn] using hr)
    AsympLe
      (fun m ↦ (m : ℝ) ^ (-(r - 1 / 2 + PaperLib.NormedSpace.invExponent θ)) *
        (Real.log m) ^ (((d - 1 : ℕ) : ℝ) * r))
      (fun m ↦ PaperLib.UnitAddTorus.samplingWidthLp
        (toCont d r (lt_of_lt_of_le zero_lt_one h1θ) hEmb) q m) ∧
    AsympLe
      (fun m ↦ PaperLib.UnitAddTorus.samplingWidthLp
        (toCont d r (lt_of_lt_of_le zero_lt_one h1θ) hEmb) q m)
      (fun m ↦ (m : ℝ) ^ (-(r - 1 / 2 + PaperLib.NormedSpace.invExponent θ)) *
        (Real.log m) ^ (((d - 1 : ℕ) : ℝ) * r +
          3 * (r - 1 / 2 + PaperLib.NormedSpace.invExponent θ))) := by
  intro _ hEmb
  have hθ : 0 < θ := lt_of_lt_of_le zero_lt_one h1θ
  obtain ⟨B, hB_pos, hB⟩ := exists_toCont_bound d r hθ hEmb
  have hB' : ∃ B' : ℝ,
      ∀ f : WeightedWienerSpace d r θ, ‖f‖ ≤ 1 → ‖toCont d r hθ hEmb f‖ ≤ B' :=
    ⟨B, fun f hf ↦ (hB f).trans (mul_le_of_le_one_right hB_pos.le hf)⟩
  have hlo_eq : AsympEq
      (fun m ↦ (PaperLib.NormedSpace.quasiGelfandNumber (toLp d r hθ hEmb (q := q)) m).toReal)
      (fun m ↦ (m : ℝ) ^ (-(r - 1 / 2 + PaperLib.NormedSpace.invExponent θ)) *
        (Real.log m) ^ (((d - 1 : ℕ) : ℝ) * r)) :=
    quasiGelfandNumber_wiener_lq_le_two hd h1θ hθ2 h1q hq2 hr
  have hlo_gel := ((asympEq_iff _ _).mp hlo_eq).2
  have hlo : AsympLe
      (fun m ↦ (m : ℝ) ^ (-(r - 1 / 2 + PaperLib.NormedSpace.invExponent θ)) *
        (Real.log m) ^ (((d - 1 : ℕ) : ℝ) * r))
      (fun m ↦ PaperLib.UnitAddTorus.samplingWidthLp (toCont d r hθ hEmb) q m) :=
    hlo_gel.trans (AsympLe.of_forall_le fun m ↦
      quasiGelfandNumber_wiener_le_samplingWidthLp hθ hEmb m)
  have h1_nn : 0 ≤ 1 - PaperLib.NormedSpace.invExponent θ := by
    have hle : PaperLib.NormedSpace.invExponent θ ≤ 1 := by
      by_cases hθtop : θ = ⊤
      · rw [hθtop, PaperLib.NormedSpace.invExponent_top]; norm_num
      · rw [PaperLib.NormedSpace.invExponent_of_ne_top hθtop]
        exact div_le_one_of_le₀
          (by simpa using ENNReal.toReal_mono hθtop h1θ) (by positivity)
    linarith
  have hr2 :
      1 / 2 - 1 / (2 : ℝ≥0∞).toReal + max 0 (1 - PaperLib.NormedSpace.invExponent θ) < r := by
    rw [ENNReal.toReal_ofNat, max_eq_right h1_nn]
    linarith
  have h2_gt : AsympLe
      (fun m ↦
        (m : ℝ) ^ (-(r - 1 + 1 / (2 : ℝ≥0∞).toReal + PaperLib.NormedSpace.invExponent θ)) *
          (Real.log m) ^ (((d - 1 : ℕ) : ℝ) * (r - 1 / 2 + 1 / (2 : ℝ≥0∞).toReal)))
      (fun m ↦ PaperLib.UnitAddTorus.samplingWidthLp (toCont d r hθ hEmb) 2 m) ∧
    AsympLe
      (fun m ↦ PaperLib.UnitAddTorus.samplingWidthLp (toCont d r hθ hEmb) 2 m)
      (fun m ↦
        (m : ℝ) ^ (-(r - 1 + 1 / (2 : ℝ≥0∞).toReal + PaperLib.NormedSpace.invExponent θ)) *
          (Real.log m) ^ (((d - 1 : ℕ) : ℝ) * r +
            3 * (r - 1 + 1 / (2 : ℝ≥0∞).toReal + PaperLib.NormedSpace.invExponent θ))) :=
    samplingWidthLp_wiener_gt_two hd hθ hθ2 (q := 2) le_rfl (by norm_num) hr2
  have h2_up := h2_gt.2
  rw [ENNReal.toReal_ofNat] at h2_up
  have h_sub : AsympLe
      (fun m ↦ PaperLib.UnitAddTorus.samplingWidthLp (toCont d r hθ hEmb) q m)
      (fun m ↦ PaperLib.UnitAddTorus.samplingWidthLp (toCont d r hθ hEmb) 2 m) :=
    AsympLe.of_forall_le fun m ↦
      samplingWidthLp_le_of_exponent_le (toCont d r hθ hEmb) hB' hq2 m
  have hup := h_sub.trans h2_up
  have h_eq1 : -(r - 1 + 1 / 2 + PaperLib.NormedSpace.invExponent θ) =
      -(r - 1 / 2 + PaperLib.NormedSpace.invExponent θ) := by ring
  have h_eq2 : ((d - 1 : ℕ) : ℝ) * r + 3 * (r - 1 + 1 / 2 + PaperLib.NormedSpace.invExponent θ) =
      ((d - 1 : ℕ) : ℝ) * r + 3 * (r - 1 / 2 + PaperLib.NormedSpace.invExponent θ) := by ring
  rw [h_eq1, h_eq2] at hup
  exact ⟨hlo, hup⟩

end

end Papers.arxiv_2611_12558
