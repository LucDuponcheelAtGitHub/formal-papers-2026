module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jun Zhou, Jiamin He, "Well-posedness and
   Stability of Thermoelastic Suspension Bridges with Cattaneo Heat Conduction: The Role of
   Viscoelastic Memory", arXiv:2606.12786, https://arxiv.org/abs/2606.12786. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_12786.MemorylessCoreEstimates
public import Papers.arxiv_2606_12786.MemorylessOp

import Papers.arxiv_2606_12786.MemorylessSpectrum

/-!
# Imaginary-Axis Resolvent Estimates for $\mathcal{A}_1$

This module establishes the imaginary-axis resolvent a priori estimates for the memoryless
thermoelastic suspension bridge operator $\mathcal{A}_1$ (`arXiv:2606.12786`, Section 2.2,
`Lemma 2.9` through `Lemma 2.14`), instantiating the shared core
component-equation estimates from `MemorylessCoreEstimates` (which are also re-exported via
`public import` for the viscoelastic operator $\mathcal{A}_2$ in Section 3.2):

1. **Dissipation bounds**: `memoryless_estimate_v`, `memoryless_estimate_q`.
2. **Cable slope estimate**: `memoryless_estimate_ux_1` (valid for all `lam : ℝ`),
   `memoryless_estimate_ux_2`.
3. **Temperature estimate**: `memoryless_estimate_theta_1`,
   `memoryless_estimate_theta_2` (valid for all `lam : ℝ`).
4. **Shear strain estimate (`Lemma 2.12`, repaired)**: `memoryless_estimate_varphix_1`
   (with `|lam|⁻¹` for `lam ≠ 0`), `memoryless_estimate_varphix_eps_UF`,
   `memoryless_estimate_varphix_2`.
5. **Relative displacement estimate**:
   `memoryless_estimate_varphi_sub_u_1`, `memoryless_estimate_varphi_sub_u_2`.
6. **Deck velocity estimate**: `memoryless_estimate_Phi_1`,
   `memoryless_estimate_Phi_2`.
7. **Simultaneous five-component bound**: `memoryless_five_resolvent_estimates`.

## Source correspondence

* `Suspension-Bridge-Cattaneo-Heat3.tex` (`arXiv:2606.12786v2`):
  - `Lemma 2.9` (L504–521): `memoryless_estimate_v`, `memoryless_estimate_q`.
  - `Lemma 2.10` (L522–563): `memoryless_estimate_ux_1`, `memoryless_estimate_ux_2`.
  - `Lemma 2.11` (L564–628): `memoryless_estimate_theta_1`, `memoryless_estimate_theta_2`.
  - `Lemma 2.12` (L629–685): `memoryless_estimate_varphix_1` (repaired),
    `memoryless_estimate_varphix_eps_UF`, `memoryless_estimate_varphix_2`.
  - `Lemma 2.13` (L686–718): `memoryless_estimate_varphi_sub_u_1`,
    `memoryless_estimate_varphi_sub_u_2`.
  - `Lemma 2.14` (L719–741): `memoryless_estimate_Phi_1`, `memoryless_estimate_Phi_2`.

## Formalization notes

* `eq. (69)` in `Lemma 2.12` (L631) writes `1 / λ`
  instead of `1 / |λ|`, which becomes negative for `λ < 0` (counterexample at `λ = -1` in
  `ErrataCounterexamples.lean`). `memoryless_estimate_varphix_1` states and proves the sharp
  repaired inequality with `|lam|⁻¹` for all `lam ≠ 0`.
-/

public section

noncomputable section

open TauCeti
open scoped ComplexInnerProductSpace InnerProductSpace

namespace Papers.arxiv_2606_12786

open scoped H1ZeroGrad H1ZeroMeanGrad MemorylessPhaseSpace

/-! ### Component-Norm Envelope on `MemorylessPhaseSpace` -/

section ComponentEnvelope

/-- Uniform component-norm envelope `compBound p ≥ 1` dominating every component norm of
`X : MemorylessPhaseSpace p` by `compBound p * ‖X‖`. -/
private def compBound (p : BridgeParameters) : ℝ :=
  max 1 <| max (Real.sqrt p.ρ)⁻¹ <| max (Real.sqrt p.α)⁻¹ <|
    max (p.L * (Real.sqrt p.α)⁻¹) <| max (Real.sqrt p.ρ₁)⁻¹ <|
    max (Real.sqrt p.ρ₂)⁻¹ <| max (Real.sqrt p.b)⁻¹ <|
    max (p.L * (Real.sqrt p.b)⁻¹) <| max (Real.sqrt p.β)⁻¹ <|
    max (Real.sqrt p.κ)⁻¹ <| max (Real.sqrt (2 / p.κ + 2 * p.L ^ 2 / p.b)) <|
    max (p.L * Real.sqrt (2 / p.κ + 2 * p.L ^ 2 / p.b)) <|
    max (Real.sqrt p.ρ₃)⁻¹ (Real.sqrt p.τ)⁻¹

private lemma compBound_pos (p : BridgeParameters) : 0 < compBound p :=
  lt_of_lt_of_le zero_lt_one (le_max_left _ _)

private lemma le_compBound_mul {p : BridgeParameters} {c x : ℝ} {X : MemorylessPhaseSpace p}
    (hx : x ≤ c * ‖X‖) (hc : c ≤ compBound p) : x ≤ compBound p * ‖X‖ :=
  hx.trans (mul_le_mul_of_nonneg_right hc (norm_nonneg X))

private lemma norm_v_le_comp {p : BridgeParameters} (X : MemorylessPhaseSpace p) :
    ‖(X.v : L2Interval p.L)‖ ≤ compBound p * ‖X‖ :=
  le_compBound_mul (MemorylessPhaseSpace.norm_v_le X)
    (by simp only [compBound, le_max_iff, le_refl, true_or, or_true])

private lemma norm_u_val_le_comp {p : BridgeParameters} (X : MemorylessPhaseSpace p) :
    ‖X.u.val‖ ≤ compBound p * ‖X‖ :=
  le_compBound_mul (MemorylessPhaseSpace.norm_u_val_le X)
    (by simp only [compBound, le_max_iff, le_refl, true_or, or_true])

private lemma norm_Φ_le_comp {p : BridgeParameters} (X : MemorylessPhaseSpace p) :
    ‖(X.Φ : L2Interval p.L)‖ ≤ compBound p * ‖X‖ :=
  le_compBound_mul (MemorylessPhaseSpace.norm_Φ_le X)
    (by simp only [compBound, le_max_iff, le_refl, true_or, or_true])

private lemma norm_Ψ_le_comp {p : BridgeParameters} (X : MemorylessPhaseSpace p) :
    ‖X.Ψ‖ ≤ compBound p * ‖X‖ :=
  le_compBound_mul (MemorylessPhaseSpace.norm_Ψ_le X)
    (by simp only [compBound, le_max_iff, le_refl, true_or, or_true])

private lemma norm_ψ_val_le_comp {p : BridgeParameters} (X : MemorylessPhaseSpace p) :
    ‖X.ψ.val‖ ≤ compBound p * ‖X‖ :=
  le_compBound_mul (MemorylessPhaseSpace.norm_ψ_val_le X)
    (by simp only [compBound, le_max_iff, le_refl, true_or, or_true])

private lemma norm_φ_sub_u_le_comp {p : BridgeParameters} (X : MemorylessPhaseSpace p) :
    ‖X.φ.val - X.u.val‖ ≤ compBound p * ‖X‖ :=
  le_compBound_mul (MemorylessPhaseSpace.norm_φ_sub_u_le X)
    (by simp only [compBound, le_max_iff, le_refl, true_or, or_true])

private lemma norm_φ_deriv_add_ψ_le_comp {p : BridgeParameters} (X : MemorylessPhaseSpace p) :
    ‖X.φ.deriv + X.ψ.val‖ ≤ compBound p * ‖X‖ :=
  le_compBound_mul (MemorylessPhaseSpace.norm_φ_deriv_add_ψ_le X)
    (by simp only [compBound, le_max_iff, le_refl, true_or, or_true])

private lemma norm_φ_deriv_le_comp {p : BridgeParameters} (X : MemorylessPhaseSpace p) :
    ‖X.φ.deriv‖ ≤ compBound p * ‖X‖ :=
  le_compBound_mul (MemorylessPhaseSpace.norm_φ_deriv_le X)
    (by simp only [compBound, le_max_iff, le_refl, true_or, or_true])

private lemma norm_φ_val_le_comp {p : BridgeParameters} (X : MemorylessPhaseSpace p) :
    ‖X.φ.val‖ ≤ compBound p * ‖X‖ :=
  le_compBound_mul (MemorylessPhaseSpace.norm_φ_val_le X)
    (by simp only [compBound, le_max_iff, le_refl, true_or, or_true])

private lemma norm_θ_le_comp {p : BridgeParameters} (X : MemorylessPhaseSpace p) :
    ‖X.θ‖ ≤ compBound p * ‖X‖ :=
  le_compBound_mul (MemorylessPhaseSpace.norm_θ_le X)
    (by simp only [compBound, le_max_iff, le_refl, true_or, or_true])

private lemma norm_q_le_comp {p : BridgeParameters} (X : MemorylessPhaseSpace p) :
    ‖X.q‖ ≤ compBound p * ‖X‖ :=
  le_compBound_mul (MemorylessPhaseSpace.norm_q_le X)
    (by simp only [compBound, le_max_iff, le_refl, or_true])

end ComponentEnvelope

/-! ### Imaginary-Axis Resolvent Estimates for $\mathcal{A}_1$ -/

section MemorylessResolventEstimates

private lemma memoryless_dissipation_bound (p : BridgeParameters) (lam : ℝ)
    (U : (memorylessOp p).domain) (F : MemorylessPhaseSpace p)
    (hres : ((lam : ℂ) * Complex.I) • (U : MemorylessPhaseSpace p) - memorylessOp p U = F) :
    p.γ * ‖((U : MemorylessPhaseSpace p).v : L2Interval p.L)‖ ^ 2 +
      p.σ * ‖(U : MemorylessPhaseSpace p).q‖ ^ 2 ≤
      ‖(U : MemorylessPhaseSpace p)‖ * ‖F‖ := by
  let Uv : MemorylessPhaseSpace p := (U : MemorylessPhaseSpace p)
  have hre : (⟪F, Uv⟫_ℂ).re =
      p.γ * ‖(Uv.v : L2Interval p.L)‖ ^ 2 + p.σ * ‖Uv.q‖ ^ 2 := by
    rw [← hres, inner_sub_left, inner_smul_left, inner_self_eq_norm_sq_to_K (𝕜 := ℂ),
      RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow, Complex.sub_re,
      re_inner_memorylessOp p U]
    simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im,
      mul_zero, zero_mul, sub_zero, neg_zero]
    ring
  calc p.γ * ‖(Uv.v : L2Interval p.L)‖ ^ 2 + p.σ * ‖Uv.q‖ ^ 2
      = (⟪F, Uv⟫_ℂ).re := hre.symm
    _ ≤ ‖⟪F, Uv⟫_ℂ‖ := Complex.re_le_norm _
    _ ≤ ‖F‖ * ‖Uv‖ := norm_inner_le_norm F Uv
    _ = ‖Uv‖ * ‖F‖ := mul_comm _ _

private lemma memoryless_v_diss_bound (p : BridgeParameters) (lam : ℝ)
    (U : (memorylessOp p).domain) (F : MemorylessPhaseSpace p)
    (hres : ((lam : ℂ) * Complex.I) • (U : MemorylessPhaseSpace p) - memorylessOp p U = F) :
    p.γ * ‖(domVH1 U).val‖ ^ 2 ≤ ‖(U : MemorylessPhaseSpace p)‖ * ‖F‖ := by
  have hd := memoryless_dissipation_bound p lam U F hres
  rw [domVH1_val]
  linarith only [hd, mul_nonneg p.hσ.le (sq_nonneg ‖(U : MemorylessPhaseSpace p).q‖)]

private lemma memoryless_q_diss_bound (p : BridgeParameters) (lam : ℝ)
    (U : (memorylessOp p).domain) (F : MemorylessPhaseSpace p)
    (hres : ((lam : ℂ) * Complex.I) • (U : MemorylessPhaseSpace p) - memorylessOp p U = F) :
    p.σ * ‖W12Complex.value (domQW12 U)‖ ^ 2 ≤ ‖(U : MemorylessPhaseSpace p)‖ * ‖F‖ := by
  have hd := memoryless_dissipation_bound p lam U F hres
  rw [domQW12_value]
  linarith only [hd,
    mul_nonneg p.hγ.le (sq_nonneg ‖((U : MemorylessPhaseSpace p).v : L2Interval p.L)‖)]

/-- Cable-velocity dissipation estimate (`Lemma 2.9`, `eq. (55)`):
`‖v‖² ≤ γ⁻¹ ‖U‖_{H₁} ‖F‖_{H₁}` for every `lam : ℝ`. -/
theorem memoryless_estimate_v (p : BridgeParameters) (lam : ℝ)
    (U : (memorylessOp p).domain) (F : MemorylessPhaseSpace p)
    (hres : ((lam : ℂ) * Complex.I) • (U : MemorylessPhaseSpace p) - memorylessOp p U = F) :
    ‖((U : MemorylessPhaseSpace p).v : L2Interval p.L)‖ ^ 2 ≤
      p.γ⁻¹ * (‖(U : MemorylessPhaseSpace p)‖ * ‖F‖) := by
  have h1 := memoryless_v_diss_bound p lam U F hres
  rw [domVH1_val] at h1
  have h2 := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr p.hγ.le)
  rwa [← mul_assoc, inv_mul_cancel₀ p.hγ.ne', one_mul] at h2

/-- Heat-flux dissipation estimate (`Lemma 2.9`, `eq. (56)`):
`‖q‖² ≤ σ⁻¹ ‖U‖_{H₁} ‖F‖_{H₁}` for every `lam : ℝ`. -/
theorem memoryless_estimate_q (p : BridgeParameters) (lam : ℝ)
    (U : (memorylessOp p).domain) (F : MemorylessPhaseSpace p)
    (hres : ((lam : ℂ) * Complex.I) • (U : MemorylessPhaseSpace p) - memorylessOp p U = F) :
    ‖(U : MemorylessPhaseSpace p).q‖ ^ 2 ≤
      p.σ⁻¹ * (‖(U : MemorylessPhaseSpace p)‖ * ‖F‖) := by
  have h1 := memoryless_q_diss_bound p lam U F hres
  rw [domQW12_value] at h1
  have h2 := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr p.hσ.le)
  rwa [← mul_assoc, inv_mul_cancel₀ p.hσ.ne', one_mul] at h2

/-- First cable-slope estimate (`Lemma 2.10`, `eq. (57)`):
`‖u_x‖² ≤ C (‖U‖_{H₁} ‖F‖_{H₁} + ‖v‖ ‖φ‖)` for every `lam : ℝ`. -/
theorem memoryless_estimate_ux_1 (p : BridgeParameters) :
    ∃ C > 0,
      ∀ (lam : ℝ) (U : (memorylessOp p).domain) (F : MemorylessPhaseSpace p),
        ((lam : ℂ) * Complex.I) • (U : MemorylessPhaseSpace p) - memorylessOp p U = F →
        ‖(U : MemorylessPhaseSpace p).u.deriv‖ ^ 2 ≤
          C * (‖(U : MemorylessPhaseSpace p)‖ * ‖F‖ +
            ‖((U : MemorylessPhaseSpace p).v : L2Interval p.L)‖ *
              ‖(U : MemorylessPhaseSpace p).φ.val‖) := by
  obtain ⟨C₁, hC₁, hux⟩ := shared_estimate_ux_1 p (compBound_pos p)
  have hcont : Continuous
      (fun ω : ℝ ↦ ‖(memorylessOp p).resolvent ((ω : ℂ) * Complex.I)‖) :=
    continuous_norm.comp <| continuous_iff_continuousAt.mpr fun ω ↦
      ContinuousAt.comp (f := fun t : ℝ ↦ (t : ℂ) * Complex.I)
        (LinearPMap.analyticOnNhd_resolvent (memorylessOp p) _
          (imag_mem_resolventSet_memorylessOp p ω)).continuousAt
        (Complex.continuous_ofReal.mul continuous_const).continuousAt
  obtain ⟨K₀, hK₀⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Set.Icc (-1 : ℝ) 1) hcont.continuousOn
  have hK₀_nn : 0 ≤ K₀ := by
    have h0 := hK₀ 0 ⟨by norm_num, by norm_num⟩
    rw [Real.norm_of_nonneg (norm_nonneg _)] at h0
    exact (norm_nonneg _).trans h0
  refine ⟨max C₁ (p.α⁻¹ * K₀), lt_of_lt_of_le hC₁ (le_max_left _ _), fun lam U F hres ↦ ?_⟩
  by_cases hlam : 1 ≤ |lam|
  · rcases (resolvent_imag_eq_iff p lam U F).mp hres with ⟨h1, h2, -, -, -, -, -, -⟩
    rw [← domVH1_val U] at h2
    have hle := hux lam hlam ‖(U : MemorylessPhaseSpace p)‖ ‖F‖
      (norm_nonneg _) (norm_nonneg _)
      (U : MemorylessPhaseSpace p).u (U : MemorylessPhaseSpace p).φ (domVH1 U) (domUxH1 U)
      F.u (F.v : L2Interval p.L) (domUxH1_val U) h1 h2
      (by rw [domVH1_val]; exact norm_v_le_comp _) (norm_u_val_le_comp _) (norm_φ_val_le_comp _)
      (norm_u_val_le_comp F) (norm_v_le_comp F) (memoryless_v_diss_bound p lam U F hres)
    rw [← domVH1_val U]
    exact hle.trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (add_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))
        (mul_nonneg (norm_nonneg _) (norm_nonneg _))))
  · have hmem : lam ∈ Set.Icc (-1 : ℝ) 1 := abs_le.mp (not_le.mp hlam).le
    have hR : ‖(memorylessOp p).resolvent ((lam : ℂ) * Complex.I)‖ ≤ K₀ := by
      have h1 := hK₀ lam hmem
      rwa [Real.norm_of_nonneg (norm_nonneg _)] at h1
    have hUeq : (U : MemorylessPhaseSpace p) =
        (memorylessOp p).resolvent ((lam : ℂ) * Complex.I) F := by
      rw [← hres]
      exact (LinearPMap.resolvent_smul_sub_apply (imag_mem_resolventSet_memorylessOp p lam) U).symm
    have hU_bd : ‖(U : MemorylessPhaseSpace p)‖ ≤ K₀ * ‖F‖ := by
      rw [hUeq]
      exact ((memorylessOp p).resolvent ((lam : ℂ) * Complex.I)).le_opNorm F |>.trans
        (mul_le_mul_of_nonneg_right hR (norm_nonneg _))
    have hα_sq : ‖(U : MemorylessPhaseSpace p).u.deriv‖ ^ 2 ≤
        p.α⁻¹ * ‖(U : MemorylessPhaseSpace p)‖ ^ 2 := by
      have h1 := MemorylessPhaseSpace.norm_u_deriv_sq_le (U : MemorylessPhaseSpace p)
      have h2 := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr p.hα.le)
      rwa [← mul_assoc, inv_mul_cancel₀ p.hα.ne', one_mul] at h2
    have hbd : ‖(U : MemorylessPhaseSpace p).u.deriv‖ ^ 2 ≤
        (p.α⁻¹ * K₀) * (‖(U : MemorylessPhaseSpace p)‖ * ‖F‖) := by
      calc ‖(U : MemorylessPhaseSpace p).u.deriv‖ ^ 2
          ≤ p.α⁻¹ * ‖(U : MemorylessPhaseSpace p)‖ ^ 2 := hα_sq
        _ = p.α⁻¹ * (‖(U : MemorylessPhaseSpace p)‖ * ‖(U : MemorylessPhaseSpace p)‖) := by ring
        _ ≤ p.α⁻¹ * (‖(U : MemorylessPhaseSpace p)‖ * (K₀ * ‖F‖)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hU_bd (norm_nonneg _)) (inv_nonneg.mpr p.hα.le)
        _ = (p.α⁻¹ * K₀) * (‖(U : MemorylessPhaseSpace p)‖ * ‖F‖) := by ring
    have hnonneg : 0 ≤ ‖((U : MemorylessPhaseSpace p).v : L2Interval p.L)‖ *
        ‖(U : MemorylessPhaseSpace p).φ.val‖ :=
      mul_nonneg (norm_nonneg _) (norm_nonneg _)
    calc ‖(U : MemorylessPhaseSpace p).u.deriv‖ ^ 2
        ≤ (p.α⁻¹ * K₀) * (‖(U : MemorylessPhaseSpace p)‖ * ‖F‖) := hbd
      _ ≤ (p.α⁻¹ * K₀) * (‖(U : MemorylessPhaseSpace p)‖ * ‖F‖ +
            ‖((U : MemorylessPhaseSpace p).v : L2Interval p.L)‖ *
              ‖(U : MemorylessPhaseSpace p).φ.val‖) :=
          mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hnonneg)
            (mul_nonneg (inv_nonneg.mpr p.hα.le) hK₀_nn)
      _ ≤ max C₁ (p.α⁻¹ * K₀) * (‖(U : MemorylessPhaseSpace p)‖ * ‖F‖ +
            ‖((U : MemorylessPhaseSpace p).v : L2Interval p.L)‖ *
              ‖(U : MemorylessPhaseSpace p).φ.val‖) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _)
            (add_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)) hnonneg)

/-- First temperature estimate (`Lemma 2.11`, `eq. (62)`):
`‖θ‖² ≤ C (‖U‖_{H₁} ‖F‖_{H₁} + ‖q‖ ‖Ψ‖ + ‖q‖ ‖Φ‖)` for every `lam : ℝ`. -/
theorem memoryless_estimate_theta_1 (p : BridgeParameters) :
    ∃ C > 0,
      ∀ (lam : ℝ) (U : (memorylessOp p).domain) (F : MemorylessPhaseSpace p),
        ((lam : ℂ) * Complex.I) • (U : MemorylessPhaseSpace p) - memorylessOp p U = F →
        ‖(U : MemorylessPhaseSpace p).θ‖ ^ 2 ≤
          C * (‖(U : MemorylessPhaseSpace p)‖ * ‖F‖ +
            ‖(U : MemorylessPhaseSpace p).q‖ * ‖(U : MemorylessPhaseSpace p).Ψ‖ +
            ‖(U : MemorylessPhaseSpace p).q‖ *
              ‖((U : MemorylessPhaseSpace p).Φ : L2Interval p.L)‖) := by
  obtain ⟨C, hC, hθ⟩ := shared_estimate_theta_1 p (compBound_pos p)
  refine ⟨C, hC, fun lam U F hres ↦ ?_⟩
  rcases (resolvent_imag_eq_iff p lam U F).mp hres with ⟨-, -, -, -, -, -, h7, h8⟩
  rw [← domθH1_val U, ← domΨH1_val U] at h7
  rw [← domQW12_value U] at h8
  rw [← domθH1_val U, ← domQW12_value U, ← domΨH1_val U, ← domΦH1_val U]
  exact hθ lam ‖(U : MemorylessPhaseSpace p)‖ ‖F‖ (norm_nonneg _) (norm_nonneg _)
    (domΦH1 U) (domθH1 U) (domΨH1 U) (domQW12 U) F.θ F.q h7 h8
    (by rw [domθH1_val]; exact norm_θ_le_comp _) (by rw [domQW12_value]; exact norm_q_le_comp _)
    (norm_θ_le_comp F) (norm_q_le_comp F) (memoryless_q_diss_bound p lam U F hres)

/-- Second temperature estimate (`Lemma 2.11`, `eq. (63)`):
for every `ε > 0` there exists `C > 0` (independent of `lam, U, F`) such that
`‖θ‖² ≤ ε ‖U‖_{H₁}² + C ‖F‖_{H₁}²` for every `lam : ℝ`. -/
theorem memoryless_estimate_theta_2 (p : BridgeParameters) {ε : ℝ} (hε : 0 < ε) :
    ∃ C > 0,
      ∀ (lam : ℝ) (U : (memorylessOp p).domain) (F : MemorylessPhaseSpace p),
        ((lam : ℂ) * Complex.I) • (U : MemorylessPhaseSpace p) - memorylessOp p U = F →
        ‖(U : MemorylessPhaseSpace p).θ‖ ^ 2 ≤
          ε * ‖(U : MemorylessPhaseSpace p)‖ ^ 2 + C * ‖F‖ ^ 2 := by
  obtain ⟨C, hC, hθ⟩ := shared_estimate_theta_2 p (compBound_pos p) hε
  refine ⟨C, hC, fun lam U F hres ↦ ?_⟩
  rcases (resolvent_imag_eq_iff p lam U F).mp hres with ⟨-, -, -, -, -, -, h7, h8⟩
  rw [← domθH1_val U, ← domΨH1_val U] at h7
  rw [← domQW12_value U] at h8
  rw [← domθH1_val U]
  exact hθ lam ‖(U : MemorylessPhaseSpace p)‖ ‖F‖ (norm_nonneg _) (norm_nonneg _)
    (domΦH1 U) (domθH1 U) (domΨH1 U) (domQW12 U) F.θ F.q h7 h8
    (by rw [domθH1_val]; exact norm_θ_le_comp _) (by rw [domQW12_value]; exact norm_q_le_comp _)
    (by rw [domΨH1_val]; exact norm_Ψ_le_comp _) (by rw [domΦH1_val]; exact norm_Φ_le_comp _)
    (norm_θ_le_comp F) (norm_q_le_comp F) (memoryless_q_diss_bound p lam U F hres)

/-- First shear-strain estimate (`Lemma 2.12`, repaired `eq. (69)`
with `|lam|⁻¹`): valid for every `lam ≠ 0`. -/
theorem memoryless_estimate_varphix_1 (p : BridgeParameters) :
    ∃ C > 0,
      ∀ (lam : ℝ), lam ≠ 0 →
      ∀ (U : (memorylessOp p).domain) (F : MemorylessPhaseSpace p),
        ((lam : ℂ) * Complex.I) • (U : MemorylessPhaseSpace p) - memorylessOp p U = F →
        ‖(U : MemorylessPhaseSpace p).φ.deriv + (U : MemorylessPhaseSpace p).ψ.val‖ ^ 2 ≤
          C * (‖(U : MemorylessPhaseSpace p)‖ * ‖F‖ +
            |lam|⁻¹ * (‖(U : MemorylessPhaseSpace p)‖ * ‖F‖) +
            ‖(U : MemorylessPhaseSpace p).q‖ * ‖(U : MemorylessPhaseSpace p).Ψ‖ +
            ‖(U : MemorylessPhaseSpace p).q‖ *
              ‖((U : MemorylessPhaseSpace p).Φ : L2Interval p.L)‖ +
            |lam|⁻¹ * (‖(U : MemorylessPhaseSpace p).q‖ *
              ‖(U : MemorylessPhaseSpace p).φ.val - (U : MemorylessPhaseSpace p).u.val‖)) := by
  obtain ⟨C, hC, hφψ⟩ := shared_estimate_varphix_1 p (compBound_pos p)
  refine ⟨C, hC, fun lam hlam U F hres ↦ ?_⟩
  rcases (resolvent_imag_eq_iff p lam U F).mp hres with ⟨-, -, h3, h4, h5, -, h7, h8⟩
  rw [← domΦH1_val U] at h4
  rw [← domθH1_val U, ← domΨH1_val U] at h7
  rw [← domQW12_value U] at h8
  rw [← domQW12_value U, ← domΨH1_val U, ← domΦH1_val U]
  exact hφψ lam hlam ‖(U : MemorylessPhaseSpace p)‖ ‖F‖ (norm_nonneg _) (norm_nonneg _)
    (U : MemorylessPhaseSpace p).u (U : MemorylessPhaseSpace p).φ (domΦH1 U)
    (U : MemorylessPhaseSpace p).ψ (domφxH1 U) (domθH1 U) (domΨH1 U) (domQW12 U)
    F.φ F.ψ (F.Φ : L2Interval p.L) F.θ F.q (domφxH1_val U) h3 h4 h5 h7 h8
    (norm_φ_deriv_add_ψ_le_comp _) (by rw [domθH1_val]; exact norm_θ_le_comp _)
    (by rw [domQW12_value]; exact norm_q_le_comp _) (norm_φ_deriv_le_comp F) (norm_Φ_le_comp F)
    (norm_ψ_val_le_comp F) (norm_θ_le_comp F) (norm_q_le_comp F)
    (memoryless_q_diss_bound p lam U F hres)

/-- High-frequency shear-strain estimate with explicit `δ`-weighted `‖U‖ ‖F‖` remainder:
there exists `C > 0` such that for every `1 ≤ |lam|` and `δ > 0`,
`‖φ_x + ψ‖² ≤ δ ‖U‖_{H₁}² + C (1 + δ⁻¹) ‖U‖_{H₁} ‖F‖_{H₁}`. -/
theorem memoryless_estimate_varphix_eps_UF (p : BridgeParameters) :
    ∃ C > 0,
      ∀ (lam : ℝ), 1 ≤ |lam| →
      ∀ (δ : ℝ), 0 < δ →
      ∀ (U : (memorylessOp p).domain) (F : MemorylessPhaseSpace p),
        ((lam : ℂ) * Complex.I) • (U : MemorylessPhaseSpace p) - memorylessOp p U = F →
        ‖(U : MemorylessPhaseSpace p).φ.deriv + (U : MemorylessPhaseSpace p).ψ.val‖ ^ 2 ≤
          δ * ‖(U : MemorylessPhaseSpace p)‖ ^ 2 +
            C * (1 + δ⁻¹) * (‖(U : MemorylessPhaseSpace p)‖ * ‖F‖) := by
  obtain ⟨C, hC, hφψ⟩ := shared_estimate_varphix_eps_UF p (compBound_pos p)
  refine ⟨C, hC, fun lam hlam δ hδ U F hres ↦ ?_⟩
  rcases (resolvent_imag_eq_iff p lam U F).mp hres with ⟨-, -, h3, h4, h5, -, h7, h8⟩
  rw [← domΦH1_val U] at h4
  rw [← domθH1_val U, ← domΨH1_val U] at h7
  rw [← domQW12_value U] at h8
  exact hφψ lam hlam δ hδ ‖(U : MemorylessPhaseSpace p)‖ ‖F‖ (norm_nonneg _) (norm_nonneg _)
    (U : MemorylessPhaseSpace p).u (U : MemorylessPhaseSpace p).φ (domΦH1 U)
    (U : MemorylessPhaseSpace p).ψ (domφxH1 U) (domθH1 U) (domΨH1 U) (domQW12 U)
    F.φ F.ψ (F.Φ : L2Interval p.L) F.θ F.q (domφxH1_val U) h3 h4 h5 h7 h8
    (norm_φ_deriv_add_ψ_le_comp _) (by rw [domθH1_val]; exact norm_θ_le_comp _)
    (by rw [domQW12_value]; exact norm_q_le_comp _) (by rw [domΨH1_val]; exact norm_Ψ_le_comp _)
    (by rw [domΦH1_val]; exact norm_Φ_le_comp _) (norm_φ_sub_u_le_comp _)
    (norm_φ_deriv_le_comp F) (norm_Φ_le_comp F) (norm_ψ_val_le_comp F)
    (norm_θ_le_comp F) (norm_q_le_comp F) (memoryless_q_diss_bound p lam U F hres)

/-- First relative-displacement estimate (`Lemma 2.13`,
`eq. (76)`): valid for every `lam : ℝ`. -/
theorem memoryless_estimate_varphi_sub_u_1 (p : BridgeParameters) :
    ∃ C > 0,
      ∀ (lam : ℝ) (U : (memorylessOp p).domain) (F : MemorylessPhaseSpace p),
        ((lam : ℂ) * Complex.I) • (U : MemorylessPhaseSpace p) - memorylessOp p U = F →
        ‖(U : MemorylessPhaseSpace p).φ.val - (U : MemorylessPhaseSpace p).u.val‖ ^ 2 ≤
          C * (‖(U : MemorylessPhaseSpace p)‖ * ‖F‖ +
            ‖((U : MemorylessPhaseSpace p).v : L2Interval p.L)‖ *
              ‖((U : MemorylessPhaseSpace p).Φ : L2Interval p.L)‖ +
            ‖((U : MemorylessPhaseSpace p).v : L2Interval p.L)‖ *
              ‖(U : MemorylessPhaseSpace p).φ.val‖ +
            ‖(U : MemorylessPhaseSpace p).u.deriv‖ * ‖(U : MemorylessPhaseSpace p).φ.deriv‖) := by
  obtain ⟨C, hC, hφu⟩ := shared_estimate_varphi_sub_u_1 p (compBound_pos p)
  refine ⟨C, hC, fun lam U F hres ↦ ?_⟩
  rcases (resolvent_imag_eq_iff p lam U F).mp hres with ⟨h1, h2, h3, -, -, -, -, -⟩
  rw [← domVH1_val U] at h2
  rw [← domVH1_val U, ← domΦH1_val U]
  exact hφu lam ‖(U : MemorylessPhaseSpace p)‖ ‖F‖ (norm_nonneg _) (norm_nonneg _)
    (U : MemorylessPhaseSpace p).u (U : MemorylessPhaseSpace p).φ (domVH1 U) (domΦH1 U)
    (domUxH1 U) F.u F.φ (F.v : L2Interval p.L) (domUxH1_val U) h1 h2 h3
    (by rw [domVH1_val]; exact norm_v_le_comp _) (norm_φ_sub_u_le_comp _)
    (norm_u_val_le_comp F) (norm_v_le_comp F) (norm_φ_val_le_comp F)
    (memoryless_v_diss_bound p lam U F hres)

/-- First deck-velocity estimate (`Lemma 2.14`, `eq. (79)`):
valid for every `lam : ℝ`. -/
theorem memoryless_estimate_Phi_1 (p : BridgeParameters) :
    ∃ C > 0,
      ∀ (lam : ℝ) (U : (memorylessOp p).domain) (F : MemorylessPhaseSpace p),
        ((lam : ℂ) * Complex.I) • (U : MemorylessPhaseSpace p) - memorylessOp p U = F →
        ‖((U : MemorylessPhaseSpace p).Φ : L2Interval p.L)‖ ^ 2 ≤
          C * (‖(U : MemorylessPhaseSpace p)‖ * ‖F‖ +
            ‖(U : MemorylessPhaseSpace p).φ.deriv + (U : MemorylessPhaseSpace p).ψ.val‖ *
              ‖(U : MemorylessPhaseSpace p).φ.deriv‖ +
            ‖(U : MemorylessPhaseSpace p).φ.val - (U : MemorylessPhaseSpace p).u.val‖ *
              ‖(U : MemorylessPhaseSpace p).φ.val‖ +
            ‖(U : MemorylessPhaseSpace p).θ‖ * ‖(U : MemorylessPhaseSpace p).φ.deriv‖) := by
  obtain ⟨C, hC, hΦ⟩ := shared_estimate_Phi_1 p (compBound_pos p)
  refine ⟨C, hC, fun lam U F hres ↦ ?_⟩
  rcases (resolvent_imag_eq_iff p lam U F).mp hres with ⟨-, -, h3, h4, -, -, -, -⟩
  rw [← domΦH1_val U] at h4 ⊢
  rw [← domθH1_val U]
  exact hΦ lam ‖(U : MemorylessPhaseSpace p)‖ ‖F‖ (norm_nonneg _) (norm_nonneg _)
    (U : MemorylessPhaseSpace p).u (U : MemorylessPhaseSpace p).φ (domΦH1 U)
    (U : MemorylessPhaseSpace p).ψ (domφxH1 U) (domθH1 U) F.φ (F.Φ : L2Interval p.L)
    (domφxH1_val U) h3 h4 (by rw [domΦH1_val]; exact norm_Φ_le_comp _) (norm_φ_val_le_comp _)
    (norm_φ_val_le_comp F) (norm_Φ_le_comp F)

/-- Simultaneous five-component high-frequency resolvent estimates for $\mathcal{A}_1$:
for every `ε > 0` there exists `C > 0` (independent of `lam, U, F`) bounding `‖u_x‖²`, `‖θ‖²`,
`‖φ_x + ψ‖²`, `‖φ - u‖²`, and `‖Φ‖²` by `ε ‖U‖_{H₁}² + C ‖F‖_{H₁}²` for all `1 ≤ |lam|`. -/
theorem memoryless_five_resolvent_estimates (p : BridgeParameters) {ε : ℝ} (hε : 0 < ε) :
    ∃ C > 0,
      ∀ (lam : ℝ), 1 ≤ |lam| →
      ∀ (U : (memorylessOp p).domain) (F : MemorylessPhaseSpace p),
        ((lam : ℂ) * Complex.I) • (U : MemorylessPhaseSpace p) - memorylessOp p U = F →
        ‖(U : MemorylessPhaseSpace p).u.deriv‖ ^ 2 ≤
            ε * ‖(U : MemorylessPhaseSpace p)‖ ^ 2 + C * ‖F‖ ^ 2 ∧
        ‖(U : MemorylessPhaseSpace p).θ‖ ^ 2 ≤
            ε * ‖(U : MemorylessPhaseSpace p)‖ ^ 2 + C * ‖F‖ ^ 2 ∧
        ‖(U : MemorylessPhaseSpace p).φ.deriv + (U : MemorylessPhaseSpace p).ψ.val‖ ^ 2 ≤
            ε * ‖(U : MemorylessPhaseSpace p)‖ ^ 2 + C * ‖F‖ ^ 2 ∧
        ‖(U : MemorylessPhaseSpace p).φ.val - (U : MemorylessPhaseSpace p).u.val‖ ^ 2 ≤
            ε * ‖(U : MemorylessPhaseSpace p)‖ ^ 2 + C * ‖F‖ ^ 2 ∧
        ‖((U : MemorylessPhaseSpace p).Φ : L2Interval p.L)‖ ^ 2 ≤
            ε * ‖(U : MemorylessPhaseSpace p)‖ ^ 2 + C * ‖F‖ ^ 2 := by
  obtain ⟨C, hC, h5⟩ := shared_five_resolvent_estimates p (compBound_pos p) hε
  refine ⟨C, hC, fun lam hlam U F hres ↦ ?_⟩
  rcases (resolvent_imag_eq_iff p lam U F).mp hres with ⟨h1, h2, h3, h4, h5eq, -, h7, h8⟩
  rw [← domVH1_val U] at h2
  rw [← domΦH1_val U] at h4
  rw [← domθH1_val U, ← domΨH1_val U] at h7
  rw [← domQW12_value U] at h8
  rw [← domθH1_val U, ← domΦH1_val U]
  exact h5 lam hlam ‖(U : MemorylessPhaseSpace p)‖ ‖F‖ (norm_nonneg _) (norm_nonneg _)
    (U : MemorylessPhaseSpace p).u (U : MemorylessPhaseSpace p).φ (domVH1 U) (domΦH1 U)
    (U : MemorylessPhaseSpace p).ψ (domUxH1 U) (domφxH1 U) (domθH1 U) (domΨH1 U) (domQW12 U)
    F.u F.φ F.ψ (F.v : L2Interval p.L) (F.Φ : L2Interval p.L) F.θ F.q
    (domUxH1_val U) (domφxH1_val U) h1 h2 h3 h4 h5eq h7 h8
    (by rw [domVH1_val]; exact norm_v_le_comp _) (norm_u_val_le_comp _)
    (by rw [domΦH1_val]; exact norm_Φ_le_comp _) (by rw [domΨH1_val]; exact norm_Ψ_le_comp _)
    (norm_φ_sub_u_le_comp _) (norm_φ_deriv_add_ψ_le_comp _) (norm_φ_deriv_le_comp _)
    (norm_φ_val_le_comp _) (by rw [domθH1_val]; exact norm_θ_le_comp _)
    (by rw [domQW12_value]; exact norm_q_le_comp _)
    (norm_u_val_le_comp F) (norm_v_le_comp F) (norm_φ_val_le_comp F) (norm_φ_deriv_le_comp F)
    (norm_Φ_le_comp F) (norm_ψ_val_le_comp F) (norm_θ_le_comp F) (norm_q_le_comp F)
    (memoryless_v_diss_bound p lam U F hres) (memoryless_q_diss_bound p lam U F hres)

/-- Second cable-slope estimate (`Lemma 2.10`, `eq. (58)`):
for every `ε > 0` there exists `C > 0` (independent of `lam, U, F`) such that
`‖u_x‖² ≤ ε ‖U‖_{H₁}² + C ‖F‖_{H₁}²` for `1 ≤ |lam|`. -/
theorem memoryless_estimate_ux_2 (p : BridgeParameters) {ε : ℝ} (hε : 0 < ε) :
    ∃ C > 0,
      ∀ (lam : ℝ), 1 ≤ |lam| →
      ∀ (U : (memorylessOp p).domain) (F : MemorylessPhaseSpace p),
        ((lam : ℂ) * Complex.I) • (U : MemorylessPhaseSpace p) - memorylessOp p U = F →
        ‖(U : MemorylessPhaseSpace p).u.deriv‖ ^ 2 ≤
          ε * ‖(U : MemorylessPhaseSpace p)‖ ^ 2 + C * ‖F‖ ^ 2 := by
  obtain ⟨C, hC, h5⟩ := memoryless_five_resolvent_estimates p hε
  exact ⟨C, hC, fun lam hlam U F hres ↦ (h5 lam hlam U F hres).1⟩

/-- Second shear-strain estimate (`Lemma 2.12`, `eq. (70)`):
for every `ε > 0` there exists `C > 0` (independent of `lam, U, F`) such that
`‖φ_x + ψ‖² ≤ ε ‖U‖_{H₁}² + C ‖F‖_{H₁}²` for `1 ≤ |lam|`. -/
theorem memoryless_estimate_varphix_2 (p : BridgeParameters) {ε : ℝ} (hε : 0 < ε) :
    ∃ C > 0,
      ∀ (lam : ℝ), 1 ≤ |lam| →
      ∀ (U : (memorylessOp p).domain) (F : MemorylessPhaseSpace p),
        ((lam : ℂ) * Complex.I) • (U : MemorylessPhaseSpace p) - memorylessOp p U = F →
        ‖(U : MemorylessPhaseSpace p).φ.deriv + (U : MemorylessPhaseSpace p).ψ.val‖ ^ 2 ≤
          ε * ‖(U : MemorylessPhaseSpace p)‖ ^ 2 + C * ‖F‖ ^ 2 := by
  obtain ⟨C, hC, h5⟩ := memoryless_five_resolvent_estimates p hε
  exact ⟨C, hC, fun lam hlam U F hres ↦ (h5 lam hlam U F hres).2.2.1⟩

/-- Second relative-displacement estimate (`Lemma 2.13`,
`eq. (77)`): for every `ε > 0` there exists `C > 0` (independent of `lam, U, F`)
such that `‖φ - u‖² ≤ ε ‖U‖_{H₁}² + C ‖F‖_{H₁}²` for `1 ≤ |lam|`. -/
theorem memoryless_estimate_varphi_sub_u_2 (p : BridgeParameters) {ε : ℝ} (hε : 0 < ε) :
    ∃ C > 0,
      ∀ (lam : ℝ), 1 ≤ |lam| →
      ∀ (U : (memorylessOp p).domain) (F : MemorylessPhaseSpace p),
        ((lam : ℂ) * Complex.I) • (U : MemorylessPhaseSpace p) - memorylessOp p U = F →
        ‖(U : MemorylessPhaseSpace p).φ.val - (U : MemorylessPhaseSpace p).u.val‖ ^ 2 ≤
          ε * ‖(U : MemorylessPhaseSpace p)‖ ^ 2 + C * ‖F‖ ^ 2 := by
  obtain ⟨C, hC, h5⟩ := memoryless_five_resolvent_estimates p hε
  exact ⟨C, hC, fun lam hlam U F hres ↦ (h5 lam hlam U F hres).2.2.2.1⟩

/-- Second deck-velocity estimate (`Lemma 2.14`, `eq. (80)`):
for every `ε > 0` there exists `C > 0` (independent of `lam, U, F`) such that
`‖Φ‖² ≤ ε ‖U‖_{H₁}² + C ‖F‖_{H₁}²` for `1 ≤ |lam|`. -/
theorem memoryless_estimate_Phi_2 (p : BridgeParameters) {ε : ℝ} (hε : 0 < ε) :
    ∃ C > 0,
      ∀ (lam : ℝ), 1 ≤ |lam| →
      ∀ (U : (memorylessOp p).domain) (F : MemorylessPhaseSpace p),
        ((lam : ℂ) * Complex.I) • (U : MemorylessPhaseSpace p) - memorylessOp p U = F →
        ‖((U : MemorylessPhaseSpace p).Φ : L2Interval p.L)‖ ^ 2 ≤
          ε * ‖(U : MemorylessPhaseSpace p)‖ ^ 2 + C * ‖F‖ ^ 2 := by
  obtain ⟨C, hC, h5⟩ := memoryless_five_resolvent_estimates p hε
  exact ⟨C, hC, fun lam hlam U F hres ↦ (h5 lam hlam U F hres).2.2.2.2⟩

end MemorylessResolventEstimates

end Papers.arxiv_2606_12786

end
