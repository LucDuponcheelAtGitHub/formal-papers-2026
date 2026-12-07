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

public import PaperLib.Analysis.Semigroups.BorichevTomilov
public import PaperLib.Analysis.Semigroups.GearhartPruss
public import Papers.arxiv_2606_12786.MemorylessEstimates
public import Papers.arxiv_2606_12786.MemorylessSpectrum

import TauCeti.LinearAlgebra.LinearPMap.Basic

/-!
# Polynomial Stability of the Memoryless Thermoelastic Suspension Bridge System

This module completes Section 2.2 of `arXiv:2606.12786` by establishing the Gearhart--Prüss and
Borichev--Tomilov stability criteria for contraction semigroups, the high-frequency temperature
gradient and rotation estimates (`L808–813`), and the main polynomial stability
theorem
for the memoryless ($\delta = 0$) semigroup $\{e^{t\mathcal{A}_1}\}_{t \ge 0}$:

1. **Stability criteria**:
   - `stabilityTheorem_exponential`: Gearhart--Prüss--Huang `limsup` criterion for complex-linear
     contraction semigroups with $i\mathbb{R} \subset \rho(\mathcal{A})$.
   - `stabilityTheorem_polynomial`: Borichev--Tomilov `limsup` criterion for polynomial stability
     of order $1 / l$ ($l > 0$).
2. **Temperature gradient estimate (`L808–813`)**: `memoryless_estimate_thetax`
   (`‖θ_x‖² ≤ ε ‖U‖² + C λ⁴ ‖F‖²` for `max 1 p.σ ≤ |lam|`).
3. **Rotation-angle gradient estimate**:
   - `memoryless_estimate_psix_equalSpeeds`: `‖ψ_x‖² ≤ ε ‖U‖² + C λ⁴ ‖F‖²` under equal wave
     speeds $\rho_1 / \kappa = \rho_2 / b$.
   - `memoryless_estimate_psix_unequalSpeeds`: `‖ψ_x‖² ≤ ε ‖U‖² + C λ⁸ ‖F‖²` under distinct wave
     speeds $\rho_1 / \kappa \ne \rho_2 / b$.
4. **Rotation-velocity estimate**:
   `memoryless_estimate_Psi_equalSpeeds`, `memoryless_estimate_Psi_unequalSpeeds`.
5. **Polynomial stability**:
   - High-frequency resolvent bounds `memoryless_resolvent_bound_equalSpeeds` ($O(|\lambda|^2)$)
     and `memoryless_resolvent_bound_unequalSpeeds` ($O(|\lambda|^4)$).
   - Canonical `IsPolynomiallyStableOfOrder (1 / 2)` (`polynomialStability_memoryless_equalSpeeds`)
     and `IsPolynomiallyStableOfOrder (1 / 4)` (`polynomialStability_memoryless_unequalSpeeds`),
     together with explicit $C / t^{1/2}$ and $C / t^{1/4}$ orbit decay corollaries and
     non-vacuous witnesses on `BridgeParameters.unitEqualSpeeds` and
     `BridgeParameters.unequalChi0NeChi1Zero`.

All results are proved under standard Lean axioms.

## Source correspondence

* `Suspension-Bridge-Cattaneo-Heat3.tex` (`arXiv:2606.12786v2`):
  - `Theorem 2.7` (L463–476): `stabilityTheorem_exponential`,
    `stabilityTheorem_polynomial`.
  - Temperature gradient estimate (L808–813): `memoryless_estimate_thetax`.
  - `Lemma 2.15` (L742–841): `memoryless_estimate_psix_equalSpeeds`,
    `memoryless_estimate_psix_unequalSpeeds`.
  - `Lemma 2.16` (L842–865): `memoryless_estimate_Psi_equalSpeeds`,
    `memoryless_estimate_Psi_unequalSpeeds`.
  - `Theorem 2.2` (L220–233, L866–873): `memoryless_resolvent_bound_equalSpeeds`,
    `memoryless_resolvent_bound_unequalSpeeds`, `polynomialStability_memoryless_equalSpeeds`,
    `polynomialStability_memoryless_unequalSpeeds`,
    `polynomialStability_memoryless_decay_equalSpeeds`,
    `polynomialStability_memoryless_decay_unequalSpeeds`.

## Formalization notes

`Theorem 2.2` (L221) refers in prose to "the sharp decay rate", but the
source paper proves only the upper polynomial decay bounds $t^{-1/2}$ ($\rho_1/\kappa = \rho_2/b$)
and $t^{-1/4}$ ($\rho_1/\kappa \ne \rho_2/b$) without stating or proving a matching lower-bound
optimality theorem. Accordingly, this module formalizes the proved upper polynomial stability
bounds (see `NonExponentialStability.lean` for `Theorem 2.3`).
-/

public section

noncomputable section

open Filter TauCeti
open scoped ComplexInnerProductSpace InnerProductSpace

namespace Papers.arxiv_2606_12786

open scoped H1ZeroGrad H1ZeroMeanGrad MemorylessPhaseSpace

/-! ### Private Algebraic, Inner-Product, and Sobolev Helpers -/

section Helpers

private lemma young_mul {a b δ : ℝ} (hδ : 0 < δ) :
    a * b ≤ δ * a ^ 2 + (1 / (4 * δ)) * b ^ 2 := by
  have hsq : 0 ≤ (2 * δ * a - b) ^ 2 := sq_nonneg _
  have h4 : 0 < 4 * δ := by positivity
  have hmul : 4 * δ * (a * b) ≤ 4 * δ * (δ * a ^ 2 + (1 / (4 * δ)) * b ^ 2) := by
    have h1 : 4 * δ * (δ * a ^ 2 + (1 / (4 * δ)) * b ^ 2) = 4 * δ ^ 2 * a ^ 2 + b ^ 2 := by
      field_simp [h4.ne']
    nlinarith only [hsq, h1]
  exact le_of_mul_le_mul_left hmul h4

private lemma absorb_uf {c δ NU NF : ℝ} (hδ : 0 < δ) :
    c * (NU * NF) ≤ δ * NU ^ 2 + (c ^ 2 / (4 * δ)) * NF ^ 2 := by
  have hy := young_mul (a := NU) (b := c * NF) hδ
  have h1 : NU * (c * NF) = c * (NU * NF) := by ring
  have h2 : (1 / (4 * δ)) * (c * NF) ^ 2 = (c ^ 2 / (4 * δ)) * NF ^ 2 := by
    field_simp [hδ.ne']
  linarith only [hy, h1, h2]

private lemma sq_add_le_two_mul_sq {a b : ℝ} : (a + b) ^ 2 ≤ 2 * a ^ 2 + 2 * b ^ 2 := by
  nlinarith only [sq_nonneg (a - b)]

private lemma mul_norm_le_const_mul {a b c₁ c₂ X Y : ℝ}
    (ha : a ≤ c₁ * X) (hb : b ≤ c₂ * Y) (hb0 : 0 ≤ b) (hc₁X : 0 ≤ c₁ * X) :
    a * b ≤ (c₁ * c₂) * (X * Y) := by
  have h := mul_le_mul ha hb hb0 hc₁X
  linarith only [h]

private lemma inner_self_eq_ofReal_norm_sq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (x : E) : ⟪x, x⟫_ℂ = ((‖x‖ ^ 2 : ℝ) : ℂ) := by
  rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ) x, RCLike.ofReal_eq_complex_ofReal, Complex.ofReal_pow]

private lemma re_mul_inner_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (c : ℂ) (x y : E) : (c * ⟪x, y⟫_ℂ).re ≤ ‖c‖ * (‖x‖ * ‖y‖) := by
  calc (c * ⟪x, y⟫_ℂ).re ≤ ‖c * ⟪x, y⟫_ℂ‖ := Complex.re_le_norm _
    _ = ‖c‖ * ‖⟪x, y⟫_ℂ‖ := norm_mul c _
    _ ≤ ‖c‖ * (‖x‖ * ‖y‖) := mul_le_mul_of_nonneg_left (norm_inner_le_norm x y) (norm_nonneg c)

private lemma neg_re_mul_inner_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (c : ℂ) (x y : E) : -(c * ⟪x, y⟫_ℂ).re ≤ ‖c‖ * (‖x‖ * ‖y‖) := by
  simpa only [neg_mul, Complex.neg_re, norm_neg] using re_mul_inner_le (-c) x y

private lemma real_re_mul_inner_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {r : ℝ} (hr : 0 ≤ r) (x y : E) : ((r : ℂ) * ⟪x, y⟫_ℂ).re ≤ r * (‖x‖ * ‖y‖) := by
  simpa only [Complex.norm_of_nonneg hr] using re_mul_inner_le (r : ℂ) x y

private lemma neg_real_re_mul_inner_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {r : ℝ} (hr : 0 ≤ r) (x y : E) : -((r : ℂ) * ⟪x, y⟫_ℂ).re ≤ r * (‖x‖ * ‖y‖) := by
  simpa only [Complex.norm_of_nonneg hr] using neg_re_mul_inner_le (r : ℂ) x y

private lemma abs_real_re_mul_inner_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (r : ℝ) (x y : E) : ((r : ℂ) * ⟪x, y⟫_ℂ).re ≤ |r| * (‖x‖ * ‖y‖) := by
  simpa only [Complex.norm_real, Real.norm_eq_abs] using re_mul_inner_le (r : ℂ) x y

private lemma neg_abs_real_re_mul_inner_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (r : ℝ) (x y : E) : -((r : ℂ) * ⟪x, y⟫_ℂ).re ≤ |r| * (‖x‖ * ‖y‖) := by
  simpa only [Complex.norm_real, Real.norm_eq_abs] using neg_re_mul_inner_le (r : ℂ) x y

private lemma conj_i_mul_real_inner {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (lam r : ℝ) (x y : E) :
    starRingEnd ℂ ((lam : ℂ) * Complex.I * (r : ℂ)) * ⟪x, y⟫_ℂ =
      -(r : ℂ) * ⟪x, ((lam : ℂ) * Complex.I) • y⟫_ℂ := by
  rw [inner_smul_right]; simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]; ring

private lemma h1ZeroGrad_norm_val_le_L_mul_deriv {L : ℝ} (hL : 0 < L) (ψ : H1ZeroGrad L) :
    ‖ψ.val‖ ≤ L * ‖ψ.deriv‖ := by
  have : Fact (0 < L) := ⟨hL⟩
  simpa only [H1ZeroGrad.norm_eq_norm_deriv] using H1ZeroGrad.norm_val_le ψ

private lemma ibp_zeroMean_zeroGrad {L : ℝ} (u : H1ZeroMeanGrad L) (v : H1ZeroGrad L) :
    ⟪u.deriv, v.val⟫_ℂ = -⟪u.val, v.deriv⟫_ℂ := by
  simpa only [← H1ZeroMeanGrad.deriv_def, ← H1ZeroMeanGrad.val_def, ← H1ZeroGrad.val_def,
    ← H1ZeroGrad.deriv_def] using
    W12Complex.inner_deriv_value_eq_neg_of_mem_w12ZeroSubmodule_right u.toW12.1 v.toW12.2

private lemma ibp_zeroGrad_w12 {L : ℝ} (u : H1ZeroGrad L) (v : H1Interval L) :
    ⟪u.deriv, W12Complex.value v⟫_ℂ = -⟪u.val, W12Complex.deriv v⟫_ℂ := by
  simpa only [← H1ZeroGrad.deriv_def, ← H1ZeroGrad.val_def] using
    W12Complex.inner_deriv_value_eq_neg_of_mem_w12ZeroSubmodule_left u.toW12.2 v

private lemma ibp_w12_zeroGrad {L : ℝ} (u : H1Interval L) (v : H1ZeroGrad L) :
    ⟪W12Complex.deriv u, v.val⟫_ℂ = -⟪W12Complex.value u, v.deriv⟫_ℂ := by
  simpa only [← H1ZeroGrad.val_def, ← H1ZeroGrad.deriv_def] using
    W12Complex.inner_deriv_value_eq_neg_of_mem_w12ZeroSubmodule_right u v.toW12.2

private lemma equalWaveSpeeds_iff_sub_eq_zero (p : BridgeParameters) :
    p.equalWaveSpeeds ↔ p.κ * p.ρ₂ - p.b * p.ρ₁ = 0 := by
  rw [BridgeParameters.equalWaveSpeeds_iff, div_eq_div_iff p.hκ.ne' p.hb.ne']
  constructor <;> intro h <;> linarith only [h]

private lemma one_le_sq_of_one_le_abs {lam : ℝ} (h : 1 ≤ |lam|) : 1 ≤ lam ^ 2 := by
  have h1 : (1 : ℝ) ^ 2 ≤ |lam| ^ 2 := pow_le_pow_left₀ zero_le_one h 2
  rwa [one_pow, sq_abs] at h1

private lemma one_le_pow_even_of_one_le_abs {lam : ℝ} (h : 1 ≤ |lam|) (k : ℕ) :
    1 ≤ lam ^ (2 * k) := by
  rw [pow_mul]
  exact one_le_pow₀ (one_le_sq_of_one_le_abs h)

private lemma pow_four_le_pow_eight_of_one_le_abs {lam : ℝ} (h : 1 ≤ |lam|) :
    lam ^ 4 ≤ lam ^ 8 := by
  have h4 : 1 ≤ lam ^ 4 := one_le_pow_even_of_one_le_abs h 2
  have h4_nn : 0 ≤ lam ^ 4 := zero_le_one.trans h4
  have hmul : lam ^ 4 * 1 ≤ lam ^ 4 * lam ^ 4 := mul_le_mul_of_nonneg_left h4 h4_nn
  linarith only [hmul, show lam ^ 4 * lam ^ 4 = lam ^ 8 by ring]

end Helpers

/-! ### 1. Stability Criteria -/

section StabilityCriterion

/-- **Gearhart--Prüss--Huang stability criterion for contraction semigroups**
(`Theorem 2.7`(i)): a complex-linear contraction $C_0$-semigroup on a complex
Hilbert space whose generator satisfies $i\mathbb{R} \subset \rho(\mathcal{A})$ is uniformly
exponentially stable if and only if
$\limsup_{|\lambda| \to \infty} \|(i\lambda I - \mathcal{A})^{-1}\| < \infty$. -/
theorem stabilityTheorem_exponential
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (S : TauCeti.Semigroups.ContractionSemigroup H)
    (hS : S.toStronglyContinuousSemigroup.IsComplexLinear)
    (h_imag : ∀ ω : ℝ, ((ω : ℂ) * Complex.I) ∈
      (S.toStronglyContinuousSemigroup.complexGenerator hS).resolventSet) :
    S.toStronglyContinuousSemigroup.IsUniformlyExponentiallyStable ↔
      Filter.limsup (fun ω : ℝ ↦
        (‖LinearPMap.resolvent (S.toStronglyContinuousSemigroup.complexGenerator hS)
          ((ω : ℂ) * Complex.I)‖ : EReal)) (Filter.cocompact ℝ) < ⊤ := by
  rw [S.toStronglyContinuousSemigroup.isUniformlyExponentiallyStable_iff_resolvent_limsup_imag
    hS S.hasGrowthBound]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨h_imag, h⟩⟩

/-- **Borichev--Tomilov stability criterion for contraction semigroups**
(`Theorem 2.7`(ii)): a complex-linear contraction $C_0$-semigroup on a complex
Hilbert space whose generator satisfies $i\mathbb{R} \subset \rho(\mathcal{A})$ is polynomially
stable of order $1 / l$ ($l > 0$) if and only if
$\limsup_{|\lambda| \to \infty} |\lambda|^{-l} \|(i\lambda I - \mathcal{A})^{-1}\| < \infty$. -/
theorem stabilityTheorem_polynomial
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (S : TauCeti.Semigroups.ContractionSemigroup H)
    (hS : S.toStronglyContinuousSemigroup.IsComplexLinear)
    {l : ℝ} (hl : 0 < l)
    (h_imag : ∀ ω : ℝ, ((ω : ℂ) * Complex.I) ∈
      (S.toStronglyContinuousSemigroup.complexGenerator hS).resolventSet) :
    S.toStronglyContinuousSemigroup.IsPolynomiallyStableOfOrder (1 / l) ↔
      Filter.limsup (fun ω : ℝ ↦
        ENNReal.ofReal (|ω| ^ (-l) *
          ‖LinearPMap.resolvent (S.toStronglyContinuousSemigroup.complexGenerator hS)
            ((ω : ℂ) * Complex.I)‖)) (Filter.cocompact ℝ) < ⊤ := by
  rw [S.toStronglyContinuousSemigroup.isPolynomiallyStableOfOrder_iff_limsup_poly_resolvent_imag
    hS S.hasGrowthBound (one_div_pos.mpr hl), one_div_one_div]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨h_imag, h⟩⟩

end StabilityCriterion

/-! ### 2. High-Frequency Temperature Gradient Estimate (`L808–813`) -/

section TemperatureGradientEstimate

/-- High-frequency temperature gradient estimate (`L808–813`): for every `ε > 0`
there exists `C > 0` (independent of `lam, U, F`) such that
`‖θ_x‖² ≤ ε ‖U‖_{H₁}² + C lam⁴ ‖F‖_{H₁}²` whenever `max 1 p.σ ≤ |lam|`. -/
theorem memoryless_estimate_thetax (p : BridgeParameters) {ε : ℝ} (hε : 0 < ε) :
    ∃ C > 0,
      ∀ (lam : ℝ), max 1 p.σ ≤ |lam| →
      ∀ (U : (memorylessOp p).domain) (F : MemorylessPhaseSpace p),
        ((lam : ℂ) * Complex.I) • (U : MemorylessPhaseSpace p) - memorylessOp p U = F →
        ‖(domθH1 U).deriv‖ ^ 2 ≤
          ε * ‖(U : MemorylessPhaseSpace p)‖ ^ 2 + C * lam ^ 4 * ‖F‖ ^ 2 := by
  let B : ℝ := 2 * (p.τ + 1) ^ 2 * p.σ⁻¹
  let C : ℝ := 2 * p.τ + B ^ 2 / (4 * ε)
  have hC : 0 < C := by have := p.hτ; have := p.hσ; dsimp only [C, B]; positivity
  refine ⟨C, hC, fun lam hlam U F hres ↦ ?_⟩
  have h1_le : 1 ≤ |lam| := (le_max_left 1 p.σ).trans hlam
  have hσ_le : p.σ ≤ |lam| := (le_max_right 1 p.σ).trans hlam
  have h1_le_4 : 1 ≤ lam ^ 4 := one_le_pow_even_of_one_le_abs h1_le 2
  rcases (resolvent_imag_eq_iff p lam U F).mp hres with ⟨-, -, -, -, -, -, -, heq8⟩
  have hθd : (domθH1 U).deriv =
      (p.τ : ℂ) • F.q - (((lam : ℂ) * Complex.I * (p.τ : ℂ) + (p.σ : ℂ)) •
        (U : MemorylessPhaseSpace p).q) := by
    rw [add_smul, ← heq8]; abel
  have hcoeff : ‖(lam : ℂ) * Complex.I * (p.τ : ℂ) + (p.σ : ℂ)‖ ≤ (p.τ + 1) * |lam| := by
    calc ‖(lam : ℂ) * Complex.I * (p.τ : ℂ) + (p.σ : ℂ)‖
        ≤ ‖(lam : ℂ) * Complex.I * (p.τ : ℂ)‖ + ‖(p.σ : ℂ)‖ := norm_add_le _ _
      _ = |lam| * p.τ + p.σ := by
          rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one,
            Complex.norm_of_nonneg p.hτ.le, Complex.norm_of_nonneg p.hσ.le]
      _ ≤ (p.τ + 1) * |lam| := by linarith only [hσ_le]
  have hnorm : ‖(domθH1 U).deriv‖ ≤
      p.τ * ‖F.q‖ + (p.τ + 1) * |lam| * ‖(U : MemorylessPhaseSpace p).q‖ := by
    rw [hθd]
    calc ‖(p.τ : ℂ) • F.q - (((lam : ℂ) * Complex.I * (p.τ : ℂ) + (p.σ : ℂ)) •
            (U : MemorylessPhaseSpace p).q)‖
        ≤ ‖(p.τ : ℂ) • F.q‖ +
            ‖((lam : ℂ) * Complex.I * (p.τ : ℂ) + (p.σ : ℂ)) •
              (U : MemorylessPhaseSpace p).q‖ := norm_sub_le _ _
      _ = p.τ * ‖F.q‖ + ‖(lam : ℂ) * Complex.I * (p.τ : ℂ) + (p.σ : ℂ)‖ *
            ‖(U : MemorylessPhaseSpace p).q‖ := by
          rw [norm_smul, norm_smul, Complex.norm_of_nonneg p.hτ.le]
      _ ≤ p.τ * ‖F.q‖ + (p.τ + 1) * |lam| * ‖(U : MemorylessPhaseSpace p).q‖ := by
          gcongr
  have hsq : ‖(domθH1 U).deriv‖ ^ 2 ≤
      2 * p.τ ^ 2 * ‖F.q‖ ^ 2 +
        2 * (p.τ + 1) ^ 2 * lam ^ 2 * ‖(U : MemorylessPhaseSpace p).q‖ ^ 2 := by
    have h1 := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
    have h2 := sq_add_le_two_mul_sq (a := p.τ * ‖F.q‖)
      (b := (p.τ + 1) * |lam| * ‖(U : MemorylessPhaseSpace p).q‖)
    have h3 : 2 * (p.τ * ‖F.q‖) ^ 2 +
          2 * ((p.τ + 1) * |lam| * ‖(U : MemorylessPhaseSpace p).q‖) ^ 2 =
        2 * p.τ ^ 2 * ‖F.q‖ ^ 2 +
          2 * (p.τ + 1) ^ 2 * lam ^ 2 * ‖(U : MemorylessPhaseSpace p).q‖ ^ 2 := by
      rw [mul_pow, mul_pow, mul_pow, sq_abs]; ring
    linarith only [h1, h2, h3]
  have hFq : 2 * p.τ ^ 2 * ‖F.q‖ ^ 2 ≤ 2 * p.τ * lam ^ 4 * ‖F‖ ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_left (MemorylessPhaseSpace.norm_q_sq_le F)
      (mul_nonneg zero_le_two p.hτ.le)
    have h2 : 2 * p.τ * ‖F‖ ^ 2 ≤ 2 * p.τ * lam ^ 4 * ‖F‖ ^ 2 := by
      have h := mul_le_mul_of_nonneg_left h1_le_4 (mul_nonneg zero_le_two p.hτ.le)
      have h' := mul_le_mul_of_nonneg_right h (sq_nonneg ‖F‖)
      linarith only [h']
    linarith only [h1, h2]
  have hUq : 2 * (p.τ + 1) ^ 2 * lam ^ 2 * ‖(U : MemorylessPhaseSpace p).q‖ ^ 2 ≤
      B * lam ^ 2 * (‖(U : MemorylessPhaseSpace p)‖ * ‖F‖) := by
    have hq := memoryless_estimate_q p lam U F hres
    have h1 := mul_le_mul_of_nonneg_left hq
      (by positivity : 0 ≤ 2 * (p.τ + 1) ^ 2 * lam ^ 2)
    have h2 : 2 * (p.τ + 1) ^ 2 * lam ^ 2 * (p.σ⁻¹ * (‖(U : MemorylessPhaseSpace p)‖ * ‖F‖)) =
        B * lam ^ 2 * (‖(U : MemorylessPhaseSpace p)‖ * ‖F‖) := by
      dsimp only [B]; ring
    linarith only [h1, h2]
  have hy := absorb_uf (c := B * lam ^ 2) (δ := ε)
    (NU := ‖(U : MemorylessPhaseSpace p)‖) (NF := ‖F‖) hε
  have hsimp : (B * lam ^ 2) ^ 2 / (4 * ε) * ‖F‖ ^ 2 = (B ^ 2 / (4 * ε)) * lam ^ 4 * ‖F‖ ^ 2 := by
    ring
  dsimp only [C]
  linarith only [hsq, hFq, hUq, hy, hsimp]

end TemperatureGradientEstimate

/-! ### 3. Rotation-Angle Gradient Estimate -/

section RotationAngleEstimate

/-- Exact combined inner-product identity (`L798–802`, cleared of denominators) obtained by
combining equations (3)–(6) of the imaginary-axis resolvent system and cancelling the $\psi_{xx}$
coupling terms. -/
private lemma memoryless_psix_identity (p : BridgeParameters) (lam : ℝ)
    (U : (memorylessOp p).domain) (F : MemorylessPhaseSpace p)
    (hres : ((lam : ℂ) * Complex.I) • (U : MemorylessPhaseSpace p) - memorylessOp p U = F) :
    -((lam : ℂ) * Complex.I * (p.ρ₂ : ℂ) * ((p.κ * p.ρ₂ - p.b * p.ρ₁ : ℝ) : ℂ)) *
        ⟪(U : MemorylessPhaseSpace p).φ.deriv + (U : MemorylessPhaseSpace p).ψ.val,
          (U : MemorylessPhaseSpace p).Ψ⟫_ℂ +
      ((p.b ^ 2 * p.ρ₁ : ℝ) : ℂ) * ((‖(U : MemorylessPhaseSpace p).ψ.deriv‖ ^ 2 : ℝ) : ℂ) -
      ((p.b * p.ρ₂ * p.β : ℝ) : ℂ) *
        ⟪(U : MemorylessPhaseSpace p).φ.val - (U : MemorylessPhaseSpace p).u.val,
          (U : MemorylessPhaseSpace p).ψ.deriv⟫_ℂ -
      ((p.b * p.ρ₂ * p.m : ℝ) : ℂ) *
        ⟪(domθH1 U).deriv, (U : MemorylessPhaseSpace p).ψ.deriv⟫_ℂ +
      ((p.b * p.ρ₁ * p.κ : ℝ) : ℂ) *
        ⟪(U : MemorylessPhaseSpace p).φ.deriv + (U : MemorylessPhaseSpace p).ψ.val,
          (U : MemorylessPhaseSpace p).ψ.val⟫_ℂ -
      ((p.b * p.ρ₁ * p.m : ℝ) : ℂ) *
        ⟪(U : MemorylessPhaseSpace p).θ, (U : MemorylessPhaseSpace p).ψ.val⟫_ℂ -
      ((p.κ ^ 2 * p.ρ₂ : ℝ) : ℂ) *
        ((‖(U : MemorylessPhaseSpace p).φ.deriv + (U : MemorylessPhaseSpace p).ψ.val‖ ^ 2 : ℝ) :
          ℂ) +
      ((p.κ * p.ρ₂ * p.m : ℝ) : ℂ) *
        ⟪(U : MemorylessPhaseSpace p).φ.deriv + (U : MemorylessPhaseSpace p).ψ.val,
          (U : MemorylessPhaseSpace p).θ⟫_ℂ =
    -((p.b * p.ρ₁ * p.ρ₂ : ℝ) : ℂ) *
        (⟪F.φ.deriv, (U : MemorylessPhaseSpace p).Ψ⟫_ℂ +
          ⟪F.ψ.val, (U : MemorylessPhaseSpace p).Ψ⟫_ℂ +
          ⟪((U : MemorylessPhaseSpace p).Φ : L2Interval p.L), F.ψ.deriv⟫_ℂ -
          ⟪(U : MemorylessPhaseSpace p).Ψ, F.ψ.val⟫_ℂ) -
      ((p.b * p.ρ₂ * p.ρ₁ : ℝ) : ℂ) *
        ⟪(F.Φ : L2Interval p.L), (U : MemorylessPhaseSpace p).ψ.deriv⟫_ℂ +
      ((p.b * p.ρ₁ * p.ρ₂ : ℝ) : ℂ) * ⟪F.Ψ, (U : MemorylessPhaseSpace p).ψ.val⟫_ℂ -
      ((p.κ * p.ρ₂ ^ 2 : ℝ) : ℂ) *
        ⟪(U : MemorylessPhaseSpace p).φ.deriv + (U : MemorylessPhaseSpace p).ψ.val, F.Ψ⟫_ℂ := by
  let Uv := (U : MemorylessPhaseSpace p)
  let z := Uv.φ.deriv + Uv.ψ.val
  change -((lam : ℂ) * Complex.I * (p.ρ₂ : ℂ) * ((p.κ * p.ρ₂ - p.b * p.ρ₁ : ℝ) : ℂ)) *
        ⟪z, Uv.Ψ⟫_ℂ +
      ((p.b ^ 2 * p.ρ₁ : ℝ) : ℂ) * ((‖Uv.ψ.deriv‖ ^ 2 : ℝ) : ℂ) -
      ((p.b * p.ρ₂ * p.β : ℝ) : ℂ) * ⟪Uv.φ.val - Uv.u.val, Uv.ψ.deriv⟫_ℂ -
      ((p.b * p.ρ₂ * p.m : ℝ) : ℂ) * ⟪(domθH1 U).deriv, Uv.ψ.deriv⟫_ℂ +
      ((p.b * p.ρ₁ * p.κ : ℝ) : ℂ) * ⟪z, Uv.ψ.val⟫_ℂ -
      ((p.b * p.ρ₁ * p.m : ℝ) : ℂ) * ⟪Uv.θ, Uv.ψ.val⟫_ℂ -
      ((p.κ ^ 2 * p.ρ₂ : ℝ) : ℂ) * ((‖z‖ ^ 2 : ℝ) : ℂ) +
      ((p.κ * p.ρ₂ * p.m : ℝ) : ℂ) * ⟪z, Uv.θ⟫_ℂ =
    -((p.b * p.ρ₁ * p.ρ₂ : ℝ) : ℂ) *
        (⟪F.φ.deriv, Uv.Ψ⟫_ℂ + ⟪F.ψ.val, Uv.Ψ⟫_ℂ + ⟪(Uv.Φ : L2Interval p.L), F.ψ.deriv⟫_ℂ -
          ⟪Uv.Ψ, F.ψ.val⟫_ℂ) -
      ((p.b * p.ρ₂ * p.ρ₁ : ℝ) : ℂ) * ⟪(F.Φ : L2Interval p.L), Uv.ψ.deriv⟫_ℂ +
      ((p.b * p.ρ₁ * p.ρ₂ : ℝ) : ℂ) * ⟪F.Ψ, Uv.ψ.val⟫_ℂ -
      ((p.κ * p.ρ₂ ^ 2 : ℝ) : ℂ) * ⟪z, F.Ψ⟫_ℂ
  rcases (resolvent_imag_eq_iff p lam U F).mp hres with ⟨-, -, heq3, heq4, heq5, heq6, -, -⟩
  have h3d : ((lam : ℂ) * Complex.I) • Uv.φ.deriv - (domΦH1 U).deriv = F.φ.deriv := by
    have h := congrArg H1ZeroMeanGrad.deriv heq3
    simpa only [H1ZeroMeanGrad.deriv_sub, H1ZeroMeanGrad.deriv_smul] using h
  have h5v : ((lam : ℂ) * Complex.I) • Uv.ψ.val - Uv.Ψ = F.ψ.val := by
    have h := congrArg H1ZeroGrad.val heq5
    simpa only [H1ZeroGrad.val_sub, H1ZeroGrad.val_smul, domΨH1_val] using h
  have h5d : ((lam : ℂ) * Complex.I) • Uv.ψ.deriv - (domΨH1 U).deriv = F.ψ.deriv := by
    have h := congrArg H1ZeroGrad.deriv heq5
    simpa only [H1ZeroGrad.deriv_sub, H1ZeroGrad.deriv_smul] using h
  have hΨ_val : Uv.Ψ = ((lam : ℂ) * Complex.I) • Uv.ψ.val - F.ψ.val := by rw [← h5v]; abel
  have hΨ_deriv : (domΨH1 U).deriv = ((lam : ℂ) * Complex.I) • Uv.ψ.deriv - F.ψ.deriv := by
    rw [← h5d]; abel
  have hcomb : ((lam : ℂ) * Complex.I) • z - (domΦH1 U).deriv - Uv.Ψ = F.φ.deriv + F.ψ.val := by
    dsimp only [z]; rw [smul_add, ← h3d, ← h5v]; abel
  have hA : -((lam : ℂ) * Complex.I) * ⟪z, Uv.Ψ⟫_ℂ +
        ((lam : ℂ) * Complex.I) * ⟪(Uv.Φ : L2Interval p.L), Uv.ψ.deriv⟫_ℂ -
        ((lam : ℂ) * Complex.I) * ⟪Uv.Ψ, Uv.ψ.val⟫_ℂ =
      ⟪F.φ.deriv, Uv.Ψ⟫_ℂ + ⟪F.ψ.val, Uv.Ψ⟫_ℂ + ⟪(Uv.Φ : L2Interval p.L), F.ψ.deriv⟫_ℂ -
        ⟪Uv.Ψ, F.ψ.val⟫_ℂ := by
    have h1 := congrArg (fun w : L2Interval p.L ↦ ⟪w, Uv.Ψ⟫_ℂ) hcomb
    simp only [inner_add_left, inner_sub_left, inner_smul_left, map_mul, Complex.conj_ofReal,
      Complex.conj_I] at h1
    have hibp : ⟪(domΦH1 U).deriv, Uv.Ψ⟫_ℂ = -⟪(Uv.Φ : L2Interval p.L), (domΨH1 U).deriv⟫_ℂ := by
      rw [← domΨH1_val U, ibp_zeroMean_zeroGrad (domΦH1 U) (domΨH1 U), domΦH1_val U]
    rw [hibp, hΨ_deriv, inner_sub_right, inner_smul_right] at h1
    have hΨself : ⟪Uv.Ψ, Uv.Ψ⟫_ℂ = ((lam : ℂ) * Complex.I) * ⟪Uv.Ψ, Uv.ψ.val⟫_ℂ -
        ⟪Uv.Ψ, F.ψ.val⟫_ℂ := by
      conv_lhs => rhs; rw [hΨ_val]
      rw [inner_sub_right, inner_smul_right]
    rw [hΨself] at h1
    linear_combination h1
  have hB : -((lam : ℂ) * Complex.I) * (p.ρ₁ : ℂ) * ⟪(Uv.Φ : L2Interval p.L), Uv.ψ.deriv⟫_ℂ +
        (p.κ : ℂ) * ⟪z, W12Complex.deriv (domψxW12 U)⟫_ℂ +
        (p.β : ℂ) * ⟪Uv.φ.val - Uv.u.val, Uv.ψ.deriv⟫_ℂ +
        (p.m : ℂ) * ⟪(domθH1 U).deriv, Uv.ψ.deriv⟫_ℂ =
      (p.ρ₁ : ℂ) * ⟪(F.Φ : L2Interval p.L), Uv.ψ.deriv⟫_ℂ := by
    have h1 := congrArg (fun w : L2Interval p.L ↦ ⟪w, Uv.ψ.deriv⟫_ℂ) heq4
    rw [inner_add_left, inner_add_left, inner_sub_left, inner_smul_left, inner_smul_left,
      inner_smul_left, inner_smul_left, inner_smul_left] at h1
    simp only [map_mul, Complex.conj_ofReal, Complex.conj_I] at h1
    have hibp : ⟪(domφxH1 U).deriv + Uv.ψ.deriv, Uv.ψ.deriv⟫_ℂ =
        -⟪z, W12Complex.deriv (domψxW12 U)⟫_ℂ := by
      rw [← H1ZeroGrad.deriv_add, ← domψxW12_value U, ibp_zeroGrad_w12 (domφxH1 U + Uv.ψ)
        (domψxW12 U), H1ZeroGrad.val_add, domφxH1_val U]
    rw [hibp] at h1
    linear_combination h1
  have hC : -((lam : ℂ) * Complex.I) * (p.ρ₂ : ℂ) * ⟪Uv.Ψ, Uv.ψ.val⟫_ℂ +
        (p.b : ℂ) * ((‖Uv.ψ.deriv‖ ^ 2 : ℝ) : ℂ) +
        (p.κ : ℂ) * ⟪z, Uv.ψ.val⟫_ℂ - (p.m : ℂ) * ⟪Uv.θ, Uv.ψ.val⟫_ℂ =
      (p.ρ₂ : ℂ) * ⟪F.Ψ, Uv.ψ.val⟫_ℂ := by
    have h1 := congrArg (fun w : L2Interval p.L ↦ ⟪w, Uv.ψ.val⟫_ℂ) heq6
    rw [inner_sub_left, inner_add_left, inner_sub_left, inner_smul_left, inner_smul_left,
      inner_smul_left, inner_smul_left, inner_smul_left] at h1
    simp only [map_mul, Complex.conj_ofReal, Complex.conj_I] at h1
    have hibp : ⟪W12Complex.deriv (domψxW12 U), Uv.ψ.val⟫_ℂ =
        -((‖Uv.ψ.deriv‖ ^ 2 : ℝ) : ℂ) := by
      rw [ibp_w12_zeroGrad (domψxW12 U) Uv.ψ, domψxW12_value U, inner_self_eq_ofReal_norm_sq]
    rw [hibp] at h1
    linear_combination h1
  have hD : ((lam : ℂ) * Complex.I) * (p.ρ₂ : ℂ) * ⟪z, Uv.Ψ⟫_ℂ -
        (p.b : ℂ) * ⟪z, W12Complex.deriv (domψxW12 U)⟫_ℂ +
        (p.κ : ℂ) * ((‖z‖ ^ 2 : ℝ) : ℂ) - (p.m : ℂ) * ⟪z, Uv.θ⟫_ℂ =
      (p.ρ₂ : ℂ) * ⟪z, F.Ψ⟫_ℂ := by
    have h1 := congrArg (fun w : L2Interval p.L ↦ ⟪z, w⟫_ℂ) heq6
    rw [inner_sub_right, inner_add_right, inner_sub_right, inner_smul_right, inner_smul_right,
      inner_smul_right, inner_smul_right, inner_smul_right] at h1
    change ((lam : ℂ) * Complex.I * (p.ρ₂ : ℂ)) * ⟪z, Uv.Ψ⟫_ℂ -
        (p.b : ℂ) * ⟪z, W12Complex.deriv (domψxW12 U)⟫_ℂ +
        (p.κ : ℂ) * ⟪z, z⟫_ℂ - (p.m : ℂ) * ⟪z, Uv.θ⟫_ℂ = (p.ρ₂ : ℂ) * ⟪z, F.Ψ⟫_ℂ at h1
    rw [inner_self_eq_ofReal_norm_sq] at h1
    linear_combination h1
  push_cast at hC hD ⊢
  linear_combination -(p.b : ℂ) * (p.ρ₁ : ℂ) * (p.ρ₂ : ℂ) * hA -
    (p.b : ℂ) * (p.ρ₂ : ℂ) * hB + (p.b : ℂ) * (p.ρ₁ : ℂ) * hC - (p.κ : ℂ) * (p.ρ₂ : ℂ) * hD

/-- Core energy estimate for `‖ψ_x‖²` derived from `memoryless_psix_identity` for every `lam : ℝ`.
The leading coupling coefficient `|p.κ * p.ρ₂ - p.b * p.ρ₁|` vanishes identically when
`p.equalWaveSpeeds`. -/
private lemma memoryless_psix_core_bound (p : BridgeParameters) :
    ∃ C₀ > 0,
      ∀ (lam : ℝ) (U : (memorylessOp p).domain) (F : MemorylessPhaseSpace p),
        ((lam : ℂ) * Complex.I) • (U : MemorylessPhaseSpace p) - memorylessOp p U = F →
        ‖(U : MemorylessPhaseSpace p).ψ.deriv‖ ^ 2 ≤
          (2 * p.ρ₂ / (p.b ^ 2 * p.ρ₁)) * |p.κ * p.ρ₂ - p.b * p.ρ₁| * |lam| *
            (‖(U : MemorylessPhaseSpace p).φ.deriv + (U : MemorylessPhaseSpace p).ψ.val‖ *
              ‖(U : MemorylessPhaseSpace p).Ψ‖) +
          C₀ * (‖(U : MemorylessPhaseSpace p).φ.val - (U : MemorylessPhaseSpace p).u.val‖ ^ 2 +
            ‖(domθH1 U).deriv‖ ^ 2 +
            ‖(U : MemorylessPhaseSpace p).φ.deriv + (U : MemorylessPhaseSpace p).ψ.val‖ ^ 2 +
            ‖(U : MemorylessPhaseSpace p).θ‖ ^ 2 +
            ‖(U : MemorylessPhaseSpace p)‖ * ‖F‖) := by
  let D : ℝ := p.b ^ 2 * p.ρ₁
  have hD : 0 < D := by have := p.hb; have := p.hρ₁; dsimp only [D]; positivity
  let δy : ℝ := D / 8
  have hδy : 0 < δy := by positivity
  let c_φu : ℝ := (p.b * p.ρ₂ * p.β) ^ 2 / (4 * δy)
  let c_θx : ℝ := (p.b * p.ρ₂ * |p.m|) ^ 2 / (4 * δy)
  let c_z : ℝ := (p.b * p.ρ₁ * p.κ * p.L) ^ 2 / (4 * δy) +
    p.κ ^ 2 * p.ρ₂ + p.κ * p.ρ₂ * |p.m| / 2
  let c_θ : ℝ := (p.b * p.ρ₁ * |p.m| * p.L) ^ 2 / (4 * δy) + p.κ * p.ρ₂ * |p.m| / 2
  let c_F : ℝ :=
    p.b * p.ρ₁ * p.ρ₂ *
      (Real.sqrt (2 / p.κ + 2 * p.L ^ 2 / p.b) * (Real.sqrt p.ρ₂)⁻¹ +
        2 * (p.L * (Real.sqrt p.b)⁻¹ * (Real.sqrt p.ρ₂)⁻¹) +
        (Real.sqrt p.ρ₁)⁻¹ * (Real.sqrt p.b)⁻¹ +
        (Real.sqrt p.ρ₁)⁻¹ * (Real.sqrt p.b)⁻¹ +
        (Real.sqrt p.ρ₂)⁻¹ * (p.L * (Real.sqrt p.b)⁻¹)) +
    p.κ * p.ρ₂ ^ 2 * ((Real.sqrt p.κ)⁻¹ * (Real.sqrt p.ρ₂)⁻¹)
  let M : ℝ := max c_φu (max c_θx (max c_z (max c_θ c_F)))
  let C₀ : ℝ := 2 * (M + 1) / D
  have hM_nn : 0 ≤ M := le_trans (by dsimp only [c_φu]; positivity) (le_max_left _ _)
  have hC₀ : 0 < C₀ := by dsimp only [C₀]; positivity
  refine ⟨C₀, hC₀, fun lam U F hres ↦ ?_⟩
  let Uv := (U : MemorylessPhaseSpace p)
  let z := Uv.φ.deriv + Uv.ψ.val
  have hid := congrArg Complex.re (memoryless_psix_identity p lam U F hres)
  simp only [Complex.add_re, Complex.sub_re, Complex.neg_re, Complex.neg_im, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_mul, sub_zero, neg_zero] at hid
  have h_re : D * ‖Uv.ψ.deriv‖ ^ 2 =
      (((lam : ℂ) * Complex.I * (p.ρ₂ : ℂ) * ((p.κ * p.ρ₂ - p.b * p.ρ₁ : ℝ) : ℂ)) *
        ⟪z, Uv.Ψ⟫_ℂ).re +
      (((p.b * p.ρ₂ * p.β : ℝ) : ℂ) * ⟪Uv.φ.val - Uv.u.val, Uv.ψ.deriv⟫_ℂ).re +
      (((p.b * p.ρ₂ * p.m : ℝ) : ℂ) * ⟪(domθH1 U).deriv, Uv.ψ.deriv⟫_ℂ).re -
      (((p.b * p.ρ₁ * p.κ : ℝ) : ℂ) * ⟪z, Uv.ψ.val⟫_ℂ).re +
      (((p.b * p.ρ₁ * p.m : ℝ) : ℂ) * ⟪Uv.θ, Uv.ψ.val⟫_ℂ).re +
      p.κ ^ 2 * p.ρ₂ * ‖z‖ ^ 2 -
      (((p.κ * p.ρ₂ * p.m : ℝ) : ℂ) * ⟪z, Uv.θ⟫_ℂ).re -
      (((p.b * p.ρ₁ * p.ρ₂ : ℝ) : ℂ) * ⟪F.φ.deriv, Uv.Ψ⟫_ℂ).re -
      (((p.b * p.ρ₁ * p.ρ₂ : ℝ) : ℂ) * ⟪F.ψ.val, Uv.Ψ⟫_ℂ).re -
      (((p.b * p.ρ₁ * p.ρ₂ : ℝ) : ℂ) * ⟪(Uv.Φ : L2Interval p.L), F.ψ.deriv⟫_ℂ).re +
      (((p.b * p.ρ₁ * p.ρ₂ : ℝ) : ℂ) * ⟪Uv.Ψ, F.ψ.val⟫_ℂ).re -
      (((p.b * p.ρ₂ * p.ρ₁ : ℝ) : ℂ) * ⟪(F.Φ : L2Interval p.L), Uv.ψ.deriv⟫_ℂ).re +
      (((p.b * p.ρ₁ * p.ρ₂ : ℝ) : ℂ) * ⟪F.Ψ, Uv.ψ.val⟫_ℂ).re -
      (((p.κ * p.ρ₂ ^ 2 : ℝ) : ℂ) * ⟪z, F.Ψ⟫_ℂ).re := by
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_mul,
      sub_zero] at hid ⊢
    dsimp only [D]
    linarith only [hid]
  have hψ_poinc : ‖Uv.ψ.val‖ ≤ p.L * ‖Uv.ψ.deriv‖ :=
    h1ZeroGrad_norm_val_le_L_mul_deriv p.hL Uv.ψ
  have ht_lam : (((lam : ℂ) * Complex.I * (p.ρ₂ : ℂ) * ((p.κ * p.ρ₂ - p.b * p.ρ₁ : ℝ) : ℂ)) *
        ⟪z, Uv.Ψ⟫_ℂ).re ≤
      p.ρ₂ * |p.κ * p.ρ₂ - p.b * p.ρ₁| * |lam| * (‖z‖ * ‖Uv.Ψ‖) := by
    have h1 := re_mul_inner_le
      ((lam : ℂ) * Complex.I * (p.ρ₂ : ℂ) * ((p.κ * p.ρ₂ - p.b * p.ρ₁ : ℝ) : ℂ)) z Uv.Ψ
    simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one,
      abs_of_pos p.hρ₂] at h1
    linarith only [h1]
  have ht1 : (((p.b * p.ρ₂ * p.β : ℝ) : ℂ) * ⟪Uv.φ.val - Uv.u.val, Uv.ψ.deriv⟫_ℂ).re ≤
      δy * ‖Uv.ψ.deriv‖ ^ 2 + c_φu * ‖Uv.φ.val - Uv.u.val‖ ^ 2 := by
    have h1 := real_re_mul_inner_le (r := p.b * p.ρ₂ * p.β)
      (by have := p.hb; have := p.hρ₂; have := p.hβ; positivity)
      (Uv.φ.val - Uv.u.val) Uv.ψ.deriv
    have hy := young_mul (a := ‖Uv.ψ.deriv‖)
      (b := p.b * p.ρ₂ * p.β * ‖Uv.φ.val - Uv.u.val‖) hδy
    have h2 : (1 / (4 * δy)) * (p.b * p.ρ₂ * p.β * ‖Uv.φ.val - Uv.u.val‖) ^ 2 =
        c_φu * ‖Uv.φ.val - Uv.u.val‖ ^ 2 := by dsimp only [c_φu]; ring
    linarith only [h1, hy, h2]
  have ht2 : (((p.b * p.ρ₂ * p.m : ℝ) : ℂ) * ⟪(domθH1 U).deriv, Uv.ψ.deriv⟫_ℂ).re ≤
      δy * ‖Uv.ψ.deriv‖ ^ 2 + c_θx * ‖(domθH1 U).deriv‖ ^ 2 := by
    have h1 := abs_real_re_mul_inner_le (p.b * p.ρ₂ * p.m) (domθH1 U).deriv Uv.ψ.deriv
    rw [abs_mul, abs_mul, abs_of_pos p.hb, abs_of_pos p.hρ₂] at h1
    have hy := young_mul (a := ‖Uv.ψ.deriv‖) (b := p.b * p.ρ₂ * |p.m| * ‖(domθH1 U).deriv‖) hδy
    have h2 : (1 / (4 * δy)) * (p.b * p.ρ₂ * |p.m| * ‖(domθH1 U).deriv‖) ^ 2 =
        c_θx * ‖(domθH1 U).deriv‖ ^ 2 := by dsimp only [c_θx]; ring
    linarith only [h1, hy, h2]
  have ht3 : -(((p.b * p.ρ₁ * p.κ : ℝ) : ℂ) * ⟪z, Uv.ψ.val⟫_ℂ).re ≤
      δy * ‖Uv.ψ.deriv‖ ^ 2 + ((p.b * p.ρ₁ * p.κ * p.L) ^ 2 / (4 * δy)) * ‖z‖ ^ 2 := by
    have h1 := neg_real_re_mul_inner_le (r := p.b * p.ρ₁ * p.κ)
      (by have := p.hb; have := p.hρ₁; have := p.hκ; positivity)
      z Uv.ψ.val
    have h2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hψ_poinc (norm_nonneg z))
      (by have := p.hb; have := p.hρ₁; have := p.hκ; positivity : 0 ≤ p.b * p.ρ₁ * p.κ)
    have hy := young_mul (a := ‖Uv.ψ.deriv‖) (b := p.b * p.ρ₁ * p.κ * p.L * ‖z‖) hδy
    have h3 : (1 / (4 * δy)) * (p.b * p.ρ₁ * p.κ * p.L * ‖z‖) ^ 2 =
        ((p.b * p.ρ₁ * p.κ * p.L) ^ 2 / (4 * δy)) * ‖z‖ ^ 2 := by ring
    linarith only [h1, h2, hy, h3]
  have ht4 : (((p.b * p.ρ₁ * p.m : ℝ) : ℂ) * ⟪Uv.θ, Uv.ψ.val⟫_ℂ).re ≤
      δy * ‖Uv.ψ.deriv‖ ^ 2 + ((p.b * p.ρ₁ * |p.m| * p.L) ^ 2 / (4 * δy)) * ‖Uv.θ‖ ^ 2 := by
    have h1 := abs_real_re_mul_inner_le (p.b * p.ρ₁ * p.m) Uv.θ Uv.ψ.val
    rw [abs_mul, abs_mul, abs_of_pos p.hb, abs_of_pos p.hρ₁] at h1
    have h2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hψ_poinc (norm_nonneg Uv.θ))
      (by have := p.hb; have := p.hρ₁; positivity : 0 ≤ p.b * p.ρ₁ * |p.m|)
    have hy := young_mul (a := ‖Uv.ψ.deriv‖) (b := p.b * p.ρ₁ * |p.m| * p.L * ‖Uv.θ‖) hδy
    have h3 : (1 / (4 * δy)) * (p.b * p.ρ₁ * |p.m| * p.L * ‖Uv.θ‖) ^ 2 =
        ((p.b * p.ρ₁ * |p.m| * p.L) ^ 2 / (4 * δy)) * ‖Uv.θ‖ ^ 2 := by ring
    linarith only [h1, h2, hy, h3]
  have ht5 : -(((p.κ * p.ρ₂ * p.m : ℝ) : ℂ) * ⟪z, Uv.θ⟫_ℂ).re ≤
      (p.κ * p.ρ₂ * |p.m| / 2) * ‖z‖ ^ 2 + (p.κ * p.ρ₂ * |p.m| / 2) * ‖Uv.θ‖ ^ 2 := by
    have h1 := neg_abs_real_re_mul_inner_le (p.κ * p.ρ₂ * p.m) z Uv.θ
    rw [abs_mul, abs_mul, abs_of_pos p.hκ, abs_of_pos p.hρ₂] at h1
    have h2 : ‖z‖ * ‖Uv.θ‖ ≤ (1 / 2) * ‖z‖ ^ 2 + (1 / 2) * ‖Uv.θ‖ ^ 2 := by
      nlinarith only [sq_nonneg (‖z‖ - ‖Uv.θ‖)]
    have h3 := mul_le_mul_of_nonneg_left h2
      (by have := p.hκ; have := p.hρ₂; positivity : 0 ≤ p.κ * p.ρ₂ * |p.m|)
    linarith only [h1, h3]
  have hρb_nn : 0 ≤ p.b * p.ρ₁ * p.ρ₂ := by have := p.hb; have := p.hρ₁; have := p.hρ₂; positivity
  have hF1 : -(((p.b * p.ρ₁ * p.ρ₂ : ℝ) : ℂ) * ⟪F.φ.deriv, Uv.Ψ⟫_ℂ).re ≤
      p.b * p.ρ₁ * p.ρ₂ * (Real.sqrt (2 / p.κ + 2 * p.L ^ 2 / p.b) * (Real.sqrt p.ρ₂)⁻¹) *
        (‖Uv‖ * ‖F‖) := by
    have h1 := neg_real_re_mul_inner_le hρb_nn F.φ.deriv Uv.Ψ
    have h2 := mul_norm_le_const_mul (MemorylessPhaseSpace.norm_φ_deriv_le F)
      (MemorylessPhaseSpace.norm_Ψ_le Uv) (norm_nonneg _) (by positivity)
    have h3 := mul_le_mul_of_nonneg_left h2 hρb_nn
    linarith only [h1, h3]
  have hF2 : -(((p.b * p.ρ₁ * p.ρ₂ : ℝ) : ℂ) * ⟪F.ψ.val, Uv.Ψ⟫_ℂ).re ≤
      p.b * p.ρ₁ * p.ρ₂ * (p.L * (Real.sqrt p.b)⁻¹ * (Real.sqrt p.ρ₂)⁻¹) * (‖Uv‖ * ‖F‖) := by
    have h1 := neg_real_re_mul_inner_le hρb_nn F.ψ.val Uv.Ψ
    have h2 := mul_norm_le_const_mul (MemorylessPhaseSpace.norm_ψ_val_le F)
      (MemorylessPhaseSpace.norm_Ψ_le Uv) (norm_nonneg _) (by have := p.hL; positivity)
    have h3 := mul_le_mul_of_nonneg_left h2 hρb_nn
    linarith only [h1, h3]
  have hF3 : -(((p.b * p.ρ₁ * p.ρ₂ : ℝ) : ℂ) * ⟪(Uv.Φ : L2Interval p.L), F.ψ.deriv⟫_ℂ).re ≤
      p.b * p.ρ₁ * p.ρ₂ * ((Real.sqrt p.ρ₁)⁻¹ * (Real.sqrt p.b)⁻¹) * (‖Uv‖ * ‖F‖) := by
    have h1 := neg_real_re_mul_inner_le hρb_nn (Uv.Φ : L2Interval p.L) F.ψ.deriv
    have h2 := mul_norm_le_const_mul (MemorylessPhaseSpace.norm_Φ_le Uv)
      (MemorylessPhaseSpace.norm_ψ_deriv_le F) (norm_nonneg _) (by positivity)
    have h3 := mul_le_mul_of_nonneg_left h2 hρb_nn
    linarith only [h1, h3]
  have hF4 : (((p.b * p.ρ₁ * p.ρ₂ : ℝ) : ℂ) * ⟪Uv.Ψ, F.ψ.val⟫_ℂ).re ≤
      p.b * p.ρ₁ * p.ρ₂ * (p.L * (Real.sqrt p.b)⁻¹ * (Real.sqrt p.ρ₂)⁻¹) * (‖Uv‖ * ‖F‖) := by
    have h1 := real_re_mul_inner_le hρb_nn Uv.Ψ F.ψ.val
    have h2 := mul_norm_le_const_mul (MemorylessPhaseSpace.norm_Ψ_le Uv)
      (MemorylessPhaseSpace.norm_ψ_val_le F) (norm_nonneg _) (by positivity)
    have h3 := mul_le_mul_of_nonneg_left h2 hρb_nn
    linarith only [h1, h3]
  have hF5 : -(((p.b * p.ρ₂ * p.ρ₁ : ℝ) : ℂ) * ⟪(F.Φ : L2Interval p.L), Uv.ψ.deriv⟫_ℂ).re ≤
      p.b * p.ρ₁ * p.ρ₂ * ((Real.sqrt p.ρ₁)⁻¹ * (Real.sqrt p.b)⁻¹) * (‖Uv‖ * ‖F‖) := by
    have h1 := neg_real_re_mul_inner_le (r := p.b * p.ρ₂ * p.ρ₁)
      (by have := p.hb; have := p.hρ₁; have := p.hρ₂; positivity)
      (F.Φ : L2Interval p.L) Uv.ψ.deriv
    have h2 := mul_norm_le_const_mul (MemorylessPhaseSpace.norm_Φ_le F)
      (MemorylessPhaseSpace.norm_ψ_deriv_le Uv) (norm_nonneg _) (by positivity)
    have h3 := mul_le_mul_of_nonneg_left h2 hρb_nn
    linarith only [h1, h3]
  have hF6 : (((p.b * p.ρ₁ * p.ρ₂ : ℝ) : ℂ) * ⟪F.Ψ, Uv.ψ.val⟫_ℂ).re ≤
      p.b * p.ρ₁ * p.ρ₂ * ((Real.sqrt p.ρ₂)⁻¹ * (p.L * (Real.sqrt p.b)⁻¹)) * (‖Uv‖ * ‖F‖) := by
    have h1 := real_re_mul_inner_le hρb_nn F.Ψ Uv.ψ.val
    have h2 := mul_norm_le_const_mul (MemorylessPhaseSpace.norm_Ψ_le F)
      (MemorylessPhaseSpace.norm_ψ_val_le Uv) (norm_nonneg _) (by positivity)
    have h3 := mul_le_mul_of_nonneg_left h2 hρb_nn
    linarith only [h1, h3]
  have hF7 : -(((p.κ * p.ρ₂ ^ 2 : ℝ) : ℂ) * ⟪z, F.Ψ⟫_ℂ).re ≤
      p.κ * p.ρ₂ ^ 2 * ((Real.sqrt p.κ)⁻¹ * (Real.sqrt p.ρ₂)⁻¹) * (‖Uv‖ * ‖F‖) := by
    have hκρ_nn : 0 ≤ p.κ * p.ρ₂ ^ 2 := by have := p.hκ; have := p.hρ₂; positivity
    have h1 := neg_real_re_mul_inner_le hκρ_nn z F.Ψ
    have h2 := mul_norm_le_const_mul (MemorylessPhaseSpace.norm_φ_deriv_add_ψ_le Uv)
      (MemorylessPhaseSpace.norm_Ψ_le F) (norm_nonneg _) (by positivity)
    have h3 := mul_le_mul_of_nonneg_left h2 hκρ_nn
    linarith only [h1, h3]
  have hhalf : (D / 2) * ‖Uv.ψ.deriv‖ ^ 2 ≤
      p.ρ₂ * |p.κ * p.ρ₂ - p.b * p.ρ₁| * |lam| * (‖z‖ * ‖Uv.Ψ‖) +
      c_φu * ‖Uv.φ.val - Uv.u.val‖ ^ 2 + c_θx * ‖(domθH1 U).deriv‖ ^ 2 +
      c_z * ‖z‖ ^ 2 + c_θ * ‖Uv.θ‖ ^ 2 + c_F * (‖Uv‖ * ‖F‖) := by
    have h4δ : 4 * (δy * ‖Uv.ψ.deriv‖ ^ 2) = (D / 2) * ‖Uv.ψ.deriv‖ ^ 2 := by
      dsimp only [δy]; ring
    dsimp only [c_z, c_θ, c_F]
    linarith only [h_re, ht_lam, ht1, ht2, ht3, ht4, ht5, hF1, hF2, hF3, hF4, hF5, hF6, hF7, h4δ]
  have hm1 : c_φu ≤ M + 1 := (le_max_left _ _).trans (by linarith only)
  have hm2 : c_θx ≤ M + 1 := ((le_max_left _ _).trans (le_max_right _ _)).trans (by linarith only)
  have hm3 : c_z ≤ M + 1 :=
    (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (by linarith only)
  have hm4 : c_θ ≤ M + 1 :=
    ((((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans
      (le_max_right _ _)).trans (by linarith only)
  have hm5 : c_F ≤ M + 1 :=
    ((((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans
      (le_max_right _ _)).trans (by linarith only)
  have hcomb_M : (D / 2) * ‖Uv.ψ.deriv‖ ^ 2 ≤
      p.ρ₂ * |p.κ * p.ρ₂ - p.b * p.ρ₁| * |lam| * (‖z‖ * ‖Uv.Ψ‖) +
      (M + 1) * (‖Uv.φ.val - Uv.u.val‖ ^ 2 + ‖(domθH1 U).deriv‖ ^ 2 + ‖z‖ ^ 2 +
        ‖Uv.θ‖ ^ 2 + ‖Uv‖ * ‖F‖) := by
    have h1 := mul_le_mul_of_nonneg_right hm1 (sq_nonneg ‖Uv.φ.val - Uv.u.val‖)
    have h2 := mul_le_mul_of_nonneg_right hm2 (sq_nonneg ‖(domθH1 U).deriv‖)
    have h3 := mul_le_mul_of_nonneg_right hm3 (sq_nonneg ‖z‖)
    have h4 := mul_le_mul_of_nonneg_right hm4 (sq_nonneg ‖Uv.θ‖)
    have h5 := mul_le_mul_of_nonneg_right hm5 (mul_nonneg (norm_nonneg Uv) (norm_nonneg F))
    linarith only [hhalf, h1, h2, h3, h4, h5]
  have hdiv : (D / 2) * ((2 * p.ρ₂ / (p.b ^ 2 * p.ρ₁)) * |p.κ * p.ρ₂ - p.b * p.ρ₁| * |lam| *
          (‖z‖ * ‖Uv.Ψ‖) +
        C₀ * (‖Uv.φ.val - Uv.u.val‖ ^ 2 + ‖(domθH1 U).deriv‖ ^ 2 + ‖z‖ ^ 2 +
          ‖Uv.θ‖ ^ 2 + ‖Uv‖ * ‖F‖)) =
      p.ρ₂ * |p.κ * p.ρ₂ - p.b * p.ρ₁| * |lam| * (‖z‖ * ‖Uv.Ψ‖) +
      (M + 1) * (‖Uv.φ.val - Uv.u.val‖ ^ 2 + ‖(domθH1 U).deriv‖ ^ 2 + ‖z‖ ^ 2 +
        ‖Uv.θ‖ ^ 2 + ‖Uv‖ * ‖F‖) := by
    dsimp only [C₀, D]; field_simp [p.hb.ne', p.hρ₁.ne']
  exact le_of_mul_le_mul_left (hdiv ▸ hcomb_M) (by positivity)

/-- Uniform `O(λ⁴)` bound on the lower-order terms in `memoryless_psix_core_bound` for
`max 1 p.σ ≤ |lam|`. -/
private lemma memoryless_psix_lower_order_bound (p : BridgeParameters) {C₀ η : ℝ}
    (hC₀ : 0 < C₀) (hη : 0 < η) :
    ∃ C > 0,
      ∀ (lam : ℝ), max 1 p.σ ≤ |lam| →
      ∀ (U : (memorylessOp p).domain) (F : MemorylessPhaseSpace p),
        ((lam : ℂ) * Complex.I) • (U : MemorylessPhaseSpace p) - memorylessOp p U = F →
        C₀ * (‖(U : MemorylessPhaseSpace p).φ.val - (U : MemorylessPhaseSpace p).u.val‖ ^ 2 +
          ‖(domθH1 U).deriv‖ ^ 2 +
          ‖(U : MemorylessPhaseSpace p).φ.deriv + (U : MemorylessPhaseSpace p).ψ.val‖ ^ 2 +
          ‖(U : MemorylessPhaseSpace p).θ‖ ^ 2 +
          ‖(U : MemorylessPhaseSpace p)‖ * ‖F‖) ≤
          η * ‖(U : MemorylessPhaseSpace p)‖ ^ 2 + C * lam ^ 4 * ‖F‖ ^ 2 := by
  have hη5 : 0 < η / 5 := by positivity
  have hδ : 0 < η / (5 * C₀) := by positivity
  obtain ⟨C₅, hC₅, h5⟩ := memoryless_five_resolvent_estimates p hδ
  obtain ⟨Cθx, hCθx, hθx⟩ := memoryless_estimate_thetax p hδ
  let C : ℝ := C₀ * (3 * C₅ + Cθx) + C₀ ^ 2 / (4 * (η / 5))
  have hC : 0 < C := by dsimp only [C]; positivity
  refine ⟨C, hC, fun lam hlam U F hres ↦ ?_⟩
  have h1_le : 1 ≤ |lam| := (le_max_left 1 p.σ).trans hlam
  have h1_le_4 : 1 ≤ lam ^ 4 := one_le_pow_even_of_one_le_abs h1_le 2
  rcases h5 lam h1_le U F hres with ⟨-, hθ, hφψ, hφu, -⟩
  have hθd := hθx lam hlam U F hres
  have huf := absorb_uf (c := C₀) (δ := η / 5)
    (NU := ‖(U : MemorylessPhaseSpace p)‖) (NF := ‖F‖) hη5
  have hC₀δ : C₀ * (η / (5 * C₀)) = η / 5 := by field_simp [hC₀.ne']
  have hsum4 : C₀ * (‖(U : MemorylessPhaseSpace p).φ.val -
        (U : MemorylessPhaseSpace p).u.val‖ ^ 2 +
      ‖(domθH1 U).deriv‖ ^ 2 +
      ‖(U : MemorylessPhaseSpace p).φ.deriv + (U : MemorylessPhaseSpace p).ψ.val‖ ^ 2 +
      ‖(U : MemorylessPhaseSpace p).θ‖ ^ 2) ≤
      (4 * (η / 5)) * ‖(U : MemorylessPhaseSpace p)‖ ^ 2 +
        (C₀ * (3 * C₅)) * ‖F‖ ^ 2 + (C₀ * Cθx) * lam ^ 4 * ‖F‖ ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_left (by linarith only [hφu, hθd, hφψ, hθ] :
      ‖(U : MemorylessPhaseSpace p).φ.val - (U : MemorylessPhaseSpace p).u.val‖ ^ 2 +
        ‖(domθH1 U).deriv‖ ^ 2 +
        ‖(U : MemorylessPhaseSpace p).φ.deriv + (U : MemorylessPhaseSpace p).ψ.val‖ ^ 2 +
        ‖(U : MemorylessPhaseSpace p).θ‖ ^ 2 ≤
      4 * (η / (5 * C₀)) * ‖(U : MemorylessPhaseSpace p)‖ ^ 2 +
        3 * C₅ * ‖F‖ ^ 2 + Cθx * lam ^ 4 * ‖F‖ ^ 2) hC₀.le
    have h2 : C₀ * (4 * (η / (5 * C₀)) * ‖(U : MemorylessPhaseSpace p)‖ ^ 2) =
        4 * (η / 5) * ‖(U : MemorylessPhaseSpace p)‖ ^ 2 := by
      calc C₀ * (4 * (η / (5 * C₀)) * ‖(U : MemorylessPhaseSpace p)‖ ^ 2)
          = 4 * (C₀ * (η / (5 * C₀))) * ‖(U : MemorylessPhaseSpace p)‖ ^ 2 := by ring
        _ = 4 * (η / 5) * ‖(U : MemorylessPhaseSpace p)‖ ^ 2 := by rw [hC₀δ]
    linarith only [h1, h2]
  have hF_scale : (C₀ * (3 * C₅) + C₀ ^ 2 / (4 * (η / 5))) * ‖F‖ ^ 2 ≤
      (C₀ * (3 * C₅) + C₀ ^ 2 / (4 * (η / 5))) * lam ^ 4 * ‖F‖ ^ 2 := by
    have h := mul_le_mul_of_nonneg_left h1_le_4
      (by positivity : 0 ≤ C₀ * (3 * C₅) + C₀ ^ 2 / (4 * (η / 5)))
    have h' := mul_le_mul_of_nonneg_right h (sq_nonneg ‖F‖)
    linarith only [h']
  dsimp only [C]
  linarith only [hsum4, huf, hF_scale]

/-- Rotation-angle gradient estimate under equal wave speeds (`Lemma 2.15`(i)):
if $\rho_1 / \kappa = \rho_2 / b$, then for every `ε > 0` there exists `C > 0` (independent of
`lam, U, F`) such that `‖ψ_x‖² ≤ ε ‖U‖_{H₁}² + C lam⁴ ‖F‖_{H₁}²` whenever
`max 1 p.σ ≤ |lam|`. -/
theorem memoryless_estimate_psix_equalSpeeds (p : BridgeParameters) (heq : p.equalWaveSpeeds)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C > 0,
      ∀ (lam : ℝ), max 1 p.σ ≤ |lam| →
      ∀ (U : (memorylessOp p).domain) (F : MemorylessPhaseSpace p),
        ((lam : ℂ) * Complex.I) • (U : MemorylessPhaseSpace p) - memorylessOp p U = F →
        ‖(U : MemorylessPhaseSpace p).ψ.deriv‖ ^ 2 ≤
          ε * ‖(U : MemorylessPhaseSpace p)‖ ^ 2 + C * lam ^ 4 * ‖F‖ ^ 2 := by
  obtain ⟨C₀, hC₀, hcore⟩ := memoryless_psix_core_bound p
  obtain ⟨C, hC, hlow⟩ := memoryless_psix_lower_order_bound p hC₀ hε
  have hzero : p.κ * p.ρ₂ - p.b * p.ρ₁ = 0 := (equalWaveSpeeds_iff_sub_eq_zero p).mp heq
  refine ⟨C, hC, fun lam hlam U F hres ↦ ?_⟩
  have hc := hcore lam U F hres
  rw [hzero, abs_zero, mul_zero, zero_mul, zero_mul, zero_add] at hc
  exact hc.trans (hlow lam hlam U F hres)

/-- Rotation-angle gradient estimate under distinct wave speeds (`Lemma 2.15`(ii)):
if $\rho_1 / \kappa \ne \rho_2 / b$, then for every `ε > 0` there exists `C > 0` (independent of
`lam, U, F`) such that `‖ψ_x‖² ≤ ε ‖U‖_{H₁}² + C lam⁸ ‖F‖_{H₁}²` whenever
`max 1 p.σ ≤ |lam|`. -/
theorem memoryless_estimate_psix_unequalSpeeds (p : BridgeParameters) (hne : ¬ p.equalWaveSpeeds)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C > 0,
      ∀ (lam : ℝ), max 1 p.σ ≤ |lam| →
      ∀ (U : (memorylessOp p).domain) (F : MemorylessPhaseSpace p),
        ((lam : ℂ) * Complex.I) • (U : MemorylessPhaseSpace p) - memorylessOp p U = F →
        ‖(U : MemorylessPhaseSpace p).ψ.deriv‖ ^ 2 ≤
          ε * ‖(U : MemorylessPhaseSpace p)‖ ^ 2 + C * lam ^ 8 * ‖F‖ ^ 2 := by
  obtain ⟨C₀, hC₀, hcore⟩ := memoryless_psix_core_bound p
  have hε2 : 0 < ε / 2 := by positivity
  have hε6 : 0 < ε / 6 := by positivity
  obtain ⟨C₄, hC₄, hlow⟩ := memoryless_psix_lower_order_bound p hC₀ hε2
  obtain ⟨Cuf, hCuf, hφψ_uf⟩ := memoryless_estimate_varphix_eps_UF p
  have hdiff_ne : p.κ * p.ρ₂ - p.b * p.ρ₁ ≠ 0 :=
    mt (equalWaveSpeeds_iff_sub_eq_zero p).mpr hne
  let α : ℝ := (2 * p.ρ₂ / (p.b ^ 2 * p.ρ₁)) * |p.κ * p.ρ₂ - p.b * p.ρ₁|
  have hα_pos : 0 < α := by
    have := p.hρ₂; have := p.hb; have := p.hρ₁; have := abs_pos.mpr hdiff_ne
    dsimp only [α]; positivity
  let KΨ : ℝ := (Real.sqrt p.ρ₂)⁻¹
  have hKΨ_pos : 0 < KΨ := by have := p.hρ₂; dsimp only [KΨ]; positivity
  let A : ℝ := (α * KΨ) ^ 2 / (4 * (ε / 6))
  have hA_pos : 0 < A := by dsimp only [A]; positivity
  let B : ℝ := A * Cuf * (1 + A / (ε / 6))
  let C : ℝ := B ^ 2 / (4 * (ε / 6)) + C₄
  have hC : 0 < C := by dsimp only [C, B]; positivity
  refine ⟨C, hC, fun lam hlam U F hres ↦ ?_⟩
  have h1_le : 1 ≤ |lam| := (le_max_left 1 p.σ).trans hlam
  have h1_le_2 : 1 ≤ lam ^ 2 := one_le_sq_of_one_le_abs h1_le
  have hlam2_pos : 0 < lam ^ 2 := lt_of_lt_of_le zero_lt_one h1_le_2
  have h4_le_8 : lam ^ 4 ≤ lam ^ 8 := pow_four_le_pow_eight_of_one_le_abs h1_le
  let Uv := (U : MemorylessPhaseSpace p)
  let z := Uv.φ.deriv + Uv.ψ.val
  have hcouple : α * |lam| * (‖z‖ * ‖Uv.Ψ‖) ≤
      (ε / 2) * ‖Uv‖ ^ 2 + (B ^ 2 / (4 * (ε / 6))) * lam ^ 8 * ‖F‖ ^ 2 := by
    have hstep1 : α * |lam| * (‖z‖ * ‖Uv.Ψ‖) ≤ ‖Uv‖ * (α * KΨ * |lam| * ‖z‖) := by
      have h1 := mul_le_mul_of_nonneg_left (MemorylessPhaseSpace.norm_Ψ_le Uv) (norm_nonneg z)
      have h2 := mul_le_mul_of_nonneg_left h1 (mul_nonneg hα_pos.le (abs_nonneg lam))
      dsimp only [KΨ] at *
      linarith only [h2]
    have hy1 := young_mul (a := ‖Uv‖) (b := α * KΨ * |lam| * ‖z‖) hε6
    have hy1_simp : (1 / (4 * (ε / 6))) * (α * KΨ * |lam| * ‖z‖) ^ 2 =
        A * lam ^ 2 * ‖z‖ ^ 2 := by
      rw [mul_pow, mul_pow, sq_abs]; dsimp only [A]; ring
    let δ : ℝ := (ε / 6) / (A * lam ^ 2)
    have hδ_pos : 0 < δ := by dsimp only [δ]; positivity
    have huf_z := hφψ_uf lam h1_le δ hδ_pos U F hres
    have huf_scaled := mul_le_mul_of_nonneg_left huf_z (by positivity : 0 ≤ A * lam ^ 2)
    have hδ_cancel : A * lam ^ 2 * δ = ε / 6 := by
      dsimp only [δ]; exact mul_div_cancel₀ _ (mul_ne_zero hA_pos.ne' hlam2_pos.ne')
    have hδ_inv : 1 + δ⁻¹ ≤ (1 + A / (ε / 6)) * lam ^ 2 := by
      have hinv : δ⁻¹ = (A / (ε / 6)) * lam ^ 2 := by
        dsimp only [δ]; field_simp [hA_pos.ne', hlam2_pos.ne', hε6.ne']
      rw [hinv]
      linarith only [h1_le_2]
    have hB_le : A * lam ^ 2 * (Cuf * (1 + δ⁻¹)) ≤ B * lam ^ 4 := by
      have h1 := mul_le_mul_of_nonneg_left hδ_inv (by positivity : 0 ≤ A * lam ^ 2 * Cuf)
      have h2 : A * lam ^ 2 * Cuf * ((1 + A / (ε / 6)) * lam ^ 2) = B * lam ^ 4 := by
        dsimp only [B]; ring
      linarith only [h1, h2]
    have hB_uf : A * lam ^ 2 * (Cuf * (1 + δ⁻¹) * (‖Uv‖ * ‖F‖)) ≤
        B * lam ^ 4 * (‖Uv‖ * ‖F‖) := by
      have h1 := mul_le_mul_of_nonneg_right hB_le (mul_nonneg (norm_nonneg Uv) (norm_nonneg F))
      linarith only [h1]
    have hy2 := absorb_uf (c := B * lam ^ 4) (δ := ε / 6) (NU := ‖Uv‖) (NF := ‖F‖) hε6
    have hy2_simp : (B * lam ^ 4) ^ 2 / (4 * (ε / 6)) * ‖F‖ ^ 2 =
        (B ^ 2 / (4 * (ε / 6))) * lam ^ 8 * ‖F‖ ^ 2 := by ring
    have hmul_nu : A * lam ^ 2 * (δ * ‖Uv‖ ^ 2) = (ε / 6) * ‖Uv‖ ^ 2 := by
      calc A * lam ^ 2 * (δ * ‖Uv‖ ^ 2) = (A * lam ^ 2 * δ) * ‖Uv‖ ^ 2 := by ring
        _ = (ε / 6) * ‖Uv‖ ^ 2 := by rw [hδ_cancel]
    linarith only [hstep1, hy1, hy1_simp, huf_scaled, hmul_nu, hB_uf, hy2, hy2_simp]
  have hlow_bd := hlow lam hlam U F hres
  have hC₄_scale : C₄ * lam ^ 4 * ‖F‖ ^ 2 ≤ C₄ * lam ^ 8 * ‖F‖ ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_left h4_le_8 hC₄.le
    have h2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg ‖F‖)
    linarith only [h2]
  have hcore_bd := hcore lam U F hres
  dsimp only [C, α, Uv, z] at *
  linarith only [hcore_bd, hcouple, hlow_bd, hC₄_scale]

end RotationAngleEstimate

/-! ### 4. Rotation-Velocity Estimate -/

section RotationVelocityEstimate

/-- Core energy bound for `‖Ψ‖²`, derived by pairing equation (6) with `ψ`
and substituting equation (5); valid for every `lam : ℝ`. -/
private lemma memoryless_Psi_core_bound (p : BridgeParameters) :
    ∃ C₁ > 0,
      ∀ (lam : ℝ) (U : (memorylessOp p).domain) (F : MemorylessPhaseSpace p),
        ((lam : ℂ) * Complex.I) • (U : MemorylessPhaseSpace p) - memorylessOp p U = F →
        ‖(U : MemorylessPhaseSpace p).Ψ‖ ^ 2 ≤
          C₁ * (‖(U : MemorylessPhaseSpace p).ψ.deriv‖ ^ 2 +
            ‖(U : MemorylessPhaseSpace p).φ.deriv + (U : MemorylessPhaseSpace p).ψ.val‖ ^ 2 +
            ‖(U : MemorylessPhaseSpace p).θ‖ ^ 2 +
            ‖(U : MemorylessPhaseSpace p)‖ * ‖F‖) := by
  let cψ : ℝ := p.b + p.κ * p.L / 2 + |p.m| * p.L / 2
  let cz : ℝ := p.κ * p.L / 2
  let cθ : ℝ := |p.m| * p.L / 2
  let cF : ℝ := 2 * p.ρ₂ * (p.L * (Real.sqrt p.b)⁻¹ * (Real.sqrt p.ρ₂)⁻¹)
  let M : ℝ := max cψ (max cz (max cθ cF))
  let C₁ : ℝ := M / p.ρ₂
  have hM_pos : 0 < M :=
    lt_of_lt_of_le (by have := p.hb; have := p.hκ; have := p.hL; dsimp only [cψ]; positivity)
      (le_max_left _ _)
  have hC₁ : 0 < C₁ := div_pos hM_pos p.hρ₂
  refine ⟨C₁, hC₁, fun lam U F hres ↦ ?_⟩
  let Uv := (U : MemorylessPhaseSpace p)
  let z := Uv.φ.deriv + Uv.ψ.val
  rcases (resolvent_imag_eq_iff p lam U F).mp hres with ⟨-, -, -, -, heq5, heq6, -, -⟩
  have h5v : ((lam : ℂ) * Complex.I) • Uv.ψ.val = Uv.Ψ + F.ψ.val := by
    have h := congrArg H1ZeroGrad.val heq5
    simp only [H1ZeroGrad.val_sub, H1ZeroGrad.val_smul, domΨH1_val] at h
    rw [← h]; abel
  have hinner := congrArg (fun w : L2Interval p.L ↦ ⟪w, Uv.ψ.val⟫_ℂ) heq6
  simp only [inner_add_left, inner_sub_left, inner_smul_left, Complex.conj_ofReal] at hinner
  have hibp : ⟪W12Complex.deriv (domψxW12 U), Uv.ψ.val⟫_ℂ = -((‖Uv.ψ.deriv‖ ^ 2 : ℝ) : ℂ) := by
    rw [ibp_w12_zeroGrad (domψxW12 U) Uv.ψ, domψxW12_value U, inner_self_eq_ofReal_norm_sq]
  rw [conj_i_mul_real_inner, h5v, inner_add_right, inner_self_eq_ofReal_norm_sq, hibp] at hinner
  have hre := congrArg Complex.re hinner
  simp only [Complex.add_re, Complex.sub_re, Complex.neg_re, Complex.neg_im, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_mul, sub_zero, neg_zero] at hre
  have h_id : p.ρ₂ * ‖Uv.Ψ‖ ^ 2 =
      p.b * ‖Uv.ψ.deriv‖ ^ 2 +
      ((p.κ : ℂ) * ⟪z, Uv.ψ.val⟫_ℂ).re -
      ((p.m : ℂ) * ⟪Uv.θ, Uv.ψ.val⟫_ℂ).re -
      ((p.ρ₂ : ℂ) * ⟪Uv.Ψ, F.ψ.val⟫_ℂ).re -
      ((p.ρ₂ : ℂ) * ⟪F.Ψ, Uv.ψ.val⟫_ℂ).re := by
    dsimp only [z]
    rw [inner_add_left]
    simp only [Complex.mul_re, Complex.add_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      sub_zero] at hre ⊢
    linarith only [hre]
  have hψ_poinc : ‖Uv.ψ.val‖ ≤ p.L * ‖Uv.ψ.deriv‖ :=
    h1ZeroGrad_norm_val_le_L_mul_deriv p.hL Uv.ψ
  have ht1 : ((p.κ : ℂ) * ⟪z, Uv.ψ.val⟫_ℂ).re ≤
      (p.κ * p.L / 2) * ‖z‖ ^ 2 + (p.κ * p.L / 2) * ‖Uv.ψ.deriv‖ ^ 2 := by
    have h1 := real_re_mul_inner_le p.hκ.le z Uv.ψ.val
    have h2 := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hψ_poinc (norm_nonneg z)) p.hκ.le
    have h3 : ‖z‖ * ‖Uv.ψ.deriv‖ ≤ (1 / 2) * ‖z‖ ^ 2 + (1 / 2) * ‖Uv.ψ.deriv‖ ^ 2 := by
      nlinarith only [sq_nonneg (‖z‖ - ‖Uv.ψ.deriv‖)]
    have h4 := mul_le_mul_of_nonneg_left h3 (mul_nonneg p.hκ.le p.hL.le)
    linarith only [h1, h2, h4]
  have ht2 : -((p.m : ℂ) * ⟪Uv.θ, Uv.ψ.val⟫_ℂ).re ≤
      (|p.m| * p.L / 2) * ‖Uv.θ‖ ^ 2 + (|p.m| * p.L / 2) * ‖Uv.ψ.deriv‖ ^ 2 := by
    have h1 := neg_abs_real_re_mul_inner_le p.m Uv.θ Uv.ψ.val
    have h2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hψ_poinc (norm_nonneg Uv.θ))
      (abs_nonneg p.m)
    have h3 : ‖Uv.θ‖ * ‖Uv.ψ.deriv‖ ≤ (1 / 2) * ‖Uv.θ‖ ^ 2 + (1 / 2) * ‖Uv.ψ.deriv‖ ^ 2 := by
      nlinarith only [sq_nonneg (‖Uv.θ‖ - ‖Uv.ψ.deriv‖)]
    have h4 := mul_le_mul_of_nonneg_left h3 (mul_nonneg (abs_nonneg p.m) p.hL.le)
    linarith only [h1, h2, h4]
  have ht3 : -((p.ρ₂ : ℂ) * ⟪Uv.Ψ, F.ψ.val⟫_ℂ).re ≤
      p.ρ₂ * (p.L * (Real.sqrt p.b)⁻¹ * (Real.sqrt p.ρ₂)⁻¹) * (‖Uv‖ * ‖F‖) := by
    have h1 := neg_real_re_mul_inner_le p.hρ₂.le Uv.Ψ F.ψ.val
    have h2 := mul_norm_le_const_mul (MemorylessPhaseSpace.norm_Ψ_le Uv)
      (MemorylessPhaseSpace.norm_ψ_val_le F) (norm_nonneg _) (by positivity)
    have h3 := mul_le_mul_of_nonneg_left h2 p.hρ₂.le
    linarith only [h1, h3]
  have ht4 : -((p.ρ₂ : ℂ) * ⟪F.Ψ, Uv.ψ.val⟫_ℂ).re ≤
      p.ρ₂ * (p.L * (Real.sqrt p.b)⁻¹ * (Real.sqrt p.ρ₂)⁻¹) * (‖Uv‖ * ‖F‖) := by
    have h1 := neg_real_re_mul_inner_le p.hρ₂.le F.Ψ Uv.ψ.val
    have h2 := mul_norm_le_const_mul (MemorylessPhaseSpace.norm_Ψ_le F)
      (MemorylessPhaseSpace.norm_ψ_val_le Uv) (norm_nonneg _) (by positivity)
    have h3 := mul_le_mul_of_nonneg_left h2 p.hρ₂.le
    linarith only [h1, h3]
  have hm1 : cψ ≤ M := le_max_left _ _
  have hm2 : cz ≤ M := (le_max_left _ _).trans (le_max_right _ _)
  have hm3 : cθ ≤ M := ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  have hm4 : cF ≤ M := ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  have hM_bd : p.ρ₂ * ‖Uv.Ψ‖ ^ 2 ≤
      M * (‖Uv.ψ.deriv‖ ^ 2 + ‖z‖ ^ 2 + ‖Uv.θ‖ ^ 2 + ‖Uv‖ * ‖F‖) := by
    have h1 := mul_le_mul_of_nonneg_right hm1 (sq_nonneg ‖Uv.ψ.deriv‖)
    have h2 := mul_le_mul_of_nonneg_right hm2 (sq_nonneg ‖z‖)
    have h3 := mul_le_mul_of_nonneg_right hm3 (sq_nonneg ‖Uv.θ‖)
    have h4 := mul_le_mul_of_nonneg_right hm4 (mul_nonneg (norm_nonneg Uv) (norm_nonneg F))
    dsimp only [cψ, cz, cθ, cF] at h1 h2 h3 h4
    linarith only [h_id, ht1, ht2, ht3, ht4, h1, h2, h3, h4]
  have hdiv : p.ρ₂ * (C₁ * (‖Uv.ψ.deriv‖ ^ 2 + ‖z‖ ^ 2 + ‖Uv.θ‖ ^ 2 + ‖Uv‖ * ‖F‖)) =
      M * (‖Uv.ψ.deriv‖ ^ 2 + ‖z‖ ^ 2 + ‖Uv.θ‖ ^ 2 + ‖Uv‖ * ‖F‖) := by
    dsimp only [C₁]; field_simp [p.hρ₂.ne']
  exact le_of_mul_le_mul_left (hdiv ▸ hM_bd) p.hρ₂

/-- Generic deduction of `‖Ψ‖² ≤ ε ‖U‖² + C lam^(2k) ‖F‖²` from a matching `‖ψ_x‖²` estimate. -/
private lemma memoryless_Psi_of_psix_bound (p : BridgeParameters) (k : ℕ) {ε : ℝ} (hε : 0 < ε)
    (hpsix : ∀ {η : ℝ}, 0 < η → ∃ Cψ > 0,
      ∀ (lam : ℝ), max 1 p.σ ≤ |lam| →
      ∀ (U : (memorylessOp p).domain) (F : MemorylessPhaseSpace p),
        ((lam : ℂ) * Complex.I) • (U : MemorylessPhaseSpace p) - memorylessOp p U = F →
        ‖(U : MemorylessPhaseSpace p).ψ.deriv‖ ^ 2 ≤
          η * ‖(U : MemorylessPhaseSpace p)‖ ^ 2 + Cψ * lam ^ (2 * k) * ‖F‖ ^ 2) :
    ∃ C > 0,
      ∀ (lam : ℝ), max 1 p.σ ≤ |lam| →
      ∀ (U : (memorylessOp p).domain) (F : MemorylessPhaseSpace p),
        ((lam : ℂ) * Complex.I) • (U : MemorylessPhaseSpace p) - memorylessOp p U = F →
        ‖(U : MemorylessPhaseSpace p).Ψ‖ ^ 2 ≤
          ε * ‖(U : MemorylessPhaseSpace p)‖ ^ 2 + C * lam ^ (2 * k) * ‖F‖ ^ 2 := by
  obtain ⟨C₁, hC₁, hcore⟩ := memoryless_Psi_core_bound p
  have hε4 : 0 < ε / 4 := by positivity
  have hδ : 0 < ε / (4 * C₁) := by positivity
  obtain ⟨Cψ, hCψ, hψ_bd⟩ := hpsix hδ
  obtain ⟨C₅, hC₅, h5⟩ := memoryless_five_resolvent_estimates p hδ
  let C : ℝ := C₁ * (Cψ + 2 * C₅) + C₁ ^ 2 / (4 * (ε / 4))
  have hC : 0 < C := by dsimp only [C]; positivity
  refine ⟨C, hC, fun lam hlam U F hres ↦ ?_⟩
  have h1_le : 1 ≤ |lam| := (le_max_left 1 p.σ).trans hlam
  have h1_le_2k : 1 ≤ lam ^ (2 * k) := one_le_pow_even_of_one_le_abs h1_le k
  rcases h5 lam h1_le U F hres with ⟨-, hθ, hφψ, -, -⟩
  have hψ := hψ_bd lam hlam U F hres
  have hc := hcore lam U F hres
  have huf := absorb_uf (c := C₁) (δ := ε / 4)
    (NU := ‖(U : MemorylessPhaseSpace p)‖) (NF := ‖F‖) hε4
  have hC₁δ : C₁ * (ε / (4 * C₁)) = ε / 4 := by field_simp [hC₁.ne']
  have hsum3 : C₁ * (‖(U : MemorylessPhaseSpace p).ψ.deriv‖ ^ 2 +
      ‖(U : MemorylessPhaseSpace p).φ.deriv + (U : MemorylessPhaseSpace p).ψ.val‖ ^ 2 +
      ‖(U : MemorylessPhaseSpace p).θ‖ ^ 2) ≤
      (3 * (ε / 4)) * ‖(U : MemorylessPhaseSpace p)‖ ^ 2 +
        (C₁ * Cψ) * lam ^ (2 * k) * ‖F‖ ^ 2 + (C₁ * (2 * C₅)) * ‖F‖ ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_left (by linarith only [hψ, hφψ, hθ] :
      ‖(U : MemorylessPhaseSpace p).ψ.deriv‖ ^ 2 +
        ‖(U : MemorylessPhaseSpace p).φ.deriv + (U : MemorylessPhaseSpace p).ψ.val‖ ^ 2 +
        ‖(U : MemorylessPhaseSpace p).θ‖ ^ 2 ≤
      3 * (ε / (4 * C₁)) * ‖(U : MemorylessPhaseSpace p)‖ ^ 2 +
        Cψ * lam ^ (2 * k) * ‖F‖ ^ 2 + 2 * C₅ * ‖F‖ ^ 2) hC₁.le
    have h2 : C₁ * (3 * (ε / (4 * C₁)) * ‖(U : MemorylessPhaseSpace p)‖ ^ 2) =
        3 * (ε / 4) * ‖(U : MemorylessPhaseSpace p)‖ ^ 2 := by
      calc C₁ * (3 * (ε / (4 * C₁)) * ‖(U : MemorylessPhaseSpace p)‖ ^ 2)
          = 3 * (C₁ * (ε / (4 * C₁))) * ‖(U : MemorylessPhaseSpace p)‖ ^ 2 := by ring
        _ = 3 * (ε / 4) * ‖(U : MemorylessPhaseSpace p)‖ ^ 2 := by rw [hC₁δ]
    linarith only [h1, h2]
  have hF_scale : (C₁ * (2 * C₅) + C₁ ^ 2 / (4 * (ε / 4))) * ‖F‖ ^ 2 ≤
      (C₁ * (2 * C₅) + C₁ ^ 2 / (4 * (ε / 4))) * lam ^ (2 * k) * ‖F‖ ^ 2 := by
    have h := mul_le_mul_of_nonneg_left h1_le_2k
      (by positivity : 0 ≤ C₁ * (2 * C₅) + C₁ ^ 2 / (4 * (ε / 4)))
    have h' := mul_le_mul_of_nonneg_right h (sq_nonneg ‖F‖)
    linarith only [h']
  dsimp only [C]
  linarith only [hc, hsum3, huf, hF_scale]

/-- Rotation-velocity estimate under equal wave speeds (`Lemma 2.16`(i)):
if $\rho_1 / \kappa = \rho_2 / b$, then for every `ε > 0` there exists `C > 0` (independent of
`lam, U, F`) such that `‖Ψ‖² ≤ ε ‖U‖_{H₁}² + C lam⁴ ‖F‖_{H₁}²` whenever `max 1 p.σ ≤ |lam|`. -/
theorem memoryless_estimate_Psi_equalSpeeds (p : BridgeParameters) (heq : p.equalWaveSpeeds)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C > 0,
      ∀ (lam : ℝ), max 1 p.σ ≤ |lam| →
      ∀ (U : (memorylessOp p).domain) (F : MemorylessPhaseSpace p),
        ((lam : ℂ) * Complex.I) • (U : MemorylessPhaseSpace p) - memorylessOp p U = F →
        ‖(U : MemorylessPhaseSpace p).Ψ‖ ^ 2 ≤
          ε * ‖(U : MemorylessPhaseSpace p)‖ ^ 2 + C * lam ^ 4 * ‖F‖ ^ 2 :=
  memoryless_Psi_of_psix_bound p 2 hε (fun hη ↦ memoryless_estimate_psix_equalSpeeds p heq hη)

/-- Rotation-velocity estimate under distinct wave speeds (`Lemma 2.16`(ii)):
if $\rho_1 / \kappa \ne \rho_2 / b$, then for every `ε > 0` there exists `C > 0` (independent of
`lam, U, F`) such that `‖Ψ‖² ≤ ε ‖U‖_{H₁}² + C lam⁸ ‖F‖_{H₁}²` whenever `max 1 p.σ ≤ |lam|`. -/
theorem memoryless_estimate_Psi_unequalSpeeds (p : BridgeParameters) (hne : ¬ p.equalWaveSpeeds)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C > 0,
      ∀ (lam : ℝ), max 1 p.σ ≤ |lam| →
      ∀ (U : (memorylessOp p).domain) (F : MemorylessPhaseSpace p),
        ((lam : ℂ) * Complex.I) • (U : MemorylessPhaseSpace p) - memorylessOp p U = F →
        ‖(U : MemorylessPhaseSpace p).Ψ‖ ^ 2 ≤
          ε * ‖(U : MemorylessPhaseSpace p)‖ ^ 2 + C * lam ^ 8 * ‖F‖ ^ 2 :=
  memoryless_Psi_of_psix_bound p 4 hε (fun hη ↦ memoryless_estimate_psix_unequalSpeeds p hne hη)

end RotationVelocityEstimate

/-! ### 5. Resolvent Bounds and Polynomial Stability -/

section MainTheorem

/-- Generic assembly of the full-energy resolvent bound `‖U‖ ≤ C |lam|^k ‖F‖` from the shared
dissipation/five-component estimates and `O(lam^(2k))` bounds on `ψ_x` and `Ψ`. -/
private lemma memoryless_resolvent_bound_of_psix_Psi (p : BridgeParameters) (k : ℕ)
    (hpsix : ∀ {ε : ℝ}, 0 < ε → ∃ Cψ > 0,
      ∀ (lam : ℝ), max 1 p.σ ≤ |lam| →
      ∀ (U : (memorylessOp p).domain) (F : MemorylessPhaseSpace p),
        ((lam : ℂ) * Complex.I) • (U : MemorylessPhaseSpace p) - memorylessOp p U = F →
        ‖(U : MemorylessPhaseSpace p).ψ.deriv‖ ^ 2 ≤
          ε * ‖(U : MemorylessPhaseSpace p)‖ ^ 2 + Cψ * lam ^ (2 * k) * ‖F‖ ^ 2)
    (hPsi : ∀ {ε : ℝ}, 0 < ε → ∃ CΨ > 0,
      ∀ (lam : ℝ), max 1 p.σ ≤ |lam| →
      ∀ (U : (memorylessOp p).domain) (F : MemorylessPhaseSpace p),
        ((lam : ℂ) * Complex.I) • (U : MemorylessPhaseSpace p) - memorylessOp p U = F →
        ‖(U : MemorylessPhaseSpace p).Ψ‖ ^ 2 ≤
          ε * ‖(U : MemorylessPhaseSpace p)‖ ^ 2 + CΨ * lam ^ (2 * k) * ‖F‖ ^ 2) :
    ∃ C > 0,
      ∀ (lam : ℝ), max 1 p.σ ≤ |lam| →
      ∀ (U : (memorylessOp p).domain) (F : MemorylessPhaseSpace p),
        ((lam : ℂ) * Complex.I) • (U : MemorylessPhaseSpace p) - memorylessOp p U = F →
        ‖(U : MemorylessPhaseSpace p)‖ ≤ C * |lam| ^ k * ‖F‖ := by
  let S_w : ℝ := p.α + p.ρ₁ + p.ρ₂ + p.b + p.β + p.κ + p.ρ₃
  have hSw : 0 < S_w := by
    have := p.hα; have := p.hρ₁; have := p.hρ₂; have := p.hb
    have := p.hβ; have := p.hκ; have := p.hρ₃; dsimp only [S_w]; positivity
  let ε : ℝ := 1 / (4 * S_w)
  have hε : 0 < ε := by dsimp only [ε]; positivity
  obtain ⟨C₅, hC₅, h5⟩ := memoryless_five_resolvent_estimates p hε
  obtain ⟨Cψ, hCψ, hψ_bd⟩ := hpsix hε
  obtain ⟨CΨ, hCΨ, hΨ_bd⟩ := hPsi hε
  let D_diss : ℝ := p.ρ * p.γ⁻¹ + p.τ * p.σ⁻¹
  let C_sq : ℝ := 2 * (D_diss ^ 2 + (p.α + p.ρ₁ + p.β + p.κ + p.ρ₃) * C₅ + p.b * Cψ + p.ρ₂ * CΨ)
  have hC_sq : 0 < C_sq := by
    have := p.hρ; have := p.hγ; have := p.hτ; have := p.hσ; have := p.hα; have := p.hρ₁
    have := p.hβ; have := p.hκ; have := p.hρ₃; have := p.hb; have := p.hρ₂
    dsimp only [C_sq, D_diss]; positivity
  refine ⟨Real.sqrt C_sq, Real.sqrt_pos.mpr hC_sq, fun lam hlam U F hres ↦ ?_⟩
  have h1_le : 1 ≤ |lam| := (le_max_left 1 p.σ).trans hlam
  have h1_le_2k : 1 ≤ lam ^ (2 * k) := one_le_pow_even_of_one_le_abs h1_le k
  let Uv := (U : MemorylessPhaseSpace p)
  have hv := mul_le_mul_of_nonneg_left (memoryless_estimate_v p lam U F hres) p.hρ.le
  have hq := mul_le_mul_of_nonneg_left (memoryless_estimate_q p lam U F hres) p.hτ.le
  rcases h5 lam h1_le U F hres with ⟨hux, hθ, hφψ, hφu, hΦ⟩
  have hψ := hψ_bd lam hlam U F hres
  have hΨ := hΨ_bd lam hlam U F hres
  have hdiss_uf : p.ρ * ‖(Uv.v : L2Interval p.L)‖ ^ 2 + p.τ * ‖Uv.q‖ ^ 2 ≤
      (1 / 4) * ‖Uv‖ ^ 2 + D_diss ^ 2 * ‖F‖ ^ 2 := by
    have h1 : p.ρ * ‖(Uv.v : L2Interval p.L)‖ ^ 2 + p.τ * ‖Uv.q‖ ^ 2 ≤
        D_diss * (‖Uv‖ * ‖F‖) := by dsimp only [D_diss, Uv]; linarith only [hv, hq]
    have hy := absorb_uf (c := D_diss) (δ := 1 / 4) (NU := ‖Uv‖) (NF := ‖F‖) (by norm_num)
    have h4 : D_diss ^ 2 / (4 * (1 / 4 : ℝ)) = D_diss ^ 2 := by norm_num
    rw [h4] at hy
    linarith only [h1, hy]
  have hnorm_sq := MemorylessPhaseSpace.norm_sq_eq p Uv
  have hSwε : S_w * ε = 1 / 4 := by dsimp only [ε]; field_simp [hSw.ne']
  have h7 : p.α * ‖Uv.u.deriv‖ ^ 2 + p.ρ₁ * ‖(Uv.Φ : L2Interval p.L)‖ ^ 2 +
      p.ρ₂ * ‖Uv.Ψ‖ ^ 2 + p.b * ‖Uv.ψ.deriv‖ ^ 2 + p.β * ‖Uv.φ.val - Uv.u.val‖ ^ 2 +
      p.κ * ‖Uv.φ.deriv + Uv.ψ.val‖ ^ 2 + p.ρ₃ * ‖Uv.θ‖ ^ 2 ≤
      (1 / 4) * ‖Uv‖ ^ 2 + (p.α + p.ρ₁ + p.β + p.κ + p.ρ₃) * C₅ * ‖F‖ ^ 2 +
        (p.b * Cψ + p.ρ₂ * CΨ) * lam ^ (2 * k) * ‖F‖ ^ 2 := by
    have w1 := mul_le_mul_of_nonneg_left hux p.hα.le
    have w2 := mul_le_mul_of_nonneg_left hΦ p.hρ₁.le
    have w3 := mul_le_mul_of_nonneg_left hΨ p.hρ₂.le
    have w4 := mul_le_mul_of_nonneg_left hψ p.hb.le
    have w5 := mul_le_mul_of_nonneg_left hφu p.hβ.le
    have w6 := mul_le_mul_of_nonneg_left hφψ p.hκ.le
    have w7 := mul_le_mul_of_nonneg_left hθ p.hρ₃.le
    have hcoeff_U : (p.α + p.ρ₁ + p.ρ₂ + p.b + p.β + p.κ + p.ρ₃) * ε * ‖Uv‖ ^ 2 =
        (1 / 4) * ‖Uv‖ ^ 2 := by
      change S_w * ε * ‖Uv‖ ^ 2 = (1 / 4) * ‖Uv‖ ^ 2
      rw [hSwε]
    linarith only [w1, w2, w3, w4, w5, w6, w7, hcoeff_U]
  have hF_scale : (D_diss ^ 2 + (p.α + p.ρ₁ + p.β + p.κ + p.ρ₃) * C₅) * ‖F‖ ^ 2 ≤
      (D_diss ^ 2 + (p.α + p.ρ₁ + p.β + p.κ + p.ρ₃) * C₅) * lam ^ (2 * k) * ‖F‖ ^ 2 := by
    have h := mul_le_mul_of_nonneg_left h1_le_2k
      (by have := p.hα; have := p.hρ₁; have := p.hβ; have := p.hκ; have := p.hρ₃; positivity :
        0 ≤ D_diss ^ 2 + (p.α + p.ρ₁ + p.β + p.κ + p.ρ₃) * C₅)
    have h' := mul_le_mul_of_nonneg_right h (sq_nonneg ‖F‖)
    linarith only [h']
  have hsq : ‖Uv‖ ^ 2 ≤ (Real.sqrt C_sq * |lam| ^ k * ‖F‖) ^ 2 := by
    have h1 : (1 / 2) * ‖Uv‖ ^ 2 ≤ (C_sq / 2) * lam ^ (2 * k) * ‖F‖ ^ 2 := by
      dsimp only [C_sq]; linarith only [hnorm_sq, hdiss_uf, h7, hF_scale]
    have h2 : (Real.sqrt C_sq * |lam| ^ k * ‖F‖) ^ 2 = C_sq * lam ^ (2 * k) * ‖F‖ ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt hC_sq.le, ← pow_mul, mul_comm k 2, pow_mul, sq_abs,
        ← pow_mul]
    linarith only [h1, h2]
  exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) hsq

/-- High-frequency imaginary-axis resolvent bound under equal wave speeds
(`Theorem 2.2`, Case 1): `‖U‖_{H₁} ≤ C |lam|² ‖F‖_{H₁}` for
`max 1 p.σ ≤ |lam|`. -/
theorem memoryless_resolvent_bound_equalSpeeds (p : BridgeParameters) (heq : p.equalWaveSpeeds) :
    ∃ C > 0,
      ∀ (lam : ℝ), max 1 p.σ ≤ |lam| →
      ∀ (U : (memorylessOp p).domain) (F : MemorylessPhaseSpace p),
        ((lam : ℂ) * Complex.I) • (U : MemorylessPhaseSpace p) - memorylessOp p U = F →
        ‖(U : MemorylessPhaseSpace p)‖ ≤ C * |lam| ^ 2 * ‖F‖ :=
  memoryless_resolvent_bound_of_psix_Psi p 2
    (fun hε ↦ memoryless_estimate_psix_equalSpeeds p heq hε)
    (fun hε ↦ memoryless_estimate_Psi_equalSpeeds p heq hε)

/-- High-frequency imaginary-axis resolvent bound under distinct wave speeds
(`Theorem 2.2`, Case 2): `‖U‖_{H₁} ≤ C |lam|⁴ ‖F‖_{H₁}` for
`max 1 p.σ ≤ |lam|`. -/
theorem memoryless_resolvent_bound_unequalSpeeds (p : BridgeParameters)
    (hne : ¬ p.equalWaveSpeeds) :
    ∃ C > 0,
      ∀ (lam : ℝ), max 1 p.σ ≤ |lam| →
      ∀ (U : (memorylessOp p).domain) (F : MemorylessPhaseSpace p),
        ((lam : ℂ) * Complex.I) • (U : MemorylessPhaseSpace p) - memorylessOp p U = F →
        ‖(U : MemorylessPhaseSpace p)‖ ≤ C * |lam| ^ 4 * ‖F‖ :=
  memoryless_resolvent_bound_of_psix_Psi p 4
    (fun hε ↦ memoryless_estimate_psix_unequalSpeeds p hne hε)
    (fun hε ↦ memoryless_estimate_Psi_unequalSpeeds p hne hε)

/-- Bridge from a high-frequency resolvent bound `‖U‖ ≤ C |lam|^k ‖F‖` (`k ≥ 1`) to
Borichev--Tomilov polynomial stability of order `1 / k` for `memorylessSemigroup p`. -/
private lemma memoryless_isPolynomiallyStable_of_resolvent_bound (p : BridgeParameters)
    (k : ℕ) (hk : 0 < k)
    (hres_bd : ∃ C > 0,
      ∀ (lam : ℝ), max 1 p.σ ≤ |lam| →
      ∀ (U : (memorylessOp p).domain) (F : MemorylessPhaseSpace p),
        ((lam : ℂ) * Complex.I) • (U : MemorylessPhaseSpace p) - memorylessOp p U = F →
        ‖(U : MemorylessPhaseSpace p)‖ ≤ C * |lam| ^ k * ‖F‖) :
    (memorylessSemigroup p).toStronglyContinuousSemigroup.IsPolynomiallyStableOfOrder
      (1 / (k : ℝ)) := by
  obtain ⟨C, hC, hbd⟩ := hres_bd
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hS := memorylessSemigroup_isComplexLinear p
  have hcgen := memorylessSemigroup_complexGenerator p
  refine (memorylessSemigroup p).isPolynomiallyStableOfOrder_of_large_imag_resolvent_bound
    hS (one_div_pos.mpr hk_pos)
    (fun ω ↦ by rw [hcgen]; exact imag_mem_resolventSet_memorylessOp p ω)
    (R₀ := max 1 p.σ) (C := C) (le_trans zero_le_one (le_max_left 1 p.σ)) hC fun ω hω U ↦ ?_
  have hU_mem : (U : MemorylessPhaseSpace p) ∈ (memorylessOp p).domain := by
    have hdom :
        ((memorylessSemigroup p).toStronglyContinuousSemigroup.complexGenerator hS).domain =
          (memorylessOp p).domain := by rw [hcgen]
    rw [← hdom]; exact U.2
  have hcgen_val : (memorylessSemigroup p).toStronglyContinuousSemigroup.complexGenerator hS U =
      memorylessOp p ⟨(U : MemorylessPhaseSpace p), hU_mem⟩ :=
    LinearPMap.congr_fun hcgen U.2 hU_mem
  rw [hcgen_val, one_div_one_div, Real.rpow_natCast]
  exact hbd ω hω ⟨(U : MemorylessPhaseSpace p), hU_mem⟩ _ rfl

/-- **Polynomial stability under equal wave speeds** (`Theorem 2.2`(i)):
when $\rho_1 / \kappa = \rho_2 / b$, the memoryless thermoelastic suspension bridge semigroup
`memorylessSemigroup p` is polynomially stable of order $1 / 2$. -/
theorem polynomialStability_memoryless_equalSpeeds (p : BridgeParameters)
    (heq : p.equalWaveSpeeds) :
    (memorylessSemigroup p).toStronglyContinuousSemigroup.IsPolynomiallyStableOfOrder (1 / 2) := by
  simpa only [Nat.cast_ofNat] using
    memoryless_isPolynomiallyStable_of_resolvent_bound p 2 (by norm_num)
      (memoryless_resolvent_bound_equalSpeeds p heq)

/-- **Polynomial stability under distinct wave speeds** (`Theorem 2.2`(ii)):
when $\rho_1 / \kappa \ne \rho_2 / b$, the memoryless thermoelastic suspension bridge semigroup
`memorylessSemigroup p` is polynomially stable of order $1 / 4$. -/
theorem polynomialStability_memoryless_unequalSpeeds (p : BridgeParameters)
    (hne : ¬ p.equalWaveSpeeds) :
    (memorylessSemigroup p).toStronglyContinuousSemigroup.IsPolynomiallyStableOfOrder (1 / 4) := by
  simpa only [Nat.cast_ofNat] using
    memoryless_isPolynomiallyStable_of_resolvent_bound p 4 (by norm_num)
      (memoryless_resolvent_bound_unequalSpeeds p hne)

/-- Conversion from `IsPolynomiallyStableOfOrder α` to the explicit $C / t^\alpha$ domain-norm
decay estimate on `(memorylessOp p).domain`. -/
private lemma memoryless_decay_of_isPolynomiallyStableOfOrder (p : BridgeParameters) {α : ℝ}
    (hpoly : (memorylessSemigroup p).toStronglyContinuousSemigroup.IsPolynomiallyStableOfOrder α) :
    ∃ C > 0,
      ∀ t : ℝ, 0 < t →
      ∀ U₀ : (memorylessOp p).domain,
        ‖(memorylessSemigroup p).toStronglyContinuousSemigroup.realOperator t
            (U₀ : MemorylessPhaseSpace p)‖ ≤
          (C / t ^ α) * ‖memorylessOp p U₀‖ := by
  rcases hpoly with ⟨-, hα, C, hC⟩
  let C' : ℝ := max C 1
  have hC'_pos : 0 < C' := lt_of_lt_of_le zero_lt_one (le_max_right C 1)
  refine ⟨C', hC'_pos, fun t ht U₀ ↦ ?_⟩
  let S := (memorylessSemigroup p).toStronglyContinuousSemigroup
  have hmem : (U₀ : MemorylessPhaseSpace p) ∈ S.generator.domain := by
    rw [memorylessSemigroup_generator p, LinearPMap.mem_restrictScalars_domain]
    exact U₀.2
  have hgen_eq : S.generator ⟨(U₀ : MemorylessPhaseSpace p), hmem⟩ = memorylessOp p U₀ :=
    LinearPMap.congr_fun_restrictScalars ℝ (memorylessSemigroup_generator p) hmem U₀.2
  have h1 := hC t ht.le ⟨(U₀ : MemorylessPhaseSpace p), hmem⟩
  rw [hgen_eq] at h1
  have hpow : (1 + t) ^ (-α) ≤ (t ^ α)⁻¹ := by
    rw [← Real.rpow_neg ht.le]
    exact Real.rpow_le_rpow_of_nonpos ht (by linarith only) (neg_nonpos.mpr hα.le)
  have hcoeff : C * (1 + t) ^ (-α) ≤ C' / t ^ α := by
    rw [div_eq_mul_inv]
    calc C * (1 + t) ^ (-α)
        ≤ C' * (1 + t) ^ (-α) :=
          mul_le_mul_of_nonneg_right (le_max_left C 1) (Real.rpow_nonneg (by linarith only [ht]) _)
      _ ≤ C' * (t ^ α)⁻¹ := mul_le_mul_of_nonneg_left hpow hC'_pos.le
  exact h1.trans (mul_le_mul_of_nonneg_right hcoeff (norm_nonneg _))

/-- Explicit $t^{-1/2}$ orbit decay corollary (`Theorem 2.2`(i)):
under equal wave speeds $\rho_1 / \kappa = \rho_2 / b$, there exists `C > 0` such that
`‖e^{t A₁} U₀‖ ≤ (C / t^(1/2)) ‖A₁ U₀‖` for all `t > 0` and `U₀ ∈ D(A₁)`. -/
theorem polynomialStability_memoryless_decay_equalSpeeds (p : BridgeParameters)
    (heq : p.equalWaveSpeeds) :
    ∃ C > 0,
      ∀ t : ℝ, 0 < t →
      ∀ U₀ : (memorylessOp p).domain,
        ‖(memorylessSemigroup p).toStronglyContinuousSemigroup.realOperator t
            (U₀ : MemorylessPhaseSpace p)‖ ≤
          (C / t ^ (1 / 2 : ℝ)) * ‖memorylessOp p U₀‖ :=
  memoryless_decay_of_isPolynomiallyStableOfOrder p
    (polynomialStability_memoryless_equalSpeeds p heq)

/-- Explicit $t^{-1/4}$ orbit decay corollary (`Theorem 2.2`(ii)):
under distinct wave speeds $\rho_1 / \kappa \ne \rho_2 / b$, there exists `C > 0` such that
`‖e^{t A₁} U₀‖ ≤ (C / t^(1/4)) ‖A₁ U₀‖` for all `t > 0` and `U₀ ∈ D(A₁)`. -/
theorem polynomialStability_memoryless_decay_unequalSpeeds (p : BridgeParameters)
    (hne : ¬ p.equalWaveSpeeds) :
    ∃ C > 0,
      ∀ t : ℝ, 0 < t →
      ∀ U₀ : (memorylessOp p).domain,
        ‖(memorylessSemigroup p).toStronglyContinuousSemigroup.realOperator t
            (U₀ : MemorylessPhaseSpace p)‖ ≤
          (C / t ^ (1 / 4 : ℝ)) * ‖memorylessOp p U₀‖ :=
  memoryless_decay_of_isPolynomiallyStableOfOrder p
    (polynomialStability_memoryless_unequalSpeeds p hne)

/-- Non-vacuous witness for `Theorem 2.2`(i) on the equal-wave-speed parameter
set `BridgeParameters.unitEqualSpeeds`. -/
theorem polynomialStability_memoryless_witness_equalSpeeds :
    let p := BridgeParameters.unitEqualSpeeds
    (memorylessSemigroup p).toStronglyContinuousSemigroup.IsPolynomiallyStableOfOrder (1 / 2) ∧
      ∃ C > 0, ∀ t : ℝ, 0 < t →
      ∀ U₀ : (memorylessOp p).domain,
        ‖(memorylessSemigroup p).toStronglyContinuousSemigroup.realOperator t
            (U₀ : MemorylessPhaseSpace p)‖ ≤
          (C / t ^ (1 / 2 : ℝ)) * ‖memorylessOp p U₀‖ :=
  ⟨polynomialStability_memoryless_equalSpeeds BridgeParameters.unitEqualSpeeds
      BridgeParameters.unitEqualSpeeds_equalWaveSpeeds,
    polynomialStability_memoryless_decay_equalSpeeds BridgeParameters.unitEqualSpeeds
      BridgeParameters.unitEqualSpeeds_equalWaveSpeeds⟩

/-- Non-vacuous witness for `Theorem 2.2`(ii) on the unequal-wave-speed parameter
set `BridgeParameters.unequalChi0NeChi1Zero`. -/
theorem polynomialStability_memoryless_witness_unequalSpeeds :
    let p := BridgeParameters.unequalChi0NeChi1Zero
    (memorylessSemigroup p).toStronglyContinuousSemigroup.IsPolynomiallyStableOfOrder (1 / 4) ∧
      ∃ C > 0, ∀ t : ℝ, 0 < t →
      ∀ U₀ : (memorylessOp p).domain,
        ‖(memorylessSemigroup p).toStronglyContinuousSemigroup.realOperator t
            (U₀ : MemorylessPhaseSpace p)‖ ≤
          (C / t ^ (1 / 4 : ℝ)) * ‖memorylessOp p U₀‖ :=
  ⟨polynomialStability_memoryless_unequalSpeeds BridgeParameters.unequalChi0NeChi1Zero
      BridgeParameters.unequalChi0NeChi1Zero_not_equalWaveSpeeds,
    polynomialStability_memoryless_decay_unequalSpeeds BridgeParameters.unequalChi0NeChi1Zero
      BridgeParameters.unequalChi0NeChi1Zero_not_equalWaveSpeeds⟩

end MainTheorem

end Papers.arxiv_2606_12786

end
