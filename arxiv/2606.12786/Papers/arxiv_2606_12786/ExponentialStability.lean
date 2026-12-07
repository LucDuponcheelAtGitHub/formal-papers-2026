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

public import Papers.arxiv_2606_12786.MemoryImagAxis

import PaperLib.Analysis.PDE.PastHistory.Energy
import Papers.arxiv_2606_12786.MemorylessCoreEstimates
import TauCeti.Analysis.Semigroups.GrowthBound

/-!
# Exponential Stability of the Viscoelastic Suspension Bridge System

This module formalizes Section 3.2, Step 2 and `Theorem 3.3` of
`arXiv:2606.12786`, proving uniform boundedness of $(i\lambda I - \mathcal{A}_2)^{-1}$ along
the imaginary axis and uniform exponential stability of the viscoelastic ($\delta = 1$)
thermoelastic suspension bridge $C_0$-contraction semigroup $\{e^{t\mathcal{A}_2}\}_{t \ge 0}$ on
$\mathcal{H}_2$:

1. **Dissipation bounds**: `memory_estimate_v`,
   `memory_estimate_q`, `memory_estimate_neg_g'_eta`, `memory_estimate_g'_eta`,
   `memory_estimate_eta` (valid for every `mk : MemoryKernel p` and every `lam : ℝ`).
2. **Five shared resolvent bounds**: `memory_five_resolvent_estimates`,
   instantiating `shared_five_resolvent_estimates` on `MemoryPhaseSpace p mk` for `1 ≤ |lam|`.
3. **Angular velocity bound**: `memory_estimate_Psi`, proved under
   the sharp repaired hypothesis `hb₀ : 0 < mk.b₀` by testing eq. (6) against $\Psi$, multiplying
   by $b_0$, and pairing eqs. (5) and (9) with
   `norm_inner_pastHistoryConstCLM_le_pastHistoryPrimitive`.
4. **Rotation gradient bound**: `memory_estimate_psix`, proved by
   substituting $\Psi_x = i\lambda \psi_x - f_{5x}$ into the tested eq. (6) and combining with
   `memory_five_resolvent_estimates` and `memory_estimate_Psi`.
5. **Uniform resolvent bound and exponential stability**:
   `memory_resolvent_uniform_bound`, `exponentialStability_memory` (via Gearhart--Prüss
   `ContractionSemigroup.isUniformlyExponentiallyStable_of_large_imag_resolvent_bound` and
   `imag_mem_resolventSet_memoryOp`), `exponentialStability_memory_opNorm`, and the non-vacuity
   witness `exponentialStability_memory_unitWitness`.

## Main declarations

- `memory_estimate_v`, `memory_estimate_q`, `memory_estimate_neg_g'_eta`,
  `memory_estimate_g'_eta`, `memory_estimate_eta`
- `memory_five_resolvent_estimates`
- `memory_estimate_Psi`, `memory_estimate_psix`
- `memory_resolvent_uniform_bound`
- `exponentialStability_memory`, `exponentialStability_memory_opNorm`,
  `exponentialStability_memory_unitWitness`

## Source correspondence

* `Suspension-Bridge-Cattaneo-Heat3.tex` (`arXiv:2606.12786v2`):
  - `Lemma 3.13` (L1430–1447): `memory_estimate_v`, `memory_estimate_q`,
    `memory_estimate_neg_g'_eta`, `memory_estimate_g'_eta`, `memory_estimate_eta`.
  - `Lemma 3.14` (L1451–1457): `memory_five_resolvent_estimates`.
  - `Lemma 3.15` (L1459–1500, repaired with `0 < mk.b₀`): `memory_estimate_Psi`.
  - `Lemma 3.16` (L1502–1520, repaired with `0 < mk.b₀`): `memory_estimate_psix`.
  - Step 2 uniform resolvent bound (L1522): `memory_resolvent_uniform_bound`.
  - `Theorem 3.3` (L1128–1134, L1524–1526, sentence 1 repaired with `0 < mk.b₀`):
    `exponentialStability_memory`, `exponentialStability_memory_opNorm`,
    `exponentialStability_memory_unitWitness`.

## Formalization notes

* `Assumption 3.1` (L1033–1039) requires only $g \ge 0$ and
  $b - b_0 > 0$, permitting the degenerate zero kernel $g \equiv 0$ ($b_0 = 0$). In
  `Lemma 3.15` (L1473), dividing by $b_0$ requires $b_0 > 0$,
  and `Theorem 3.3` fails when $g \equiv 0$ (witnessed by
  `MemoryKernel.zeroKernel` in `ErrataCounterexamples.lean`). `memory_estimate_Psi`,
  `memory_estimate_psix`, `memory_resolvent_uniform_bound`, `exponentialStability_memory`, and
  `exponentialStability_memory_opNorm` state and prove the sharp repaired results under
  `hb₀ : 0 < mk.b₀` (equivalently `0 < mk.g 0`).
* The second sentence of `Theorem 3.3` (L1133, L1525) additionally
  claims that the decay rate can be taken as $\beta = \min\{\gamma, \sigma, \kappa_1/2\} / C$
  with $C > 0$ depending only on the structural parameters. This rate formula fails even under
  `0 < mk.b₀` (in fact on `BridgeParameters.unitEqualSpeeds` with fixed `b₀ = 3 / 4` and
  `κ₁ → ∞`, where Fourier-mode eigenvalues satisfy $\mathrm{Re}(z) \to 0^-$ while
  $\min\{\gamma, \sigma, \kappa_1/2\} = 1$ stays constant), and is formally refuted in
  `RateFormulaCounterexample.lean` (`counterexample_exponentialStability_rate_formula` and
  `counterexample_exponentialStability_rate_formula_unitEqualSpeeds`).
-/

public section

noncomputable section

open Filter MeasureTheory Set TopologicalSpace TauCeti
open scoped ComplexInnerProductSpace InnerProductSpace NNReal Topology

namespace Papers.arxiv_2606_12786

open scoped H1ZeroGrad H1ZeroMeanGrad MemorylessPhaseSpace H1ZeroSpace MemoryPhaseSpace

/-! ### 1. Private Algebraic, Inner-Product, and Past-History Helpers -/

section Helpers

private lemma exp_young_mul {a b δ : ℝ} (hδ : 0 < δ) :
    a * b ≤ δ * a ^ 2 + (1 / (4 * δ)) * b ^ 2 := by
  have hsq : 0 ≤ (2 * δ * a - b) ^ 2 := sq_nonneg _
  have h4 : 0 < 4 * δ := by positivity
  have hmul : 4 * δ * (a * b) ≤ 4 * δ * (δ * a ^ 2 + (1 / (4 * δ)) * b ^ 2) := by
    have h1 : 4 * δ * (δ * a ^ 2 + (1 / (4 * δ)) * b ^ 2) = 4 * δ ^ 2 * a ^ 2 + b ^ 2 := by
      field_simp [h4.ne']
    nlinarith only [hsq, h1]
  exact le_of_mul_le_mul_left hmul h4

private lemma exp_absorb_uf {c δ NU NF : ℝ} (hδ : 0 < δ) :
    c * (NU * NF) ≤ δ * NU ^ 2 + (c ^ 2 / (4 * δ)) * NF ^ 2 := by
  have hy := exp_young_mul (a := NU) (b := c * NF) hδ
  have h1 : NU * (c * NF) = c * (NU * NF) := by ring
  have h2 : (1 / (4 * δ)) * (c * NF) ^ 2 = (c ^ 2 / (4 * δ)) * NF ^ 2 := by field_simp [hδ.ne']
  linarith only [hy, h1, h2]

private lemma exp_absorb_diss_prod {c B K δ NU NF X Y : ℝ}
    (hc : 0 ≤ c) (hδ : 0 < δ) (hX : 0 ≤ X)
    (hX_sq : X ^ 2 ≤ B * (NU * NF)) (hY_le : Y ≤ K * NU) :
    c * (X * Y) ≤
      δ * NU ^ 2 + ((c ^ 2 * K ^ 2 * B) ^ 2 / (8 * δ ^ 3)) * NF ^ 2 := by
  have hδ2 : 0 < δ / 2 := by positivity
  have hXY : c * (X * Y) ≤ NU * (c * K * X) := by
    have h1 := mul_le_mul_of_nonneg_left hY_le hX
    have h2 := mul_le_mul_of_nonneg_left h1 hc
    linarith only [h2]
  have hy := exp_young_mul (a := NU) (b := c * K * X) hδ2
  have h3 : (1 / (4 * (δ / 2))) * (c * K * X) ^ 2 = (c ^ 2 * K ^ 2 / (2 * δ)) * X ^ 2 := by
    field_simp [hδ.ne']; ring
  have h4 := mul_le_mul_of_nonneg_left hX_sq (by positivity : 0 ≤ c ^ 2 * K ^ 2 / (2 * δ))
  have h5 : (c ^ 2 * K ^ 2 / (2 * δ)) * (B * (NU * NF)) =
      (c ^ 2 * K ^ 2 * B / (2 * δ)) * (NU * NF) := by field_simp [hδ.ne']
  have h6 := exp_absorb_uf (c := c ^ 2 * K ^ 2 * B / (2 * δ)) (NU := NU) (NF := NF) hδ2
  have h7 : (c ^ 2 * K ^ 2 * B / (2 * δ)) ^ 2 / (4 * (δ / 2)) =
      (c ^ 2 * K ^ 2 * B) ^ 2 / (8 * δ ^ 3) := by field_simp [hδ.ne']; ring
  rw [h7] at h6
  linarith only [hXY, hy, h3, h4, h5, h6]

private lemma exp_absorb_eps_prod {c K ε₁ C₁ δ NU NF X Y : ℝ}
    (hc : 0 ≤ c) (hδ : 0 < δ) (hX : 0 ≤ X)
    (hX_sq : X ^ 2 ≤ ε₁ * NU ^ 2 + C₁ * NF ^ 2) (hY_le : Y ≤ K * NU) :
    c * (X * Y) ≤
      (δ + c ^ 2 * K ^ 2 * ε₁ / (4 * δ)) * NU ^ 2 +
        (c ^ 2 * K ^ 2 * C₁ / (4 * δ)) * NF ^ 2 := by
  have hXY : c * (X * Y) ≤ NU * (c * K * X) := by
    have h1 := mul_le_mul_of_nonneg_left hY_le hX
    have h2 := mul_le_mul_of_nonneg_left h1 hc
    linarith only [h2]
  have hy := exp_young_mul (a := NU) (b := c * K * X) hδ
  have h3 : (1 / (4 * δ)) * (c * K * X) ^ 2 = (c ^ 2 * K ^ 2 / (4 * δ)) * X ^ 2 := by
    field_simp [hδ.ne']
  have h4 := mul_le_mul_of_nonneg_left hX_sq (by positivity : 0 ≤ c ^ 2 * K ^ 2 / (4 * δ))
  have h5 : (c ^ 2 * K ^ 2 / (4 * δ)) * (ε₁ * NU ^ 2 + C₁ * NF ^ 2) =
      (c ^ 2 * K ^ 2 * ε₁ / (4 * δ)) * NU ^ 2 + (c ^ 2 * K ^ 2 * C₁ / (4 * δ)) * NF ^ 2 := by
    field_simp [hδ.ne']
  linarith only [hXY, hy, h3, h4, h5]

private lemma exp_re_inner_smul_I_self {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (lam : ℝ) (x : E) : (⟪((lam : ℂ) * Complex.I) • x, x⟫_ℂ).re = 0 := by
  have him : (⟪x, x⟫_ℂ).im = 0 := by
    rw [← RCLike.im_eq_complex_im]
    exact inner_self_im x
  rw [inner_smul_left, map_mul, Complex.conj_ofReal, Complex.conj_I, Complex.mul_re,
    Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.neg_re,
    Complex.neg_im, Complex.I_re, Complex.I_im, him]
  ring

private lemma exp_inner_self_eq_ofReal_norm_sq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (x : E) : ⟪x, x⟫_ℂ = ((‖x‖ ^ 2 : ℝ) : ℂ) := by
  rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ) x, RCLike.ofReal_eq_complex_ofReal, Complex.ofReal_pow]

private lemma exp_ibp_w12_zeroGrad {L : ℝ} (u : H1Interval L) (v : H1ZeroGrad L) :
    ⟪W12Complex.deriv u, v.val⟫_ℂ = -⟪W12Complex.value u, v.deriv⟫_ℂ := by
  simpa only [← H1ZeroGrad.val_def, ← H1ZeroGrad.deriv_def] using
    W12Complex.inner_deriv_value_eq_neg_of_mem_w12ZeroSubmodule_right u v.toW12.2

private lemma exp_integral_neg_g'_nonneg {p : BridgeParameters} {mk : MemoryKernel p}
    (U : (memoryOp p mk).domain) :
    0 ≤ ∫ s in Ioi (0 : ℝ), (-mk.g' s) * ‖(U : MemoryPhaseSpace p mk).η s‖ ^ 2 :=
  setIntegral_nonneg measurableSet_Ioi fun _ hs ↦
    mul_nonneg (neg_nonneg.mpr (mk.hg.deriv_nonpos hs)) (sq_nonneg _)

private lemma exp_inner_pastHistoryConstCLM_const {p : BridgeParameters} {mk : MemoryKernel p}
    (u v : H1ZeroSpace p) :
    ⟪pastHistoryConstCLM mk.hg.integrableOn u, pastHistoryConstCLM mk.hg.integrableOn v⟫_ℂ =
      (mk.b₀ : ℂ) * ⟪u, v⟫_ℂ := by
  rw [inner_eq_integral_pastHistorySpace mk.hg.aestronglyMeasurable_Ioi mk.hg.ae_nonneg_Ioi]
  have hu := ae_eq_of_ae_pastHistoryMeasure mk.hg.aestronglyMeasurable_Ioi mk.hg.ae_nonneg_Ioi
    (pastHistoryConstCLM_coeFn mk.hg.integrableOn u)
  have hv := ae_eq_of_ae_pastHistoryMeasure mk.hg.aestronglyMeasurable_Ioi mk.hg.ae_nonneg_Ioi
    (pastHistoryConstCLM_coeFn mk.hg.integrableOn v)
  have hae : (fun s : ℝ ↦ (mk.g s : ℂ) *
      ⟪(pastHistoryConstCLM mk.hg.integrableOn u) s,
        (pastHistoryConstCLM mk.hg.integrableOn v) s⟫_ℂ) =ᵐ[volume.restrict (Ioi 0)]
      fun s : ℝ ↦ (mk.g s : ℂ) * ⟪u, v⟫_ℂ := by
    filter_upwards [hu, hv] with s hsu hsv
    rcases eq_or_ne (mk.g s) 0 with hg0 | hgne
    · rw [hg0]; simp
    · rw [hsu hgne, hsv hgne]
  have hint : ∫ s in Ioi (0 : ℝ), (mk.g s : ℂ) = (mk.b₀ : ℂ) := by
    rw [MemoryKernel.b₀_def]
    simpa only [RCLike.ofReal_eq_complex_ofReal] using
      integral_ofReal (𝕜 := ℂ) (μ := volume.restrict (Ioi (0 : ℝ))) (f := mk.g)
  rw [integral_congr_ae hae, integral_mul_const, hint]

private lemma exp_norm_sub_add_sub_add_le (a b c d e : ℂ) :
    ‖a - b - c - d + e‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ + ‖d‖ + ‖e‖ := by
  linarith only [norm_add_le (a - b - c - d) e, norm_sub_le (a - b - c) d,
    norm_sub_le (a - b) c, norm_sub_le a b]

private lemma exp_norm_add_sub_sub_add_add_le (a b c d e f : ℂ) :
    ‖a + b - c - d + e + f‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ + ‖d‖ + ‖e‖ + ‖f‖ := by
  linarith only [norm_add_le (a + b - c - d + e) f, norm_add_le (a + b - c - d) e,
    norm_sub_le (a + b - c) d, norm_sub_le (a + b) c, norm_add_le a b]

private lemma exp_le_abs_mul_of_one_le {lam x : ℝ} (hlam : 1 ≤ |lam|) (hx : 0 ≤ x) :
    x ≤ |lam| * x := by
  nlinarith only [hlam, hx]

end Helpers

/-! ### 2. Dissipation Bounds -/

section DissipationBounds

private lemma memory_dissipation_sum_le {p : BridgeParameters} {mk : MemoryKernel p} {lam : ℝ}
    {U : (memoryOp p mk).domain} {F : MemoryPhaseSpace p mk}
    (hres : ((lam : ℂ) * Complex.I) • (U : MemoryPhaseSpace p mk) - memoryOp p mk U = F) :
    p.γ * ‖((U : MemoryPhaseSpace p mk).v : L2Interval p.L)‖ ^ 2 +
      p.σ * ‖(U : MemoryPhaseSpace p mk).q‖ ^ 2 +
      (1 / 2 : ℝ) * ∫ s in Ioi (0 : ℝ), (-mk.g' s) * ‖(U : MemoryPhaseSpace p mk).η s‖ ^ 2 ≤
      ‖(U : MemoryPhaseSpace p mk)‖ * ‖F‖ := by
  have heq : (⟪F, (U : MemoryPhaseSpace p mk)⟫_ℂ).re =
      p.γ * ‖((U : MemoryPhaseSpace p mk).v : L2Interval p.L)‖ ^ 2 +
      p.σ * ‖(U : MemoryPhaseSpace p mk).q‖ ^ 2 +
      (1 / 2 : ℝ) * ∫ s in Ioi (0 : ℝ), (-mk.g' s) * ‖(U : MemoryPhaseSpace p mk).η s‖ ^ 2 := by
    rw [← hres, inner_sub_left, Complex.sub_re, exp_re_inner_smul_I_self, zero_sub,
      re_inner_memoryOp p mk U]
    ring
  have hcs : (⟪F, (U : MemoryPhaseSpace p mk)⟫_ℂ).re ≤ ‖(U : MemoryPhaseSpace p mk)‖ * ‖F‖ := by
    calc (⟪F, (U : MemoryPhaseSpace p mk)⟫_ℂ).re
        ≤ ‖⟪F, (U : MemoryPhaseSpace p mk)⟫_ℂ‖ := Complex.re_le_norm _
      _ ≤ ‖F‖ * ‖(U : MemoryPhaseSpace p mk)‖ := norm_inner_le_norm (𝕜 := ℂ) _ _
      _ = ‖(U : MemoryPhaseSpace p mk)‖ * ‖F‖ := mul_comm _ _
  linarith only [heq, hcs]

/-- `Lemma 3.13`, `eq. (197)`:
$\|v\|^2 \le \gamma^{-1} \|U\|_{\mathcal{H}_2} \|F\|_{\mathcal{H}_2}$. -/
theorem memory_estimate_v {p : BridgeParameters} {mk : MemoryKernel p} {lam : ℝ}
    {U : (memoryOp p mk).domain} {F : MemoryPhaseSpace p mk}
    (hres : ((lam : ℂ) * Complex.I) • (U : MemoryPhaseSpace p mk) - memoryOp p mk U = F) :
    ‖((U : MemoryPhaseSpace p mk).v : L2Interval p.L)‖ ^ 2 ≤
      p.γ⁻¹ * (‖(U : MemoryPhaseSpace p mk)‖ * ‖F‖) := by
  have hsum := memory_dissipation_sum_le hres
  have hnn1 : 0 ≤ p.σ * ‖(U : MemoryPhaseSpace p mk).q‖ ^ 2 := mul_nonneg p.hσ.le (sq_nonneg _)
  have hnn2 : 0 ≤ (1 / 2 : ℝ) * ∫ s in Ioi (0 : ℝ),
      (-mk.g' s) * ‖(U : MemoryPhaseSpace p mk).η s‖ ^ 2 :=
    mul_nonneg (by norm_num) (exp_integral_neg_g'_nonneg U)
  rw [le_inv_mul_iff₀ p.hγ]
  linarith only [hsum, hnn1, hnn2]

/-- `Lemma 3.13`, `eq. (198)`:
$\|q\|^2 \le \sigma^{-1} \|U\|_{\mathcal{H}_2} \|F\|_{\mathcal{H}_2}$. -/
theorem memory_estimate_q {p : BridgeParameters} {mk : MemoryKernel p} {lam : ℝ}
    {U : (memoryOp p mk).domain} {F : MemoryPhaseSpace p mk}
    (hres : ((lam : ℂ) * Complex.I) • (U : MemoryPhaseSpace p mk) - memoryOp p mk U = F) :
    ‖(U : MemoryPhaseSpace p mk).q‖ ^ 2 ≤ p.σ⁻¹ * (‖(U : MemoryPhaseSpace p mk)‖ * ‖F‖) := by
  have hsum := memory_dissipation_sum_le hres
  have hnn1 : 0 ≤ p.γ * ‖((U : MemoryPhaseSpace p mk).v : L2Interval p.L)‖ ^ 2 :=
    mul_nonneg p.hγ.le (sq_nonneg _)
  have hnn2 : 0 ≤ (1 / 2 : ℝ) * ∫ s in Ioi (0 : ℝ),
      (-mk.g' s) * ‖(U : MemoryPhaseSpace p mk).η s‖ ^ 2 :=
    mul_nonneg (by norm_num) (exp_integral_neg_g'_nonneg U)
  rw [le_inv_mul_iff₀ p.hσ]
  linarith only [hsum, hnn1, hnn2]

/-- `Lemma 3.13`, `eq. (199)` (nonnegative sign):
$\int_0^\infty (-g'(s)) \|\eta_x(s)\|^2\,\mathrm{d}s \le 2 \|U\|_{\mathcal{H}_2}
\|F\|_{\mathcal{H}_2}$. -/
theorem memory_estimate_neg_g'_eta {p : BridgeParameters} {mk : MemoryKernel p} {lam : ℝ}
    {U : (memoryOp p mk).domain} {F : MemoryPhaseSpace p mk}
    (hres : ((lam : ℂ) * Complex.I) • (U : MemoryPhaseSpace p mk) - memoryOp p mk U = F) :
    ∫ s in Ioi (0 : ℝ), (-mk.g' s) * ‖(U : MemoryPhaseSpace p mk).η s‖ ^ 2 ≤
      2 * (‖(U : MemoryPhaseSpace p mk)‖ * ‖F‖) := by
  have hsum := memory_dissipation_sum_le hres
  have hnn1 : 0 ≤ p.γ * ‖((U : MemoryPhaseSpace p mk).v : L2Interval p.L)‖ ^ 2 :=
    mul_nonneg p.hγ.le (sq_nonneg _)
  have hnn2 : 0 ≤ p.σ * ‖(U : MemoryPhaseSpace p mk).q‖ ^ 2 := mul_nonneg p.hσ.le (sq_nonneg _)
  linarith only [hsum, hnn1, hnn2]

/-- `Lemma 3.13`, `eq. (199)`:
$-\int_0^\infty g'(s) \|\eta_x(s)\|^2\,\mathrm{d}s \le 2 \|U\|_{\mathcal{H}_2}
\|F\|_{\mathcal{H}_2}$. -/
theorem memory_estimate_g'_eta {p : BridgeParameters} {mk : MemoryKernel p} {lam : ℝ}
    {U : (memoryOp p mk).domain} {F : MemoryPhaseSpace p mk}
    (hres : ((lam : ℂ) * Complex.I) • (U : MemoryPhaseSpace p mk) - memoryOp p mk U = F) :
    -(∫ s in Ioi (0 : ℝ), mk.g' s * ‖(U : MemoryPhaseSpace p mk).η s‖ ^ 2) ≤
      2 * (‖(U : MemoryPhaseSpace p mk)‖ * ‖F‖) := by
  have hneg : -(∫ s in Ioi (0 : ℝ), mk.g' s * ‖(U : MemoryPhaseSpace p mk).η s‖ ^ 2) =
      ∫ s in Ioi (0 : ℝ), (-mk.g' s) * ‖(U : MemoryPhaseSpace p mk).η s‖ ^ 2 := by
    rw [← integral_neg]
    congr 1; ext s; ring
  rw [hneg]
  exact memory_estimate_neg_g'_eta hres

/-- `Lemma 3.13`, `eq. (200)`:
$\|\eta\|_{L_g^2(\mathbb{R}^+; H_0^1)}^2 \le (2 / \kappa_1) \|U\|_{\mathcal{H}_2}
\|F\|_{\mathcal{H}_2}$. -/
theorem memory_estimate_eta {p : BridgeParameters} {mk : MemoryKernel p} {lam : ℝ}
    {U : (memoryOp p mk).domain} {F : MemoryPhaseSpace p mk}
    (hres : ((lam : ℂ) * Complex.I) • (U : MemoryPhaseSpace p mk) - memoryOp p mk U = F) :
    ‖(U : MemoryPhaseSpace p mk).η‖ ^ 2 ≤
      (2 / mk.κ₁) * (‖(U : MemoryPhaseSpace p mk)‖ * ‖F‖) := by
  have hle := re_inner_memoryOp_le p mk U
  have heq : (⟪F, (U : MemoryPhaseSpace p mk)⟫_ℂ).re =
      -(⟪memoryOp p mk U, (U : MemoryPhaseSpace p mk)⟫_ℂ).re := by
    rw [← hres, inner_sub_left, Complex.sub_re, exp_re_inner_smul_I_self, zero_sub]
  have hcs : (⟪F, (U : MemoryPhaseSpace p mk)⟫_ℂ).re ≤ ‖(U : MemoryPhaseSpace p mk)‖ * ‖F‖ := by
    calc (⟪F, (U : MemoryPhaseSpace p mk)⟫_ℂ).re
        ≤ ‖⟪F, (U : MemoryPhaseSpace p mk)⟫_ℂ‖ := Complex.re_le_norm _
      _ ≤ ‖F‖ * ‖(U : MemoryPhaseSpace p mk)‖ := norm_inner_le_norm (𝕜 := ℂ) _ _
      _ = ‖(U : MemoryPhaseSpace p mk)‖ * ‖F‖ := mul_comm _ _
  have hnn1 : 0 ≤ p.γ * ‖((U : MemoryPhaseSpace p mk).v : L2Interval p.L)‖ ^ 2 :=
    mul_nonneg p.hγ.le (sq_nonneg _)
  have hnn2 : 0 ≤ p.σ * ‖(U : MemoryPhaseSpace p mk).q‖ ^ 2 := mul_nonneg p.hσ.le (sq_nonneg _)
  have hbound : (mk.κ₁ / 2) * ‖(U : MemoryPhaseSpace p mk).η‖ ^ 2 ≤
      ‖(U : MemoryPhaseSpace p mk)‖ * ‖F‖ := by linarith only [hle, heq, hcs, hnn1, hnn2]
  have hmul := mul_le_mul_of_nonneg_left hbound
    (by positivity [mk.hg.decayRate_pos] : 0 ≤ 2 / mk.κ₁)
  have hcancel : (2 / mk.κ₁) * ((mk.κ₁ / 2) * ‖(U : MemoryPhaseSpace p mk).η‖ ^ 2) =
      ‖(U : MemoryPhaseSpace p mk).η‖ ^ 2 := by field_simp [mk.hg.decayRate_pos.ne']
  linarith only [hmul, hcancel]

end DissipationBounds

/-! ### 3. Five Shared Core Resolvent Bounds -/

section SharedFiveBounds

private def memoryCompBound (p : BridgeParameters) (mk : MemoryKernel p) : ℝ :=
  1 + (Real.sqrt p.ρ)⁻¹ + p.L * (Real.sqrt p.α)⁻¹ + (Real.sqrt p.ρ₁)⁻¹ +
  (Real.sqrt p.ρ₂)⁻¹ + (Real.sqrt p.β)⁻¹ + (Real.sqrt p.κ)⁻¹ +
  (1 + p.L) * Real.sqrt (2 / p.κ + 2 * p.L ^ 2 / mk.bTilde) +
  (Real.sqrt p.ρ₃)⁻¹ + (Real.sqrt p.τ)⁻¹ + (1 + p.L) * (Real.sqrt mk.bTilde)⁻¹

private lemma memoryCompBound_pos (p : BridgeParameters) (mk : MemoryKernel p) :
    0 < memoryCompBound p mk := by
  dsimp only [memoryCompBound]
  have := p.hL; have := p.hρ; have := p.hα; have := p.hρ₁; have := p.hρ₂
  have := p.hβ; have := p.hκ; have := p.hρ₃; have := p.hτ; have := mk.bTilde_pos
  positivity

private lemma memoryCompBound_ge (p : BridgeParameters) (mk : MemoryKernel p) :
    (Real.sqrt p.ρ)⁻¹ ≤ memoryCompBound p mk ∧
    p.L * (Real.sqrt p.α)⁻¹ ≤ memoryCompBound p mk ∧
    (Real.sqrt p.ρ₁)⁻¹ ≤ memoryCompBound p mk ∧
    (Real.sqrt p.ρ₂)⁻¹ ≤ memoryCompBound p mk ∧
    (Real.sqrt p.β)⁻¹ ≤ memoryCompBound p mk ∧
    (Real.sqrt p.κ)⁻¹ ≤ memoryCompBound p mk ∧
    Real.sqrt (2 / p.κ + 2 * p.L ^ 2 / mk.bTilde) ≤ memoryCompBound p mk ∧
    p.L * Real.sqrt (2 / p.κ + 2 * p.L ^ 2 / mk.bTilde) ≤ memoryCompBound p mk ∧
    (Real.sqrt p.ρ₃)⁻¹ ≤ memoryCompBound p mk ∧
    (Real.sqrt p.τ)⁻¹ ≤ memoryCompBound p mk ∧
    p.L * (Real.sqrt mk.bTilde)⁻¹ ≤ memoryCompBound p mk := by
  dsimp only [memoryCompBound]
  have h1 : 0 ≤ (Real.sqrt p.ρ)⁻¹ := by positivity
  have h2 : 0 ≤ p.L * (Real.sqrt p.α)⁻¹ := by have := p.hL; positivity
  have h3 : 0 ≤ (Real.sqrt p.ρ₁)⁻¹ := by positivity
  have h4 : 0 ≤ (Real.sqrt p.ρ₂)⁻¹ := by positivity
  have h5 : 0 ≤ (Real.sqrt p.β)⁻¹ := by positivity
  have h6 : 0 ≤ (Real.sqrt p.κ)⁻¹ := by positivity
  have h7 : 0 ≤ Real.sqrt (2 / p.κ + 2 * p.L ^ 2 / mk.bTilde) := Real.sqrt_nonneg _
  have h8 : 0 ≤ p.L * Real.sqrt (2 / p.κ + 2 * p.L ^ 2 / mk.bTilde) :=
    mul_nonneg p.hL.le h7
  have h9 : 0 ≤ (Real.sqrt p.ρ₃)⁻¹ := by positivity
  have h10 : 0 ≤ (Real.sqrt p.τ)⁻¹ := by positivity
  have h11 : 0 ≤ (Real.sqrt mk.bTilde)⁻¹ := by positivity
  have h12 : 0 ≤ p.L * (Real.sqrt mk.bTilde)⁻¹ := mul_nonneg p.hL.le h11
  refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith,
    by linarith, by linarith, by linarith, by linarith, by linarith⟩

/-- `Lemma 3.14`: for every `ε > 0` there exists `C > 0`
(independent of `lam, U, F`) simultaneously bounding `‖u_x‖²`, `‖θ‖²`, `‖φ_x + ψ‖²`,
`‖φ - u‖²`, and `‖Φ‖²` by `ε * ‖U‖² + C * ‖F‖²` whenever `1 ≤ |lam|` and
`(i lam I - A₂) U = F`. Valid for every `mk : MemoryKernel p`. -/
theorem memory_five_resolvent_estimates (p : BridgeParameters) (mk : MemoryKernel p)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C > 0, ∀ (lam : ℝ), 1 ≤ |lam| →
      ∀ (U : (memoryOp p mk).domain) (F : MemoryPhaseSpace p mk),
        ((lam : ℂ) * Complex.I) • (U : MemoryPhaseSpace p mk) - memoryOp p mk U = F →
        ‖(U : MemoryPhaseSpace p mk).u.deriv‖ ^ 2 ≤
          ε * ‖(U : MemoryPhaseSpace p mk)‖ ^ 2 + C * ‖F‖ ^ 2 ∧
        ‖(U : MemoryPhaseSpace p mk).θ‖ ^ 2 ≤
          ε * ‖(U : MemoryPhaseSpace p mk)‖ ^ 2 + C * ‖F‖ ^ 2 ∧
        ‖(U : MemoryPhaseSpace p mk).φ.deriv + (U : MemoryPhaseSpace p mk).ψ.val‖ ^ 2 ≤
          ε * ‖(U : MemoryPhaseSpace p mk)‖ ^ 2 + C * ‖F‖ ^ 2 ∧
        ‖(U : MemoryPhaseSpace p mk).φ.val - (U : MemoryPhaseSpace p mk).u.val‖ ^ 2 ≤
          ε * ‖(U : MemoryPhaseSpace p mk)‖ ^ 2 + C * ‖F‖ ^ 2 ∧
        ‖((U : MemoryPhaseSpace p mk).Φ : L2Interval p.L)‖ ^ 2 ≤
          ε * ‖(U : MemoryPhaseSpace p mk)‖ ^ 2 + C * ‖F‖ ^ 2 := by
  obtain ⟨C, hC, hcore⟩ := shared_five_resolvent_estimates p (memoryCompBound_pos p mk) hε
  refine ⟨C, hC, fun lam hlam U F hres ↦ ?_⟩
  rcases (memory_resolvent_imag_eq_iff p mk lam U F).mp hres with
    ⟨heq1, heq2, heq3, heq4, heq5, -, heq7, heq8, -⟩
  have hK := memoryCompBound_ge p mk
  have hU_nn : 0 ≤ ‖(U : MemoryPhaseSpace p mk)‖ := norm_nonneg _
  have hF_nn : 0 ≤ ‖F‖ := norm_nonneg _
  have hv_diss : p.γ * ‖(memDomVH1 U).val‖ ^ 2 ≤ ‖(U : MemoryPhaseSpace p mk)‖ * ‖F‖ := by
    rw [memDomVH1_val]
    exact (le_inv_mul_iff₀ p.hγ).mp (memory_estimate_v hres)
  have hq_diss : p.σ * ‖W12Complex.value (memDomQW12 U)‖ ^ 2 ≤
      ‖(U : MemoryPhaseSpace p mk)‖ * ‖F‖ := by
    rw [memDomQW12_value]
    exact (le_inv_mul_iff₀ p.hσ).mp (memory_estimate_q hres)
  have hres5 := hcore lam hlam ‖(U : MemoryPhaseSpace p mk)‖ ‖F‖ hU_nn hF_nn
    (U : MemoryPhaseSpace p mk).u (U : MemoryPhaseSpace p mk).φ (memDomVH1 U) (memDomΦH1 U)
    (U : MemoryPhaseSpace p mk).ψ (memDomUxH1 U) (memDomφxH1 U) (memDomθH1 U) (memDomΨH1 U)
    (memDomQW12 U) F.u F.φ F.ψ (F.v : L2Interval p.L) (F.Φ : L2Interval p.L) F.θ F.q
    (memDomUxH1_val U) (memDomφxH1_val U) heq1
    (by simpa only [memDomVH1_val] using heq2) heq3
    (by simpa only [memDomΦH1_val] using heq4) heq5
    (by simpa only [memDomθH1_val, memDomΨH1_val] using heq7)
    (by simpa only [memDomQW12_value] using heq8)
    (by
      rw [memDomVH1_val]
      exact (MemoryPhaseSpace.norm_v_le _).trans (mul_le_mul_of_nonneg_right hK.1 hU_nn))
    ((MemoryPhaseSpace.norm_u_val_le _).trans (mul_le_mul_of_nonneg_right hK.2.1 hU_nn))
    (by
      rw [memDomΦH1_val]
      exact (MemoryPhaseSpace.norm_Φ_le _).trans (mul_le_mul_of_nonneg_right hK.2.2.1 hU_nn))
    (by
      rw [memDomΨH1_val]
      exact (MemoryPhaseSpace.norm_Ψ_le _).trans (mul_le_mul_of_nonneg_right hK.2.2.2.1 hU_nn))
    ((MemoryPhaseSpace.norm_φ_sub_u_le _).trans
      (mul_le_mul_of_nonneg_right hK.2.2.2.2.1 hU_nn))
    ((MemoryPhaseSpace.norm_φ_deriv_add_ψ_le _).trans
      (mul_le_mul_of_nonneg_right hK.2.2.2.2.2.1 hU_nn))
    ((MemoryPhaseSpace.norm_φ_deriv_le _).trans
      (mul_le_mul_of_nonneg_right hK.2.2.2.2.2.2.1 hU_nn))
    ((MemoryPhaseSpace.norm_φ_val_le _).trans
      (mul_le_mul_of_nonneg_right hK.2.2.2.2.2.2.2.1 hU_nn))
    (by
      rw [memDomθH1_val]
      exact (MemoryPhaseSpace.norm_θ_le _).trans
        (mul_le_mul_of_nonneg_right hK.2.2.2.2.2.2.2.2.1 hU_nn))
    (by
      rw [memDomQW12_value]
      exact (MemoryPhaseSpace.norm_q_le _).trans
        (mul_le_mul_of_nonneg_right hK.2.2.2.2.2.2.2.2.2.1 hU_nn))
    ((MemoryPhaseSpace.norm_u_val_le F).trans (mul_le_mul_of_nonneg_right hK.2.1 hF_nn))
    ((MemoryPhaseSpace.norm_v_le F).trans (mul_le_mul_of_nonneg_right hK.1 hF_nn))
    ((MemoryPhaseSpace.norm_φ_val_le F).trans
      (mul_le_mul_of_nonneg_right hK.2.2.2.2.2.2.2.1 hF_nn))
    ((MemoryPhaseSpace.norm_φ_deriv_le F).trans
      (mul_le_mul_of_nonneg_right hK.2.2.2.2.2.2.1 hF_nn))
    ((MemoryPhaseSpace.norm_Φ_le F).trans (mul_le_mul_of_nonneg_right hK.2.2.1 hF_nn))
    ((MemoryPhaseSpace.norm_ψ_val_le F).trans
      (mul_le_mul_of_nonneg_right hK.2.2.2.2.2.2.2.2.2.2 hF_nn))
    ((MemoryPhaseSpace.norm_θ_le F).trans
      (mul_le_mul_of_nonneg_right hK.2.2.2.2.2.2.2.2.1 hF_nn))
    ((MemoryPhaseSpace.norm_q_le F).trans
      (mul_le_mul_of_nonneg_right hK.2.2.2.2.2.2.2.2.2.1 hF_nn))
    hv_diss hq_diss
  simpa only [memDomθH1_val, memDomΦH1_val] using hres5

end SharedFiveBounds

/-! ### 4. Angular Velocity and Rotation Gradient Bounds -/

section BendingBounds

/-- Tested eq. (6) identity (`L1468–1471`). -/
private lemma memory_eq_hh {p : BridgeParameters} {mk : MemoryKernel p} {lam : ℝ}
    {U : (memoryOp p mk).domain} {F : MemoryPhaseSpace p mk}
    (hres : ((lam : ℂ) * Complex.I) • (U : MemoryPhaseSpace p mk) - memoryOp p mk U = F) :
    (-(lam : ℂ) * Complex.I * (p.ρ₂ : ℂ)) *
        ⟪(U : MemoryPhaseSpace p mk).Ψ, (U : MemoryPhaseSpace p mk).Ψ⟫_ℂ +
      (mk.bTilde : ℂ) * ⟪(U : MemoryPhaseSpace p mk).ψ.deriv, (memDomΨH1 U).deriv⟫_ℂ +
      ⟪(U : MemoryPhaseSpace p mk).η,
        pastHistoryConstCLM mk.hg.integrableOn (memDomΨSpace U)⟫_ℂ +
      (p.κ : ℂ) * ⟪(U : MemoryPhaseSpace p mk).φ.deriv + (U : MemoryPhaseSpace p mk).ψ.val,
        (U : MemoryPhaseSpace p mk).Ψ⟫_ℂ -
      (p.m : ℂ) * ⟪(U : MemoryPhaseSpace p mk).θ, (U : MemoryPhaseSpace p mk).Ψ⟫_ℂ =
      (p.ρ₂ : ℂ) * ⟪F.Ψ, (U : MemoryPhaseSpace p mk).Ψ⟫_ℂ := by
  have heq6 := ((memory_resolvent_imag_eq_iff p mk lam U F).mp hres).2.2.2.2.2.1
  have hip := congrArg (fun z : L2Interval p.L ↦ ⟪z, (U : MemoryPhaseSpace p mk).Ψ⟫_ℂ) heq6
  simp only [inner_add_left, inner_sub_left, inner_smul_left, map_mul, Complex.conj_ofReal,
    Complex.conj_I] at hip
  have hibp : ⟪W12Complex.deriv (memDomCombinedW12 U), (U : MemoryPhaseSpace p mk).Ψ⟫_ℂ =
      -(mk.bTilde : ℂ) * ⟪(U : MemoryPhaseSpace p mk).ψ.deriv, (memDomΨH1 U).deriv⟫_ℂ -
      ⟪(U : MemoryPhaseSpace p mk).η,
        pastHistoryConstCLM mk.hg.integrableOn (memDomΨSpace U)⟫_ℂ := by
    rw [← memDomΨH1_val U, exp_ibp_w12_zeroGrad, memDomCombinedW12_value, inner_add_left,
      inner_smul_left, Complex.conj_ofReal]
    have hη_ip : ⟪(pastHistoryIntegralCLM mk.hg.integrableOn mk.hg.ae_nonneg_Ioi
          (U : MemoryPhaseSpace p mk).η).deriv, (memDomΨH1 U).deriv⟫_ℂ =
        ⟪(U : MemoryPhaseSpace p mk).η,
          pastHistoryConstCLM mk.hg.integrableOn (memDomΨSpace U)⟫_ℂ := by
      rw [inner_pastHistoryConstCLM_right mk.hg.integrableOn mk.hg.ae_nonneg_Ioi,
        H1ZeroSpace.inner_eq, memDomΨSpace_deriv]
    rw [hη_ip]
    ring
  rw [hibp] at hip
  rw [inner_add_left]
  linear_combination hip

/-- Estimate on `‖⟪const(ψ), const(Ψ)⟫_{L_g^2}‖` via eq. (9) and
`norm_inner_pastHistoryConstCLM_le_pastHistoryPrimitive`. -/
private lemma memory_bound_inner_const_ψ_Ψ (p : BridgeParameters) (mk : MemoryKernel p)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ C > 0, ∀ (lam : ℝ), 1 ≤ |lam| →
      ∀ (U : (memoryOp p mk).domain) (F : MemoryPhaseSpace p mk),
        ((lam : ℂ) * Complex.I) • (U : MemoryPhaseSpace p mk) - memoryOp p mk U = F →
        ‖⟪pastHistoryConstCLM mk.hg.integrableOn
            (H1ZeroSpace.ofGrad (U : MemoryPhaseSpace p mk).ψ),
          pastHistoryConstCLM mk.hg.integrableOn (memDomΨSpace U)⟫_ℂ‖ ≤
          |lam| * (δ * ‖(U : MemoryPhaseSpace p mk)‖ ^ 2 + C * ‖F‖ ^ 2) := by
  let δ3 : ℝ := δ / 3
  have hδ3 : 0 < δ3 := by dsimp only [δ3]; positivity
  let Kψ : ℝ := (Real.sqrt mk.bTilde)⁻¹
  let C1 : ℝ := ((Real.sqrt mk.b₀) ^ 2 * Kψ ^ 2 * (2 / mk.κ₁)) ^ 2 / (8 * δ3 ^ 3)
  let C2 : ℝ := ((Real.sqrt (mk.g 0)) ^ 2 * Kψ ^ 2 * 2) ^ 2 / (8 * δ3 ^ 3)
  let C3 : ℝ := (Real.sqrt mk.b₀ * Kψ) ^ 2 / (4 * δ3)
  let C : ℝ := C1 + C2 + C3 + 1
  have hC1_nn : 0 ≤ C1 := by dsimp only [C1]; positivity
  have hC2_nn : 0 ≤ C2 := by dsimp only [C2]; positivity
  have hC3_nn : 0 ≤ C3 := by dsimp only [C3]; positivity
  have hC : 0 < C := by dsimp only [C]; linarith only [hC1_nn, hC2_nn, hC3_nn]
  refine ⟨C, hC, fun lam hlam U F hres ↦ ?_⟩
  have heq9 := ((memory_resolvent_imag_eq_iff p mk lam U F).mp hres).2.2.2.2.2.2.2.2
  have hconstΨ : pastHistoryConstCLM mk.hg.integrableOn (memDomΨSpace U) =
      ((lam : ℂ) * Complex.I) • (U : MemoryPhaseSpace p mk).η + memDomEtaDeriv U - F.η := by
    rw [← heq9]; abel
  have hψ_const_norm :
      ‖pastHistoryConstCLM mk.hg.integrableOn
        (H1ZeroSpace.ofGrad (U : MemoryPhaseSpace p mk).ψ)‖ =
      Real.sqrt mk.b₀ * ‖(U : MemoryPhaseSpace p mk).ψ.deriv‖ := by
    rw [norm_pastHistoryConstCLM_apply mk.hg.integrableOn mk.hg.ae_nonneg_Ioi,
      ← MemoryKernel.b₀_def, H1ZeroSpace.norm_eq_norm_deriv, H1ZeroSpace.deriv_ofGrad]
  have hsplit :
      ⟪pastHistoryConstCLM mk.hg.integrableOn
          (H1ZeroSpace.ofGrad (U : MemoryPhaseSpace p mk).ψ),
        pastHistoryConstCLM mk.hg.integrableOn (memDomΨSpace U)⟫_ℂ =
        ((lam : ℂ) * Complex.I) *
          ⟪pastHistoryConstCLM mk.hg.integrableOn
              (H1ZeroSpace.ofGrad (U : MemoryPhaseSpace p mk).ψ),
            (U : MemoryPhaseSpace p mk).η⟫_ℂ +
        ⟪pastHistoryConstCLM mk.hg.integrableOn
            (H1ZeroSpace.ofGrad (U : MemoryPhaseSpace p mk).ψ), memDomEtaDeriv U⟫_ℂ -
        ⟪pastHistoryConstCLM mk.hg.integrableOn
            (H1ZeroSpace.ofGrad (U : MemoryPhaseSpace p mk).ψ), F.η⟫_ℂ := by
    rw [hconstΨ, inner_sub_right, inner_add_right, inner_smul_right]
  have htri :
      ‖⟪pastHistoryConstCLM mk.hg.integrableOn
          (H1ZeroSpace.ofGrad (U : MemoryPhaseSpace p mk).ψ),
        pastHistoryConstCLM mk.hg.integrableOn (memDomΨSpace U)⟫_ℂ‖ ≤
      |lam| * (Real.sqrt mk.b₀ * (‖(U : MemoryPhaseSpace p mk).η‖ *
        ‖(U : MemoryPhaseSpace p mk).ψ.deriv‖)) +
      Real.sqrt (mk.g 0) *
        (Real.sqrt (∫ s in Ioi (0 : ℝ), (-mk.g' s) * ‖(U : MemoryPhaseSpace p mk).η s‖ ^ 2) *
          ‖(U : MemoryPhaseSpace p mk).ψ.deriv‖) +
      Real.sqrt mk.b₀ * Kψ * (‖(U : MemoryPhaseSpace p mk)‖ * ‖F‖) := by
    rw [hsplit]
    have ht1 : ‖((lam : ℂ) * Complex.I) *
        ⟪pastHistoryConstCLM mk.hg.integrableOn
            (H1ZeroSpace.ofGrad (U : MemoryPhaseSpace p mk).ψ),
          (U : MemoryPhaseSpace p mk).η⟫_ℂ‖ ≤
        |lam| * (Real.sqrt mk.b₀ * (‖(U : MemoryPhaseSpace p mk).η‖ *
          ‖(U : MemoryPhaseSpace p mk).ψ.deriv‖)) := by
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one]
      have hcs := norm_inner_le_norm (𝕜 := ℂ)
        (pastHistoryConstCLM mk.hg.integrableOn
          (H1ZeroSpace.ofGrad (U : MemoryPhaseSpace p mk).ψ))
        (U : MemoryPhaseSpace p mk).η
      rw [hψ_const_norm] at hcs
      have hmul := mul_le_mul_of_nonneg_left hcs (abs_nonneg lam)
      linarith only [hmul]
    have ht2 : ‖⟪pastHistoryConstCLM mk.hg.integrableOn
          (H1ZeroSpace.ofGrad (U : MemoryPhaseSpace p mk).ψ), memDomEtaDeriv U⟫_ℂ‖ ≤
        Real.sqrt (mk.g 0) *
          (Real.sqrt (∫ s in Ioi (0 : ℝ), (-mk.g' s) * ‖(U : MemoryPhaseSpace p mk).η s‖ ^ 2) *
            ‖(U : MemoryPhaseSpace p mk).ψ.deriv‖) := by
      have hbd := norm_inner_pastHistoryConstCLM_le_pastHistoryPrimitive mk.hg
        (H1ZeroSpace.ofGrad (U : MemoryPhaseSpace p mk).ψ) (memDomEtaDeriv U)
      rw [pastHistoryPrimitive_memDomEtaDeriv U, H1ZeroSpace.norm_eq_norm_deriv,
        H1ZeroSpace.deriv_ofGrad, mul_assoc] at hbd
      exact hbd
    have ht3 : ‖⟪pastHistoryConstCLM mk.hg.integrableOn
          (H1ZeroSpace.ofGrad (U : MemoryPhaseSpace p mk).ψ), F.η⟫_ℂ‖ ≤
        Real.sqrt mk.b₀ * Kψ * (‖(U : MemoryPhaseSpace p mk)‖ * ‖F‖) := by
      have hcs := norm_inner_le_norm (𝕜 := ℂ)
        (pastHistoryConstCLM mk.hg.integrableOn
          (H1ZeroSpace.ofGrad (U : MemoryPhaseSpace p mk).ψ)) F.η
      rw [hψ_const_norm] at hcs
      have hψ := MemoryPhaseSpace.norm_ψ_deriv_le (U : MemoryPhaseSpace p mk)
      have hFη := MemoryPhaseSpace.norm_η_le F
      have hprod := mul_le_mul hψ hFη (norm_nonneg _)
        (mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)) (norm_nonneg _))
      have hmul := mul_le_mul_of_nonneg_left hprod (Real.sqrt_nonneg mk.b₀)
      dsimp only [Kψ]
      linarith only [hcs, hmul]
    have hna := norm_sub_le
      (((lam : ℂ) * Complex.I) *
          ⟪pastHistoryConstCLM mk.hg.integrableOn
              (H1ZeroSpace.ofGrad (U : MemoryPhaseSpace p mk).ψ),
            (U : MemoryPhaseSpace p mk).η⟫_ℂ +
        ⟪pastHistoryConstCLM mk.hg.integrableOn
            (H1ZeroSpace.ofGrad (U : MemoryPhaseSpace p mk).ψ), memDomEtaDeriv U⟫_ℂ)
      ⟪pastHistoryConstCLM mk.hg.integrableOn
          (H1ZeroSpace.ofGrad (U : MemoryPhaseSpace p mk).ψ), F.η⟫_ℂ
    have hnb := norm_add_le
      (((lam : ℂ) * Complex.I) *
          ⟪pastHistoryConstCLM mk.hg.integrableOn
              (H1ZeroSpace.ofGrad (U : MemoryPhaseSpace p mk).ψ),
            (U : MemoryPhaseSpace p mk).η⟫_ℂ)
      ⟪pastHistoryConstCLM mk.hg.integrableOn
          (H1ZeroSpace.ofGrad (U : MemoryPhaseSpace p mk).ψ), memDomEtaDeriv U⟫_ℂ
    linarith only [hna, hnb, ht1, ht2, ht3]
  have hb1 : Real.sqrt mk.b₀ * (‖(U : MemoryPhaseSpace p mk).η‖ *
      ‖(U : MemoryPhaseSpace p mk).ψ.deriv‖) ≤
      δ3 * ‖(U : MemoryPhaseSpace p mk)‖ ^ 2 + C1 * ‖F‖ ^ 2 :=
    exp_absorb_diss_prod (Real.sqrt_nonneg mk.b₀) hδ3 (norm_nonneg _)
      (memory_estimate_eta hres) (MemoryPhaseSpace.norm_ψ_deriv_le _)
  have hb2 : Real.sqrt (mk.g 0) *
      (Real.sqrt (∫ s in Ioi (0 : ℝ), (-mk.g' s) * ‖(U : MemoryPhaseSpace p mk).η s‖ ^ 2) *
        ‖(U : MemoryPhaseSpace p mk).ψ.deriv‖) ≤
      δ3 * ‖(U : MemoryPhaseSpace p mk)‖ ^ 2 + C2 * ‖F‖ ^ 2 := by
    refine exp_absorb_diss_prod (Real.sqrt_nonneg (mk.g 0)) hδ3 (Real.sqrt_nonneg _) ?_
      (MemoryPhaseSpace.norm_ψ_deriv_le _)
    rw [Real.sq_sqrt (exp_integral_neg_g'_nonneg U)]
    exact memory_estimate_neg_g'_eta hres
  have hb3 : Real.sqrt mk.b₀ * Kψ * (‖(U : MemoryPhaseSpace p mk)‖ * ‖F‖) ≤
      δ3 * ‖(U : MemoryPhaseSpace p mk)‖ ^ 2 + C3 * ‖F‖ ^ 2 :=
    exp_absorb_uf hδ3
  have hb1_lam := mul_le_mul_of_nonneg_left hb1 (abs_nonneg lam)
  have hb2_lam := hb2.trans (exp_le_abs_mul_of_one_le hlam
    (add_nonneg (mul_nonneg hδ3.le (sq_nonneg _)) (mul_nonneg hC2_nn (sq_nonneg _))))
  have hb3_lam := hb3.trans (exp_le_abs_mul_of_one_le hlam
    (add_nonneg (mul_nonneg hδ3.le (sq_nonneg _)) (mul_nonneg hC3_nn (sq_nonneg _))))
  have h1_nn : 0 ≤ |lam| * ‖F‖ ^ 2 := mul_nonneg (abs_nonneg lam) (sq_nonneg _)
  dsimp only [C, δ3] at hb1_lam hb2_lam hb3_lam ⊢
  linarith only [htri, hb1_lam, hb2_lam, hb3_lam, h1_nn]

/-- Estimate on `‖⟪U.η, const(Ψ)⟫_{L_g^2}‖` via eq. (5). -/
private lemma memory_bound_inner_η_const_Ψ (p : BridgeParameters) (mk : MemoryKernel p)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ C > 0, ∀ (lam : ℝ), 1 ≤ |lam| →
      ∀ (U : (memoryOp p mk).domain) (F : MemoryPhaseSpace p mk),
        ((lam : ℂ) * Complex.I) • (U : MemoryPhaseSpace p mk) - memoryOp p mk U = F →
        ‖⟪(U : MemoryPhaseSpace p mk).η,
          pastHistoryConstCLM mk.hg.integrableOn (memDomΨSpace U)⟫_ℂ‖ ≤
          |lam| * (δ * ‖(U : MemoryPhaseSpace p mk)‖ ^ 2 + C * ‖F‖ ^ 2) := by
  let δ2 : ℝ := δ / 2
  have hδ2 : 0 < δ2 := by dsimp only [δ2]; positivity
  let Kψ : ℝ := (Real.sqrt mk.bTilde)⁻¹
  let C1 : ℝ := ((Real.sqrt mk.b₀) ^ 2 * Kψ ^ 2 * (2 / mk.κ₁)) ^ 2 / (8 * δ2 ^ 3)
  let C2 : ℝ := (Real.sqrt mk.b₀ * Kψ) ^ 2 / (4 * δ2)
  let C : ℝ := C1 + C2 + 1
  have hC1_nn : 0 ≤ C1 := by dsimp only [C1]; positivity
  have hC2_nn : 0 ≤ C2 := by dsimp only [C2]; positivity
  have hC : 0 < C := by dsimp only [C]; linarith only [hC1_nn, hC2_nn]
  refine ⟨C, hC, fun lam hlam U F hres ↦ ?_⟩
  have heq5 := ((memory_resolvent_imag_eq_iff p mk lam U F).mp hres).2.2.2.2.1
  have hΨSp : memDomΨSpace U =
      ((lam : ℂ) * Complex.I) • H1ZeroSpace.ofGrad (U : MemoryPhaseSpace p mk).ψ -
        H1ZeroSpace.ofGrad F.ψ := by
    apply H1ZeroSpace.toGrad_injective
    rw [memDomΨSpace_toGrad, H1ZeroSpace.toGrad_sub, H1ZeroSpace.toGrad_smul,
      H1ZeroSpace.toGrad_ofGrad, H1ZeroSpace.toGrad_ofGrad, ← heq5]
    abel
  have hΨ_norm : ‖memDomΨSpace U‖ ≤
      |lam| * ‖(U : MemoryPhaseSpace p mk).ψ.deriv‖ + ‖F.ψ.deriv‖ := by
    rw [hΨSp]
    calc ‖((lam : ℂ) * Complex.I) • H1ZeroSpace.ofGrad (U : MemoryPhaseSpace p mk).ψ -
            H1ZeroSpace.ofGrad F.ψ‖
        ≤ ‖((lam : ℂ) * Complex.I) • H1ZeroSpace.ofGrad (U : MemoryPhaseSpace p mk).ψ‖ +
            ‖H1ZeroSpace.ofGrad F.ψ‖ := norm_sub_le _ _
      _ = |lam| * ‖(U : MemoryPhaseSpace p mk).ψ.deriv‖ + ‖F.ψ.deriv‖ := by
          rw [norm_smul, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one,
            H1ZeroSpace.norm_eq_norm_deriv, H1ZeroSpace.norm_eq_norm_deriv,
            H1ZeroSpace.deriv_ofGrad, H1ZeroSpace.deriv_ofGrad]
  have hcs :
      ‖⟪(U : MemoryPhaseSpace p mk).η,
        pastHistoryConstCLM mk.hg.integrableOn (memDomΨSpace U)⟫_ℂ‖ ≤
      |lam| * (Real.sqrt mk.b₀ * (‖(U : MemoryPhaseSpace p mk).η‖ *
        ‖(U : MemoryPhaseSpace p mk).ψ.deriv‖)) +
      Real.sqrt mk.b₀ * Kψ * (‖(U : MemoryPhaseSpace p mk)‖ * ‖F‖) := by
    have h1 := norm_inner_le_norm (𝕜 := ℂ) (U : MemoryPhaseSpace p mk).η
      (pastHistoryConstCLM mk.hg.integrableOn (memDomΨSpace U))
    rw [norm_pastHistoryConstCLM_apply mk.hg.integrableOn mk.hg.ae_nonneg_Ioi,
      ← MemoryKernel.b₀_def] at h1
    have h2 := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hΨ_norm (Real.sqrt_nonneg mk.b₀))
      (norm_nonneg (U : MemoryPhaseSpace p mk).η)
    have hη_le := MemoryPhaseSpace.norm_η_le (U : MemoryPhaseSpace p mk)
    have hFψ := MemoryPhaseSpace.norm_ψ_deriv_le F
    have hprod := mul_le_mul hη_le hFψ (norm_nonneg _) (norm_nonneg _)
    have h3 := mul_le_mul_of_nonneg_left hprod (Real.sqrt_nonneg mk.b₀)
    dsimp only [Kψ]
    linarith only [h1, h2, h3]
  have hb1 : Real.sqrt mk.b₀ * (‖(U : MemoryPhaseSpace p mk).η‖ *
      ‖(U : MemoryPhaseSpace p mk).ψ.deriv‖) ≤
      δ2 * ‖(U : MemoryPhaseSpace p mk)‖ ^ 2 + C1 * ‖F‖ ^ 2 :=
    exp_absorb_diss_prod (Real.sqrt_nonneg mk.b₀) hδ2 (norm_nonneg _)
      (memory_estimate_eta hres) (MemoryPhaseSpace.norm_ψ_deriv_le _)
  have hb2 : Real.sqrt mk.b₀ * Kψ * (‖(U : MemoryPhaseSpace p mk)‖ * ‖F‖) ≤
      δ2 * ‖(U : MemoryPhaseSpace p mk)‖ ^ 2 + C2 * ‖F‖ ^ 2 :=
    exp_absorb_uf hδ2
  have hb1_lam := mul_le_mul_of_nonneg_left hb1 (abs_nonneg lam)
  have hb2_lam := hb2.trans (exp_le_abs_mul_of_one_le hlam
    (add_nonneg (mul_nonneg hδ2.le (sq_nonneg _)) (mul_nonneg hC2_nn (sq_nonneg _))))
  have h1_nn : 0 ≤ |lam| * ‖F‖ ^ 2 := mul_nonneg (abs_nonneg lam) (sq_nonneg _)
  dsimp only [C, δ2] at hb1_lam hb2_lam ⊢
  linarith only [hcs, hb1_lam, hb2_lam, h1_nn]

/-- Reusable bound on `p.κ * ‖φ_x + ψ‖ * ‖Ψ‖ + |p.m| * ‖θ‖ * ‖Ψ‖` via
`memory_five_resolvent_estimates`. -/
private lemma memory_bound_coupling_inner_Ψ (p : BridgeParameters) (mk : MemoryKernel p)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ C > 0, ∀ (lam : ℝ), 1 ≤ |lam| →
      ∀ (U : (memoryOp p mk).domain) (F : MemoryPhaseSpace p mk),
        ((lam : ℂ) * Complex.I) • (U : MemoryPhaseSpace p mk) - memoryOp p mk U = F →
        p.κ * (‖(U : MemoryPhaseSpace p mk).φ.deriv + (U : MemoryPhaseSpace p mk).ψ.val‖ *
            ‖(U : MemoryPhaseSpace p mk).Ψ‖) +
          |p.m| * (‖(U : MemoryPhaseSpace p mk).θ‖ * ‖(U : MemoryPhaseSpace p mk).Ψ‖) ≤
          δ * ‖(U : MemoryPhaseSpace p mk)‖ ^ 2 + C * ‖F‖ ^ 2 := by
  let δ4 : ℝ := δ / 4
  have hδ4 : 0 < δ4 := by dsimp only [δ4]; positivity
  let KΨ : ℝ := (Real.sqrt p.ρ₂)⁻¹
  let A : ℝ := (p.κ ^ 2 + |p.m| ^ 2) * KΨ ^ 2 + 1
  have hA_pos : 0 < A := by dsimp only [A]; positivity
  let η : ℝ := 4 * δ4 ^ 2 / A
  have hη : 0 < η := by dsimp only [η]; positivity
  obtain ⟨C5, hC5, hfive⟩ := memory_five_resolvent_estimates p mk hη
  let C : ℝ := (p.κ ^ 2 * KΨ ^ 2 + |p.m| ^ 2 * KΨ ^ 2) * C5 / (4 * δ4) + 1
  have hC : 0 < C := by dsimp only [C]; positivity
  refine ⟨C, hC, fun lam hlam U F hres ↦ ?_⟩
  obtain ⟨-, hθ, hφψ, -, -⟩ := hfive lam hlam U F hres
  have h1 := exp_absorb_eps_prod p.hκ.le hδ4 (norm_nonneg _) hφψ
    (MemoryPhaseSpace.norm_Ψ_le (U : MemoryPhaseSpace p mk))
  have h2 := exp_absorb_eps_prod (abs_nonneg p.m) hδ4 (norm_nonneg _) hθ
    (MemoryPhaseSpace.norm_Ψ_le (U : MemoryPhaseSpace p mk))
  have hcoef : (p.κ ^ 2 * KΨ ^ 2 * η / (4 * δ4)) + (|p.m| ^ 2 * KΨ ^ 2 * η / (4 * δ4)) ≤
      δ4 := by
    have heq : (p.κ ^ 2 * KΨ ^ 2 * η / (4 * δ4)) + (|p.m| ^ 2 * KΨ ^ 2 * η / (4 * δ4)) =
        δ4 * (((p.κ ^ 2 + |p.m| ^ 2) * KΨ ^ 2) / A) := by
      dsimp only [η]; field_simp [hδ4.ne', hA_pos.ne']
    rw [heq]
    exact mul_le_of_le_one_right hδ4.le
      ((div_le_one hA_pos).mpr (by dsimp only [A]; linarith only))
  have hmul_u := mul_le_mul_of_nonneg_right hcoef (sq_nonneg ‖(U : MemoryPhaseSpace p mk)‖)
  have hU2 : 0 ≤ δ * ‖(U : MemoryPhaseSpace p mk)‖ ^ 2 := mul_nonneg hδ.le (sq_nonneg _)
  have hF2 : 0 ≤ ‖F‖ ^ 2 := sq_nonneg ‖F‖
  have hCeq : (p.κ ^ 2 * KΨ ^ 2 * C5 / (4 * δ4) + |p.m| ^ 2 * KΨ ^ 2 * C5 / (4 * δ4)) * ‖F‖ ^ 2 =
      ((p.κ ^ 2 * KΨ ^ 2 + |p.m| ^ 2 * KΨ ^ 2) * C5 / (4 * δ4)) * ‖F‖ ^ 2 := by ring
  dsimp only [C, KΨ, δ4] at h1 h2 hmul_u hCeq ⊢
  linarith only [h1, h2, hmul_u, hU2, hF2, hCeq]

/-- `Lemma 3.15` (repaired with sharp hypothesis `0 < mk.b₀`):
for every `ε > 0` there exists `C > 0` (independent of `lam, U, F`) such that
`‖U.Ψ‖² ≤ ε * ‖U‖² + C * ‖F‖²` whenever `1 ≤ |lam|` and `(i lam I - A₂) U = F`. -/
theorem memory_estimate_Psi (p : BridgeParameters) (mk : MemoryKernel p) (hb₀ : 0 < mk.b₀)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C > 0, ∀ (lam : ℝ), 1 ≤ |lam| →
      ∀ (U : (memoryOp p mk).domain) (F : MemoryPhaseSpace p mk),
        ((lam : ℂ) * Complex.I) • (U : MemoryPhaseSpace p mk) - memoryOp p mk U = F →
        ‖(U : MemoryPhaseSpace p mk).Ψ‖ ^ 2 ≤
          ε * ‖(U : MemoryPhaseSpace p mk)‖ ^ 2 + C * ‖F‖ ^ 2 := by
  let D : ℝ := p.ρ₂ * mk.b₀
  have hD : 0 < D := mul_pos p.hρ₂ hb₀
  let δ : ℝ := D * ε / 4
  have hδ : 0 < δ := by dsimp only [δ]; positivity
  obtain ⟨C1, hC1, hbd1⟩ :=
    memory_bound_inner_const_ψ_Ψ p mk (δ := δ / mk.bTilde) (div_pos hδ mk.bTilde_pos)
  obtain ⟨C2, hC2, hbd2⟩ :=
    memory_bound_inner_η_const_Ψ p mk (δ := δ / mk.b₀) (div_pos hδ hb₀)
  obtain ⟨C3, hC3, hbd3⟩ :=
    memory_bound_coupling_inner_Ψ p mk (δ := δ / mk.b₀) (div_pos hδ hb₀)
  let C4 : ℝ := mk.b₀ ^ 2 / (4 * δ)
  have hC4_nn : 0 ≤ C4 := by dsimp only [C4]; positivity
  let C : ℝ := (mk.bTilde * C1 + mk.b₀ * C2 + mk.b₀ * C3 + C4) / D
  have hC : 0 < C := by
    have := mk.bTilde_pos
    dsimp only [C]; positivity
  refine ⟨C, hC, fun lam hlam U F hres ↦ ?_⟩
  have hlam_pos : 0 < |lam| := lt_of_lt_of_le zero_lt_one hlam
  have hhh := memory_eq_hh hres
  have hconst_eq : ⟪pastHistoryConstCLM mk.hg.integrableOn
        (H1ZeroSpace.ofGrad (U : MemoryPhaseSpace p mk).ψ),
      pastHistoryConstCLM mk.hg.integrableOn (memDomΨSpace U)⟫_ℂ =
      (mk.b₀ : ℂ) * ⟪(U : MemoryPhaseSpace p mk).ψ.deriv, (memDomΨH1 U).deriv⟫_ℂ := by
    rw [exp_inner_pastHistoryConstCLM_const, H1ZeroSpace.inner_eq, H1ZeroSpace.deriv_ofGrad,
      memDomΨSpace_deriv]
  have heqPsi :
      (-(lam : ℂ) * Complex.I * (p.ρ₂ : ℂ) * (mk.b₀ : ℂ)) *
          ⟪(U : MemoryPhaseSpace p mk).Ψ, (U : MemoryPhaseSpace p mk).Ψ⟫_ℂ =
        (p.ρ₂ : ℂ) * (mk.b₀ : ℂ) * ⟪F.Ψ, (U : MemoryPhaseSpace p mk).Ψ⟫_ℂ -
        (mk.bTilde : ℂ) * ⟪pastHistoryConstCLM mk.hg.integrableOn
            (H1ZeroSpace.ofGrad (U : MemoryPhaseSpace p mk).ψ),
          pastHistoryConstCLM mk.hg.integrableOn (memDomΨSpace U)⟫_ℂ -
        (mk.b₀ : ℂ) * ⟪(U : MemoryPhaseSpace p mk).η,
          pastHistoryConstCLM mk.hg.integrableOn (memDomΨSpace U)⟫_ℂ -
        (p.κ : ℂ) * (mk.b₀ : ℂ) *
          ⟪(U : MemoryPhaseSpace p mk).φ.deriv + (U : MemoryPhaseSpace p mk).ψ.val,
            (U : MemoryPhaseSpace p mk).Ψ⟫_ℂ +
        (p.m : ℂ) * (mk.b₀ : ℂ) *
          ⟪(U : MemoryPhaseSpace p mk).θ, (U : MemoryPhaseSpace p mk).Ψ⟫_ℂ := by
    linear_combination (mk.b₀ : ℂ) * hhh + (mk.bTilde : ℂ) * hconst_eq
  have hlhs_norm :
      ‖(-(lam : ℂ) * Complex.I * (p.ρ₂ : ℂ) * (mk.b₀ : ℂ)) *
        ⟪(U : MemoryPhaseSpace p mk).Ψ, (U : MemoryPhaseSpace p mk).Ψ⟫_ℂ‖ =
      |lam| * (D * ‖(U : MemoryPhaseSpace p mk).Ψ‖ ^ 2) := by
    rw [exp_inner_self_eq_ofReal_norm_sq, norm_mul, norm_mul, norm_mul, norm_mul, norm_neg,
      Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one,
      Complex.norm_of_nonneg p.hρ₂.le, Complex.norm_of_nonneg hb₀.le,
      Complex.norm_of_nonneg (sq_nonneg _)]
    dsimp only [D]; ring
  have hnorm_rhs :
      |lam| * (D * ‖(U : MemoryPhaseSpace p mk).Ψ‖ ^ 2) ≤
        p.ρ₂ * mk.b₀ * (‖F.Ψ‖ * ‖(U : MemoryPhaseSpace p mk).Ψ‖) +
        mk.bTilde * ‖⟪pastHistoryConstCLM mk.hg.integrableOn
            (H1ZeroSpace.ofGrad (U : MemoryPhaseSpace p mk).ψ),
          pastHistoryConstCLM mk.hg.integrableOn (memDomΨSpace U)⟫_ℂ‖ +
        mk.b₀ * ‖⟪(U : MemoryPhaseSpace p mk).η,
          pastHistoryConstCLM mk.hg.integrableOn (memDomΨSpace U)⟫_ℂ‖ +
        mk.b₀ * (p.κ * (‖(U : MemoryPhaseSpace p mk).φ.deriv +
            (U : MemoryPhaseSpace p mk).ψ.val‖ * ‖(U : MemoryPhaseSpace p mk).Ψ‖) +
          |p.m| * (‖(U : MemoryPhaseSpace p mk).θ‖ * ‖(U : MemoryPhaseSpace p mk).Ψ‖)) := by
    rw [← hlhs_norm, heqPsi]
    have htri := exp_norm_sub_add_sub_add_le
      ((p.ρ₂ : ℂ) * (mk.b₀ : ℂ) * ⟪F.Ψ, (U : MemoryPhaseSpace p mk).Ψ⟫_ℂ)
      ((mk.bTilde : ℂ) * ⟪pastHistoryConstCLM mk.hg.integrableOn
          (H1ZeroSpace.ofGrad (U : MemoryPhaseSpace p mk).ψ),
        pastHistoryConstCLM mk.hg.integrableOn (memDomΨSpace U)⟫_ℂ)
      ((mk.b₀ : ℂ) * ⟪(U : MemoryPhaseSpace p mk).η,
        pastHistoryConstCLM mk.hg.integrableOn (memDomΨSpace U)⟫_ℂ)
      ((p.κ : ℂ) * (mk.b₀ : ℂ) *
        ⟪(U : MemoryPhaseSpace p mk).φ.deriv + (U : MemoryPhaseSpace p mk).ψ.val,
          (U : MemoryPhaseSpace p mk).Ψ⟫_ℂ)
      ((p.m : ℂ) * (mk.b₀ : ℂ) *
        ⟪(U : MemoryPhaseSpace p mk).θ, (U : MemoryPhaseSpace p mk).Ψ⟫_ℂ)
    simp only [norm_mul, Complex.norm_of_nonneg p.hρ₂.le, Complex.norm_of_nonneg hb₀.le,
      Complex.norm_of_nonneg mk.bTilde_pos.le, Complex.norm_of_nonneg p.hκ.le,
      Complex.norm_real, Real.norm_eq_abs] at htri
    have hcs1 := mul_le_mul_of_nonneg_left
      (norm_inner_le_norm (𝕜 := ℂ) F.Ψ (U : MemoryPhaseSpace p mk).Ψ) (mul_nonneg p.hρ₂.le hb₀.le)
    have hcs2 := mul_le_mul_of_nonneg_left
      (norm_inner_le_norm (𝕜 := ℂ)
        ((U : MemoryPhaseSpace p mk).φ.deriv + (U : MemoryPhaseSpace p mk).ψ.val)
        (U : MemoryPhaseSpace p mk).Ψ) (mul_nonneg p.hκ.le hb₀.le)
    have hcs3 := mul_le_mul_of_nonneg_left
      (norm_inner_le_norm (𝕜 := ℂ) (U : MemoryPhaseSpace p mk).θ (U : MemoryPhaseSpace p mk).Ψ)
      (mul_nonneg (abs_nonneg p.m) hb₀.le)
    linarith only [htri, hcs1, hcs2, hcs3]
  have ht1 : mk.bTilde * ‖⟪pastHistoryConstCLM mk.hg.integrableOn
        (H1ZeroSpace.ofGrad (U : MemoryPhaseSpace p mk).ψ),
      pastHistoryConstCLM mk.hg.integrableOn (memDomΨSpace U)⟫_ℂ‖ ≤
      |lam| * (δ * ‖(U : MemoryPhaseSpace p mk)‖ ^ 2 + (mk.bTilde * C1) * ‖F‖ ^ 2) := by
    have h := mul_le_mul_of_nonneg_left (hbd1 lam hlam U F hres) mk.bTilde_pos.le
    have hsimp : mk.bTilde * (|lam| * (δ / mk.bTilde * ‖(U : MemoryPhaseSpace p mk)‖ ^ 2 +
        C1 * ‖F‖ ^ 2)) =
        |lam| * (δ * ‖(U : MemoryPhaseSpace p mk)‖ ^ 2 + (mk.bTilde * C1) * ‖F‖ ^ 2) := by
      field_simp [mk.bTilde_pos.ne']
    linarith only [h, hsimp]
  have ht2 : mk.b₀ * ‖⟪(U : MemoryPhaseSpace p mk).η,
      pastHistoryConstCLM mk.hg.integrableOn (memDomΨSpace U)⟫_ℂ‖ ≤
      |lam| * (δ * ‖(U : MemoryPhaseSpace p mk)‖ ^ 2 + (mk.b₀ * C2) * ‖F‖ ^ 2) := by
    have h := mul_le_mul_of_nonneg_left (hbd2 lam hlam U F hres) hb₀.le
    have hsimp : mk.b₀ * (|lam| * (δ / mk.b₀ * ‖(U : MemoryPhaseSpace p mk)‖ ^ 2 +
        C2 * ‖F‖ ^ 2)) =
        |lam| * (δ * ‖(U : MemoryPhaseSpace p mk)‖ ^ 2 + (mk.b₀ * C2) * ‖F‖ ^ 2) := by
      field_simp [hb₀.ne']
    linarith only [h, hsimp]
  have ht3 : mk.b₀ * (p.κ * (‖(U : MemoryPhaseSpace p mk).φ.deriv +
        (U : MemoryPhaseSpace p mk).ψ.val‖ * ‖(U : MemoryPhaseSpace p mk).Ψ‖) +
      |p.m| * (‖(U : MemoryPhaseSpace p mk).θ‖ * ‖(U : MemoryPhaseSpace p mk).Ψ‖)) ≤
      |lam| * (δ * ‖(U : MemoryPhaseSpace p mk)‖ ^ 2 + (mk.b₀ * C3) * ‖F‖ ^ 2) := by
    have h := mul_le_mul_of_nonneg_left (hbd3 lam hlam U F hres) hb₀.le
    have hsimp : mk.b₀ * (δ / mk.b₀ * ‖(U : MemoryPhaseSpace p mk)‖ ^ 2 + C3 * ‖F‖ ^ 2) =
        δ * ‖(U : MemoryPhaseSpace p mk)‖ ^ 2 + (mk.b₀ * C3) * ‖F‖ ^ 2 := by
      field_simp [hb₀.ne']
    rw [hsimp] at h
    exact h.trans (exp_le_abs_mul_of_one_le hlam
      (add_nonneg (mul_nonneg hδ.le (sq_nonneg _))
        (mul_nonneg (mul_nonneg hb₀.le hC3.le) (sq_nonneg _))))
  have ht4 : p.ρ₂ * mk.b₀ * (‖F.Ψ‖ * ‖(U : MemoryPhaseSpace p mk).Ψ‖) ≤
      |lam| * (δ * ‖(U : MemoryPhaseSpace p mk)‖ ^ 2 + C4 * ‖F‖ ^ 2) := by
    have hprod := mul_le_mul (MemoryPhaseSpace.norm_Ψ_le F)
      (MemoryPhaseSpace.norm_Ψ_le (U : MemoryPhaseSpace p mk)) (norm_nonneg _)
      (mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)) (norm_nonneg _))
    have hmul := mul_le_mul_of_nonneg_left hprod (mul_nonneg p.hρ₂.le hb₀.le)
    have hsimp : p.ρ₂ * mk.b₀ * (((Real.sqrt p.ρ₂)⁻¹ * ‖F‖) *
        ((Real.sqrt p.ρ₂)⁻¹ * ‖(U : MemoryPhaseSpace p mk)‖)) =
        mk.b₀ * (‖(U : MemoryPhaseSpace p mk)‖ * ‖F‖) := by
      have hsq : (Real.sqrt p.ρ₂)⁻¹ * (Real.sqrt p.ρ₂)⁻¹ = p.ρ₂⁻¹ := by
        rw [← mul_inv, Real.mul_self_sqrt p.hρ₂.le]
      calc p.ρ₂ * mk.b₀ * (((Real.sqrt p.ρ₂)⁻¹ * ‖F‖) *
              ((Real.sqrt p.ρ₂)⁻¹ * ‖(U : MemoryPhaseSpace p mk)‖))
          = (p.ρ₂ * ((Real.sqrt p.ρ₂)⁻¹ * (Real.sqrt p.ρ₂)⁻¹)) *
              (mk.b₀ * (‖(U : MemoryPhaseSpace p mk)‖ * ‖F‖)) := by ring
        _ = (p.ρ₂ * p.ρ₂⁻¹) * (mk.b₀ * (‖(U : MemoryPhaseSpace p mk)‖ * ‖F‖)) := by rw [hsq]
        _ = mk.b₀ * (‖(U : MemoryPhaseSpace p mk)‖ * ‖F‖) := by
            rw [mul_inv_cancel₀ p.hρ₂.ne', one_mul]
    have hy := exp_absorb_uf (c := mk.b₀) (NU := ‖(U : MemoryPhaseSpace p mk)‖) (NF := ‖F‖) hδ
    have hle : p.ρ₂ * mk.b₀ * (‖F.Ψ‖ * ‖(U : MemoryPhaseSpace p mk).Ψ‖) ≤
        δ * ‖(U : MemoryPhaseSpace p mk)‖ ^ 2 + C4 * ‖F‖ ^ 2 := by
      dsimp only [C4]; linarith only [hmul, hsimp, hy]
    exact hle.trans (exp_le_abs_mul_of_one_le hlam
      (add_nonneg (mul_nonneg hδ.le (sq_nonneg _)) (mul_nonneg hC4_nn (sq_nonneg _))))
  have htot : |lam| * (D * ‖(U : MemoryPhaseSpace p mk).Ψ‖ ^ 2) ≤
      |lam| * (D * (ε * ‖(U : MemoryPhaseSpace p mk)‖ ^ 2 + C * ‖F‖ ^ 2)) := by
    have hsum_eq :
        D * (ε * ‖(U : MemoryPhaseSpace p mk)‖ ^ 2 + C * ‖F‖ ^ 2) =
        4 * δ * ‖(U : MemoryPhaseSpace p mk)‖ ^ 2 +
          (mk.bTilde * C1 + mk.b₀ * C2 + mk.b₀ * C3 + C4) * ‖F‖ ^ 2 := by
      dsimp only [C, δ]; field_simp [hD.ne']
    rw [hsum_eq]
    linarith only [hnorm_rhs, ht1, ht2, ht3, ht4]
  exact le_of_mul_le_mul_left (le_of_mul_le_mul_left htot hlam_pos) hD

/-- `Lemma 3.16` (repaired with sharp hypothesis `0 < mk.b₀`):
for every `ε > 0` there exists `C > 0` (independent of `lam, U, F`) such that
`‖U.ψ.deriv‖² ≤ ε * ‖U‖² + C * ‖F‖²` whenever `1 ≤ |lam|` and `(i lam I - A₂) U = F`. -/
theorem memory_estimate_psix (p : BridgeParameters) (mk : MemoryKernel p) (hb₀ : 0 < mk.b₀)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C > 0, ∀ (lam : ℝ), 1 ≤ |lam| →
      ∀ (U : (memoryOp p mk).domain) (F : MemoryPhaseSpace p mk),
        ((lam : ℂ) * Complex.I) • (U : MemoryPhaseSpace p mk) - memoryOp p mk U = F →
        ‖(U : MemoryPhaseSpace p mk).ψ.deriv‖ ^ 2 ≤
          ε * ‖(U : MemoryPhaseSpace p mk)‖ ^ 2 + C * ‖F‖ ^ 2 := by
  let δ : ℝ := mk.bTilde * ε / 5
  have hδ : 0 < δ := by have := mk.bTilde_pos; dsimp only [δ]; positivity
  obtain ⟨C1, hC1, hbd1⟩ := memory_estimate_Psi p mk hb₀ (ε := δ / p.ρ₂) (div_pos hδ p.hρ₂)
  obtain ⟨C2, hC2, hbd2⟩ := memory_bound_inner_η_const_Ψ p mk hδ
  obtain ⟨C3, hC3, hbd3⟩ := memory_bound_coupling_inner_Ψ p mk hδ
  let C4 : ℝ := 1 / (4 * δ)
  have hC4_nn : 0 ≤ C4 := by dsimp only [C4]; positivity
  let C : ℝ := (p.ρ₂ * C1 + C2 + C3 + 2 * C4) / mk.bTilde
  have hC : 0 < C := by have := p.hρ₂; have := mk.bTilde_pos; dsimp only [C]; positivity
  refine ⟨C, hC, fun lam hlam U F hres ↦ ?_⟩
  have hlam_pos : 0 < |lam| := lt_of_lt_of_le zero_lt_one hlam
  have hhh := memory_eq_hh hres
  have heq5 := ((memory_resolvent_imag_eq_iff p mk lam U F).mp hres).2.2.2.2.1
  have hΨ_der : (memDomΨH1 U).deriv =
      ((lam : ℂ) * Complex.I) • (U : MemoryPhaseSpace p mk).ψ.deriv - F.ψ.deriv := by
    have hd := congrArg H1ZeroGrad.deriv heq5
    rw [H1ZeroGrad.deriv_sub, H1ZeroGrad.deriv_smul] at hd
    rw [← hd]; abel
  have hsub_ip :
      ⟪(U : MemoryPhaseSpace p mk).ψ.deriv, (memDomΨH1 U).deriv⟫_ℂ =
        ((lam : ℂ) * Complex.I) *
          ⟪(U : MemoryPhaseSpace p mk).ψ.deriv, (U : MemoryPhaseSpace p mk).ψ.deriv⟫_ℂ -
        ⟪(U : MemoryPhaseSpace p mk).ψ.deriv, F.ψ.deriv⟫_ℂ := by
    rw [hΨ_der, inner_sub_right, inner_smul_right]
  have heqpsix :
      ((lam : ℂ) * Complex.I * (mk.bTilde : ℂ)) *
          ⟪(U : MemoryPhaseSpace p mk).ψ.deriv, (U : MemoryPhaseSpace p mk).ψ.deriv⟫_ℂ =
        ((lam : ℂ) * Complex.I * (p.ρ₂ : ℂ)) *
          ⟪(U : MemoryPhaseSpace p mk).Ψ, (U : MemoryPhaseSpace p mk).Ψ⟫_ℂ +
        (mk.bTilde : ℂ) * ⟪(U : MemoryPhaseSpace p mk).ψ.deriv, F.ψ.deriv⟫_ℂ -
        (p.κ : ℂ) * ⟪(U : MemoryPhaseSpace p mk).φ.deriv + (U : MemoryPhaseSpace p mk).ψ.val,
          (U : MemoryPhaseSpace p mk).Ψ⟫_ℂ -
        ⟪(U : MemoryPhaseSpace p mk).η,
          pastHistoryConstCLM mk.hg.integrableOn (memDomΨSpace U)⟫_ℂ +
        (p.m : ℂ) * ⟪(U : MemoryPhaseSpace p mk).θ, (U : MemoryPhaseSpace p mk).Ψ⟫_ℂ +
        (p.ρ₂ : ℂ) * ⟪F.Ψ, (U : MemoryPhaseSpace p mk).Ψ⟫_ℂ := by
    linear_combination hhh - (mk.bTilde : ℂ) * hsub_ip
  have hlhs_norm :
      ‖((lam : ℂ) * Complex.I * (mk.bTilde : ℂ)) *
        ⟪(U : MemoryPhaseSpace p mk).ψ.deriv, (U : MemoryPhaseSpace p mk).ψ.deriv⟫_ℂ‖ =
      |lam| * (mk.bTilde * ‖(U : MemoryPhaseSpace p mk).ψ.deriv‖ ^ 2) := by
    rw [exp_inner_self_eq_ofReal_norm_sq, norm_mul, norm_mul, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, Complex.norm_I, mul_one, Complex.norm_of_nonneg mk.bTilde_pos.le,
      Complex.norm_of_nonneg (sq_nonneg _)]
    ring
  have hnorm_rhs :
      |lam| * (mk.bTilde * ‖(U : MemoryPhaseSpace p mk).ψ.deriv‖ ^ 2) ≤
        |lam| * (p.ρ₂ * ‖(U : MemoryPhaseSpace p mk).Ψ‖ ^ 2) +
        mk.bTilde * (‖(U : MemoryPhaseSpace p mk).ψ.deriv‖ * ‖F.ψ.deriv‖) +
        (p.κ * (‖(U : MemoryPhaseSpace p mk).φ.deriv + (U : MemoryPhaseSpace p mk).ψ.val‖ *
            ‖(U : MemoryPhaseSpace p mk).Ψ‖) +
          |p.m| * (‖(U : MemoryPhaseSpace p mk).θ‖ * ‖(U : MemoryPhaseSpace p mk).Ψ‖)) +
        ‖⟪(U : MemoryPhaseSpace p mk).η,
          pastHistoryConstCLM mk.hg.integrableOn (memDomΨSpace U)⟫_ℂ‖ +
        p.ρ₂ * (‖F.Ψ‖ * ‖(U : MemoryPhaseSpace p mk).Ψ‖) := by
    rw [← hlhs_norm, heqpsix]
    have htri := exp_norm_add_sub_sub_add_add_le
      (((lam : ℂ) * Complex.I * (p.ρ₂ : ℂ)) *
        ⟪(U : MemoryPhaseSpace p mk).Ψ, (U : MemoryPhaseSpace p mk).Ψ⟫_ℂ)
      ((mk.bTilde : ℂ) * ⟪(U : MemoryPhaseSpace p mk).ψ.deriv, F.ψ.deriv⟫_ℂ)
      ((p.κ : ℂ) * ⟪(U : MemoryPhaseSpace p mk).φ.deriv + (U : MemoryPhaseSpace p mk).ψ.val,
        (U : MemoryPhaseSpace p mk).Ψ⟫_ℂ)
      ⟪(U : MemoryPhaseSpace p mk).η,
        pastHistoryConstCLM mk.hg.integrableOn (memDomΨSpace U)⟫_ℂ
      ((p.m : ℂ) * ⟪(U : MemoryPhaseSpace p mk).θ, (U : MemoryPhaseSpace p mk).Ψ⟫_ℂ)
      ((p.ρ₂ : ℂ) * ⟪F.Ψ, (U : MemoryPhaseSpace p mk).Ψ⟫_ℂ)
    refine htri.trans ?_
    rw [exp_inner_self_eq_ofReal_norm_sq]
    simp only [norm_mul, Complex.norm_of_nonneg p.hρ₂.le, Complex.norm_of_nonneg mk.bTilde_pos.le,
      Complex.norm_of_nonneg p.hκ.le, Complex.norm_of_nonneg (sq_nonneg _),
      Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one]
    have hcs1 := mul_le_mul_of_nonneg_left
      (norm_inner_le_norm (𝕜 := ℂ) (U : MemoryPhaseSpace p mk).ψ.deriv F.ψ.deriv) mk.bTilde_pos.le
    have hcs2 := mul_le_mul_of_nonneg_left
      (norm_inner_le_norm (𝕜 := ℂ)
        ((U : MemoryPhaseSpace p mk).φ.deriv + (U : MemoryPhaseSpace p mk).ψ.val)
        (U : MemoryPhaseSpace p mk).Ψ) p.hκ.le
    have hcs3 := mul_le_mul_of_nonneg_left
      (norm_inner_le_norm (𝕜 := ℂ) (U : MemoryPhaseSpace p mk).θ (U : MemoryPhaseSpace p mk).Ψ)
      (abs_nonneg p.m)
    have hcs4 := mul_le_mul_of_nonneg_left
      (norm_inner_le_norm (𝕜 := ℂ) F.Ψ (U : MemoryPhaseSpace p mk).Ψ) p.hρ₂.le
    linarith only [hcs1, hcs2, hcs3, hcs4]
  have ht1 : |lam| * (p.ρ₂ * ‖(U : MemoryPhaseSpace p mk).Ψ‖ ^ 2) ≤
      |lam| * (δ * ‖(U : MemoryPhaseSpace p mk)‖ ^ 2 + (p.ρ₂ * C1) * ‖F‖ ^ 2) := by
    have h := mul_le_mul_of_nonneg_left (hbd1 lam hlam U F hres) p.hρ₂.le
    have hsimp : p.ρ₂ * (δ / p.ρ₂ * ‖(U : MemoryPhaseSpace p mk)‖ ^ 2 + C1 * ‖F‖ ^ 2) =
        δ * ‖(U : MemoryPhaseSpace p mk)‖ ^ 2 + (p.ρ₂ * C1) * ‖F‖ ^ 2 := by
      field_simp [p.hρ₂.ne']
    rw [hsimp] at h
    exact mul_le_mul_of_nonneg_left h (abs_nonneg lam)
  have ht2 : mk.bTilde * (‖(U : MemoryPhaseSpace p mk).ψ.deriv‖ * ‖F.ψ.deriv‖) ≤
      |lam| * (δ * ‖(U : MemoryPhaseSpace p mk)‖ ^ 2 + C4 * ‖F‖ ^ 2) := by
    have hprod := mul_le_mul (MemoryPhaseSpace.norm_ψ_deriv_le (U : MemoryPhaseSpace p mk))
      (MemoryPhaseSpace.norm_ψ_deriv_le F) (norm_nonneg _)
      (mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)) (norm_nonneg _))
    have hmul := mul_le_mul_of_nonneg_left hprod mk.bTilde_pos.le
    have hsimp : mk.bTilde * (((Real.sqrt mk.bTilde)⁻¹ * ‖(U : MemoryPhaseSpace p mk)‖) *
        ((Real.sqrt mk.bTilde)⁻¹ * ‖F‖)) = ‖(U : MemoryPhaseSpace p mk)‖ * ‖F‖ := by
      have hsq : (Real.sqrt mk.bTilde)⁻¹ * (Real.sqrt mk.bTilde)⁻¹ = mk.bTilde⁻¹ := by
        rw [← mul_inv, Real.mul_self_sqrt mk.bTilde_pos.le]
      calc mk.bTilde * (((Real.sqrt mk.bTilde)⁻¹ * ‖(U : MemoryPhaseSpace p mk)‖) *
              ((Real.sqrt mk.bTilde)⁻¹ * ‖F‖))
          = (mk.bTilde * ((Real.sqrt mk.bTilde)⁻¹ * (Real.sqrt mk.bTilde)⁻¹)) *
              (‖(U : MemoryPhaseSpace p mk)‖ * ‖F‖) := by ring
        _ = (mk.bTilde * mk.bTilde⁻¹) * (‖(U : MemoryPhaseSpace p mk)‖ * ‖F‖) := by rw [hsq]
        _ = ‖(U : MemoryPhaseSpace p mk)‖ * ‖F‖ := by
            rw [mul_inv_cancel₀ mk.bTilde_pos.ne', one_mul]
    have hy := exp_absorb_uf (c := 1) (NU := ‖(U : MemoryPhaseSpace p mk)‖) (NF := ‖F‖) hδ
    have hle : mk.bTilde * (‖(U : MemoryPhaseSpace p mk).ψ.deriv‖ * ‖F.ψ.deriv‖) ≤
        δ * ‖(U : MemoryPhaseSpace p mk)‖ ^ 2 + C4 * ‖F‖ ^ 2 := by
      dsimp only [C4]; linarith only [hmul, hsimp, hy]
    exact hle.trans (exp_le_abs_mul_of_one_le hlam
      (add_nonneg (mul_nonneg hδ.le (sq_nonneg _)) (mul_nonneg hC4_nn (sq_nonneg _))))
  have ht3 : p.κ * (‖(U : MemoryPhaseSpace p mk).φ.deriv + (U : MemoryPhaseSpace p mk).ψ.val‖ *
        ‖(U : MemoryPhaseSpace p mk).Ψ‖) +
      |p.m| * (‖(U : MemoryPhaseSpace p mk).θ‖ * ‖(U : MemoryPhaseSpace p mk).Ψ‖) ≤
      |lam| * (δ * ‖(U : MemoryPhaseSpace p mk)‖ ^ 2 + C3 * ‖F‖ ^ 2) :=
    (hbd3 lam hlam U F hres).trans (exp_le_abs_mul_of_one_le hlam
      (add_nonneg (mul_nonneg hδ.le (sq_nonneg _)) (mul_nonneg hC3.le (sq_nonneg _))))
  have ht4 := hbd2 lam hlam U F hres
  have ht5 : p.ρ₂ * (‖F.Ψ‖ * ‖(U : MemoryPhaseSpace p mk).Ψ‖) ≤
      |lam| * (δ * ‖(U : MemoryPhaseSpace p mk)‖ ^ 2 + C4 * ‖F‖ ^ 2) := by
    have hprod := mul_le_mul (MemoryPhaseSpace.norm_Ψ_le F)
      (MemoryPhaseSpace.norm_Ψ_le (U : MemoryPhaseSpace p mk)) (norm_nonneg _)
      (mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)) (norm_nonneg _))
    have hmul := mul_le_mul_of_nonneg_left hprod p.hρ₂.le
    have hsimp : p.ρ₂ * (((Real.sqrt p.ρ₂)⁻¹ * ‖F‖) *
        ((Real.sqrt p.ρ₂)⁻¹ * ‖(U : MemoryPhaseSpace p mk)‖)) =
        ‖(U : MemoryPhaseSpace p mk)‖ * ‖F‖ := by
      have hsq : (Real.sqrt p.ρ₂)⁻¹ * (Real.sqrt p.ρ₂)⁻¹ = p.ρ₂⁻¹ := by
        rw [← mul_inv, Real.mul_self_sqrt p.hρ₂.le]
      calc p.ρ₂ * (((Real.sqrt p.ρ₂)⁻¹ * ‖F‖) *
              ((Real.sqrt p.ρ₂)⁻¹ * ‖(U : MemoryPhaseSpace p mk)‖))
          = (p.ρ₂ * ((Real.sqrt p.ρ₂)⁻¹ * (Real.sqrt p.ρ₂)⁻¹)) *
              (‖(U : MemoryPhaseSpace p mk)‖ * ‖F‖) := by ring
        _ = (p.ρ₂ * p.ρ₂⁻¹) * (‖(U : MemoryPhaseSpace p mk)‖ * ‖F‖) := by rw [hsq]
        _ = ‖(U : MemoryPhaseSpace p mk)‖ * ‖F‖ := by rw [mul_inv_cancel₀ p.hρ₂.ne', one_mul]
    have hy := exp_absorb_uf (c := 1) (NU := ‖(U : MemoryPhaseSpace p mk)‖) (NF := ‖F‖) hδ
    have hle : p.ρ₂ * (‖F.Ψ‖ * ‖(U : MemoryPhaseSpace p mk).Ψ‖) ≤
        δ * ‖(U : MemoryPhaseSpace p mk)‖ ^ 2 + C4 * ‖F‖ ^ 2 := by
      dsimp only [C4]; linarith only [hmul, hsimp, hy]
    exact hle.trans (exp_le_abs_mul_of_one_le hlam
      (add_nonneg (mul_nonneg hδ.le (sq_nonneg _)) (mul_nonneg hC4_nn (sq_nonneg _))))
  have htot : |lam| * (mk.bTilde * ‖(U : MemoryPhaseSpace p mk).ψ.deriv‖ ^ 2) ≤
      |lam| * (mk.bTilde * (ε * ‖(U : MemoryPhaseSpace p mk)‖ ^ 2 + C * ‖F‖ ^ 2)) := by
    have hsum_eq :
        mk.bTilde * (ε * ‖(U : MemoryPhaseSpace p mk)‖ ^ 2 + C * ‖F‖ ^ 2) =
        5 * δ * ‖(U : MemoryPhaseSpace p mk)‖ ^ 2 + (p.ρ₂ * C1 + C2 + C3 + 2 * C4) * ‖F‖ ^ 2 := by
      dsimp only [C, δ]; field_simp [mk.bTilde_pos.ne']
    rw [hsum_eq]
    linarith only [hnorm_rhs, ht1, ht2, ht3, ht4, ht5]
  exact le_of_mul_le_mul_left (le_of_mul_le_mul_left htot hlam_pos) mk.bTilde_pos

end BendingBounds

/-! ### 5. Uniform Resolvent Bound and `Theorem 3.3` -/

section MainTheorem

/-- **Step 2 uniform high-frequency imaginary-axis resolvent bound**: when `0 < mk.b₀`,
there exists `C > 0` (independent of `lam, U, F`) such that `‖U‖ ≤ C * ‖F‖` whenever
`1 ≤ |lam|` and `(i lam I - A₂) U = F`. -/
theorem memory_resolvent_uniform_bound (p : BridgeParameters) (mk : MemoryKernel p)
    (hb₀ : 0 < mk.b₀) :
    ∃ C > 0, ∀ (lam : ℝ), 1 ≤ |lam| →
      ∀ (U : (memoryOp p mk).domain) (F : MemoryPhaseSpace p mk),
        ((lam : ℂ) * Complex.I) • (U : MemoryPhaseSpace p mk) - memoryOp p mk U = F →
        ‖(U : MemoryPhaseSpace p mk)‖ ≤ C * ‖F‖ := by
  let S : ℝ := p.α + p.ρ₁ + p.ρ₂ + mk.bTilde + p.β + p.κ + p.ρ₃
  have hS : 0 < S := by
    have := p.hα; have := p.hρ₁; have := p.hρ₂; have := mk.bTilde_pos
    have := p.hβ; have := p.hκ; have := p.hρ₃
    dsimp only [S]; positivity
  let ε : ℝ := 1 / (4 * S)
  have hε : 0 < ε := by dsimp only [ε]; positivity
  obtain ⟨C5, hC5, hfive⟩ := memory_five_resolvent_estimates p mk hε
  obtain ⟨CΨ, hCΨ, hΨ⟩ := memory_estimate_Psi p mk hb₀ hε
  obtain ⟨Cψ, hCψ, hψ⟩ := memory_estimate_psix p mk hb₀ hε
  let D : ℝ := p.ρ * p.γ⁻¹ + p.τ * p.σ⁻¹ + 2 / mk.κ₁
  let Ctot : ℝ := 2 * ((p.α + p.ρ₁ + p.β + p.κ + p.ρ₃) * C5 + p.ρ₂ * CΨ + mk.bTilde * Cψ + D ^ 2)
  have hCtot : 0 < Ctot := by
    have := p.hα; have := p.hρ₁; have := p.hβ; have := p.hκ; have := p.hρ₃
    have := p.hρ₂; have := mk.bTilde_pos
    dsimp only [Ctot]; positivity
  refine ⟨Real.sqrt Ctot, Real.sqrt_pos.mpr hCtot, fun lam hlam U F hres ↦ ?_⟩
  obtain ⟨hux, hθ, hφψ, hφu, hΦ⟩ := hfive lam hlam U F hres
  have hPsi := hΨ lam hlam U F hres
  have hpsix := hψ lam hlam U F hres
  have hv := mul_le_mul_of_nonneg_left (memory_estimate_v hres) p.hρ.le
  have hq := mul_le_mul_of_nonneg_left (memory_estimate_q hres) p.hτ.le
  have hη := memory_estimate_eta hres
  have hdiss : p.ρ * ‖((U : MemoryPhaseSpace p mk).v : L2Interval p.L)‖ ^ 2 +
      p.τ * ‖(U : MemoryPhaseSpace p mk).q‖ ^ 2 + ‖(U : MemoryPhaseSpace p mk).η‖ ^ 2 ≤
      (1 / 4 : ℝ) * ‖(U : MemoryPhaseSpace p mk)‖ ^ 2 + D ^ 2 * ‖F‖ ^ 2 := by
    have hsum : p.ρ * ‖((U : MemoryPhaseSpace p mk).v : L2Interval p.L)‖ ^ 2 +
        p.τ * ‖(U : MemoryPhaseSpace p mk).q‖ ^ 2 + ‖(U : MemoryPhaseSpace p mk).η‖ ^ 2 ≤
        D * (‖(U : MemoryPhaseSpace p mk)‖ * ‖F‖) := by
      dsimp only [D]; linarith only [hv, hq, hη]
    have hy := exp_absorb_uf (c := D) (δ := 1 / 4) (NU := ‖(U : MemoryPhaseSpace p mk)‖)
      (NF := ‖F‖) (by norm_num)
    have h4 : D ^ 2 / (4 * (1 / 4 : ℝ)) = D ^ 2 := by ring
    rw [h4] at hy
    linarith only [hsum, hy]
  have hw1 := mul_le_mul_of_nonneg_left hux p.hα.le
  have hw2 := mul_le_mul_of_nonneg_left hΦ p.hρ₁.le
  have hw3 := mul_le_mul_of_nonneg_left hPsi p.hρ₂.le
  have hw4 := mul_le_mul_of_nonneg_left hpsix mk.bTilde_pos.le
  have hw5 := mul_le_mul_of_nonneg_left hφu p.hβ.le
  have hw6 := mul_le_mul_of_nonneg_left hφψ p.hκ.le
  have hw7 := mul_le_mul_of_nonneg_left hθ p.hρ₃.le
  have hSε : S * ε = 1 / 4 := by dsimp only [ε]; field_simp [hS.ne']
  have hnorm_sq := MemoryPhaseSpace.norm_sq_eq p mk (U : MemoryPhaseSpace p mk)
  have hsq : ‖(U : MemoryPhaseSpace p mk)‖ ^ 2 ≤ (Real.sqrt Ctot * ‖F‖) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hCtot.le]
    have hcoeff : (p.α + p.ρ₁ + p.ρ₂ + mk.bTilde + p.β + p.κ + p.ρ₃) * ε = 1 / 4 := hSε
    have hcomb : ‖(U : MemoryPhaseSpace p mk)‖ ^ 2 ≤
        (1 / 2 : ℝ) * ‖(U : MemoryPhaseSpace p mk)‖ ^ 2 + (Ctot / 2) * ‖F‖ ^ 2 := by
      dsimp only [Ctot]
      nlinarith only [hnorm_sq, hdiss, hw1, hw2, hw3, hw4, hw5, hw6, hw7, hcoeff]
    linarith only [hcomb]
  exact le_of_pow_le_pow_left₀ two_ne_zero
    (mul_nonneg (Real.sqrt_nonneg Ctot) (norm_nonneg F)) hsq

/-- **`Theorem 3.3`** (repaired with sharp hypothesis `0 < mk.b₀`):
for every `p : BridgeParameters` and every positive-mass exponential memory kernel
`mk : MemoryKernel p` (`0 < mk.b₀`, equivalently `0 < mk.g 0`), the viscoelastic
$C_0$-contraction semigroup `memorySemigroup p mk` on $\mathcal{H}_2$ is uniformly exponentially
stable (without any equal-wave-speed restriction). -/
theorem exponentialStability_memory (p : BridgeParameters) (mk : MemoryKernel p)
    (hb₀ : 0 < mk.b₀) :
    (memorySemigroup p mk).toStronglyContinuousSemigroup.IsUniformlyExponentiallyStable := by
  obtain ⟨C, hC, hbound⟩ := memory_resolvent_uniform_bound p mk hb₀
  have hgen := memorySemigroup_complexGenerator p mk
  have himag : ∀ ω : ℝ, (ω : ℂ) * Complex.I ∈
      ((memorySemigroup p mk).toStronglyContinuousSemigroup.complexGenerator
        (memorySemigroup_isComplexLinear p mk)).resolventSet := fun ω ↦ by
    rw [hgen]
    exact imag_mem_resolventSet_memoryOp p mk ω
  have hbd : ∀ ω : ℝ, 1 ≤ |ω| →
      ∀ U : ((memorySemigroup p mk).toStronglyContinuousSemigroup.complexGenerator
        (memorySemigroup_isComplexLinear p mk)).domain,
        ‖(U : MemoryPhaseSpace p mk)‖ ≤
          C * ‖((ω : ℂ) * Complex.I) • (U : MemoryPhaseSpace p mk) -
            (memorySemigroup p mk).toStronglyContinuousSemigroup.complexGenerator
              (memorySemigroup_isComplexLinear p mk) U‖ := by
    rw [hgen]
    intro ω hω U
    exact hbound ω hω U _ rfl
  exact (memorySemigroup p mk).isUniformlyExponentiallyStable_of_large_imag_resolvent_bound
    (memorySemigroup_isComplexLinear p mk) himag zero_le_one hC hbd

/-- **Operator-norm form of `Theorem 3.3` (sentence 1, repaired with
`0 < mk.b₀`)**: there exist constants $\alpha, \beta > 0$ independent of $t$ such that
$\|e^{\mathcal{A}_2 t}\|_{\mathcal{L}(\mathcal{H}_2)} \le \alpha e^{-\beta t}$ for all
$t \ge 0$. The second sentence of `Theorem 3.3`
(`Suspension-Bridge-Cattaneo-Heat3.tex:1133`), asserting $\beta = \min\{\gamma, \sigma,
\kappa_1/2\} / C$ with $C > 0$ depending only on the structural parameters, is false even under
`0 < mk.b₀` and is formally disproved in `RateFormulaCounterexample.lean`
(`counterexample_exponentialStability_rate_formula`). -/
theorem exponentialStability_memory_opNorm (p : BridgeParameters) (mk : MemoryKernel p)
    (hb₀ : 0 < mk.b₀) :
    ∃ α β : ℝ, 0 < α ∧ 0 < β ∧ ∀ t : ℝ, 0 ≤ t →
      ‖(memorySemigroup p mk).toStronglyContinuousSemigroup.realOperator t‖ ≤
        α * Real.exp (-β * t) := by
  obtain ⟨β, hβ, α, hgb⟩ :=
    (TauCeti.Semigroups.StronglyContinuousSemigroup.isUniformlyExponentiallyStable_iff _).mp
      (exponentialStability_memory p mk hb₀)
  exact ⟨α, β, lt_of_lt_of_le zero_lt_one hgb.one_le, hβ, fun t ht ↦ hgb.bound t ht⟩

/-- Non-vacuity witness for `exponentialStability_memory` on `BridgeParameters.unitEqualSpeeds`
with the positive-mass exponential memory kernel `MemoryKernel.expKernel`. -/
theorem exponentialStability_memory_unitWitness :
    TauCeti.Semigroups.StronglyContinuousSemigroup.IsUniformlyExponentiallyStable
      (memorySemigroup BridgeParameters.unitEqualSpeeds
        (MemoryKernel.expKernel
          BridgeParameters.unitEqualSpeeds)).toStronglyContinuousSemigroup :=
  exponentialStability_memory BridgeParameters.unitEqualSpeeds
    (MemoryKernel.expKernel BridgeParameters.unitEqualSpeeds)
    (MemoryKernel.expKernel_b₀_pos BridgeParameters.unitEqualSpeeds)

end MainTheorem

end Papers.arxiv_2606_12786

end
