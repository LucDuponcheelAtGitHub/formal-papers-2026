module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Artur Kawalec, "Analytical continuation of
   prime zeta function for $\Re(s)>\frac{1}{2}$ assuming (RH)", arXiv:2603.25076v2,
   https://arxiv.org/abs/2603.25076v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.LSeries.RiemannHypothesis
public import Papers.arxiv_2603_25076.BranchCutAndZetaIdentity

/-!
# Main Theorems and Unconditionalized RH Consequences (`arXiv:2603.25076v2`)

This module provides the headline unconditionalized formulations of Theorem 1 and Eqs (3), (11),
(12), (14), (15) from Artur Kawalec, *Analytical continuation of prime zeta function for
$\Re(s)>\frac{1}{2}$ assuming (RH)* (`arXiv:2603.25076v2`), together with concrete domain and
branch-cut sanity checks.

Every unconditionalized headline theorem below applies `PaperLib.RiemannZeta.re_eq_half_of_eq_zero`
(from `PaperLib.NumberTheory.LSeries.RiemannHypothesis`) to the corresponding conditional `_of_rh`
theorem in `AnalyticContinuation` and `BranchCutAndZetaIdentity`, while
`exists_primeZeta_asymptotic_of_rh` and the domain-membership/branch-value witnesses depend only on
standard Lean axioms.

## Main declarations

- **Theorem 1 / Eq (3) headline results**:
  `Papers.arxiv_2603_25076.differentiableOn_primeZetaCont`,
  `Papers.arxiv_2603_25076.eqOn_primeZetaCont`,
  `Papers.arxiv_2603_25076.isBigO_primeZetaCont_sub_partial_add_expIntegralE1`,
  `Papers.arxiv_2603_25076.tendsto_primeZetaCont`
- **Eq (11), (12), (14), (15) headline estimates**:
  `Papers.arxiv_2603_25076.isBigO_primeCountingStd_sub_pvLogIntegral_of_rh`,
  `Papers.arxiv_2603_25076.isBigO_primeCountingStd_sub_pvLogIntegral`,
  `Papers.arxiv_2603_25076.isBigO_primeCountingAvg_sub_pvLogIntegral`,
  `Papers.arxiv_2603_25076.integrableOn_Ioi_remainder`,
  `Papers.arxiv_2603_25076.primeZetaContAt_eq_primeZetaCont`,
  `Papers.arxiv_2603_25076.isBigO_remainder_integral`,
  `Papers.arxiv_2603_25076.isBigO_boundary_std`,
  `Papers.arxiv_2603_25076.isBigO_boundary_avg`,
  `Papers.arxiv_2603_25076.tendsto_primeZetaCont_with_boundary`
- **Branch cut, pole singularity, and zeta identity**:
  `Papers.arxiv_2603_25076.tendsto_primeZetaCont_nhdsGT_zero`,
  `Papers.arxiv_2603_25076.tendsto_primeZetaCont_nhdsLT_zero`,
  `Papers.arxiv_2603_25076.primeZetaCont_branchCut_jump`,
  `Papers.arxiv_2603_25076.not_continuousAt_primeZetaCont_of_mem_Ioo`,
  `Papers.arxiv_2603_25076.tendsto_norm_primeZetaCont_nhdsNE_one`,
  `Papers.arxiv_2603_25076.not_tendsto_primeZetaCont_nhdsNE_one`,
  `Papers.arxiv_2603_25076.exp_primeZetaCont_add_higherPowerSum_of_mem_slitHalfPlane`,
  `Papers.arxiv_2603_25076.exp_primeZetaCont_add_higherPowerSum`,
  `Papers.arxiv_2603_25076.re_primeZetaCont_add_higherPowerSum_eq_log_norm_riemannZeta`
- **Concrete domain and Section 3 sanity witnesses**:
  `Papers.arxiv_2603_25076.two_mem_slitHalfPlane`,
  `Papers.arxiv_2603_25076.three_quarters_add_I_mem_slitHalfPlane`,
  `Papers.arxiv_2603_25076.three_quarters_not_mem_slitHalfPlane`,
  `Papers.arxiv_2603_25076.one_not_mem_slitHalfPlane`,
  `Papers.arxiv_2603_25076.primeZetaCont_two_eq_primeZeta_two`,
  `Papers.arxiv_2603_25076.primeZetaCont_im_three_quarters`,
  `Papers.arxiv_2603_25076.tendsto_primeZetaCont_three_quarters_add_I`

## Source correspondence

- `prime_zeta_stieljes_analytical_cont_new_paper_26mar26_final2.tex`:
  - Theorem 1 / Eq (3) (L52–60): `differentiableOn_primeZetaCont`, `eqOn_primeZetaCont`,
    `isBigO_primeZetaCont_sub_partial_add_expIntegralE1`, `tendsto_primeZetaCont`.
  - Eq (11) (L104–108): `isBigO_primeCountingStd_sub_pvLogIntegral_of_rh`,
    `isBigO_primeCountingStd_sub_pvLogIntegral`, `isBigO_primeCountingAvg_sub_pvLogIntegral`.
  - Eq (12) (L111–120): `integrableOn_Ioi_remainder`, `primeZetaContAt_eq_primeZetaCont`,
    `isBigO_remainder_integral`.
  - Eq (14)–(15) (L130–138): `isBigO_boundary_std`, `isBigO_boundary_avg`,
    `tendsto_primeZetaCont_with_boundary`, `primeZetaCont_branchCut_jump`,
    `not_continuousAt_primeZetaCont_of_mem_Ioo`, `tendsto_norm_primeZetaCont_nhdsNE_one`,
    `not_tendsto_primeZetaCont_nhdsNE_one`.
  - Section 3 vertical line $\sigma = 0.75$ and branch-cut real part (L140–162):
    `three_quarters_add_I_mem_slitHalfPlane`, `three_quarters_not_mem_slitHalfPlane`,
    `primeZetaCont_im_three_quarters`, `tendsto_primeZetaCont_three_quarters_add_I`,
    `re_primeZetaCont_add_higherPowerSum_eq_log_norm_riemannZeta`.

## Formalization notes

None beyond the notes documented in `ExpIntegralAndCounting`, `StieltjesRemainder`, and
`AnalyticContinuation`.
-/

public section

namespace Papers.arxiv_2603_25076

open Asymptotics Complex Filter MeasureTheory Real Set
open scoped Topology

/-! ### Unconditionalized Headline Theorems (via `PaperLib.RiemannZeta.re_eq_half_of_eq_zero`) -/

/-- **Holomorphicity part of Theorem 1**: `primeZetaCont` is complex differentiable on
`slitHalfPlane` (applying `PaperLib.RiemannZeta.re_eq_half_of_eq_zero` to
`differentiableOn_primeZetaCont_of_rh`). -/
theorem differentiableOn_primeZetaCont :
    DifferentiableOn ℂ primeZetaCont slitHalfPlane :=
  differentiableOn_primeZetaCont_of_rh PaperLib.RiemannZeta.re_eq_half_of_eq_zero

/-- **Uniqueness of the analytic continuation**: any function holomorphic on `slitHalfPlane`
agreeing with `PaperLib.Complex.primeZeta` for $\mathrm{Re}(s) > 1$ equals `primeZetaCont` on
`slitHalfPlane` (applying `PaperLib.RiemannZeta.re_eq_half_of_eq_zero` to
`eqOn_primeZetaCont_of_rh`). -/
theorem eqOn_primeZetaCont {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g slitHalfPlane)
    (hagree : ∀ s : ℂ, 1 < s.re → g s = PaperLib.Complex.primeZeta s) :
    EqOn g primeZetaCont slitHalfPlane :=
  eqOn_primeZetaCont_of_rh PaperLib.RiemannZeta.re_eq_half_of_eq_zero hg hagree

/-- **Remainder integrability on $(x, \infty)$**: $t^{-s-1}(\pi(t) - \mathrm{li}(t))$ is
integrable on $(x, \infty)$ for all $\mathrm{Re}(s) > \frac{1}{2}$ and $x \ge 2$ (applying
`PaperLib.RiemannZeta.re_eq_half_of_eq_zero` to `integrableOn_Ioi_remainder_of_rh`). -/
theorem integrableOn_Ioi_remainder {s : ℂ} (hs : 1 / 2 < s.re) {x : ℝ} (hx : 2 ≤ x) :
    IntegrableOn
      (fun t : ℝ ↦ (t : ℂ) ^ (-s - 1) * ((primeCountingStd t - Real.pvLogIntegral t : ℝ) : ℂ))
      (Ioi x) :=
  integrableOn_Ioi_remainder_of_rh PaperLib.RiemannZeta.re_eq_half_of_eq_zero hs hx

/-- **Cutoff independence of Eq (12)**: `primeZetaContAt x s = primeZetaCont s` for every
$x \ge 2$, $\mathrm{Re}(s) > \frac{1}{2}$, and $s \ne 1$ (applying
`PaperLib.RiemannZeta.re_eq_half_of_eq_zero` to `primeZetaContAt_eq_primeZetaCont_of_rh`). -/
theorem primeZetaContAt_eq_primeZetaCont {s : ℂ} (hs : 1 / 2 < s.re) (hs1 : s ≠ 1) {x : ℝ}
    (hx : 2 ≤ x) :
    primeZetaContAt x s = primeZetaCont s :=
  primeZetaContAt_eq_primeZetaCont_of_rh PaperLib.RiemannZeta.re_eq_half_of_eq_zero hs hs1 hx

/-- **Eq (11) for `primeCountingStd`** (conditional form): under `RiemannHypothesis`,
$\pi(x) - \mathrm{li}(x) = O(\sqrt{x}\log x)$ as $x \to \infty$. -/
theorem isBigO_primeCountingStd_sub_pvLogIntegral_of_rh (hRH : RiemannHypothesis) :
    (fun x : ℝ ↦ primeCountingStd x - Real.pvLogIntegral x) =O[atTop]
      fun x : ℝ ↦ Real.sqrt x * Real.log x :=
  hRH.isBigO_primeCounting_sub_pvLogIntegral_sqrt_mul_log.congr
    (fun x ↦ by simp [primeCountingStd_apply]) (fun _ ↦ rfl)

/-- **Eq (11) for `primeCountingStd`**: $\pi(x) - \mathrm{li}(x) = O(\sqrt{x}\log x)$ as
$x \to \infty$ (applying `PaperLib.RiemannZeta.re_eq_half_of_eq_zero` to
`isBigO_primeCountingStd_sub_pvLogIntegral_of_rh`). -/
theorem isBigO_primeCountingStd_sub_pvLogIntegral :
    (fun x : ℝ ↦ primeCountingStd x - Real.pvLogIntegral x) =O[atTop]
      fun x : ℝ ↦ Real.sqrt x * Real.log x :=
  isBigO_primeCountingStd_sub_pvLogIntegral_of_rh PaperLib.RiemannZeta.re_eq_half_of_eq_zero

/-- **Eq (11) for `primeCountingAvg`**: $\pi_{\mathrm{avg}}(x) - \mathrm{li}(x) =
O(\sqrt{x}\log x)$ as $x \to \infty$ (applying `PaperLib.RiemannZeta.re_eq_half_of_eq_zero` to
`isBigO_primeCountingAvg_sub_pvLogIntegral_of_rh`). -/
theorem isBigO_primeCountingAvg_sub_pvLogIntegral :
    (fun x : ℝ ↦ primeCountingAvg x - Real.pvLogIntegral x) =O[atTop]
      fun x : ℝ ↦ Real.sqrt x * Real.log x :=
  isBigO_primeCountingAvg_sub_pvLogIntegral_of_rh PaperLib.RiemannZeta.re_eq_half_of_eq_zero

/-- **Eq (12) asymptotic integral estimate**: for $\mathrm{Re}(s) > \frac{1}{2}$,
$s \int_x^\infty t^{-s-1}(\pi(t) - \mathrm{li}(t))\,dt = O(x^{1/2 - \mathrm{Re}(s)} \log x)$
(applying `PaperLib.RiemannZeta.re_eq_half_of_eq_zero` to `isBigO_remainder_integral_of_rh`). -/
theorem isBigO_remainder_integral {s : ℂ} (hs : 1 / 2 < s.re) :
    (fun x : ℝ ↦ s * ∫ t in Ioi x, (t : ℂ) ^ (-s - 1) *
        ((primeCountingStd t - Real.pvLogIntegral t : ℝ) : ℂ)) =O[atTop]
      fun x : ℝ ↦ x ^ ((1 / 2 : ℝ) - s.re) * Real.log x :=
  isBigO_remainder_integral_of_rh PaperLib.RiemannZeta.re_eq_half_of_eq_zero hs

/-- **Eq (14) for `primeCountingStd`**: $(\pi(x) - \mathrm{li}(x))/x^s =
O(x^{1/2 - \mathrm{Re}(s)} \log x)$ (applying `PaperLib.RiemannZeta.re_eq_half_of_eq_zero` to
`isBigO_boundary_std_of_rh`). -/
theorem isBigO_boundary_std (s : ℂ) :
    (fun x : ℝ ↦ ((primeCountingStd x - Real.pvLogIntegral x : ℝ) : ℂ) * (x : ℂ) ^ (-s)) =O[atTop]
      fun x : ℝ ↦ x ^ ((1 / 2 : ℝ) - s.re) * Real.log x :=
  isBigO_boundary_std_of_rh PaperLib.RiemannZeta.re_eq_half_of_eq_zero s

/-- **Eq (14) for `primeCountingAvg`**: $(\pi_{\mathrm{avg}}(x) - \mathrm{li}(x))/x^s =
O(x^{1/2 - \mathrm{Re}(s)} \log x)$ (applying `PaperLib.RiemannZeta.re_eq_half_of_eq_zero` to
`isBigO_boundary_avg_of_rh`). -/
theorem isBigO_boundary_avg (s : ℂ) :
    (fun x : ℝ ↦ ((primeCountingAvg x - Real.pvLogIntegral x : ℝ) : ℂ) * (x : ℂ) ^ (-s))
        =O[atTop]
      fun x : ℝ ↦ x ^ ((1 / 2 : ℝ) - s.re) * Real.log x :=
  isBigO_boundary_avg_of_rh PaperLib.RiemannZeta.re_eq_half_of_eq_zero s

/-- **Eq (12) & Eq (15) convergence-rate estimate**: for $\mathrm{Re}(s) > \frac{1}{2}$ and
$s \ne 1$, $\sum_{p \le x} p^{-s} + E_1((s - 1)\log x) - P_{\mathrm{cont}}(s) =
O(x^{1/2 - \mathrm{Re}(s)} \log x)$ (applying `PaperLib.RiemannZeta.re_eq_half_of_eq_zero` to
`isBigO_primeZetaCont_sub_partial_add_expIntegralE1_of_rh`). -/
theorem isBigO_primeZetaCont_sub_partial_add_expIntegralE1 {s : ℂ} (hs : 1 / 2 < s.re)
    (hs1 : s ≠ 1) :
    (fun x : ℝ ↦ (∑ p ∈ Nat.primesLE ⌊x⌋₊, (p : ℂ) ^ (-s)) +
        Complex.expIntegralE1 ((s - 1) * (Real.log x : ℂ)) - primeZetaCont s) =O[atTop]
      fun x : ℝ ↦ x ^ ((1 / 2 : ℝ) - s.re) * Real.log x :=
  isBigO_primeZetaCont_sub_partial_add_expIntegralE1_of_rh
    PaperLib.RiemannZeta.re_eq_half_of_eq_zero hs hs1

/-- **Eq (15) limit with boundary term retained** (applying
`PaperLib.RiemannZeta.re_eq_half_of_eq_zero` to `tendsto_primeZetaCont_with_boundary_of_rh`). -/
theorem tendsto_primeZetaCont_with_boundary {s : ℂ} (hs : 1 / 2 < s.re) (hs1 : s ≠ 1) :
    Tendsto (fun x : ℝ ↦ (∑ p ∈ Nat.primesLE ⌊x⌋₊, (p : ℂ) ^ (-s)) +
        Complex.expIntegralE1 ((s - 1) * (Real.log x : ℂ)) -
        ((primeCountingStd x - Real.pvLogIntegral x : ℝ) : ℂ) * (x : ℂ) ^ (-s))
      atTop (𝓝 (primeZetaCont s)) :=
  tendsto_primeZetaCont_with_boundary_of_rh PaperLib.RiemannZeta.re_eq_half_of_eq_zero hs hs1

/-- **Theorem 1 / Eq (3)**: for every $s \in \mathbb{C}$ with $\mathrm{Re}(s) > \frac{1}{2}$ and
$s \ne 1$,
$$\lim_{x \to \infty} \left\{\sum_{p \le x} p^{-s} + E_1((s - 1)\log x)\right\} =
  P_{\mathrm{cont}}(s)$$
(applying `PaperLib.RiemannZeta.re_eq_half_of_eq_zero` to `tendsto_primeZetaCont_of_rh`). -/
theorem tendsto_primeZetaCont {s : ℂ} (hs : 1 / 2 < s.re) (hs1 : s ≠ 1) :
    Tendsto (fun x : ℝ ↦ (∑ p ∈ Nat.primesLE ⌊x⌋₊, (p : ℂ) ^ (-s)) +
        Complex.expIntegralE1 ((s - 1) * (Real.log x : ℂ)))
      atTop (𝓝 (primeZetaCont s)) :=
  tendsto_primeZetaCont_of_rh PaperLib.RiemannZeta.re_eq_half_of_eq_zero hs hs1

/-- **Upper-half-plane continuity onto the branch cut** (applying
`PaperLib.RiemannZeta.re_eq_half_of_eq_zero` to `tendsto_primeZetaCont_nhdsGT_zero_of_rh`). -/
theorem tendsto_primeZetaCont_nhdsGT_zero {σ : ℝ} (hσ0 : 1 / 2 < σ) (hσ1 : σ < 1) :
    Tendsto (fun y : ℝ ↦ primeZetaCont ((σ : ℂ) + (y : ℂ) * I)) (𝓝[>] 0)
      (𝓝 (primeZetaCont (σ : ℂ))) :=
  tendsto_primeZetaCont_nhdsGT_zero_of_rh PaperLib.RiemannZeta.re_eq_half_of_eq_zero hσ0 hσ1

/-- **Lower-half-plane limit onto the branch cut** (applying
`PaperLib.RiemannZeta.re_eq_half_of_eq_zero` to `tendsto_primeZetaCont_nhdsLT_zero_of_rh`). -/
theorem tendsto_primeZetaCont_nhdsLT_zero {σ : ℝ} (hσ0 : 1 / 2 < σ) (hσ1 : σ < 1) :
    Tendsto (fun y : ℝ ↦ primeZetaCont ((σ : ℂ) + (y : ℂ) * I)) (𝓝[<] 0)
      (𝓝 (primeZetaCont (σ : ℂ) + 2 * Real.pi * I)) :=
  tendsto_primeZetaCont_nhdsLT_zero_of_rh PaperLib.RiemannZeta.re_eq_half_of_eq_zero hσ0 hσ1

/-- **Branch-cut jump across $(\frac{1}{2}, 1)$** (applying
`PaperLib.RiemannZeta.re_eq_half_of_eq_zero` to `primeZetaCont_branchCut_jump_of_rh`). -/
theorem primeZetaCont_branchCut_jump {σ : ℝ} (hσ0 : 1 / 2 < σ) (hσ1 : σ < 1) :
    ∃ L₁ L₂ : ℂ,
      Tendsto (fun y : ℝ ↦ primeZetaCont ((σ : ℂ) + (y : ℂ) * I)) (𝓝[>] 0) (𝓝 L₁) ∧
      Tendsto (fun y : ℝ ↦ primeZetaCont ((σ : ℂ) + (y : ℂ) * I)) (𝓝[<] 0) (𝓝 L₂) ∧
      L₂ - L₁ = 2 * Real.pi * I :=
  primeZetaCont_branchCut_jump_of_rh PaperLib.RiemannZeta.re_eq_half_of_eq_zero hσ0 hσ1

/-- Discontinuity of `primeZetaCont` along $(\frac{1}{2}, 1)$ (applying
`PaperLib.RiemannZeta.re_eq_half_of_eq_zero` to
`not_continuousAt_primeZetaCont_of_mem_Ioo_of_rh`). -/
theorem not_continuousAt_primeZetaCont_of_mem_Ioo {σ : ℝ} (hσ0 : 1 / 2 < σ) (hσ1 : σ < 1) :
    ¬ ContinuousAt primeZetaCont (σ : ℂ) :=
  not_continuousAt_primeZetaCont_of_mem_Ioo_of_rh PaperLib.RiemannZeta.re_eq_half_of_eq_zero hσ0 hσ1

/-- **Logarithmic pole singularity at $s = 1$** (applying
`PaperLib.RiemannZeta.re_eq_half_of_eq_zero` to `tendsto_norm_primeZetaCont_nhdsNE_one_of_rh`). -/
theorem tendsto_norm_primeZetaCont_nhdsNE_one :
    Tendsto (fun s : ℂ ↦ ‖primeZetaCont s‖) (𝓝[≠] 1) atTop :=
  tendsto_norm_primeZetaCont_nhdsNE_one_of_rh PaperLib.RiemannZeta.re_eq_half_of_eq_zero

/-- Non-existence of a finite limit at $s = 1$ (applying
`PaperLib.RiemannZeta.re_eq_half_of_eq_zero` to `not_tendsto_primeZetaCont_nhdsNE_one_of_rh`). -/
theorem not_tendsto_primeZetaCont_nhdsNE_one :
    ¬ ∃ L : ℂ, Tendsto primeZetaCont (𝓝[≠] 1) (𝓝 L) :=
  not_tendsto_primeZetaCont_nhdsNE_one_of_rh PaperLib.RiemannZeta.re_eq_half_of_eq_zero

/-- **Zeta exponential identity on `slitHalfPlane`** (applying
`PaperLib.RiemannZeta.re_eq_half_of_eq_zero` to
`exp_primeZetaCont_add_higherPowerSum_of_mem_slitHalfPlane_of_rh`). -/
theorem exp_primeZetaCont_add_higherPowerSum_of_mem_slitHalfPlane {s : ℂ}
    (hs : s ∈ slitHalfPlane) :
    Complex.exp (primeZetaCont s + PaperLib.Complex.primeZetaHigherPowerSum s) = riemannZeta s :=
  exp_primeZetaCont_add_higherPowerSum_of_mem_slitHalfPlane_of_rh
    PaperLib.RiemannZeta.re_eq_half_of_eq_zero hs

/-- **Zeta exponential identity on $\{s \in \mathbb{C} \mid \frac{1}{2} < \mathrm{Re}(s),\,
s \ne 1\}$** (applying `PaperLib.RiemannZeta.re_eq_half_of_eq_zero` to
`exp_primeZetaCont_add_higherPowerSum_of_rh`). -/
theorem exp_primeZetaCont_add_higherPowerSum {s : ℂ} (hs : 1 / 2 < s.re) (hs1 : s ≠ 1) :
    Complex.exp (primeZetaCont s + PaperLib.Complex.primeZetaHigherPowerSum s) = riemannZeta s :=
  exp_primeZetaCont_add_higherPowerSum_of_rh PaperLib.RiemannZeta.re_eq_half_of_eq_zero hs hs1

/-- **Real-part relation with $\log |\zeta(s)|$** on $\mathrm{Re}(s) > \frac{1}{2}$, $s \ne 1$
(applying `PaperLib.RiemannZeta.re_eq_half_of_eq_zero` to
`re_primeZetaCont_add_higherPowerSum_eq_log_norm_riemannZeta_of_rh`). -/
theorem re_primeZetaCont_add_higherPowerSum_eq_log_norm_riemannZeta {s : ℂ} (hs : 1 / 2 < s.re)
    (hs1 : s ≠ 1) :
    (primeZetaCont s).re + (PaperLib.Complex.primeZetaHigherPowerSum s).re =
      Real.log ‖riemannZeta s‖ :=
  re_primeZetaCont_add_higherPowerSum_eq_log_norm_riemannZeta_of_rh
    PaperLib.RiemannZeta.re_eq_half_of_eq_zero hs hs1

/-! ### Concrete Domain and Section 3 Sanity Witnesses -/

/-- Non-vacuity witness in the classical region: $2 \in \mathrm{slitHalfPlane}$ (proved under
standard Lean axioms). -/
theorem two_mem_slitHalfPlane : (2 : ℂ) ∈ slitHalfPlane := by
  simp; norm_num

/-- Non-vacuity witness on Section 3's vertical line $\sigma = 0.75$: $3/4 + i \in
\mathrm{slitHalfPlane}$ (proved under standard Lean axioms). -/
theorem three_quarters_add_I_mem_slitHalfPlane : (3 / 4 : ℂ) + I ∈ slitHalfPlane := by
  refine mem_slitHalfPlane_iff.mpr ⟨?_, Or.inl ?_⟩
  · simp; norm_num
  · simp

/-- Branch-cut exclusion witness: $3/4 \notin \mathrm{slitHalfPlane}$ (proved under standard Lean
axioms). -/
theorem three_quarters_not_mem_slitHalfPlane : (3 / 4 : ℂ) ∉ slitHalfPlane := by
  intro h
  have hmem := mem_slitHalfPlane_iff.mp h
  rcases hmem.2 with him | hre
  · simp at him
  · simp at hre; norm_num at hre

/-- Pole exclusion witness: $1 \notin \mathrm{slitHalfPlane}$ (proved under standard Lean
axioms). -/
theorem one_not_mem_slitHalfPlane : (1 : ℂ) ∉ slitHalfPlane := by
  intro h
  exact ne_one_of_mem_slitHalfPlane h rfl

/-- Classical agreement witness at $s = 2$: `primeZetaCont 2 = PaperLib.Complex.primeZeta 2`
(proved under standard Lean axioms). -/
theorem primeZetaCont_two_eq_primeZeta_two : primeZetaCont 2 = PaperLib.Complex.primeZeta 2 :=
  primeZetaCont_eq_primeZeta_of_one_lt_re (by simp)

/-- Branch-cut imaginary value witness at $\sigma = 3/4$:
`(primeZetaCont (3 / 4 : ℂ)).im = -Real.pi` (proved under standard Lean axioms). -/
theorem primeZetaCont_im_three_quarters :
    (primeZetaCont ((3 / 4 : ℝ) : ℂ)).im = -Real.pi :=
  primeZetaCont_im_eq_neg_pi_of_mem_Ioo (by norm_num) (by norm_num)

/-- Concrete Theorem 1 convergence at Section 3's point $s = 3/4 + i$ on the critical-strip
vertical line $\mathrm{Re}(s) = 0.75$ (applying `PaperLib.RiemannZeta.re_eq_half_of_eq_zero` to
`tendsto_primeZetaCont_of_rh`). -/
theorem tendsto_primeZetaCont_three_quarters_add_I :
    Tendsto (fun x : ℝ ↦ (∑ p ∈ Nat.primesLE ⌊x⌋₊, (p : ℂ) ^ (-((3 / 4 : ℂ) + I))) +
        Complex.expIntegralE1 ((((3 / 4 : ℂ) + I) - 1) * (Real.log x : ℂ)))
      atTop (𝓝 (primeZetaCont ((3 / 4 : ℂ) + I))) := by
  refine tendsto_primeZetaCont ?_ ?_
  · simp; norm_num
  · intro h
    have him := congr_arg Complex.im h
    simp at him

end Papers.arxiv_2603_25076
