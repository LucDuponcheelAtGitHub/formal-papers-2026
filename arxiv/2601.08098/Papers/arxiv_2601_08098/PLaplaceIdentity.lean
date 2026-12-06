module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from:
Philip Korman, "Generalized Pohozhaev's identity for radial solutions of
p-Laplace equations", arXiv:2601.08098 (v1), https://arxiv.org/abs/2601.08098
(Georgian Math. J. 30 (2023), no. 2, 263-267).
Original paper copyright (c) 2026 Philip Korman. Licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode, Section 5).
Modifications: mathematical statements and proofs translated and formalized
in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Papers.arxiv_2601_08098.Defs
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.ZPow
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Generalized Pohozhaev Identity for Radial $p$-Laplace and Laplace Equations

This module proves Theorem 3.1 (the generalized Pohozhaev identity for radial solutions of
semilinear $p$-Laplace equations) and Theorem 1.1 (its $p = 2$ Laplace specialization) from
`arXiv:2601.08098v1` (`p-Pohozhaev5.tex`), along with Korman's intermediate auxiliary ODE
identities `(3.4)` and `(3.5)` and the sharp general-$n \ge 1$ boundary-term formula.

## Main declarations

* `Papers.arxiv_2601_08098.aux_pLaplace_linearized_eq`: auxiliary second-order ODE `(3.4)`
  for $v(r) = \psi(r) u'(r)$.
* `Papers.arxiv_2601_08098.pLaplace_divergence_identity`: pointwise divergence identity
  `(3.5)`.
* `Papers.arxiv_2601_08098.pohozhaev_pLaplace_general`: sharp generalized radial
  $p$-Laplace Pohozhaev identity for all $n \ge 1$, exhibiting the $r = 0$ boundary term
  $-p \psi(0) F(u(0))$ when $n = 1$.
* `Papers.arxiv_2601_08098.pohozhaev_pLaplace`: Theorem 3.1 for $n \ge 2$.
* `Papers.arxiv_2601_08098.pohozhaev_laplace`: Theorem 1.1 for $n \ge 2$.

## Source correspondence

* `p-Pohozhaev5.tex:97-112`: Theorem 1.1 (`pohozhaev_laplace`).
* `p-Pohozhaev5.tex:244-260`: Theorem 3.1 (`pohozhaev_pLaplace`).
* `p-Pohozhaev5.tex:270-308`: auxiliary ODE `(3.4)` and divergence
  identity `(3.5)` (`aux_pLaplace_linearized_eq`, `pLaplace_divergence_identity`).

## Formalization Notes

Theorems 1.1 and 3.1 tacitly assume $n \ge 2$ (or $\psi(0) = 0$ when $n = 1$): at $n = 1$,
$r^{n - 1} = 1$ does not vanish at $r = 0$, contributing $-p \psi(0) F(u(0))$ on the
right-hand side (`pohozhaev_pLaplace_general`; counterexample in `RadialWitnesses.lean`).
-/

@[expose] public section

namespace Papers.arxiv_2601_08098

open Set Filter Topology intervalIntegral MeasureTheory

/-! ### Boundary Limits and Interior Regularity on $[0, 1]$ -/

private theorem tendsto_deriv_nhdsGT_zero {g : ℝ → ℝ} (hg : ContDiffOn ℝ 2 g (Icc 0 1)) :
    Tendsto (deriv g) (𝓝[>] 0) (𝓝 (derivWithin g (Icc 0 1) 0)) := by
  have hs : UniqueDiffOn ℝ (Icc (0 : ℝ) 1) := uniqueDiffOn_Icc zero_lt_one
  have hc : ContinuousOn (derivWithin g (Icc 0 1)) (Icc 0 1) :=
    hg.continuousOn_derivWithin hs (by norm_num)
  have hlim_icc : Tendsto (derivWithin g (Icc 0 1)) (𝓝[Icc 0 1] 0)
      (𝓝 (derivWithin g (Icc 0 1) 0)) :=
    hc 0 (left_mem_Icc.mpr zero_le_one)
  have hnhds : 𝓝[Ioo (0 : ℝ) 1] (0 : ℝ) = 𝓝[>] 0 := by
    apply le_antisymm
    · exact nhdsWithin_mono 0 Ioo_subset_Ioi_self
    · rw [nhdsWithin_le_iff]
      exact Ioo_mem_nhdsGT zero_lt_one
  have hlim_ioo : Tendsto (derivWithin g (Icc 0 1)) (𝓝[>] 0)
      (𝓝 (derivWithin g (Icc 0 1) 0)) := by
    rw [← hnhds]
    exact hlim_icc.mono_left (nhdsWithin_mono 0 Ioo_subset_Icc_self)
  refine hlim_ioo.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with r hr
  exact derivWithin_Icc_eq_deriv_of_mem_Ioo g hr

private theorem tendsto_deriv_nhdsLT_one {g : ℝ → ℝ} (hg : ContDiffOn ℝ 2 g (Icc 0 1)) :
    Tendsto (deriv g) (𝓝[<] 1) (𝓝 (derivWithin g (Icc 0 1) 1)) := by
  have hs : UniqueDiffOn ℝ (Icc (0 : ℝ) 1) := uniqueDiffOn_Icc zero_lt_one
  have hc : ContinuousOn (derivWithin g (Icc 0 1)) (Icc 0 1) :=
    hg.continuousOn_derivWithin hs (by norm_num)
  have hlim_icc : Tendsto (derivWithin g (Icc 0 1)) (𝓝[Icc 0 1] 1)
      (𝓝 (derivWithin g (Icc 0 1) 1)) :=
    hc 1 (right_mem_Icc.mpr zero_le_one)
  have hnhds : 𝓝[Ioo (0 : ℝ) 1] (1 : ℝ) = 𝓝[<] 1 := by
    apply le_antisymm
    · exact nhdsWithin_mono 1 Ioo_subset_Iio_self
    · rw [nhdsWithin_le_iff]
      exact Ioo_mem_nhdsLT zero_lt_one
  have hlim_ioo : Tendsto (derivWithin g (Icc 0 1)) (𝓝[<] 1)
      (𝓝 (derivWithin g (Icc 0 1) 1)) := by
    rw [← hnhds]
    exact hlim_icc.mono_left (nhdsWithin_mono 1 Ioo_subset_Icc_self)
  refine hlim_ioo.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
  exact derivWithin_Icc_eq_deriv_of_mem_Ioo g hr

private theorem exists_bound_deriv_and_deriv2 {g : ℝ → ℝ} (hg : ContDiffOn ℝ 2 g (Icc 0 1)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ r ∈ Ioo (0 : ℝ) 1,
      |g r| ≤ M ∧ |deriv g r| ≤ M ∧ |deriv (deriv g) r| ≤ M := by
  have hs : UniqueDiffOn ℝ (Icc (0 : ℝ) 1) := uniqueDiffOn_Icc zero_lt_one
  have hc0 : ContinuousOn g (Icc 0 1) := hg.continuousOn
  have hg1 : ContDiffOn ℝ 1 (derivWithin g (Icc 0 1)) (Icc 0 1) :=
    hg.derivWithin hs (by norm_num)
  have hc1 : ContinuousOn (derivWithin g (Icc 0 1)) (Icc 0 1) :=
    hg1.continuousOn
  have hc2 : ContinuousOn (derivWithin (derivWithin g (Icc 0 1)) (Icc 0 1)) (Icc 0 1) :=
    hg1.continuousOn_derivWithin hs le_rfl
  obtain ⟨M0, hM0⟩ := isCompact_Icc.bddAbove_image hc0.abs
  obtain ⟨M1, hM1⟩ := isCompact_Icc.bddAbove_image hc1.abs
  obtain ⟨M2, hM2⟩ := isCompact_Icc.bddAbove_image hc2.abs
  refine ⟨max 0 (max M0 (max M1 M2)), le_max_left _ _, ?_⟩
  intro r hr
  have hr_icc : r ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hr
  have hd1 : deriv g r = derivWithin g (Icc 0 1) r :=
    (derivWithin_Icc_eq_deriv_of_mem_Ioo g hr).symm
  have hd2 : deriv (deriv g) r = derivWithin (derivWithin g (Icc 0 1)) (Icc 0 1) r :=
    (hasDerivAt_deriv_of_contDiffOn_two hg hr).deriv
  refine ⟨?_, ?_, ?_⟩
  · exact le_trans (hM0 ⟨r, hr_icc, rfl⟩)
      (le_trans (le_max_left _ _) (le_max_right _ _))
  · rw [hd1]
    exact le_trans (hM1 ⟨r, hr_icc, rfl⟩)
      (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _))
  · rw [hd2]
    exact le_trans (hM2 ⟨r, hr_icc, rfl⟩)
      (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _))

private theorem hasDerivAt_pow_pred_of_ne_zero (n : ℕ) (hn : 1 ≤ n) {r : ℝ} (hr : r ≠ 0) :
    HasDerivAt (fun s : ℝ ↦ s ^ (n - 1)) (((n : ℝ) - 1) / r * r ^ (n - 1)) r := by
  have hd := hasDerivAt_pow (n - 1) r
  refine hd.congr_deriv ?_
  rcases eq_or_lt_of_le hn with rfl | hn2
  · simp
  · have hn_cast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
      rw [Nat.cast_sub hn]
      simp
    have hpow : r ^ (n - 1 - 1) * r = r ^ (n - 1) := by
      rw [← pow_succ]
      congr 1
      omega
    rw [hn_cast]
    field_simp [hr]
    rw [mul_assoc, hpow]

/-! ### Origin Flux Bound for Solutions of Equation (3.1) -/

/-- Divergence form $(r^{n - 1} \varphi(u'(r)))' = -r^{n - 1} f(u(r))$ on $(0, 1)$ for any
radial $p$-Laplace solution. -/
theorem hasDerivAt_radial_flux {p : ℝ} {n : ℕ} (hn : 1 ≤ n) {f u : ℝ → ℝ}
    (hu : IsRadialPLaplaceSolution p n f u) {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (fun s ↦ s ^ (n - 1) * pLaplacePhi p (deriv u s))
      (-(r ^ (n - 1) * f (u r))) r := by
  have hr0 : r ≠ 0 := ne_of_gt hr.1
  have hpow : HasDerivAt (fun s : ℝ ↦ s ^ (n - 1)) (((n : ℝ) - 1) / r * r ^ (n - 1)) r :=
    hasDerivAt_pow_pred_of_ne_zero n hn hr0
  have hw_diff : DifferentiableAt ℝ (fun s ↦ pLaplacePhi p (deriv u s)) r :=
    (hu.differentiableOn_flux r hr).differentiableAt (Ioo_mem_nhds hr.1 hr.2)
  have hmul := hpow.mul hw_diff.hasDerivAt
  refine hmul.congr_deriv ?_
  have heq := hu.radial_eq r hr
  have hlin : deriv (fun s ↦ pLaplacePhi p (deriv u s)) r +
      ((n : ℝ) - 1) / r * pLaplacePhi p (deriv u r) = -f (u r) := by
    linarith
  calc
    ((n : ℝ) - 1) / r * r ^ (n - 1) * pLaplacePhi p (deriv u r) +
        r ^ (n - 1) * deriv (fun s ↦ pLaplacePhi p (deriv u s)) r =
        r ^ (n - 1) * (deriv (fun s ↦ pLaplacePhi p (deriv u s)) r +
          ((n : ℝ) - 1) / r * pLaplacePhi p (deriv u r)) := by
      ring
    _ = r ^ (n - 1) * (-f (u r)) := by
      rw [hlin]
    _ = -(r ^ (n - 1) * f (u r)) := by
      ring

/-- Integral representation $r^{n - 1} \varphi(u'(r)) = -\int_0^r s^{n - 1} f(u(s))\,ds$ on
$(0, 1)$ for any radial $p$-Laplace solution ($n \ge 1$). -/
theorem radial_flux_eq_neg_integral {p : ℝ} {n : ℕ} (hn : 1 ≤ n) {f u : ℝ → ℝ}
    (hf : Continuous f) (hu : IsRadialPLaplaceSolution p n f u)
    {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    r ^ (n - 1) * pLaplacePhi p (deriv u r) =
      -∫ s in (0 : ℝ)..r, s ^ (n - 1) * f (u s) := by
  have hcont_rhs : ContinuousOn (fun s ↦ -(s ^ (n - 1) * f (u s))) (Icc 0 r) := by
    have hu_sub : ContinuousOn u (Icc 0 r) :=
      hu.contDiffOn_u.continuousOn.mono (Icc_subset_Icc_right (le_of_lt hr.2))
    exact ((continuousOn_pow (n - 1)).mul (hf.comp_continuousOn hu_sub)).neg
  have hint : IntervalIntegrable (fun s ↦ -(s ^ (n - 1) * f (u s))) volume 0 r :=
    hcont_rhs.intervalIntegrable_of_Icc (le_of_lt hr.1)
  have hlim0 : Tendsto (fun s ↦ s ^ (n - 1) * pLaplacePhi p (deriv u s)) (𝓝[>] 0) (𝓝 0) := by
    have hdu0 : Tendsto (deriv u) (𝓝[>] 0) (𝓝 0) := by
      have h := tendsto_deriv_nhdsGT_zero hu.contDiffOn_u
      rwa [hu.deriv_zero] at h
    have hw0 : Tendsto (fun s ↦ pLaplacePhi p (deriv u s)) (𝓝[>] 0) (𝓝 0) := by
      have hp0 := ((continuous_pLaplacePhi hu.one_lt_p).continuousAt (x := 0)).tendsto
      rw [pLaplacePhi_zero] at hp0
      exact hp0.comp hdu0
    have hpow0 : Tendsto (fun s : ℝ ↦ s ^ (n - 1)) (𝓝[>] 0) (𝓝 ((0 : ℝ) ^ (n - 1))) :=
      ((continuous_pow (n - 1)).continuousAt).tendsto.mono_left nhdsWithin_le_nhds
    simpa using hpow0.mul hw0
  have hlim_r : Tendsto (fun s ↦ s ^ (n - 1) * pLaplacePhi p (deriv u s)) (𝓝[<] r)
      (𝓝 (r ^ (n - 1) * pLaplacePhi p (deriv u r))) := by
    have hd := hasDerivAt_radial_flux hn hu hr
    exact hd.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hftc := integral_eq_sub_of_hasDerivAt_of_tendsto hr.1
    (fun s hs ↦ hasDerivAt_radial_flux hn hu ⟨hs.1, lt_trans hs.2 hr.2⟩)
    hint hlim0 hlim_r
  rw [sub_zero] at hftc
  rw [← hftc, intervalIntegral.integral_neg]

private theorem exists_bound_flux_div_r {p : ℝ} {n : ℕ} (hn : 1 ≤ n) {f u : ℝ → ℝ}
    (hf : Continuous f) (hu : IsRadialPLaplaceSolution p n f u) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r ∈ Ioo (0 : ℝ) 1, |pLaplacePhi p (deriv u r) / r| ≤ C := by
  have hfu : ContinuousOn (fun s ↦ f (u s)) (Icc 0 1) :=
    hf.comp_continuousOn hu.contDiffOn_u.continuousOn
  obtain ⟨B, hB⟩ := isCompact_Icc.bddAbove_image hfu.abs
  refine ⟨max 0 B, le_max_left _ _, ?_⟩
  intro r hr
  set C := max 0 B
  have hflux := radial_flux_eq_neg_integral hn hf hu hr
  have hr_pos : 0 < r := hr.1
  have hr_pow_pos : 0 < r ^ (n - 1) := pow_pos hr_pos (n - 1)
  have hbound_int : ‖∫ s in (0 : ℝ)..r, s ^ (n - 1) * f (u s)‖ ≤ r ^ (n - 1) * C * |r - 0| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const ?_
    intro s hs
    rw [uIoc_of_le (le_of_lt hr_pos)] at hs
    have hs0 : 0 ≤ s := le_of_lt hs.1
    have hsr : s ≤ r := hs.2
    have hs_icc : s ∈ Icc (0 : ℝ) 1 := ⟨hs0, le_trans hsr (le_of_lt hr.2)⟩
    have hpow_le : s ^ (n - 1) ≤ r ^ (n - 1) := pow_le_pow_left₀ hs0 hsr (n - 1)
    have hf_le : ‖f (u s)‖ ≤ C := by
      rw [Real.norm_eq_abs]
      exact le_trans (hB ⟨s, hs_icc, rfl⟩) (le_max_right 0 B)
    rw [norm_mul, Real.norm_of_nonneg (pow_nonneg hs0 (n - 1))]
    exact mul_le_mul hpow_le hf_le (norm_nonneg _) (le_of_lt hr_pow_pos)
  have hnorm_flux : r ^ (n - 1) * |pLaplacePhi p (deriv u r)| ≤ r ^ n * C := by
    have h1 : |r ^ (n - 1) * pLaplacePhi p (deriv u r)| =
        ‖∫ s in (0 : ℝ)..r, s ^ (n - 1) * f (u s)‖ := by
      rw [hflux, abs_neg, Real.norm_eq_abs]
    rw [abs_mul, abs_of_pos hr_pow_pos] at h1
    rw [sub_zero, abs_of_pos hr_pos] at hbound_int
    have hpow_n : r ^ (n - 1) * C * r = r ^ n * C := by
      have hn_succ : n - 1 + 1 = n := Nat.sub_add_cancel hn
      calc
        r ^ (n - 1) * C * r = (r ^ (n - 1) * r) * C := by ring
        _ = r ^ (n - 1 + 1) * C := by rw [pow_succ]
        _ = r ^ n * C := by rw [hn_succ]
    linarith
  rw [abs_div, abs_of_pos hr_pos, div_le_iff₀ hr_pos]
  have hpow_n2 : r ^ n = r ^ (n - 1) * r := by
    have hn_succ : n - 1 + 1 = n := Nat.sub_add_cancel hn
    calc
      r ^ n = r ^ (n - 1 + 1) := by rw [hn_succ]
      _ = r ^ (n - 1) * r := pow_succ r (n - 1)
  rw [hpow_n2] at hnorm_flux
  have hmul_le : r ^ (n - 1) * |pLaplacePhi p (deriv u r)| ≤ r ^ (n - 1) * (C * r) := by
    linarith
  exact le_of_mul_le_mul_left hmul_le hr_pow_pos

/-! ### Section 3 Auxiliary ODE `(3.4)` and Divergence Identity `(3.5)` -/

/-- Auxiliary flux identity: for $v(r) = \psi(r) u'(r)$, whenever $p \ge 2$ or $u'(r) \neq 0$,
$\varphi'(u'(r)) v'(r) = (p - 1) \psi'(r) \varphi(u'(r)) - \frac{n - 1}{r} \psi(r) \varphi(u'(r))
- \psi(r) f(u(r))$. -/
theorem aux_pLaplace_flux_eq {p : ℝ} {n : ℕ} {f u ψ : ℝ → ℝ}
    (hu : IsRadialPLaplaceSolution p n f u) (hψ : ContDiffOn ℝ 2 ψ (Icc 0 1))
    {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) (hreg : deriv u r ≠ 0 ∨ 2 ≤ p) :
    deriv (pLaplacePhi p) (deriv u r) * deriv (fun s ↦ ψ s * deriv u s) r =
      (p - 1) * deriv ψ r * pLaplacePhi p (deriv u r) -
        ((n : ℝ) - 1) / r * ψ r * pLaplacePhi p (deriv u r) - ψ r * f (u r) := by
  have hd_psi : HasDerivAt ψ (deriv ψ r) r :=
    (differentiableAt_of_contDiffOn_Icc (by norm_num) hψ hr).hasDerivAt
  have hd_du : HasDerivAt (deriv u) (deriv (deriv u) r) r := by
    have h := hasDerivAt_deriv_of_contDiffOn_two hu.contDiffOn_u hr
    exact h.congr_deriv h.deriv.symm
  have hd_v : deriv (fun s ↦ ψ s * deriv u s) r =
      deriv ψ r * deriv u r + ψ r * deriv (deriv u) r :=
    (hd_psi.mul hd_du).deriv
  have hd_phi : HasDerivAt (pLaplacePhi p) (deriv (pLaplacePhi p) (deriv u r)) (deriv u r) := by
    have h := hasDerivAt_pLaplacePhi hu.one_lt_p hreg
    exact h.congr_deriv h.deriv.symm
  have hd_comp : deriv (fun s ↦ pLaplacePhi p (deriv u s)) r =
      deriv (pLaplacePhi p) (deriv u r) * deriv (deriv u) r :=
    (hd_phi.comp r hd_du).deriv
  have hhom : deriv u r * deriv (pLaplacePhi p) (deriv u r) =
      (p - 1) * pLaplacePhi p (deriv u r) :=
    mul_deriv_pLaplacePhi hu.one_lt_p (deriv u r)
  have heq := hu.radial_eq r hr
  rw [hd_v]
  calc
    deriv (pLaplacePhi p) (deriv u r) * (deriv ψ r * deriv u r + ψ r * deriv (deriv u) r) =
        deriv ψ r * (deriv u r * deriv (pLaplacePhi p) (deriv u r)) +
          ψ r * (deriv (pLaplacePhi p) (deriv u r) * deriv (deriv u) r) := by
      ring
    _ = deriv ψ r * ((p - 1) * pLaplacePhi p (deriv u r)) +
          ψ r * deriv (fun s ↦ pLaplacePhi p (deriv u s)) r := by
      rw [hhom, hd_comp]
    _ = (p - 1) * deriv ψ r * pLaplacePhi p (deriv u r) -
          ((n : ℝ) - 1) / r * ψ r * pLaplacePhi p (deriv u r) - ψ r * f (u r) := by
      have hsub : deriv (fun s ↦ pLaplacePhi p (deriv u s)) r =
          -(((n : ℝ) - 1) / r * pLaplacePhi p (deriv u r)) - f (u r) := by
        linarith
      rw [hsub]
      ring

/-- Auxiliary linearized $p$-Laplace equation: for $v(r) = \psi(r) u'(r)$ and
$f \in C^1(\mathbb{R})$, at any $r \in (0, 1)$ where $p \ge 2$ or $u'(r) \neq 0$,
$(\varphi'(u') v')' + \frac{n - 1}{r} \varphi'(u') v' + f'(u) v = -p \psi' f(u) +
\frac{\varphi(u') L[\psi]}{r^2}$. -/
theorem aux_pLaplace_linearized_eq {p : ℝ} {n : ℕ} {f u ψ : ℝ → ℝ}
    (hf : ContDiff ℝ 1 f) (hu : IsRadialPLaplaceSolution p n f u)
    (hψ : ContDiffOn ℝ 2 ψ (Icc 0 1)) {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1)
    (hreg : deriv u r ≠ 0 ∨ 2 ≤ p) :
    deriv (fun s ↦ deriv (pLaplacePhi p) (deriv u s) * deriv (fun τ ↦ ψ τ * deriv u τ) s) r +
        ((n : ℝ) - 1) / r *
          (deriv (pLaplacePhi p) (deriv u r) * deriv (fun τ ↦ ψ τ * deriv u τ) r) +
        deriv f (u r) * (ψ r * deriv u r) =
      -p * deriv ψ r * f (u r) +
        pLaplacePhi p (deriv u r) * eulerOperatorPLaplace p n ψ r / r ^ 2 := by
  have hr0 : r ≠ 0 := ne_of_gt hr.1
  have hnhds_reg : ∀ᶠ s in 𝓝 r, s ∈ Ioo (0 : ℝ) 1 ∧ (deriv u s ≠ 0 ∨ 2 ≤ p) := by
    rcases hreg with hne | hp2
    · have hc_du : ContinuousAt (deriv u) r :=
        (hasDerivAt_deriv_of_contDiffOn_two hu.contDiffOn_u hr).continuousAt
      filter_upwards [Ioo_mem_nhds hr.1 hr.2, hc_du.eventually_ne hne] with s hs1 hs2
      exact ⟨hs1, Or.inl hs2⟩
    · filter_upwards [Ioo_mem_nhds hr.1 hr.2] with s hs1
      exact ⟨hs1, Or.inr hp2⟩
  set Q : ℝ → ℝ := fun s ↦
    (p - 1) * deriv ψ s * pLaplacePhi p (deriv u s) -
      ((n : ℝ) - 1) / s * ψ s * pLaplacePhi p (deriv u s) - ψ s * f (u s)
  have hev : (fun s ↦ deriv (pLaplacePhi p) (deriv u s) *
      deriv (fun τ ↦ ψ τ * deriv u τ) s) =ᶠ[𝓝 r] Q := by
    filter_upwards [hnhds_reg] with s ⟨hs_ioo, hs_reg⟩
    exact aux_pLaplace_flux_eq hu hψ hs_ioo hs_reg
  have hd_psi : HasDerivAt ψ (deriv ψ r) r :=
    (differentiableAt_of_contDiffOn_Icc (by norm_num) hψ hr).hasDerivAt
  have hd_dpsi : HasDerivAt (deriv ψ) (deriv (deriv ψ) r) r := by
    have h := hasDerivAt_deriv_of_contDiffOn_two hψ hr
    exact h.congr_deriv h.deriv.symm
  have hd_u : HasDerivAt u (deriv u r) r :=
    (differentiableAt_of_contDiffOn_Icc (by norm_num) hu.contDiffOn_u hr).hasDerivAt
  have hd_w : HasDerivAt (fun s ↦ pLaplacePhi p (deriv u s))
      (deriv (fun s ↦ pLaplacePhi p (deriv u s)) r) r :=
    ((hu.differentiableOn_flux r hr).differentiableAt (Ioo_mem_nhds hr.1 hr.2)).hasDerivAt
  have hd_fu : HasDerivAt (fun s ↦ f (u s)) (deriv f (u r) * deriv u r) r :=
    ((hf.differentiable one_ne_zero (u r)).hasDerivAt).comp r hd_u
  have hd_inv : HasDerivAt (fun s : ℝ ↦ ((n : ℝ) - 1) / s) (-(((n : ℝ) - 1) / r ^ 2)) r := by
    have h1 := (hasDerivAt_inv hr0).const_mul ((n : ℝ) - 1)
    change HasDerivAt (fun s : ℝ ↦ ((n : ℝ) - 1) * s⁻¹) _ r at h1
    have hfun : (fun s : ℝ ↦ ((n : ℝ) - 1) * s⁻¹) = fun s : ℝ ↦ ((n : ℝ) - 1) / s := by
      ext s
      rw [div_eq_mul_inv]
    rw [hfun] at h1
    refine h1.congr_deriv ?_
    ring
  have hd_Q1 := (hd_dpsi.const_mul (p - 1)).mul hd_w
  have hd_Q2 := (hd_inv.mul hd_psi).mul hd_w
  have hd_Q3 := hd_psi.mul hd_fu
  have hd_Q : HasDerivAt Q
      (((p - 1) * deriv (deriv ψ) r) * pLaplacePhi p (deriv u r) +
        (p - 1) * deriv ψ r * deriv (fun s ↦ pLaplacePhi p (deriv u s)) r -
        ((-(((n : ℝ) - 1) / r ^ 2) * ψ r + ((n : ℝ) - 1) / r * deriv ψ r) *
            pLaplacePhi p (deriv u r) +
          ((n : ℝ) - 1) / r * ψ r * deriv (fun s ↦ pLaplacePhi p (deriv u s)) r) -
        (deriv ψ r * f (u r) + ψ r * (deriv f (u r) * deriv u r))) r :=
    (hd_Q1.sub hd_Q2).sub hd_Q3
  have hderiv_eq :
      deriv (fun s ↦ deriv (pLaplacePhi p) (deriv u s) * deriv (fun τ ↦ ψ τ * deriv u τ) s) r =
        (((p - 1) * deriv (deriv ψ) r) * pLaplacePhi p (deriv u r) +
          (p - 1) * deriv ψ r * deriv (fun s ↦ pLaplacePhi p (deriv u s)) r -
          ((-(((n : ℝ) - 1) / r ^ 2) * ψ r + ((n : ℝ) - 1) / r * deriv ψ r) *
              pLaplacePhi p (deriv u r) +
            ((n : ℝ) - 1) / r * ψ r * deriv (fun s ↦ pLaplacePhi p (deriv u s)) r) -
          (deriv ψ r * f (u r) + ψ r * (deriv f (u r) * deriv u r))) :=
    (hd_Q.congr_of_eventuallyEq hev).deriv
  have hflux_r := aux_pLaplace_flux_eq hu hψ hr hreg
  have heq := hu.radial_eq r hr
  have hw_sub : deriv (fun s ↦ pLaplacePhi p (deriv u s)) r =
      -(((n : ℝ) - 1) / r * pLaplacePhi p (deriv u r)) - f (u r) := by
    linarith
  rw [hderiv_eq, hflux_r, hw_sub, eulerOperatorPLaplace_def]
  field_simp [hr0]
  ring

/-- Pointwise radial $p$-Laplace divergence identity for $v(r) = \psi(r) u'(r)$. -/
theorem pLaplace_divergence_identity {p : ℝ} {n : ℕ} (hn : 1 ≤ n) {f u ψ : ℝ → ℝ}
    (hf : ContDiff ℝ 1 f) (hu : IsRadialPLaplaceSolution p n f u)
    (hψ : ContDiffOn ℝ 2 ψ (Icc 0 1)) {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1)
    (hreg : deriv u r ≠ 0 ∨ 2 ≤ p) :
    deriv (fun s ↦ s ^ (n - 1) *
        ((p - 1) * pLaplacePhi p (deriv u s) * (ψ s * deriv u s) -
          u s * (deriv (pLaplacePhi p) (deriv u s) * deriv (fun τ ↦ ψ τ * deriv u τ) s))) r +
      r ^ (n - 1) * (ψ r * deriv u r) * ((p - 1) * f (u r) - u r * deriv f (u r)) =
    p * r ^ (n - 1) * deriv ψ r * u r * f (u r) -
      r ^ ((n : ℤ) - 3) * u r * pLaplacePhi p (deriv u r) * eulerOperatorPLaplace p n ψ r := by
  have hr0 : r ≠ 0 := ne_of_gt hr.1
  have hpow : HasDerivAt (fun s : ℝ ↦ s ^ (n - 1)) (((n : ℝ) - 1) / r * r ^ (n - 1)) r :=
    hasDerivAt_pow_pred_of_ne_zero n hn hr0
  have hd_u : HasDerivAt u (deriv u r) r :=
    (differentiableAt_of_contDiffOn_Icc (by norm_num) hu.contDiffOn_u hr).hasDerivAt
  have hd_psi : HasDerivAt ψ (deriv ψ r) r :=
    (differentiableAt_of_contDiffOn_Icc (by norm_num) hψ hr).hasDerivAt
  have hd_w : HasDerivAt (fun s ↦ pLaplacePhi p (deriv u s))
      (deriv (fun s ↦ pLaplacePhi p (deriv u s)) r) r :=
    ((hu.differentiableOn_flux r hr).differentiableAt (Ioo_mem_nhds hr.1 hr.2)).hasDerivAt
  have hd_kin : HasDerivAt (fun s ↦ (p - 1) * (pLaplacePhi p (deriv u s) * deriv u s))
      (p * deriv u r * deriv (fun s ↦ pLaplacePhi p (deriv u s)) r) r :=
    hasDerivAt_pLaplacePhi_mul_self_comp hu.one_lt_p hd_w
  have hd_term1 : HasDerivAt (fun s ↦ (p - 1) * pLaplacePhi p (deriv u s) * (ψ s * deriv u s))
      (deriv ψ r * ((p - 1) * (pLaplacePhi p (deriv u r) * deriv u r)) +
        ψ r * (p * deriv u r * deriv (fun s ↦ pLaplacePhi p (deriv u s)) r)) r := by
    have h := hd_psi.mul hd_kin
    change HasDerivAt (fun s ↦ ψ s * ((p - 1) * (pLaplacePhi p (deriv u s) * deriv u s))) _ r at h
    have hfun : (fun s ↦ ψ s * ((p - 1) * (pLaplacePhi p (deriv u s) * deriv u s))) =
        fun s ↦ (p - 1) * pLaplacePhi p (deriv u s) * (ψ s * deriv u s) := by
      ext s
      ring
    rwa [hfun] at h
  set K : ℝ → ℝ := fun s ↦
    deriv (pLaplacePhi p) (deriv u s) * deriv (fun τ ↦ ψ τ * deriv u τ) s
  have hnhds_reg : ∀ᶠ s in 𝓝 r, s ∈ Ioo (0 : ℝ) 1 ∧ (deriv u s ≠ 0 ∨ 2 ≤ p) := by
    rcases hreg with hne | hp2
    · have hc_du : ContinuousAt (deriv u) r :=
        (hasDerivAt_deriv_of_contDiffOn_two hu.contDiffOn_u hr).continuousAt
      filter_upwards [Ioo_mem_nhds hr.1 hr.2, hc_du.eventually_ne hne] with s hs1 hs2
      exact ⟨hs1, Or.inl hs2⟩
    · filter_upwards [Ioo_mem_nhds hr.1 hr.2] with s hs1
      exact ⟨hs1, Or.inr hp2⟩
  have hd_K : DifferentiableAt ℝ K r := by
    set Q : ℝ → ℝ := fun s ↦
      (p - 1) * deriv ψ s * pLaplacePhi p (deriv u s) -
        ((n : ℝ) - 1) / s * ψ s * pLaplacePhi p (deriv u s) - ψ s * f (u s)
    have hev : K =ᶠ[𝓝 r] Q := by
      filter_upwards [hnhds_reg] with s ⟨hs_ioo, hs_reg⟩
      exact aux_pLaplace_flux_eq hu hψ hs_ioo hs_reg
    have hd_dpsi : DifferentiableAt ℝ (deriv ψ) r :=
      (hasDerivAt_deriv_of_contDiffOn_two hψ hr).differentiableAt
    have hd_inv : DifferentiableAt ℝ (fun s : ℝ ↦ ((n : ℝ) - 1) / s) r :=
      (differentiableAt_const _).div differentiableAt_id hr0
    have hd_fu : DifferentiableAt ℝ (fun s ↦ f (u s)) r :=
      (hf.differentiable one_ne_zero (u r)).comp r hd_u.differentiableAt
    have hd_Q : DifferentiableAt ℝ Q r :=
      ((((differentiableAt_const _).mul hd_dpsi).mul hd_w.differentiableAt).sub
        ((hd_inv.mul hd_psi.differentiableAt).mul hd_w.differentiableAt)).sub
        (hd_psi.differentiableAt.mul hd_fu)
    exact hd_Q.congr_of_eventuallyEq hev
  have hd_brack := hpow.mul (hd_term1.sub (hd_u.mul hd_K.hasDerivAt))
  change HasDerivAt (fun s ↦ s ^ (n - 1) *
      ((p - 1) * pLaplacePhi p (deriv u s) * (ψ s * deriv u s) - u s * K s)) _ r at hd_brack
  rw [hd_brack.deriv]
  simp only [Pi.sub_apply, Pi.mul_apply]
  have heq1 := hu.radial_eq r hr
  have heq4 := aux_pLaplace_linearized_eq hf hu hψ hr hreg
  have hflux_r := aux_pLaplace_flux_eq hu hψ hr hreg
  change K r = _ at hflux_r
  change deriv K r + ((n : ℝ) - 1) / r * K r + deriv f (u r) * (ψ r * deriv u r) = _ at heq4
  have hK_sub : deriv K r =
      -(((n : ℝ) - 1) / r * K r) - deriv f (u r) * (ψ r * deriv u r) -
        p * deriv ψ r * f (u r) +
        pLaplacePhi p (deriv u r) * eulerOperatorPLaplace p n ψ r / r ^ 2 := by
    linarith
  have hw_sub : deriv (fun s ↦ pLaplacePhi p (deriv u s)) r =
      -(((n : ℝ) - 1) / r * pLaplacePhi p (deriv u r)) - f (u r) := by
    linarith
  have hzpow : r ^ (n - 1) / r ^ 2 = r ^ ((n : ℤ) - 3) := by
    have h1 : (r ^ (n - 1) : ℝ) = r ^ ((n - 1 : ℕ) : ℤ) := (zpow_natCast r (n - 1)).symm
    have h2 : (r ^ 2 : ℝ) = r ^ (2 : ℤ) := (zpow_natCast r 2).symm
    rw [h1, h2, ← zpow_sub₀ hr0]
    congr 1
    omega
  rw [hK_sub, hflux_r, hw_sub, ← hzpow]
  field_simp [hr0]
  ring

/-! ### Antiderivative Proof of Theorem 3.1 (`pohozhaev_pLaplace`) and Theorem 1.1 -/

/-- Integrand of the generalized radial $p$-Laplace Pohozhaev identity. -/
noncomputable def pohozhaevIntegrandPLaplace (p : ℝ) (n : ℕ) (f u ψ : ℝ → ℝ) (r : ℝ) : ℝ :=
  (p * primitiveF f (u r) - u r * f (u r)) * deriv (fun s ↦ ψ s * s ^ (n - 1)) r +
    p * deriv ψ r * u r * f (u r) * r ^ (n - 1) -
    pLaplacePhi p (deriv u r) * u r * eulerOperatorPLaplace p n ψ r * r ^ ((n : ℤ) - 3)

theorem pohozhaevIntegrandPLaplace_def (p : ℝ) (n : ℕ) (f u ψ : ℝ → ℝ) (r : ℝ) :
    pohozhaevIntegrandPLaplace p n f u ψ r =
      (p * primitiveF f (u r) - u r * f (u r)) * deriv (fun s ↦ ψ s * s ^ (n - 1)) r +
        p * deriv ψ r * u r * f (u r) * r ^ (n - 1) -
        pLaplacePhi p (deriv u r) * u r * eulerOperatorPLaplace p n ψ r * r ^ ((n : ℤ) - 3) :=
  rfl

/-- The exact antiderivative $P(r)$ of `pohozhaevIntegrandPLaplace` on $(0, 1)$. -/
noncomputable def pohozhaevAntideriv (p : ℝ) (n : ℕ) (f u ψ : ℝ → ℝ) (r : ℝ) : ℝ :=
  r ^ (n - 1) *
      ((p - 1) * ψ r * (pLaplacePhi p (deriv u r) * deriv u r) +
        p * ψ r * primitiveF f (u r) -
        (p - 1) * deriv ψ r * u r * pLaplacePhi p (deriv u r)) +
    ((n : ℝ) - 1) * r ^ ((n : ℤ) - 2) * ψ r * u r * pLaplacePhi p (deriv u r)

/-- Pointwise derivative of `pohozhaevAntideriv` on $(0, 1)$ for any $p > 1$, $n \ge 1$,
continuous $f$, $u$ solving `(3.1)`, and $\psi \in C^2[0, 1]$. -/
theorem hasDerivAt_pohozhaevAntideriv {p : ℝ} {n : ℕ} (hn : 1 ≤ n) {f u ψ : ℝ → ℝ}
    (hf : Continuous f) (hu : IsRadialPLaplaceSolution p n f u)
    (hψ : ContDiffOn ℝ 2 ψ (Icc 0 1)) {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (pohozhaevAntideriv p n f u ψ) (pohozhaevIntegrandPLaplace p n f u ψ r) r := by
  have hr0 : r ≠ 0 := ne_of_gt hr.1
  have hpow : HasDerivAt (fun s : ℝ ↦ s ^ (n - 1)) (((n : ℝ) - 1) / r * r ^ (n - 1)) r :=
    hasDerivAt_pow_pred_of_ne_zero n hn hr0
  have hzpow : HasDerivAt (fun s : ℝ ↦ ((n : ℝ) - 1) * s ^ ((n : ℤ) - 2))
      (((n : ℝ) - 1) * (((n : ℤ) - 2 : ℤ) : ℝ) * r ^ ((n : ℤ) - 3)) r := by
    have hz := (hasDerivAt_zpow ((n : ℤ) - 2) r (Or.inl hr0)).const_mul ((n : ℝ) - 1)
    refine hz.congr_deriv ?_
    have hexp : (n : ℤ) - 2 - 1 = (n : ℤ) - 3 := by omega
    rw [hexp]
    ring
  have hd_u : HasDerivAt u (deriv u r) r :=
    (differentiableAt_of_contDiffOn_Icc (by norm_num) hu.contDiffOn_u hr).hasDerivAt
  have hd_psi : HasDerivAt ψ (deriv ψ r) r :=
    (differentiableAt_of_contDiffOn_Icc (by norm_num) hψ hr).hasDerivAt
  have hd_dpsi : HasDerivAt (deriv ψ) (deriv (deriv ψ) r) r := by
    have h := hasDerivAt_deriv_of_contDiffOn_two hψ hr
    exact h.congr_deriv h.deriv.symm
  have hd_w : HasDerivAt (fun s ↦ pLaplacePhi p (deriv u s))
      (deriv (fun s ↦ pLaplacePhi p (deriv u s)) r) r :=
    ((hu.differentiableOn_flux r hr).differentiableAt (Ioo_mem_nhds hr.1 hr.2)).hasDerivAt
  have hd_kin : HasDerivAt (fun s ↦ (p - 1) * (pLaplacePhi p (deriv u s) * deriv u s))
      (p * deriv u r * deriv (fun s ↦ pLaplacePhi p (deriv u s)) r) r :=
    hasDerivAt_pLaplacePhi_mul_self_comp hu.one_lt_p hd_w
  have hd_F : HasDerivAt (fun s ↦ primitiveF f (u s)) (f (u r) * deriv u r) r :=
    (hasDerivAt_primitiveF hf (u r)).comp r hd_u
  have hd_A1 : HasDerivAt
      (fun s ↦ (p - 1) * ψ s * (pLaplacePhi p (deriv u s) * deriv u s))
      (deriv ψ r * ((p - 1) * (pLaplacePhi p (deriv u r) * deriv u r)) +
        ψ r * (p * deriv u r * deriv (fun s ↦ pLaplacePhi p (deriv u s)) r)) r := by
    have h := hd_psi.mul hd_kin
    change HasDerivAt (fun s ↦ ψ s * ((p - 1) * (pLaplacePhi p (deriv u s) * deriv u s))) _ r at h
    have hfun : (fun s ↦ ψ s * ((p - 1) * (pLaplacePhi p (deriv u s) * deriv u s))) =
        fun s ↦ (p - 1) * ψ s * (pLaplacePhi p (deriv u s) * deriv u s) := by
      ext s
      ring
    rwa [hfun] at h
  have hd_A2 : HasDerivAt (fun s ↦ p * ψ s * primitiveF f (u s))
      ((p * deriv ψ r) * primitiveF f (u r) + p * ψ r * (f (u r) * deriv u r)) r :=
    (hd_psi.const_mul p).mul hd_F
  have hd_A3 : HasDerivAt (fun s ↦ (p - 1) * deriv ψ s * u s * pLaplacePhi p (deriv u s))
      ((((p - 1) * deriv (deriv ψ) r) * u r + (p - 1) * deriv ψ r * deriv u r) *
          pLaplacePhi p (deriv u r) +
        (p - 1) * deriv ψ r * u r * deriv (fun s ↦ pLaplacePhi p (deriv u s)) r) r :=
    (((hd_dpsi.const_mul (p - 1)).mul hd_u).mul hd_w)
  have hd_B : HasDerivAt
      (fun s ↦ ((n : ℝ) - 1) * s ^ ((n : ℤ) - 2) * ψ s * u s * pLaplacePhi p (deriv u s))
      (((((n : ℝ) - 1) * (((n : ℤ) - 2 : ℤ) : ℝ) * r ^ ((n : ℤ) - 3) * ψ r +
            ((n : ℝ) - 1) * r ^ ((n : ℤ) - 2) * deriv ψ r) * u r +
          ((n : ℝ) - 1) * r ^ ((n : ℤ) - 2) * ψ r * deriv u r) *
          pLaplacePhi p (deriv u r) +
        ((n : ℝ) - 1) * r ^ ((n : ℤ) - 2) * ψ r * u r *
          deriv (fun s ↦ pLaplacePhi p (deriv u s)) r) r :=
    (((hzpow.mul hd_psi).mul hd_u).mul hd_w)
  have hd_tot := (hpow.mul ((hd_A1.add hd_A2).sub hd_A3)).add hd_B
  change HasDerivAt (pohozhaevAntideriv p n f u ψ) _ r at hd_tot
  refine hd_tot.congr_deriv ?_
  simp only [Pi.add_apply, Pi.sub_apply]
  have hd_psipow : deriv (fun s ↦ ψ s * s ^ (n - 1)) r =
      deriv ψ r * r ^ (n - 1) + ψ r * (((n : ℝ) - 1) / r * r ^ (n - 1)) :=
    (hd_psi.mul hpow).deriv
  have hw_sub : deriv (fun s ↦ pLaplacePhi p (deriv u s)) r =
      -(((n : ℝ) - 1) / r * pLaplacePhi p (deriv u r)) - f (u r) := by
    have heq := hu.radial_eq r hr
    linarith
  have hz1 : r ^ ((n : ℤ) - 2) = r ^ ((n : ℤ) - 3) * r := by
    have hexp : (n : ℤ) - 2 = ((n : ℤ) - 3) + 1 := by omega
    rw [hexp, zpow_add_one₀ hr0]
  have hz2 : (r ^ (n - 1) : ℝ) = r ^ ((n : ℤ) - 3) * r ^ 2 := by
    have h1 : (r ^ (n - 1) : ℝ) = r ^ ((n - 1 : ℕ) : ℤ) := (zpow_natCast r (n - 1)).symm
    have h2 : (r ^ 2 : ℝ) = r ^ (2 : ℤ) := (zpow_natCast r 2).symm
    rw [h1, h2, ← zpow_add₀ hr0]
    congr 1
    omega
  have hcast : (((n : ℤ) - 2 : ℤ) : ℝ) = (n : ℝ) - 2 := by
    push_cast
    ring
  rw [pohozhaevIntegrandPLaplace, eulerOperatorPLaplace_def, hd_psipow, hw_sub, hcast]
  rw [hz1, hz2]
  field_simp [hr0]
  ring

/-- Interval integrability of `pohozhaevIntegrandPLaplace` on $[0, 1]$ for all $p > 1$,
$n \ge 1$, continuous $f$, $u$ solving `(3.1)`, and $\psi \in C^2[0, 1]$. -/
theorem intervalIntegrable_pohozhaevIntegrandPLaplace {p : ℝ} {n : ℕ} (hn : 1 ≤ n)
    {f u ψ : ℝ → ℝ} (hf : Continuous f) (hu : IsRadialPLaplaceSolution p n f u)
    (hψ : ContDiffOn ℝ 2 ψ (Icc 0 1)) :
    IntervalIntegrable (pohozhaevIntegrandPLaplace p n f u ψ) volume 0 1 := by
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one]
  have hcont_ioo : ContinuousOn (pohozhaevIntegrandPLaplace p n f u ψ) (Ioo 0 1) := by
    intro r hr
    have hr0 : r ≠ 0 := ne_of_gt hr.1
    have hc_u : ContinuousAt u r :=
      (differentiableAt_of_contDiffOn_Icc (by norm_num) hu.contDiffOn_u hr).continuousAt
    have hc_psi : ContinuousAt ψ r :=
      (differentiableAt_of_contDiffOn_Icc (by norm_num) hψ hr).continuousAt
    have hc_dpsi : ContinuousAt (deriv ψ) r :=
      (hasDerivAt_deriv_of_contDiffOn_two hψ hr).continuousAt
    have hc_ddpsi : ContinuousAt (deriv (deriv ψ)) r := by
      have hs : UniqueDiffOn ℝ (Icc (0 : ℝ) 1) := uniqueDiffOn_Icc zero_lt_one
      have hg1 : ContDiffOn ℝ 1 (derivWithin ψ (Icc 0 1)) (Icc 0 1) :=
        hψ.derivWithin hs (by norm_num)
      have hc2 : ContinuousOn (derivWithin (derivWithin ψ (Icc 0 1)) (Icc 0 1)) (Icc 0 1) :=
        hg1.continuousOn_derivWithin hs le_rfl
      have hc2_at : ContinuousAt (derivWithin (derivWithin ψ (Icc 0 1)) (Icc 0 1)) r :=
        hc2.continuousAt (Icc_mem_nhds hr.1 hr.2)
      have hev : derivWithin (derivWithin ψ (Icc 0 1)) (Icc 0 1) =ᶠ[𝓝 r] deriv (deriv ψ) := by
        filter_upwards [Ioo_mem_nhds hr.1 hr.2] with s hs_mem
        exact (hasDerivAt_deriv_of_contDiffOn_two hψ hs_mem).deriv.symm
      exact hc2_at.congr hev
    have hc_w : ContinuousAt (fun s ↦ pLaplacePhi p (deriv u s)) r :=
      ((hu.differentiableOn_flux r hr).differentiableAt (Ioo_mem_nhds hr.1 hr.2)).continuousAt
    have hc_psipow : ContinuousAt (deriv (fun s ↦ ψ s * s ^ (n - 1))) r := by
      have hev : (fun s ↦ deriv ψ s * s ^ (n - 1) +
          ψ s * (((n : ℝ) - 1) / s * s ^ (n - 1))) =ᶠ[𝓝 r]
          deriv (fun s ↦ ψ s * s ^ (n - 1)) := by
        filter_upwards [Ioo_mem_nhds hr.1 hr.2] with s hs_mem
        have hd_s := (differentiableAt_of_contDiffOn_Icc (by norm_num) hψ hs_mem).hasDerivAt.mul
          (hasDerivAt_pow_pred_of_ne_zero n hn (ne_of_gt hs_mem.1))
        exact hd_s.deriv.symm
      have hc_lhs : ContinuousAt (fun s ↦ deriv ψ s * s ^ (n - 1) +
          ψ s * (((n : ℝ) - 1) / s * s ^ (n - 1))) r :=
        (hc_dpsi.mul (continuous_pow (n - 1)).continuousAt).add
          (hc_psi.mul (((continuousAt_const.div continuousAt_id hr0)).mul
            (continuous_pow (n - 1)).continuousAt))
      exact hc_lhs.congr hev
    have hc_euler : ContinuousAt (eulerOperatorPLaplace p n ψ) r :=
      (((continuousAt_const.mul (continuous_pow 2).continuousAt).mul hc_ddpsi).sub
        ((continuousAt_const.mul continuousAt_id).mul hc_dpsi)).add
        (continuousAt_const.mul hc_psi)
    have hc_zpow : ContinuousAt (fun s : ℝ ↦ s ^ ((n : ℤ) - 3)) r :=
      (hasDerivAt_zpow ((n : ℤ) - 3) r (Or.inl hr0)).continuousAt
    have hc_fu : ContinuousAt (fun s ↦ f (u s)) r := hf.continuousAt.comp hc_u
    have hc_Fu : ContinuousAt (fun s ↦ primitiveF f (u s)) r :=
      (continuous_primitiveF hf).continuousAt.comp hc_u
    have hc_all : ContinuousAt (pohozhaevIntegrandPLaplace p n f u ψ) r :=
      (((((continuousAt_const.mul hc_Fu).sub (hc_u.mul hc_fu)).mul hc_psipow).add
        ((((continuousAt_const.mul hc_dpsi).mul hc_u).mul hc_fu).mul
          (continuous_pow (n - 1)).continuousAt)).sub
        (((hc_w.mul hc_u).mul hc_euler).mul hc_zpow))
    exact hc_all.continuousWithinAt
  obtain ⟨Mu, hMu0, hMu⟩ := exists_bound_deriv_and_deriv2 hu.contDiffOn_u
  obtain ⟨Mψ, hMψ0, hMψ⟩ := exists_bound_deriv_and_deriv2 hψ
  obtain ⟨Mf, hMf⟩ := isCompact_Icc.bddAbove_image
    (hf.comp_continuousOn hu.contDiffOn_u.continuousOn).abs
  obtain ⟨MF, hMF⟩ := isCompact_Icc.bddAbove_image
    ((continuous_primitiveF hf).comp_continuousOn hu.contDiffOn_u.continuousOn).abs
  obtain ⟨Cw, hCw0, hCw⟩ := exists_bound_flux_div_r hn hf hu
  set Bf := max 0 Mf
  set BF := max 0 MF
  set K1 := (|p| * BF + Mu * Bf) * (Mψ + n * Mψ)
  set K2 := |p| * Mψ * Mu * Bf
  set K3 := Cw * Mu * ((|p - 1| + n + n) * Mψ) +
    (|Mu| ^ (p - 1) * Mu * (|p - 1| * Mψ))
  refine Integrable.of_bound (hcont_ioo.aestronglyMeasurable measurableSet_Ioo)
    (K1 + K2 + K3) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
  have hr_icc : r ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hr
  have hr0 : 0 < r := hr.1
  have hr1 : r ≤ 1 := le_of_lt hr.2
  obtain ⟨hu_b, hdu_b, _⟩ := hMu r hr
  obtain ⟨hψ_b, hdψ_b, hddψ_b⟩ := hMψ r hr
  have hf_b : |f (u r)| ≤ Bf :=
    le_trans (hMf ⟨r, hr_icc, rfl⟩) (le_max_right 0 Mf)
  have hF_b : |primitiveF f (u r)| ≤ BF :=
    le_trans (hMF ⟨r, hr_icc, rfl⟩) (le_max_right 0 MF)
  have hd_psipow : |deriv (fun s ↦ ψ s * s ^ (n - 1)) r| ≤ Mψ + n * Mψ := by
    have hd_m := (differentiableAt_of_contDiffOn_Icc (by norm_num) hψ hr).hasDerivAt.mul
      (hasDerivAt_pow (n - 1) r)
    change HasDerivAt (fun s ↦ ψ s * s ^ (n - 1)) _ r at hd_m
    rw [hd_m.deriv]
    have hpow1 : |r ^ (n - 1)| ≤ 1 := by
      rw [abs_of_pos (pow_pos hr0 _)]
      exact pow_le_one₀ (le_of_lt hr0) hr1
    have hpow2 : |((n - 1 : ℕ) : ℝ) * r ^ (n - 1 - 1)| ≤ n := by
      rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _), abs_of_pos (pow_pos hr0 _)]
      have hle_n : ((n - 1 : ℕ) : ℝ) ≤ n := by
        exact_mod_cast Nat.sub_le n 1
      have hp_le : r ^ (n - 1 - 1) ≤ 1 := pow_le_one₀ (le_of_lt hr0) hr1
      nlinarith
    calc
      |deriv ψ r * r ^ (n - 1) + ψ r * (((n - 1 : ℕ) : ℝ) * r ^ (n - 1 - 1))| ≤
          |deriv ψ r| * |r ^ (n - 1)| + |ψ r| * |((n - 1 : ℕ) : ℝ) * r ^ (n - 1 - 1)| := by
        simpa [abs_mul] using abs_add_le (deriv ψ r * r ^ (n - 1))
          (ψ r * (((n - 1 : ℕ) : ℝ) * r ^ (n - 1 - 1)))
      _ ≤ Mψ * 1 + Mψ * n :=
        add_le_add (mul_le_mul hdψ_b hpow1 (abs_nonneg _) hMψ0)
          (mul_le_mul hψ_b hpow2 (abs_nonneg _) hMψ0)
      _ = Mψ + n * Mψ := by ring
  have hterm1 : |(p * primitiveF f (u r) - u r * f (u r)) *
      deriv (fun s ↦ ψ s * s ^ (n - 1)) r| ≤ K1 := by
    rw [abs_mul]
    have hsub_b : |p * primitiveF f (u r) - u r * f (u r)| ≤ |p| * BF + Mu * Bf := by
      calc
        |p * primitiveF f (u r) - u r * f (u r)| ≤
            |p| * |primitiveF f (u r)| + |u r| * |f (u r)| := by
          simpa [abs_mul] using abs_sub (p * primitiveF f (u r)) (u r * f (u r))
        _ ≤ |p| * BF + Mu * Bf :=
          add_le_add (mul_le_mul_of_nonneg_left hF_b (abs_nonneg p))
            (mul_le_mul hu_b hf_b (abs_nonneg _) hMu0)
    exact mul_le_mul hsub_b hd_psipow (abs_nonneg _) (by positivity)
  have hterm2 : |p * deriv ψ r * u r * f (u r) * r ^ (n - 1)| ≤ K2 := by
    have hpow1 : |r ^ (n - 1)| ≤ 1 := by
      rw [abs_of_pos (pow_pos hr0 _)]
      exact pow_le_one₀ (le_of_lt hr0) hr1
    calc
      |p * deriv ψ r * u r * f (u r) * r ^ (n - 1)| =
          |p| * |deriv ψ r| * |u r| * |f (u r)| * |r ^ (n - 1)| := by
        simp [abs_mul]
      _ ≤ |p| * Mψ * Mu * Bf * 1 := by
        refine mul_le_mul ?_ hpow1 (abs_nonneg _) (by positivity)
        refine mul_le_mul ?_ hf_b (abs_nonneg _) (by positivity)
        refine mul_le_mul ?_ hu_b (abs_nonneg _) (by positivity)
        exact mul_le_mul_of_nonneg_left hdψ_b (abs_nonneg p)
      _ = K2 := by ring
  have hterm3 : |pLaplacePhi p (deriv u r) * u r *
      eulerOperatorPLaplace p n ψ r * r ^ ((n : ℤ) - 3)| ≤ K3 := by
    rcases eq_or_lt_of_le hn with rfl | hn2
    · have heul1 : eulerOperatorPLaplace p 1 ψ r * r ^ ((1 : ℤ) - 3) =
          (p - 1) * deriv (deriv ψ) r := by
        rw [eulerOperatorPLaplace_def]
        have hz : r ^ ((1 : ℤ) - 3) = (r ^ 2)⁻¹ := by
          have hexp : (1 : ℤ) - 3 = -(2 : ℤ) := by omega
          rw [hexp, zpow_neg]
          rfl
        rw [hz]
        simp only [Nat.cast_one, sub_self, zero_mul, sub_zero, add_zero]
        field_simp [ne_of_gt hr0]
      have hphi_b : |pLaplacePhi p (deriv u r)| ≤ |Mu| ^ (p - 1) := by
        rw [abs_pLaplacePhi hu.one_lt_p]
        have hMu_abs : |deriv u r| ≤ |Mu| := le_trans hdu_b (le_abs_self Mu)
        exact Real.rpow_le_rpow (abs_nonneg _) hMu_abs (le_of_lt (sub_pos.mpr hu.one_lt_p))
      calc
        |pLaplacePhi p (deriv u r) * u r * eulerOperatorPLaplace p 1 ψ r * r ^ ((1 : ℤ) - 3)| =
            |pLaplacePhi p (deriv u r)| * |u r| * |(p - 1) * deriv (deriv ψ) r| := by
          rw [mul_assoc (pLaplacePhi p (deriv u r) * u r), heul1, abs_mul, abs_mul]
        _ ≤ |Mu| ^ (p - 1) * Mu * (|p - 1| * Mψ) := by
          refine mul_le_mul (mul_le_mul hphi_b hu_b (abs_nonneg _) (by positivity)) ?_
            (abs_nonneg _) (by positivity)
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left hddψ_b (abs_nonneg _)
        _ ≤ K3 := by
          have hpos_left : 0 ≤ Cw * Mu * ((|p - 1| + (1 : ℕ) + (1 : ℕ)) * Mψ) := by positivity
          linarith
    · have hz_eq : pLaplacePhi p (deriv u r) * u r *
          eulerOperatorPLaplace p n ψ r * r ^ ((n : ℤ) - 3) =
          (pLaplacePhi p (deriv u r) / r) * u r * eulerOperatorPLaplace p n ψ r * r ^ (n - 2) := by
        have hz : r ^ ((n : ℤ) - 3) = r⁻¹ * r ^ (n - 2) := by
          have h1 : (r ^ (n - 2) : ℝ) = r ^ ((n - 2 : ℕ) : ℤ) := (zpow_natCast r (n - 2)).symm
          rw [h1, ← zpow_neg_one, ← zpow_add₀ (ne_of_gt hr0)]
          congr 1
          omega
        rw [hz]
        ring
      rw [hz_eq]
      have hpow_le : |r ^ (n - 2)| ≤ 1 := by
        rw [abs_of_pos (pow_pos hr0 _)]
        exact pow_le_one₀ (le_of_lt hr0) hr1
      have heul_b : |eulerOperatorPLaplace p n ψ r| ≤ (|p - 1| + n + n) * Mψ := by
        rw [eulerOperatorPLaplace_def]
        have hr2_le : |r ^ 2| ≤ 1 := by
          rw [abs_of_pos (pow_pos hr0 2)]
          exact pow_le_one₀ (le_of_lt hr0) hr1
        have hr_le : |r| ≤ 1 := by
          rw [abs_of_pos hr0]
          exact hr1
        have hn1_nonneg : 0 ≤ (n : ℝ) - 1 := by
          have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast le_of_lt hn2
          linarith
        have hn1_le : |(n : ℝ) - 1| ≤ n := by
          rw [abs_of_nonneg hn1_nonneg]
          linarith
        have h1 : |(p - 1) * r ^ 2 * deriv (deriv ψ) r| ≤ |p - 1| * Mψ := by
          rw [abs_mul, abs_mul]
          calc
            |p - 1| * |r ^ 2| * |deriv (deriv ψ) r| ≤ |p - 1| * 1 * Mψ := by
              refine mul_le_mul (mul_le_mul_of_nonneg_left hr2_le (abs_nonneg _)) hddψ_b
                (abs_nonneg _) (by positivity)
            _ = |p - 1| * Mψ := by ring
        have h2 : |((n : ℝ) - 1) * r * deriv ψ r| ≤ n * Mψ := by
          rw [abs_mul, abs_mul]
          calc
            |(n : ℝ) - 1| * |r| * |deriv ψ r| ≤ n * 1 * Mψ := by
              refine mul_le_mul (mul_le_mul hn1_le hr_le (abs_nonneg _) (Nat.cast_nonneg n))
                hdψ_b (abs_nonneg _) (by positivity)
            _ = n * Mψ := by ring
        have h3 : |((n : ℝ) - 1) * ψ r| ≤ n * Mψ := by
          rw [abs_mul]
          exact mul_le_mul hn1_le hψ_b (abs_nonneg _) (Nat.cast_nonneg n)
        calc
          |(p - 1) * r ^ 2 * deriv (deriv ψ) r - ((n : ℝ) - 1) * r * deriv ψ r +
              ((n : ℝ) - 1) * ψ r| ≤
              |(p - 1) * r ^ 2 * deriv (deriv ψ) r| + |((n : ℝ) - 1) * r * deriv ψ r| +
                |((n : ℝ) - 1) * ψ r| := by
            linarith [abs_add_le ((p - 1) * r ^ 2 * deriv (deriv ψ) r -
                ((n : ℝ) - 1) * r * deriv ψ r) (((n : ℝ) - 1) * ψ r),
              abs_sub ((p - 1) * r ^ 2 * deriv (deriv ψ) r) (((n : ℝ) - 1) * r * deriv ψ r)]
          _ ≤ |p - 1| * Mψ + n * Mψ + n * Mψ := by linarith
          _ = (|p - 1| + n + n) * Mψ := by ring
      calc
        |(pLaplacePhi p (deriv u r) / r) * u r * eulerOperatorPLaplace p n ψ r * r ^ (n - 2)| =
            |pLaplacePhi p (deriv u r) / r| * |u r| *
              |eulerOperatorPLaplace p n ψ r| * |r ^ (n - 2)| := by
          simp [abs_mul]
        _ ≤ Cw * Mu * ((|p - 1| + n + n) * Mψ) * 1 := by
          refine mul_le_mul ?_ hpow_le (abs_nonneg _) (by positivity)
          refine mul_le_mul ?_ heul_b (abs_nonneg _) (by positivity)
          exact mul_le_mul (hCw r hr) hu_b (abs_nonneg _) hCw0
        _ ≤ K3 := by
          have hpos_right : 0 ≤ |Mu| ^ (p - 1) * Mu * (|p - 1| * Mψ) := by positivity
          linarith
  rw [Real.norm_eq_abs, pohozhaevIntegrandPLaplace]
  linarith [abs_sub ((p * primitiveF f (u r) - u r * f (u r)) *
      deriv (fun s ↦ ψ s * s ^ (n - 1)) r + p * deriv ψ r * u r * f (u r) * r ^ (n - 1))
    (pLaplacePhi p (deriv u r) * u r * eulerOperatorPLaplace p n ψ r * r ^ ((n : ℤ) - 3)),
    abs_add_le ((p * primitiveF f (u r) - u r * f (u r)) * deriv (fun s ↦ ψ s * s ^ (n - 1)) r)
      (p * deriv ψ r * u r * f (u r) * r ^ (n - 1))]

/-- Sharp generalized radial $p$-Laplace Pohozhaev identity valid for all dimensions $n \ge 1$,
including the explicit $r = 0$ boundary term $-p \psi(0) F(u(0))$ when $n = 1$. -/
theorem pohozhaev_pLaplace_general {p : ℝ} {n : ℕ} (hn : 1 ≤ n) {f u ψ : ℝ → ℝ}
    (hf : Continuous f) (hu : IsRadialPLaplaceSolution p n f u)
    (hψ : ContDiffOn ℝ 2 ψ (Icc 0 1)) :
    (∫ r in (0 : ℝ)..1,
        ((p * primitiveF f (u r) - u r * f (u r)) * deriv (fun s ↦ ψ s * s ^ (n - 1)) r +
          p * deriv ψ r * u r * f (u r) * r ^ (n - 1) -
          pLaplacePhi p (deriv u r) * u r *
            eulerOperatorPLaplace p n ψ r * r ^ ((n : ℤ) - 3))) =
      (p - 1) * pLaplacePhi p (derivWithin u (Icc 0 1) 1) * ψ 1 *
          derivWithin u (Icc 0 1) 1 -
        if n = 1 then p * ψ 0 * primitiveF f (u 0) else 0 := by
  have hint := intervalIntegrable_pohozhaevIntegrandPLaplace hn hf hu hψ
  have hgt_le : 𝓝[>] (0 : ℝ) ≤ 𝓝[Icc 0 1] 0 := by
    rw [nhdsWithin_le_iff]
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with s hs
    exact Ioo_subset_Icc_self hs
  have hlt_le : 𝓝[<] (1 : ℝ) ≤ 𝓝[Icc 0 1] 1 := by
    rw [nhdsWithin_le_iff]
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with s hs
    exact Ioo_subset_Icc_self hs
  have hu0_lim : Tendsto u (𝓝[>] 0) (𝓝 (u 0)) :=
    (hu.contDiffOn_u.continuousOn 0 (left_mem_Icc.mpr zero_le_one)).mono_left hgt_le
  have hu1_lim : Tendsto u (𝓝[<] 1) (𝓝 0) := by
    have h := (hu.contDiffOn_u.continuousOn 1 (right_mem_Icc.mpr zero_le_one)).mono_left hlt_le
    rwa [hu.eval_one] at h
  have hψ0_lim : Tendsto ψ (𝓝[>] 0) (𝓝 (ψ 0)) :=
    (hψ.continuousOn 0 (left_mem_Icc.mpr zero_le_one)).mono_left hgt_le
  have hψ1_lim : Tendsto ψ (𝓝[<] 1) (𝓝 (ψ 1)) :=
    (hψ.continuousOn 1 (right_mem_Icc.mpr zero_le_one)).mono_left hlt_le
  have hdu0 : Tendsto (deriv u) (𝓝[>] 0) (𝓝 0) := by
    have h := tendsto_deriv_nhdsGT_zero hu.contDiffOn_u
    rwa [hu.deriv_zero] at h
  have hdu1 : Tendsto (deriv u) (𝓝[<] 1) (𝓝 (derivWithin u (Icc 0 1) 1)) :=
    tendsto_deriv_nhdsLT_one hu.contDiffOn_u
  have hdψ0 : Tendsto (deriv ψ) (𝓝[>] 0) (𝓝 (derivWithin ψ (Icc 0 1) 0)) :=
    tendsto_deriv_nhdsGT_zero hψ
  have hdψ1 : Tendsto (deriv ψ) (𝓝[<] 1) (𝓝 (derivWithin ψ (Icc 0 1) 1)) :=
    tendsto_deriv_nhdsLT_one hψ
  have hw0 : Tendsto (fun s ↦ pLaplacePhi p (deriv u s)) (𝓝[>] 0) (𝓝 0) := by
    have hp0 := ((continuous_pLaplacePhi hu.one_lt_p).continuousAt (x := 0)).tendsto
    rw [pLaplacePhi_zero] at hp0
    exact hp0.comp hdu0
  have hw1 : Tendsto (fun s ↦ pLaplacePhi p (deriv u s)) (𝓝[<] 1)
      (𝓝 (pLaplacePhi p (derivWithin u (Icc 0 1) 1))) :=
    ((continuous_pLaplacePhi hu.one_lt_p).continuousAt).tendsto.comp hdu1
  have hF0 : Tendsto (fun s ↦ primitiveF f (u s)) (𝓝[>] 0) (𝓝 (primitiveF f (u 0))) :=
    ((continuous_primitiveF hf).continuousAt).tendsto.comp hu0_lim
  have hF1 : Tendsto (fun s ↦ primitiveF f (u s)) (𝓝[<] 1) (𝓝 0) := by
    have h := ((continuous_primitiveF hf).continuousAt (x := 0)).tendsto.comp hu1_lim
    rwa [primitiveF_zero] at h
  have hB0 : Tendsto
      (fun s ↦ ((n : ℝ) - 1) * s ^ ((n : ℤ) - 2) * ψ s * u s * pLaplacePhi p (deriv u s))
      (𝓝[>] 0) (𝓝 0) := by
    rcases eq_or_lt_of_le hn with rfl | hn2
    · simp
    · have hz_ev : (fun s : ℝ ↦ ((n : ℝ) - 1) * s ^ ((n : ℤ) - 2) * ψ s * u s *
          pLaplacePhi p (deriv u s)) =ᶠ[𝓝[>] 0]
          fun s : ℝ ↦ ((n : ℝ) - 1) * s ^ (n - 2) * ψ s * u s * pLaplacePhi p (deriv u s) := by
        filter_upwards [self_mem_nhdsWithin] with s _
        have hexp : (n : ℤ) - 2 = ((n - 2 : ℕ) : ℤ) := by omega
        rw [hexp, zpow_natCast]
      have hpow0 : Tendsto (fun s : ℝ ↦ s ^ (n - 2)) (𝓝[>] 0) (𝓝 ((0 : ℝ) ^ (n - 2))) :=
        ((continuous_pow (n - 2)).continuousAt).tendsto.mono_left nhdsWithin_le_nhds
      have hprod := ((((tendsto_const_nhds (x := (n : ℝ) - 1)).mul hpow0).mul hψ0_lim).mul
        hu0_lim).mul hw0
      rw [mul_zero] at hprod
      exact hprod.congr' hz_ev.symm
  have hB1 : Tendsto
      (fun s ↦ ((n : ℝ) - 1) * s ^ ((n : ℤ) - 2) * ψ s * u s * pLaplacePhi p (deriv u s))
      (𝓝[<] 1) (𝓝 0) := by
    have hz1 : Tendsto (fun s : ℝ ↦ s ^ ((n : ℤ) - 2)) (𝓝[<] 1) (𝓝 ((1 : ℝ) ^ ((n : ℤ) - 2))) :=
      ((hasDerivAt_zpow ((n : ℤ) - 2) 1 (Or.inl one_ne_zero)).continuousAt).tendsto.mono_left
        nhdsWithin_le_nhds
    have hprod := ((((tendsto_const_nhds (x := (n : ℝ) - 1)).mul hz1).mul hψ1_lim).mul
      hu1_lim).mul hw1
    simpa using hprod
  have hP0 : Tendsto (pohozhaevAntideriv p n f u ψ) (𝓝[>] 0)
      (𝓝 (if n = 1 then p * ψ 0 * primitiveF f (u 0) else 0)) := by
    have hbrack0 : Tendsto (fun s ↦ (p - 1) * ψ s * (pLaplacePhi p (deriv u s) * deriv u s) +
        p * ψ s * primitiveF f (u s) -
        (p - 1) * deriv ψ s * u s * pLaplacePhi p (deriv u s)) (𝓝[>] 0)
        (𝓝 (p * ψ 0 * primitiveF f (u 0))) := by
      have h1 := (((tendsto_const_nhds (x := p - 1).mul hψ0_lim).mul (hw0.mul hdu0)).add
        ((tendsto_const_nhds (x := p).mul hψ0_lim).mul hF0)).sub
        (((tendsto_const_nhds (x := p - 1).mul hdψ0).mul hu0_lim).mul hw0)
      simpa using h1
    rcases eq_or_lt_of_le hn with rfl | hn2
    · simp only [↓reduceIte]
      have hpow0 : Tendsto (fun s : ℝ ↦ s ^ (1 - 1)) (𝓝[>] 0) (𝓝 1) := by
        simp
      have htot := (hpow0.mul hbrack0).add hB0
      have hlim_val : (1 : ℝ) * (p * ψ 0 * primitiveF f (u 0)) + 0 =
          p * ψ 0 * primitiveF f (u 0) := by ring
      rw [hlim_val] at htot
      exact htot.congr (fun _ ↦ rfl)
    · have hne1 : n ≠ 1 := ne_of_gt hn2
      simp only [hne1, ↓reduceIte]
      have hpow0 : Tendsto (fun s : ℝ ↦ s ^ (n - 1)) (𝓝[>] 0) (𝓝 0) := by
        have ht0 := ((continuous_pow (n - 1)).continuousAt (x := (0 : ℝ))).tendsto.mono_left
          (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
        rwa [zero_pow (by omega)] at ht0
      have htot := (hpow0.mul hbrack0).add hB0
      have hlim_val : (0 : ℝ) * (p * ψ 0 * primitiveF f (u 0)) + 0 = 0 := by ring
      rw [hlim_val] at htot
      exact htot.congr (fun _ ↦ rfl)
  have hP1 : Tendsto (pohozhaevAntideriv p n f u ψ) (𝓝[<] 1)
      (𝓝 ((p - 1) * pLaplacePhi p (derivWithin u (Icc 0 1) 1) * ψ 1 *
        derivWithin u (Icc 0 1) 1)) := by
    have hpow1 : Tendsto (fun s : ℝ ↦ s ^ (n - 1)) (𝓝[<] 1) (𝓝 1) := by
      have ht1 := ((continuous_pow (n - 1)).continuousAt (x := (1 : ℝ))).tendsto.mono_left
        (nhdsWithin_le_nhds (s := Iio (1 : ℝ)))
      rwa [one_pow] at ht1
    have hbrack1 := (((tendsto_const_nhds (x := p - 1).mul hψ1_lim).mul (hw1.mul hdu1)).add
      ((tendsto_const_nhds (x := p).mul hψ1_lim).mul hF1)).sub
      (((tendsto_const_nhds (x := p - 1).mul hdψ1).mul hu1_lim).mul hw1)
    have htot := (hpow1.mul hbrack1).add hB1
    have heq_val : (1 : ℝ) *
        ((p - 1) * ψ 1 *
            (pLaplacePhi p (derivWithin u (Icc 0 1) 1) * derivWithin u (Icc 0 1) 1) +
          p * ψ 1 * 0 -
          (p - 1) * derivWithin ψ (Icc 0 1) 1 * 0 *
            pLaplacePhi p (derivWithin u (Icc 0 1) 1)) + 0 =
        (p - 1) * pLaplacePhi p (derivWithin u (Icc 0 1) 1) * ψ 1 *
          derivWithin u (Icc 0 1) 1 := by
      ring
    rw [← heq_val]
    exact htot
  exact integral_eq_sub_of_hasDerivAt_of_tendsto zero_lt_one
    (fun r hr ↦ hasDerivAt_pohozhaevAntideriv hn hf hu hψ hr) hint hP0 hP1

/-- Generalized Pohozhaev identity for radial solutions of $p$-Laplace equations on the unit
ball in $\mathbb{R}^n$ ($n \ge 2$, $p > 1$). -/
theorem pohozhaev_pLaplace {p : ℝ} {n : ℕ} (hn : 2 ≤ n) {f u ψ : ℝ → ℝ}
    (hf : Continuous f) (hu : IsRadialPLaplaceSolution p n f u)
    (hψ : ContDiffOn ℝ 2 ψ (Icc 0 1)) :
    (∫ r in (0 : ℝ)..1,
        ((p * primitiveF f (u r) - u r * f (u r)) * deriv (fun s ↦ ψ s * s ^ (n - 1)) r +
          p * deriv ψ r * u r * f (u r) * r ^ (n - 1) -
          pLaplacePhi p (deriv u r) * u r *
            eulerOperatorPLaplace p n ψ r * r ^ ((n : ℤ) - 3))) =
      (p - 1) * pLaplacePhi p (derivWithin u (Icc 0 1) 1) * ψ 1 *
        derivWithin u (Icc 0 1) 1 := by
  have hgen := pohozhaev_pLaplace_general (le_trans (by norm_num) hn) hf hu hψ
  have hne1 : n ≠ 1 := by omega
  simpa [hne1] using hgen

/-- Generalized radial $p$-Laplace Pohozhaev identity valid for all $n \ge 1$ whenever
$\psi(0) = 0$. -/
theorem pohozhaev_pLaplace_of_psi_zero {p : ℝ} {n : ℕ} (hn : 1 ≤ n) {f u ψ : ℝ → ℝ}
    (hf : Continuous f) (hu : IsRadialPLaplaceSolution p n f u)
    (hψ : ContDiffOn ℝ 2 ψ (Icc 0 1)) (hψ0 : ψ 0 = 0) :
    (∫ r in (0 : ℝ)..1,
        ((p * primitiveF f (u r) - u r * f (u r)) * deriv (fun s ↦ ψ s * s ^ (n - 1)) r +
          p * deriv ψ r * u r * f (u r) * r ^ (n - 1) -
          pLaplacePhi p (deriv u r) * u r *
            eulerOperatorPLaplace p n ψ r * r ^ ((n : ℤ) - 3))) =
      (p - 1) * pLaplacePhi p (derivWithin u (Icc 0 1) 1) * ψ 1 *
        derivWithin u (Icc 0 1) 1 := by
  have hgen := pohozhaev_pLaplace_general hn hf hu hψ
  simpa [hψ0] using hgen

/-- Ambient-derivative form of the generalized radial $p$-Laplace Pohozhaev identity when $u$ is
differentiable at $r = 1$. -/
theorem pohozhaev_pLaplace_deriv {p : ℝ} {n : ℕ} (hn : 2 ≤ n) {f u ψ : ℝ → ℝ}
    (hf : Continuous f) (hu : IsRadialPLaplaceSolution p n f u)
    (hu1_diff : DifferentiableAt ℝ u 1) (hψ : ContDiffOn ℝ 2 ψ (Icc 0 1)) :
    (∫ r in (0 : ℝ)..1,
        ((p * primitiveF f (u r) - u r * f (u r)) * deriv (fun s ↦ ψ s * s ^ (n - 1)) r +
          p * deriv ψ r * u r * f (u r) * r ^ (n - 1) -
          pLaplacePhi p (deriv u r) * u r *
            eulerOperatorPLaplace p n ψ r * r ^ ((n : ℤ) - 3))) =
      (p - 1) * pLaplacePhi p (deriv u 1) * ψ 1 * deriv u 1 := by
  have hd1 : derivWithin u (Icc 0 1) 1 = deriv u 1 :=
    hu1_diff.derivWithin (uniqueDiffOn_Icc zero_lt_one 1 (right_mem_Icc.mpr zero_le_one))
  rw [← hd1]
  exact pohozhaev_pLaplace hn hf hu hψ

/-- Generalized Pohozhaev identity for radial solutions of semilinear Laplace equations on the
unit ball in $\mathbb{R}^n$ ($n \ge 2$). -/
theorem pohozhaev_laplace {n : ℕ} (hn : 2 ≤ n) {f u ψ : ℝ → ℝ}
    (hf : Continuous f) (hu : IsRadialLaplaceSolution n f u)
    (hψ : ContDiffOn ℝ 2 ψ (Icc 0 1)) :
    (∫ r in (0 : ℝ)..1,
        (2 * deriv (fun s ↦ ψ s * s ^ (n - 1)) r * primitiveF f (u r) +
          (2 * deriv ψ r * r ^ (n - 1) - deriv (fun s ↦ ψ s * s ^ (n - 1)) r) *
            u r * f (u r) -
          u r * deriv u r * eulerOperatorLaplace n ψ r * r ^ ((n : ℤ) - 3))) =
      ψ 1 * (derivWithin u (Icc 0 1) 1) ^ 2 := by
  have hu_p : IsRadialPLaplaceSolution 2 n f u :=
    (isRadialPLaplaceSolution_two_iff n f u).mpr hu
  have hp2 := pohozhaev_pLaplace hn hf hu_p hψ
  have hint_eq :
      (fun r ↦ 2 * deriv (fun s ↦ ψ s * s ^ (n - 1)) r * primitiveF f (u r) +
        (2 * deriv ψ r * r ^ (n - 1) - deriv (fun s ↦ ψ s * s ^ (n - 1)) r) *
          u r * f (u r) -
        u r * deriv u r * eulerOperatorLaplace n ψ r * r ^ ((n : ℤ) - 3)) =
      fun r ↦ ((2 : ℝ) * primitiveF f (u r) - u r * f (u r)) *
          deriv (fun s ↦ ψ s * s ^ (n - 1)) r +
        2 * deriv ψ r * u r * f (u r) * r ^ (n - 1) -
        pLaplacePhi 2 (deriv u r) * u r *
          eulerOperatorPLaplace 2 n ψ r * r ^ ((n : ℤ) - 3) := by
    ext r
    rw [pLaplacePhi_two, eulerOperatorPLaplace_two]
    ring
  rw [hint_eq, hp2, pLaplacePhi_two]
  ring

/-- Generalized radial Laplace Pohozhaev identity valid for all $n \ge 1$ whenever
$\psi(0) = 0$. -/
theorem pohozhaev_laplace_of_psi_zero {n : ℕ} (hn : 1 ≤ n) {f u ψ : ℝ → ℝ}
    (hf : Continuous f) (hu : IsRadialLaplaceSolution n f u)
    (hψ : ContDiffOn ℝ 2 ψ (Icc 0 1)) (hψ0 : ψ 0 = 0) :
    (∫ r in (0 : ℝ)..1,
        (2 * deriv (fun s ↦ ψ s * s ^ (n - 1)) r * primitiveF f (u r) +
          (2 * deriv ψ r * r ^ (n - 1) - deriv (fun s ↦ ψ s * s ^ (n - 1)) r) *
            u r * f (u r) -
          u r * deriv u r * eulerOperatorLaplace n ψ r * r ^ ((n : ℤ) - 3))) =
      ψ 1 * (derivWithin u (Icc 0 1) 1) ^ 2 := by
  have hu_p : IsRadialPLaplaceSolution 2 n f u :=
    (isRadialPLaplaceSolution_two_iff n f u).mpr hu
  have hp2 := pohozhaev_pLaplace_of_psi_zero hn hf hu_p hψ hψ0
  have hint_eq :
      (fun r ↦ 2 * deriv (fun s ↦ ψ s * s ^ (n - 1)) r * primitiveF f (u r) +
        (2 * deriv ψ r * r ^ (n - 1) - deriv (fun s ↦ ψ s * s ^ (n - 1)) r) *
          u r * f (u r) -
        u r * deriv u r * eulerOperatorLaplace n ψ r * r ^ ((n : ℤ) - 3)) =
      fun r ↦ ((2 : ℝ) * primitiveF f (u r) - u r * f (u r)) *
          deriv (fun s ↦ ψ s * s ^ (n - 1)) r +
        2 * deriv ψ r * u r * f (u r) * r ^ (n - 1) -
        pLaplacePhi 2 (deriv u r) * u r *
          eulerOperatorPLaplace 2 n ψ r * r ^ ((n : ℤ) - 3) := by
    ext r
    rw [pLaplacePhi_two, eulerOperatorPLaplace_two]
    ring
  rw [hint_eq, hp2, pLaplacePhi_two]
  ring

/-- Ambient-derivative form of the generalized radial Laplace Pohozhaev identity when $u$ is
differentiable at $r = 1$. -/
theorem pohozhaev_laplace_deriv {n : ℕ} (hn : 2 ≤ n) {f u ψ : ℝ → ℝ}
    (hf : Continuous f) (hu : IsRadialLaplaceSolution n f u)
    (hu1_diff : DifferentiableAt ℝ u 1) (hψ : ContDiffOn ℝ 2 ψ (Icc 0 1)) :
    (∫ r in (0 : ℝ)..1,
        (2 * deriv (fun s ↦ ψ s * s ^ (n - 1)) r * primitiveF f (u r) +
          (2 * deriv ψ r * r ^ (n - 1) - deriv (fun s ↦ ψ s * s ^ (n - 1)) r) *
            u r * f (u r) -
          u r * deriv u r * eulerOperatorLaplace n ψ r * r ^ ((n : ℤ) - 3))) =
      ψ 1 * (deriv u 1) ^ 2 := by
  have hd1 : derivWithin u (Icc 0 1) 1 = deriv u 1 :=
    hu1_diff.derivWithin (uniqueDiffOn_Icc zero_lt_one 1 (right_mem_Icc.mpr zero_le_one))
  rw [← hd1]
  exact pohozhaev_laplace hn hf hu hψ

end Papers.arxiv_2601_08098

end
