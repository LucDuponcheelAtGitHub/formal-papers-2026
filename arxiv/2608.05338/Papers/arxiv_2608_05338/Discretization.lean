module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mashrab E. Akramov, Jambul R. Yusupov,
   Matthias Ehrhardt, Davron U. Matrasulov, "Transparent boundary conditions for the spatially
   discrete Schrödinger equation: Reflectionless quantum transport in 1D lattices",
   arXiv:2608.05338 (v1), https://arxiv.org/abs/2608.05338v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2608_05338.Defs

import PaperLib.Analysis.SpecialFunctions.Bessel

/-!
# Time Discretization and Crank–Nicolson Conservation

Formalization of Section 2.4 (`paper.tex:474-543`) and the Crank–Nicolson discretization
analysis of Section 3 (`paper.tex:556-568`) of `arXiv:2608.05338v1`:

- Origin limit $K_h(t) \to 1 / (2 h^2)$ as $t \to 0$ (both on $\mathcal{N}(0)$ and
  $\mathcal{N}_{\ne}(0)$), non-vanishing denominator of `\eqref{tbc_discrete}`, and exact
  equivalence between the trapezoidal discretization and the explicit boundary update.
- Formal counterexample (Erratum #4) showing that the extraneous $1 / h$ factor in
  `paper.tex:487, 505` is inconsistent with `\eqref{tbc_discrete}` (`paper.tex:535`) for the
  Section 3 discretization parameters.
- Local and interior norm balance for the Crank–Nicolson scheme, exact norm conservation under
  homogeneous Dirichlet boundary conditions on $[0, J]$, whole-lattice $\ell^2(\mathbb{Z})$
  norm unitarity, and unconditional invertibility (uniqueness) of the coupled Crank–Nicolson
  and right time-discretized TBC linear system.

## Main declarations

- `Papers.arxiv_2608_05338.tendsto_tbcKernel_nhdsNE_zero`,
  `Papers.arxiv_2608_05338.tendsto_tbcKernel_zero`,
  `Papers.arxiv_2608_05338.tendsto_cexp_mul_besselJ_div_zero`
- `Papers.arxiv_2608_05338.explicitDiscreteTBC_denom_ne_zero`,
  `Papers.arxiv_2608_05338.explicitDiscreteTBC_iff_trap`,
  `Papers.arxiv_2608_05338.not_trap_1_div_h_eq_explicitDiscreteTBC`,
  `Papers.arxiv_2608_05338.exists_explicitDiscreteTBC_ne_trap_1_div_h`
- `Papers.arxiv_2608_05338.norm_sq_sub_norm_sq_crankNicolson_at`,
  `Papers.arxiv_2608_05338.crankNicolson_interior_norm_balance`,
  `Papers.arxiv_2608_05338.crankNicolson_dirichlet_box_norm_eq`,
  `Papers.arxiv_2608_05338.crankNicolson_wholeLattice_norm_eq`,
  `Papers.arxiv_2608_05338.crankNicolson_tbc_step_unique`

## Source correspondence

- `paper.tex:542`: `tendsto_tbcKernel_zero`, `tendsto_tbcKernel_nhdsNE_zero`,
  `tendsto_cexp_mul_besselJ_div_zero`
- Eqs. (31) and `\eqref{tbc_discrete}` (`paper.tex:510-538`): `explicitDiscreteTBC_denom_ne_zero`,
  `explicitDiscreteTBC_iff_trap`
- `paper.tex:487, 505, 535`: `not_trap_1_div_h_eq_explicitDiscreteTBC`,
  `exists_explicitDiscreteTBC_ne_trap_1_div_h`
- `paper.tex:560-568`: `norm_sq_sub_norm_sq_crankNicolson_at`,
  `crankNicolson_interior_norm_balance`, `crankNicolson_dirichlet_box_norm_eq`,
  `crankNicolson_wholeLattice_norm_eq`, `crankNicolson_tbc_step_unique`

## Formalization Notes

- Erratum #4 (`paper.tex:487, 505`): the convolution definitions $\mathcal{I}(t)$ and
  $\mathcal{I}_n$ include an extraneous $1 / h$ factor inconsistent with Eq. (31)
  (`paper.tex:510-514`) and `\eqref{tbc_discrete}` (`paper.tex:535`); proved inconsistent at the
  Section 3 parameters by `not_trap_1_div_h_eq_explicitDiscreteTBC`.
-/

public section

namespace Papers.arxiv_2608_05338

open Filter Set
open scoped Topology ENNReal

/-! ### Kernel limit at $t = 0$ and trapezoidal discretization -/

/-- Punctured-neighborhood limit $\lim_{t \to 0, t \ne 0} K_h(t) = 1 / (2 h^2)$ for $h \ne 0$
(`paper.tex:542`). -/
theorem tendsto_tbcKernel_nhdsNE_zero {h : ℝ} (hh : h ≠ 0) :
    Tendsto (tbcKernel h) (𝓝[≠] 0) (𝓝 (1 / (2 * (h : ℂ) ^ 2))) := by
  have ha : 0 < (h ^ 2)⁻¹ := inv_pos.mpr (sq_pos_of_ne_zero hh)
  have hpos := Real.tendsto_besselJ_one_div_nhdsGT_zero ha
  have hneg : Tendsto (fun t : ℝ ↦ Real.besselJ 1 ((h ^ 2)⁻¹ * t) / t)
      (𝓝[<] 0) (𝓝 ((h ^ 2)⁻¹ / 2)) := by
    have hmap : Tendsto Neg.neg (𝓝[<] (0 : ℝ)) (𝓝[>] (0 : ℝ)) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · simpa using (continuous_neg.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
      · exact eventually_nhdsWithin_of_forall fun t ht ↦ neg_pos.mpr (mem_Iio.mp ht)
    refine (hpos.comp hmap).congr' (eventually_nhdsWithin_of_forall fun t ht ↦ ?_)
    have ht0 : t ≠ 0 := (mem_Iio.mp ht).ne
    have hpar := Real.besselJ_int_neg 1 ((h ^ 2)⁻¹ * t)
    simp only [Int.cast_one, zpow_one, neg_one_mul] at hpar
    dsimp only [Function.comp_apply]
    rw [show (h ^ 2)⁻¹ * (-t) = -((h ^ 2)⁻¹ * t) by ring, hpar]
    field_simp [ht0]
  have hne : Tendsto (fun t : ℝ ↦ Real.besselJ 1 ((h ^ 2)⁻¹ * t) / t)
      (𝓝[≠] 0) (𝓝 ((h ^ 2)⁻¹ / 2)) := by
    have hsplit : ({0}ᶜ : Set ℝ) = Iio 0 ∪ Ioi 0 := by
      ext t
      simp only [mem_compl_singleton_iff, mem_union, mem_Iio, mem_Ioi]
      exact ne_iff_lt_or_gt
    rw [hsplit, nhdsWithin_union]
    exact hneg.sup hpos
  have hbessel : Tendsto (Real.besselJOneDiv (h ^ 2)⁻¹) (𝓝[≠] 0) (𝓝 ((h ^ 2)⁻¹ / 2)) :=
    hne.congr' (eventually_nhdsWithin_of_forall fun t ht ↦
      (Real.besselJOneDiv_of_ne_zero (h ^ 2)⁻¹ (mem_compl_singleton_iff.mp ht)).symm)
  have hexp : Tendsto (fun t : ℝ ↦ Complex.exp (-Complex.I * ((t / h ^ 2 : ℝ) : ℂ)))
      (𝓝[≠] 0) (𝓝 1) := by
    have hc : Continuous fun t : ℝ ↦ Complex.exp (-Complex.I * ((t / h ^ 2 : ℝ) : ℂ)) :=
      Complex.continuous_exp.comp
        (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_id.div_const _)))
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  have hmul := hexp.mul (Complex.continuous_ofReal.continuousAt.tendsto.comp hbessel)
  have heq : (1 : ℂ) * ((((h ^ 2)⁻¹ / 2 : ℝ) : ℂ)) = 1 / (2 * (h : ℂ) ^ 2) := by
    push_cast
    ring
  rw [heq] at hmul
  refine hmul.congr' (eventually_nhdsWithin_of_forall fun t _ ↦ ?_)
  exact (tbcKernel_def h t).symm

/-- Limit of `tbcKernel h` at $t = 0$: $\lim_{t \to 0} K_h(t) = 1 / (2 h^2)$ for $h \ne 0$
(`paper.tex:542`). -/
theorem tendsto_tbcKernel_zero {h : ℝ} (hh : h ≠ 0) :
    Tendsto (tbcKernel h) (𝓝 0) (𝓝 (1 / (2 * (h : ℂ) ^ 2))) := by
  have hne := tendsto_tbcKernel_nhdsNE_zero hh
  have hpt : Tendsto (tbcKernel h) (𝓝[{0}] 0) (𝓝 (1 / (2 * (h : ℂ) ^ 2))) := by
    rw [nhdsWithin_singleton, tendsto_pure_left]
    intro s hs
    rw [tbcKernel_zero]
    have hcast : ((1 / (2 * h ^ 2) : ℝ) : ℂ) = 1 / (2 * (h : ℂ) ^ 2) := by push_cast; rfl
    rw [hcast]
    exact mem_of_mem_nhds hs
  have hcomb := hne.sup hpt
  rw [← nhdsWithin_union, compl_union_self, nhdsWithin_univ] at hcomb
  exact hcomb

/-- Explicit `paper.tex:542` limit $\lim_{t \to 0, t \ne 0} \mathrm{e}^{-\mathrm{i} t / h^2}
J_1(t / h^2) / t = 1 / (2 h^2)$ for $h \ne 0$. -/
theorem tendsto_cexp_mul_besselJ_div_zero {h : ℝ} (hh : h ≠ 0) :
    Tendsto (fun t : ℝ ↦
        Complex.exp (-Complex.I * (t : ℂ) / (h : ℂ) ^ 2) *
          ((Real.besselJ 1 (t / h ^ 2) / t : ℝ) : ℂ))
      (𝓝[≠] 0) (𝓝 (1 / (2 * (h : ℂ) ^ 2))) := by
  refine (tendsto_tbcKernel_nhdsNE_zero hh).congr'
    (eventually_nhdsWithin_of_forall fun t ht ↦ ?_)
  exact tbcKernel_of_ne_zero h (mem_compl_singleton_iff.mp ht)

/-- Non-vanishing of the denominator $2 - \mathrm{i} \frac{\Delta t}{4 h^2}$ in
`\eqref{tbc_discrete}` (`paper.tex:535`). -/
theorem explicitDiscreteTBC_denom_ne_zero (h dt : ℝ) :
    2 - Complex.I * ((dt / (4 * h ^ 2) : ℝ) : ℂ) ≠ 0 := by
  intro h0
  have hre := congrArg Complex.re h0
  rw [Complex.sub_re, Complex.I_mul_re, Complex.ofReal_im] at hre
  norm_num at hre

/-- Exact equivalence between the explicit boundary update `\eqref{tbc_discrete}`
(`paper.tex:535`) and the trapezoidal quadrature equation (`paper.tex:511`) for $h \ne 0$ and
$n \in \mathbb{N}$ (applied for $n \ge 1$ in `\eqref{tbc_discrete}`). -/
theorem explicitDiscreteTBC_iff_trap {h dt : ℝ} (hh : h ≠ 0) (ψ_prev : ℂ) (ψ_J : ℕ → ℂ)
    (n : ℕ) :
    ψ_J n = explicitDiscreteTBC h dt ψ_prev ψ_J n ↔
      2 * ψ_J n - ψ_prev = Complex.I * discreteConvTrap h dt ψ_J n := by
  have hd : 2 - Complex.I * ((dt / (4 * h ^ 2) : ℝ) : ℂ) ≠ 0 :=
    explicitDiscreteTBC_denom_ne_zero h dt
  have hc : (h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh
  have h_rearrange : ∀ a b : ℂ, a = (1 / (2 - Complex.I * ((dt / (4 * h ^ 2) : ℝ) : ℂ))) * b ↔
      (2 - Complex.I * ((dt / (4 * h ^ 2) : ℝ) : ℂ)) * a = b := fun a b ↦ by
    rw [one_div, eq_inv_mul_iff_mul_eq₀ hd]
  rw [explicitDiscreteTBC_def, discreteConvTrap_def, h_rearrange, tbcKernel_zero]
  have hconv : Complex.I * ((dt : ℂ) / 2 *
        (tbcKernel h ((n : ℝ) * dt) * ψ_J 0 + ((1 / (2 * h ^ 2) : ℝ) : ℂ) * ψ_J n) +
        (dt : ℂ) * ∑ p ∈ Finset.Ioo 0 n, tbcKernel h (((n - p : ℕ) : ℝ) * dt) * ψ_J p) =
      Complex.I * ((dt / 2 : ℝ) : ℂ) * tbcKernel h ((n : ℝ) * dt) * ψ_J 0 +
        Complex.I * ((dt / (4 * h ^ 2) : ℝ) : ℂ) * ψ_J n +
        Complex.I * (dt : ℂ) *
          ∑ p ∈ Finset.Ioo 0 n, tbcKernel h (((n - p : ℕ) : ℝ) * dt) * ψ_J p := by
    push_cast
    field_simp [hc]
    ring
  rw [hconv]
  constructor <;> intro heq <;> linear_combination heq

private lemma trap_1_div_h_ne_explicitDiscreteTBC_of_conv_ne_zero {h dt : ℝ}
    (hh0 : h ≠ 0) (hh1 : h ≠ 1) (ψ_prev : ℂ) (ψ_J : ℕ → ℂ) (n : ℕ)
    (hconv : discreteConvTrap h dt ψ_J n ≠ 0) :
    ¬ (ψ_J n = explicitDiscreteTBC h dt ψ_prev ψ_J n ∧
      2 * ψ_J n - ψ_prev = (Complex.I / (h : ℂ)) * discreteConvTrap h dt ψ_J n) := by
  rintro ⟨h1, h2⟩
  rw [explicitDiscreteTBC_iff_trap hh0 ψ_prev ψ_J n] at h1
  have hdiff : (Complex.I * (1 - 1 / (h : ℂ))) * discreteConvTrap h dt ψ_J n = 0 := by
    linear_combination h2 - h1
  have hc0 : (h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh0
  have hc1 : (h : ℂ) ≠ 1 := fun he ↦ hh1 (Complex.ofReal_injective he)
  have hcoef : Complex.I * (1 - 1 / (h : ℂ)) ≠ 0 := by
    refine mul_ne_zero Complex.I_ne_zero ?_
    intro hz
    have hz' := congrArg ((h : ℂ) * ·) hz
    simp only [mul_sub, mul_one, mul_div_cancel₀ _ hc0, mul_zero] at hz'
    exact hc1 (sub_eq_zero.mp hz')
  exact hconv ((mul_eq_zero.mp hdiff).resolve_left hcoef)

private lemma discreteConvTrap_sec3_unit_ne_zero :
    let h : ℝ := 0.025
    let dt : ℝ := 6.25e-6
    let ψ_J : ℕ → ℂ := fun _ ↦ 1
    discreteConvTrap h dt ψ_J 1 ≠ 0 := by
  intro h dt ψ_J
  have hdt0 : 0 < dt := by norm_num [dt]
  have hx : dt / h ^ 2 = (0.01 : ℝ) := by norm_num [h, dt]
  have hxpos : 0 < dt / h ^ 2 := by rw [hx]; norm_num
  have hxlt : dt / h ^ 2 < Real.pi / 2 := by
    rw [hx]
    linarith [Real.two_le_pi]
  have hbessel_nn : 0 ≤ Real.besselJ 1 (dt / h ^ 2) := by
    rw [Real.besselJ_eq_poisson_integral (by norm_num : (-1 / 2 : ℝ) < 1) hxpos]
    refine mul_nonneg (div_nonneg (Real.rpow_nonneg (half_pos hxpos).le 1)
      (mul_nonneg (Real.sqrt_nonneg _) (Real.Gamma_pos_of_pos (by norm_num)).le)) ?_
    refine intervalIntegral.integral_nonneg (by norm_num) fun u hu ↦ ?_
    refine mul_nonneg (Real.rpow_nonneg (by nlinarith [hu.1, hu.2]) _) ?_
    refine Real.cos_nonneg_of_mem_Icc ⟨?_, ?_⟩
    · nlinarith [hu.1, hu.2, hxpos, hxlt]
    · nlinarith [hu.1, hu.2, hxpos, hxlt]
  have hker_re_nn : 0 ≤ (tbcKernel h dt).re := by
    rw [tbcKernel_def, show -Complex.I * ((dt / h ^ 2 : ℝ) : ℂ) =
      ((-(dt / h ^ 2) : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.mul_re, Complex.exp_ofReal_mul_I_re, Complex.ofReal_im, Complex.ofReal_re,
      mul_zero, sub_zero, Real.cos_neg, Real.besselJOneDiv_of_ne_zero _ hdt0.ne',
      inv_mul_eq_div]
    have hcos : 0 ≤ Real.cos (dt / h ^ 2) :=
      Real.cos_nonneg_of_mem_Icc ⟨by linarith, hxlt.le⟩
    exact mul_nonneg hcos (div_nonneg hbessel_nn hdt0.le)
  have hker0_re : (tbcKernel h 0).re = 1 / (2 * h ^ 2) := by
    rw [tbcKernel_zero, Complex.ofReal_re]
  have hIoo : Finset.Ioo 0 1 = ∅ := by
    ext p; simp; omega
  have hre : (discreteConvTrap h dt ψ_J 1).re =
      (dt / 2) * ((tbcKernel h dt).re + (tbcKernel h 0).re) := by
    rw [discreteConvTrap_def, hIoo, Finset.sum_empty, mul_zero, add_zero]
    simp only [Nat.cast_one, one_mul, ψ_J, mul_one]
    rw [show (dt : ℂ) / 2 = ((dt / 2 : ℝ) : ℂ) by push_cast; rfl, Complex.re_ofReal_mul,
      Complex.add_re]
  have hre_pos : 0 < (discreteConvTrap h dt ψ_J 1).re := by
    rw [hre, hker0_re]
    exact mul_pos (half_pos hdt0) (add_pos_of_nonneg_of_pos hker_re_nn (by norm_num [h]))
  intro hz
  rw [hz, Complex.zero_re] at hre_pos
  exact lt_irrefl 0 hre_pos

/-- **Erratum #4 disproof (`paper.tex:487, 505, 535`)**: the extraneous $1 / h$ factor in the
discretized convolution $\mathcal{I}_n$ (`paper.tex:505`) is inconsistent with the explicit
boundary update `\eqref{tbc_discrete}` (`paper.tex:535`) at the Section 3 parameters
$h = 0.025$, $\Delta t = 6.25 \times 10^{-6}$, $n = 1$, $\Psi_{0, J} = \Psi_{1, J} = 1$. -/
theorem not_trap_1_div_h_eq_explicitDiscreteTBC :
    let h : ℝ := 0.025
    let dt : ℝ := 6.25e-6
    let ψ_J : ℕ → ℂ := fun _ ↦ 1
    ∀ ψ_prev : ℂ,
      ¬ (ψ_J 1 = explicitDiscreteTBC h dt ψ_prev ψ_J 1 ∧
        2 * ψ_J 1 - ψ_prev = (Complex.I / (h : ℂ)) * discreteConvTrap h dt ψ_J 1) := by
  intro h dt ψ_J ψ_prev
  exact trap_1_div_h_ne_explicitDiscreteTBC_of_conv_ne_zero
    (by norm_num [h]) (by norm_num [h]) ψ_prev ψ_J 1 discreteConvTrap_sec3_unit_ne_zero

/-- Non-vacuity companion to `not_trap_1_div_h_eq_explicitDiscreteTBC`: at the Section 3
parameters there exists $\Psi_{1, J-1}$ satisfying `\eqref{tbc_discrete}` (`paper.tex:535`),
while failing the extraneous $1 / h$ formula (`paper.tex:505`). -/
theorem exists_explicitDiscreteTBC_ne_trap_1_div_h :
    let h : ℝ := 0.025
    let dt : ℝ := 6.25e-6
    let ψ_J : ℕ → ℂ := fun _ ↦ 1
    ∃ ψ_prev : ℂ,
      ψ_J 1 = explicitDiscreteTBC h dt ψ_prev ψ_J 1 ∧
      2 * ψ_J 1 - ψ_prev ≠ (Complex.I / (h : ℂ)) * discreteConvTrap h dt ψ_J 1 := by
  intro h dt ψ_J
  let ψ_prev : ℂ := 2 * ψ_J 1 - Complex.I * discreteConvTrap h dt ψ_J 1
  have h1 : ψ_J 1 = explicitDiscreteTBC h dt ψ_prev ψ_J 1 := by
    rw [explicitDiscreteTBC_iff_trap (by norm_num [h]) ψ_prev ψ_J 1]
    dsimp [ψ_prev]
    ring
  refine ⟨ψ_prev, h1, ?_⟩
  intro h2
  exact not_trap_1_div_h_eq_explicitDiscreteTBC ψ_prev ⟨h1, h2⟩

/-! ### Crank–Nicolson discrete norm balance and unitarity -/

private lemma norm_sq_sub_norm_sq_eq_two_re (z w : ℂ) :
    ‖z‖ ^ 2 - ‖w‖ ^ 2 = 2 * (starRingEnd ℂ ((z + w) / 2) * (z - w)).re := by
  rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply,
    show (z + w) / 2 = ((2⁻¹ : ℝ) : ℂ) * (z + w) by push_cast; ring,
    map_mul, Complex.conj_ofReal, Complex.mul_re]
  simp [Complex.conj_re, Complex.conj_im]
  ring

private lemma im_conj_mul_self (z : ℂ) : (starRingEnd ℂ z * z).im = 0 := by
  simp [Complex.mul_im]
  ring

private lemma im_two_mul (z : ℂ) : (2 * z).im = 2 * z.im := by simp

private lemma im_conj_mul_swap (a b : ℂ) :
    (starRingEnd ℂ a * b).im = -(starRingEnd ℂ b * a).im := by
  simp [Complex.mul_im]
  ring

private lemma tendsto_atTop_cofinite_of_injective {f : ℕ → ℤ} (hf : Function.Injective f) :
    Tendsto f atTop cofinite := by
  rw [Filter.tendsto_def]
  intro s hs
  rw [Filter.mem_cofinite] at hs
  obtain ⟨N, hN⟩ := (hs.preimage hf.injOn).bddAbove
  rw [Filter.mem_atTop_sets]
  refine ⟨N + 1, fun n hn ↦ ?_⟩
  by_contra hns
  have hle : n ≤ N := hN hns
  omega

private lemma tendsto_add_one_cofinite : Tendsto (fun k : ℤ ↦ k + 1) cofinite cofinite := by
  rw [Filter.tendsto_def]
  intro s hs
  rw [Filter.mem_cofinite] at hs ⊢
  exact hs.preimage (add_left_injective 1).injOn

private lemma sum_Icc_neg_sub (f : ℤ → ℝ) (N : ℕ) :
    ∑ j ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), (f (j - 1) - f j) = f (-(N : ℤ) - 1) - f (N : ℤ) := by
  induction N with
  | zero => simp
  | succ N ih =>
    have hsplit : Finset.Icc (-((N + 1 : ℕ) : ℤ)) ((N + 1 : ℕ) : ℤ) =
        insert ((N + 1 : ℕ) : ℤ)
          (insert (-((N + 1 : ℕ) : ℤ)) (Finset.Icc (-(N : ℤ)) (N : ℤ))) := by
      ext j
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    rw [hsplit, Finset.sum_insert, Finset.sum_insert, ih]
    · push_cast
      ring
    · simp only [Finset.mem_Icc]
      omega
    · simp only [Finset.mem_insert, Finset.mem_Icc]
      omega

private lemma sum_Ico_one_sub {J : ℕ} (hJ : 0 < J) (f : ℤ → ℝ) :
    ∑ j ∈ Finset.Ico 1 J, (f ((j : ℤ) - 1) - f (j : ℤ)) =
      f 0 - f ((J : ℤ) - 1) := by
  have h1J : 1 ≤ J := hJ
  have hshift : ∑ j ∈ Finset.Ico 1 J, (f ((j : ℤ) - 1) - f (j : ℤ)) =
      ∑ k ∈ Finset.range (J - 1), (f (k : ℤ) - f ((k + 1 : ℕ) : ℤ)) := by
    rw [Finset.sum_Ico_eq_sum_range]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    push_cast
    ring_nf
  rw [hshift, Finset.sum_range_sub' (fun k : ℕ ↦ f (k : ℤ)) (J - 1), Nat.cast_zero,
    Nat.cast_sub h1J, Nat.cast_one]

/-- Single-site Crank–Nicolson discrete norm balance (`paper.tex:561-563`) for $h \ne 0$ and
$\Delta t \ne 0$. -/
theorem norm_sq_sub_norm_sq_crankNicolson_at {h dt : ℝ} (hh : h ≠ 0) (hdt : dt ≠ 0)
    {u uNext : ℤ → ℂ} {j : ℤ} (hCN : IsCrankNicolsonStep h dt u uNext j) :
    let uMid : ℤ → ℂ := fun k ↦ (uNext k + u k) / 2
    ‖uNext j‖ ^ 2 - ‖u j‖ ^ 2 =
      (dt / h ^ 2) *
        ((starRingEnd ℂ (uMid (j - 1)) * uMid j).im -
          (starRingEnd ℂ (uMid j) * uMid (j + 1)).im) := by
  intro uMid
  have hdtc : (dt : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hdt
  have hc : (h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh
  rw [isCrankNicolsonStep_iff] at hCN
  have hdiff : uNext j - u j =
      ((dt / (2 * h ^ 2) : ℝ) : ℂ) * Complex.I *
        (uMid (j - 1) - 2 * uMid j + uMid (j + 1)) := by
    have hstep := (div_eq_iff hdtc).mp hCN
    rw [hstep]
    dsimp only [uMid]
    push_cast
    field_simp [hc]
    ring
  rw [norm_sq_sub_norm_sq_eq_two_re]
  change 2 * (starRingEnd ℂ (uMid j) * (uNext j - u j)).re = _
  rw [hdiff, show starRingEnd ℂ (uMid j) *
        (((dt / (2 * h ^ 2) : ℝ) : ℂ) * Complex.I *
          (uMid (j - 1) - 2 * uMid j + uMid (j + 1))) =
      ((dt / (2 * h ^ 2) : ℝ) : ℂ) * (Complex.I *
        (starRingEnd ℂ (uMid j) * uMid (j - 1) -
          2 * (starRingEnd ℂ (uMid j) * uMid j) +
          starRingEnd ℂ (uMid j) * uMid (j + 1))) by ring,
    Complex.re_ofReal_mul, Complex.I_mul_re, Complex.add_im, Complex.sub_im,
    im_two_mul, im_conj_mul_self, im_conj_mul_swap (uMid j) (uMid (j - 1))]
  ring

/-- Interior Crank–Nicolson discrete norm balance (`paper.tex:561-563, 590`) on $1 \le j < J$:
boundary fluxes enter solely at $(0, 1)$ and $(J - 1, J)$. -/
theorem crankNicolson_interior_norm_balance {J : ℕ} (hJ : 0 < J) {h dt : ℝ} (hh : 0 < h)
    (hdt : dt ≠ 0) {u uNext : ℤ → ℂ}
    (hCN : ∀ j ∈ Finset.Ico 1 J, IsCrankNicolsonStep h dt u uNext (j : ℤ)) :
    let uMid : ℤ → ℂ := fun k ↦ (uNext k + u k) / 2
    (h * ∑ j ∈ Finset.Ico 1 J, ‖uNext (j : ℤ)‖ ^ 2) -
        (h * ∑ j ∈ Finset.Ico 1 J, ‖u (j : ℤ)‖ ^ 2) =
      (dt / h) *
        ((starRingEnd ℂ (uMid 0) * uMid 1).im -
          (starRingEnd ℂ (uMid ((J : ℤ) - 1)) * uMid (J : ℤ)).im) := by
  intro uMid
  let F : ℤ → ℝ := fun k ↦ (starRingEnd ℂ (uMid k) * uMid (k + 1)).im
  have hsum_diff : ∑ j ∈ Finset.Ico 1 J, (‖uNext (j : ℤ)‖ ^ 2 - ‖u (j : ℤ)‖ ^ 2) =
      (dt / h ^ 2) * (F 0 - F ((J : ℤ) - 1)) := by
    calc ∑ j ∈ Finset.Ico 1 J, (‖uNext (j : ℤ)‖ ^ 2 - ‖u (j : ℤ)‖ ^ 2)
        = ∑ j ∈ Finset.Ico 1 J, (dt / h ^ 2) * (F ((j : ℤ) - 1) - F (j : ℤ)) := by
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          have hloc := norm_sq_sub_norm_sq_crankNicolson_at hh.ne' hdt (hCN j hj)
          simpa only [F, uMid, sub_add_cancel] using hloc
      _ = (dt / h ^ 2) * ∑ j ∈ Finset.Ico 1 J, (F ((j : ℤ) - 1) - F (j : ℤ)) := by
          rw [← Finset.mul_sum]
      _ = (dt / h ^ 2) * (F 0 - F ((J : ℤ) - 1)) := by
          rw [sum_Ico_one_sub hJ F]
  rw [← mul_sub, ← Finset.sum_sub_distrib, hsum_diff]
  have hscale : h * (dt / h ^ 2) = dt / h := by field_simp [hh.ne']
  rw [← mul_assoc, hscale]
  dsimp only [F]
  norm_num [sub_add_cancel]

/-- Exact conservation of the finite-box discrete norm `discreteNorm h J` (`paper.tex:568, 590`)
for a Crank–Nicolson step with homogeneous Dirichlet boundary conditions at $j = 0$ and
$j = J$. -/
theorem crankNicolson_dirichlet_box_norm_eq {J : ℕ} (hJ : 0 < J) {h dt : ℝ} (hh : 0 < h)
    (hdt : dt ≠ 0) {u uNext : ℤ → ℂ}
    (hCN : ∀ j ∈ Finset.Ico 1 J, IsCrankNicolsonStep h dt u uNext (j : ℤ))
    (hu0 : u 0 = 0) (huNext0 : uNext 0 = 0)
    (huJ : u (J : ℤ) = 0) (huNextJ : uNext (J : ℤ) = 0) :
    discreteNorm h J uNext = discreteNorm h J u := by
  have hbal := crankNicolson_interior_norm_balance hJ hh hdt hCN
  have h0 : (uNext 0 + u 0) / 2 = 0 := by simp [hu0, huNext0]
  have hJ0 : (uNext (J : ℤ) + u (J : ℤ)) / 2 = 0 := by simp [huJ, huNextJ]
  simp only [h0, hJ0, map_zero, zero_mul, mul_zero, Complex.zero_im, sub_self] at hbal
  have hint : h * ∑ j ∈ Finset.Ico 1 J, ‖uNext (j : ℤ)‖ ^ 2 =
      h * ∑ j ∈ Finset.Ico 1 J, ‖u (j : ℤ)‖ ^ 2 := sub_eq_zero.mp hbal
  have hsplit : ∀ v : ℤ → ℂ, v 0 = 0 → v (J : ℤ) = 0 →
      ∑ j ∈ Finset.range (J + 1), ‖v (j : ℤ)‖ ^ 2 =
        ∑ j ∈ Finset.Ico 1 J, ‖v (j : ℤ)‖ ^ 2 := fun v hv0 hvJ ↦ by
    rw [Finset.sum_range_succ, hvJ, norm_zero, sq, mul_zero, add_zero,
      ← Nat.Ico_zero_eq_range, Finset.sum_eq_sum_Ico_succ_bot hJ, Nat.cast_zero, hv0,
      norm_zero, sq, mul_zero, zero_add]
  rw [discreteNorm_def, discreteNorm_def, hsplit uNext huNext0 huNextJ, hsplit u hu0 huJ, hint]

private lemma summable_norm_sq_of_memℓp {ι : Type*} {f : ι → ℂ} (hf : Memℓp f 2) :
    Summable (fun j : ι ↦ ‖f j‖ ^ 2) := by
  have h := (memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)).mp hf
  simpa using h

private lemma tendsto_norm_cofinite_zero_of_memℓp {ι : Type*} {f : ι → ℂ} (hf : Memℓp f 2) :
    Tendsto (fun j : ι ↦ ‖f j‖) cofinite (𝓝 0) := by
  have hsq : Tendsto (fun j : ι ↦ ‖f j‖ ^ 2) cofinite (𝓝 0) :=
    (summable_norm_sq_of_memℓp hf).tendsto_cofinite_zero
  have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq
  rw [Real.sqrt_zero] at hsqrt
  refine hsqrt.congr (fun j ↦ ?_)
  exact Real.sqrt_sq (norm_nonneg _)

private lemma tendsto_symm_Icc_sum_of_summable {f : ℤ → ℝ} (hf : Summable f) :
    Tendsto (fun N : ℕ ↦ ∑ j ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), f j) atTop (𝓝 (∑' j : ℤ, f j)) := by
  have hIcc : Tendsto (fun N : ℕ ↦ Finset.Icc (-(N : ℤ)) (N : ℤ)) atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro s
    refine ⟨s.sup Int.natAbs, fun N hN j hj ↦ ?_⟩
    rw [Finset.mem_Icc]
    have hle : j.natAbs ≤ N := (Finset.le_sup (f := Int.natAbs) hj).trans hN
    omega
  exact hf.hasSum.comp hIcc

/-- Whole-lattice $\ell^2(\mathbb{Z})$ unitarity of a Crank–Nicolson step
(`paper.tex:561-563, 592`): `wholeLatticeNorm h uNext = wholeLatticeNorm h u`. -/
theorem crankNicolson_wholeLattice_norm_eq {h dt : ℝ} (hh : 0 < h) (hdt : dt ≠ 0)
    {u uNext : ℤ → ℂ} (hu : Memℓp u 2) (huNext : Memℓp uNext 2)
    (hCN : ∀ j : ℤ, IsCrankNicolsonStep h dt u uNext j) :
    wholeLatticeNorm h uNext = wholeLatticeNorm h u := by
  let uMid : ℤ → ℂ := fun k ↦ (uNext k + u k) / 2
  let F : ℤ → ℝ := fun k ↦ (starRingEnd ℂ (uMid k) * uMid (k + 1)).im
  have hpart : ∀ N : ℕ,
      (∑ j ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), ‖uNext j‖ ^ 2) -
          (∑ j ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), ‖u j‖ ^ 2) =
        (dt / h ^ 2) * (F (-(N : ℤ) - 1) - F (N : ℤ)) := fun N ↦ by
    rw [← Finset.sum_sub_distrib]
    calc ∑ j ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), (‖uNext j‖ ^ 2 - ‖u j‖ ^ 2)
        = ∑ j ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), (dt / h ^ 2) * (F (j - 1) - F j) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          simpa only [F, uMid, sub_add_cancel] using
            norm_sq_sub_norm_sq_crankNicolson_at hh.ne' hdt (hCN j)
      _ = (dt / h ^ 2) * ∑ j ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), (F (j - 1) - F j) := by
          rw [← Finset.mul_sum]
      _ = (dt / h ^ 2) * (F (-(N : ℤ) - 1) - F (N : ℤ)) := by
          rw [sum_Icc_neg_sub F N]
  have hu_lim : Tendsto (fun j : ℤ ↦ ‖u j‖) cofinite (𝓝 0) :=
    tendsto_norm_cofinite_zero_of_memℓp hu
  have huNext_lim : Tendsto (fun j : ℤ ↦ ‖uNext j‖) cofinite (𝓝 0) :=
    tendsto_norm_cofinite_zero_of_memℓp huNext
  have huMid_lim : Tendsto (fun k : ℤ ↦ ‖uMid k‖) cofinite (𝓝 0) := by
    refine squeeze_zero (g := fun k : ℤ ↦ (‖uNext k‖ + ‖u k‖) / 2)
      (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) ?_
    · calc ‖uMid k‖ = ‖uNext k + u k‖ / 2 := by simp [uMid]
        _ ≤ (‖uNext k‖ + ‖u k‖) / 2 := by gcongr; exact norm_add_le _ _
    · simpa using (huNext_lim.add hu_lim).div_const 2
  have hF_lim : Tendsto F cofinite (𝓝 0) := by
    refine squeeze_zero_norm (a := fun k : ℤ ↦ ‖uMid k‖ * ‖uMid (k + 1)‖) (fun k ↦ ?_) ?_
    · rw [Real.norm_eq_abs]
      calc |F k| ≤ ‖starRingEnd ℂ (uMid k) * uMid (k + 1)‖ := Complex.abs_im_le_norm _
        _ = ‖uMid k‖ * ‖uMid (k + 1)‖ := by rw [norm_mul, Complex.norm_conj]
    · simpa using huMid_lim.mul (huMid_lim.comp tendsto_add_one_cofinite)
  have hL : Tendsto (fun N : ℕ ↦ -(N : ℤ) - 1) atTop cofinite :=
    tendsto_atTop_cofinite_of_injective fun _ _ e ↦ by omega
  have hR : Tendsto (fun N : ℕ ↦ (N : ℤ)) atTop cofinite :=
    tendsto_atTop_cofinite_of_injective Int.ofNat_injective
  have hrhs_lim : Tendsto (fun N : ℕ ↦ (dt / h ^ 2) * (F (-(N : ℤ) - 1) - F (N : ℤ)))
      atTop (𝓝 0) := by
    simpa only [Function.comp_apply, sub_zero, mul_zero] using
      ((hF_lim.comp hL).sub (hF_lim.comp hR)).const_mul (dt / h ^ 2)
  have hlhs_lim : Tendsto (fun N : ℕ ↦
        (∑ j ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), ‖uNext j‖ ^ 2) -
          (∑ j ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), ‖u j‖ ^ 2))
      atTop (𝓝 ((∑' j : ℤ, ‖uNext j‖ ^ 2) - (∑' j : ℤ, ‖u j‖ ^ 2))) :=
    (tendsto_symm_Icc_sum_of_summable (summable_norm_sq_of_memℓp huNext)).sub
      (tendsto_symm_Icc_sum_of_summable (summable_norm_sq_of_memℓp hu))
  have heq : (∑' j : ℤ, ‖uNext j‖ ^ 2) - (∑' j : ℤ, ‖u j‖ ^ 2) = 0 :=
    tendsto_nhds_unique (hlhs_lim.congr fun N ↦ hpart N) hrhs_lim
  rw [wholeLatticeNorm_def, wholeLatticeNorm_def, sub_eq_zero.mp heq]

/-- Unconditional uniqueness (invertibility) of one step of the coupled interior Crank–Nicolson
and right time-discretized TBC linear system (`paper.tex:561-568`) with homogeneous Dirichlet
data at $j = 0$, zero previous state on $0 \le j \le J$, and zero boundary history. -/
theorem crankNicolson_tbc_step_unique {J : ℕ} (hJ : 0 < J) {h dt : ℝ} (hh : 0 < h) (hdt : 0 < dt)
    {u uNext : ℤ → ℂ} (hu : ∀ j ≤ J, u (j : ℤ) = 0) (huNext0 : uNext 0 = 0)
    (hCN : ∀ j ∈ Finset.Ico 1 J, IsCrankNicolsonStep h dt u uNext (j : ℤ))
    (hTBC : uNext (J : ℤ) = explicitDiscreteTBC h dt (uNext ((J : ℤ) - 1)) (fun _ ↦ 0) 1) :
    ∀ j ≤ J, uNext (j : ℤ) = 0 := by
  let uMid : ℤ → ℂ := fun k ↦ (uNext k + u k) / 2
  have hbal := crankNicolson_interior_norm_balance hJ hh hdt.ne' hCN
  have hu_int : ∑ j ∈ Finset.Ico 1 J, ‖u (j : ℤ)‖ ^ 2 = 0 :=
    Finset.sum_eq_zero fun j hj ↦ by
      rw [hu j (Finset.mem_Ico.mp hj).2.le, norm_zero, sq, mul_zero]
  have huJm1 : u ((J : ℤ) - 1) = 0 := by
    have h1 := hu (J - 1) (Nat.sub_le J 1)
    rwa [Nat.cast_sub hJ, Nat.cast_one] at h1
  have huMid0 : uMid 0 = 0 := by
    have hu0 : u 0 = 0 := by simpa using hu 0 (Nat.zero_le J)
    simp [uMid, huNext0, hu0]
  have huMidJm1 : uMid ((J : ℤ) - 1) = uNext ((J : ℤ) - 1) / 2 := by simp [uMid, huJm1]
  have huMidJ : uMid (J : ℤ) = uNext (J : ℤ) / 2 := by simp [uMid, hu J le_rfl]
  have hTBC_mul : uNext ((J : ℤ) - 1) =
      (2 - Complex.I * ((dt / (4 * h ^ 2) : ℝ) : ℂ)) * uNext (J : ℤ) := by
    rw [explicitDiscreteTBC_def, one_div] at hTBC
    simp only [mul_zero, add_zero, Finset.sum_const_zero] at hTBC
    exact ((eq_inv_mul_iff_mul_eq₀ (explicitDiscreteTBC_denom_ne_zero h dt)).mp hTBC).symm
  have him_J : (starRingEnd ℂ (uMid ((J : ℤ) - 1)) * uMid (J : ℤ)).im =
      (dt / (16 * h ^ 2)) * ‖uNext (J : ℤ)‖ ^ 2 := by
    rw [huMidJm1, huMidJ, hTBC_mul]
    have hmul : starRingEnd ℂ ((2 - Complex.I * ((dt / (4 * h ^ 2) : ℝ) : ℂ)) *
          uNext (J : ℤ) / 2) * (uNext (J : ℤ) / 2) =
        (((1 / 2 : ℝ) : ℂ) + Complex.I * ((dt / (16 * h ^ 2) : ℝ) : ℂ)) *
          (starRingEnd ℂ (uNext (J : ℤ)) * uNext (J : ℤ)) := by
      rw [map_div₀, map_mul, map_sub, map_mul, map_ofNat, Complex.conj_I, Complex.conj_ofReal]
      push_cast; ring
    have hcz : starRingEnd ℂ (uNext (J : ℤ)) * uNext (J : ℤ) =
        ((‖uNext (J : ℤ)‖ ^ 2 : ℝ) : ℂ) := by
      apply Complex.ext <;>
        simp only [Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
          Complex.ofReal_re, Complex.ofReal_im, Complex.sq_norm, Complex.normSq_apply] <;> ring
    simp only [hmul, hcz, Complex.mul_im, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im]
    ring
  have henergy : h * ∑ j ∈ Finset.Ico 1 J, ‖uNext (j : ℤ)‖ ^ 2 +
      (dt ^ 2 / (16 * h ^ 3)) * ‖uNext (J : ℤ)‖ ^ 2 = 0 := by
    change (h * ∑ j ∈ Finset.Ico 1 J, ‖uNext (j : ℤ)‖ ^ 2) -
        (h * ∑ j ∈ Finset.Ico 1 J, ‖u (j : ℤ)‖ ^ 2) =
      (dt / h) * ((starRingEnd ℂ (uMid 0) * uMid 1).im -
        (starRingEnd ℂ (uMid ((J : ℤ) - 1)) * uMid (J : ℤ)).im) at hbal
    rw [hu_int, mul_zero, sub_zero, huMid0, map_zero, zero_mul, Complex.zero_im, zero_sub,
      him_J] at hbal
    have heq : h * ∑ j ∈ Finset.Ico 1 J, ‖uNext (j : ℤ)‖ ^ 2 =
        -(dt ^ 2 / (16 * h ^ 3)) * ‖uNext (J : ℤ)‖ ^ 2 := by rw [hbal]; field_simp [hh.ne']
    linarith
  have hnn1 : 0 ≤ h * ∑ j ∈ Finset.Ico 1 J, ‖uNext (j : ℤ)‖ ^ 2 :=
    mul_nonneg hh.le (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hnn2 : 0 ≤ (dt ^ 2 / (16 * h ^ 3)) * ‖uNext (J : ℤ)‖ ^ 2 := by positivity
  have hz1 : h * ∑ j ∈ Finset.Ico 1 J, ‖uNext (j : ℤ)‖ ^ 2 = 0 := by linarith
  have hz2 : (dt ^ 2 / (16 * h ^ 3)) * ‖uNext (J : ℤ)‖ ^ 2 = 0 := by linarith
  have hJ_sq : ‖uNext (J : ℤ)‖ ^ 2 = 0 := (mul_eq_zero.mp hz2).resolve_left (by positivity)
  have hsum_zero : ∑ j ∈ Finset.Ico 1 J, ‖uNext (j : ℤ)‖ ^ 2 = 0 :=
    (mul_eq_zero.mp hz1).resolve_left hh.ne'
  intro j hj
  rcases eq_or_lt_of_le (Nat.zero_le j) with rfl | hj0
  · simpa using huNext0
  · rcases eq_or_lt_of_le hj with rfl | hjJ
    · exact norm_eq_zero.mp (sq_eq_zero_iff.mp hJ_sq)
    · exact norm_eq_zero.mp (sq_eq_zero_iff.mp
        ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp
          hsum_zero j (Finset.mem_Ico.mpr ⟨hj0, hjJ⟩)))

end Papers.arxiv_2608_05338

end
