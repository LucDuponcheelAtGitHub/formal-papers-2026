module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oleg Alekseev, "Spectral Structure of the
   Mixed Hessian of the Dispersionless Toda $τ$-Function", arXiv:2603.23424 (v2),
   https://arxiv.org/abs/2603.23424. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_23424.RaneyAsymptotics
public import Mathlib.Analysis.Asymptotics.Defs

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.Analytic.Inverse
import TauCeti.RingTheory.PowerSeries.OpenDisc.Eval

/-!
# Critical Point, Isolated Dominant Singularity, and Square-Root Expansion of `U`

This module formalizes Lemma `\ref{lem:U-critical}` from Section `\ref{sec:inversion}` of
Oleg Alekseev, *Spectral Structure of the Mixed Hessian of the Dispersionless Toda $\tau$-Function*
(`arXiv:2603.23424v2`):

* Critical summability $\sum_{n=0}^{\infty} R_{s,1}(n)\zeta_c^n = M = \frac{s}{s-1}$ and strict
  subcritical bound $U(r) < M$ on $[0, \zeta_c)$.
* Exact radius of convergence $\zeta_c$ of $U(t) = \sum_{n=0}^\infty R_{s,1}(n) t^n$, and
  equivalently $(\zeta_c / \zeta)^{1/s}$ in the scale-free variable $x$ for fixed $\zeta > 0$.
* Non-analyticity at $t = \zeta_c$ (`not_analyticAt_UFunc_zetaC`) and analytic continuation across
  every other boundary point $|t_0| = \zeta_c$, $t_0 \neq \zeta_c$
  (`exists_analyticAt_extension_of_norm_eq_zetaC`).
* Local square-root branch expansion
  $U(t) = \frac{s}{s-1} - \kappa \sqrt{1 - t/\zeta_c} + O(1 - t/\zeta_c)$
  on both the open disc (`UFunc_sqrt_expansion_complex`) and real subcritical interval
  (`UFunc_sqrt_expansion_real`).

## Source correspondence

* Section `\ref{sec:inversion}` (`sections/inversion.tex`): `\label{lem:U-critical}`.

## Formalization notes

None.
-/

@[expose] public section

open Asymptotics Filter Topology
open scoped PowerSeries ENNReal Real

namespace Papers.arxiv_2603_23424

section CriticalPoint

/-! ### Critical sum and exact radius of convergence -/

/-- Summability of the critical power series $\sum_{n=0}^{\infty} R_{s,1}(n) \zeta_c^n$
for `2 ≤ s`. -/
theorem summable_raneyCoeff_mul_zetaC_pow {s : ℕ} (hs : 2 ≤ s) :
    Summable fun n : ℕ ↦ (raneyCoeff s 1 n : ℝ) * zetaC s ^ n := by
  obtain ⟨C, -, -, hbd⟩ := raneyCoeff_uniform_bound hs
  have hsum : Summable fun n : ℕ ↦
      (C * (1 : ℝ) * MVal s ^ 1 * 1) * ((1 + n : ℕ) : ℝ) ^ (-(3 : ℝ) / 2) := by
    refine Summable.mul_left _ ?_
    have h32 : Summable fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) ^ (3 / 2 : ℝ)) :=
      Real.summable_one_div_nat_rpow.mpr (by norm_num)
    have hshift : Summable fun n : ℕ ↦ (1 : ℝ) / (((1 + n : ℕ) : ℝ) ^ (3 / 2 : ℝ)) := by
      refine ((summable_nat_add_iff 1).mpr h32).congr fun n ↦ ?_
      rw [Nat.cast_add, Nat.cast_add, Nat.cast_one, add_comm (n : ℝ) 1]
    refine hshift.congr fun n ↦ ?_
    rw [one_div, ← Real.rpow_neg (by positivity)]
    ring_nf
  refine Summable.of_nonneg_of_le (fun n ↦ ?_) (fun n ↦ ?_) hsum
  · exact mul_nonneg (by exact_mod_cast raneyCoeff_natCast_nonneg s 1 n)
      (pow_nonneg (zetaC_pos hs).le n)
  · have hle : (raneyCoeff s 1 n : ℝ) ≤
        C * (1 : ℝ) * MVal s ^ 1 * (zetaC s)⁻¹ ^ n * ((1 + n : ℕ) : ℝ) ^ (-(3 : ℝ) / 2) := by
      simpa using hbd 1 n le_rfl
    have hz : (zetaC s)⁻¹ ^ n * zetaC s ^ n = 1 := by
      rw [← mul_pow, inv_mul_cancel₀ (zetaC_ne_zero hs), one_pow]
    calc
      (raneyCoeff s 1 n : ℝ) * zetaC s ^ n
        ≤ (C * (1 : ℝ) * MVal s ^ 1 * (zetaC s)⁻¹ ^ n * ((1 + n : ℕ) : ℝ) ^ (-(3 : ℝ) / 2)) *
            zetaC s ^ n := mul_le_mul_of_nonneg_right hle (pow_nonneg (zetaC_pos hs).le n)
      _ = (C * (1 : ℝ) * MVal s ^ 1 * 1) * ((1 + n : ℕ) : ℝ) ^ (-(3 : ℝ) / 2) := by
            calc
              _ = C * 1 * MVal s ^ 1 * ((zetaC s)⁻¹ ^ n * zetaC s ^ n) *
                    ((1 + n : ℕ) : ℝ) ^ (-(3 : ℝ) / 2) := by ring
              _ = _ := by rw [hz, mul_one]

/-- On `[0, zetaC s)`, `(USeriesR s).evalAt r < MVal s`. -/
theorem USeriesR_evalAt_lt_MVal {s : ℕ} (hs : 2 ≤ s) {r : ℝ} (hr0 : 0 ≤ r) (hr : r < zetaC s) :
    (USeriesR s).evalAt r < MVal s := by
  let g : ℝ → ℝ := fun u ↦ (USeriesR s).evalAt u
  have hcont : ContinuousOn g (Set.Ico 0 (zetaC s)) := by
    intro u hu
    have hu_norm : ‖u‖ < zetaC s := by
      rw [Real.norm_of_nonneg hu.1]
      exact hu.2
    have han : AnalyticAt ℂ (UFunc s) (u : ℂ) :=
      analyticOnNhd_UFunc hs (u : ℂ) (by simpa [Metric.mem_ball, Complex.norm_real] using hu_norm)
    have hcontC : ContinuousAt (fun x : ℝ ↦ UFunc s (x : ℂ)) u :=
      han.continuousAt.comp Complex.continuous_ofReal.continuousAt
    have hre : ContinuousAt (fun x : ℝ ↦ (UFunc s (x : ℂ)).re) u :=
      Complex.continuous_re.continuousAt.comp hcontC
    refine hre.continuousWithinAt.congr (fun x _ ↦ ?_) ?_
    · rw [UFunc_ofReal, Complex.ofReal_re]
    · rw [UFunc_ofReal, Complex.ofReal_re]
  have hne : ∀ x ∈ Set.Icc 0 r, g x ≠ MVal s := by
    intro x hx hgx
    have hx_norm : ‖(x : ℂ)‖ < zetaC s := by
      simpa [Complex.norm_real, Real.norm_of_nonneg hx.1] using hx.2.trans_lt hr
    have hfeq := UFunc_functional_eq hs hx_norm
    rw [UFunc_ofReal] at hfeq
    have hfeqC : ((g x : ℝ) : ℂ) = ((1 + x * (g x) ^ s : ℝ) : ℂ) := by
      push_cast
      exact hfeq
    have hfeqR : g x = 1 + x * (g x) ^ s := Complex.ofReal_injective hfeqC
    rw [hgx] at hfeqR
    have hcrit : MVal s - zetaC s * MVal s ^ s = 1 := by
      rw [zetaC_mul_MVal_pow hs, MVal_def]
      have hs1 : (s : ℝ) - 1 ≠ 0 := by
        have : (2 : ℝ) ≤ s := Nat.ofNat_le_cast.mpr hs
        linarith
      field_simp [hs1]
    have hMx : x * MVal s ^ s = zetaC s * MVal s ^ s := by linarith
    have hMpow : MVal s ^ s ≠ 0 := pow_ne_zero _ (MVal_pos hs).ne'
    have hx_eq : x = zetaC s := mul_right_cancel₀ hMpow hMx
    linarith [hx.2, hx_eq]
  by_contra hnot
  push Not at hnot
  have h0_lt : g 0 < MVal s := by
    have h0 : g 0 = 1 := by
      have h1 := UFunc_zero s
      rw [show (0 : ℂ) = ((0 : ℝ) : ℂ) from Complex.ofReal_zero.symm, UFunc_ofReal] at h1
      exact Complex.ofReal_injective h1
    rw [h0]
    exact one_lt_MVal hs
  have hsub : Set.Icc 0 r ⊆ Set.Ico 0 (zetaC s) := fun x hx ↦ ⟨hx.1, hx.2.trans_lt hr⟩
  have hmem : MVal s ∈ Set.Icc (g 0) (g r) := ⟨h0_lt.le, hnot⟩
  obtain ⟨x, hxIcc, hgx⟩ := intermediate_value_Icc hr0 (hcont.mono hsub) hmem
  exact hne x hxIcc hgx

/-- Exact critical sum $\sum_{n=0}^{\infty} R_{s,1}(n) \zeta_c^n = M = \frac{s}{s-1}$ (`2 ≤ s`). -/
theorem tsum_raneyCoeff_mul_zetaC_pow {s : ℕ} (hs : 2 ≤ s) :
    ∑' n : ℕ, (raneyCoeff s 1 n : ℝ) * zetaC s ^ n = MVal s := by
  let L : ℝ := ∑' n : ℕ, (raneyCoeff s 1 n : ℝ) * zetaC s ^ n
  have hsumL := summable_raneyCoeff_mul_zetaC_pow hs
  have hIoo : Set.Ioo 0 (zetaC s) ∈ 𝓝[<] (zetaC s) := Ioo_mem_nhdsLT (zetaC_pos hs)
  have hL_ge1 : 1 ≤ L := by
    have h0 : (1 : ℝ) = (raneyCoeff s 1 0 : ℝ) * zetaC s ^ 0 := by simp
    rw [h0]
    exact hsumL.le_tsum 0 fun n _ ↦
      mul_nonneg (by exact_mod_cast raneyCoeff_natCast_nonneg s 1 n)
        (pow_nonneg (zetaC_pos hs).le n)
  have hL_leM : L ≤ MVal s := by
    refine hsumL.tsum_le_of_sum_le fun F ↦ ?_
    let N : ℕ := F.sup id + 1
    have hF_sub : F ⊆ Finset.range N := fun k hk ↦
      Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hk))
    have hF_le : ∑ n ∈ F, (raneyCoeff s 1 n : ℝ) * zetaC s ^ n ≤
        ∑ n ∈ Finset.range N, (raneyCoeff s 1 n : ℝ) * zetaC s ^ n :=
      Finset.sum_le_sum_of_subset_of_nonneg hF_sub fun n _ _ ↦
        mul_nonneg (by exact_mod_cast raneyCoeff_natCast_nonneg s 1 n)
          (pow_nonneg (zetaC_pos hs).le n)
    have hlimN : Tendsto (fun r : ℝ ↦ ∑ n ∈ Finset.range N, (raneyCoeff s 1 n : ℝ) * r ^ n)
        (𝓝[<] (zetaC s)) (𝓝 (∑ n ∈ Finset.range N, (raneyCoeff s 1 n : ℝ) * zetaC s ^ n)) := by
      have hcontN :
          Continuous fun r : ℝ ↦ ∑ n ∈ Finset.range N, (raneyCoeff s 1 n : ℝ) * r ^ n := by
        fun_prop
      exact hcontN.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have hle_ev : ∀ᶠ r in 𝓝[<] (zetaC s),
        ∑ n ∈ Finset.range N, (raneyCoeff s 1 n : ℝ) * r ^ n ≤ MVal s := by
      filter_upwards [hIoo] with r hr
      have hr_norm : ‖r‖ < zetaC s := by
        rw [Real.norm_of_nonneg hr.1.le]
        exact hr.2
      have hsumr := (onOpenDisc_USeriesR hs).hasSum_evalAt hr_norm
      have hpart : ∑ n ∈ Finset.range N, (raneyCoeff s 1 n : ℝ) * r ^ n ≤
          (USeriesR s).evalAt r := by
        have hsumr' : HasSum (fun n : ℕ ↦ (raneyCoeff s 1 n : ℝ) * r ^ n)
            ((USeriesR s).evalAt r) :=
          hsumr.congr_fun fun n ↦ by rw [coeff_USeriesR, smul_eq_mul]
        rw [← hsumr'.tsum_eq]
        exact hsumr'.summable.sum_le_tsum _ fun n _ ↦
          mul_nonneg (by exact_mod_cast raneyCoeff_natCast_nonneg s 1 n)
            (pow_nonneg hr.1.le n)
      exact hpart.trans (USeriesR_evalAt_lt_MVal hs hr.1.le hr.2).le
    exact hF_le.trans (le_of_tendsto hlimN hle_ev)
  have hlim_ev : Tendsto (fun r : ℝ ↦ (USeriesR s).evalAt r) (𝓝[<] (zetaC s)) (𝓝 L) := by
    have hdom : Tendsto (fun r : ℝ ↦ ∑' n : ℕ, if r ∈ Set.Ico 0 (zetaC s) then
        (raneyCoeff s 1 n : ℝ) * r ^ n else 0) (𝓝[<] (zetaC s)) (𝓝 L) := by
      refine tendsto_tsum_of_dominated_convergence (𝓕 := 𝓝[<] (zetaC s))
        (f := fun r n ↦ if r ∈ Set.Ico 0 (zetaC s) then (raneyCoeff s 1 n : ℝ) * r ^ n else 0)
        (g := fun n ↦ (raneyCoeff s 1 n : ℝ) * zetaC s ^ n) hsumL ?_ ?_
      · intro n
        have hcont : ContinuousAt (fun r : ℝ ↦ (raneyCoeff s 1 n : ℝ) * r ^ n) (zetaC s) :=
          (continuous_const.mul (continuous_pow n)).continuousAt
        refine (hcont.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
        filter_upwards [hIoo] with r hr
        exact (ite_eq_left_iff.mpr fun h ↦ False.elim (h ⟨hr.1.le, hr.2⟩)).symm
      · filter_upwards [hIoo] with r hr
        intro n
        rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h ⟨hr.1.le, hr.2⟩),
          Real.norm_of_nonneg (mul_nonneg
            (by exact_mod_cast raneyCoeff_natCast_nonneg s 1 n) (pow_nonneg hr.1.le n))]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr.1.le hr.2.le n)
          (by exact_mod_cast raneyCoeff_natCast_nonneg s 1 n)
    refine hdom.congr' ?_
    filter_upwards [hIoo] with r hr
    have hr_norm : ‖r‖ < zetaC s := by
      rw [Real.norm_of_nonneg hr.1.le]
      exact hr.2
    have hsumr := (onOpenDisc_USeriesR hs).hasSum_evalAt hr_norm
    rw [← hsumr.tsum_eq]
    refine tsum_congr fun n ↦ ?_
    rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h ⟨hr.1.le, hr.2⟩), coeff_USeriesR, smul_eq_mul]
  have hfeq_lim : Tendsto (fun r : ℝ ↦ 1 + r * ((USeriesR s).evalAt r) ^ s)
      (𝓝[<] (zetaC s)) (𝓝 (1 + zetaC s * L ^ s)) := by
    exact tendsto_const_nhds.add
      ((tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).mul (hlim_ev.pow s))
  have hfeq_ev : (fun r : ℝ ↦ (USeriesR s).evalAt r) =ᶠ[𝓝[<] (zetaC s)]
      fun r : ℝ ↦ 1 + r * ((USeriesR s).evalAt r) ^ s := by
    filter_upwards [hIoo] with r hr
    have hr_norm : ‖(r : ℂ)‖ < zetaC s := by
      simpa [Complex.norm_real, Real.norm_of_nonneg hr.1.le] using hr.2
    have hfeq := UFunc_functional_eq hs hr_norm
    rw [UFunc_ofReal] at hfeq
    exact Complex.ofReal_injective (by simpa using hfeq)
  have hL_eq : L = 1 + zetaC s * L ^ s :=
    tendsto_nhds_unique hlim_ev (hfeq_lim.congr' hfeq_ev.symm)
  let g : ℝ → ℝ := fun x ↦ x - 1 - zetaC s * x ^ s
  have hg_mono : StrictMonoOn g (Set.Icc 0 (MVal s)) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 (MVal s)) ?_ ?_
    · exact ((continuous_id.sub continuous_const).sub
        (continuous_const.mul (continuous_pow s))).continuousOn
    · rw [interior_Icc]
      intro x hx
      have hd : HasDerivAt (fun y : ℝ ↦ y - 1 - zetaC s * y ^ s)
          (1 - (s : ℝ) * zetaC s * x ^ (s - 1)) x := by
        have h1 : HasDerivAt (fun y : ℝ ↦ y - 1) 1 x := (hasDerivAt_id' x).sub_const 1
        have h2 : HasDerivAt (fun y : ℝ ↦ zetaC s * y ^ s)
            (zetaC s * ((s : ℝ) * x ^ (s - 1))) x :=
          (hasDerivAt_pow s x).const_mul (zetaC s)
        exact (h1.fun_sub h2).congr_deriv (by ring)
      change HasDerivAt g (1 - (s : ℝ) * zetaC s * x ^ (s - 1)) x at hd
      rw [hd.deriv, sub_pos]
      have hx_pow : x ^ (s - 1) < MVal s ^ (s - 1) :=
        pow_lt_pow_left₀ hx.2 hx.1.le (by omega)
      calc
        (s : ℝ) * zetaC s * x ^ (s - 1)
          < (s : ℝ) * zetaC s * MVal s ^ (s - 1) := by
            have := zetaC_pos hs
            gcongr
        _ = 1 := mul_zetaC_mul_MVal_pow hs
  have hgL : g L = 0 := by dsimp only [g]; linarith
  have hgM : g (MVal s) = 0 := by
    dsimp only [g]
    rw [zetaC_mul_MVal_pow hs, MVal_def]
    have hs1 : (s : ℝ) - 1 ≠ 0 := by
      have : (2 : ℝ) ≤ s := Nat.ofNat_le_cast.mpr hs
      linarith
    field_simp [hs1]
    ring
  rcases lt_or_eq_of_le hL_leM with hlt | heq
  · have hstrict := hg_mono ⟨by linarith, hL_leM⟩ ⟨(MVal_pos hs).le, le_rfl⟩ hlt
    linarith
  · exact heq

/-- Exact radius of convergence of `USeriesC s` is `ENNReal.ofReal (zetaC s)` (`2 ≤ s`). -/
theorem radius_USeriesC_eq {s : ℕ} (hs : 2 ≤ s) :
    (USeriesC s).radius = ENNReal.ofReal (zetaC s) := by
  refine le_antisymm ?_ (zetaC_le_radius_USeriesC hs)
  by_contra hlt
  push Not at hlt
  obtain ⟨r, hr_gt, hr_lt⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hlt
  have hr_pos : 0 < r := pos_iff_ne_zero.mpr fun h0 ↦ by
    rw [h0, ENNReal.coe_zero] at hr_gt
    exact ENNReal.not_lt_zero hr_gt
  have hzc_lt : zetaC s < (r : ℝ) := by
    rw [← ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_lt_ofReal_iff (NNReal.coe_pos.mpr hr_pos)]
      at hr_gt
    exact hr_gt
  have hsum : Summable fun n : ℕ ↦ (raneyCoeff s 1 n : ℂ) * (r : ℂ) ^ n := by
    let p := FormalMultilinearSeries.ofScalars ℂ fun n ↦ PowerSeries.coeff n (USeriesC s)
    have hrad : (r : ℝ≥0∞) < p.radius := by
      rwa [← PowerSeries.radius_eq_radius_ofScalars ℂ (USeriesC s)]
    have hmem : ((r : ℝ) : ℂ) ∈ Metric.eball (0 : ℂ) p.radius := by
      rw [Metric.mem_eball, edist_zero_right, eNorm_eq_nnNorm, Complex.nnNorm_real,
        Real.nnNorm_of_nonneg r.coe_nonneg]
      simpa using hrad
    have hs0 := p.summable hmem
    refine hs0.congr fun n ↦ ?_
    simp only [p, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, coeff_USeriesC]
  have htend0 : Tendsto (fun n : ℕ ↦ (raneyCoeff s 1 n : ℝ) * (r : ℝ) ^ n) atTop (𝓝 0) := by
    have h0 : Tendsto (fun n : ℕ ↦ ‖(raneyCoeff s 1 n : ℂ) * (r : ℂ) ^ n‖) atTop (𝓝 0) := by
      simpa using hsum.tendsto_atTop_zero.norm
    refine h0.congr fun n ↦ ?_
    rw [norm_mul, norm_pow, Complex.norm_intCast, Complex.norm_real,
      Real.norm_of_nonneg (by positivity),
      abs_of_nonneg (by exact_mod_cast raneyCoeff_natCast_nonneg s 1 n)]
  have hasymp := raneyCoeff_isAsymptotic hs (le_rfl : (1 : ℕ) ≤ 1)
  have hlim_ratio : Tendsto (fun n : ℕ ↦
      (raneyCoeff s 1 n : ℝ) / (raneyAmp s 1 * (zetaC s)⁻¹ ^ n * (n : ℝ) ^ (-(3 : ℝ) / 2)))
      atTop (𝓝 1) := by
    have h1 := hasymp.trans_tendsto (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
    simpa only [Nat.cast_one, sub_add_cancel, zero_add] using h1.add_const 1
  have hratio_ev : ∀ᶠ n : ℕ in atTop,
      (1 / 2 : ℝ) ≤ (raneyCoeff s 1 n : ℝ) /
        (raneyAmp s 1 * (zetaC s)⁻¹ ^ n * (n : ℝ) ^ (-(3 : ℝ) / 2)) :=
    (hlim_ratio.eventually (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))).mono fun _ hn ↦ hn.le
  have hq : 1 < (r : ℝ) / zetaC s := (one_lt_div (zetaC_pos hs)).mpr hzc_lt
  have hdiv : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (3 / 2 : ℝ) / ((r : ℝ) / zetaC s) ^ n)
      atTop (𝓝 0) := by
    have hqinv : ((r : ℝ) / zetaC s)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hq
    have hqnn : 0 ≤ ((r : ℝ) / zetaC s)⁻¹ := by positivity
    have h2 : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ 2 * (((r : ℝ) / zetaC s)⁻¹) ^ n) atTop (𝓝 0) :=
      tendsto_pow_const_mul_const_pow_of_lt_one 2 hqnn hqinv
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h2
      (Eventually.of_forall fun n ↦ by positivity) ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_ge : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hrpow_le : (n : ℝ) ^ (3 / 2 : ℝ) ≤ (n : ℝ) ^ 2 := by
      rw [← Real.rpow_natCast (n : ℝ) 2]
      exact Real.rpow_le_rpow_of_exponent_le hn_ge (by norm_num)
    rw [div_eq_mul_inv, ← inv_pow]
    exact mul_le_mul_of_nonneg_right hrpow_le (by positivity)
  have hpos_ev : ∀ᶠ n : ℕ in atTop,
      0 < (n : ℝ) ^ (3 / 2 : ℝ) / ((r : ℝ) / zetaC s) ^ n := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    positivity
  have hblow : ∀ᶠ n : ℕ in atTop,
      (1 : ℝ) < (1 / 2 : ℝ) * raneyAmp s 1 *
        (((r : ℝ) / zetaC s) ^ n / (n : ℝ) ^ (3 / 2 : ℝ)) := by
    have hrec : Tendsto (fun n : ℕ ↦ ((n : ℝ) ^ (3 / 2 : ℝ) / ((r : ℝ) / zetaC s) ^ n)⁻¹)
        atTop atTop :=
      tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.mpr ⟨hdiv, hpos_ev⟩)
    have hmul : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) * raneyAmp s 1 *
        (((r : ℝ) / zetaC s) ^ n / (n : ℝ) ^ (3 / 2 : ℝ))) atTop atTop := by
      have hA : 0 < (1 / 2 : ℝ) * raneyAmp s 1 := mul_pos (by norm_num) (raneyAmp_pos hs le_rfl)
      refine (hrec.const_mul_atTop hA).congr' ?_
      filter_upwards [eventually_ge_atTop 1] with n _
      rw [inv_div]
    exact hmul.eventually_gt_atTop 1
  obtain ⟨n, hn1, hrat, hgt1, hlt_half⟩ :=
    ((eventually_ge_atTop 1).and (hratio_ev.and
      (hblow.and (htend0.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)))))).exists
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  have hden_pos : 0 < raneyAmp s 1 * (zetaC s)⁻¹ ^ n * (n : ℝ) ^ (-(3 : ℝ) / 2) := by
    have := raneyAmp_pos hs le_rfl
    have := inv_pos.mpr (zetaC_pos hs)
    positivity
  have hR_ge : (1 / 2 : ℝ) * (raneyAmp s 1 * (zetaC s)⁻¹ ^ n * (n : ℝ) ^ (-(3 : ℝ) / 2)) ≤
      (raneyCoeff s 1 n : ℝ) := (le_div_iff₀ hden_pos).mp hrat
  have hRr : (1 : ℝ) < (raneyCoeff s 1 n : ℝ) * (r : ℝ) ^ n := by
    have hpow_r : (zetaC s)⁻¹ ^ n * (r : ℝ) ^ n = ((r : ℝ) / zetaC s) ^ n := by
      rw [div_eq_mul_inv, mul_comm (r : ℝ), mul_pow]
    have hpow_n : (n : ℝ) ^ (-(3 : ℝ) / 2) = ((n : ℝ) ^ (3 / 2 : ℝ))⁻¹ := by
      rw [show (-(3 : ℝ) / 2) = -((3 : ℝ) / 2) by ring, Real.rpow_neg hn_pos.le]
    calc
      (1 : ℝ) < (1 / 2 : ℝ) * raneyAmp s 1 * (((r : ℝ) / zetaC s) ^ n / (n : ℝ) ^ (3 / 2 : ℝ)) :=
        hgt1
      _ = (1 / 2 : ℝ) * (raneyAmp s 1 * (zetaC s)⁻¹ ^ n * (n : ℝ) ^ (-(3 : ℝ) / 2)) *
            (r : ℝ) ^ n := by
          rw [div_eq_mul_inv (((r : ℝ) / zetaC s) ^ n), ← hpow_n, ← hpow_r]; ring
      _ ≤ (raneyCoeff s 1 n : ℝ) * (r : ℝ) ^ n := by gcongr
  linarith

/-- Exact radius of convergence of `USeriesR s` is `ENNReal.ofReal (zetaC s)` (`2 ≤ s`). -/
theorem radius_USeriesR_eq {s : ℕ} (hs : 2 ≤ s) :
    (USeriesR s).radius = ENNReal.ofReal (zetaC s) := by
  have hmap : (USeriesC s).radius = (USeriesR s).radius := by
    rw [USeriesC_eq_map_ofReal]
    exact PowerSeries.radius_map (algebraMap ℝ ℂ) Complex.norm_real
  rw [← hmap, radius_USeriesC_eq hs]

/-- Formal power series of `U(x; ζ)` in the scale-free variable `x` for fixed `ζ : ℝ`:
$U(x; \zeta) = \sum_{n=0}^{\infty} R_{s,1}(n) \zeta^n x^{s n}$. -/
noncomputable def UXSeries (s : ℕ) (ζ : ℝ) : ℂ⟦X⟧ :=
  PowerSeries.mk fun n : ℕ ↦
    if s ∣ n then (raneyCoeff s 1 (n / s) : ℂ) * (ζ : ℂ) ^ (n / s) else 0

/-- Radius of convergence of `U(x; ζ)` in `x` for fixed `ζ > 0` is $(\zeta_c / \zeta)^{1/s}$
(`\label{lem:U-critical}`). -/
theorem radius_UXSeries_eq {s : ℕ} (hs : 2 ≤ s) {ζ : ℝ} (hζ : 0 < ζ) :
    (UXSeries s ζ).radius = ENNReal.ofReal ((zetaC s / ζ) ^ (1 / (s : ℝ))) := by
  let R : ℝ := (zetaC s / ζ) ^ (1 / (s : ℝ))
  have hR_pos : 0 < R := Real.rpow_pos_of_pos (div_pos (zetaC_pos hs) hζ) _
  have hR_pow : R ^ s = zetaC s / ζ := by
    dsimp only [R]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (div_pos (zetaC_pos hs) hζ).le,
      one_div_mul_cancel (by positivity : (s : ℝ) ≠ 0), Real.rpow_one]
  refine le_antisymm ?_ ?_
  · by_contra hlt
    push Not at hlt
    obtain ⟨ρ, hρ_gt, hρ_lt⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hlt
    have hρ_pos : 0 < ρ := pos_iff_ne_zero.mpr fun h0 ↦ by
      rw [h0, ENNReal.coe_zero] at hρ_gt
      exact ENNReal.not_lt_zero hρ_gt
    have hR_lt : R < (ρ : ℝ) := by
      rw [← ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_lt_ofReal_iff (NNReal.coe_pos.mpr hρ_pos)]
        at hρ_gt
      exact hρ_gt
    have hρ_pow : zetaC s < ζ * (ρ : ℝ) ^ s := by
      have h1 : R ^ s < (ρ : ℝ) ^ s := pow_lt_pow_left₀ hR_lt hR_pos.le (by omega)
      rw [hR_pow, div_lt_iff₀ hζ] at h1
      linarith
    let p := FormalMultilinearSeries.ofScalars ℂ fun n ↦ PowerSeries.coeff n (UXSeries s ζ)
    have hrad : (ρ : ℝ≥0∞) < p.radius := by
      rwa [← PowerSeries.radius_eq_radius_ofScalars ℂ (UXSeries s ζ)]
    have hmem : ((ρ : ℝ) : ℂ) ∈ Metric.eball (0 : ℂ) p.radius := by
      rw [Metric.mem_eball, edist_zero_right, eNorm_eq_nnNorm, Complex.nnNorm_real,
        Real.nnNorm_of_nonneg ρ.coe_nonneg]
      simpa using hrad
    have hsum : Summable fun m : ℕ ↦ (raneyCoeff s 1 m : ℂ) * ((ζ * (ρ : ℝ) ^ s : ℝ) : ℂ) ^ m := by
      have hsub := (p.summable hmem).comp_injective
        (mul_right_injective₀ (by omega : s ≠ 0))
      refine hsub.congr fun m ↦ ?_
      simp only [p, Function.comp_def, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul,
        UXSeries, PowerSeries.coeff_mk, dvd_mul_right, ↓reduceIte]
      rw [Nat.mul_div_right m (by omega : 0 < s)]
      push_cast
      rw [pow_mul, mul_pow]
      ring
    have hrad_ge : ENNReal.ofReal (ζ * (ρ : ℝ) ^ s) ≤ (USeriesC s).radius := by
      let u_n : ℕ → ℂ := fun m ↦ (raneyCoeff s 1 m : ℂ) * ((ζ * (ρ : ℝ) ^ s : ℝ) : ℂ) ^ m
      have htend_u : Tendsto (fun m : ℕ ↦ ‖u_n m‖) atTop (𝓝 0) := by
        simpa only [norm_zero] using hsum.tendsto_atTop_zero.norm
      obtain ⟨N, hN⟩ := eventually_atTop.mp (htend_u.eventually (gt_mem_nhds zero_lt_one))
      let M : ℝ := 1 + ∑ k ∈ Finset.range N, ‖u_n k‖
      have hu_le_M : ∀ m : ℕ, ‖u_n m‖ ≤ M := by
        intro m
        by_cases hm : m < N
        · have hmem : m ∈ Finset.range N := Finset.mem_range.mpr hm
          have hle := Finset.single_le_sum (f := fun k ↦ ‖u_n k‖) (fun _ _ ↦ norm_nonneg _) hmem
          dsimp only [M]
          linarith
        · exact (hN m (not_lt.mp hm)).le.trans (by
            dsimp only [M]
            linarith [Finset.sum_nonneg (fun k (_ : k ∈ Finset.range N) ↦ norm_nonneg (u_n k))])
      rw [ENNReal.ofReal_eq_coe_nnreal (by positivity)]
      refine PowerSeries.le_radius_of_bound M fun m ↦ ?_
      have hm_eq : ‖PowerSeries.coeff m (USeriesC s)‖ * (ζ * (ρ : ℝ) ^ s) ^ m = ‖u_n m‖ := by
        dsimp only [u_n]
        rw [coeff_USeriesC, norm_mul, norm_pow, Complex.norm_real,
          Real.norm_of_nonneg (by positivity)]
      dsimp only [NNReal.coe_mk]
      rw [hm_eq]
      exact hu_le_M m
    have hzc_le : ζ * (ρ : ℝ) ^ s ≤ zetaC s := by
      rw [radius_USeriesC_eq hs] at hrad_ge
      exact (ENNReal.ofReal_le_ofReal_iff (zetaC_pos hs).le).mp hrad_ge
    linarith
  · rw [ENNReal.ofReal_eq_coe_nnreal hR_pos.le]
    refine PowerSeries.le_radius_of_bound 1 fun n ↦ ?_
    simp only [UXSeries, PowerSeries.coeff_mk]
    split_ifs with hdiv
    · rcases hdiv with ⟨m, rfl⟩
      rw [Nat.mul_div_right m (by omega : 0 < s), norm_mul, norm_pow, Complex.norm_intCast,
        Complex.norm_real, Real.norm_of_nonneg hζ.le,
        abs_of_nonneg (by exact_mod_cast raneyCoeff_natCast_nonneg s 1 m)]
      have hm_le := raneyCoeff_one_le_inv_zetaC_pow hs m
      change (raneyCoeff s 1 m : ℝ) * ζ ^ m * R ^ (s * m) ≤ 1
      calc
        (raneyCoeff s 1 m : ℝ) * ζ ^ m * R ^ (s * m)
          = (raneyCoeff s 1 m : ℝ) * (ζ * R ^ s) ^ m := by rw [pow_mul, mul_pow]; ring
        _ = (raneyCoeff s 1 m : ℝ) * zetaC s ^ m := by
              rw [hR_pow, mul_div_cancel₀ _ hζ.ne']
        _ ≤ (zetaC s)⁻¹ ^ m * zetaC s ^ m :=
              mul_le_mul_of_nonneg_right hm_le (pow_nonneg (zetaC_pos hs).le m)
        _ = 1 := by rw [← mul_pow, inv_mul_cancel₀ (zetaC_ne_zero hs), one_pow]
    · simp

/-! ### Isolated singularity on `‖t‖ = zetaC s` -/

/-- **Non-analyticity at the critical point (`\label{lem:U-critical}`):**
no function complex-analytic at `(zetaC s : ℂ)` agrees with `UFunc s` on
`Metric.ball 0 (zetaC s)`. -/
theorem not_exists_analyticAt_UFunc_zetaC {s : ℕ} (hs : 2 ≤ s) :
    ¬∃ g : ℂ → ℂ, AnalyticAt ℂ g (zetaC s : ℂ) ∧
      Set.EqOn g (UFunc s) (Metric.ball (0 : ℂ) (zetaC s)) := by
  have hpr :=
    PowerSeries.not_exists_analyticAt_radius_eqOn_ball (zetaC_pos hs) (radius_USeriesR_eq hs)
  refine fun ⟨g, hg, heq⟩ ↦ hpr ⟨g, hg, fun z hz ↦ ?_⟩
  rw [heq hz, UFunc_def, USeriesC_eq_map_ofReal]

/-- `UFunc s` itself is not complex-analytic at `(zetaC s : ℂ)`. -/
theorem not_analyticAt_UFunc_zetaC {s : ℕ} (hs : 2 ≤ s) :
    ¬AnalyticAt ℂ (UFunc s) (zetaC s : ℂ) :=
  fun h ↦ not_exists_analyticAt_UFunc_zetaC hs ⟨UFunc s, h, Set.eqOn_refl _ _⟩

/-- The boundary extension series $\sum_{n=0}^{\infty} R_{s,1}(n) t^n$ on the closed disc
`‖t‖ ≤ zetaC s`. -/
private noncomputable def UClosed (s : ℕ) (t : ℂ) : ℂ :=
  ∑' n : ℕ, (raneyCoeff s 1 n : ℂ) * t ^ n

private lemma summable_UClosed {s : ℕ} (hs : 2 ≤ s) {t : ℂ} (ht : ‖t‖ ≤ zetaC s) :
    Summable fun n : ℕ ↦ (raneyCoeff s 1 n : ℂ) * t ^ n := by
  refine .of_norm_bounded (summable_raneyCoeff_mul_zetaC_pow hs) fun n ↦ ?_
  rw [norm_mul, norm_pow, Complex.norm_intCast,
    abs_of_nonneg (by exact_mod_cast raneyCoeff_natCast_nonneg s 1 n)]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg t) ht n)
    (by exact_mod_cast raneyCoeff_natCast_nonneg s 1 n)

private lemma continuousOn_UClosed {s : ℕ} (hs : 2 ≤ s) :
    ContinuousOn (UClosed s) (Metric.closedBall (0 : ℂ) (zetaC s)) := by
  refine continuousOn_tsum (fun n ↦ (continuous_const.mul (continuous_pow n)).continuousOn)
    (summable_raneyCoeff_mul_zetaC_pow hs) fun n t ht ↦ ?_
  rw [Metric.mem_closedBall, dist_zero_right] at ht
  rw [norm_mul, norm_pow, Complex.norm_intCast,
    abs_of_nonneg (by exact_mod_cast raneyCoeff_natCast_nonneg s 1 n)]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg t) ht n)
    (by exact_mod_cast raneyCoeff_natCast_nonneg s 1 n)

private lemma UClosed_eq_UFunc {s : ℕ} (hs : 2 ≤ s) {t : ℂ} (ht : ‖t‖ < zetaC s) :
    UClosed s t = UFunc s t :=
  (hasSum_UFunc hs ht).tsum_eq

private lemma UClosed_functional_eq {s : ℕ} (hs : 2 ≤ s) {t : ℂ} (ht : ‖t‖ ≤ zetaC s) :
    UClosed s t = 1 + t * UClosed s t ^ s := by
  have hsub_cl : Metric.closedBall (0 : ℂ) (zetaC s) ⊆ closure (Metric.ball (0 : ℂ) (zetaC s)) :=
    (closure_ball (0 : ℂ) (zetaC_ne_zero hs)).symm.subset
  have heq : Set.EqOn (UClosed s) (fun w : ℂ ↦ 1 + w * UClosed s w ^ s)
      (Metric.ball (0 : ℂ) (zetaC s)) := by
    intro w hw
    rw [Metric.mem_ball, dist_zero_right] at hw
    have hU := UClosed_eq_UFunc hs hw
    have hfeq := UFunc_functional_eq hs hw
    dsimp only
    rw [hU]
    exact hfeq
  have heq_closed := heq.of_subset_closure (continuousOn_UClosed hs)
    (continuousOn_const.add (continuousOn_id.mul ((continuousOn_UClosed hs).pow s)))
    Metric.ball_subset_closedBall hsub_cl
  exact heq_closed (by simpa [Metric.mem_closedBall, dist_zero_right] using ht)

private lemma norm_UClosed_lt_MVal {s : ℕ} (hs : 2 ≤ s) {t₀ : ℂ}
    (ht₀ : ‖t₀‖ = zetaC s) (hne : t₀ ≠ (zetaC s : ℂ)) :
    ‖UClosed s t₀‖ < MVal s := by
  have hsum_t₀ := summable_UClosed hs ht₀.le
  have hsum_crit := summable_raneyCoeff_mul_zetaC_pow hs
  have hr0 : raneyCoeff s 1 0 = 1 := raneyCoeff_zero_right s 1
  have hr1 : raneyCoeff s 1 1 = 1 := by
    have h := mul_raneyCoeff_eq_choose s (p := 1) le_rfl 1
    simp only [mul_one, Nat.cast_add, Nat.cast_one, Nat.choose_one_right] at h
    have hnz : ((s : ℤ) + 1) ≠ 0 := by positivity
    exact mul_left_cancel₀ hnz (by simpa using h)
  have hsplit_t₀ : UClosed s t₀ = (1 + t₀) +
      ∑' n : ℕ, (raneyCoeff s 1 (n + 2) : ℂ) * t₀ ^ (n + 2) := by
    have hsum1 : Summable fun b : ℕ ↦ (raneyCoeff s 1 (b + 1) : ℂ) * t₀ ^ (b + 1) :=
      hsum_t₀.comp_injective Nat.succ_injective
    rw [UClosed, hsum_t₀.tsum_eq_zero_add, hsum1.tsum_eq_zero_add]
    simp only [hr0, hr1, Int.cast_one, pow_zero, mul_one, one_mul, add_assoc]
    congr 1; push_cast; ring
  have hsplit_crit : MVal s = (1 + zetaC s) +
      ∑' n : ℕ, (raneyCoeff s 1 (n + 2) : ℝ) * zetaC s ^ (n + 2) := by
    have hsum1 : Summable fun b : ℕ ↦ (raneyCoeff s 1 (b + 1) : ℝ) * zetaC s ^ (b + 1) :=
      hsum_crit.comp_injective Nat.succ_injective
    rw [← tsum_raneyCoeff_mul_zetaC_pow hs, hsum_crit.tsum_eq_zero_add, hsum1.tsum_eq_zero_add]
    simp only [hr0, hr1, Int.cast_one, pow_zero, mul_one, one_mul, add_assoc]
    congr 1; push_cast; ring
  have h1t_lt : ‖1 + t₀‖ < 1 + zetaC s := by
    have hre_lt : t₀.re < zetaC s := by
      rcases (Complex.re_le_norm t₀).lt_or_eq with h | h
      · exact h.trans_eq ht₀
      · exfalso
        have him : t₀.im = 0 := by
          have hsq : t₀.re ^ 2 + t₀.im ^ 2 = ‖t₀‖ ^ 2 := by
            rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
          have hre2 : t₀.re ^ 2 = ‖t₀‖ ^ 2 := by rw [h]
          exact sq_eq_zero_iff.mp (by linarith : t₀.im ^ 2 = 0)
        exact hne (Complex.ext (h.trans ht₀) him)
    have hsq_lt : ‖1 + t₀‖ ^ 2 < (1 + zetaC s) ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      have hnsq : t₀.re * t₀.re + t₀.im * t₀.im = zetaC s ^ 2 := by
        rw [← ht₀, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simp only [Complex.add_re, Complex.one_re, Complex.add_im, Complex.one_im]
      nlinarith
    have hzc : 0 < 1 + zetaC s := by linarith [zetaC_pos hs]
    exact (abs_lt_of_sq_lt_sq' hsq_lt hzc.le).2
  have htail_le : ‖∑' n : ℕ, (raneyCoeff s 1 (n + 2) : ℂ) * t₀ ^ (n + 2)‖ ≤
      ∑' n : ℕ, (raneyCoeff s 1 (n + 2) : ℝ) * zetaC s ^ (n + 2) := by
    have hsum2 : Summable fun n : ℕ ↦ (raneyCoeff s 1 (n + 2) : ℂ) * t₀ ^ (n + 2) :=
      (hsum_t₀.comp_injective (add_left_injective 2)).congr fun n ↦ by
        simp only [Function.comp_apply]
    have hsum2R : Summable fun n : ℕ ↦ (raneyCoeff s 1 (n + 2) : ℝ) * zetaC s ^ (n + 2) :=
      (hsum_crit.comp_injective (add_left_injective 2)).congr fun n ↦ by
        simp only [Function.comp_apply]
    refine (norm_tsum_le_tsum_norm hsum2.norm).trans (hsum2.norm.tsum_le_tsum (fun n ↦ ?_) hsum2R)
    rw [norm_mul, norm_pow, Complex.norm_intCast, ht₀,
      abs_of_nonneg (by exact_mod_cast raneyCoeff_natCast_nonneg s 1 (n + 2))]
  calc
    ‖UClosed s t₀‖ ≤ ‖1 + t₀‖ + ‖∑' n : ℕ, (raneyCoeff s 1 (n + 2) : ℂ) * t₀ ^ (n + 2)‖ :=
      hsplit_t₀ ▸ norm_add_le _ _
    _ < (1 + zetaC s) + ∑' n : ℕ, (raneyCoeff s 1 (n + 2) : ℝ) * zetaC s ^ (n + 2) :=
      add_lt_add_of_lt_of_le h1t_lt htail_le
    _ = MVal s := hsplit_crit.symm

/-- **Isolated dominant singularity on `‖t‖ = zetaC s` (`\label{lem:U-critical}`):**
for every boundary point `t₀ ≠ zetaC s` with `‖t₀‖ = zetaC s`, `UFunc s` extends
complex-analytically to an open ball `Metric.ball t₀ δ` (`δ > 0`) agreeing with `UFunc s` on
`Metric.ball t₀ δ ∩ Metric.ball 0 (zetaC s)`. -/
theorem exists_analyticAt_extension_of_norm_eq_zetaC {s : ℕ} (hs : 2 ≤ s) {t₀ : ℂ}
    (ht₀ : ‖t₀‖ = zetaC s) (hne : t₀ ≠ (zetaC s : ℂ)) :
    ∃ δ > 0, ∃ g : ℂ → ℂ, AnalyticOnNhd ℂ g (Metric.ball t₀ δ) ∧
      Set.EqOn (UFunc s) g (Metric.ball t₀ δ ∩ Metric.ball (0 : ℂ) (zetaC s)) := by
  let y₀ : ℂ := UClosed s t₀
  have hy₀_lt : ‖y₀‖ < MVal s := norm_UClosed_lt_MVal hs ht₀ hne
  have hderiv_ne : 1 - (s : ℂ) * t₀ * y₀ ^ (s - 1) ≠ 0 := by
    intro h0
    have heq1 : (s : ℂ) * t₀ * y₀ ^ (s - 1) = 1 := (sub_eq_zero.mp h0).symm
    have hnorm : ‖(s : ℂ) * t₀ * y₀ ^ (s - 1)‖ = 1 := by rw [heq1, norm_one]
    have hnorm_lt : ‖(s : ℂ) * t₀ * y₀ ^ (s - 1)‖ < 1 := by
      rw [norm_mul, norm_mul, norm_pow, Complex.norm_natCast, ht₀]
      have hpow_lt : ‖y₀‖ ^ (s - 1) < MVal s ^ (s - 1) :=
        pow_lt_pow_left₀ hy₀_lt (norm_nonneg _) (by omega)
      calc
        (s : ℝ) * zetaC s * ‖y₀‖ ^ (s - 1)
          < (s : ℝ) * zetaC s * MVal s ^ (s - 1) := by
            have := zetaC_pos hs
            gcongr
        _ = 1 := mul_zetaC_mul_MVal_pow hs
    linarith
  let Φ : ℂ × ℂ → ℂ × ℂ := fun p ↦ (p.1 - 1 - p.2 * p.1 ^ s, p.2)
  let c : ℂ := 1 - (s : ℂ) * t₀ * y₀ ^ (s - 1)
  have hc : c ≠ 0 := hderiv_ne
  let L : (ℂ × ℂ) ≃L[ℂ] (ℂ × ℂ) :=
    { toFun := fun v ↦ (c * v.1 - y₀ ^ s * v.2, v.2)
      invFun := fun w ↦ ((w.1 + y₀ ^ s * w.2) / c, w.2)
      left_inv := fun v ↦ by
        ext
        · dsimp; field_simp [hc]; ring
        · rfl
      right_inv := fun w ↦ by
        ext
        · dsimp; field_simp [hc]; ring
        · rfl
      map_add' := fun u v ↦ by ext <;> simp; ring
      map_smul' := fun a v ↦ by ext <;> simp; ring
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  have hΦ_fderiv : HasFDerivAt Φ (L : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ)) (y₀, t₀) := by
    have h1 : HasFDerivAt (fun p : ℂ × ℂ ↦ p.1 - 1 - p.2 * p.1 ^ s)
        (ContinuousLinearMap.fst ℂ ℂ ℂ -
          ((t₀ • ((s : ℂ) * y₀ ^ (s - 1)) • ContinuousLinearMap.fst ℂ ℂ ℂ) +
            (y₀ ^ s • ContinuousLinearMap.snd ℂ ℂ ℂ))) (y₀, t₀) := by
      have hpow : HasFDerivAt (fun p : ℂ × ℂ ↦ p.1 ^ s)
          (((s : ℂ) * y₀ ^ (s - 1)) • ContinuousLinearMap.fst ℂ ℂ ℂ) (y₀, t₀) :=
        ((hasFDerivAt_fst (𝕜 := ℂ) (E := ℂ) (F := ℂ)).pow s).congr_fderiv
          (by simp only [nsmul_eq_mul])
      have hmul : HasFDerivAt (fun p : ℂ × ℂ ↦ p.2 * p.1 ^ s)
          (t₀ • (((s : ℂ) * y₀ ^ (s - 1)) • ContinuousLinearMap.fst ℂ ℂ ℂ) +
            (y₀ ^ s) • ContinuousLinearMap.snd ℂ ℂ ℂ) (y₀, t₀) :=
        hasFDerivAt_snd.fun_mul hpow
      have hfst1 : HasFDerivAt (fun p : ℂ × ℂ ↦ p.1 - 1)
          (ContinuousLinearMap.fst ℂ ℂ ℂ) (y₀, t₀) := by
        simpa only [sub_zero] using
          hasFDerivAt_fst.fun_sub (hasFDerivAt_const (1 : ℂ) (y₀, t₀))
      exact hfst1.fun_sub hmul
    have hpair := h1.prodMk hasFDerivAt_snd
    refine hpair.congr_fderiv ?_
    apply ContinuousLinearMap.ext
    intro v
    apply Prod.ext
    · dsimp [L, c]
      simp only [sub_apply, add_apply, smul_apply, ContinuousLinearMap.coe_fst',
        ContinuousLinearMap.coe_snd', smul_eq_mul]
      ring
    · rfl
  have hΦ_an : AnalyticAt ℂ Φ (y₀, t₀) :=
    ((analyticAt_fst.sub analyticAt_const).sub
      (analyticAt_snd.mul (analyticAt_fst.pow s))).prod analyticAt_snd
  have hΦ_strict : HasStrictFDerivAt Φ (L : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ)) (y₀, t₀) :=
    hΦ_an.hasStrictFDerivAt.congr_fderiv
      (hΦ_fderiv.fderiv.symm ▸ hΦ_an.differentiableAt.hasFDerivAt.fderiv)
  let ψ := hΦ_strict.localInverse Φ L (y₀, t₀)
  have hψ_an : AnalyticAt ℂ ψ (Φ (y₀, t₀)) := hΦ_strict.analyticAt_localInverse hΦ_an
  have hΦ0 : Φ (y₀, t₀) = (0, t₀) := by
    have hfeq := UClosed_functional_eq hs ht₀.le
    ext
    · dsimp only [Φ, y₀]
      rw [sub_sub]
      exact sub_eq_zero.mpr hfeq
    · rfl
  let g : ℂ → ℂ := fun t ↦ (ψ (0, t)).1
  have hg_an : AnalyticAt ℂ g t₀ := by
    have hpair_an : AnalyticAt ℂ (fun t : ℂ ↦ ((0 : ℂ), t)) t₀ :=
      analyticAt_const.prod analyticAt_id
    have hψ0 : AnalyticAt ℂ ψ (0, t₀) := by rwa [hΦ0] at hψ_an
    exact analyticAt_fst.comp (hψ0.comp hpair_an)
  obtain ⟨δ₁, hδ₁_pos, hg_ball⟩ := hg_an.exists_ball_analyticOnNhd
  have hev_left : ∀ᶠ p : ℂ × ℂ in 𝓝 (y₀, t₀), ψ (Φ p) = p := hΦ_strict.eventually_left_inverse
  obtain ⟨r₁, hr₁_pos, hr₁⟩ := Metric.eventually_nhds_iff_ball.mp hev_left
  have hcont_U : ContinuousWithinAt (UClosed s) (Metric.closedBall (0 : ℂ) (zetaC s)) t₀ :=
    (continuousOn_UClosed hs) t₀ (by simpa [Metric.mem_closedBall, dist_zero_right] using ht₀.le)
  have htend : Tendsto (fun t : ℂ ↦ (UClosed s t, t))
      (𝓝[(Metric.closedBall (0 : ℂ) (zetaC s))] t₀) (𝓝 (y₀, t₀)) :=
    hcont_U.prodMk_nhds continuousWithinAt_id
  obtain ⟨U, hU_mem, hU_sub⟩ := Filter.eventually_iff_exists_mem.mp
    (htend.eventually (Metric.ball_mem_nhds (y₀, t₀) hr₁_pos))
  rw [mem_nhdsWithin] at hU_mem
  obtain ⟨W, hW_open, ht₀W, hWU⟩ := hU_mem
  obtain ⟨δ₂, hδ₂_pos, hδ₂_sub⟩ := Metric.isOpen_iff.mp hW_open t₀ ht₀W
  refine ⟨min δ₁ δ₂, lt_min hδ₁_pos hδ₂_pos, g,
    hg_ball.mono (Metric.ball_subset_ball (min_le_left _ _)), fun t ht ↦ ?_⟩
  have ht_ball : t ∈ Metric.ball (0 : ℂ) (zetaC s) := ht.2
  have ht_closed : t ∈ Metric.closedBall (0 : ℂ) (zetaC s) := Metric.ball_subset_closedBall ht_ball
  have ht_δ₂ : t ∈ Metric.ball t₀ δ₂ := (Metric.ball_subset_ball (min_le_right _ _)) ht.1
  have hmem_pair : (UClosed s t, t) ∈ Metric.ball (y₀, t₀) r₁ :=
    Metric.mem_ball.mpr (hU_sub t (hWU ⟨hδ₂_sub ht_δ₂, ht_closed⟩))
  have hleft : ψ (Φ (UClosed s t, t)) = (UClosed s t, t) := hr₁ _ hmem_pair
  have hΦ_t : Φ (UClosed s t, t) = (0, t) := by
    have hfeq := UFunc_functional_eq hs (by simpa [Metric.mem_ball, dist_zero_right] using ht_ball)
    rw [← UClosed_eq_UFunc hs (by simpa [Metric.mem_ball, dist_zero_right] using ht_ball)] at hfeq
    ext
    · dsimp only [Φ]
      rw [sub_sub]
      exact sub_eq_zero.mpr hfeq
    · rfl
  rw [hΦ_t] at hleft
  have h1 := congrArg Prod.fst hleft
  rw [UClosed_eq_UFunc hs (by simpa [Metric.mem_ball, dist_zero_right] using ht_ball)] at h1
  exact h1.symm

/-! ### Square-root branch expansion (`\eqref{eq:U-sqrt}`) -/

private noncomputable def sqrtTailPoly (s : ℕ) : Polynomial ℂ :=
  ∑ k ∈ Finset.Icc 2 s,
    Polynomial.C ((((-1 : ℝ) ^ k * (s.choose k : ℝ) * MVal s ^ (s - k) : ℝ)) : ℂ) *
      Polynomial.X ^ (k - 2)

private lemma analyticAt_sqrtTailPoly (s : ℕ) (z : ℂ) :
    AnalyticAt ℂ (fun u : ℂ ↦ (sqrtTailPoly s).eval u) z := by
  have hfun : (fun u : ℂ ↦ (sqrtTailPoly s).eval u) =
      fun u : ℂ ↦ ∑ k ∈ Finset.Icc 2 s,
        (((((-1 : ℝ) ^ k * (s.choose k : ℝ) * MVal s ^ (s - k) : ℝ)) : ℂ)) * u ^ (k - 2) := by
    ext u
    rw [← Polynomial.coe_evalRingHom, sqrtTailPoly, map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X]
  rw [hfun]
  exact Finset.analyticAt_fun_sum _ fun k _ ↦ analyticAt_const.mul (analyticAt_id.pow (k - 2))

private lemma sub_pow_eq_add_mul_sqrtTailPoly {s : ℕ} (hs : 2 ≤ s) (u : ℂ) :
    (MVal s - u) ^ s = (MVal s : ℂ) ^ s - (s : ℂ) * (MVal s : ℂ) ^ (s - 1) * u +
      u ^ 2 * (sqrtTailPoly s).eval u := by
  have hbin := add_pow (MVal s : ℂ) (-u) s
  rw [← sub_eq_add_neg] at hbin
  rw [hbin]
  have hsplit : ∑ m ∈ Finset.range (s + 1), (MVal s : ℂ) ^ m * (-u) ^ (s - m) * (s.choose m : ℂ) =
      ∑ k ∈ Finset.range (s + 1), (-u) ^ k * (MVal s : ℂ) ^ (s - k) * (s.choose k : ℂ) := by
    rw [← Finset.sum_range_reflect (fun k ↦ (-u) ^ k * (MVal s : ℂ) ^ (s - k) * (s.choose k : ℂ))
      (s + 1)]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hm_le : m ≤ s := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    have hsub : s + 1 - 1 - m = s - m := by omega
    have hsub2 : s - (s - m) = m := Nat.sub_sub_self hm_le
    rw [hsub, hsub2, Nat.choose_symm hm_le]
    ring
  rw [hsplit]
  have h01 : Finset.range (s + 1) = insert 0 (insert 1 (Finset.Icc 2 s)) := by
    ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
  rw [h01, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
  have hs0 : s - 0 = s := Nat.sub_zero s
  simp only [pow_zero, one_mul, hs0, Nat.choose_zero_right, Nat.cast_one, mul_one,
    pow_one, Nat.choose_one_right, neg_mul]
  have htail : ∑ k ∈ Finset.Icc 2 s, (-u) ^ k * (MVal s : ℂ) ^ (s - k) * (s.choose k : ℂ) =
      u ^ 2 * (sqrtTailPoly s).eval u := by
    rw [← Polynomial.coe_evalRingHom, sqrtTailPoly, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk2 : 2 ≤ k := (Finset.mem_Icc.mp hk).1
    have hneg : (-u) ^ k = (-1 : ℂ) ^ k * u ^ 2 * u ^ (k - 2) := by
      calc
        (-u) ^ k = ((-1 : ℂ) * u) ^ k := by rw [neg_one_mul]
        _ = (-1 : ℂ) ^ k * u ^ k := mul_pow _ _ _
        _ = (-1 : ℂ) ^ k * (u ^ 2 * u ^ (k - 2)) := by
            rw [← pow_add, Nat.add_sub_cancel' hk2]
        _ = _ := by ring
    rw [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X, hneg]
    push_cast
    ring
  rw [htail]
  ring

private lemma sqrtTailPoly_eval_zero {s : ℕ} (hs : 2 ≤ s) :
    (sqrtTailPoly s).eval 0 = (((s.choose 2 : ℝ) * MVal s ^ (s - 2) : ℝ) : ℂ) := by
  rw [← Polynomial.coe_evalRingHom, sqrtTailPoly, map_sum]
  rw [Finset.sum_eq_single 2]
  · rw [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X, Nat.sub_self 2, pow_zero, mul_one]
    push_cast
    ring
  · intro k hk hne
    have hk2 : 2 ≤ k := (Finset.mem_Icc.mp hk).1
    have hsub : k - 2 ≠ 0 := by omega
    rw [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X, zero_pow hsub, mul_zero]
  · intro h2
    exact False.elim (h2 (Finset.mem_Icc.mpr ⟨le_rfl, hs⟩))

private lemma one_sub_div_zetaC_eq {s : ℕ} (hs : 2 ≤ s) {t y : ℂ} (hy : y ≠ 0)
    (hfeq : y = 1 + t * y ^ s) :
    1 - t / (zetaC s : ℂ) = (MVal s - y) ^ 2 * ((sqrtTailPoly s).eval (MVal s - y) / y ^ s) := by
  set u : ℂ := MVal s - y
  have hy_eq : y = MVal s - u := by simp [u]
  rw [hy_eq] at hfeq
  have hpow := sub_pow_eq_add_mul_sqrtTailPoly hs u
  have hzM : (zetaC s : ℂ) * (MVal s : ℂ) ^ s = (MVal s : ℂ) - 1 := by
    have h := zetaC_mul_MVal_pow hs
    have hs1 : (s : ℝ) - 1 ≠ 0 := by
      have : (2 : ℝ) ≤ s := Nat.ofNat_le_cast.mpr hs
      linarith
    have hM1 : MVal s - 1 = 1 / ((s : ℝ) - 1) := by
      rw [MVal_def]; field_simp [hs1]; ring
    exact_mod_cast (h.trans hM1.symm)
  have hsz : (s : ℂ) * (zetaC s : ℂ) * (MVal s : ℂ) ^ (s - 1) = 1 := by
    exact_mod_cast mul_zetaC_mul_MVal_pow hs
  have hdiff : ((zetaC s : ℂ) - t) * (MVal s - u) ^ s =
      (zetaC s : ℂ) * u ^ 2 * (sqrtTailPoly s).eval u := by
    calc
      ((zetaC s : ℂ) - t) * (MVal s - u) ^ s
        = (zetaC s : ℂ) * (MVal s - u) ^ s - t * (MVal s - u) ^ s := sub_mul _ _ _
      _ = (zetaC s : ℂ) * ((MVal s : ℂ) ^ s - (s : ℂ) * (MVal s : ℂ) ^ (s - 1) * u +
            u ^ 2 * (sqrtTailPoly s).eval u) - ((MVal s - u) - 1) := by
            nth_rw 1 [hpow]
            have : t * (MVal s - u) ^ s = (MVal s - u) - 1 := by linear_combination -hfeq
            rw [this]
      _ = ((zetaC s : ℂ) * (MVal s : ℂ) ^ s - ((MVal s : ℂ) - 1)) -
            ((s : ℂ) * (zetaC s : ℂ) * (MVal s : ℂ) ^ (s - 1) - 1) * u +
            (zetaC s : ℂ) * u ^ 2 * (sqrtTailPoly s).eval u := by ring
      _ = (zetaC s : ℂ) * u ^ 2 * (sqrtTailPoly s).eval u := by
            rw [hzM, hsz, sub_self, sub_self, zero_mul, sub_zero, zero_add]
  have hzc : (zetaC s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (zetaC_ne_zero hs)
  have hys : y ^ s ≠ 0 := pow_ne_zero s hy
  rw [← hy_eq] at hdiff
  calc
    1 - t / (zetaC s : ℂ) = ((zetaC s : ℂ) - t) / (zetaC s : ℂ) := by field_simp [hzc]
    _ = (((zetaC s : ℂ) - t) * y ^ s) / ((zetaC s : ℂ) * y ^ s) := by field_simp [hzc, hys]
    _ = ((zetaC s : ℂ) * u ^ 2 * (sqrtTailPoly s).eval u) / ((zetaC s : ℂ) * y ^ s) := by
          rw [hdiff]
    _ = u ^ 2 * ((sqrtTailPoly s).eval u / y ^ s) := by field_simp [hzc, hys]

/-- **Square-root local expansion on the open disc (`\label{lem:U-critical}`,
`\eqref{eq:U-sqrt}`):**
for `2 ≤ s`, there exist `δ > 0` and an analytic function `g` at `0` with `g 0 = 0` and
`deriv g 0 = kappaVal s` such that `UFunc s t = MVal s - g ((1 - t / zetaC s) ^ (1 / 2 : ℂ))`
for all `t ∈ Metric.ball 0 (zetaC s) ∩ Metric.ball (zetaC s) δ`, and hence
$U(t) = \frac{s}{s-1} - \kappa \sqrt{1 - t/\zeta_c} + O(1 - t/\zeta_c)$
inside `Metric.ball 0 (zetaC s)`. -/
theorem UFunc_sqrt_expansion_complex {s : ℕ} (hs : 2 ≤ s) :
    (∃ δ > 0, ∃ g : ℂ → ℂ, AnalyticAt ℂ g 0 ∧ g 0 = 0 ∧ deriv g 0 = (kappaVal s : ℂ) ∧
      ∀ t ∈ Metric.ball (0 : ℂ) (zetaC s) ∩ Metric.ball (zetaC s : ℂ) δ,
        UFunc s t = (MVal s : ℂ) - g ((1 - t / (zetaC s : ℂ)) ^ (1 / 2 : ℂ))) ∧
    (fun t : ℂ ↦ UFunc s t - ((MVal s : ℂ) -
        (kappaVal s : ℂ) * (1 - t / (zetaC s : ℂ)) ^ (1 / 2 : ℂ)))
      =O[𝓝[(Metric.ball (0 : ℂ) (zetaC s))] (zetaC s : ℂ)]
      (fun t : ℂ ↦ 1 - t / (zetaC s : ℂ)) := by
  let Q : ℂ → ℂ := fun u ↦ (sqrtTailPoly s).eval u / (MVal s - u) ^ s
  have hQ_zero : Q 0 = (((kappaVal s)⁻¹ ^ 2 : ℝ) : ℂ) := by
    dsimp only [Q]
    rw [sub_zero, sqrtTailPoly_eval_zero hs]
    have hs0 : (s : ℝ) ≠ 0 := by positivity
    have hs1 : (s : ℝ) - 1 ≠ 0 := by
      have : (2 : ℝ) ≤ s := Nat.ofNat_le_cast.mpr hs
      linarith
    have hM0 : MVal s ≠ 0 := (MVal_pos hs).ne'
    have hch2 : (s.choose 2 : ℝ) = (s : ℝ) * ((s : ℝ) - 1) / 2 := by
      rw [Nat.choose_two_right]
      have hcast : ((s * (s - 1) : ℕ) : ℝ) = (s : ℝ) * ((s : ℝ) - 1) := by
        rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ s), Nat.cast_one]
      have hdvd : 2 ∣ s * (s - 1) := by
        rcases Nat.even_or_odd s with ⟨k, rfl⟩ | ⟨k, rfl⟩
        · exact ⟨k * (k + k - 1), by ring⟩
        · have : 2 * k + 1 - 1 = 2 * k := by omega
          rw [this]; exact ⟨(2 * k + 1) * k, by ring⟩
      rw [Nat.cast_div hdvd (by norm_num), hcast, Nat.cast_ofNat]
    have hM2 : MVal s ^ (s - 2) / MVal s ^ s = (MVal s)⁻¹ ^ 2 := by
      have hpow : MVal s ^ s = MVal s ^ (s - 2) * MVal s ^ 2 := by
        rw [← pow_add, Nat.sub_add_cancel hs]
      rw [hpow, inv_pow]
      field_simp [hM0]
    have hR : (s.choose 2 : ℝ) * MVal s ^ (s - 2) / MVal s ^ s = (kappaVal s)⁻¹ ^ 2 := by
      rw [mul_div_assoc, hM2, hch2, MVal_def, inv_div, inv_pow, kappaVal_sq hs]
      field_simp [hs0, hs1]
    exact_mod_cast hR
  have hQ_pos : 0 < (Q 0).re := by
    rw [hQ_zero, Complex.ofReal_re]
    exact sq_pos_of_pos (inv_pos.mpr (kappaVal_pos hs))
  have hQ_slit : Q 0 ∈ Complex.slitPlane := Or.inl hQ_pos
  have hQ_an : AnalyticAt ℂ Q 0 := by
    refine (analyticAt_sqrtTailPoly s 0).div ?_ (by simp [(MVal_pos hs).ne'])
    exact ((analyticAt_const.sub analyticAt_id).pow s)
  let φ : ℂ → ℂ := fun u ↦ u * (Q u) ^ (1 / 2 : ℂ)
  have hsqrt_an : AnalyticAt ℂ (fun u ↦ (Q u) ^ (1 / 2 : ℂ)) 0 :=
    hQ_an.cpow analyticAt_const hQ_slit
  have hsqrt_val : (Q 0) ^ (1 / 2 : ℂ) = ((kappaVal s : ℂ)⁻¹) := by
    rw [hQ_zero]
    have hk_pos : 0 < (kappaVal s)⁻¹ := inv_pos.mpr (kappaVal_pos hs)
    have h12 : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by push_cast; rfl
    rw [h12, ← Complex.ofReal_cpow (sq_nonneg _), ← Real.sqrt_eq_rpow, Real.sqrt_sq hk_pos.le,
      Complex.ofReal_inv]
  have hφ_an : AnalyticAt ℂ φ 0 := analyticAt_id.mul hsqrt_an
  have hφ_deriv : HasDerivAt φ ((kappaVal s : ℂ)⁻¹) 0 := by
    have hmul := (hasDerivAt_id' (0 : ℂ)).fun_mul hsqrt_an.differentiableAt.hasDerivAt
    refine hmul.congr_deriv ?_
    rw [one_mul, zero_mul, add_zero, hsqrt_val]
  have hk_inv_ne : ((kappaVal s : ℂ)⁻¹) ≠ 0 := by
    rw [← Complex.ofReal_inv]
    exact Complex.ofReal_ne_zero.mpr (inv_ne_zero (kappaVal_pos hs).ne')
  have hφ_deriv_ne : deriv φ 0 ≠ 0 := by
    rw [hφ_deriv.deriv]
    exact hk_inv_ne
  let g := hφ_an.hasStrictDerivAt.localInverse φ (deriv φ 0) 0 hφ_deriv_ne
  have hg_an : AnalyticAt ℂ g (φ 0) := hφ_an.analyticAt_localInverse hφ_deriv_ne
  have hφ0 : φ 0 = 0 := by simp [φ]
  rw [hφ0] at hg_an
  have hφ_strict : HasStrictDerivAt φ ((kappaVal s : ℂ)⁻¹) 0 := by
    simpa only [hφ_deriv.deriv] using hφ_an.hasStrictDerivAt
  have hev_left : ∀ᶠ u in 𝓝 (0 : ℂ), g (φ u) = u :=
    hφ_an.hasStrictDerivAt.eventually_left_inverse hφ_deriv_ne
  have hg0 : g 0 = 0 := by
    simpa [hφ0] using hev_left.self_of_nhds
  have hg_deriv : HasDerivAt g (kappaVal s : ℂ) 0 := by
    have hd := (hφ_an.hasStrictDerivAt.to_localInverse (hf' := hφ_deriv_ne)).hasDerivAt
    rw [hφ0] at hd
    refine hd.congr_deriv ?_
    rw [hφ_deriv.deriv, inv_inv]
  obtain ⟨ε₀, hε₀_pos, hε₀_left⟩ := Metric.eventually_nhds_iff_ball.mp hev_left
  obtain ⟨ε₁, hε₁_pos, hε₁_slit⟩ :=
    Metric.eventually_nhds_iff_ball.mp
      ((hQ_an.continuousAt).eventually (Complex.isOpen_slitPlane.mem_nhds hQ_slit))
  let ε : ℝ := min ε₀ (min ε₁ (MVal s / 2))
  have hε_pos : 0 < ε := lt_min hε₀_pos (lt_min hε₁_pos (half_pos (MVal_pos hs)))
  have hU_cont :
      ContinuousWithinAt (UClosed s) (Metric.closedBall (0 : ℂ) (zetaC s)) (zetaC s : ℂ) :=
    (continuousOn_UClosed hs) (zetaC s : ℂ)
      (by rw [Metric.mem_closedBall, dist_zero_right, Complex.norm_real,
          Real.norm_of_nonneg (zetaC_pos hs).le])
  have hU_crit_val : UClosed s (zetaC s : ℂ) = (MVal s : ℂ) := by
    rw [UClosed]
    have hsum_R := (summable_raneyCoeff_mul_zetaC_pow hs).hasSum
    have hsum_C : HasSum (fun n : ℕ ↦ (raneyCoeff s 1 n : ℂ) * ((zetaC s : ℝ) : ℂ) ^ n)
        ((MVal s : ℝ) : ℂ) := by
      rw [tsum_raneyCoeff_mul_zetaC_pow hs] at hsum_R
      simpa only [Complex.ofRealCLM_apply, Complex.ofReal_mul, Complex.ofReal_pow,
        Complex.ofReal_intCast] using Complex.ofRealCLM.hasSum hsum_R
    rw [hsum_C.tsum_eq]
  have hu_tend : Tendsto (fun t : ℂ ↦ (MVal s : ℂ) - UClosed s t)
      (𝓝[(Metric.closedBall (0 : ℂ) (zetaC s))] (zetaC s : ℂ)) (𝓝 0) := by
    have htend0 : Tendsto (fun t : ℂ ↦ (MVal s : ℂ) - UClosed s t)
        (𝓝[(Metric.closedBall (0 : ℂ) (zetaC s))] (zetaC s : ℂ))
        (𝓝 ((MVal s : ℂ) - UClosed s (zetaC s : ℂ))) :=
      tendsto_const_nhds.sub hU_cont
    rwa [hU_crit_val, sub_self] at htend0
  obtain ⟨V, hV_mem, hV_sub⟩ := Filter.eventually_iff_exists_mem.mp
    (hu_tend.eventually (Metric.ball_mem_nhds 0 hε_pos))
  rw [mem_nhdsWithin] at hV_mem
  obtain ⟨W, hW_open, hζW, hWV⟩ := hV_mem
  obtain ⟨δ₀, hδ₀_pos, hδ₀_sub⟩ := Metric.isOpen_iff.mp hW_open (zetaC s : ℂ) hζW
  let δ : ℝ := min δ₀ (zetaC s / 2)
  have hδ_pos : 0 < δ := lt_min hδ₀_pos (half_pos (zetaC_pos hs))
  let Udom : Set ℂ := Metric.ball (0 : ℂ) (zetaC s) ∩ Metric.ball (zetaC s : ℂ) δ
  have hUdom_conn : IsPreconnected Udom :=
    ((convex_ball (0 : ℂ) (zetaC s)).inter (convex_ball (zetaC s : ℂ) δ)).isPreconnected
  let wfn : ℂ → ℂ := fun t ↦ (1 - t / (zetaC s : ℂ)) ^ (1 / 2 : ℂ)
  have h_re_pos : ∀ t ∈ Metric.ball (0 : ℂ) (zetaC s), 0 < (1 - t / (zetaC s : ℂ)).re := by
    intro t ht
    rw [Metric.mem_ball, dist_zero_right] at ht
    have hre_le : t.re ≤ ‖t‖ := Complex.re_le_norm t
    have hzc : 0 < zetaC s := zetaC_pos hs
    have hdiv : (t / (zetaC s : ℂ)).re = t.re / zetaC s := by
      rw [div_eq_mul_inv, ← Complex.ofReal_inv, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, mul_zero, sub_zero, div_eq_mul_inv]
    rw [Complex.sub_re, Complex.one_re, hdiv, sub_pos, div_lt_one hzc]
    exact hre_le.trans_lt ht
  have hcpow_half_sq : ∀ z : ℂ, z ≠ 0 → (z ^ (1 / 2 : ℂ)) ^ 2 = z := by
    intro z hz
    rw [Complex.cpow_def_of_ne_zero hz, ← Complex.exp_nat_mul]
    calc
      Complex.exp (↑(2 : ℕ) * (Complex.log z * (1 / 2 : ℂ)))
        = Complex.exp (Complex.log z) := by congr 1; push_cast; ring
      _ = z := Complex.exp_log hz
  have hwfn_sq : ∀ t ∈ Metric.ball (0 : ℂ) (zetaC s), wfn t ^ 2 = 1 - t / (zetaC s : ℂ) := by
    intro t ht
    have hbase0 : 1 - t / (zetaC s : ℂ) ≠ 0 := fun hb ↦ by
      have := h_re_pos t ht; rw [hb] at this; simp at this
    exact hcpow_half_sq _ hbase0
  let u : ℂ → ℂ := fun t ↦ (MVal s : ℂ) - UFunc s t
  have hu_mem : ∀ t ∈ Udom, u t ∈ Metric.ball (0 : ℂ) ε := by
    intro t ht
    have ht_ball : t ∈ Metric.ball (0 : ℂ) (zetaC s) := ht.1
    have ht_norm : ‖t‖ < zetaC s := by simpa [Metric.mem_ball, dist_zero_right] using ht_ball
    have ht_δ₀ : t ∈ Metric.ball (zetaC s : ℂ) δ₀ :=
      (Metric.ball_subset_ball (min_le_left _ _)) ht.2
    dsimp only [u]
    rw [← UClosed_eq_UFunc hs ht_norm]
    exact Metric.mem_ball.mpr
      (hV_sub t (hWV ⟨hδ₀_sub ht_δ₀, Metric.ball_subset_closedBall ht_ball⟩))
  have hφ_sq : ∀ t ∈ Udom, φ (u t) ^ 2 = wfn t ^ 2 := by
    intro t ht
    have ht_ball : t ∈ Metric.ball (0 : ℂ) (zetaC s) := ht.1
    have ht_norm : ‖t‖ < zetaC s := by simpa [Metric.mem_ball, dist_zero_right] using ht_ball
    have hfeq := UFunc_functional_eq hs ht_norm
    have hU_ne := UFunc_ne_zero hs ht_norm
    have hid := one_sub_div_zetaC_eq hs hU_ne hfeq
    have hu_slit : Q (u t) ∈ Complex.slitPlane :=
      hε₁_slit _ ((Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _)))
        (hu_mem t ht))
    have hQ_ne : Q (u t) ≠ 0 := Complex.slitPlane_ne_zero hu_slit
    dsimp only [φ]
    rw [mul_pow, hcpow_half_sq _ hQ_ne]
    calc
      u t ^ 2 * Q (u t)
        = (MVal s - UFunc s t) ^ 2 *
            ((sqrtTailPoly s).eval (MVal s - UFunc s t) / UFunc s t ^ s) := by
          dsimp only [u, Q]
          rw [show (MVal s : ℂ) - ((MVal s : ℂ) - UFunc s t) = UFunc s t by ring]
      _ = 1 - t / (zetaC s : ℂ) := hid.symm
      _ = wfn t ^ 2 := (hwfn_sq t ht_ball).symm
  have hu_an : AnalyticOnNhd ℂ u Udom :=
    analyticOnNhd_const.sub ((analyticOnNhd_UFunc hs).mono fun _ ht ↦ ht.1)
  have hφ_ball : AnalyticOnNhd ℂ φ (Metric.ball (0 : ℂ) ε) := by
    intro w hw
    have hw_norm : ‖w‖ < ε := by simpa [Metric.mem_ball, dist_zero_right] using hw
    have hw_M : ‖w‖ < MVal s / 2 := hw_norm.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    have hMw_ne : (MVal s : ℂ) - w ≠ 0 := by
      intro h0
      have hw_eq : w = (MVal s : ℂ) := (sub_eq_zero.mp h0).symm
      have hnorm : ‖w‖ = MVal s := by
        rw [hw_eq, Complex.norm_real, Real.norm_of_nonneg (MVal_pos hs).le]
      linarith [MVal_pos hs]
    have hQ_w : AnalyticAt ℂ Q w :=
      (analyticAt_sqrtTailPoly s w).div
        ((analyticAt_const.sub analyticAt_id).pow s) (pow_ne_zero s hMw_ne)
    have hQ_slit_w : Q w ∈ Complex.slitPlane :=
      hε₁_slit w ((Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _))) hw)
    exact analyticAt_id.mul (hQ_w.cpow analyticAt_const hQ_slit_w)
  have hφu_an : AnalyticOnNhd ℂ (fun t ↦ φ (u t)) Udom :=
    fun t ht ↦ (hφ_ball (u t) (hu_mem t ht)).comp (hu_an t ht)
  have hwfn_an : AnalyticOnNhd ℂ wfn Udom := by
    intro t ht
    have hlin : AnalyticAt ℂ (fun z : ℂ ↦ 1 - z / (zetaC s : ℂ)) t :=
      analyticAt_const.sub
        (analyticAt_id.div analyticAt_const (Complex.ofReal_ne_zero.mpr (zetaC_ne_zero hs)))
    exact hlin.cpow analyticAt_const (Or.inl (h_re_pos t ht.1))
  have hf₁ : AnalyticOnNhd ℂ (fun t ↦ φ (u t) - wfn t) Udom := hφu_an.sub hwfn_an
  have hf₂ : AnalyticOnNhd ℂ (fun t ↦ φ (u t) + wfn t) Udom := hφu_an.add hwfn_an
  have hmul0 : ∀ t ∈ Udom, (φ (u t) - wfn t) * (φ (u t) + wfn t) = 0 := by
    intro t ht
    linear_combination hφ_sq t ht
  have hφ_eq_wfn : ∀ t ∈ Udom, φ (u t) = wfn t := by
    rcases AnalyticOnNhd.eq_zero_or_eq_zero_of_mul_eq_zero hf₁ hf₂ hmul0 hUdom_conn with h1 | h2
    · exact fun t ht ↦ sub_eq_zero.mp (h1 t ht)
    · exfalso
      let r₀ : ℝ := zetaC s - δ / 2
      have hδ_le : δ ≤ zetaC s / 2 := min_le_right _ _
      have hr₀_pos : 0 < r₀ := by dsimp only [r₀]; linarith [zetaC_pos hs]
      have hr₀_lt : r₀ < zetaC s := by dsimp only [r₀]; linarith
      have hr₀_mem : (r₀ : ℂ) ∈ Udom := by
        refine ⟨?_, ?_⟩
        · rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg hr₀_pos.le]
          exact hr₀_lt
        · rw [Metric.mem_ball, dist_eq_norm, norm_sub_rev, ← Complex.ofReal_sub,
            Complex.norm_real, Real.norm_of_nonneg (by dsimp only [r₀]; linarith)]
          dsimp only [r₀]; linarith
      have h2_r₀ := h2 (r₀ : ℂ) hr₀_mem
      have hu_real : u (r₀ : ℂ) = (((MVal s - (USeriesR s).evalAt r₀ : ℝ) : ℂ)) := by
        dsimp only [u]; rw [UFunc_ofReal]; push_cast; rfl
      have huR_pos : 0 < MVal s - (USeriesR s).evalAt r₀ :=
        sub_pos.mpr (USeriesR_evalAt_lt_MVal hs hr₀_pos.le hr₀_lt)
      have hpoly_real : ∀ x : ℝ, ∃ y : ℝ, (sqrtTailPoly s).eval (x : ℂ) = (y : ℂ) := by
        intro x
        refine ⟨∑ k ∈ Finset.Icc 2 s,
          ((-1 : ℝ) ^ k * (s.choose k : ℝ) * MVal s ^ (s - k)) * x ^ (k - 2), ?_⟩
        rw [← Polynomial.coe_evalRingHom, sqrtTailPoly, map_sum]
        push_cast
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_pow, Polynomial.eval_X]
      obtain ⟨p₀, hp₀⟩ := hpoly_real (MVal s - (USeriesR s).evalAt r₀)
      let y₀ : ℝ := (USeriesR s).evalAt r₀
      have hy₀_pos : 0 < y₀ := by
        have hU_ne0 : UFunc s (r₀ : ℂ) ≠ 0 := UFunc_ne_zero hs (by
          rw [Complex.norm_real, Real.norm_of_nonneg hr₀_pos.le]; exact hr₀_lt)
        rw [UFunc_ofReal] at hU_ne0
        have hy₀_ne : y₀ ≠ 0 := fun h0 ↦ hU_ne0 (by simp [y₀, h0])
        have hsum_r₀ := (onOpenDisc_USeriesR hs).hasSum_evalAt
          (by rw [Real.norm_of_nonneg hr₀_pos.le]; exact hr₀_lt)
        have hnn : 0 ≤ y₀ := by
          dsimp only [y₀]
          rw [← hsum_r₀.tsum_eq]
          exact tsum_nonneg fun n ↦ by
            rw [coeff_USeriesR, smul_eq_mul]
            exact mul_nonneg (by exact_mod_cast raneyCoeff_natCast_nonneg s 1 n)
              (pow_nonneg hr₀_pos.le n)
        exact lt_of_le_of_ne hnn hy₀_ne.symm
      let q₀ : ℝ := p₀ / y₀ ^ s
      have hQ_r₀ : Q (u (r₀ : ℂ)) = (q₀ : ℂ) := by
        dsimp only [Q, q₀]
        rw [hu_real, hp₀]
        have : (MVal s : ℂ) - ((MVal s - y₀ : ℝ) : ℂ) = (y₀ : ℂ) := by push_cast; ring
        rw [this]
        push_cast; rfl
      have hQ_r₀_slit : Q (u (r₀ : ℂ)) ∈ Complex.slitPlane :=
        hε₁_slit _ ((Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _)))
          (hu_mem (r₀ : ℂ) hr₀_mem))
      have hq₀_pos : 0 < q₀ := by
        rcases hQ_r₀_slit with hre | him
        · simpa [hQ_r₀] using hre
        · exfalso; rw [hQ_r₀, Complex.ofReal_im] at him; exact him rfl
      have hφ_r₀ : φ (u (r₀ : ℂ)) = (((MVal s - y₀) * Real.sqrt q₀ : ℝ) : ℂ) := by
        dsimp only [φ]
        rw [hQ_r₀, hu_real,
          show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) from by push_cast; rfl,
          ← Complex.ofReal_cpow hq₀_pos.le, ← Real.sqrt_eq_rpow]
        push_cast; rfl
      let d₀ : ℝ := 1 - r₀ / zetaC s
      have hd₀_pos : 0 < d₀ := by
        dsimp only [d₀, r₀]
        rw [sub_pos, div_lt_one (zetaC_pos hs)]
        linarith
      have hwfn_r₀ : wfn (r₀ : ℂ) = ((Real.sqrt d₀ : ℝ) : ℂ) := by
        dsimp only [wfn, d₀]
        have harg : (1 : ℂ) - (r₀ : ℂ) / (zetaC s : ℂ) = ((1 - r₀ / zetaC s : ℝ) : ℂ) := by
          push_cast; rfl
        rw [harg,
          show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) from by push_cast; rfl,
          ← Complex.ofReal_cpow hd₀_pos.le, ← Real.sqrt_eq_rpow]
      have hsum_pos : 0 < (MVal s - y₀) * Real.sqrt q₀ + Real.sqrt d₀ :=
        add_pos (mul_pos huR_pos (Real.sqrt_pos.mpr hq₀_pos)) (Real.sqrt_pos.mpr hd₀_pos)
      have hre_zero : ((φ (u (r₀ : ℂ)) + wfn (r₀ : ℂ)).re) = 0 := by rw [h2_r₀, Complex.zero_re]
      rw [hφ_r₀, hwfn_r₀, ← Complex.ofReal_add, Complex.ofReal_re] at hre_zero
      linarith
  have hmain_eq : ∀ t ∈ Udom, UFunc s t = (MVal s : ℂ) - g (wfn t) := by
    intro t ht
    rw [← hφ_eq_wfn t ht]
    have hu_ε₀ : u t ∈ Metric.ball (0 : ℂ) ε₀ :=
      Metric.ball_subset_ball (min_le_left _ _) (hu_mem t ht)
    have hleft := hε₀_left (u t) hu_ε₀
    change g (φ (u t)) = (MVal s : ℂ) - UFunc s t at hleft
    rw [hleft]
    ring
  refine ⟨⟨δ, hδ_pos, g, hg_an, hg0, hg_deriv.deriv, hmain_eq⟩, ?_⟩
  let q : ℂ → ℂ := fun w ↦ g w - (kappaVal s : ℂ) * w
  have hq_an : AnalyticAt ℂ q 0 := hg_an.sub (analyticAt_const.mul analyticAt_id)
  have hq0 : q 0 = 0 := by simp [q, hg0]
  have hq_deriv : HasDerivAt q 0 0 := by
    have hd := hg_deriv.fun_sub ((hasDerivAt_id' (0 : ℂ)).const_mul (kappaVal s : ℂ))
    exact hd.congr_deriv (by ring)
  have hd1_an : AnalyticAt ℂ (dslope q 0) 0 := hq_an.dslope 0
  have hd1_0 : dslope q 0 0 = 0 := by
    rw [dslope_same, hq_deriv.deriv]
  have hd1_bigO : dslope q 0 =O[𝓝 (0 : ℂ)] (fun w : ℂ ↦ w) := by
    have hsub := hd1_an.differentiableAt.isBigO_sub
    rw [hd1_0] at hsub
    simpa only [sub_zero] using hsub
  have hq_bigO : q =O[𝓝 (0 : ℂ)] (fun w : ℂ ↦ w ^ 2) := by
    have hmul := (isBigO_refl (fun w : ℂ ↦ w) (𝓝 (0 : ℂ))).mul hd1_bigO
    refine hmul.congr' (.of_forall fun w ↦ ?_) (.of_forall fun w ↦ by ring)
    have hs := sub_smul_dslope q 0 w
    rw [sub_zero, hq0, sub_zero, smul_eq_mul] at hs
    exact hs
  have hwfn_tend : Tendsto wfn (𝓝[(Metric.ball (0 : ℂ) (zetaC s))] (zetaC s : ℂ)) (𝓝 (0 : ℂ)) := by
    have hnorm_tend : Tendsto (fun t : ℂ ↦ ‖wfn t‖)
        (𝓝[(Metric.ball (0 : ℂ) (zetaC s))] (zetaC s : ℂ)) (𝓝 0) := by
      have hinner : Tendsto (fun t : ℂ ↦ ‖1 - t / (zetaC s : ℂ)‖) (𝓝 (zetaC s : ℂ)) (𝓝 0) := by
        have hcont : ContinuousAt (fun t : ℂ ↦ ‖1 - t / (zetaC s : ℂ)‖) (zetaC s : ℂ) := by
          fun_prop
        have h0 : ‖1 - (zetaC s : ℂ) / (zetaC s : ℂ)‖ = 0 := by
          rw [div_self (Complex.ofReal_ne_zero.mpr (zetaC_ne_zero hs)), sub_self, norm_zero]
        simpa [h0] using hcont.tendsto
      have hrpow : Tendsto (fun t : ℂ ↦ ‖1 - t / (zetaC s : ℂ)‖ ^ (1 / 2 : ℝ))
          (𝓝 (zetaC s : ℂ)) (𝓝 0) := by
        have h0 : (0 : ℝ) ^ (1 / 2 : ℝ) = 0 := Real.zero_rpow (by norm_num)
        have hlim :=
          ((Real.continuousAt_rpow_const 0 (1 / 2 : ℝ) (Or.inr (by norm_num))).tendsto).comp
            hinner
        rw [h0] at hlim
        exact hlim
      refine (hrpow.mono_left nhdsWithin_le_nhds).congr fun t ↦ ?_
      dsimp only [wfn]
      rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) from by push_cast; rfl, Complex.norm_cpow_real]
    exact tendsto_zero_iff_norm_tendsto_zero.mpr hnorm_tend
  have hcomp := hq_bigO.comp_tendsto hwfn_tend
  have hev : ∀ᶠ t in 𝓝[(Metric.ball (0 : ℂ) (zetaC s))] (zetaC s : ℂ),
      t ∈ Udom := by
    refine mem_nhdsWithin.mpr ⟨Metric.ball (zetaC s : ℂ) δ, Metric.isOpen_ball,
      Metric.mem_ball_self hδ_pos, fun t ht ↦ ⟨ht.2, ht.1⟩⟩
  refine hcomp.neg_left.congr' ?_ ?_
  · filter_upwards [hev] with t ht
    dsimp only [q]
    rw [Function.comp_apply, hmain_eq t ht]
    ring
  · filter_upwards [hev] with t ht
    exact hwfn_sq t ht.1

/-- **Square-root local expansion on `[0, zetaC s)` (`\label{lem:U-critical}`,
`\eqref{eq:U-sqrt}`):**
$U(r) = \frac{s}{s-1} - \kappa \sqrt{1 - r / \zeta_c} + O(1 - r / \zeta_c)$
as $r \uparrow \zeta_c$. -/
theorem UFunc_sqrt_expansion_real {s : ℕ} (hs : 2 ≤ s) :
    (fun r : ℝ ↦ (USeriesR s).evalAt r -
        (MVal s - kappaVal s * Real.sqrt (1 - r / zetaC s)))
      =O[𝓝[<] (zetaC s)] (fun r : ℝ ↦ 1 - r / zetaC s) := by
  have hC := (UFunc_sqrt_expansion_complex hs).2
  have htend : Tendsto (fun r : ℝ ↦ (r : ℂ)) (𝓝[<] (zetaC s))
      (𝓝[(Metric.ball (0 : ℂ) (zetaC s))] (zetaC s : ℂ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨Complex.continuous_ofReal.continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds, ?_⟩
    have hIoo : Set.Ioo 0 (zetaC s) ∈ 𝓝[<] (zetaC s) := Ioo_mem_nhdsLT (zetaC_pos hs)
    filter_upwards [hIoo] with r hr
    rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg hr.1.le]
    exact hr.2
  have hcomp := hC.comp_tendsto htend
  have hlhs : (fun r : ℝ ↦ (USeriesR s).evalAt r -
        (MVal s - kappaVal s * Real.sqrt (1 - r / zetaC s)))
      =O[𝓝[<] (zetaC s)]
      ((fun t : ℂ ↦ UFunc s t - ((MVal s : ℂ) -
        (kappaVal s : ℂ) * (1 - t / (zetaC s : ℂ)) ^ (1 / 2 : ℂ))) ∘ fun r : ℝ ↦ (r : ℂ)) := by
    refine IsBigO.of_bound 1 ?_
    have hIoo : Set.Ioo 0 (zetaC s) ∈ 𝓝[<] (zetaC s) := Ioo_mem_nhdsLT (zetaC_pos hs)
    filter_upwards [hIoo] with r hr
    have hd_nn : 0 ≤ 1 - r / zetaC s := sub_nonneg.mpr ((div_le_one (zetaC_pos hs)).mpr hr.2.le)
    rw [Function.comp_apply, one_mul]
    have hcast : UFunc s (r : ℂ) - ((MVal s : ℂ) -
        (kappaVal s : ℂ) * (1 - (r : ℂ) / (zetaC s : ℂ)) ^ (1 / 2 : ℂ)) =
        (((USeriesR s).evalAt r - (MVal s - kappaVal s * Real.sqrt (1 - r / zetaC s)) : ℝ) :
          ℂ) := by
      rw [UFunc_ofReal]
      have hsqrt : (1 - (r : ℂ) / (zetaC s : ℂ)) ^ (1 / 2 : ℂ) =
          ((Real.sqrt (1 - r / zetaC s) : ℝ) : ℂ) := by
        have harg : 1 - (r : ℂ) / (zetaC s : ℂ) = ((1 - r / zetaC s : ℝ) : ℂ) := by push_cast; rfl
        rw [harg,
          show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) from by push_cast; rfl,
          ← Complex.ofReal_cpow hd_nn, ← Real.sqrt_eq_rpow]
      rw [hsqrt]
      push_cast; ring
    rw [hcast, Complex.norm_real]
  have hrhs : ((fun t : ℂ ↦ 1 - t / (zetaC s : ℂ)) ∘ fun r : ℝ ↦ (r : ℂ))
      =O[𝓝[<] (zetaC s)] (fun r : ℝ ↦ 1 - r / zetaC s) := by
    refine IsBigO.of_bound 1 (Eventually.of_forall fun r ↦ ?_)
    rw [Function.comp_apply, one_mul]
    have harg : 1 - (r : ℂ) / (zetaC s : ℂ) = ((1 - r / zetaC s : ℝ) : ℂ) := by push_cast; rfl
    rw [harg, Complex.norm_real]
  exact (hlhs.trans hcomp).trans hrhs

end CriticalPoint

end Papers.arxiv_2603_23424
