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
public import Mathlib.RingTheory.MvPowerSeries.Equiv
public import Mathlib.RingTheory.PowerSeries.Log

import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import TauCeti.RingTheory.MvPowerSeries.Equiv

/-!
# Scale-Invariant Hessian, Block Decomposition, Gram Representation, and Gram Weights

This module formalizes Section `\ref{sec:Hessian}` of Oleg Alekseev, *Spectral Structure of the
Mixed Hessian of the Dispersionless Toda $\tau$-Function* (`arXiv:2603.23424v2`):

* Scale-free logarithmic generating kernel
  $K(x, \bar{x}') = -\log(1 - x\bar{x}' U(x;\zeta)\overline{U(x';\zeta)})$ (`kernelSeries`),
  both as a formal bivariate power series in `MvPowerSeries (Fin 2) ℝ` and via its convergent
  analytic expansion on the subcritical polydisc (`kernelComplex_hasSum`).
* Scale-invariant Hessian `scaleInvariantHessian` (`\label{def:Hessian}`), exact Raney coefficient
  selection rule and expansion (`\label{prop:kernel-coeff}`), and block direct-sum decomposition
  `H = ⨁_{q=1}^s H^{(q)}` (`\label{cor:block-decomp}`).
* Rank-one Gram vectors `gramVec` (`\label{prop:gram}`) with exact entrywise and quadratic-form
  representations, together with the scalar Gram weights `gramWeight` / `gramWeightENN`
  (`\label{def:gram-weights}`) and the sharp summability threshold $\zeta < \zeta_c$
  (`\label{prop:gram-divergence}`).

## Source correspondence

* Section `\ref{sec:Hessian}` (`sections/hessian.tex`): `\label{def:Hessian}`,
  `\label{prop:kernel-coeff}`, `\label{cor:block-decomp}`, `\label{prop:gram}`,
  `\label{def:gram-weights}`, `\label{prop:gram-divergence}`.
-/

@[expose] public section

open Asymptotics Filter Topology
open scoped PowerSeries ENNReal

namespace Papers.arxiv_2603_23424

section KernelAndHessian

/-! ### Bivariate kernel power series and Raney coefficient expansion -/

/-- Formal generating power series `U(x; ζ) = ∑_{n=0}^∞ R_{s,1}(n) ζ^n x^{s n}` over `ℝ`. -/
noncomputable def UXSeriesR (s : ℕ) (ζ : ℝ) : ℝ⟦X⟧ :=
  PowerSeries.mk fun n : ℕ ↦
    if s ∣ n then (raneyCoeff s 1 (n / s) : ℝ) * ζ ^ (n / s) else 0

@[simp]
theorem coeff_UXSeriesR (s : ℕ) (ζ : ℝ) (n : ℕ) :
    PowerSeries.coeff n (UXSeriesR s ζ) =
      if s ∣ n then (raneyCoeff s 1 (n / s) : ℝ) * ζ ^ (n / s) else 0 :=
  PowerSeries.coeff_mk _ _

private theorem coeff_UXSeriesR_pow {s : ℕ} (hs : 1 ≤ s) (ζ : ℝ) (p n : ℕ) :
    PowerSeries.coeff n (UXSeriesR s ζ ^ p) =
      if s ∣ n then (raneyCoeff s (p : ℤ) (n / s) : ℝ) * ζ ^ (n / s) else 0 := by
  induction p generalizing n with
  | zero =>
    rw [pow_zero, PowerSeries.coeff_one]
    by_cases hn : n = 0
    · subst hn; simp
    · simp only [hn, ↓reduceIte]
      split_ifs with hsn
      · have hk : n / s ≠ 0 := by
          rcases hsn with ⟨k, rfl⟩
          rw [Nat.mul_div_right k hs]
          rintro rfl
          simp at hn
        simp [raneyCoeff_zero_left, hk]
      · rfl
  | succ p ih =>
    rw [pow_succ, PowerSeries.coeff_mul]
    have hs0 : 0 < s := hs
    by_cases hsn : s ∣ n
    · rcases hsn with ⟨k, rfl⟩
      simp only [dvd_mul_right, ↓reduceIte, Nat.mul_div_right k hs0]
      have hsub : ∑ ab ∈ Finset.antidiagonal (s * k),
            PowerSeries.coeff ab.1 (UXSeriesR s ζ ^ p) *
              PowerSeries.coeff ab.2 (UXSeriesR s ζ) =
          ∑ ij ∈ Finset.antidiagonal k,
            ((raneyCoeff s (p : ℤ) ij.1 : ℝ) * ζ ^ ij.1) *
              ((raneyCoeff s 1 ij.2 : ℝ) * ζ ^ ij.2) := by
        refine (Finset.sum_subset (s₁ := (Finset.antidiagonal k).image
            (fun ij : ℕ × ℕ ↦ (s * ij.1, s * ij.2))) ?_ ?_).symm.trans ?_
        · intro ab hab
          simp only [Finset.mem_image, Finset.mem_antidiagonal] at hab ⊢
          rcases hab with ⟨ij, hij, rfl⟩
          dsimp only
          rw [← mul_add, hij]
        · intro ab hab hnot
          by_cases ha : s ∣ ab.1
          · by_cases hb : s ∣ ab.2
            · exfalso
              rcases ha with ⟨i, hi⟩
              rcases hb with ⟨j, hj⟩
              rw [Finset.mem_antidiagonal] at hab
              apply hnot
              refine Finset.mem_image.mpr ⟨(i, j), Finset.mem_antidiagonal.mpr ?_, by
                ext <;> simp [hi, hj]⟩
              have heq : s * (i + j) = s * k := by linarith
              exact Nat.eq_of_mul_eq_mul_left hs0 heq
            · simp [hb]
          · simp [ih, ha]
        · rw [Finset.sum_image]
          · refine Finset.sum_congr rfl fun ij _ ↦ ?_
            simp only [ih, coeff_UXSeriesR, dvd_mul_right, ↓reduceIte,
              Nat.mul_div_right _ hs0]
          · intro x _ y _ hxy
            ext
            · exact Nat.eq_of_mul_eq_mul_left hs0 (congrArg Prod.fst hxy)
            · exact Nat.eq_of_mul_eq_mul_left hs0 (congrArg Prod.snd hxy)
      rw [hsub]
      have hconv := congrArg (Int.cast (R := ℝ)) (raneyCoeff_mul_convolution s (p : ℤ) 1 k)
      push_cast at hconv
      calc
        ∑ ij ∈ Finset.antidiagonal k,
            ((raneyCoeff s (p : ℤ) ij.1 : ℝ) * ζ ^ ij.1) *
              ((raneyCoeff s 1 ij.2 : ℝ) * ζ ^ ij.2)
          = (∑ ij ∈ Finset.antidiagonal k,
              (raneyCoeff s (p : ℤ) ij.1 : ℝ) * (raneyCoeff s 1 ij.2 : ℝ)) * ζ ^ k := by
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun ij hij ↦ ?_
              rw [Finset.mem_antidiagonal] at hij
              rw [← hij, pow_add]
              ring
        _ = (raneyCoeff s ((p : ℤ) + 1) k : ℝ) * ζ ^ k := by rw [hconv]
        _ = (raneyCoeff s ((p + 1 : ℕ) : ℤ) k : ℝ) * ζ ^ k := by push_cast; rfl
    · simp only [hsn, ↓reduceIte]
      refine Finset.sum_eq_zero fun ab hab ↦ ?_
      rw [Finset.mem_antidiagonal] at hab
      by_cases ha : s ∣ ab.1
      · by_cases hb : s ∣ ab.2
        · exfalso; exact hsn (hab ▸ dvd_add ha hb)
        · simp [hb]
      · simp [ih, ha]

private theorem coeff_X_mul_UXSeriesR_pow {s : ℕ} (hs : 1 ≤ s) (ζ : ℝ) (p m : ℕ) :
    PowerSeries.coeff m ((PowerSeries.X * UXSeriesR s ζ) ^ p) =
      if p ≤ m ∧ s ∣ (m - p) then
        (raneyCoeff s (p : ℤ) ((m - p) / s) : ℝ) * ζ ^ ((m - p) / s)
      else 0 := by
  rw [mul_pow, PowerSeries.coeff_X_pow_mul']
  by_cases hpm : p ≤ m
  · simp only [hpm, true_and, ↓reduceIte, coeff_UXSeriesR_pow hs ζ p (m - p)]
  · simp only [hpm, false_and, ↓reduceIte]

private theorem mv_coeff_toMvPowerSeries_mul (f g : ℝ⟦X⟧) (m n : ℕ) :
    MvPowerSeries.coeff (Finsupp.single (0 : Fin 2) m + Finsupp.single (1 : Fin 2) n)
        (f.toMvPowerSeries (0 : Fin 2) * g.toMvPowerSeries (1 : Fin 2)) =
      PowerSeries.coeff m f * PowerSeries.coeff n g := by
  classical
  rw [MvPowerSeries.coeff_mul]
  let target : (Fin 2 →₀ ℕ) × (Fin 2 →₀ ℕ) := (Finsupp.single 0 m, Finsupp.single 1 n)
  refine (Finset.sum_eq_single target ?_ ?_).trans ?_
  · intro xy hxy hne
    rw [PowerSeries.coeff_toMvPowerSeries, PowerSeries.coeff_toMvPowerSeries]
    split_ifs with h0 h1
    · exfalso
      have hadd := Finset.mem_antidiagonal.mp hxy
      have hv0 := congrArg (fun d : Fin 2 →₀ ℕ ↦ d 0) hadd
      have hv1 := congrArg (fun d : Fin 2 →₀ ℕ ↦ d 1) hadd
      have hx0 : xy.1 0 = m := by
        rw [h0, h1] at hv0
        simpa using hv0
      have hx1 : xy.2 1 = n := by
        rw [h0, h1] at hv1
        simpa using hv1
      exact hne (Prod.ext (by rw [h0, hx0]) (by rw [h1, hx1]))
    · ring
    · ring
    · ring
  · intro hnot
    exfalso
    exact hnot (Finset.mem_antidiagonal.mpr rfl)
  · simp only [target, PowerSeries.coeff_toMvPowerSeries, ↓reduceIte,
      Finsupp.single_eq_same]

/-- The formal scale-invariant kernel series
$K(x, \bar{x}') = -\log\bigl(1 - x \bar{x}' U(x;\zeta) U(\bar{x}';\zeta)\bigr)$
in `MvPowerSeries (Fin 2) ℝ`, where variable `0` represents `x` and variable `1` represents
$\bar{x}'$. -/
noncomputable def kernelSeries (s : ℕ) (ζ : ℝ) : MvPowerSeries (Fin 2) ℝ :=
  -(PowerSeries.log ℝ).subst
    (-((PowerSeries.X * UXSeriesR s ζ).toMvPowerSeries (0 : Fin 2) *
      (PowerSeries.X * UXSeriesR s ζ).toMvPowerSeries (1 : Fin 2)))

private theorem hasSubst_neg_kernelProd (s : ℕ) (ζ : ℝ) :
    PowerSeries.HasSubst
      (-((PowerSeries.X * UXSeriesR s ζ).toMvPowerSeries (0 : Fin 2) *
        (PowerSeries.X * UXSeriesR s ζ).toMvPowerSeries (1 : Fin 2))) := by
  refine PowerSeries.HasSubst.of_constantCoeff_zero ?_
  simp only [map_neg, map_mul, ← MvPowerSeries.coeff_zero_eq_constantCoeff_apply,
    PowerSeries.coeff_toMvPowerSeries]
  split_ifs <;> simp

private theorem dvd_sub_of_modEq {s p m : ℕ} (hs : 1 ≤ s) (hpm : p ≤ m) (h : p ≡ m [MOD s]) :
    s ∣ m - p := by
  rcases Nat.modEq_iff_dvd.mp h with ⟨k, hk⟩
  have hs0 : (0 : ℤ) < s := by omega
  have hk0 : 0 ≤ k := by nlinarith [show (0 : ℤ) ≤ (m : ℤ) - p by omega]
  refine ⟨k.toNat, ?_⟩
  zify [hpm]
  rw [Int.toNat_of_nonneg hk0]
  exact hk

private theorem modEq_of_dvd_sub {s p m : ℕ} (hpm : p ≤ m) (hdvd : s ∣ m - p) :
    p ≡ m [MOD s] := by
  rcases hdvd with ⟨k, hk⟩
  rw [Nat.modEq_iff_dvd]
  refine ⟨(k : ℤ), ?_⟩
  zify [hpm] at hk
  exact hk

/-- **Kernel coefficient expansion (`\label{prop:kernel-coeff}`, `\eqref{eq:kernel-coeff}`):**
$[x^m][\bar{x}'^n] K(x,\bar{x}') = \sum_{1 \le p \le \min m n,\; p \equiv m \pmod s}
\frac{1}{p} R_{s,p}((m-p)/s) R_{s,p}((n-p)/s) \zeta^{(m-p)/s + (n-p)/s}$ when
`m ≡ n [MOD s]`, and `0` otherwise. -/
theorem kernelSeries_coeff_eq_zero_of_not_modEq {s : ℕ} (hs : 1 ≤ s) (ζ : ℝ) {m n : ℕ}
    (hmn : ¬ m ≡ n [MOD s]) :
    MvPowerSeries.coeff (Finsupp.single 0 m + Finsupp.single 1 n) (kernelSeries s ζ) = 0 := by
  rw [kernelSeries, map_neg, PowerSeries.coeff_subst (hasSubst_neg_kernelProd s ζ)]
  refine neg_eq_zero.mpr (finsum_eq_zero_of_forall_eq_zero fun p ↦ ?_)
  rcases eq_or_ne p 0 with rfl | hp
  · simp only [smul_eq_mul, PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.constantCoeff_log,
      zero_mul]
  · have hC : (-1 : MvPowerSeries (Fin 2) ℝ) ^ p = MvPowerSeries.C ((-1 : ℝ) ^ p) := by simp
    rw [smul_eq_mul, neg_pow, hC, MvPowerSeries.coeff_C_mul, mul_pow,
      ← map_pow, ← map_pow, mv_coeff_toMvPowerSeries_mul, coeff_X_mul_UXSeriesR_pow hs,
      coeff_X_mul_UXSeriesR_pow hs]
    split_ifs with hm hn
    · exfalso
      exact hmn ((modEq_of_dvd_sub hm.1 hm.2).symm.trans (modEq_of_dvd_sub hn.1 hn.2))
    · ring
    · ring
    · ring

/-- Explicit finite-sum formula for `[x^m][\bar{x}'^n] K(x,\bar{x}')` when `m ≡ n [MOD s]`
(`\label{prop:kernel-coeff}`, `\eqref{eq:kernel-coeff}`). -/
theorem kernelSeries_coeff_eq {s : ℕ} (hs : 1 ≤ s) (ζ : ℝ) {m n : ℕ} (hmn : m ≡ n [MOD s]) :
    MvPowerSeries.coeff (Finsupp.single 0 m + Finsupp.single 1 n) (kernelSeries s ζ) =
      ∑ p ∈ (Finset.Icc 1 (min m n)).filter (fun p ↦ p ≡ m [MOD s]),
        (1 / (p : ℝ)) * (raneyCoeff s (p : ℤ) ((m - p) / s) : ℝ) *
          (raneyCoeff s (p : ℤ) ((n - p) / s) : ℝ) *
          ζ ^ ((m - p) / s + (n - p) / s) := by
  rw [kernelSeries, map_neg, PowerSeries.coeff_subst (hasSubst_neg_kernelProd s ζ)]
  let f : ℕ → ℝ := fun p ↦
    PowerSeries.coeff p (PowerSeries.log ℝ) •
      MvPowerSeries.coeff (Finsupp.single (0 : Fin 2) m + Finsupp.single (1 : Fin 2) n)
        ((-((PowerSeries.X * UXSeriesR s ζ).toMvPowerSeries (0 : Fin 2) *
          (PowerSeries.X * UXSeriesR s ζ).toMvPowerSeries (1 : Fin 2))) ^ p)
  have hsupp : Function.support f ⊆ Finset.Icc 1 (min m n) := by
    intro p hp
    rw [Function.mem_support] at hp
    rcases eq_or_ne p 0 with rfl | hp0
    · exfalso; apply hp; simp [f]
    · have hpow :
          MvPowerSeries.coeff (Finsupp.single (0 : Fin 2) m + Finsupp.single (1 : Fin 2) n)
            ((-((PowerSeries.X * UXSeriesR s ζ).toMvPowerSeries (0 : Fin 2) *
              (PowerSeries.X * UXSeriesR s ζ).toMvPowerSeries (1 : Fin 2))) ^ p) ≠ 0 := by
        intro hz
        apply hp
        dsimp only [f]
        rw [hz, smul_zero]
      have hC : (-1 : MvPowerSeries (Fin 2) ℝ) ^ p = MvPowerSeries.C ((-1 : ℝ) ^ p) := by simp
      rw [neg_pow, hC, MvPowerSeries.coeff_C_mul, mul_pow, ← map_pow, ← map_pow,
        mv_coeff_toMvPowerSeries_mul, coeff_X_mul_UXSeriesR_pow hs,
        coeff_X_mul_UXSeriesR_pow hs] at hpow
      have hm : p ≤ m := by
        by_contra hlt
        exact hpow (by split_ifs with h1 <;> [exact absurd h1.1 hlt; ring; ring; ring])
      have hn : p ≤ n := by
        by_contra hlt
        exact hpow (by split_ifs with h1 h2 <;> [exact absurd h2.1 hlt; ring; ring; ring])
      exact Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨Nat.one_le_iff_ne_zero.mpr hp0, le_min hm hn⟩)
  change -finsum f = _
  have hpart := Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 (min m n))
    (fun p ↦ p ≡ m [MOD s]) (fun p ↦ -f p)
  have hzero :
      ∑ p ∈ (Finset.Icc 1 (min m n)).filter (fun p ↦ ¬ p ≡ m [MOD s]), -f p = 0 := by
    refine Finset.sum_eq_zero fun p hp ↦ ?_
    rw [Finset.mem_filter, Finset.mem_Icc] at hp
    have hC : (-1 : MvPowerSeries (Fin 2) ℝ) ^ p = MvPowerSeries.C ((-1 : ℝ) ^ p) := by simp
    dsimp only [f]
    rw [smul_eq_mul, neg_pow, hC, MvPowerSeries.coeff_C_mul, mul_pow, ← map_pow,
      ← map_pow, mv_coeff_toMvPowerSeries_mul, coeff_X_mul_UXSeriesR_pow hs]
    have hnot : ¬ (p ≤ m ∧ s ∣ m - p) := fun h ↦ hp.2 (modEq_of_dvd_sub h.1 h.2)
    simp only [hnot, ↓reduceIte]
    ring
  rw [finsum_eq_sum_of_support_subset f hsupp, ← Finset.sum_neg_distrib, ← hpart, hzero,
    add_zero]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  rw [Finset.mem_filter, Finset.mem_Icc] at hp
  have hp1 : 1 ≤ p := hp.1.1
  have hpm : p ≤ m := hp.1.2.trans (min_le_left m n)
  have hpn : p ≤ n := hp.1.2.trans (min_le_right m n)
  have hdiv_m : s ∣ m - p := dvd_sub_of_modEq hs hpm hp.2
  have hdiv_n : s ∣ n - p := dvd_sub_of_modEq hs hpn (hp.2.trans hmn)
  have hC : (-1 : MvPowerSeries (Fin 2) ℝ) ^ p = MvPowerSeries.C ((-1 : ℝ) ^ p) := by simp
  dsimp only [f]
  have hp0 : p ≠ 0 := by omega
  rw [smul_eq_mul, neg_pow, hC, MvPowerSeries.coeff_C_mul, PowerSeries.coeff_log, mul_pow,
    ← map_pow, ← map_pow, mv_coeff_toMvPowerSeries_mul, coeff_X_mul_UXSeriesR_pow hs,
    coeff_X_mul_UXSeriesR_pow hs]
  simp only [hp0, hpm, hdiv_m, hpn, hdiv_n, and_self, ↓reduceIte, eq_ratCast, Rat.cast_div,
    Rat.cast_pow, Rat.cast_neg, Rat.cast_one, Rat.cast_natCast]
  have hsign : -((-1 : ℝ) ^ (p + 1) * (-1 : ℝ) ^ p) = 1 := by
    rw [← pow_add]
    have hpow1 : (-1 : ℝ) ^ (p + 1 + p) = (-1 : ℝ) ^ (2 * p + 1) := by ring_nf
    rw [hpow1, pow_add, pow_mul]
    norm_num
  calc
    -((-1 : ℝ) ^ (p + 1) / (p : ℝ) * ((-1 : ℝ) ^ p *
        ((raneyCoeff s (p : ℤ) ((m - p) / s) : ℝ) * ζ ^ ((m - p) / s) *
          ((raneyCoeff s (p : ℤ) ((n - p) / s) : ℝ) * ζ ^ ((n - p) / s)))))
      = (-((-1 : ℝ) ^ (p + 1) * (-1 : ℝ) ^ p)) * (1 / (p : ℝ)) *
          (raneyCoeff s (p : ℤ) ((m - p) / s) : ℝ) *
          (raneyCoeff s (p : ℤ) ((n - p) / s) : ℝ) *
          (ζ ^ ((m - p) / s) * ζ ^ ((n - p) / s)) := by ring
    _ = (1 / (p : ℝ)) * (raneyCoeff s (p : ℤ) ((m - p) / s) : ℝ) *
          (raneyCoeff s (p : ℤ) ((n - p) / s) : ℝ) *
          ζ ^ ((m - p) / s + (n - p) / s) := by rw [hsign, one_mul, pow_add]

/-- Analytic logarithmic series expansion `\eqref{eq:log-series}` on the subcritical domain. -/
theorem kernelComplex_hasSum (s : ℕ) (ζ : ℂ) {x x' : ℂ}
    (hx : ‖x * star x' * UFunc s (ζ * x ^ s) * star (UFunc s (ζ * x' ^ s))‖ < 1) :
    HasSum
      (fun p : ℕ ↦ (1 / ((p + 1 : ℕ) : ℂ)) *
        (x ^ (p + 1) * (star x') ^ (p + 1) * UFunc s (ζ * x ^ s) ^ (p + 1) *
          star (UFunc s (ζ * x' ^ s)) ^ (p + 1)))
      (-Complex.log (1 - x * star x' * UFunc s (ζ * x ^ s) * star (UFunc s (ζ * x' ^ s)))) := by
  have hlog := Complex.hasSum_taylorSeries_neg_log' hx
  refine hlog.congr_fun fun p ↦ ?_
  push_cast
  ring

/-- **Scale-invariant Hessian (`\label{def:Hessian}`, `\eqref{eq:H-def}`):**
$H_{mn} := mn [x^m][\bar{x}'^n] K(x,\bar{x}')$. -/
noncomputable def scaleInvariantHessian (s : ℕ) (ζ : ℝ) (m n : ℕ) : ℝ :=
  (m : ℝ) * (n : ℝ) *
    MvPowerSeries.coeff (Finsupp.single 0 m + Finsupp.single 1 n) (kernelSeries s ζ)

/-- Unfolding identity for `scaleInvariantHessian`. -/
theorem scaleInvariantHessian_def (s : ℕ) (ζ : ℝ) (m n : ℕ) :
    scaleInvariantHessian s ζ m n =
      (m : ℝ) * (n : ℝ) *
        MvPowerSeries.coeff (Finsupp.single 0 m + Finsupp.single 1 n) (kernelSeries s ζ) :=
  rfl

/-- `scaleInvariantHessian s ζ` vanishes unless `m ≡ n [MOD s]` (`\label{prop:kernel-coeff}`). -/
theorem scaleInvariantHessian_eq_zero_of_not_modEq {s : ℕ} (hs : 1 ≤ s) (ζ : ℝ) {m n : ℕ}
    (hmn : ¬ m ≡ n [MOD s]) : scaleInvariantHessian s ζ m n = 0 := by
  rw [scaleInvariantHessian_def, kernelSeries_coeff_eq_zero_of_not_modEq hs ζ hmn, mul_zero]

/-- Explicit expansion of `scaleInvariantHessian s ζ m n` when `m ≡ n [MOD s]`
(`\label{prop:kernel-coeff}`). -/
theorem scaleInvariantHessian_eq {s : ℕ} (hs : 1 ≤ s) (ζ : ℝ) {m n : ℕ} (hmn : m ≡ n [MOD s]) :
    scaleInvariantHessian s ζ m n =
      (m : ℝ) * (n : ℝ) *
        ∑ p ∈ (Finset.Icc 1 (min m n)).filter (fun p ↦ p ≡ m [MOD s]),
          (1 / (p : ℝ)) * (raneyCoeff s (p : ℤ) ((m - p) / s) : ℝ) *
            (raneyCoeff s (p : ℤ) ((n - p) / s) : ℝ) *
            ζ ^ ((m - p) / s + (n - p) / s) := by
  rw [scaleInvariantHessian_def, kernelSeries_coeff_eq hs ζ hmn]

/-- Symmetry of the real matrix entries `H_{mn} = H_{nm}`. -/
theorem scaleInvariantHessian_symm {s : ℕ} (hs : 1 ≤ s) (ζ : ℝ) (m n : ℕ) :
    scaleInvariantHessian s ζ m n = scaleInvariantHessian s ζ n m := by
  by_cases hmn : m ≡ n [MOD s]
  · rw [scaleInvariantHessian_eq hs ζ hmn, scaleInvariantHessian_eq hs ζ hmn.symm,
      mul_comm (m : ℝ) n]
    congr 1
    rw [min_comm]
    refine Finset.sum_congr (Finset.filter_congr fun p _ ↦
        ⟨fun h ↦ h.trans hmn, fun h ↦ h.trans hmn.symm⟩) fun p _ ↦ ?_
    rw [add_comm ((m - p) / s) ((n - p) / s)]
    ring
  · have hnm : ¬ n ≡ m [MOD s] := fun h ↦ hmn h.symm
    rw [scaleInvariantHessian_eq_zero_of_not_modEq hs ζ hmn,
      scaleInvariantHessian_eq_zero_of_not_modEq hs ζ hnm]

end KernelAndHessian

section BlockAndGram

/-! ### Sectorial block decomposition (`\label{cor:block-decomp}`) and Gram form
(`\label{prop:gram}`) -/

/-- Sector index correspondence $p_j = q + j s$ mapping `j ∈ ℕ₀` into the `q`-th block
(`1 ≤ q ≤ s`). -/
def blockIndex (s q j : ℕ) : ℕ :=
  q + j * s

/-- Unfolding identity for `blockIndex`. -/
theorem blockIndex_def (s q j : ℕ) : blockIndex s q j = q + j * s :=
  rfl

theorem blockIndex_pos (s : ℕ) {q : ℕ} (hq : 1 ≤ q) (j : ℕ) : 1 ≤ blockIndex s q j := by
  rw [blockIndex_def]; omega

theorem blockIndex_modEq (s q j : ℕ) : blockIndex s q j ≡ q [MOD s] := by
  rw [blockIndex_def, Nat.modEq_iff_dvd]
  exact ⟨-(j : ℤ), by push_cast; ring⟩

theorem blockIndex_inj {s q₁ q₂ j₁ j₂ : ℕ} (hq₁ : 1 ≤ q₁) (hq₁' : q₁ ≤ s)
    (hq₂ : 1 ≤ q₂) (hq₂' : q₂ ≤ s) (heq : blockIndex s q₁ j₁ = blockIndex s q₂ j₂) :
    q₁ = q₂ ∧ j₁ = j₂ := by
  rw [blockIndex_def, blockIndex_def] at heq
  have h1 : (q₁ + j₁ * s - 1) % s = (q₁ - 1 + j₁ * s) % s := by congr 1; omega
  have h2 : (q₂ + j₂ * s - 1) % s = (q₂ - 1 + j₂ * s) % s := by congr 1; omega
  have hs0 : 0 < s := by omega
  have hq : q₁ = q₂ := by
    have hm := congrArg (fun k ↦ (k - 1) % s) heq
    rw [h1, h2, Nat.add_mul_mod_self_right, Nat.add_mul_mod_self_right,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hm
    omega
  subst hq
  have hj : j₁ * s = j₂ * s := by omega
  exact ⟨rfl, Nat.eq_of_mul_eq_mul_right hs0 hj⟩

/-- Unique sector-block decomposition of every positive mode `m ≥ 1`. -/
theorem existsUnique_blockIndex {s : ℕ} (hs : 1 ≤ s) {m : ℕ} (hm : 1 ≤ m) :
    ∃! qj : ℕ × ℕ, (1 ≤ qj.1 ∧ qj.1 ≤ s) ∧ blockIndex s qj.1 qj.2 = m := by
  refine ⟨((m - 1) % s + 1, (m - 1) / s), ⟨⟨by omega, by
      have := Nat.mod_lt (m - 1) hs
      omega⟩, ?_⟩, ?_⟩
  · rw [blockIndex_def]
    dsimp only
    have hdiv := Nat.div_add_mod (m - 1) s
    rw [mul_comm s ((m - 1) / s)] at hdiv
    omega
  · rintro ⟨q, j⟩ ⟨⟨hq1, hqs⟩, heq⟩
    have hmod := Nat.mod_lt (m - 1) hs
    have hq1' : 1 ≤ (m - 1) % s + 1 := by omega
    have hqs' : (m - 1) % s + 1 ≤ s := by omega
    have heq' : blockIndex s ((m - 1) % s + 1) ((m - 1) / s) = m := by
      rw [blockIndex_def]
      have hdiv := Nat.div_add_mod (m - 1) s
      rw [mul_comm s ((m - 1) / s)] at hdiv
      omega
    obtain ⟨rfl, rfl⟩ := blockIndex_inj hq1 hqs hq1' hqs' (heq.trans heq'.symm)
    rfl

/-- Matrix entry of the `q`-th Hessian block (`\label{cor:block-decomp}`, `\eqref{eq:block-entry}`):
$H^{(q)}_{j_1 j_2} = H_{q + j_1 s,\, q + j_2 s}$. -/
noncomputable def hessianBlock (s q : ℕ) (ζ : ℝ) (j₁ j₂ : ℕ) : ℝ :=
  scaleInvariantHessian s ζ (blockIndex s q j₁) (blockIndex s q j₂)

/-- Off-block entries between distinct sectors `q₁ ≠ q₂` (`1 ≤ q₁, q₂ ≤ s`) vanish. -/
theorem scaleInvariantHessian_block_offdiag_eq_zero {s q₁ q₂ : ℕ} (hq₁ : 1 ≤ q₁) (hq₁' : q₁ ≤ s)
    (hq₂ : 1 ≤ q₂) (hq₂' : q₂ ≤ s) (hne : q₁ ≠ q₂) (ζ : ℝ) (j₁ j₂ : ℕ) :
    scaleInvariantHessian s ζ (blockIndex s q₁ j₁) (blockIndex s q₂ j₂) = 0 := by
  refine scaleInvariantHessian_eq_zero_of_not_modEq (by omega) ζ fun hmod ↦ hne ?_
  have hqmod : q₁ ≡ q₂ [MOD s] :=
    (blockIndex_modEq s q₁ j₁).symm.trans (hmod.trans (blockIndex_modEq s q₂ j₂))
  rw [Nat.modEq_iff_dvd] at hqmod
  rcases hqmod with ⟨k, hk⟩
  have hzero : k = 0 := by
    by_contra hk0
    rcases Int.lt_trichotomy k 0 with hlt | rfl | hgt
    · have : (s : ℤ) * k ≤ -(s : ℤ) := by nlinarith
      omega
    · exact hk0 rfl
    · have : (s : ℤ) ≤ (s : ℤ) * k := by nlinarith
      omega
  subst hzero
  simp only [mul_zero, sub_eq_zero] at hk
  omega

/-- **Block direct-sum decomposition (`\label{cor:block-decomp}`, `\eqref{eq:block-decomp}`):**
the quadratic form of `scaleInvariantHessian s ζ` on any finitely supported sequence supported on
`ℕ \ {0}` splits orthogonally across the `s` blocks $H^{(1)} \oplus \cdots \oplus H^{(s)}$. -/
theorem scaleInvariantHessian_block_quadForm {s : ℕ} (hs : 1 ≤ s) (ζ : ℝ) (c : ℕ →₀ ℂ)
    (hc0 : c 0 = 0) :
    (∑ m ∈ c.support, ∑ n ∈ c.support,
        star (c m) * (scaleInvariantHessian s ζ m n : ℂ) * c n) =
      ∑ q ∈ Finset.Icc 1 s, ∑' j₁ : ℕ, ∑' j₂ : ℕ,
        star (c (blockIndex s q j₁)) * (hessianBlock s q ζ j₁ j₂ : ℂ) *
          c (blockIndex s q j₂) := by
  classical
  let N : ℕ := c.support.sup id + 1
  have hc_ge : ∀ m : ℕ, N ≤ m → c m = 0 := fun m hm ↦
    Finsupp.notMem_support_iff.mp fun hmem ↦ by
      have hle : m ≤ c.support.sup id := Finset.le_sup (f := id) hmem
      omega
  have htsum_eq : ∀ q ∈ Finset.Icc 1 s,
      (∑' j₁ : ℕ, ∑' j₂ : ℕ,
        star (c (blockIndex s q j₁)) * (hessianBlock s q ζ j₁ j₂ : ℂ) *
          c (blockIndex s q j₂)) =
        ∑ j₁ ∈ Finset.range N, ∑ j₂ ∈ Finset.range N,
          star (c (blockIndex s q j₁)) * (hessianBlock s q ζ j₁ j₂ : ℂ) *
            c (blockIndex s q j₂) := by
    intro q hq
    have hq1 : 1 ≤ q := (Finset.mem_Icc.mp hq).1
    have hinner : ∀ j₁ : ℕ,
        (∑' j₂ : ℕ, star (c (blockIndex s q j₁)) * (hessianBlock s q ζ j₁ j₂ : ℂ) *
          c (blockIndex s q j₂)) =
        ∑ j₂ ∈ Finset.range N, star (c (blockIndex s q j₁)) *
          (hessianBlock s q ζ j₁ j₂ : ℂ) * c (blockIndex s q j₂) := by
      intro j₁
      refine tsum_eq_sum fun j₂ hj₂ ↦ ?_
      have hj2 : N ≤ j₂ := Finset.mem_range.not.mp hj₂ |> not_lt.mp
      have hidx : N ≤ blockIndex s q j₂ := by
        rw [blockIndex_def]; nlinarith
      rw [hc_ge _ hidx, mul_zero]
    simp_rw [hinner]
    refine tsum_eq_sum fun j₁ hj₁ ↦ ?_
    have hj1 : N ≤ j₁ := Finset.mem_range.not.mp hj₁ |> not_lt.mp
    have hidx : N ≤ blockIndex s q j₁ := by
      rw [blockIndex_def]; nlinarith
    simp [hc_ge _ hidx]
  rw [Finset.sum_congr rfl htsum_eq]
  let emb : ℕ → (ℕ ↪ ℕ) := fun q ↦ ⟨fun j ↦ blockIndex s q j, fun j₁ j₂ h ↦ by
    dsimp only at h
    rw [blockIndex_def, blockIndex_def] at h
    exact Nat.eq_of_mul_eq_mul_right hs (by omega)⟩
  let B : Finset ℕ := (Finset.Icc 1 s).biUnion fun q ↦ (Finset.range N).map (emb q)
  have hbox : B ⊇ c.support := by
    intro m hm
    have hm1 : 1 ≤ m := by
      rcases Nat.eq_zero_or_pos m with rfl | hpos
      · exact False.elim (Finsupp.mem_support_iff.mp hm hc0)
      · exact hpos
    have hm_lt : m < N := Nat.lt_succ_of_le (Finset.le_sup (f := id) hm)
    let q := (m - 1) % s + 1
    let j := (m - 1) / s
    have hq_mem : q ∈ Finset.Icc 1 s := Finset.mem_Icc.mpr ⟨by omega, by
      have := Nat.mod_lt (m - 1) hs; omega⟩
    have hj_lt : j < N := (Nat.div_le_self (m - 1) s).trans_lt (by omega)
    refine Finset.mem_biUnion.mpr
      ⟨q, hq_mem, Finset.mem_map.mpr ⟨j, Finset.mem_range.mpr hj_lt, ?_⟩⟩
    simp only [emb, Function.Embedding.coeFn_mk, blockIndex_def, q, j]
    have hdiv := Nat.div_add_mod (m - 1) s
    rw [mul_comm s ((m - 1) / s)] at hdiv
    omega
  have hsum_lhs : (∑ m ∈ c.support, ∑ n ∈ c.support,
      star (c m) * (scaleInvariantHessian s ζ m n : ℂ) * c n) =
      ∑ m ∈ B, ∑ n ∈ B, star (c m) * (scaleInvariantHessian s ζ m n : ℂ) * c n := by
    refine Finset.sum_subset_zero_on_sdiff hbox (fun n hn ↦ ?_) (fun m _ ↦ ?_)
    · refine Finset.sum_eq_zero fun m _ ↦ ?_
      have h0 : c n = 0 := Finsupp.notMem_support_iff.mp (Finset.mem_sdiff.mp hn).2
      rw [h0, star_zero, zero_mul, zero_mul]
    · refine Finset.sum_subset_zero_on_sdiff hbox (fun n hn ↦ ?_) (fun n _ ↦ rfl)
      have h0 : c n = 0 := Finsupp.notMem_support_iff.mp (Finset.mem_sdiff.mp hn).2
      rw [h0, mul_zero]
  rw [hsum_lhs]
  have hB_sum : ∀ f : ℕ → ℂ, ∑ m ∈ B, f m =
      ∑ q ∈ Finset.Icc 1 s, ∑ j ∈ Finset.range N, f (blockIndex s q j) := by
    intro f
    dsimp only [B]
    rw [Finset.sum_biUnion]
    · refine Finset.sum_congr rfl fun q _ ↦ ?_
      rw [Finset.sum_map]
      rfl
    · intro q₁ hq₁ q₂ hq₂ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro m hm₁ hm₂
      rcases Finset.mem_map.mp hm₁ with ⟨j₁, _, rfl⟩
      rcases Finset.mem_map.mp hm₂ with ⟨j₂, _, heq⟩
      have h1 := Finset.mem_Icc.mp hq₁
      have h2 := Finset.mem_Icc.mp hq₂
      exact hne (blockIndex_inj h2.1 h2.2 h1.1 h1.2 heq).1.symm
  rw [hB_sum]
  refine Finset.sum_congr rfl fun q₁ hq₁ ↦ ?_
  rw [Finset.sum_congr rfl fun j₁ _ ↦ hB_sum _]
  rw [Finset.sum_comm]
  rw [Finset.sum_eq_single q₁]
  · simp only [hessianBlock]
  · intro q₂ hq₂ hne
    refine Finset.sum_eq_zero fun j₂ _ ↦ Finset.sum_eq_zero fun j₁ _ ↦ ?_
    have h1 := Finset.mem_Icc.mp hq₁
    have h2 := Finset.mem_Icc.mp hq₂
    rw [scaleInvariantHessian_block_offdiag_eq_zero h1.1 h1.2 h2.1 h2.2 hne.symm,
      Complex.ofReal_zero, mul_zero, zero_mul]
  · intro hnot; exact False.elim (hnot hq₁)

/-- **Gram vector `\eqref{eq:gram-vector}` (`\label{prop:gram}`):**
$v^{(p)}_m = \frac{m}{\sqrt{p}} R_{s,p}(k) \zeta^k$ if $m = p + k s$ ($k \ge 0$), and $0$
otherwise. -/
noncomputable def gramVec (s p : ℕ) (ζ : ℝ) (m : ℕ) : ℝ :=
  if 1 ≤ p ∧ p ≤ m ∧ s ∣ (m - p) then
    (m : ℝ) / Real.sqrt p * (raneyCoeff s (p : ℤ) ((m - p) / s) : ℝ) * ζ ^ ((m - p) / s)
  else 0

theorem gramVec_def (s p : ℕ) (ζ : ℝ) (m : ℕ) :
    gramVec s p ζ m =
      if 1 ≤ p ∧ p ≤ m ∧ s ∣ (m - p) then
        (m : ℝ) / Real.sqrt p * (raneyCoeff s (p : ℤ) ((m - p) / s) : ℝ) * ζ ^ ((m - p) / s)
      else 0 :=
  rfl

/-- Exact value of `gramVec` at `p + k * s` (`1 ≤ s`, `1 ≤ p`). -/
theorem gramVec_blockIndex {s p : ℕ} (hs : 1 ≤ s) (hp : 1 ≤ p) (ζ : ℝ) (k : ℕ) :
    gramVec s p ζ (p + k * s) =
      ((p + k * s : ℕ) : ℝ) / Real.sqrt p * (raneyCoeff s (p : ℤ) k : ℝ) * ζ ^ k := by
  have hdiv : s ∣ p + k * s - p := ⟨k, by rw [Nat.add_sub_cancel_left]; ring⟩
  rw [gramVec]
  simp only [hp, Nat.le_add_right, hdiv, and_self, ↓reduceIte]
  have hsub : p + k * s - p = k * s := by omega
  rw [hsub, Nat.mul_div_left k hs]

/-- **Gram representation (`\label{prop:gram}`, `\eqref{eq:gram-rep}`):**
$H_{mn} = \sum_{p=1}^{\infty} v^{(p)}_m v^{(p)}_n$ (with finitely many nonzero terms). -/
theorem scaleInvariantHessian_eq_sum_gramVec {s : ℕ} (hs : 1 ≤ s) (ζ : ℝ) (m n : ℕ) :
    scaleInvariantHessian s ζ m n =
      ∑ p ∈ Finset.Icc 1 (min m n), gramVec s p ζ m * gramVec s p ζ n := by
  by_cases hmn : m ≡ n [MOD s]
  · rw [scaleInvariantHessian_eq hs ζ hmn, Finset.mul_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    rw [Finset.mem_Icc] at hp
    by_cases hpmod : p ≡ m [MOD s]
    · simp only [hpmod, ↓reduceIte]
      have hp1 : 1 ≤ p := hp.1
      have hpm : p ≤ m := hp.2.trans (min_le_left m n)
      have hpn : p ≤ n := hp.2.trans (min_le_right m n)
      have hdiv_m : s ∣ m - p := dvd_sub_of_modEq hs hpm hpmod
      have hdiv_n : s ∣ n - p := dvd_sub_of_modEq hs hpn (hpmod.trans hmn)
      rw [gramVec, gramVec]
      simp only [hp1, hpm, hdiv_m, hpn, hdiv_n, and_self, ↓reduceIte]
      have hsq : Real.sqrt p * Real.sqrt p = (p : ℝ) :=
        Real.mul_self_sqrt (Nat.cast_nonneg p)
      have hp0 : (p : ℝ) ≠ 0 := by positivity
      have hsq0 : Real.sqrt p ≠ 0 := Real.sqrt_ne_zero'.mpr (by positivity)
      rw [pow_add]
      calc
        (m : ℝ) * (n : ℝ) * ((1 / (p : ℝ)) * (raneyCoeff s (p : ℤ) ((m - p) / s) : ℝ) *
            (raneyCoeff s (p : ℤ) ((n - p) / s) : ℝ) *
            (ζ ^ ((m - p) / s) * ζ ^ ((n - p) / s)))
          = ((m : ℝ) * (n : ℝ) / (Real.sqrt p * Real.sqrt p)) *
              (raneyCoeff s (p : ℤ) ((m - p) / s) : ℝ) *
              (raneyCoeff s (p : ℤ) ((n - p) / s) : ℝ) *
              (ζ ^ ((m - p) / s) * ζ ^ ((n - p) / s)) := by rw [hsq]; ring
        _ = ((m : ℝ) / Real.sqrt p * (raneyCoeff s (p : ℤ) ((m - p) / s) : ℝ) *
              ζ ^ ((m - p) / s)) *
            ((n : ℝ) / Real.sqrt p * (raneyCoeff s (p : ℤ) ((n - p) / s) : ℝ) *
              ζ ^ ((n - p) / s)) := by field_simp [hsq0]
    · simp only [hpmod, ↓reduceIte]
      have hnot : ¬ (1 ≤ p ∧ p ≤ m ∧ s ∣ m - p) :=
        fun h ↦ hpmod (modEq_of_dvd_sub h.2.1 h.2.2)
      simp only [gramVec, hnot, ↓reduceIte, zero_mul]
  · rw [scaleInvariantHessian_eq_zero_of_not_modEq hs ζ hmn]
    symm
    refine Finset.sum_eq_zero fun p _ ↦ ?_
    by_cases hm : 1 ≤ p ∧ p ≤ m ∧ s ∣ m - p
    · by_cases hn : 1 ≤ p ∧ p ≤ n ∧ s ∣ n - p
      · exfalso
        exact hmn ((modEq_of_dvd_sub hm.2.1 hm.2.2).symm.trans
          (modEq_of_dvd_sub hn.2.1 hn.2.2))
      · simp only [gramVec, hn, ↓reduceIte, mul_zero]
    · simp only [gramVec, hm, ↓reduceIte, zero_mul]

/-- Infinite-series Gram representation $H_{mn} = \sum_{p=0}^{\infty} v^{(p)}_m v^{(p)}_n$
(`\label{prop:gram}`, `\eqref{eq:gram-rep}`). -/
theorem scaleInvariantHessian_eq_tsum_gramVec {s : ℕ} (hs : 1 ≤ s) (ζ : ℝ) (m n : ℕ) :
    scaleInvariantHessian s ζ m n = ∑' p : ℕ, gramVec s p ζ m * gramVec s p ζ n := by
  rw [scaleInvariantHessian_eq_sum_gramVec hs ζ m n]
  refine (tsum_eq_sum fun p hp ↦ ?_).symm
  simp only [Finset.mem_Icc, not_and_or, not_le] at hp
  rcases hp with h0 | hgt
  · have hnot : ¬ (1 ≤ p ∧ p ≤ m ∧ s ∣ m - p) := by omega
    simp only [gramVec, hnot, ↓reduceIte, zero_mul]
  · rcases min_lt_iff.mp hgt with hm | hn
    · have hnot : ¬ (1 ≤ p ∧ p ≤ m ∧ s ∣ m - p) := by omega
      simp only [gramVec, hnot, ↓reduceIte, zero_mul]
    · have hnot : ¬ (1 ≤ p ∧ p ≤ n ∧ s ∣ n - p) := by omega
      simp only [gramVec, hnot, ↓reduceIte, mul_zero]

/-- Positive semidefiniteness of the scale-invariant Hessian quadratic form on finitely supported
sequences (`\label{prop:gram}`). -/
theorem scaleInvariantHessian_quadForm_nonneg {s : ℕ} (hs : 1 ≤ s) (ζ : ℝ) (c : ℕ →₀ ℂ) :
    0 ≤ (∑ m ∈ c.support, ∑ n ∈ c.support,
      star (c m) * (scaleInvariantHessian s ζ m n : ℂ) * c n).re := by
  let M : ℕ := c.support.sup id
  have hrow : ∀ m n : ℕ, m ∈ c.support → n ∈ c.support →
      (scaleInvariantHessian s ζ m n : ℂ) =
        ∑ p ∈ Finset.Icc 1 M, (gramVec s p ζ m : ℂ) * (gramVec s p ζ n : ℂ) := by
    intro m n hm hn
    rw [scaleInvariantHessian_eq_sum_gramVec hs ζ m n]
    push_cast
    refine Finset.sum_subset (fun p hp ↦ Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hp).1,
      (Finset.mem_Icc.mp hp).2.trans ((min_le_left m n).trans (Finset.le_sup (f := id) hm))⟩)
      fun p hp hpnot ↦ ?_
    simp only [Finset.mem_Icc, not_and_or, not_le] at hpnot
    rcases hpnot with h0 | hgt
    · have hnot : ¬ (1 ≤ p ∧ p ≤ m ∧ s ∣ m - p) := by omega
      simp only [gramVec, hnot, ↓reduceIte, Complex.ofReal_zero, zero_mul]
    · rcases min_lt_iff.mp hgt with hm' | hn'
      · have hnot : ¬ (1 ≤ p ∧ p ≤ m ∧ s ∣ m - p) := by omega
        simp only [gramVec, hnot, ↓reduceIte, Complex.ofReal_zero, zero_mul]
      · have hnot : ¬ (1 ≤ p ∧ p ≤ n ∧ s ∣ n - p) := by omega
        simp only [gramVec, hnot, ↓reduceIte, Complex.ofReal_zero, mul_zero]
  have hsum : (∑ m ∈ c.support, ∑ n ∈ c.support,
        star (c m) * (scaleInvariantHessian s ζ m n : ℂ) * c n) =
      ∑ p ∈ Finset.Icc 1 M,
        (∑ m ∈ c.support, star (c m) * (gramVec s p ζ m : ℂ)) *
          (∑ n ∈ c.support, (gramVec s p ζ n : ℂ) * c n) := by
    calc
      (∑ m ∈ c.support, ∑ n ∈ c.support,
          star (c m) * (scaleInvariantHessian s ζ m n : ℂ) * c n)
        = ∑ m ∈ c.support, ∑ n ∈ c.support, ∑ p ∈ Finset.Icc 1 M,
            star (c m) * ((gramVec s p ζ m : ℂ) * (gramVec s p ζ n : ℂ)) * c n := by
            refine Finset.sum_congr rfl fun m hm ↦ Finset.sum_congr rfl fun n hn ↦ ?_
            rw [hrow m n hm hn, Finset.mul_sum, Finset.sum_mul]
      _ = ∑ m ∈ c.support, ∑ p ∈ Finset.Icc 1 M, ∑ n ∈ c.support,
            (star (c m) * (gramVec s p ζ m : ℂ)) * ((gramVec s p ζ n : ℂ) * c n) := by
            refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_comm.trans ?_
            refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun n _ ↦ by ring
      _ = ∑ p ∈ Finset.Icc 1 M, ∑ m ∈ c.support, ∑ n ∈ c.support,
            (star (c m) * (gramVec s p ζ m : ℂ)) * ((gramVec s p ζ n : ℂ) * c n) :=
            Finset.sum_comm
      _ = _ := by
            refine Finset.sum_congr rfl fun p _ ↦ ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun m _ ↦ (Finset.mul_sum _ _ _).symm
  rw [hsum, Complex.re_sum]
  refine Finset.sum_nonneg fun p _ ↦ ?_
  let z : ℂ := ∑ n ∈ c.support, (gramVec s p ζ n : ℂ) * c n
  have hconj : star z = ∑ m ∈ c.support, star (c m) * (gramVec s p ζ m : ℂ) := by
    dsimp only [z]
    rw [star_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [star_mul, Complex.star_def, Complex.conj_ofReal, mul_comm]
  rw [← hconj, Complex.star_def, mul_comm, Complex.mul_conj]
  norm_cast
  exact Complex.normSq_nonneg z

/-! ### Gram weights and analytic threshold
(`\label{def:gram-weights}`, `\label{prop:gram-divergence}`) -/

/-- `m`-th summand of the `p`-th Gram weight $\sigma_p(\zeta)$ (`\eqref{eq:gram-weight-def}`):
$\frac{(p + m s)^2}{p} R_{s,p}(m)^2 \zeta^{2m}$. -/
noncomputable def gramWeightSummand (s p : ℕ) (ζ : ℝ) (m : ℕ) : ℝ :=
  ((p + m * s : ℕ) : ℝ) ^ 2 / (p : ℝ) * (raneyCoeff s (p : ℤ) m : ℝ) ^ 2 * ζ ^ (2 * m)

/-- Extended-real Gram weight in `ℝ≥0∞`, capturing exact convergence vs divergence (`∞`). -/
noncomputable def gramWeightENN (s p : ℕ) (ζ : ℝ) : ℝ≥0∞ :=
  ∑' m : ℕ, ENNReal.ofReal (gramWeightSummand s p ζ m)

/-- Real-valued Gram weight $\sigma_p(\zeta) = \sum_{m=0}^{\infty}
\frac{(p+ms)^2}{p} R_{s,p}(m)^2 \zeta^{2m}$ (`\label{def:gram-weights}`). -/
noncomputable def gramWeight (s p : ℕ) (ζ : ℝ) : ℝ :=
  ∑' m : ℕ, gramWeightSummand s p ζ m

theorem gramWeight_def (s p : ℕ) (ζ : ℝ) :
    gramWeight s p ζ = ∑' m : ℕ, gramWeightSummand s p ζ m :=
  rfl

/-- Nonnegativity of `gramWeightSummand`. -/
theorem gramWeightSummand_nonneg (s p : ℕ) (ζ : ℝ) (m : ℕ) :
    0 ≤ gramWeightSummand s p ζ m := by
  rw [gramWeightSummand, pow_mul]
  positivity

/-- Relation `gramWeightSummand s p ζ m = (gramVec s p ζ (p + m * s)) ^ 2` for `1 ≤ s, 1 ≤ p`. -/
theorem gramWeightSummand_eq_gramVec_blockIndex_sq {s p : ℕ} (hs : 1 ≤ s) (hp : 1 ≤ p)
    (ζ : ℝ) (m : ℕ) :
    gramWeightSummand s p ζ m = gramVec s p ζ (p + m * s) ^ 2 := by
  rw [gramWeightSummand, gramVec_blockIndex hs hp ζ m, mul_pow, mul_pow, div_pow,
    Real.sq_sqrt (Nat.cast_nonneg p), ← pow_mul, mul_comm m 2]

/-- **Binomial-coefficient form `\eqref{eq:sigma-binomial-form}`:**
$\frac{(p+ms)^2}{p} R_{s,p}(m)^2 \zeta^{2m} = p \binom{sm+p}{m}^2 \zeta^{2m}$ for `1 ≤ p`. -/
theorem gramWeightSummand_eq_choose {s p : ℕ} (hp : 1 ≤ p) (ζ : ℝ) (m : ℕ) :
    gramWeightSummand s p ζ m = (p : ℝ) * ((s * m + p).choose m : ℝ) ^ 2 * ζ ^ (2 * m) := by
  rw [gramWeightSummand, raneyCoeff_eq_choose s hp m]
  have hp0 : (p : ℝ) ≠ 0 := by positivity
  have hden : ((s * m + p : ℕ) : ℝ) ≠ 0 := by positivity
  have hms : ((p + m * s : ℕ) : ℝ) = ((s * m + p : ℕ) : ℝ) := by push_cast; ring
  rw [hms, mul_pow, div_pow]
  field_simp [hp0, hden]

/-- **Analytic threshold for Gram weights (`\label{prop:gram-divergence}`):**
for fixed `2 ≤ s`, `1 ≤ p`, and `ζ ≥ 0`, `gramWeightSummand s p ζ` is summable iff `ζ < zetaC s`. -/
theorem summable_gramWeightSummand_iff {s p : ℕ} (hs : 2 ≤ s) (hp : 1 ≤ p) {ζ : ℝ}
    (hζ : 0 ≤ ζ) :
    Summable (gramWeightSummand s p ζ) ↔ ζ < zetaC s := by
  constructor
  · intro hsum
    by_contra hge
    rw [not_lt] at hge
    have hasymp := raneyCoeff_sq_isAsymptotic hs hp
    have hlim : Tendsto (fun m : ℕ ↦
        (raneyCoeff s (p : ℤ) m : ℝ) ^ 2 /
          (raneyAmp s p ^ 2 * (zetaC s)⁻¹ ^ (2 * m) * (m : ℝ) ^ (-3 : ℤ))) atTop (𝓝 1) := by
      have h0 := hasymp.trans_tendsto (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
      simpa only [sub_add_cancel, zero_add] using h0.add_const 1
    have hev : ∀ᶠ m : ℕ in atTop,
        (1 / 2 : ℝ) ≤ (raneyCoeff s (p : ℤ) m : ℝ) ^ 2 /
          (raneyAmp s p ^ 2 * (zetaC s)⁻¹ ^ (2 * m) * (m : ℝ) ^ (-3 : ℤ)) :=
      (hlim.eventually (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))).mono fun _ hm ↦ hm.le
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hev.and (eventually_ge_atTop 1))
    let c : ℝ := (1 / 2 : ℝ) * ((s : ℝ) ^ 2 / p) * raneyAmp s p ^ 2
    have hc : 0 < c := by
      have := raneyAmp_pos hs hp
      have : (0 : ℝ) < s := by positivity
      have : (0 : ℝ) < p := by positivity
      positivity
    have hnot : ¬ Summable fun m : ℕ ↦ c * (1 / ((m + N : ℕ) : ℝ)) := by
      intro hcs
      have h1div : Summable fun m : ℕ ↦ (1 : ℝ) / ((m + N : ℕ) : ℝ) := by
        simpa [inv_mul_cancel_left₀ hc.ne'] using hcs.mul_left c⁻¹
      exact Real.not_summable_one_div_natCast ((summable_nat_add_iff N).mp h1div)
    apply hnot
    refine Summable.of_nonneg_of_le (fun m ↦ by positivity) (fun m ↦ ?_)
      ((summable_nat_add_iff N).mpr hsum)
    have hm1 : 1 ≤ m + N := (hN (m + N) (Nat.le_add_left N m)).2
    have hrat := (hN (m + N) (Nat.le_add_left N m)).1
    have hm_pos : (0 : ℝ) < ((m + N : ℕ) : ℝ) := Nat.cast_pos.mpr hm1
    have hden_pos : 0 < raneyAmp s p ^ 2 * (zetaC s)⁻¹ ^ (2 * (m + N)) *
        ((m + N : ℕ) : ℝ) ^ (-3 : ℤ) := by
      have := raneyAmp_pos hs hp
      have := inv_pos.mpr (zetaC_pos hs)
      positivity
    have hR2 : (1 / 2 : ℝ) * (raneyAmp s p ^ 2 * (zetaC s)⁻¹ ^ (2 * (m + N)) *
          ((m + N : ℕ) : ℝ) ^ (-3 : ℤ)) ≤
        (raneyCoeff s (p : ℤ) (m + N) : ℝ) ^ 2 := (le_div_iff₀ hden_pos).mp hrat
    have hzeta_le : 1 ≤ ((zetaC s)⁻¹ ^ (2 * (m + N)) * ζ ^ (2 * (m + N))) := by
      rw [← mul_pow]
      refine one_le_pow₀ ?_
      have hzc := zetaC_pos hs
      rwa [inv_mul_eq_div, one_le_div hzc]
    have hnum_ge : (s : ℝ) ^ 2 * ((m + N : ℕ) : ℝ) ^ 2 ≤
        ((p + (m + N) * s : ℕ) : ℝ) ^ 2 := by
      have h1 : (s : ℝ) * ((m + N : ℕ) : ℝ) ≤ ((p + (m + N) * s : ℕ) : ℝ) := by
        push_cast; nlinarith
      nlinarith [show (0 : ℝ) ≤ (s : ℝ) * ((m + N : ℕ) : ℝ) by positivity]
    have hm_div : (1 : ℝ) / ((m + N : ℕ) : ℝ) =
        ((m + N : ℕ) : ℝ) ^ 2 * ((m + N : ℕ) : ℝ) ^ (-3 : ℤ) := by
      rw [zpow_neg, zpow_ofNat]
      field_simp [hm_pos.ne']
    rw [gramWeightSummand]
    calc
      c * (1 / ((m + N : ℕ) : ℝ))
        = (1 / 2 : ℝ) * ((s : ℝ) ^ 2 / p) * raneyAmp s p ^ 2 *
            (((m + N : ℕ) : ℝ) ^ 2 * ((m + N : ℕ) : ℝ) ^ (-3 : ℤ)) := by
            dsimp only [c]; rw [hm_div]
      _ ≤ (1 / 2 : ℝ) * ((s : ℝ) ^ 2 / p) * raneyAmp s p ^ 2 *
            (((m + N : ℕ) : ℝ) ^ 2 * ((m + N : ℕ) : ℝ) ^ (-3 : ℤ)) *
            ((zetaC s)⁻¹ ^ (2 * (m + N)) * ζ ^ (2 * (m + N))) :=
            le_mul_of_one_le_right (by positivity) hzeta_le
      _ = ((s : ℝ) ^ 2 * ((m + N : ℕ) : ℝ) ^ 2) / p *
            ((1 / 2 : ℝ) * (raneyAmp s p ^ 2 * (zetaC s)⁻¹ ^ (2 * (m + N)) *
              ((m + N : ℕ) : ℝ) ^ (-3 : ℤ))) * ζ ^ (2 * (m + N)) := by ring
      _ ≤ ((p + (m + N) * s : ℕ) : ℝ) ^ 2 / p *
            (raneyCoeff s (p : ℤ) (m + N) : ℝ) ^ 2 * ζ ^ (2 * (m + N)) := by gcongr
  · intro hlt
    obtain ⟨C, -, -, hbd⟩ := raneyCoeff_uniform_bound hs
    let B : ℝ := (C * (p : ℝ) * MVal s ^ p) ^ 2 * (p + s : ℝ) ^ 2 / p
    have hgeom : Summable fun m : ℕ ↦ B * ((ζ / zetaC s) ^ 2) ^ m := by
      refine Summable.mul_left B (summable_geometric_of_lt_one (by positivity) ?_)
      have hq : ζ / zetaC s < 1 := (div_lt_one (zetaC_pos hs)).mpr hlt
      nlinarith [div_nonneg hζ (zetaC_pos hs).le]
    refine Summable.of_nonneg_of_le (gramWeightSummand_nonneg s p ζ) (fun m ↦ ?_) hgeom
    have hm_le := hbd p m hp
    have hm_nn : (0 : ℝ) ≤ (raneyCoeff s (p : ℤ) m : ℝ) := by
      exact_mod_cast raneyCoeff_natCast_nonneg s p m
    have hR2 : (raneyCoeff s (p : ℤ) m : ℝ) ^ 2 ≤
        (C * (p : ℝ) * MVal s ^ p) ^ 2 * (zetaC s)⁻¹ ^ (2 * m) *
          ((1 + m : ℕ) : ℝ) ^ (-3 : ℝ) := by
      have hm_le' : (raneyCoeff s (p : ℤ) m : ℝ) ^ 2 ≤
          (C * (p : ℝ) * MVal s ^ p * (zetaC s)⁻¹ ^ m *
            ((1 + m : ℕ) : ℝ) ^ (-(3 : ℝ) / 2)) ^ 2 :=
        pow_le_pow_left₀ hm_nn hm_le 2
      have hrpow : (((1 + m : ℕ) : ℝ) ^ (-(3 : ℝ) / 2)) ^ 2 =
          ((1 + m : ℕ) : ℝ) ^ (-3 : ℝ) := by
        rw [← Real.rpow_natCast (((1 + m : ℕ) : ℝ) ^ (-(3 : ℝ) / 2)) 2,
          ← Real.rpow_mul (by positivity)]
        norm_num
      calc
        (raneyCoeff s (p : ℤ) m : ℝ) ^ 2
          ≤ (C * (p : ℝ) * MVal s ^ p) ^ 2 * ((zetaC s)⁻¹ ^ m) ^ 2 *
              (((1 + m : ℕ) : ℝ) ^ (-(3 : ℝ) / 2)) ^ 2 := by
              convert hm_le' using 1; ring
        _ = (C * (p : ℝ) * MVal s ^ p) ^ 2 * (zetaC s)⁻¹ ^ (2 * m) *
              ((1 + m : ℕ) : ℝ) ^ (-3 : ℝ) := by
              rw [hrpow, ← pow_mul, mul_comm m 2]
    have hnum_le : ((p + m * s : ℕ) : ℝ) ≤ (p + s : ℝ) * ((1 + m : ℕ) : ℝ) := by
      push_cast
      nlinarith [show (0 : ℝ) ≤ p from by positivity, show (0 : ℝ) ≤ s from by positivity]
    have hpow_le : ((p + m * s : ℕ) : ℝ) ^ 2 * ((1 + m : ℕ) : ℝ) ^ (-3 : ℝ) ≤ (p + s : ℝ) ^ 2 := by
      have h1m : (1 : ℝ) ≤ ((1 + m : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_right 1 m
      push_cast at h1m
      have h3 : ((1 + m : ℕ) : ℝ) ^ 2 * ((1 + m : ℕ) : ℝ) ^ (-3 : ℝ) ≤ 1 := by
        rw [← Real.rpow_natCast ((1 + m : ℕ) : ℝ) 2, ← Real.rpow_add (by positivity)]
        norm_num
        exact Real.rpow_le_one_of_one_le_of_nonpos h1m (by norm_num)
      calc
        ((p + m * s : ℕ) : ℝ) ^ 2 * ((1 + m : ℕ) : ℝ) ^ (-3 : ℝ)
          ≤ ((p + s : ℝ) * ((1 + m : ℕ) : ℝ)) ^ 2 * ((1 + m : ℕ) : ℝ) ^ (-3 : ℝ) := by
              gcongr
        _ = (p + s : ℝ) ^ 2 * (((1 + m : ℕ) : ℝ) ^ 2 * ((1 + m : ℕ) : ℝ) ^ (-3 : ℝ)) := by ring
        _ ≤ (p + s : ℝ) ^ 2 * 1 := by gcongr
        _ = (p + s : ℝ) ^ 2 := mul_one _
    have hzeta_eq : (zetaC s)⁻¹ ^ (2 * m) * ζ ^ (2 * m) = ((ζ / zetaC s) ^ 2) ^ m := by
      rw [← mul_pow, inv_mul_eq_div, pow_mul]
    rw [gramWeightSummand]
    calc
      ((p + m * s : ℕ) : ℝ) ^ 2 / p * (raneyCoeff s (p : ℤ) m : ℝ) ^ 2 * ζ ^ (2 * m)
        ≤ ((p + m * s : ℕ) : ℝ) ^ 2 / p *
            ((C * (p : ℝ) * MVal s ^ p) ^ 2 * (zetaC s)⁻¹ ^ (2 * m) *
              ((1 + m : ℕ) : ℝ) ^ (-3 : ℝ)) * ζ ^ (2 * m) := by gcongr
      _ = ((C * (p : ℝ) * MVal s ^ p) ^ 2 / p) *
            (((p + m * s : ℕ) : ℝ) ^ 2 * ((1 + m : ℕ) : ℝ) ^ (-3 : ℝ)) *
            ((zetaC s)⁻¹ ^ (2 * m) * ζ ^ (2 * m)) := by ring
      _ ≤ ((C * (p : ℝ) * MVal s ^ p) ^ 2 / p) * (p + s : ℝ) ^ 2 *
            ((ζ / zetaC s) ^ 2) ^ m := by
            rw [hzeta_eq]
            gcongr
      _ = B * ((ζ / zetaC s) ^ 2) ^ m := by dsimp only [B]; ring

/-- **Extended-real Gram weight threshold (`\label{prop:gram-divergence}`):**
`gramWeightENN s p ζ < ⊤ ↔ ζ < zetaC s` for `2 ≤ s`, `1 ≤ p`, and `0 ≤ ζ`. -/
theorem gramWeightENN_lt_top_iff {s p : ℕ} (hs : 2 ≤ s) (hp : 1 ≤ p) {ζ : ℝ}
    (hζ : 0 ≤ ζ) : gramWeightENN s p ζ < ⊤ ↔ ζ < zetaC s := by
  rw [← summable_gramWeightSummand_iff hs hp hζ]
  refine ⟨fun hlt ↦ ?_, fun hsum ↦ hsum.tsum_ofReal_lt_top⟩
  refine summable_of_sum_le (c := (gramWeightENN s p ζ).toReal)
    (gramWeightSummand_nonneg s p ζ) fun F ↦ ?_
  have hle : ∑ m ∈ F, ENNReal.ofReal (gramWeightSummand s p ζ m) ≤ gramWeightENN s p ζ :=
    sum_le_tsum F
  rw [← ENNReal.ofReal_sum_of_nonneg (fun m _ ↦ gramWeightSummand_nonneg s p ζ m)] at hle
  exact (ENNReal.ofReal_le_iff_le_toReal hlt.ne).mp hle

/-- Identity $\sigma_p(\zeta) = \sum_{m=0}^{\infty} (v^{(p)}_m)^2$ (`\label{def:gram-weights}`). -/
theorem gramWeight_eq_tsum_gramVec_sq {s p : ℕ} (hs : 1 ≤ s) (hp : 1 ≤ p) (ζ : ℝ) :
    gramWeight s p ζ = ∑' m : ℕ, gramVec s p ζ m ^ 2 := by
  have hinj : Function.Injective (fun k : ℕ ↦ p + k * s) := fun k₁ k₂ h ↦ by
    have hs0 : 0 < s := by omega
    dsimp only at h
    exact Nat.eq_of_mul_eq_mul_right hs0 (by omega)
  have heq : (∑' m : ℕ, gramVec s p ζ m ^ 2) =
      ∑' k : ℕ, gramVec s p ζ (p + k * s) ^ 2 := by
    refine (Function.Injective.tsum_eq hinj ?_).symm
    intro m hm
    by_cases h : 1 ≤ p ∧ p ≤ m ∧ s ∣ m - p
    · rcases h.2.2 with ⟨k, hk⟩
      rw [mul_comm s k] at hk
      exact ⟨k, by dsimp only; omega⟩
    · exfalso
      apply hm
      dsimp only [gramVec]
      simp only [h, ↓reduceIte]
      ring
  rw [heq, gramWeight]
  refine tsum_congr fun m ↦ ?_
  exact gramWeightSummand_eq_gramVec_blockIndex_sq hs hp ζ m

end BlockAndGram

end Papers.arxiv_2603_23424

