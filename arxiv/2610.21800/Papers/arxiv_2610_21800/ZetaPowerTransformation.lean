module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Diksha Rani Bansal, "A number field
   extension of Ramanujan's identity and its integral representation via the generalized Riemann
   Xi-function", arXiv:2610.21800, https://arxiv.org/abs/2610.21800v2. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_21800.FuncEqAndBounds
public import Papers.arxiv_2610_21800.LaurentAndDirichlet
public import Papers.arxiv_2610_21800.SteenBessel

import PaperLib.NumberTheory.ClassFieldHecke.HeckeIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Transformation Formula for Powers of the Completed Dedekind Zeta Function

This module formalizes **Theorem 2.3** and **Corollaries 2.4–2.7** of Bansal
(`arXiv:2610.21800v2`) under standard Lean axioms:

1. Absolute convergence of the Koshliakov series `seriesTermH K k x` and the Mellin–Barnes
   interchange identity
   $\frac{1}{2\pi i}\int_{(1+\delta)} \Omega_K^k(s) y^s\,ds = S_{K, k}(y^{-2})$.
2. Vertical contour shift from $\mathrm{Re}(s) = \frac{1}{2}$ to $\mathrm{Re}(s) = 1 + \delta$
   across the $k$-th order pole at $s = 1$.
3. **Theorem 2.3**: evaluation of the generalized Riemann $\Xi$-integral via Titchmarsh's
   identity, yielding `zetaPower_integral_eq_numberFieldHInt` for
   `numberFieldHInt K k x = \mathcal{H}_{K, k}(x)` (Eq. (1.15) and Eq. (2.3) of
   `arXiv:2610.21800v2` verbatim), together with the auxiliary modular relation
   `zetaPower_transformation` for the positive-sign partner `numberFieldH`.
4. **Corollaries 2.4–2.7**: specializations to $k = 1$ (number-field Jacobi theta transformation
   and Hardy's classical identity for $K = \mathbb{Q}$ in terms of `jacobiThetaH1`) and $k = 2$
   (number-field Ramanujan–Koshliakov formula and Dixit's classical identity for $K = \mathbb{Q}$
   in terms of `ramanujanKoshliakovH2`).

## Main declarations

* `Papers.arxiv_2610_21800.summable_seriesTermH`
* `Papers.arxiv_2610_21800.verticalLineIntegral_omega_pow_eq_seriesTermH`
* `Papers.arxiv_2610_21800.verticalLineIntegral_omega_pow_shift`
* `Papers.arxiv_2610_21800.zetaPower_integral_eq_numberFieldHInt`
* `Papers.arxiv_2610_21800.zetaPower_transformation`
* `Papers.arxiv_2610_21800.numberFieldH_one_eq`,
  `Papers.arxiv_2610_21800.numberFieldHInt_one_eq`,
  `Papers.arxiv_2610_21800.numberField_jacobi_theta_transformation`
* `Papers.arxiv_2610_21800.numberFieldH_rat_one_eq`,
  `Papers.arxiv_2610_21800.numberFieldHInt_rat_one_eq`,
  `Papers.arxiv_2610_21800.jacobi_theta_transformation_and_integral`
* `Papers.arxiv_2610_21800.numberFieldHInt_two_eq`,
  `Papers.arxiv_2610_21800.numberField_koshliakov_formula`
* `Papers.arxiv_2610_21800.numberFieldHInt_rat_two_eq`,
  `Papers.arxiv_2610_21800.dixit_extended_ramanujan_koshliakov`

## Source correspondence

* `Number_field_extension_of_Ramanujan_id._Bansal.tex` (`arXiv:2610.21800v2`):
  - Eq. (4.11) (`...:655`): `verticalLineIntegral_omega_pow_eq_seriesTermH`
  - Eq. (4.10) (`...:651`): `verticalLineIntegral_omega_pow_shift`
  - Theorem 2.3 (`...:321–334`), Eq. (2.3) (`...:323`), Eq. (4.12) (`...:667`):
    `zetaPower_integral_eq_numberFieldHInt`, `zetaPower_transformation`
  - Corollary 2.4 (`...:336–345`): `numberFieldH_one_eq`, `numberFieldHInt_one_eq`,
    `numberField_jacobi_theta_transformation`
  - Corollary 2.5 (`...:347–349`), Eq. (1.3) (`...:142`): `numberFieldH_rat_one_eq`,
    `numberFieldHInt_rat_one_eq`, `jacobi_theta_transformation_and_integral`
  - Corollary 2.6 (`...:352–362`), Eq. (2.4) (`...:354`): `numberFieldHInt_two_eq`,
    `numberField_koshliakov_formula`
  - Corollary 2.7 (`...:365–367`), Eq. (1.4) (`...:155`): `numberFieldHInt_rat_two_eq`,
    `dixit_extended_ramanujan_koshliakov`
-/

public section

noncomputable section

open Complex Filter MeasureTheory NumberField NumberField.Hecke NumberField.InfinitePlace Set
  TauCeti.Contour Topology
open scoped BigOperators Nat Real

namespace Papers.arxiv_2610_21800

/-! ### 1. Convergence and Integral Representation on $\mathrm{Re}(s) = 1 + \delta$ -/

private lemma places_sum_pos (K : Type*) [Field K] [NumberField K] :
    0 < nrRealPlaces K + nrComplexPlaces K := by
  have hd : 0 < Module.finrank ℚ K := Module.finrank_pos
  have hr := finrank_eq_nrRealPlaces_add_two_mul_nrComplexPlaces K
  omega

private lemma mul_places_sum_pos (K : Type*) [Field K] [NumberField K] {k : ℕ} (hk : 1 ≤ k) :
    0 < k * nrRealPlaces K + k * nrComplexPlaces K := by
  rw [← mul_add]
  exact Nat.mul_pos hk (places_sum_pos K)

private def seriesArgH (K : Type*) [Field K] [NumberField K] (k : ℕ) (x : ℝ) (n : ℕ) : ℝ :=
  (2 : ℝ) ^ (k * nrComplexPlaces K) *
    Real.pi ^ (((k * Module.finrank ℚ K : ℕ) : ℝ) / 2) *
    ((n + 1 : ℕ) : ℝ) * Real.sqrt x /
    absDiscr K ^ ((k : ℝ) / 2)

private lemma seriesArgH_pos (K : Type*) [Field K] [NumberField K] (k : ℕ) {x : ℝ}
    (hx : 0 < x) (n : ℕ) : 0 < seriesArgH K k x n := by
  dsimp only [seriesArgH]
  have hD := absDiscr_pos K
  have hpi := Real.pi_pos
  positivity

private lemma seriesArgH_eq_mul_succ (K : Type*) [Field K] [NumberField K] (k : ℕ) (x : ℝ)
    (n : ℕ) : seriesArgH K k x n = seriesArgH K k x 0 * ((n + 1 : ℕ) : ℝ) := by
  dsimp only [seriesArgH]
  norm_num
  ring

private lemma cpow_half_of_nonneg' {r : ℝ} (hr : 0 ≤ r) :
    (r : ℂ) ^ (1 / 2 : ℂ) = (Real.sqrt r : ℂ) := by
  rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow hr]
  push_cast
  rfl

private lemma seriesArgH_cast (K : Type*) [Field K] [NumberField K] (k : ℕ) {x : ℝ}
    (hx : 0 < x) (n : ℕ) :
    ((seriesArgH K k x n : ℝ) : ℂ) =
      ((2 : ℂ) ^ (k * nrComplexPlaces K) *
        ((Real.pi : ℝ) : ℂ) ^ ((k * Module.finrank ℚ K : ℕ) / (2 : ℂ)) *
        ((n + 1 : ℕ) : ℂ) * (x : ℂ) ^ (1 / 2 : ℂ)) /
        ((absDiscr K : ℂ) ^ ((k : ℂ) / 2)) := by
  dsimp only [seriesArgH]
  rw [cpow_half_of_nonneg' hx.le]
  push_cast
  rw [Complex.ofReal_cpow Real.pi_pos.le, Complex.ofReal_cpow (absDiscr_pos K).le]
  push_cast
  rfl

/-- Absolute convergence of the Koshliakov series `seriesTermH K k (x : ℂ)` for $k \ge 1$ and
$x > 0$. -/
theorem summable_seriesTermH (K : Type*) [Field K] [NumberField K] (k : ℕ) (hk : 1 ≤ k)
    {x : ℝ} (hx : 0 < x) :
    Summable fun n : ℕ ↦ (idealDivisorCount K k (n + 1) : ℂ) *
      koshliakovZ (k * nrRealPlaces K) (k * nrComplexPlaces K)
        (((2 : ℂ) ^ (k * nrComplexPlaces K) *
          ((Real.pi : ℝ) : ℂ) ^ ((k * Module.finrank ℚ K : ℕ) / (2 : ℂ)) *
          ((n + 1 : ℕ) : ℂ) * (x : ℂ) ^ (1 / 2 : ℂ)) /
          ((absDiscr K : ℂ) ^ ((k : ℂ) / 2))) 1 := by
  have hpos := mul_places_sum_pos K hk
  obtain ⟨C, hC, hK⟩ := exists_norm_koshliakovZ_le hpos (c := 2) (by norm_num)
  have hA : 0 < seriesArgH K k x 0 := seriesArgH_pos K k hx 0
  have hsum_base : Summable fun n : ℕ ↦
      (C * seriesArgH K k x 0 ^ (-(2 : ℝ))) *
        ((idealDivisorCount K k (n + 1) : ℝ) * ((n + 1 : ℕ) : ℝ) ^ (-(2 : ℝ))) :=
    (summable_idealDivisorCount_mul_rpow K k (by norm_num : (1 : ℝ) < 2)).mul_left _
  refine Summable.of_norm_bounded hsum_base fun n ↦ ?_
  rw [← seriesArgH_cast K k hx n,
    koshliakovZ_indep_abscissa hpos (seriesArgH_pos K k hx n) one_pos (by norm_num : (0 : ℝ) < 2),
    norm_mul, Complex.norm_natCast]
  have hbound := hK (seriesArgH K k x n) (seriesArgH_pos K k hx n)
  have hrp : seriesArgH K k x n ^ (-(2 : ℝ)) =
      seriesArgH K k x 0 ^ (-(2 : ℝ)) * ((n + 1 : ℕ) : ℝ) ^ (-(2 : ℝ)) := by
    rw [seriesArgH_eq_mul_succ K k x n, Real.mul_rpow hA.le (Nat.cast_nonneg (n + 1))]
  rw [hrp] at hbound
  calc (idealDivisorCount K k (n + 1) : ℝ) *
        ‖koshliakovZ (k * nrRealPlaces K) (k * nrComplexPlaces K)
          ((seriesArgH K k x n : ℝ) : ℂ) 2‖
      ≤ (idealDivisorCount K k (n + 1) : ℝ) *
        (C * (seriesArgH K k x 0 ^ (-(2 : ℝ)) * ((n + 1 : ℕ) : ℝ) ^ (-(2 : ℝ)))) :=
      mul_le_mul_of_nonneg_left hbound (Nat.cast_nonneg _)
    _ = (C * seriesArgH K k x 0 ^ (-(2 : ℝ))) *
        ((idealDivisorCount K k (n + 1) : ℝ) * ((n + 1 : ℕ) : ℝ) ^ (-(2 : ℝ))) := by ring

private lemma omegaBase_pos' (K : Type*) [Field K] [NumberField K] :
    0 < absDiscr K / ((4 : ℝ) ^ nrComplexPlaces K * Real.pi ^ Module.finrank ℚ K) := by
  have hD := absDiscr_pos K
  have hpi := Real.pi_pos
  positivity

private lemma omega_pow_cpow_factor (K : Type*) [Field K] [NumberField K] (k : ℕ)
    {y : ℝ} (hy : 0 < y) (n : ℕ) (s : ℂ) :
    (((absDiscr K / ((4 : ℝ) ^ nrComplexPlaces K * Real.pi ^ Module.finrank ℚ K) : ℝ) : ℂ) ^
        (s / 2)) ^ k * (y : ℂ) ^ s / ((n + 1 : ℕ) : ℂ) ^ s =
      ((seriesArgH K k (y⁻¹ ^ 2) n : ℝ) : ℂ) ^ (-s) := by
  set base : ℝ := absDiscr K / ((4 : ℝ) ^ nrComplexPlaces K * Real.pi ^ Module.finrank ℚ K)
  have hbase : 0 < base := omegaBase_pos' K
  have harg_pos : 0 < seriesArgH K k (y⁻¹ ^ 2) n :=
    seriesArgH_pos K k (sq_pos_of_pos (inv_pos.mpr hy)) n
  have hD := absDiscr_pos K
  have hpi := Real.pi_pos
  have hn : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  have hreal : base ^ ((k : ℝ) / 2) * y / ((n + 1 : ℕ) : ℝ) =
      (seriesArgH K k (y⁻¹ ^ 2) n)⁻¹ := by
    have h4 : ((4 : ℝ) ^ nrComplexPlaces K) ^ ((k : ℝ) / 2) =
        (2 : ℝ) ^ (k * nrComplexPlaces K) := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, ← pow_mul, ← Real.rpow_natCast,
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
        show ((2 * nrComplexPlaces K : ℕ) : ℝ) * ((k : ℝ) / 2) =
            ((k * nrComplexPlaces K : ℕ) : ℝ) by push_cast; ring,
        Real.rpow_natCast]
    have hpi_pow : (Real.pi ^ Module.finrank ℚ K) ^ ((k : ℝ) / 2) =
        Real.pi ^ (((k * Module.finrank ℚ K : ℕ) : ℝ) / 2) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hpi.le]
      congr 1
      push_cast
      ring
    have hbase_pow : base ^ ((k : ℝ) / 2) =
        absDiscr K ^ ((k : ℝ) / 2) /
          ((2 : ℝ) ^ (k * nrComplexPlaces K) *
            Real.pi ^ (((k * Module.finrank ℚ K : ℕ) : ℝ) / 2)) := by
      dsimp only [base]
      rw [Real.div_rpow hD.le (by positivity), Real.mul_rpow (by positivity) (by positivity),
        h4, hpi_pow]
    dsimp only [seriesArgH]
    rw [Real.sqrt_sq (inv_pos.mpr hy).le, hbase_pow, inv_div]
    field_simp [hy.ne', hn.ne']
  have hlog : (k : ℝ) * (Real.log base / 2) + Real.log y - Real.log ((n + 1 : ℕ) : ℝ) =
      -Real.log (seriesArgH K k (y⁻¹ ^ 2) n) := by
    have h1 := congrArg Real.log hreal
    rw [Real.log_div (mul_pos (Real.rpow_pos_of_pos hbase _) hy).ne' hn.ne',
      Real.log_mul (Real.rpow_pos_of_pos hbase _).ne' hy.ne',
      Real.log_rpow hbase, Real.log_inv] at h1
    linarith
  have hbase0 : (base : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hbase.ne'
  have hy0 : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy.ne'
  have hn0 : ((n + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
  have harg0 : ((seriesArgH K k (y⁻¹ ^ 2) n : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr harg_pos.ne'
  rw [Complex.cpow_def_of_ne_zero hbase0, ← Complex.exp_nat_mul,
    Complex.cpow_def_of_ne_zero hy0, Complex.cpow_def_of_ne_zero hn0,
    Complex.cpow_def_of_ne_zero harg0, ← Complex.exp_add, ← Complex.exp_sub]
  congr 1
  have hlog_c := congrArg ((↑) : ℝ → ℂ) hlog
  rw [Complex.ofReal_neg, Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_mul,
    Complex.ofReal_div, Complex.ofReal_natCast, Complex.ofReal_ofNat,
    Complex.ofReal_log hbase.le, Complex.ofReal_log hy.le,
    Complex.ofReal_log hn.le, Complex.ofReal_log harg_pos.le] at hlog_c
  have hn_cast : (((n + 1 : ℕ) : ℝ) : ℂ) = ((n + 1 : ℕ) : ℂ) := by push_cast; rfl
  rw [hn_cast] at hlog_c
  calc (k : ℂ) * (Complex.log (base : ℂ) * (s / 2)) + Complex.log (y : ℂ) * s -
        Complex.log ((n + 1 : ℕ) : ℂ) * s
      = ((k : ℂ) * (Complex.log (base : ℂ) / 2) + Complex.log (y : ℂ) -
          Complex.log ((n + 1 : ℕ) : ℂ)) * s := by ring
    _ = -Complex.log ((seriesArgH K k (y⁻¹ ^ 2) n : ℝ) : ℂ) * s := by rw [hlog_c]
    _ = Complex.log ((seriesArgH K k (y⁻¹ ^ 2) n : ℝ) : ℂ) * -s := by ring

/-- Eq. (4.11) (`Number_field_extension_of_Ramanujan_id._Bansal.tex:655`): for $k \ge 1$,
$\delta > 0$, and $y > 0$,
$\frac{1}{2\pi i}\int_{(1+\delta)} \Omega_K^k(s) y^s\,ds = S_{K, k}(y^{-2})$. -/
theorem verticalLineIntegral_omega_pow_eq_seriesTermH (K : Type*) [Field K] [NumberField K]
    (k : ℕ) (hk : 1 ≤ k) {δ y : ℝ} (hδ : 0 < δ) (hy : 0 < y) :
    verticalLineIntegral (1 + δ)
        (fun s ↦ completedDedekindZetaOmega K s ^ k * (y : ℂ) ^ s) =
      seriesTermH K k (((y⁻¹ : ℝ) : ℂ) ^ 2) := by
  have hpos := mul_places_sum_pos K hk
  have hc : 0 < 1 + δ := by linarith
  have hy2 : 0 < y⁻¹ ^ 2 := sq_pos_of_pos (inv_pos.mpr hy)
  set c : ℝ := 1 + δ
  set f : ℕ → ℝ → ℂ := fun n t ↦
    (idealDivisorCount K k (n + 1) : ℂ) *
      (Complex.Gamma (((c : ℂ) + (t : ℂ) * I) / 2) ^ (k * nrRealPlaces K) *
        Complex.Gamma ((c : ℂ) + (t : ℂ) * I) ^ (k * nrComplexPlaces K) *
        ((seriesArgH K k (y⁻¹ ^ 2) n : ℝ) : ℂ) ^ (-((c : ℂ) + (t : ℂ) * I)))
  have hpoint (t : ℝ) :
      completedDedekindZetaOmega K ((c : ℂ) + (t : ℂ) * I) ^ k *
          (y : ℂ) ^ ((c : ℂ) + (t : ℂ) * I) =
        ∑' n : ℕ, f n t := by
    set s : ℂ := (c : ℂ) + (t : ℂ) * I
    have hs_re : 1 < s.re := by simp [s, c, hδ]
    rw [completedDedekindZetaOmega_def, mul_pow, mul_pow, mul_pow,
      (dedekindZetaCont_pow_eq_tsum_idealDivisorCount K k hs_re).2,
      show (((absDiscr K / ((4 : ℝ) ^ nrComplexPlaces K *
              Real.pi ^ Module.finrank ℚ K) : ℝ) : ℂ) ^ (s / 2)) ^ k *
            (Complex.Gamma (s / 2) ^ nrRealPlaces K) ^ k *
            (Complex.Gamma s ^ nrComplexPlaces K) ^ k *
            (∑' n : ℕ, (idealDivisorCount K k (n + 1) : ℂ) / ((n + 1 : ℕ) : ℂ) ^ s) *
            (y : ℂ) ^ s =
          ((((absDiscr K / ((4 : ℝ) ^ nrComplexPlaces K *
              Real.pi ^ Module.finrank ℚ K) : ℝ) : ℂ) ^ (s / 2)) ^ k * (y : ℂ) ^ s *
            Complex.Gamma (s / 2) ^ (k * nrRealPlaces K) *
            Complex.Gamma s ^ (k * nrComplexPlaces K)) *
          ∑' n : ℕ, (idealDivisorCount K k (n + 1) : ℂ) / ((n + 1 : ℕ) : ℂ) ^ s by
        rw [← pow_mul, ← pow_mul, mul_comm (nrRealPlaces K) k, mul_comm (nrComplexPlaces K) k]
        ring,
      ← tsum_mul_left]
    refine tsum_congr fun n ↦ ?_
    dsimp only [f]
    have hfac := omega_pow_cpow_factor K k hy n s
    calc ((((absDiscr K / ((4 : ℝ) ^ nrComplexPlaces K *
              Real.pi ^ Module.finrank ℚ K) : ℝ) : ℂ) ^ (s / 2)) ^ k * (y : ℂ) ^ s *
            Complex.Gamma (s / 2) ^ (k * nrRealPlaces K) *
            Complex.Gamma s ^ (k * nrComplexPlaces K)) *
          ((idealDivisorCount K k (n + 1) : ℂ) / ((n + 1 : ℕ) : ℂ) ^ s)
        = (idealDivisorCount K k (n + 1) : ℂ) *
            (Complex.Gamma (s / 2) ^ (k * nrRealPlaces K) *
              Complex.Gamma s ^ (k * nrComplexPlaces K) *
              ((((absDiscr K / ((4 : ℝ) ^ nrComplexPlaces K *
                Real.pi ^ Module.finrank ℚ K) : ℝ) : ℂ) ^ (s / 2)) ^ k *
                (y : ℂ) ^ s / ((n + 1 : ℕ) : ℂ) ^ s)) := by ring
      _ = _ := by rw [hfac]
  have hf_meas (n : ℕ) : AEStronglyMeasurable (f n) volume :=
    ((integrable_koshliakovZ_vertical hpos (seriesArgH_pos K k hy2 n) hc).const_mul _).1
  have hGamma_int : Integrable (fun t : ℝ ↦
      Complex.Gamma (((c : ℂ) + (t : ℂ) * I) / 2) ^ (k * nrRealPlaces K) *
        Complex.Gamma ((c : ℂ) + (t : ℂ) * I) ^ (k * nrComplexPlaces K)) := by
    simpa using integrable_koshliakovZ_vertical hpos one_pos hc
  set I₀ : ENNReal := ∫⁻ t : ℝ,
      ‖Complex.Gamma (((c : ℂ) + (t : ℂ) * I) / 2) ^ (k * nrRealPlaces K) *
        Complex.Gamma ((c : ℂ) + (t : ℂ) * I) ^ (k * nrComplexPlaces K)‖ₑ
  have hI₀_ne_top : I₀ ≠ ⊤ := hGamma_int.hasFiniteIntegral.ne
  have hlintegral_f (n : ℕ) :
      ∫⁻ t : ℝ, ‖f n t‖ₑ =
        ENNReal.ofReal ((idealDivisorCount K k (n + 1) : ℝ) *
          seriesArgH K k (y⁻¹ ^ 2) n ^ (-c)) * I₀ := by
    have hcoeff_nn : 0 ≤ (idealDivisorCount K k (n + 1) : ℝ) *
        seriesArgH K k (y⁻¹ ^ 2) n ^ (-c) :=
      mul_nonneg (Nat.cast_nonneg _) (Real.rpow_pos_of_pos (seriesArgH_pos K k hy2 n) _).le
    rw [← lintegral_const_mul' _ _ (ENNReal.ofReal_ne_top)]
    refine lintegral_congr fun t ↦ ?_
    dsimp only [f]
    rw [← ofReal_norm, ← ofReal_norm,
      ← ENNReal.ofReal_mul hcoeff_nn]
    congr 1
    rw [norm_mul, norm_mul, Complex.norm_natCast,
      Complex.norm_cpow_eq_rpow_re_of_pos (seriesArgH_pos K k hy2 n)]
    simp only [neg_re, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
      sub_self, add_zero]
    ring
  have htsum_ne_top : (∑' n : ℕ, ∫⁻ t : ℝ, ‖f n t‖ₑ) ≠ ⊤ := by
    simp_rw [hlintegral_f]
    rw [ENNReal.tsum_mul_right]
    refine ENNReal.mul_ne_top ?_ hI₀_ne_top
    have hA : 0 < seriesArgH K k (y⁻¹ ^ 2) 0 := seriesArgH_pos K k hy2 0
    have hsum : Summable fun n : ℕ ↦
        (idealDivisorCount K k (n + 1) : ℝ) * seriesArgH K k (y⁻¹ ^ 2) n ^ (-c) := by
      have h1 := (summable_idealDivisorCount_mul_rpow K k (by linarith : (1 : ℝ) < c)).mul_left
        (seriesArgH K k (y⁻¹ ^ 2) 0 ^ (-c))
      refine h1.congr fun n ↦ ?_
      rw [seriesArgH_eq_mul_succ K k (y⁻¹ ^ 2) n,
        Real.mul_rpow hA.le (Nat.cast_nonneg (n + 1))]
      ring
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n ↦
      mul_nonneg (Nat.cast_nonneg _) (Real.rpow_pos_of_pos (seriesArgH_pos K k hy2 n) _).le) hsum]
    exact ENNReal.ofReal_ne_top
  rw [verticalLineIntegral_def]
  have hint_eq : (∫ t : ℝ, completedDedekindZetaOmega K ((c : ℂ) + (t : ℂ) * I) ^ k *
        (y : ℂ) ^ ((c : ℂ) + (t : ℂ) * I)) =
      ∑' n : ℕ, ∫ t : ℝ, f n t := by
    rw [integral_congr_ae (Eventually.of_forall hpoint)]
    exact integral_tsum hf_meas htsum_ne_top
  rw [hint_eq, ← tsum_mul_left, seriesTermH_def]
  refine tsum_congr fun n ↦ ?_
  have hcast := seriesArgH_cast K k hy2 n
  rw [Complex.ofReal_pow] at hcast
  rw [← hcast,
    koshliakovZ_indep_abscissa hpos (seriesArgH_pos K k hy2 n) one_pos hc,
    koshliakovZ_def, verticalLineIntegral_def]
  dsimp only [f]
  rw [integral_const_mul]
  ring

/-! ### 2. Contour Shift from $\mathrm{Re}(s) = 1/2$ to $\mathrm{Re}(s) = 1 + \delta$ -/

private lemma omegaMulSubOne_differentiableOn_re_pos (K : Type*) [Field K] [NumberField K] :
    DifferentiableOn ℂ (omegaMulSubOne K) {s : ℂ | 0 < s.re} := by
  intro s hs
  have hs_pos : 0 < s.re := hs
  have hbase0 : ((absDiscr K / ((4 : ℝ) ^ nrComplexPlaces K *
      Real.pi ^ Module.finrank ℚ K) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (omegaBase_pos' K).ne'
  have h1 : DifferentiableAt ℂ (fun w : ℂ ↦
      ((absDiscr K / ((4 : ℝ) ^ nrComplexPlaces K *
        Real.pi ^ Module.finrank ℚ K) : ℝ) : ℂ) ^ (w / 2)) s :=
    (differentiableAt_id.div_const 2).const_cpow (Or.inl hbase0)
  have h2 : DifferentiableAt ℂ (fun w : ℂ ↦ Complex.Gamma (w / 2) ^ nrRealPlaces K) s := by
    have hre2 : 0 < (s / 2).re := by simp; linarith
    refine ((Complex.differentiableAt_Gamma (s / 2) fun m hm ↦ ?_).comp s
      (differentiableAt_id.div_const 2)).pow _
    have := congrArg Complex.re hm
    simp at this
    linarith [Nat.cast_nonneg (α := ℝ) m]
  have h3 : DifferentiableAt ℂ (fun w : ℂ ↦ Complex.Gamma w ^ nrComplexPlaces K) s := by
    refine (Complex.differentiableAt_Gamma s fun m hm ↦ ?_).pow _
    have := congrArg Complex.re hm
    simp at this
    linarith [Nat.cast_nonneg (α := ℝ) m]
  have h4 : DifferentiableAt ℂ (NumberField.Hecke.dedekindZetaMulSubOne K) s :=
    (NumberField.Hecke.analyticOnNhd_dedekindZetaMulSubOne (K := K) s hs_pos).differentiableAt
  have hfun : omegaMulSubOne K = fun w ↦
      ((absDiscr K / ((4 : ℝ) ^ nrComplexPlaces K *
        Real.pi ^ Module.finrank ℚ K) : ℝ) : ℂ) ^ (w / 2) *
        Complex.Gamma (w / 2) ^ nrRealPlaces K *
        Complex.Gamma w ^ nrComplexPlaces K *
        NumberField.Hecke.dedekindZetaMulSubOne K w := funext (omegaMulSubOne_def K)
  rw [hfun]
  exact (((h1.mul h2).mul h3).mul h4).differentiableWithinAt

private lemma omegaMulSubOne_eq_mul_of_ne (K : Type*) [Field K] [NumberField K]
    {s : ℂ} (hs0 : s ≠ 0) (hs1 : s ≠ 1) :
    omegaMulSubOne K s = (s - 1) * completedDedekindZetaOmega K s := by
  rw [omegaMulSubOne_def, completedDedekindZetaOmega_def,
    NumberField.Hecke.dedekindZetaMulSubOne_eq_mul hs0 hs1]
  ring

private lemma omega_pow_shift_core (K : Type*) [Field K] [NumberField K] (k : ℕ) (hk : 1 ≤ k)
    {y : ℝ} (hy : 0 < y) :
    Integrable (fun t : ℝ ↦ completedDedekindZetaOmega K ((1 / 2 : ℂ) + (t : ℂ) * I) ^ k *
        (y : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)) ∧
      verticalLineIntegral (1 / 2) (fun s ↦ completedDedekindZetaOmega K s ^ k * (y : ℂ) ^ s) =
        seriesTermH K k (((y : ℂ)⁻¹) ^ 2) - residueTermH K k (y : ℂ) := by
  set g : ℂ → ℂ := fun s ↦ omegaMulSubOne K s ^ k * (y : ℂ) ^ s
  have hy0 : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy.ne'
  have hg_diff : DifferentiableOn ℂ g {s : ℂ | (1 / 2 : ℝ) - 1 / 4 < s.re ∧ s.re < 2 + 1 / 4} := by
    intro s hs
    have hs_pos : 0 < s.re := by linarith [hs.1]
    have hω : DifferentiableAt ℂ (omegaMulSubOne K) s :=
      (omegaMulSubOne_differentiableOn_re_pos K s hs_pos).differentiableAt
        ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds hs_pos)
    have hp : DifferentiableAt ℂ (fun w : ℂ ↦ (y : ℂ) ^ w) s :=
      differentiableAt_id.const_cpow (Or.inl hy0)
    exact ((hω.pow k).mul hp).differentiableWithinAt
  have hdiv_eq (s : ℂ) (hs0 : s ≠ 0) (hs1 : s ≠ 1) :
      g s / (s - 1) ^ k = completedDedekindZetaOmega K s ^ k * (y : ℂ) ^ s := by
    dsimp only [g]
    rw [omegaMulSubOne_eq_mul_of_ne K hs0 hs1, mul_pow]
    have hsub : (s - 1) ^ k ≠ 0 := pow_ne_zero k (sub_ne_zero.mpr hs1)
    field_simp [hsub]
  obtain ⟨B, T₀, hB, hT₀, hdec⟩ :=
    exists_norm_completedDedekindZetaOmega_le_strip K (1 / 2) 2 k hk hy
  have hdecay : ∃ B' T₀' : ℝ, 0 < B' ∧ |(1 : ℂ).im| + 1 ≤ T₀' ∧
      ∀ σ t : ℝ, σ ∈ Icc (1 / 2 : ℝ) 2 → T₀' ≤ |t| →
        ‖g ((σ : ℂ) + (t : ℂ) * I) / (((σ : ℂ) + (t : ℂ) * I) - 1) ^ k‖ ≤ B' / (1 + t ^ 2) := by
    refine ⟨B, T₀, hB, by simpa using hT₀, fun σ t hσ ht ↦ ?_⟩
    set s : ℂ := (σ : ℂ) + (t : ℂ) * I
    have hs0 : s ≠ 0 := fun h ↦ by
      have := congrArg Complex.re h
      simp [s] at this
      linarith [hσ.1]
    have hs1 : s ≠ 1 := fun h ↦ by
      have ht0 : t = 0 := by simpa [s] using congrArg Complex.im h
      rw [ht0, abs_zero] at ht
      linarith
    rw [hdiv_eq s hs0 hs1]
    exact hdec σ t hσ ht
  obtain ⟨_, hint_half, hshift⟩ := vertical_contour_shift_pole (g := g) (a := 1 / 2) (b := 2)
    (ε := 1 / 4) (s₀ := 1) (m := k) hk (by norm_num) (by norm_num) (by norm_num) hg_diff hdecay
  have hline_half (t : ℝ) :
      g (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * I) / ((((1 / 2 : ℝ) : ℂ) + (t : ℂ) * I) - 1) ^ k =
        completedDedekindZetaOmega K ((1 / 2 : ℂ) + (t : ℂ) * I) ^ k *
          (y : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I) := by
    have hcast : (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * I) = (1 / 2 : ℂ) + (t : ℂ) * I := by
      push_cast; rfl
    rw [hcast]
    refine hdiv_eq _ ?_ ?_
    · intro h; have := congrArg Complex.re h; norm_num at this
    · intro h; have := congrArg Complex.re h; norm_num at this
  have hline_two (t : ℝ) :
      g (((2 : ℝ) : ℂ) + (t : ℂ) * I) / ((((2 : ℝ) : ℂ) + (t : ℂ) * I) - 1) ^ k =
        completedDedekindZetaOmega K (((2 : ℝ) : ℂ) + (t : ℂ) * I) ^ k *
          (y : ℂ) ^ (((2 : ℝ) : ℂ) + (t : ℂ) * I) := by
    refine hdiv_eq _ ?_ ?_
    · intro h; have := congrArg Complex.re h; norm_num at this
    · intro h; have := congrArg Complex.re h; norm_num at this
  have hres : TauCeti.Contour.residue (fun s ↦ g s / (s - 1) ^ k) 1 = residueTermH K k (y : ℂ) := by
    rw [residueTermH_def]
    refine residue_congr_nhdsNE ?_
    have hne0 : ∀ᶠ s : ℂ in 𝓝[≠] 1, s ≠ 0 :=
      nhdsWithin_le_nhds (isOpen_ne.mem_nhds one_ne_zero)
    filter_upwards [self_mem_nhdsWithin, hne0] with s hs1 hs0
    exact hdiv_eq s hs0 (Set.mem_compl_singleton_iff.mp hs1)
  have hint_half' : Integrable (fun t : ℝ ↦
      completedDedekindZetaOmega K ((1 / 2 : ℂ) + (t : ℂ) * I) ^ k *
        (y : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)) :=
    (funext hline_half) ▸ hint_half
  refine ⟨hint_half', ?_⟩
  have hv_two : verticalLineIntegral 2 (fun s ↦ g s / (s - 1) ^ k) =
      seriesTermH K k (((y : ℂ)⁻¹) ^ 2) := by
    have h1 := verticalLineIntegral_omega_pow_eq_seriesTermH K k hk one_pos hy
    rw [show (1 + 1 : ℝ) = 2 by norm_num, Complex.ofReal_inv, verticalLineIntegral_def] at h1
    rw [verticalLineIntegral_def, integral_congr_ae (Eventually.of_forall hline_two), h1]
  have hv_half : verticalLineIntegral (1 / 2) (fun s ↦ g s / (s - 1) ^ k) =
      verticalLineIntegral (1 / 2) (fun s ↦ completedDedekindZetaOmega K s ^ k * (y : ℂ) ^ s) := by
    rw [verticalLineIntegral_def, verticalLineIntegral_def]
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
    dsimp only
    rw [hline_half t]
    push_cast
    rfl
  rw [hv_two, hres, hv_half] at hshift
  linear_combination -hshift

/-- Eq. (4.10) combined with Eq. (4.11)
(`Number_field_extension_of_Ramanujan_id._Bansal.tex:651–656`): vertical contour shift of
$\Omega_K^k(s) y^s$ from $\mathrm{Re}(s) = \frac{1}{2}$ across the $k$-th order pole at
$s = 1$. -/
theorem verticalLineIntegral_omega_pow_shift (K : Type*) [Field K] [NumberField K]
    (k : ℕ) (hk : 1 ≤ k) {y : ℝ} (hy : 0 < y) :
    verticalLineIntegral (1 / 2) (fun s ↦ completedDedekindZetaOmega K s ^ k * (y : ℂ) ^ s) =
      seriesTermH K k (((y : ℂ)⁻¹) ^ 2) - residueTermH K k (y : ℂ) :=
  (omega_pow_shift_core K k hk hy).2

/-! ### 3. Theorem 2.3: Titchmarsh Integral Evaluation and Transformation Formula -/

private lemma titchmarsh_omega_eval (K : Type*) [Field K] [NumberField K]
    (k : ℕ) (hk : 1 ≤ k) {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (hαβ : α * β = 1) :
    numberFieldHInt K k (β : ℂ) =
      ((4 * (-8 : ℝ) ^ (k - 1) / Real.pi : ℝ) : ℂ) *
        ∫ t in Set.Ioi (0 : ℝ),
          generalizedRiemannXi K ((t / 2 : ℝ) : ℂ) ^ k / ((1 + t ^ 2 : ℝ) : ℂ) ^ k *
            Complex.cos ((t / 2 * Real.log α : ℝ) : ℂ) := by
  set F : ℂ → ℂ := fun s ↦ (2 : ℂ) ^ k * entireXi K s ^ (k - 1) / (s * (1 - s)) ^ k
  have hFeven : ∀ t : ℝ, F (1 / 2 - (t : ℂ) * I) = F (1 / 2 + (t : ℂ) * I) := fun t ↦ by
    dsimp only [F]
    have h1 : 1 - ((1 / 2 : ℂ) + (t : ℂ) * I) = 1 / 2 - (t : ℂ) * I := by ring
    rw [← h1, entireXi_one_sub]
    congr 2
    ring
  have hF_mul_xi (u : ℝ) :
      F ((1 / 2 : ℂ) + (u : ℂ) * I) * entireXi K ((1 / 2 : ℂ) + (u : ℂ) * I) =
        (-1 : ℂ) ^ k * completedDedekindZetaOmega K ((1 / 2 : ℂ) + (u : ℂ) * I) ^ k := by
    set s : ℂ := (1 / 2 : ℂ) + (u : ℂ) * I
    have hs0 : ∀ n : ℕ, s ≠ -(n : ℂ) := fun n h ↦ by
      have := congrArg Complex.re h
      simp [s] at this
      linarith [Nat.cast_nonneg (α := ℝ) n]
    have hs1 : s ≠ 1 := fun h ↦ by
      have := congrArg Complex.re h
      simp [s] at this
    have hden_ne : s * (1 - s) ≠ 0 := by
      have hval : s * (1 - s) = (((1 / 4 + u ^ 2 : ℝ) : ℂ)) := by
        dsimp only [s]
        calc ((1 / 2 : ℂ) + (u : ℂ) * I) * (1 - ((1 / 2 : ℂ) + (u : ℂ) * I))
            = 1 / 4 - (u : ℂ) ^ 2 * (I * I) := by ring
          _ = 1 / 4 + (u : ℂ) ^ 2 := by rw [Complex.I_mul_I]; ring
          _ = _ := by push_cast; ring
      rw [hval]
      exact Complex.ofReal_ne_zero.mpr (by positivity)
    dsimp only [F]
    rw [div_mul_eq_mul_div, mul_assoc, ← pow_succ, Nat.sub_add_cancel hk,
      entireXi_eq_mul_omega K hs0 hs1]
    have hterm : (2 : ℂ) ^ k * ((1 / 2 : ℂ) * s * (s - 1) * completedDedekindZetaOmega K s) ^ k =
        (-1 : ℂ) ^ k * (s * (1 - s)) ^ k * completedDedekindZetaOmega K s ^ k := by
      rw [← mul_pow, ← mul_pow, ← mul_pow]
      congr 1
      ring
    rw [hterm]
    have hden_pow : (s * (1 - s)) ^ k ≠ 0 := pow_ne_zero k hden_ne
    field_simp [hden_pow]
  have hint : Integrable (fun u : ℝ ↦
      F ((1 / 2 : ℂ) + (u : ℂ) * I) * generalizedRiemannXi K (u : ℂ)) := by
    have h1 := (omega_pow_shift_core K k hk one_pos).1
    have h1' : Integrable (fun u : ℝ ↦
        completedDedekindZetaOmega K ((1 / 2 : ℂ) + (u : ℂ) * I) ^ k) := by
      simpa only [Complex.ofReal_one, Complex.one_cpow, mul_one] using h1
    have hfun : (fun u : ℝ ↦ F ((1 / 2 : ℂ) + (u : ℂ) * I) * generalizedRiemannXi K (u : ℂ)) =
        fun u : ℝ ↦ (-1 : ℂ) ^ k * completedDedekindZetaOmega K ((1 / 2 : ℂ) + (u : ℂ) * I) ^ k :=
      funext fun u ↦ by rw [generalizedRiemannXi_def]; exact hF_mul_xi u
    rw [hfun]
    exact h1'.const_mul _
  have htitch := titchmarsh_xi_integral K hFeven (Real.log α / 2) hint
  have hexp : Real.exp (2 * (Real.log α / 2)) = α := by
    rw [show 2 * (Real.log α / 2) = Real.log α by ring, Real.exp_log hα]
  rw [hexp] at htitch
  have hlhs :
      (∫ t in Set.Ioi (0 : ℝ),
          F ((1 / 2 : ℂ) + ((t / 2 : ℝ) : ℂ) * I) *
            generalizedRiemannXi K ((t / 2 : ℝ) : ℂ) *
            Complex.cos ((Real.log α / 2 * t : ℝ) : ℂ)) =
        (8 : ℂ) ^ k * ∫ t in Set.Ioi (0 : ℝ),
          generalizedRiemannXi K ((t / 2 : ℝ) : ℂ) ^ k / ((1 + t ^ 2 : ℝ) : ℂ) ^ k *
            Complex.cos ((t / 2 * Real.log α : ℝ) : ℂ) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    dsimp only [F]
    rw [← generalizedRiemannXi_def]
    have hden : ((1 / 2 : ℂ) + ((t / 2 : ℝ) : ℂ) * I) *
        (1 - ((1 / 2 : ℂ) + ((t / 2 : ℝ) : ℂ) * I)) = ((1 + t ^ 2 : ℝ) : ℂ) / 4 := by
      calc ((1 / 2 : ℂ) + ((t / 2 : ℝ) : ℂ) * I) *
            (1 - ((1 / 2 : ℂ) + ((t / 2 : ℝ) : ℂ) * I))
          = 1 / 4 - ((t / 2 : ℝ) : ℂ) ^ 2 * (I * I) := by ring
        _ = 1 / 4 + ((t / 2 : ℝ) : ℂ) ^ 2 := by rw [Complex.I_mul_I]; ring
        _ = ((1 + t ^ 2 : ℝ) : ℂ) / 4 := by push_cast; ring
    have h1t : ((1 + t ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
    rw [hden, div_pow, show Real.log α / 2 * t = t / 2 * Real.log α by ring]
    have hpow : generalizedRiemannXi K ((t / 2 : ℝ) : ℂ) ^ (k - 1) *
        generalizedRiemannXi K ((t / 2 : ℝ) : ℂ) =
        generalizedRiemannXi K ((t / 2 : ℝ) : ℂ) ^ k := by
      rw [← pow_succ, Nat.sub_add_cancel hk]
    have h8 : (2 : ℂ) ^ k * (4 : ℂ) ^ k = (8 : ℂ) ^ k := by rw [← mul_pow]; norm_num
    calc (2 : ℂ) ^ k * generalizedRiemannXi K ((t / 2 : ℝ) : ℂ) ^ (k - 1) /
          (((1 + t ^ 2 : ℝ) : ℂ) ^ k / (4 : ℂ) ^ k) *
          generalizedRiemannXi K ((t / 2 : ℝ) : ℂ) *
          Complex.cos ((t / 2 * Real.log α : ℝ) : ℂ)
        = ((2 : ℂ) ^ k * (4 : ℂ) ^ k) *
          (generalizedRiemannXi K ((t / 2 : ℝ) : ℂ) ^ (k - 1) *
            generalizedRiemannXi K ((t / 2 : ℝ) : ℂ)) /
          ((1 + t ^ 2 : ℝ) : ℂ) ^ k * Complex.cos ((t / 2 * Real.log α : ℝ) : ℂ) := by
          field_simp [pow_ne_zero k h1t]
      _ = (8 : ℂ) ^ k * (generalizedRiemannXi K ((t / 2 : ℝ) : ℂ) ^ k /
            ((1 + t ^ 2 : ℝ) : ℂ) ^ k * Complex.cos ((t / 2 * Real.log α : ℝ) : ℂ)) := by
          rw [h8, hpow]; ring
  have hrhs_vli :
      verticalLineIntegral (1 / 2) (fun s ↦ F s * entireXi K s * (α : ℂ) ^ s) =
        (-1 : ℂ) ^ k * (seriesTermH K k (((α : ℂ)⁻¹) ^ 2) - residueTermH K k (α : ℂ)) := by
    rw [← verticalLineIntegral_omega_pow_shift K k hk hα,
      verticalLineIntegral_def, verticalLineIntegral_def]
    have hcongr : (∫ t : ℝ, F (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * I) *
          entireXi K (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * I) *
          (α : ℂ) ^ (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * I)) =
        (-1 : ℂ) ^ k * ∫ t : ℝ,
          completedDedekindZetaOmega K (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * I) ^ k *
            (α : ℂ) ^ (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * I) := by
      rw [← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
      dsimp only
      have hcast : ((1 / 2 : ℝ) : ℂ) = (1 / 2 : ℂ) := by push_cast; rfl
      rw [hcast, hF_mul_xi t]
      ring
    rw [hcongr]
    ring
  have hβ_eq : (α : ℂ)⁻¹ = (β : ℂ) := by
    have : α⁻¹ = β := inv_eq_of_mul_eq_one_right hαβ
    rw [← Complex.ofReal_inv, this]
  have hα_eq : (β : ℂ)⁻¹ = (α : ℂ) := by
    have : β⁻¹ = α := inv_eq_of_mul_eq_one_left hαβ
    rw [← Complex.ofReal_inv, this]
  have hsqrt_inv : ((α : ℂ) ^ (1 / 2 : ℂ))⁻¹ = (β : ℂ) ^ (1 / 2 : ℂ) := by
    rw [cpow_half_of_nonneg' hα.le, cpow_half_of_nonneg' hβ.le, ← Complex.ofReal_inv]
    congr 1
    exact inv_eq_of_mul_eq_one_right (by rw [← Real.sqrt_mul hα.le, hαβ, Real.sqrt_one])
  rw [hlhs, hrhs_vli] at htitch
  have hH_eq :
      (2 * Real.pi : ℂ) / (α : ℂ) ^ (1 / 2 : ℂ) *
          ((-1 : ℂ) ^ k * (seriesTermH K k (((α : ℂ)⁻¹) ^ 2) - residueTermH K k (α : ℂ))) =
        -(2 * Real.pi : ℂ) * (-1 : ℂ) ^ k * numberFieldHInt K k (β : ℂ) := by
    rw [div_eq_mul_inv, hsqrt_inv, hβ_eq, ← hα_eq, numberFieldHInt_def]
    ring
  rw [hH_eq] at htitch
  have hpi0 : (2 * Real.pi : ℂ) ≠ 0 :=
    mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  have hneg1_sq : ((-1 : ℂ) ^ k) ^ 2 = 1 := by
    rw [pow_two, ← mul_pow]
    norm_num
  have hconst : -((-1 : ℂ) ^ k * (8 : ℂ) ^ k) / (2 * Real.pi : ℂ) =
      ((4 * (-8 : ℝ) ^ (k - 1) / Real.pi : ℝ) : ℂ) := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    simp only [Nat.succ_sub_one, pow_succ]
    push_cast
    rw [show (-8 : ℂ) ^ m = (-1 : ℂ) ^ m * (8 : ℂ) ^ m by rw [← mul_pow]; norm_num]
    ring
  have hmul := congrArg (fun z : ℂ ↦ -((-1 : ℂ) ^ k) / (2 * Real.pi : ℂ) * z) htitch
  calc numberFieldHInt K k (β : ℂ)
      = -((-1 : ℂ) ^ k) / (2 * Real.pi : ℂ) *
          (-(2 * Real.pi : ℂ) * (-1 : ℂ) ^ k * numberFieldHInt K k (β : ℂ)) := by
        have : -((-1 : ℂ) ^ k) / (2 * Real.pi : ℂ) *
            (-(2 * Real.pi : ℂ) * (-1 : ℂ) ^ k) = 1 := by
          field_simp [hpi0]
          exact hneg1_sq
        rw [← mul_assoc, this, one_mul]
    _ = -((-1 : ℂ) ^ k) / (2 * Real.pi : ℂ) *
          ((8 : ℂ) ^ k * ∫ t in Set.Ioi (0 : ℝ),
            generalizedRiemannXi K ((t / 2 : ℝ) : ℂ) ^ k / ((1 + t ^ 2 : ℝ) : ℂ) ^ k *
              Complex.cos ((t / 2 * Real.log α : ℝ) : ℂ)) := hmul.symm
    _ = -((-1 : ℂ) ^ k * (8 : ℂ) ^ k) / (2 * Real.pi : ℂ) *
          ∫ t in Set.Ioi (0 : ℝ),
            generalizedRiemannXi K ((t / 2 : ℝ) : ℂ) ^ k / ((1 + t ^ 2 : ℝ) : ℂ) ^ k *
              Complex.cos ((t / 2 * Real.log α : ℝ) : ℂ) := by ring
    _ = _ := by rw [hconst]

/-- **Theorem 2.3** (`Number_field_extension_of_Ramanujan_id._Bansal.tex:321–334`, Eq. (2.3),
Eq. (4.12)): for any number field $K$, integer $k \ge 1$, and positive reals $\alpha, \beta$ with
$\alpha\beta = 1$,
$$\mathcal{H}_{K, k}(\alpha) = \mathcal{H}_{K, k}(\beta) =
\frac{4 (-8)^{k-1}}{\pi} \int_0^\infty
\frac{\Xi_K^k(t/2)}{(1 + t^2)^k}\cos\!\left(\frac{t}{2}\log\alpha\right) dt.$$ -/
theorem zetaPower_integral_eq_numberFieldHInt (K : Type*) [Field K] [NumberField K]
    (k : ℕ) (hk : 1 ≤ k) {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (hαβ : α * β = 1) :
    numberFieldHInt K k (α : ℂ) = numberFieldHInt K k (β : ℂ) ∧
      numberFieldHInt K k (α : ℂ) =
        ((4 * (-8 : ℝ) ^ (k - 1) / Real.pi : ℝ) : ℂ) *
          ∫ t in Set.Ioi (0 : ℝ),
            generalizedRiemannXi K ((t / 2 : ℝ) : ℂ) ^ k / ((1 + t ^ 2 : ℝ) : ℂ) ^ k *
              Complex.cos ((t / 2 * Real.log α : ℝ) : ℂ) := by
  have h1 := titchmarsh_omega_eval K k hk hα hβ hαβ
  have h2 := titchmarsh_omega_eval K k hk hβ hα (by linarith)
  have hlog : Real.log β = -Real.log α := by
    rw [show β = α⁻¹ from (inv_eq_of_mul_eq_one_right hαβ).symm, Real.log_inv]
  have hcos :
      (∫ t in Set.Ioi (0 : ℝ),
          generalizedRiemannXi K ((t / 2 : ℝ) : ℂ) ^ k / ((1 + t ^ 2 : ℝ) : ℂ) ^ k *
            Complex.cos ((t / 2 * Real.log β : ℝ) : ℂ)) =
        ∫ t in Set.Ioi (0 : ℝ),
          generalizedRiemannXi K ((t / 2 : ℝ) : ℂ) ^ k / ((1 + t ^ 2 : ℝ) : ℂ) ^ k *
            Complex.cos ((t / 2 * Real.log α : ℝ) : ℂ) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    rw [hlog, show ((t / 2 * -Real.log α : ℝ) : ℂ) = -((t / 2 * Real.log α : ℝ) : ℂ) by
      push_cast; ring, Complex.cos_neg]
  rw [hcos] at h2
  exact ⟨h2.trans h1.symm, h2⟩

/-- Auxiliary modular transformation for the positive-sign partner `numberFieldH K k x =
\sqrt{x} S_{K, k}(x^2) + R_1^{(k)}(x)/\sqrt{x}` and its residue-shifted relation to
`numberFieldHInt K k x = \mathcal{H}_{K, k}(x)` and the generalized Riemann $\Xi$-integral. -/
theorem zetaPower_transformation (K : Type*) [Field K] [NumberField K]
    (k : ℕ) (hk : 1 ≤ k) {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (hαβ : α * β = 1) :
    numberFieldH K k (α : ℂ) = numberFieldH K k (β : ℂ) ∧
      (residueTermH K k (α : ℂ) / (α : ℂ) ^ (1 / 2 : ℂ) +
         residueTermH K k (β : ℂ) / (β : ℂ) ^ (1 / 2 : ℂ)) -
        numberFieldH K k (α : ℂ) =
        ((4 * (-8 : ℝ) ^ (k - 1) / Real.pi : ℝ) : ℂ) *
          ∫ t in Set.Ioi (0 : ℝ),
            generalizedRiemannXi K ((t / 2 : ℝ) : ℂ) ^ k / ((1 + t ^ 2 : ℝ) : ℂ) ^ k *
              Complex.cos ((t / 2 * Real.log α : ℝ) : ℂ) := by
  have hdiff (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (hab : a * b = 1) :
      (residueTermH K k (a : ℂ) / (a : ℂ) ^ (1 / 2 : ℂ) +
         residueTermH K k (b : ℂ) / (b : ℂ) ^ (1 / 2 : ℂ)) -
        numberFieldH K k (a : ℂ) =
        numberFieldHInt K k (a : ℂ) := by
    have hb_eq : (a : ℂ)⁻¹ = (b : ℂ) := by
      rw [← Complex.ofReal_inv, inv_eq_of_mul_eq_one_right hab]
    have hsqrt_eq : (a : ℂ) ^ (1 / 2 : ℂ) = ((b : ℂ) ^ (1 / 2 : ℂ))⁻¹ := by
      rw [cpow_half_of_nonneg' ha.le, cpow_half_of_nonneg' hb.le, ← Complex.ofReal_inv]
      congr 1
      exact (inv_eq_of_mul_eq_one_left
        (by rw [← Real.sqrt_mul ha.le, hab, Real.sqrt_one])).symm
    rw [numberFieldH_def, numberFieldHInt_def, hb_eq]
    rw [div_eq_mul_inv (residueTermH K k (b : ℂ)), ← hsqrt_eq]
    ring
  obtain ⟨hHInt_eq, hHInt_int⟩ := zetaPower_integral_eq_numberFieldHInt K k hk hα hβ hαβ
  have hd1 := hdiff α β hα hβ hαβ
  have hd2 := hdiff β α hβ hα (by linarith)
  refine ⟨?_, hd1.trans hHInt_int⟩
  linear_combination -(hd1 - hd2 + hHInt_eq)

/-! ### 4. Corollaries 2.4 and 2.5: $k = 1$ and the Jacobi Theta Transformation -/

/-- Closed form of the auxiliary positive-sign partner `numberFieldH K 1 x` for positive real
$x$. -/
theorem numberFieldH_one_eq (K : Type*) [Field K] [NumberField K] {x : ℝ} (hx : 0 < x) :
    numberFieldH K 1 (x : ℂ) =
      (Real.sqrt x : ℂ) * seriesTermH K 1 ((x : ℂ) ^ 2) +
        ((Real.sqrt (absDiscr K * x) * dedekindZetaResidueH K /
          (2 * Real.pi) ^ nrComplexPlaces K : ℝ) : ℂ) := by
  rw [numberFieldH_def, cpow_half_of_nonneg' hx.le, residueTermH_one K hx]
  congr 1
  have hreal :
      (Real.sqrt (absDiscr K) * x * dedekindZetaResidueH K /
          (2 * Real.pi) ^ nrComplexPlaces K) / Real.sqrt x =
        Real.sqrt (absDiscr K * x) * dedekindZetaResidueH K /
          (2 * Real.pi) ^ nrComplexPlaces K := by
    have hsx : Real.sqrt x ≠ 0 := (Real.sqrt_pos.mpr hx).ne'
    rw [Real.sqrt_mul (absDiscr_pos K).le]
    field_simp [hsx]
    rw [Real.sq_sqrt hx.le]
    ring
  rw [← Complex.ofReal_div, hreal]

/-- Closed form of `numberFieldHInt K 1 x = \mathcal{H}_{K, 1}(x)` for positive real $x$
(Corollary 2.4, `Number_field_extension_of_Ramanujan_id._Bansal.tex:343`, `arXiv:2610.21800v2`).
-/
theorem numberFieldHInt_one_eq (K : Type*) [Field K] [NumberField K] {x : ℝ} (hx : 0 < x) :
    numberFieldHInt K 1 (x : ℂ) =
      (Real.sqrt x : ℂ) *
        (((Real.sqrt (absDiscr K) * dedekindZetaResidueH K /
            ((2 * Real.pi) ^ nrComplexPlaces K * x) : ℝ) : ℂ) -
          seriesTermH K 1 ((x : ℂ) ^ 2)) := by
  rw [numberFieldHInt_def, cpow_half_of_nonneg' hx.le, ← Complex.ofReal_inv,
    residueTermH_one K (inv_pos.mpr hx)]
  congr 2
  have hreal :
      Real.sqrt (absDiscr K) * x⁻¹ * dedekindZetaResidueH K /
          (2 * Real.pi) ^ nrComplexPlaces K =
        Real.sqrt (absDiscr K) * dedekindZetaResidueH K /
          ((2 * Real.pi) ^ nrComplexPlaces K * x) := by
    ring
  rw [hreal]

/-- **Corollary 2.4** (`Number_field_extension_of_Ramanujan_id._Bansal.tex:336–345`,
`arXiv:2610.21800v2`): number-field Jacobi theta transformation and generalized Riemann
$\Xi$-integral representation. -/
theorem numberField_jacobi_theta_transformation (K : Type*) [Field K] [NumberField K]
    {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (hαβ : α * β = 1) :
    numberFieldH K 1 (α : ℂ) = numberFieldH K 1 (β : ℂ) ∧
      numberFieldHInt K 1 (α : ℂ) = numberFieldHInt K 1 (β : ℂ) ∧
      numberFieldHInt K 1 (α : ℂ) =
        ((4 / Real.pi : ℝ) : ℂ) *
          ∫ t in Set.Ioi (0 : ℝ),
            generalizedRiemannXi K ((t / 2 : ℝ) : ℂ) / ((1 + t ^ 2 : ℝ) : ℂ) *
              Complex.cos ((t / 2 * Real.log α : ℝ) : ℂ) := by
  have hH := (zetaPower_transformation K 1 le_rfl hα hβ hαβ).1
  obtain ⟨hHInt_eq, hHInt_int⟩ := zetaPower_integral_eq_numberFieldHInt K 1 le_rfl hα hβ hαβ
  refine ⟨hH, hHInt_eq, ?_⟩
  rw [hHInt_int]
  simp only [Nat.sub_self, pow_zero, mul_one, pow_one]

private lemma seriesTermH_rat_one_eq {x : ℝ} (hx : 0 < x) :
    seriesTermH ℚ 1 ((x : ℂ) ^ 2) =
      ((2 * ∑' n : ℕ, Real.exp (-Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 * x ^ 2) : ℝ) : ℂ) := by
  rw [seriesTermH_def, Complex.ofReal_mul, Complex.ofReal_tsum]
  simp only [Complex.ofReal_ofNat, ← tsum_mul_left]
  refine tsum_congr fun n ↦ ?_
  rw [idealDivisorCount_one, idealNormCount_rat (Nat.succ_ne_zero n), Nat.cast_one, one_mul,
    one_mul, one_mul, nrRealPlaces_rat, nrComplexPlaces_rat, Module.finrank_self ℚ,
    absDiscr_rat]
  have harg :
      ((2 : ℂ) ^ (0 : ℕ) * ((Real.pi : ℝ) : ℂ) ^ ((1 : ℕ) / (2 : ℂ)) *
        ((n + 1 : ℕ) : ℂ) * ((x : ℂ) ^ 2) ^ (1 / 2 : ℂ)) /
        ((1 : ℝ) : ℂ) ^ ((1 : ℂ) / 2) =
      ((Real.sqrt Real.pi * ((n + 1 : ℕ) : ℝ) * x : ℝ) : ℂ) := by
    rw [pow_zero, one_mul, Nat.cast_one, Complex.ofReal_one, Complex.one_cpow, div_one,
      ← Complex.ofReal_pow, cpow_half_of_nonneg' (sq_nonneg x), Real.sqrt_sq hx.le,
      cpow_half_of_nonneg' Real.pi_pos.le]
    push_cast
    ring
  rw [harg, koshliakovZ_one_zero_eq_exp (by positivity) one_pos]
  have hexp_eq :
      -(Real.sqrt Real.pi * ((n + 1 : ℕ) : ℝ) * x) ^ 2 =
        -Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 * x ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt Real.pi_pos.le]
    ring
  rw [hexp_eq]
  push_cast
  ring

/-- Rational specialization of the positive-sign partner `numberFieldH ℚ 1 x` to the classical
positive Jacobi theta sum. -/
theorem numberFieldH_rat_one_eq {x : ℝ} (hx : 0 < x) :
    numberFieldH ℚ 1 (x : ℂ) =
      ((Real.sqrt x * (1 + 2 * ∑' n : ℕ, Real.exp (-Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 * x ^ 2)) :
          ℝ) : ℂ) := by
  rw [numberFieldH_one_eq ℚ hx, seriesTermH_rat_one_eq hx, absDiscr_rat, dedekindZetaResidueH_rat,
    nrComplexPlaces_rat]
  simp only [one_mul, mul_one, pow_zero, div_one]
  push_cast
  ring

/-- Rational specialization of `numberFieldHInt ℚ 1 x = \mathcal{H}_{\mathbb{Q}, 1}(x)` to
Hardy's Jacobi theta function `jacobiThetaH1 x = \mathcal{H}_1(x)` (Corollary 2.5). -/
theorem numberFieldHInt_rat_one_eq {x : ℝ} (hx : 0 < x) :
    numberFieldHInt ℚ 1 (x : ℂ) = (jacobiThetaH1 x : ℂ) := by
  rw [numberFieldHInt_one_eq ℚ hx, seriesTermH_rat_one_eq hx, absDiscr_rat,
    dedekindZetaResidueH_rat, nrComplexPlaces_rat, jacobiThetaH1_def]
  simp only [Real.sqrt_one, mul_one, pow_zero, one_mul, one_div]
  push_cast
  ring

/-- **Corollary 2.5** (`Number_field_extension_of_Ramanujan_id._Bansal.tex:347–349`, Eq. (1.3) at
`...:142–144`, `arXiv:2610.21800v2`): Jacobi's theta transformation and Hardy's Riemann
$\Xi$-integral representation for $\alpha\beta = 1$:
$$\mathcal{H}_1(\alpha) = \mathcal{H}_1(\beta) =
\frac{4}{\pi}\int_0^\infty \frac{\Xi(t/2)}{1 + t^2}\cos\!\left(\frac{t}{2}\log\alpha\right) dt.$$
-/
theorem jacobi_theta_transformation_and_integral {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hαβ : α * β = 1) :
    jacobiThetaH1 α = jacobiThetaH1 β ∧
      (jacobiThetaH1 α : ℂ) =
        ((4 / Real.pi : ℝ) : ℂ) *
          ∫ t in Set.Ioi (0 : ℝ),
            generalizedRiemannXi ℚ ((t / 2 : ℝ) : ℂ) / ((1 + t ^ 2 : ℝ) : ℂ) *
              Complex.cos ((t / 2 * Real.log α : ℝ) : ℂ) := by
  obtain ⟨_, hHInt, hInt⟩ := numberField_jacobi_theta_transformation ℚ hα hβ hαβ
  rw [numberFieldHInt_rat_one_eq hα, numberFieldHInt_rat_one_eq hβ] at hHInt
  rw [numberFieldHInt_rat_one_eq hα] at hInt
  exact ⟨Complex.ofReal_injective hHInt, hInt⟩

/-! ### 5. Corollaries 2.6 and 2.7: $k = 2$ and the Ramanujan–Koshliakov Formula -/

/-- Closed form of `numberFieldHInt K 2 x = \mathcal{H}_{K, 2}(x)` for positive real $x$
(Corollary 2.6, `Number_field_extension_of_Ramanujan_id._Bansal.tex:359–360`, `arXiv:2610.21800v2`).
-/
theorem numberFieldHInt_two_eq (K : Type*) [Field K] [NumberField K] {x : ℝ} (hx : 0 < x) :
    numberFieldHInt K 2 (x : ℂ) =
      ((absDiscr K * dedekindZetaResidueH K ^ 2 /
          ((2 * Real.pi) ^ (2 * nrComplexPlaces K) * Real.sqrt x) : ℝ) : ℂ) *
        (2 * (NumberField.eulerKroneckerConstant K : ℂ) +
          Complex.log ((absDiscr K / (Real.pi ^ Module.finrank ℚ K * x) : ℝ) : ℂ) -
          (Module.finrank ℚ K : ℂ) * (Real.eulerMascheroniConstant : ℂ) -
          2 * ((nrRealPlaces K + nrComplexPlaces K : ℕ) : ℂ) * Complex.log 2) -
        (Real.sqrt x : ℂ) * seriesTermH K 2 ((x : ℂ) ^ 2) := by
  rw [numberFieldHInt_def, cpow_half_of_nonneg' hx.le, ← Complex.ofReal_inv,
    residueTermH_two K (inv_pos.mpr hx), mul_sub, ← mul_assoc]
  congr 1
  have hpref :
      Real.sqrt x * (absDiscr K * dedekindZetaResidueH K ^ 2 * x⁻¹ /
          (2 * Real.pi) ^ (2 * nrComplexPlaces K)) =
        absDiscr K * dedekindZetaResidueH K ^ 2 /
          ((2 * Real.pi) ^ (2 * nrComplexPlaces K) * Real.sqrt x) := by
    have hsx : Real.sqrt x ≠ 0 := (Real.sqrt_pos.mpr hx).ne'
    field_simp [hx.ne', hsx]
    rw [Real.sq_sqrt hx.le]
    ring
  have hlogarg : absDiscr K * x⁻¹ / Real.pi ^ Module.finrank ℚ K =
      absDiscr K / (Real.pi ^ Module.finrank ℚ K * x) := by
    field_simp [hx.ne']
  rw [← Complex.ofReal_mul, hpref, hlogarg]

/-- **Corollary 2.6** (`Number_field_extension_of_Ramanujan_id._Bansal.tex:352–362`, Eq. (2.4),
`arXiv:2610.21800v2`): number-field Ramanujan–Koshliakov transformation and generalized Riemann
$\Xi$-integral representation:
$$\mathcal{H}_{K, 2}(\alpha) = \mathcal{H}_{K, 2}(\beta) =
-\frac{32}{\pi}\int_0^\infty \frac{\Xi_K^2(t/2)}{(1 + t^2)^2}
\cos\!\left(\frac{t}{2}\log\alpha\right) dt.$$ -/
theorem numberField_koshliakov_formula (K : Type*) [Field K] [NumberField K]
    {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (hαβ : α * β = 1) :
    numberFieldHInt K 2 (α : ℂ) = numberFieldHInt K 2 (β : ℂ) ∧
      numberFieldHInt K 2 (α : ℂ) =
        ((-32 / Real.pi : ℝ) : ℂ) *
          ∫ t in Set.Ioi (0 : ℝ),
            generalizedRiemannXi K ((t / 2 : ℝ) : ℂ) ^ 2 / ((1 + t ^ 2 : ℝ) : ℂ) ^ 2 *
              Complex.cos ((t / 2 * Real.log α : ℝ) : ℂ) := by
  obtain ⟨hEq, hInt⟩ := zetaPower_integral_eq_numberFieldHInt K 2 (by norm_num) hα hβ hαβ
  refine ⟨hEq, ?_⟩
  rw [hInt]
  congr 1
  congr 1
  norm_num

private lemma seriesTermH_rat_two_eq {x : ℝ} (hx : 0 < x) :
    seriesTermH ℚ 2 ((x : ℂ) ^ 2) =
      ((4 * ∑' n : ℕ, ((Nat.divisors (n + 1)).card : ℝ) *
        Real.besselK 0 (2 * ((n + 1 : ℕ) : ℝ) * Real.pi * x) : ℝ) : ℂ) := by
  rw [seriesTermH_def, Complex.ofReal_mul, Complex.ofReal_tsum]
  simp only [Complex.ofReal_ofNat, ← tsum_mul_left]
  refine tsum_congr fun n ↦ ?_
  rw [idealDivisorCount_rat_two (Nat.succ_ne_zero n), nrRealPlaces_rat, nrComplexPlaces_rat,
    Module.finrank_self ℚ, absDiscr_rat]
  simp only [mul_one, mul_zero]
  have harg :
      ((2 : ℂ) ^ (0 : ℕ) * ((Real.pi : ℝ) : ℂ) ^ (((2 : ℕ) : ℂ) / (2 : ℂ)) *
        ((n + 1 : ℕ) : ℂ) * ((x : ℂ) ^ 2) ^ (1 / 2 : ℂ)) /
        ((1 : ℝ) : ℂ) ^ (((2 : ℕ) : ℂ) / 2) =
      ((Real.pi * ((n + 1 : ℕ) : ℝ) * x : ℝ) : ℂ) := by
    rw [pow_zero, one_mul, Nat.cast_ofNat, div_self (two_ne_zero : (2 : ℂ) ≠ 0),
      Complex.cpow_one, Complex.ofReal_one, Complex.one_cpow, div_one,
      ← Complex.ofReal_pow, cpow_half_of_nonneg' (sq_nonneg x), Real.sqrt_sq hx.le]
    push_cast
    ring
  rw [harg, koshliakovZ_two_zero_eq_besselK (by positivity) one_pos,
    show 2 * (Real.pi * ((n + 1 : ℕ) : ℝ) * x) = 2 * ((n + 1 : ℕ) : ℝ) * Real.pi * x by ring]
  push_cast
  ring

/-- Rational specialization of `numberFieldHInt ℚ 2 x = \mathcal{H}_{\mathbb{Q}, 2}(x)` to the
Ramanujan–Koshliakov function `ramanujanKoshliakovH2 x = \mathcal{H}_2(x)` (Corollary 2.7). -/
theorem numberFieldHInt_rat_two_eq {x : ℝ} (hx : 0 < x) :
    numberFieldHInt ℚ 2 (x : ℂ) = (ramanujanKoshliakovH2 x : ℂ) := by
  rw [numberFieldHInt_two_eq ℚ hx, seriesTermH_rat_two_eq hx, absDiscr_rat,
    dedekindZetaResidueH_rat, nrRealPlaces_rat, nrComplexPlaces_rat, Module.finrank_self ℚ,
    NumberField.eulerKroneckerConstant_rat, ramanujanKoshliakovH2_def]
  simp only [one_pow, mul_one, mul_zero, pow_zero, one_mul, pow_one, add_zero, Nat.cast_one]
  have hlog :
      Complex.log ((1 / (Real.pi * x) : ℝ) : ℂ) - 2 * Complex.log 2 =
        -((Real.log (4 * Real.pi * x) : ℝ) : ℂ) := by
    have hpix : 0 < Real.pi * x := mul_pos Real.pi_pos hx
    have hreal : Real.log (1 / (Real.pi * x)) - 2 * Real.log 2 = -Real.log (4 * Real.pi * x) := by
      rw [one_div, Real.log_inv,
        show (4 : ℝ) * Real.pi * x = (2 : ℝ) ^ (2 : ℕ) * (Real.pi * x) by ring,
        Real.log_mul (by positivity) hpix.ne', Real.log_pow]
      push_cast
      ring
    have hc := congrArg ((↑) : ℝ → ℂ) hreal
    push_cast at hc
    rw [Complex.ofReal_log (by positivity : (0 : ℝ) ≤ 1 / (Real.pi * x)),
      show (Real.log 2 : ℂ) = Complex.log 2 by
        rw [Complex.ofReal_log (by norm_num : (0 : ℝ) ≤ 2)]; norm_num] at hc
    exact hc
  have hbracket :
      2 * (Real.eulerMascheroniConstant : ℂ) + Complex.log ((1 / (Real.pi * x) : ℝ) : ℂ) -
          (Real.eulerMascheroniConstant : ℂ) - 2 * Complex.log 2 =
        ((Real.eulerMascheroniConstant - Real.log (4 * Real.pi * x) : ℝ) : ℂ) := by
    calc 2 * (Real.eulerMascheroniConstant : ℂ) + Complex.log ((1 / (Real.pi * x) : ℝ) : ℂ) -
            (Real.eulerMascheroniConstant : ℂ) - 2 * Complex.log 2
        = (Real.eulerMascheroniConstant : ℂ) +
            (Complex.log ((1 / (Real.pi * x) : ℝ) : ℂ) - 2 * Complex.log 2) := by ring
      _ = (Real.eulerMascheroniConstant : ℂ) + -((Real.log (4 * Real.pi * x) : ℝ) : ℂ) := by
          rw [hlog]
      _ = _ := by push_cast; ring
  rw [hbracket]
  have hpref : (1 / Real.sqrt x : ℝ) = Real.sqrt x / x := by
    have hsx : Real.sqrt x ≠ 0 := (Real.sqrt_pos.mpr hx).ne'
    field_simp [hx.ne', hsx]
    rw [Real.sq_sqrt hx.le]
  rw [hpref]
  push_cast
  ring

/-- **Corollary 2.7** (`Number_field_extension_of_Ramanujan_id._Bansal.tex:365–367`, Eq. (1.4) at
`...:155–157`, `arXiv:2610.21800v2`): Dixit's extended Ramanujan–Koshliakov formula for
$\alpha, \beta > 0$ with $\alpha\beta = 1$:
$$\mathcal{H}_2(\alpha) = \mathcal{H}_2(\beta) =
-\frac{32}{\pi}\int_0^\infty \frac{\Xi^2(t/2)}{(1 + t^2)^2}
\cos\!\left(\frac{t}{2}\log\alpha\right) dt.$$ -/
theorem dixit_extended_ramanujan_koshliakov {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hαβ : α * β = 1) :
    (ramanujanKoshliakovH2 α : ℂ) = (ramanujanKoshliakovH2 β : ℂ) ∧
      (ramanujanKoshliakovH2 α : ℂ) =
        ((-32 / Real.pi : ℝ) : ℂ) *
          ∫ t in Set.Ioi (0 : ℝ),
            generalizedRiemannXi ℚ ((t / 2 : ℝ) : ℂ) ^ 2 / ((1 + t ^ 2 : ℝ) : ℂ) ^ 2 *
              Complex.cos ((t / 2 * Real.log α : ℝ) : ℂ) := by
  obtain ⟨hEq, hInt⟩ := numberField_koshliakov_formula ℚ hα hβ hαβ
  rw [numberFieldHInt_rat_two_eq hα, numberFieldHInt_rat_two_eq hβ] at hEq
  rw [numberFieldHInt_rat_two_eq hα] at hInt
  exact ⟨hEq, hInt⟩

end Papers.arxiv_2610_21800
