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

public import Papers.arxiv_2610_21800.Defs

import PaperLib.NumberTheory.ClassFieldHecke.HeckeIntegral
import PaperLib.NumberTheory.EulerProduct.MeisselMertens
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.SpecialFunctions.Gamma.Deligne
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.NumberTheory.Harmonic.GammaDeriv
import Mathlib.NumberTheory.Harmonic.ZetaAsymp
import Mathlib.NumberTheory.LSeries.Convolution
import Mathlib.NumberTheory.LSeries.RiemannZeta
import TauCeti.NumberTheory.ArithmeticDirichletSeries.Estimates

/-!
# Dirichlet Series, Titchmarsh Integral Formula, and Laurent Expansions at `s = 1`

This module proves the Dirichlet series identities, rational-field specializations,
number-field Titchmarsh integral formula, and Laurent-series / residue evaluations at `s = 1`
used in Bansal (`arXiv:2610.21800`), all under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2610_21800.lSeriesSummable_idealNormCount`,
  `Papers.arxiv_2610_21800.dedekindZetaCont_eq_tsum_idealNormCount`,
  `Papers.arxiv_2610_21800.dedekindZetaCont_pow_eq_tsum_idealDivisorCount`,
  `Papers.arxiv_2610_21800.summable_idealDivisorCount_mul_rpow`
* `Papers.arxiv_2610_21800.nrRealPlaces_rat`, `Papers.arxiv_2610_21800.nrComplexPlaces_rat`,
  `Papers.arxiv_2610_21800.absDiscr_rat`, `Papers.arxiv_2610_21800.dedekindZetaResidueH_rat`,
  `Papers.arxiv_2610_21800.idealNormCount_rat`,
  `Papers.arxiv_2610_21800.idealDivisorCount_rat_two`
* `Papers.arxiv_2610_21800.titchmarsh_xi_integral`
* `Papers.arxiv_2610_21800.hasDerivAt_Gamma_pow_one`,
  `Papers.arxiv_2610_21800.hasDerivAt_Gamma_half_pow_one`,
  `Papers.arxiv_2610_21800.hasDerivAt_cpow_at_one`
* `Papers.arxiv_2610_21800.omegaMulSubOne`,
* `Papers.arxiv_2610_21800.analyticAt_omegaMulSubOne_one`,
  `Papers.arxiv_2610_21800.omegaMulSubOne_eventuallyEq_mul`,
  `Papers.arxiv_2610_21800.omegaMulSubOne_one`,
  `Papers.arxiv_2610_21800.deriv_dedekindZetaMulSubOne_one_div_residue_eq`,
  `Papers.arxiv_2610_21800.hasDerivAt_omegaMulSubOne_one`
* `Papers.arxiv_2610_21800.eulerKroneckerConst_rat`,
  `Papers.arxiv_2610_21800.residueTermH_one`, `Papers.arxiv_2610_21800.residueTermH_two`,
  `Papers.arxiv_2610_21800.residueTermG_rat`

## Source correspondence

* `Number_field_extension_of_Ramanujan_id._Bansal.tex` (`arXiv:2610.21800v2`):
  - Eqs. (1.5), (1.11) (`...:169–172, 203–205`): `lSeriesSummable_idealNormCount`,
    `dedekindZetaCont_eq_tsum_idealNormCount`, `dedekindZetaCont_pow_eq_tsum_idealDivisorCount`,
    `summable_idealDivisorCount_mul_rpow`
  - Eq. (3.7) (`...:484`): `titchmarsh_xi_integral`
  - Eqs. (3.9)–(3.12) (`...:494–509`): `hasDerivAt_Gamma_pow_one`,
    `hasDerivAt_Gamma_half_pow_one`, `hasDerivAt_cpow_at_one`, `omegaMulSubOne`,
    `deriv_dedekindZetaMulSubOne_one_div_residue_eq`, `hasDerivAt_omegaMulSubOne_one`
  - Eq. (4.8) (`...:610`) and proofs of Corollaries 2.4 and 2.6: `residueTermG_rat`,
    `residueTermH_one`, `residueTermH_two`, `eulerKroneckerConst_rat`
-/

public section

noncomputable section

open Complex Filter MeasureTheory NumberField NumberField.Hecke NumberField.InfinitePlace Set
  TauCeti.Contour Topology
open scoped BigOperators LSeries.notation nonZeroDivisors NumberField Real

namespace Papers.arxiv_2610_21800

/-! ### 1. Ideal Norm and $k$-Fold Divisor Dirichlet Series -/

private theorem idealNormCount_eq_dedekindZetaCoeff (K : Type*) [Field K] [NumberField K]
    {n : ℕ} (hn : n ≠ 0) :
    idealNormCount K n = TauCeti.dedekindZetaCoeff K n :=
  TauCeti.card_normFiber_eq_dedekindZetaCoeff K hn

/-- The Dirichlet series with ideal-norm-count coefficients converges absolutely for
$\mathrm{Re}(s) > 1$. -/
theorem lSeriesSummable_idealNormCount (K : Type*) [Field K] [NumberField K]
    {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable (fun n ↦ (idealNormCount K n : ℂ)) s := by
  refine ((TauCeti.LSeriesSummable_dedekindZetaCoeff_iff (K := K)).mpr hs).congr fun n ↦ ?_
  by_cases hn : n = 0
  · subst hn; simp
  · simp [LSeries.term_of_ne_zero hn, idealNormCount_eq_dedekindZetaCoeff K hn]

private theorem lSeries_idealNormCount_eq_dedekindZetaCont (K : Type*) [Field K] [NumberField K]
    {s : ℂ} (hs : 1 < s.re) :
    NumberField.Hecke.dedekindZetaCont K s = LSeries (fun n ↦ (idealNormCount K n : ℂ)) s := by
  rw [dedekindZetaCont_eq_dedekindZeta_of_one_lt_re hs,
    TauCeti.dedekindZeta_eq_LSeries_dedekindZetaCoeff]
  exact LSeries_congr (fun {n} hn ↦ by rw [idealNormCount_eq_dedekindZetaCoeff K hn]) s

/-- For $\mathrm{Re}(s) > 1$, the meromorphic Dedekind zeta function agrees with the
absolutely convergent ideal-norm Dirichlet series. -/
theorem dedekindZetaCont_eq_tsum_idealNormCount (K : Type*) [Field K] [NumberField K]
    {s : ℂ} (hs : 1 < s.re) :
    Summable (fun m : ℕ ↦ (idealNormCount K (m + 1) : ℂ) / ((m + 1 : ℕ) : ℂ) ^ s) ∧
      NumberField.Hecke.dedekindZetaCont K s =
        ∑' m : ℕ, (idealNormCount K (m + 1) : ℂ) / ((m + 1 : ℕ) : ℂ) ^ s := by
  have hsum := lSeriesSummable_idealNormCount K hs
  have hterm : ∀ m : ℕ, LSeries.term (fun n ↦ (idealNormCount K n : ℂ)) s (m + 1) =
      (idealNormCount K (m + 1) : ℂ) / ((m + 1 : ℕ) : ℂ) ^ s := fun m ↦ by simp
  refine ⟨((summable_nat_add_iff 1).mpr hsum).congr hterm, ?_⟩
  rw [lSeries_idealNormCount_eq_dedekindZetaCont K hs, LSeries, hsum.tsum_eq_zero_add,
    LSeries.term_zero, zero_add]
  exact tsum_congr hterm

private theorem lSeries_idealDivisorCount (K : Type*) [Field K] [NumberField K]
    (k : ℕ) {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable (fun n ↦ (idealDivisorCount K k n : ℂ)) s ∧
      NumberField.Hecke.dedekindZetaCont K s ^ k =
        LSeries (fun n ↦ (idealDivisorCount K k n : ℂ)) s := by
  induction k with
  | zero =>
    have hterm : ∀ n : ℕ, LSeries.term (fun m ↦ (idealDivisorCount K 0 m : ℂ)) s n =
        if n = 1 then (1 : ℂ) else 0 := fun n ↦ by
      by_cases h0 : n = 0
      · subst h0; simp
      · rw [LSeries.term_of_ne_zero h0, idealDivisorCount_zero]
        by_cases h1 : n = 1
        · subst h1; simp
        · simp [h1]
    have hsum : LSeriesSummable (fun m ↦ (idealDivisorCount K 0 m : ℂ)) s := by
      change Summable (LSeries.term (fun m ↦ (idealDivisorCount K 0 m : ℂ)) s)
      rw [funext hterm]
      exact summable_of_ne_finset_zero (s := {1}) fun n hn ↦ by simp_all
    exact ⟨hsum, by rw [pow_zero, LSeries, funext hterm, tsum_ite_eq]⟩
  | succ k ih =>
    have hconv : (fun n ↦ (idealDivisorCount K (k + 1) n : ℂ)) =
        (fun n ↦ (idealDivisorCount K k n : ℂ)) ⍟ (fun n ↦ (idealNormCount K n : ℂ)) := by
      funext n
      rw [LSeries.convolution_def]
      dsimp only
      rw [Nat.sum_divisorsAntidiagonal
        (f := fun a b ↦ (idealDivisorCount K k a : ℂ) * (idealNormCount K b : ℂ)),
        idealDivisorCount_succ]
      push_cast; rfl
    have h1 := lSeriesSummable_idealNormCount K hs
    rw [hconv]
    exact ⟨ih.1.convolution h1, by
      rw [pow_succ, ih.2, lSeries_idealNormCount_eq_dedekindZetaCont K hs,
        LSeries_convolution' ih.1 h1]⟩

/-- For $\mathrm{Re}(s) > 1$ and $k \in \mathbb{N}$, the $k$-th power of the Dedekind zeta
function equals the Dirichlet series with $k$-fold ideal divisor coefficients. -/
theorem dedekindZetaCont_pow_eq_tsum_idealDivisorCount (K : Type*) [Field K] [NumberField K]
    (k : ℕ) {s : ℂ} (hs : 1 < s.re) :
    Summable (fun n : ℕ ↦ (idealDivisorCount K k (n + 1) : ℂ) / ((n + 1 : ℕ) : ℂ) ^ s) ∧
      NumberField.Hecke.dedekindZetaCont K s ^ k =
        ∑' n : ℕ, (idealDivisorCount K k (n + 1) : ℂ) / ((n + 1 : ℕ) : ℂ) ^ s := by
  obtain ⟨hsum, heq⟩ := lSeries_idealDivisorCount K k hs
  have hterm : ∀ n : ℕ, LSeries.term (fun m ↦ (idealDivisorCount K k m : ℂ)) s (n + 1) =
      (idealDivisorCount K k (n + 1) : ℂ) / ((n + 1 : ℕ) : ℂ) ^ s := fun n ↦ by simp
  refine ⟨((summable_nat_add_iff 1).mpr hsum).congr hterm, ?_⟩
  rw [heq, LSeries, hsum.tsum_eq_zero_add, LSeries.term_zero, zero_add]
  exact tsum_congr hterm

/-- For real $\sigma > 1$ and $k \in \mathbb{N}$, the real Dirichlet series of $k$-fold ideal
divisor counts is summable. -/
theorem summable_idealDivisorCount_mul_rpow (K : Type*) [Field K] [NumberField K]
    (k : ℕ) {σ : ℝ} (hσ : 1 < σ) :
    Summable (fun n : ℕ ↦ (idealDivisorCount K k (n + 1) : ℝ) * ((n + 1 : ℕ) : ℝ) ^ (-σ)) := by
  have hsum := (dedekindZetaCont_pow_eq_tsum_idealDivisorCount K k
    (s := (σ : ℂ)) (by simpa using hσ)).1.norm
  refine hsum.congr fun n ↦ ?_
  have hn_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  rw [norm_div, Complex.norm_natCast,
    show ((n + 1 : ℕ) : ℂ) = (((n + 1 : ℕ) : ℝ) : ℂ) by norm_cast,
    Complex.norm_cpow_eq_rpow_re_of_pos hn_pos, Complex.ofReal_re, Real.rpow_neg hn_pos.le,
    div_eq_mul_inv]

/-! ### 2. Rational-Field Specializations -/

/-- The rational field has exactly one real place. -/
theorem nrRealPlaces_rat : NumberField.InfinitePlace.nrRealPlaces ℚ = 1 :=
  NumberField.InfinitePlace.nrRealPlaces_eq_one_of_finrank_eq_one (Module.finrank_self ℚ)

/-- The rational field has no complex places. -/
theorem nrComplexPlaces_rat : NumberField.InfinitePlace.nrComplexPlaces ℚ = 0 :=
  NumberField.InfinitePlace.nrComplexPlaces_eq_zero_of_finrank_eq_one (Module.finrank_self ℚ)

/-- The absolute discriminant of $\mathbb{Q}$ is $1$. -/
theorem absDiscr_rat : absDiscr ℚ = 1 := by
  simp [absDiscr_def]

/-- The residue of the Dedekind zeta function of $\mathbb{Q}$ at $s = 1$ is $1$. -/
theorem dedekindZetaResidueH_rat : dedekindZetaResidueH ℚ = 1 := by
  rw [dedekindZetaResidueH_def]
  exact EulerProduct.dedekindZeta_residue_rat

/-- Over $\mathbb{Q}$, there is a unique nonzero integral ideal of each positive norm. -/
theorem idealNormCount_rat {n : ℕ} (hn : n ≠ 0) : idealNormCount ℚ n = 1 := by
  rw [idealNormCount_eq_dedekindZetaCoeff ℚ hn]
  exact TauCeti.dedekindZetaCoeff_rat n

/-- Over $\mathbb{Q}$, the $2$-fold ideal divisor count is the classical divisor function
$d(n)$. -/
theorem idealDivisorCount_rat_two {n : ℕ} (hn : n ≠ 0) :
    idealDivisorCount ℚ 2 n = (Nat.divisors n).card := by
  rw [idealDivisorCount_succ]
  calc
    ∑ d ∈ n.divisors, idealDivisorCount ℚ 1 d * idealNormCount ℚ (n / d)
        = ∑ _d ∈ n.divisors, 1 := by
      refine Finset.sum_congr rfl fun d hd ↦ ?_
      have hd_dvd : d ∣ n := Nat.dvd_of_mem_divisors hd
      have hd0 : d ≠ 0 := (Nat.pos_of_mem_divisors hd).ne'
      have hnd0 : n / d ≠ 0 := fun h ↦ hn (by rw [← Nat.mul_div_cancel' hd_dvd, h, mul_zero])
      rw [idealDivisorCount_one, idealNormCount_rat hd0, idealNormCount_rat hnd0, mul_one]
    _ = (Nat.divisors n).card := by simp

/-! ### 3. Number-Field Titchmarsh Integral Formula -/

private theorem generalizedRiemannXi_neg (K : Type*) [Field K] [NumberField K] (u : ℂ) :
    generalizedRiemannXi K (-u) = generalizedRiemannXi K u := by
  rw [generalizedRiemannXi_def, generalizedRiemannXi_def, entireXi_def, entireXi_def,
    show (1 / 2 : ℂ) + (-u) * I = 1 / 2 - u * I by ring, NumberField.dedekindXi_half_sub]

/-- Number-field analogue of Titchmarsh's cosine-to-vertical-line integral identity for the
generalized Riemann $\Xi$-function. -/
theorem titchmarsh_xi_integral (K : Type*) [Field K] [NumberField K]
    {F : ℂ → ℂ} (hFeven : ∀ t : ℝ, F (1 / 2 - (t : ℂ) * I) = F (1 / 2 + (t : ℂ) * I))
    (z : ℝ)
    (hint : Integrable (fun u : ℝ ↦ F ((1 / 2 : ℂ) + (u : ℂ) * I) *
      generalizedRiemannXi K (u : ℂ))) :
    ∫ t in Set.Ioi (0 : ℝ), F ((1 / 2 : ℂ) + ((t / 2 : ℝ) : ℂ) * I) *
        generalizedRiemannXi K ((t / 2 : ℝ) : ℂ) * Complex.cos ((z * t : ℝ) : ℂ) =
      (2 * Real.pi : ℂ) / ((Real.exp (2 * z) : ℝ) : ℂ) ^ (1 / 2 : ℂ) *
        verticalLineIntegral (1 / 2)
          (fun s ↦ F s * entireXi K s * ((Real.exp (2 * z) : ℝ) : ℂ) ^ s) := by
  set H : ℝ → ℂ := fun u ↦ F ((1 / 2 : ℂ) + (u : ℂ) * I) * generalizedRiemannXi K (u : ℂ)
  have hHeven : ∀ u : ℝ, H (-u) = H u := fun u ↦ by
    dsimp only [H]
    rw [Complex.ofReal_neg, generalizedRiemannXi_neg,
      show (1 / 2 : ℂ) + -(u : ℂ) * I = 1 / 2 - (u : ℂ) * I by ring, hFeven u]
  have hcos_int : Integrable (fun u : ℝ ↦ H u * Complex.cos ((2 * z * u : ℝ) : ℂ)) := by
    refine hint.norm.mono'
      (hint.aestronglyMeasurable.mul ((Complex.continuous_cos.comp (Complex.continuous_ofReal.comp
        (continuous_const.mul continuous_id))).aestronglyMeasurable))
      (Filter.Eventually.of_forall fun u ↦ ?_)
    rw [norm_mul (H u), ← Complex.ofReal_cos, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_of_le_one_right (norm_nonneg _) (Real.abs_cos_le_one _)
  have hsin_int : Integrable (fun u : ℝ ↦ H u * (Complex.sin ((2 * z * u : ℝ) : ℂ) * I)) := by
    refine hint.norm.mono'
      (hint.aestronglyMeasurable.mul (((Complex.continuous_sin.comp (Complex.continuous_ofReal.comp
        (continuous_const.mul continuous_id))).mul continuous_const).aestronglyMeasurable))
      (Filter.Eventually.of_forall fun u ↦ ?_)
    rw [norm_mul, norm_mul (Complex.sin _), Complex.norm_I, mul_one, ← Complex.ofReal_sin,
      Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_of_le_one_right (norm_nonneg _) (Real.abs_sin_le_one _)
  have hsin_zero : (∫ u : ℝ, H u * (Complex.sin ((2 * z * u : ℝ) : ℂ) * I)) = 0 := by
    have hcomp := MeasureTheory.Measure.integral_comp_div
      (fun u : ℝ ↦ H u * (Complex.sin ((2 * z * u : ℝ) : ℂ) * I)) (-1)
    simp only [div_neg, div_one, abs_neg, abs_one, one_smul] at hcomp
    have hneg : (∫ u : ℝ, H u * (Complex.sin ((2 * z * u : ℝ) : ℂ) * I)) =
        -(∫ u : ℝ, H u * (Complex.sin ((2 * z * u : ℝ) : ℂ) * I)) := by
      conv_lhs => rw [← hcomp]
      rw [← integral_neg]
      refine integral_congr_ae (Filter.Eventually.of_forall fun u ↦ ?_)
      dsimp only
      rw [hHeven u, show ((2 * z * -u : ℝ) : ℂ) = -((2 * z * u : ℝ) : ℂ) by push_cast; ring,
        Complex.sin_neg]
      ring
    linear_combination hneg / 2
  have hcos_full : (∫ u : ℝ, H u * Complex.cos ((2 * z * u : ℝ) : ℂ)) =
      2 * ∫ u in Ioi (0 : ℝ), H u * Complex.cos ((2 * z * u : ℝ) : ℂ) := by
    have hsplit := intervalIntegral.integral_Iic_add_Ioi (b := (0 : ℝ))
      (f := fun u : ℝ ↦ H u * Complex.cos ((2 * z * u : ℝ) : ℂ))
      hcos_int.integrableOn hcos_int.integrableOn
    have hleft : (∫ u in Iic (0 : ℝ), H u * Complex.cos ((2 * z * u : ℝ) : ℂ)) =
        ∫ u in Ioi (0 : ℝ), H u * Complex.cos ((2 * z * u : ℝ) : ℂ) := by
      have hcomp := integral_comp_neg_Ioi (0 : ℝ)
        (fun u : ℝ ↦ H u * Complex.cos ((2 * z * u : ℝ) : ℂ))
      rw [neg_zero] at hcomp; rw [← hcomp]
      refine setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
      rw [hHeven u, show ((2 * z * -u : ℝ) : ℂ) = -((2 * z * u : ℝ) : ℂ) by push_cast; ring,
        Complex.cos_neg]
    rw [← hsplit, hleft, ← two_mul]
  have hscale : (∫ t in Ioi (0 : ℝ), H (t / 2) * Complex.cos ((z * t : ℝ) : ℂ)) =
      2 * ∫ u in Ioi (0 : ℝ), H u * Complex.cos ((2 * z * u : ℝ) : ℂ) := by
    set g : ℝ → ℂ := fun u ↦ H u * Complex.cos ((2 * z * u : ℝ) : ℂ)
    have hind : (fun t : ℝ ↦ (Ioi (0 : ℝ)).indicator (fun x ↦ g (x / 2)) t) =
        fun t : ℝ ↦ (Ioi (0 : ℝ)).indicator g (t / 2) := by
      funext t
      by_cases ht : 0 < t
      · simp [Set.indicator, ht, half_pos ht]
      · simp [Set.indicator, ht, show ¬ 0 < t / 2 from fun h ↦ ht (by linarith)]
    calc
      ∫ t in Ioi (0 : ℝ), H (t / 2) * Complex.cos ((z * t : ℝ) : ℂ)
          = ∫ t in Ioi (0 : ℝ), g (t / 2) :=
        setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by
          dsimp only [g]; rw [show 2 * z * (t / 2) = z * t by ring]
      _ = ∫ t : ℝ, (Ioi (0 : ℝ)).indicator g (t / 2) := by
        rw [← integral_indicator measurableSet_Ioi, hind]
      _ = |(2 : ℝ)| • ∫ u : ℝ, (Ioi (0 : ℝ)).indicator g u :=
        MeasureTheory.Measure.integral_comp_div ((Ioi (0 : ℝ)).indicator g) 2
      _ = 2 * ∫ u in Ioi (0 : ℝ), g u := by
        rw [abs_of_pos (by norm_num : (0 : ℝ) < 2), integral_indicator measurableSet_Ioi,
          Complex.real_smul]; norm_num
  have hy_pos : 0 < Real.exp (2 * z) := Real.exp_pos (2 * z)
  have hy_ne : ((Real.exp (2 * z) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy_pos.ne'
  have hy_half_ne : ((Real.exp (2 * z) : ℝ) : ℂ) ^ (1 / 2 : ℂ) ≠ 0 := by
    rw [Complex.cpow_def_of_ne_zero hy_ne]; exact Complex.exp_ne_zero _
  have hpi_ne : (2 * Real.pi : ℂ) ≠ 0 :=
    mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  have hrhs : (2 * Real.pi : ℂ) / ((Real.exp (2 * z) : ℝ) : ℂ) ^ (1 / 2 : ℂ) *
      verticalLineIntegral (1 / 2)
        (fun s ↦ F s * entireXi K s * ((Real.exp (2 * z) : ℝ) : ℂ) ^ s) =
      ∫ u : ℝ, H u * Complex.exp (((2 * z * u : ℝ) : ℂ) * I) := by
    rw [verticalLineIntegral_def, ← mul_assoc,
      show (2 * Real.pi : ℂ) / ((Real.exp (2 * z) : ℝ) : ℂ) ^ (1 / 2 : ℂ) *
          ((1 / (2 * Real.pi) : ℝ) : ℂ) = (((Real.exp (2 * z) : ℝ) : ℂ) ^ (1 / 2 : ℂ))⁻¹ by
        push_cast; field_simp [hpi_ne, hy_half_ne],
      ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun u ↦ ?_)
    dsimp only
    rw [show ((1 / 2 : ℝ) : ℂ) = (1 / 2 : ℂ) by push_cast; rfl, ← generalizedRiemannXi_def]
    have hcpow : ((Real.exp (2 * z) : ℝ) : ℂ) ^ ((1 / 2 : ℂ) + (u : ℂ) * I) =
        ((Real.exp (2 * z) : ℝ) : ℂ) ^ (1 / 2 : ℂ) *
          Complex.exp (((2 * z * u : ℝ) : ℂ) * I) := by
      rw [Complex.cpow_add _ _ hy_ne]
      congr 1
      rw [Complex.cpow_def_of_ne_zero hy_ne, ← Complex.ofReal_log hy_pos.le, Real.log_exp]
      congr 1; push_cast; ring
    rw [hcpow]
    dsimp only [H]
    rw [show (((Real.exp (2 * z) : ℝ) : ℂ) ^ (1 / 2 : ℂ))⁻¹ *
        (F (1 / 2 + (u : ℂ) * I) * generalizedRiemannXi K (u : ℂ) *
          (((Real.exp (2 * z) : ℝ) : ℂ) ^ (1 / 2 : ℂ) *
            Complex.exp (((2 * z * u : ℝ) : ℂ) * I))) =
        ((((Real.exp (2 * z) : ℝ) : ℂ) ^ (1 / 2 : ℂ))⁻¹ *
          ((Real.exp (2 * z) : ℝ) : ℂ) ^ (1 / 2 : ℂ)) *
        (F (1 / 2 + (u : ℂ) * I) * generalizedRiemannXi K (u : ℂ) *
          Complex.exp (((2 * z * u : ℝ) : ℂ) * I)) by ring,
      inv_mul_cancel₀ hy_half_ne, one_mul]
  rw [hrhs]
  have hexp : (∫ u : ℝ, H u * Complex.exp (((2 * z * u : ℝ) : ℂ) * I)) =
      (∫ u : ℝ, H u * Complex.cos ((2 * z * u : ℝ) : ℂ)) +
        ∫ u : ℝ, H u * (Complex.sin ((2 * z * u : ℝ) : ℂ) * I) := by
    rw [← integral_add hcos_int hsin_int]
    refine integral_congr_ae (Filter.Eventually.of_forall fun u ↦ ?_)
    dsimp only; rw [Complex.exp_mul_I, mul_add]
  rw [hexp, hsin_zero, add_zero, hcos_full]
  exact hscale

/-! ### 4. Derivatives and Laurent Expansions at `s = 1` -/

private theorem cpow_half_of_nonneg {r : ℝ} (hr : 0 ≤ r) :
    (r : ℂ) ^ ((1 : ℂ) / 2) = (Real.sqrt r : ℂ) := by
  rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow hr]; push_cast; rfl

private theorem Gamma_one_half_eq_sqrt_pi :
    Complex.Gamma (1 / 2) = (Real.sqrt Real.pi : ℂ) := by
  rw [Complex.Gamma_one_half_eq]; exact cpow_half_of_nonneg Real.pi_pos.le

/-- The derivative of $\Gamma(s)^k$ at $s = 1$ is $-k\gamma$. -/
theorem hasDerivAt_Gamma_pow_one (k : ℕ) :
    HasDerivAt (fun s : ℂ ↦ Complex.Gamma s ^ k)
      (-(k : ℂ) * (Real.eulerMascheroniConstant : ℂ)) 1 := by
  convert Complex.hasDerivAt_Gamma_one.fun_pow k using 1
  rw [Complex.Gamma_one, one_pow, mul_one]; ring

/-- The derivative of $\Gamma(s/2)^k$ at $s = 1$ is
$-k \pi^{k/2} (\gamma / 2 + \log 2)$. -/
theorem hasDerivAt_Gamma_half_pow_one (k : ℕ) :
    HasDerivAt (fun s : ℂ ↦ Complex.Gamma (s / 2) ^ k)
      (-(k : ℂ) * (Real.sqrt Real.pi : ℂ) ^ k *
        ((Real.eulerMascheroniConstant : ℂ) / 2 + Complex.log 2)) 1 := by
  have hdiv : HasDerivAt (fun s : ℂ ↦ s / 2) (1 / 2 : ℂ) 1 := by
    simpa using (hasDerivAt_id (1 : ℂ)).div_const (2 : ℂ)
  have hcomp : HasDerivAt (fun s : ℂ ↦ Complex.Gamma (s / 2))
      (-(Real.sqrt Real.pi : ℂ) *
        ((Real.eulerMascheroniConstant : ℂ) / 2 + Complex.log 2)) 1 := by
    have h0 : HasDerivAt (fun s : ℂ ↦ Complex.Gamma (s / 2))
        (-(Real.sqrt Real.pi : ℂ) *
          ((Real.eulerMascheroniConstant : ℂ) + 2 * Complex.log 2) * (1 / 2)) 1 :=
      Complex.hasDerivAt_Gamma_one_half.comp (1 : ℂ) hdiv
    convert h0 using 1; ring
  have hpow := hcomp.fun_pow k
  cases k with
  | zero => convert hpow using 1; ring
  | succ m =>
    convert hpow using 1
    rw [Gamma_one_half_eq_sqrt_pi, pow_succ]
    simp only [Nat.add_sub_cancel]; ring

/-- The derivative of $x^s$ at $s = 1$ for positive real $x$ is $x \log x$. -/
theorem hasDerivAt_cpow_at_one {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun s : ℂ ↦ (x : ℂ) ^ s) ((x : ℂ) * Complex.log (x : ℂ)) 1 := by
  have hx0 : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
  have h : HasDerivAt (fun s : ℂ ↦ (x : ℂ) ^ s)
      ((x : ℂ) ^ (1 : ℂ) * Complex.log (x : ℂ) * 1) 1 :=
    (hasDerivAt_id (1 : ℂ)).const_cpow (c := (x : ℂ)) (Or.inl hx0)
  rwa [Complex.cpow_one, mul_one] at h

private theorem analyticAt_cpow_const {x : ℝ} (hx : 0 < x) (z : ℂ) :
    AnalyticAt ℂ (fun s : ℂ ↦ (x : ℂ) ^ s) z := by
  have hx0 : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
  have hdiff : Differentiable ℂ (fun s : ℂ ↦ (x : ℂ) ^ s) := by
    rw [show (fun s : ℂ ↦ (x : ℂ) ^ s) = fun s ↦ Complex.exp (Complex.log (x : ℂ) * s) from
      funext fun s ↦ Complex.cpow_def_of_ne_zero hx0 s]
    exact ((differentiable_const _).mul differentiable_id).cexp
  exact hdiff.analyticAt z

private theorem hasDerivAt_cpow_half_at_one {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun s : ℂ ↦ (x : ℂ) ^ (s / 2))
      ((Real.sqrt x : ℂ) * (Complex.log (x : ℂ) / 2)) 1 := by
  have hx0 : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
  have hdiv : HasDerivAt (fun s : ℂ ↦ s / 2) (1 / 2 : ℂ) 1 := by
    simpa using (hasDerivAt_id (1 : ℂ)).div_const (2 : ℂ)
  convert hdiv.const_cpow (c := (x : ℂ)) (Or.inl hx0) using 1
  rw [cpow_half_of_nonneg hx.le]; ring

private theorem analyticAt_Gamma_of_re_pos {z : ℂ} (hz : 0 < z.re) :
    AnalyticAt ℂ Complex.Gamma z := by
  have hdiff : DifferentiableOn ℂ Complex.Gamma {s : ℂ | 0 < s.re} := fun s hs ↦
    (Complex.differentiableAt_Gamma s fun m hm ↦ by
      rw [hm] at hs
      have : (0 : ℝ) < -(m : ℝ) := by simpa using hs
      linarith [Nat.cast_nonneg (α := ℝ) m]).differentiableWithinAt
  exact hdiff.analyticAt ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds hz)

/-- The holomorphic function $(s - 1)\Omega_K(s)$ extended across the simple pole at $s = 1$. -/
def omegaMulSubOne (K : Type*) [Field K] [NumberField K] (s : ℂ) : ℂ :=
  ((absDiscr K / ((4 : ℝ) ^ nrComplexPlaces K * Real.pi ^ Module.finrank ℚ K) : ℝ) : ℂ) ^
      (s / 2) *
    Complex.Gamma (s / 2) ^ nrRealPlaces K *
    Complex.Gamma s ^ nrComplexPlaces K *
    NumberField.Hecke.dedekindZetaMulSubOne K s

theorem omegaMulSubOne_def (K : Type*) [Field K] [NumberField K] (s : ℂ) :
    omegaMulSubOne K s =
      ((absDiscr K / ((4 : ℝ) ^ nrComplexPlaces K * Real.pi ^ Module.finrank ℚ K) : ℝ) : ℂ) ^
          (s / 2) *
        Complex.Gamma (s / 2) ^ nrRealPlaces K *
        Complex.Gamma s ^ nrComplexPlaces K *
        NumberField.Hecke.dedekindZetaMulSubOne K s := by
  rfl

private theorem omegaBase_pos (K : Type*) [Field K] [NumberField K] :
    0 < absDiscr K / ((4 : ℝ) ^ nrComplexPlaces K * Real.pi ^ Module.finrank ℚ K) := by
  have hD := absDiscr_pos K
  have hpi := Real.pi_pos
  positivity

/-- The function `omegaMulSubOne K` is analytic at `s = 1`. -/
theorem analyticAt_omegaMulSubOne_one (K : Type*) [Field K] [NumberField K] :
    AnalyticAt ℂ (omegaMulSubOne K) 1 := by
  set A : ℝ := absDiscr K / ((4 : ℝ) ^ nrComplexPlaces K * Real.pi ^ Module.finrank ℚ K)
  have hA : 0 < A := omegaBase_pos K
  have hhalf : AnalyticAt ℂ (fun s : ℂ ↦ s / 2) 1 :=
    (differentiable_id.div_const (2 : ℂ)).analyticAt 1
  have h1 : AnalyticAt ℂ (fun s : ℂ ↦ (A : ℂ) ^ (s / 2)) 1 :=
    AnalyticAt.comp (g := fun s : ℂ ↦ (A : ℂ) ^ s) (f := fun s : ℂ ↦ s / 2)
      (analyticAt_cpow_const hA (1 / 2 : ℂ)) hhalf
  have h2 : AnalyticAt ℂ (fun s : ℂ ↦ Complex.Gamma (s / 2) ^ nrRealPlaces K) 1 :=
    (AnalyticAt.comp (g := Complex.Gamma) (f := fun s : ℂ ↦ s / 2)
      (analyticAt_Gamma_of_re_pos (z := (1 / 2 : ℂ)) (by norm_num)) hhalf).pow _
  have h3 : AnalyticAt ℂ (fun s : ℂ ↦ Complex.Gamma s ^ nrComplexPlaces K) 1 :=
    (analyticAt_Gamma_of_re_pos (z := (1 : ℂ)) (by norm_num)).pow _
  have h4 : AnalyticAt ℂ (NumberField.Hecke.dedekindZetaMulSubOne K) 1 :=
    NumberField.Hecke.analyticOnNhd_dedekindZetaMulSubOne (K := K) 1 (by simp)
  exact (((h1.mul h2).mul h3).mul h4)

/-- Near `s = 1` (punctured), `omegaMulSubOne K s` agrees with `(s - 1) * Ω_K(s)`. -/
theorem omegaMulSubOne_eventuallyEq_mul (K : Type*) [Field K] [NumberField K] :
    omegaMulSubOne K =ᶠ[𝓝[≠] 1] fun s ↦ (s - 1) * completedDedekindZetaOmega K s := by
  have hne0 : ∀ᶠ s : ℂ in 𝓝[≠] 1, s ≠ 0 :=
    nhdsWithin_le_nhds (isOpen_ne.mem_nhds one_ne_zero)
  filter_upwards [self_mem_nhdsWithin, hne0] with s hs1 hs0
  rw [omegaMulSubOne_def, completedDedekindZetaOmega_def,
    NumberField.Hecke.dedekindZetaMulSubOne_eq_mul hs0 (Set.mem_compl_singleton_iff.mp hs1)]
  ring

private theorem real_sqrt_pow {r : ℝ} (hr : 0 ≤ r) (n : ℕ) :
    Real.sqrt (r ^ n) = Real.sqrt r ^ n := by
  induction n with
  | zero => simp
  | succ m ih => rw [pow_succ, pow_succ, Real.sqrt_mul (pow_nonneg hr m), ih]

private theorem omega_prefactor_real (K : Type*) [Field K] [NumberField K] :
    Real.sqrt (absDiscr K / ((4 : ℝ) ^ nrComplexPlaces K * Real.pi ^ Module.finrank ℚ K)) *
        Real.sqrt Real.pi ^ nrRealPlaces K =
      Real.sqrt (absDiscr K) / (2 * Real.pi) ^ nrComplexPlaces K := by
  have hD : 0 ≤ absDiscr K := (absDiscr_pos K).le
  have hpi : 0 < Real.pi := Real.pi_pos
  have hrank : nrRealPlaces K + 2 * nrComplexPlaces K = Module.finrank ℚ K :=
    NumberField.InfinitePlace.card_add_two_mul_card_eq_rank K
  have h4 : Real.sqrt ((4 : ℝ) ^ nrComplexPlaces K) = (2 : ℝ) ^ nrComplexPlaces K := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul, mul_comm, pow_mul,
      Real.sqrt_sq (by positivity)]
  have hpi_pow : Real.sqrt (Real.pi ^ Module.finrank ℚ K) =
      Real.sqrt Real.pi ^ nrRealPlaces K * Real.pi ^ nrComplexPlaces K := by
    rw [← hrank, pow_add, Real.sqrt_mul (by positivity), real_sqrt_pow hpi.le,
      pow_mul', Real.sqrt_sq (by positivity)]
  rw [Real.sqrt_div hD, Real.sqrt_mul (by positivity), h4, hpi_pow, mul_pow]
  have hne : Real.sqrt Real.pi ^ nrRealPlaces K ≠ 0 := by positivity
  field_simp [hne]

/-- Value of `omegaMulSubOne K` at `s = 1`. -/
theorem omegaMulSubOne_one (K : Type*) [Field K] [NumberField K] :
    omegaMulSubOne K 1 =
      ((Real.sqrt (absDiscr K) * dedekindZetaResidueH K /
        (2 * Real.pi) ^ nrComplexPlaces K : ℝ) : ℂ) := by
  rw [omegaMulSubOne_def, Gamma_one_half_eq_sqrt_pi, Complex.Gamma_one, one_pow, mul_one,
    NumberField.Hecke.dedekindZetaMulSubOne_one, ← dedekindZetaResidueH_def,
    cpow_half_of_nonneg (omegaBase_pos K).le]
  have hpre := congrArg ((↑) : ℝ → ℂ) (omega_prefactor_real K)
  push_cast at hpre ⊢; rw [hpre]; ring

/-- Bridge equating the residue-normalized Laurent coefficient of `dedekindZetaMulSubOne K` at
$s = 1$ with the canonical Euler–Kronecker constant `NumberField.eulerKroneckerConstant K`
(`PaperLib.NumberTheory.BhargavaFactorial.EulerKronecker`). -/
theorem deriv_dedekindZetaMulSubOne_one_div_residue_eq
    (K : Type*) [Field K] [NumberField K] :
    deriv (NumberField.Hecke.dedekindZetaMulSubOne K) 1 / (dedekindZetaResidueH K : ℂ) =
      (NumberField.eulerKroneckerConstant K : ℂ) :=
  (eulerKroneckerConst_def K).symm

/-- Derivative of `omegaMulSubOne K` at `s = 1`, giving the constant term in the Laurent
expansion of $\Omega_K(s)$ around $s = 1$. -/
theorem hasDerivAt_omegaMulSubOne_one (K : Type*) [Field K] [NumberField K] :
    HasDerivAt (omegaMulSubOne K)
      (((Real.sqrt (absDiscr K) * dedekindZetaResidueH K /
          (2 * Real.pi) ^ nrComplexPlaces K : ℝ) : ℂ) *
        ((NumberField.eulerKroneckerConstant K : ℂ) +
          Complex.log ((absDiscr K / Real.pi ^ Module.finrank ℚ K : ℝ) : ℂ) / 2 -
          (Module.finrank ℚ K : ℂ) * (Real.eulerMascheroniConstant : ℂ) / 2 -
          ((nrRealPlaces K + nrComplexPlaces K : ℕ) : ℂ) * Complex.log 2)) 1 := by
  set A : ℝ := absDiscr K / ((4 : ℝ) ^ nrComplexPlaces K * Real.pi ^ Module.finrank ℚ K)
  have hA : 0 < A := omegaBase_pos K
  have h4 : HasDerivAt (NumberField.Hecke.dedekindZetaMulSubOne K)
      ((dedekindZetaResidueH K : ℂ) * (NumberField.eulerKroneckerConstant K : ℂ)) 1 := by
    have hH : (dedekindZetaResidueH K : ℂ) ≠ 0 := by
      rw [dedekindZetaResidueH_def]
      exact Complex.ofReal_ne_zero.mpr (NumberField.dedekindZeta_residue_ne_zero K)
    rw [← deriv_dedekindZetaMulSubOne_one_div_residue_eq K, mul_div_cancel₀ _ hH]
    exact (NumberField.Hecke.analyticOnNhd_dedekindZetaMulSubOne (K := K) 1
      (by simp)).differentiableAt.hasDerivAt
  have hprod : HasDerivAt (omegaMulSubOne K) _ 1 :=
    (((hasDerivAt_cpow_half_at_one hA).fun_mul
      (hasDerivAt_Gamma_half_pow_one (nrRealPlaces K))).fun_mul
      (hasDerivAt_Gamma_pow_one (nrComplexPlaces K))).fun_mul h4
  convert hprod using 1
  have hpre : (Real.sqrt A : ℂ) * (Real.sqrt Real.pi : ℂ) ^ nrRealPlaces K =
      (Real.sqrt (absDiscr K) : ℂ) / ((2 : ℂ) * (Real.pi : ℂ)) ^ nrComplexPlaces K := by
    simpa [A] using congrArg ((↑) : ℝ → ℂ) (omega_prefactor_real K)
  have hlogA : Complex.log (A : ℂ) / 2 =
      Complex.log ((absDiscr K / Real.pi ^ Module.finrank ℚ K : ℝ) : ℂ) / 2 -
        (nrComplexPlaces K : ℂ) * Complex.log 2 := by
    have hD := absDiscr_pos K
    have hpi := Real.pi_pos
    have hDpi : 0 < absDiscr K / Real.pi ^ Module.finrank ℚ K := by positivity
    have hreal : Real.log A / 2 =
        Real.log (absDiscr K / Real.pi ^ Module.finrank ℚ K) / 2 -
          (nrComplexPlaces K : ℝ) * Real.log 2 := by
      rw [show A = (absDiscr K / Real.pi ^ Module.finrank ℚ K) / (4 : ℝ) ^ nrComplexPlaces K by
            dsimp only [A]; rw [div_div, mul_comm],
        Real.log_div hDpi.ne' (by positivity), Real.log_pow,
        show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]
      push_cast; ring
    have hcast := congrArg ((↑) : ℝ → ℂ) hreal
    push_cast at hcast
    rw [Complex.ofReal_log hA.le, Complex.ofReal_log hDpi.le,
      show (Real.log 2 : ℂ) = Complex.log 2 by
        rw [Complex.ofReal_log (by norm_num : (0 : ℝ) ≤ 2)]; norm_num] at hcast
    exact hcast
  have hrank : (Module.finrank ℚ K : ℂ) =
      (nrRealPlaces K : ℂ) + 2 * (nrComplexPlaces K : ℂ) := by
    have := congrArg ((↑) : ℕ → ℂ)
      (NumberField.InfinitePlace.card_add_two_mul_card_eq_rank K).symm
    push_cast at this; exact this
  rw [cpow_half_of_nonneg hA.le, Gamma_one_half_eq_sqrt_pi, Complex.Gamma_one, one_pow,
    NumberField.Hecke.dedekindZetaMulSubOne_one, ← dedekindZetaResidueH_def]
  calc
    ((Real.sqrt (absDiscr K) * dedekindZetaResidueH K /
          (2 * Real.pi) ^ nrComplexPlaces K : ℝ) : ℂ) *
        ((NumberField.eulerKroneckerConstant K : ℂ) +
          Complex.log ((absDiscr K / Real.pi ^ Module.finrank ℚ K : ℝ) : ℂ) / 2 -
          (Module.finrank ℚ K : ℂ) * (Real.eulerMascheroniConstant : ℂ) / 2 -
          ((nrRealPlaces K + nrComplexPlaces K : ℕ) : ℂ) * Complex.log 2)
        = (Real.sqrt A : ℂ) * (Real.sqrt Real.pi : ℂ) ^ nrRealPlaces K *
            (dedekindZetaResidueH K : ℂ) *
            ((NumberField.eulerKroneckerConstant K : ℂ) + Complex.log (A : ℂ) / 2 -
              (nrRealPlaces K : ℂ) * ((Real.eulerMascheroniConstant : ℂ) / 2 + Complex.log 2) -
              (nrComplexPlaces K : ℂ) * (Real.eulerMascheroniConstant : ℂ)) := by
      rw [hpre, hlogA, hrank]; push_cast; ring
    _ = _ := by ring

/-! ### 5. Rational Euler–Kronecker Constant and Exact Residue Evaluations -/

/-- The Euler–Kronecker constant of $\mathbb{Q}$ equals the Euler–Mascheroni constant $\gamma$.
-/
theorem eulerKroneckerConst_rat :
    eulerKroneckerConst ℚ = (Real.eulerMascheroniConstant : ℂ) :=
  congrArg ((↑) : ℝ → ℂ) NumberField.eulerKroneckerConstant_rat

/-- Exact evaluation of the simple-pole residue $R_1^{(1)}(x)$ for positive real $x$. -/
theorem residueTermH_one (K : Type*) [Field K] [NumberField K] {x : ℝ} (hx : 0 < x) :
    residueTermH K 1 (x : ℂ) =
      ((Real.sqrt (absDiscr K) * x * dedekindZetaResidueH K /
        (2 * Real.pi) ^ nrComplexPlaces K : ℝ) : ℂ) := by
  rw [residueTermH_def]
  have heq : (fun s ↦ completedDedekindZetaOmega K s ^ 1 * (x : ℂ) ^ s) =ᶠ[𝓝[≠] 1]
      fun s ↦ (omegaMulSubOne K s * (x : ℂ) ^ s) / (s - 1) ^ (0 + 1) := by
    filter_upwards [self_mem_nhdsWithin, omegaMulSubOne_eventuallyEq_mul K] with s hs1 hω
    have hsub : s - 1 ≠ 0 := sub_ne_zero.mpr (Set.mem_compl_singleton_iff.mp hs1)
    rw [pow_one, pow_one, hω]; field_simp [hsub]
  have hana : AnalyticAt ℂ (fun s ↦ omegaMulSubOne K s * (x : ℂ) ^ s) 1 :=
    (analyticAt_omegaMulSubOne_one K).mul (analyticAt_cpow_const hx 1)
  rw [residue_congr_nhdsNE heq, residue_div_sub_pow_of_analyticAt hana 0, iteratedDeriv_zero,
    Nat.factorial_zero]
  simp only [Nat.cast_one, div_one, Complex.cpow_one, omegaMulSubOne_one]
  push_cast; ring

/-- Exact evaluation of the double-pole residue $R_1^{(2)}(x)$ for positive real $x$. -/
theorem residueTermH_two (K : Type*) [Field K] [NumberField K] {x : ℝ} (hx : 0 < x) :
    residueTermH K 2 (x : ℂ) =
      ((absDiscr K * dedekindZetaResidueH K ^ 2 * x /
          (2 * Real.pi) ^ (2 * nrComplexPlaces K) : ℝ) : ℂ) *
        (2 * (NumberField.eulerKroneckerConstant K : ℂ) +
          Complex.log ((absDiscr K * x / Real.pi ^ Module.finrank ℚ K : ℝ) : ℂ) -
          (Module.finrank ℚ K : ℂ) * (Real.eulerMascheroniConstant : ℂ) -
          2 * ((nrRealPlaces K + nrComplexPlaces K : ℕ) : ℂ) * Complex.log 2) := by
  rw [residueTermH_def]
  have heq : (fun s ↦ completedDedekindZetaOmega K s ^ 2 * (x : ℂ) ^ s) =ᶠ[𝓝[≠] 1]
      fun s ↦ (omegaMulSubOne K s ^ 2 * (x : ℂ) ^ s) / (s - 1) ^ (1 + 1) := by
    filter_upwards [self_mem_nhdsWithin, omegaMulSubOne_eventuallyEq_mul K] with s hs1 hω
    have hsub : s - 1 ≠ 0 := sub_ne_zero.mpr (Set.mem_compl_singleton_iff.mp hs1)
    rw [hω]; field_simp [hsub]
  have hana : AnalyticAt ℂ (fun s ↦ omegaMulSubOne K s ^ 2 * (x : ℂ) ^ s) 1 :=
    ((analyticAt_omegaMulSubOne_one K).pow 2).mul (analyticAt_cpow_const hx 1)
  rw [residue_congr_nhdsNE heq, residue_div_sub_pow_of_analyticAt hana 1, iteratedDeriv_one,
    Nat.factorial_one, Nat.cast_one, div_one]
  set C : ℂ := ((Real.sqrt (absDiscr K) * dedekindZetaResidueH K /
    (2 * Real.pi) ^ nrComplexPlaces K : ℝ) : ℂ)
  set tL : ℂ := (NumberField.eulerKroneckerConstant K : ℂ) +
    Complex.log ((absDiscr K / Real.pi ^ Module.finrank ℚ K : ℝ) : ℂ) / 2 -
    (Module.finrank ℚ K : ℂ) * (Real.eulerMascheroniConstant : ℂ) / 2 -
    ((nrRealPlaces K + nrComplexPlaces K : ℕ) : ℂ) * Complex.log 2
  have hω1 : omegaMulSubOne K 1 = C := omegaMulSubOne_one K
  have hsq : HasDerivAt (fun s : ℂ ↦ omegaMulSubOne K s ^ 2) (2 * C ^ 2 * tL) 1 := by
    convert (hasDerivAt_omegaMulSubOne_one K).fun_pow 2 using 1
    rw [hω1]; ring
  have hprod : HasDerivAt (fun s : ℂ ↦ omegaMulSubOne K s ^ 2 * (x : ℂ) ^ s)
      (2 * C ^ 2 * tL * (x : ℂ) + C ^ 2 * ((x : ℂ) * Complex.log (x : ℂ))) 1 := by
    convert hsq.fun_mul (hasDerivAt_cpow_at_one hx) using 1
    rw [hω1, Complex.cpow_one]
  rw [hprod.deriv]
  have hCsq : C ^ 2 * (x : ℂ) =
      ((absDiscr K * dedekindZetaResidueH K ^ 2 * x /
        (2 * Real.pi) ^ (2 * nrComplexPlaces K) : ℝ) : ℂ) := by
    have hreal : (Real.sqrt (absDiscr K) * dedekindZetaResidueH K /
          (2 * Real.pi) ^ nrComplexPlaces K) ^ 2 * x =
        absDiscr K * dedekindZetaResidueH K ^ 2 * x /
          (2 * Real.pi) ^ (2 * nrComplexPlaces K) := by
      rw [div_pow, mul_pow, Real.sq_sqrt (absDiscr_pos K).le, ← pow_mul,
        mul_comm (nrComplexPlaces K)]; ring
    simpa only [C, Complex.ofReal_mul, Complex.ofReal_pow] using congrArg ((↑) : ℝ → ℂ) hreal
  have hlog : Complex.log ((absDiscr K / Real.pi ^ Module.finrank ℚ K : ℝ) : ℂ) +
      Complex.log (x : ℂ) =
      Complex.log ((absDiscr K * x / Real.pi ^ Module.finrank ℚ K : ℝ) : ℂ) := by
    have hD := absDiscr_pos K
    have hpi := Real.pi_pos
    have hDpi : 0 < absDiscr K / Real.pi ^ Module.finrank ℚ K := by positivity
    have hDpix : 0 < absDiscr K * x / Real.pi ^ Module.finrank ℚ K := by positivity
    rw [← Complex.ofReal_log hDpi.le, ← Complex.ofReal_log hx.le,
      ← Complex.ofReal_log hDpix.le, ← Complex.ofReal_add, ← Real.log_mul hDpi.ne' hx.ne']
    congr 2; ring
  calc
    2 * C ^ 2 * tL * (x : ℂ) + C ^ 2 * ((x : ℂ) * Complex.log (x : ℂ))
        = (C ^ 2 * (x : ℂ)) * (2 * tL + Complex.log (x : ℂ)) := by ring
    _ = _ := by rw [hCsq]; congr 1; dsimp only [tL]; rw [← hlog]; ring

private theorem sinPi_dslope_one :
    dslope (fun s : ℂ ↦ Complex.sin ((Real.pi : ℂ) * s)) 1 1 = -(Real.pi : ℂ) := by
  rw [dslope_same]
  have hmul : HasDerivAt (fun s : ℂ ↦ (Real.pi : ℂ) * s) (Real.pi : ℂ) 1 := by
    simpa using (hasDerivAt_id (1 : ℂ)).const_mul (Real.pi : ℂ)
  have hsin : HasDerivAt (fun s : ℂ ↦ Complex.sin ((Real.pi : ℂ) * s)) (-(Real.pi : ℂ)) 1 := by
    have h0 : HasDerivAt (fun s : ℂ ↦ Complex.sin ((Real.pi : ℂ) * s))
        (Complex.cos ((Real.pi : ℂ) * 1) * (Real.pi : ℂ)) 1 :=
      (Complex.hasDerivAt_sin ((Real.pi : ℂ) * 1)).comp (1 : ℂ) hmul
    convert h0 using 1
    rw [mul_one, Complex.cos_pi]; ring
  exact hsin.deriv

private theorem hasDerivAt_sinPi_dslope_one :
    HasDerivAt (dslope (fun s : ℂ ↦ Complex.sin ((Real.pi : ℂ) * s)) 1) 0 1 := by
  set φ : ℂ → ℂ := fun s ↦ Complex.sin ((Real.pi : ℂ) * s)
  have hana_ψ : AnalyticAt ℂ (dslope φ 1) 1 :=
    ((Complex.differentiable_sin.comp
      ((differentiable_const _).mul differentiable_id)).analyticAt 1).dslope 1
  have hsym : ∀ z : ℂ, dslope φ 1 (2 - z) = dslope φ 1 z := fun z ↦ by
    by_cases hz : z = 1
    · subst hz; norm_num
    · have hz' : 2 - z ≠ 1 := fun h ↦ hz (by linear_combination -h)
      rw [dslope_of_ne _ hz', dslope_of_ne _ hz, slope_def_field, slope_def_field]
      have hφ1 : φ 1 = 0 := by simp [φ, Complex.sin_pi]
      have hφ2 : φ (2 - z) = -φ z := by
        dsimp only [φ]
        rw [show (Real.pi : ℂ) * (2 - z) = 2 * (Real.pi : ℂ) - (Real.pi : ℂ) * z by ring,
          Complex.sin_two_pi_sub]
      rw [hφ1, hφ2, sub_zero, sub_zero, show (2 - z) - 1 = -(z - 1) by ring, neg_div_neg_eq]
  have hcomp : HasDerivAt (fun z ↦ dslope φ 1 (2 - z)) (deriv (dslope φ 1) 1 * (-1)) 1 := by
    have hsub : HasDerivAt (fun z : ℂ ↦ (2 : ℂ) - z) (-1 : ℂ) 1 := by
      have h0 : HasDerivAt (fun z : ℂ ↦ (2 : ℂ) - z) (0 - 1 : ℂ) 1 :=
        (hasDerivAt_const (1 : ℂ) (2 : ℂ)).fun_sub (hasDerivAt_id (1 : ℂ))
      rwa [zero_sub] at h0
    have hd : HasDerivAt (dslope φ 1) (deriv (dslope φ 1) 1) ((2 : ℂ) - 1) := by
      rw [show (2 : ℂ) - 1 = 1 by norm_num]
      exact hana_ψ.differentiableAt.hasDerivAt
    exact hd.comp (1 : ℂ) hsub
  rw [show (fun z ↦ dslope φ 1 (2 - z)) = dslope φ 1 from funext hsym] at hcomp
  have hzero : deriv (dslope φ 1) 1 = 0 := by
    have := hcomp.deriv; linear_combination this / 2
  simpa [hzero] using hana_ψ.differentiableAt.hasDerivAt

/-- Exact evaluation of the rational-field double-pole residue $\mathcal{R}_1^{(2)}(x)$ for
positive real $x$. -/
theorem residueTermG_rat {x : ℝ} (hx : 0 < x) :
    residueTermG ℚ (x : ℂ) =
      ((x / (2 * Real.pi) *
        (Real.eulerMascheroniConstant - Real.log (2 * Real.pi / x)) : ℝ) : ℂ) := by
  rw [residueTermG_def]
  set φ : ℂ → ℂ := fun s ↦ Complex.sin ((Real.pi : ℂ) * s)
  set u₁ : ℂ → ℂ := fun s ↦ (dslope φ 1 s)⁻¹
  set g : ℂ → ℂ := fun s ↦ u₁ s * riemannZeta₁ s * riemannZeta (1 - s) * (x : ℂ) ^ s
  have hpi0 : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hψ1 : dslope φ 1 1 = -(Real.pi : ℂ) := sinPi_dslope_one
  have hψ1_ne : dslope φ 1 1 ≠ 0 := by rw [hψ1]; exact neg_ne_zero.mpr hpi0
  have hana_ψ : AnalyticAt ℂ (dslope φ 1) 1 :=
    ((Complex.differentiable_sin.comp
      ((differentiable_const _).mul differentiable_id)).analyticAt 1).dslope 1
  have hana_u₃ : AnalyticAt ℂ (fun s ↦ riemannZeta (1 - s)) 1 := by
    have hsub : AnalyticAt ℂ (fun s : ℂ ↦ (1 : ℂ) - s) 1 :=
      ((differentiable_const (1 : ℂ)).sub differentiable_id).analyticAt 1
    have h0 : AnalyticAt ℂ riemannZeta ((fun s : ℂ ↦ (1 : ℂ) - s) 1) := by
      simpa using analyticOn_riemannZeta 0 (by simp)
    exact h0.comp hsub
  have hana_g : AnalyticAt ℂ g 1 :=
    (((hana_ψ.inv hψ1_ne).mul (differentiable_riemannZeta₁.analyticAt 1)).mul hana_u₃).mul
      (analyticAt_cpow_const hx 1)
  have heq : (fun s ↦ dedekindZetaCont ℚ s * dedekindZetaCont ℚ (1 - s) /
        Complex.sin ((Real.pi : ℂ) * s) ^ Module.finrank ℚ ℚ * (x : ℂ) ^ s) =ᶠ[𝓝[≠] 1]
      fun s ↦ g s / (s - 1) ^ (1 + 1) := by
    have hne0 : ∀ᶠ s : ℂ in 𝓝[≠] 1, s ≠ 0 :=
      nhdsWithin_le_nhds (isOpen_ne.mem_nhds one_ne_zero)
    have hψ_ne : ∀ᶠ s : ℂ in 𝓝[≠] 1, dslope φ 1 s ≠ 0 :=
      nhdsWithin_le_nhds (hana_ψ.continuousAt.eventually_ne hψ1_ne)
    filter_upwards [self_mem_nhdsWithin, hne0, hψ_ne] with s hs1 hs0 hψs
    have hs1' : s ≠ 1 := Set.mem_compl_singleton_iff.mp hs1
    have hsub : s - 1 ≠ 0 := sub_ne_zero.mpr hs1'
    have h1ms0 : 1 - s ≠ 0 := sub_ne_zero.mpr hs1'.symm
    have h1ms1 : 1 - s ≠ 1 := fun h ↦ hs0 (by linear_combination -h)
    have hsin : Complex.sin ((Real.pi : ℂ) * s) = (s - 1) * dslope φ 1 s := by
      have := sub_smul_dslope φ 1 s
      rw [show φ 1 = 0 by simp [φ, Complex.sin_pi], sub_zero, smul_eq_mul] at this
      exact this.symm
    rw [Module.finrank_self ℚ, pow_one,
      NumberField.IdelicZeta.dedekindZetaCont_rat_eq_riemannZeta_of_ne_zero_ne_one hs0 hs1',
      NumberField.IdelicZeta.dedekindZetaCont_rat_eq_riemannZeta_of_ne_zero_ne_one h1ms0 h1ms1,
      riemannZeta_eq_inv_sub_mul hs1']
    dsimp only [g, u₁]; rw [hsin]; field_simp [hsub, hψs]; ring
  rw [residue_congr_nhdsNE heq, residue_div_sub_pow_of_analyticAt hana_g 1, iteratedDeriv_one,
    Nat.factorial_one, Nat.cast_one, div_one]
  have hd_u₁ : HasDerivAt u₁ 0 1 := by
    convert hasDerivAt_sinPi_dslope_one.fun_inv hψ1_ne using 1; simp
  have hd_u₂ : HasDerivAt riemannZeta₁ (Real.eulerMascheroniConstant : ℂ) 1 := by
    rw [← deriv_riemannZeta₁_one]; exact (differentiable_riemannZeta₁ 1).hasDerivAt
  have hd_u₃ : HasDerivAt (fun s : ℂ ↦ riemannZeta (1 - s))
      (Complex.log (2 * (Real.pi : ℂ)) / 2) 1 := by
    have hsub : HasDerivAt (fun s : ℂ ↦ (1 : ℂ) - s) (-1 : ℂ) 1 := by
      have h0 : HasDerivAt (fun s : ℂ ↦ (1 : ℂ) - s) (0 - 1 : ℂ) 1 :=
        (hasDerivAt_const (1 : ℂ) (1 : ℂ)).fun_sub (hasDerivAt_id (1 : ℂ))
      rwa [zero_sub] at h0
    have h0 : HasDerivAt riemannZeta (-Complex.log (2 * (Real.pi : ℂ)) / 2) ((1 : ℂ) - 1) := by
      rw [sub_self, ← deriv_riemannZeta_zero]
      exact (differentiableAt_riemannZeta zero_ne_one).hasDerivAt
    have hcomp : HasDerivAt (fun s : ℂ ↦ riemannZeta (1 - s))
        ((-Complex.log (2 * (Real.pi : ℂ)) / 2) * (-1)) 1 :=
      h0.comp (1 : ℂ) hsub
    convert hcomp using 1; ring
  have hd_g := ((hd_u₁.fun_mul hd_u₂).fun_mul hd_u₃).fun_mul (hasDerivAt_cpow_at_one hx)
  rw [hd_g.deriv]
  have hu₁1 : u₁ 1 = -(Real.pi : ℂ)⁻¹ := by dsimp only [u₁]; rw [hψ1, inv_neg]
  have hlog : Complex.log (2 * (Real.pi : ℂ)) - Complex.log (x : ℂ) =
      (Real.log (2 * Real.pi / x) : ℂ) := by
    have h2pi : 0 < 2 * Real.pi := by positivity
    rw [show (2 * (Real.pi : ℂ)) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; rfl,
      ← Complex.ofReal_log h2pi.le, ← Complex.ofReal_log hx.le,
      ← Complex.ofReal_sub, Real.log_div h2pi.ne' hx.ne']
  rw [hu₁1, riemannZeta₁_one, sub_self, riemannZeta_zero, Complex.cpow_one]
  push_cast; rw [← hlog]; ring

end Papers.arxiv_2610_21800
