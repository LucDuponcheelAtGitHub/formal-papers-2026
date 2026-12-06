module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Brian Diaz, Pascal Normanyo, "Dirichlet
   Series and Asymptotics for Generalized Legendre Factorials", arXiv:2603.13720 (v2),
   https://arxiv.org/abs/2603.13720v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.LogDeriv
public import Mathlib.NumberTheory.LSeries.Basic
public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.NumberTheory.NumberField.DedekindZeta
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import Papers.arxiv_2603_13720.Factorial

import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.PSeriesComplex
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.NumberTheory.LSeries.Dirichlet
import TauCeti.NumberTheory.ArithmeticDirichletSeries.Convergence
import TauCeti.NumberTheory.ArithmeticDirichletSeries.Counting
import TauCeti.NumberTheory.ArithmeticDirichletSeries.Estimates
import TauCeti.NumberTheory.ArithmeticDirichletSeries.EulerProduct.Logarithm.LogDeriv
import TauCeti.NumberTheory.ArithmeticDirichletSeries.EulerProduct.Restrict

/-!
# Dirichlet Series and Comparison with the Dedekind Zeta Function

This module formalizes Sections 2, 3, and 4 of Diaz–Normanyo, *Dirichlet Series and
Stirling-Type Asymptotics for Generalized Legendre Factorials* (`arXiv:2603.13720v2`), under
standard Lean axioms.

## Main declarations

* `dirichletSeriesD`, `dirichletSeriesH`, and `prop_dirichlet`: the Dirichlet series
  `D_{K,f,S}(s) = ∑_{n ≥ 1} B_{K,f,S}(n) n^{-s}`, the prime series
  `H_{K,f,S}(s) = ∑_{p ∉ S} log N(p) / (f(p)^s (1 - N(p)^{-s}))`, and the factorization
  `D_{K,f,S}(s) = ζ(s) H_{K,f,S}(s)` for `Re(s) > 1` under the sharp convergence condition
  `Summable (fun p ↦ log N(p) * f(p) ^ (-Re(s)))`.
* `HasLinearPrimeGrowth`, `HasLinearPrimeGrowth.hasFiniteSublevel`, and
  `HasLinearPrimeGrowth.summable_log_mul_rpow_neg`: Definition 2.1 (`admissible` weight
  `f(p) = c N(p) + O(N(p)^{1 - δ})` with `c > 0`, `δ > 0`), its equivalence with `IsBigO` along
  `Filter.cofinite`, finiteness of sublevels, and summability of `log N(p) * f(p)^{-σ}` for
  `σ > 1`.
* `dedekindZetaS` and `neg_logDeriv_dedekindZetaS_eq_tsum`: the `S`-deleted Dedekind zeta
  function `ζ_{K,S}(s) = ζ_K(s) ∏_{p ∈ S} (1 - N(p)^{-s})` and its logarithmic derivative
  `-ζ'_{K,S}(s) / ζ_{K,S}(s) = ∑_{p ∉ S} log N(p) / (N(p)^s (1 - N(p)^{-s}))` for `Re(s) > 1`.
* `localRemainder`, `lem_localcomparison`, and `lem_localcomparison_box`: uniform bounds
  `R_p(s) ≪ N(p)^{-(σ₀ + δ)}` on compact subsets and closed bounded boxes in `Re(s) ≥ σ₀` for
  `σ₀ > max (1 - δ) 0`.
* `seriesJ`, `differentiableOn_seriesJ`, `prop_Jholomorphic`, and `cor_decomposition`:
  holomorphy of `J_{K,f,S}(s)` on the half-plane `Re(s) > max (1 - δ) 0` (containing
  `Re(s) > 1 - min δ (1 / 2)`), its identification with
  `H_{K,f,S}(s) - c^{-s} (-ζ'_{K,S}(s) / ζ_{K,S}(s))` for `Re(s) > 1`, and the decomposition
  `D_{K,f,S}(s) = ζ(s) (c^{-s} (-ζ'_{K,S}(s) / ζ_{K,S}(s)) + J_{K,f,S}(s))`.

## Source correspondence

* Section 2, Definition 2.1 (`admissible`): `HasLinearPrimeGrowth`,
  `hasLinearPrimeGrowth_iff_isBigO`, `HasLinearPrimeGrowth.hasFiniteSublevel`,
  `HasLinearPrimeGrowth.summable_log_mul_rpow_neg`.
* Section 3, Proposition 3.1 (`prop:dirichlet`): `dirichletSeriesD`, `dirichletSeriesH`,
  `prop_dirichlet`.
* Section 4, Proposition 4.1 (`prop:J`): `dedekindZetaS`, `localRemainder`, `lem_localcomparison`,
  `seriesJ`, `prop_Jholomorphic` (holomorphy half of `prop:J`; see `DeformedSeries.prop_J` for
  the Laurent expansion), `cor_decomposition`.
-/

public section

namespace Papers.arxiv_2603_13720

open scoped NumberField Topology nonZeroDivisors

/-! ### Section 3: Associated Dirichlet series -/

/-- The Dirichlet series `D_{K,f,S}(s) = ∑_{n ≥ 1} B_{K,f,S}(n) n^{-s}` associated with the
logarithmic increment `incrementB`. -/
@[expose] noncomputable def dirichletSeriesD (K : Type*) [Field K] [NumberField K]
    (S : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K)))
    (f : IsDedekindDomain.HeightOneSpectrum (𝓞 K) → ℕ)
    (hf_pos : ∀ p, p ∉ S → 1 ≤ f p) (hf_sub : HasFiniteSublevel K S f) (s : ℂ) : ℂ :=
  LSeries (fun n ↦ (incrementB K S f hf_pos hf_sub n : ℂ)) s

/-- Definitional unfolding of `dirichletSeriesD`. -/
theorem dirichletSeriesD_def (K : Type*) [Field K] [NumberField K]
    (S : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K)))
    (f : IsDedekindDomain.HeightOneSpectrum (𝓞 K) → ℕ)
    (hf_pos : ∀ p, p ∉ S → 1 ≤ f p) (hf_sub : HasFiniteSublevel K S f) (s : ℂ) :
    dirichletSeriesD K S f hf_pos hf_sub s =
      LSeries (fun n ↦ (incrementB K S f hf_pos hf_sub n : ℂ)) s :=
  rfl

/-- The prime-indexed Dirichlet series
`H_{K,f,S}(s) = ∑_{p ∉ S} log N(p) / (f(p)^s (1 - N(p)^{-s}))`. -/
@[expose] noncomputable def dirichletSeriesH (K : Type*) [Field K] [NumberField K]
    (S : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K)))
    (f : IsDedekindDomain.HeightOneSpectrum (𝓞 K) → ℕ) (s : ℂ) : ℂ :=
  ∑' p : {p : IsDedekindDomain.HeightOneSpectrum (𝓞 K) // p ∉ S},
    (Real.log (Ideal.absNorm p.1.asIdeal) : ℂ) /
      ((f p.1 : ℂ) ^ s * (1 - (Ideal.absNorm p.1.asIdeal : ℂ) ^ (-s)))

/-- Definitional unfolding of `dirichletSeriesH`. -/
theorem dirichletSeriesH_def (K : Type*) [Field K] [NumberField K]
    (S : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K)))
    (f : IsDedekindDomain.HeightOneSpectrum (𝓞 K) → ℕ) (s : ℂ) :
    dirichletSeriesH K S f s =
      ∑' p : {p : IsDedekindDomain.HeightOneSpectrum (𝓞 K) // p ∉ S},
        (Real.log (Ideal.absNorm p.1.asIdeal) : ℂ) /
          ((f p.1 : ℂ) ^ s * (1 - (Ideal.absNorm p.1.asIdeal : ℂ) ^ (-s))) :=
  rfl

private lemma log_absNorm_nonneg {K : Type*} [Field K] [NumberField K]
    (p : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) :
    0 ≤ Real.log (Ideal.absNorm p.asIdeal : ℝ) :=
  Real.log_nonneg (by exact_mod_cast le_trans (by decide : 1 ≤ 2) (two_le_absNorm_prime p))

private lemma absNorm_real_pos {K : Type*} [Field K] [NumberField K]
    (p : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) :
    (0 : ℝ) < Ideal.absNorm p.asIdeal := by
  exact_mod_cast lt_of_lt_of_le (by decide : 0 < 2) (two_le_absNorm_prime p)

private lemma natCast_absNorm_cpow_mul_neg {K : Type*} [Field K] [NumberField K]
    (p : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) (s : ℂ) :
    (Ideal.absNorm p.asIdeal : ℂ) ^ s * (Ideal.absNorm p.asIdeal : ℂ) ^ (-s) = 1 := by
  have hp0 : (Ideal.absNorm p.asIdeal : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.lt_of_lt_of_le (by decide : 0 < 2) (two_le_absNorm_prime p)).ne'
  rw [← Complex.cpow_add _ _ hp0]
  simp

private lemma one_sub_absNorm_cpow_neg_ne_zero {K : Type*} [Field K] [NumberField K]
    (p : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) {s : ℂ} (hs : 0 < s.re) :
    1 - (Ideal.absNorm p.asIdeal : ℂ) ^ (-s) ≠ 0 := by
  intro h
  have h1 : ‖(Ideal.absNorm p.asIdeal : ℂ) ^ (-s)‖ = 1 := by
    rw [← sub_eq_zero.mp h, norm_one]
  have hlt : ‖(Ideal.absNorm p.asIdeal : ℂ) ^ (-s)‖ < 1 := by
    rw [Complex.norm_natCast_cpow_of_pos (Nat.lt_of_lt_of_le (by decide) (two_le_absNorm_prime p)),
      Complex.neg_re]
    exact Real.rpow_lt_one_of_one_lt_of_neg
      (by exact_mod_cast two_le_absNorm_prime p) (neg_lt_zero.mpr hs)
  linarith

private lemma dirichletTermC_summable {K : Type*} [Field K] [NumberField K]
    (S : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K)))
    (f : IsDedekindDomain.HeightOneSpectrum (𝓞 K) → ℕ)
    (hf_pos : ∀ p, p ∉ S → 1 ≤ f p) {s : ℂ} (hs : 1 < s.re)
    (hf_sum : Summable fun p : {p : IsDedekindDomain.HeightOneSpectrum (𝓞 K) // p ∉ S} ↦
      Real.log (Ideal.absNorm p.1.asIdeal) * (f p.1 : ℝ) ^ (-s.re)) :
    Summable fun x : ({p : IsDedekindDomain.HeightOneSpectrum (𝓞 K) // p ∉ S} × ℕ) × ℕ ↦
      (Real.log (Ideal.absNorm x.1.1.1.asIdeal) : ℂ) /
        ((f x.1.1.1 * Ideal.absNorm x.1.1.1.asIdeal ^ x.1.2 * (x.2 + 1) : ℕ) : ℂ) ^ s := by
  let gR : ({p : IsDedekindDomain.HeightOneSpectrum (𝓞 K) // p ∉ S} × ℕ) → ℝ := fun pk ↦
    Real.log (Ideal.absNorm pk.1.1.asIdeal) * (f pk.1.1 : ℝ) ^ (-s.re) *
      ((Ideal.absNorm pk.1.1.asIdeal : ℝ) ^ (-s.re)) ^ pk.2
  have hgR_nonneg : 0 ≤ gR := fun pk ↦ by
    dsimp [gR]
    refine mul_nonneg (mul_nonneg (Real.log_nonneg ?_) ?_) ?_
    · exact_mod_cast le_trans (by decide : 1 ≤ 2) (two_le_absNorm_prime pk.1.1)
    · positivity
    · positivity
  have hgR_sum : Summable gR := by
    rw [summable_prod_of_nonneg hgR_nonneg]
    refine ⟨fun p ↦ ?_, ?_⟩
    · have hgeom : Summable fun k : ℕ ↦ ((Ideal.absNorm p.1.asIdeal : ℝ) ^ (-s.re)) ^ k := by
        refine summable_geometric_of_lt_one (by positivity) ?_
        exact Real.rpow_lt_one_of_one_lt_of_neg
          (by exact_mod_cast two_le_absNorm_prime p.1) (by linarith)
      dsimp only [gR]
      exact hgeom.mul_left _
    · have hmaj : Summable fun p : {p // p ∉ S} ↦
          2 * (Real.log (Ideal.absNorm p.1.asIdeal) * (f p.1 : ℝ) ^ (-s.re)) :=
        hf_sum.mul_left 2
      refine hmaj.of_nonneg_of_le (fun p ↦ tsum_nonneg fun k ↦ hgR_nonneg (p, k)) fun p ↦ ?_
      dsimp [gR]
      rw [tsum_mul_left]
      have hratio_le : (Ideal.absNorm p.1.asIdeal : ℝ) ^ (-s.re) ≤ 1 / 2 := by
        have h2 : (2 : ℝ) ≤ Ideal.absNorm p.1.asIdeal := TauCeti.two_le_absNorm_asIdeal_real p.1
        calc (Ideal.absNorm p.1.asIdeal : ℝ) ^ (-s.re)
            ≤ (Ideal.absNorm p.1.asIdeal : ℝ) ^ (-1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
          _ = (Ideal.absNorm p.1.asIdeal : ℝ)⁻¹ := Real.rpow_neg_one _
          _ ≤ (2 : ℝ)⁻¹ := inv_anti₀ two_pos h2
          _ = 1 / 2 := by norm_num
      have hgeom_le : (∑' k : ℕ, ((Ideal.absNorm p.1.asIdeal : ℝ) ^ (-s.re)) ^ k) ≤ 2 := by
        rw [tsum_geometric_of_lt_one (by positivity) (by linarith)]
        have hpos : 0 < 1 - (Ideal.absNorm p.1.asIdeal : ℝ) ^ (-s.re) := by linarith
        rw [inv_le_comm₀ hpos two_pos]
        linarith
      calc Real.log (Ideal.absNorm p.1.asIdeal) * (f p.1 : ℝ) ^ (-s.re) *
            (∑' k : ℕ, ((Ideal.absNorm p.1.asIdeal : ℝ) ^ (-s.re)) ^ k)
          ≤ Real.log (Ideal.absNorm p.1.asIdeal) * (f p.1 : ℝ) ^ (-s.re) * 2 := by
            gcongr
        _ = 2 * (Real.log (Ideal.absNorm p.1.asIdeal) * (f p.1 : ℝ) ^ (-s.re)) := by ring
  have hr_sum : Summable fun r : ℕ ↦ ((r + 1 : ℕ) : ℝ) ^ (-s.re) := by
    have h1 := (Real.summable_nat_rpow_inv.mpr hs).comp_injective Nat.succ_injective
    refine h1.congr fun r ↦ ?_
    simp only [Function.comp_apply, Nat.cast_succ]
    rw [← Real.rpow_neg (by positivity)]
  have hprod : Summable fun x : ({p // p ∉ S} × ℕ) × ℕ ↦
      gR x.1 * ((x.2 + 1 : ℕ) : ℝ) ^ (-s.re) :=
    Summable.mul_of_nonneg hgR_sum hr_sum (fun _ ↦ hgR_nonneg _) (fun _ ↦ by positivity)
  refine hprod.of_norm_bounded fun ⟨⟨p, k⟩, r⟩ ↦ ?_
  have hf_pos' : (0 : ℝ) < f p.1 := by exact_mod_cast hf_pos p.1 p.2
  have hN_pos : (0 : ℝ) < Ideal.absNorm p.1.asIdeal := absNorm_real_pos p.1
  have hr_pos : (0 : ℝ) < (r + 1 : ℕ) := by positivity
  have hm_pos : 0 < f p.1 * Ideal.absNorm p.1.asIdeal ^ k * (r + 1) :=
    Nat.mul_pos (Nat.mul_pos (hf_pos p.1 p.2)
      (pow_pos (Nat.lt_of_lt_of_le (by decide) (two_le_absNorm_prime p.1)) k)) (Nat.succ_pos r)
  have hlog_nonneg : 0 ≤ Real.log (Ideal.absNorm p.1.asIdeal) :=
    Real.log_nonneg (by linarith [TauCeti.two_le_absNorm_asIdeal_real p.1])
  rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hlog_nonneg,
    Complex.norm_natCast_cpow_of_pos hm_pos, div_eq_mul_inv,
    ← Real.rpow_neg (by exact_mod_cast hm_pos.le)]
  have hcast : ((f p.1 * Ideal.absNorm p.1.asIdeal ^ k * (r + 1) : ℕ) : ℝ) =
      (f p.1 : ℝ) * (Ideal.absNorm p.1.asIdeal : ℝ) ^ k * ((r + 1 : ℕ) : ℝ) := by
    push_cast
    ring
  rw [hcast, Real.mul_rpow (by positivity) (by positivity),
    Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast,
    ← Real.rpow_mul (by positivity), mul_comm (k : ℝ) (-s.re),
    Real.rpow_mul (by positivity), Real.rpow_natCast]
  dsimp [gR]
  apply le_of_eq
  ring

/-- **Factorization of `dirichletSeriesD`**: for `1 < s.re`, assuming positivity, sublevel
finiteness, and `Summable (fun p ∉ S ↦ log N(p) * f(p) ^ (-s.re))`, both `D_{K,f,S}(s)` and
`H_{K,f,S}(s)` converge absolutely and satisfy `D_{K,f,S}(s) = ζ(s) H_{K,f,S}(s)`. -/
theorem prop_dirichlet (K : Type*) [Field K] [NumberField K]
    (S : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K)))
    (f : IsDedekindDomain.HeightOneSpectrum (𝓞 K) → ℕ)
    (hf_pos : ∀ p, p ∉ S → 1 ≤ f p) (hf_sub : HasFiniteSublevel K S f)
    {s : ℂ} (hs : 1 < s.re)
    (hf_sum : Summable fun p : {p : IsDedekindDomain.HeightOneSpectrum (𝓞 K) // p ∉ S} ↦
      Real.log (Ideal.absNorm p.1.asIdeal) * (f p.1 : ℝ) ^ (-s.re)) :
    LSeriesSummable (fun n ↦ (incrementB K S f hf_pos hf_sub n : ℂ)) s ∧
    Summable (fun p : {p : IsDedekindDomain.HeightOneSpectrum (𝓞 K) // p ∉ S} ↦
      (Real.log (Ideal.absNorm p.1.asIdeal) : ℂ) /
        ((f p.1 : ℂ) ^ s * (1 - (Ideal.absNorm p.1.asIdeal : ℂ) ^ (-s)))) ∧
    dirichletSeriesD K S f hf_pos hf_sub s = riemannZeta s * dirichletSeriesH K S f s := by
  let termC : ({p : IsDedekindDomain.HeightOneSpectrum (𝓞 K) // p ∉ S} × ℕ) × ℕ → ℂ :=
    fun x ↦ (Real.log (Ideal.absNorm x.1.1.1.asIdeal) : ℂ) /
      ((f x.1.1.1 * Ideal.absNorm x.1.1.1.asIdeal ^ x.1.2 * (x.2 + 1) : ℕ) : ℂ) ^ s
  have hsumC : Summable termC := dirichletTermC_summable S f hf_pos hs hf_sum
  have hs0 : 0 < s.re := zero_lt_one.trans hs
  have hfactor : ∀ (p : {p // p ∉ S}) (k r : ℕ),
      termC ((p, k), r) =
        ((Real.log (Ideal.absNorm p.1.asIdeal) : ℂ) / (f p.1 : ℂ) ^ s *
          ((Ideal.absNorm p.1.asIdeal : ℂ) ^ (-s)) ^ k) * (1 / ((r + 1 : ℕ) : ℂ) ^ s) := by
    intro p k r
    dsimp [termC]
    have h1 : ((f p.1 * Ideal.absNorm p.1.asIdeal ^ k * (r + 1) : ℕ) : ℂ) ^ s =
        (f p.1 : ℂ) ^ s * ((Ideal.absNorm p.1.asIdeal : ℂ) ^ s) ^ k * ((r + 1 : ℕ) : ℂ) ^ s := by
      have hmul1 : ((f p.1 * Ideal.absNorm p.1.asIdeal ^ k : ℕ) : ℂ) ^ s *
          ((r + 1 : ℕ) : ℂ) ^ s =
          ((f p.1 * Ideal.absNorm p.1.asIdeal ^ k * (r + 1) : ℕ) : ℂ) ^ s := by
        simpa [Complex.ofReal_natCast, Nat.cast_mul] using
          (Complex.mul_cpow_ofReal_nonneg
            (Nat.cast_nonneg (f p.1 * Ideal.absNorm p.1.asIdeal ^ k))
            (Nat.cast_nonneg (r + 1)) s).symm
      have hmul2 : ((f p.1 * Ideal.absNorm p.1.asIdeal ^ k : ℕ) : ℂ) ^ s =
          (f p.1 : ℂ) ^ s * ((Ideal.absNorm p.1.asIdeal ^ k : ℕ) : ℂ) ^ s := by
        simpa [Complex.ofReal_natCast, Nat.cast_mul] using
          Complex.mul_cpow_ofReal_nonneg (Nat.cast_nonneg (f p.1))
            (Nat.cast_nonneg (Ideal.absNorm p.1.asIdeal ^ k)) s
      have hpow : ((Ideal.absNorm p.1.asIdeal ^ k : ℕ) : ℂ) ^ s =
          ((Ideal.absNorm p.1.asIdeal : ℂ) ^ s) ^ k := by
        rw [Nat.cast_pow, ← Complex.natCast_cpow_natCast_mul, Complex.cpow_nat_mul]
      rw [← hmul1, hmul2, hpow]
    rw [h1, Complex.cpow_neg]
    have hNne : (Ideal.absNorm p.1.asIdeal : ℂ) ^ s ≠ 0 :=
      Complex.cpow_ne_zero_iff.mpr (Or.inl p.1.natCast_absNorm_ne_zero)
    have hfne : (f p.1 : ℂ) ^ s ≠ 0 :=
      Complex.cpow_ne_zero_iff.mpr (Or.inl (Nat.cast_ne_zero.mpr (by
        have := hf_pos p.1 p.2; omega)))
    have hrne : ((r + 1 : ℕ) : ℂ) ^ s ≠ 0 :=
      Complex.cpow_ne_zero_iff.mpr (Or.inl (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero r)))
    rw [inv_pow]
    field_simp
  have hreidx : Summable fun x : {p // p ∉ S} × (ℕ × ℕ) ↦ termC ((x.1, x.2.1), x.2.2) :=
    (Equiv.prodAssoc _ _ _).symm.summable_iff.mpr hsumC
  have houter : Summable fun p : {p // p ∉ S} ↦ ∑' kr : ℕ × ℕ, termC ((p, kr.1), kr.2) :=
    hreidx.prod
  have hinner_val : ∀ p : {p // p ∉ S},
      (∑' kr : ℕ × ℕ, termC ((p, kr.1), kr.2)) =
        riemannZeta s * ((Real.log (Ideal.absNorm p.1.asIdeal) : ℂ) /
          ((f p.1 : ℂ) ^ s * (1 - (Ideal.absNorm p.1.asIdeal : ℂ) ^ (-s)))) := by
    intro p
    have hsub_p : Summable fun kr : ℕ × ℕ ↦ termC ((p, kr.1), kr.2) := hreidx.prod_factor p
    rw [hsub_p.tsum_prod]
    have hgeom : Summable fun k : ℕ ↦ ((Ideal.absNorm p.1.asIdeal : ℂ) ^ (-s)) ^ k := by
      refine summable_geometric_of_norm_lt_one ?_
      rw [Complex.norm_natCast_cpow_of_pos (Nat.lt_of_lt_of_le (by decide)
        (two_le_absNorm_prime p.1)), Complex.neg_re]
      exact Real.rpow_lt_one_of_one_lt_of_neg
        (by exact_mod_cast two_le_absNorm_prime p.1) (by linarith)
    have hzeta : Summable fun r : ℕ ↦ 1 / ((r + 1 : ℕ) : ℂ) ^ s := by
      have h := Complex.summable_one_div_nat_cpow.mpr hs
      refine (h.comp_injective Nat.succ_injective).congr fun r ↦ ?_
      simp
    have h1 : ∀ k : ℕ, (∑' r : ℕ, termC ((p, k), r)) =
        ((Real.log (Ideal.absNorm p.1.asIdeal) : ℂ) / (f p.1 : ℂ) ^ s *
          ((Ideal.absNorm p.1.asIdeal : ℂ) ^ (-s)) ^ k) * riemannZeta s := by
      intro k
      simp_rw [hfactor p k, tsum_mul_left]
      have hz_eq : (∑' r : ℕ, 1 / ((r + 1 : ℕ) : ℂ) ^ s) = riemannZeta s := by
        simpa [Nat.cast_add, Nat.cast_one] using (zeta_eq_tsum_one_div_nat_add_one_cpow hs).symm
      rw [hz_eq]
    have hsub_ne : 1 - (Ideal.absNorm p.1.asIdeal : ℂ) ^ (-s) ≠ 0 :=
      one_sub_absNorm_cpow_neg_ne_zero p.1 hs0
    have hfne : (f p.1 : ℂ) ^ s ≠ 0 :=
      Complex.cpow_ne_zero_iff.mpr (Or.inl (Nat.cast_ne_zero.mpr (by
        have := hf_pos p.1 p.2; omega)))
    simp_rw [h1, tsum_mul_right, tsum_mul_left, tsum_geometric_of_norm_lt_one (by
      rw [Complex.norm_natCast_cpow_of_pos (Nat.lt_of_lt_of_le (by decide)
        (two_le_absNorm_prime p.1)), Complex.neg_re]
      exact Real.rpow_lt_one_of_one_lt_of_neg
        (by exact_mod_cast two_le_absNorm_prime p.1) (by linarith))]
    field_simp
  have hsum_H_mul : Summable fun p : {p // p ∉ S} ↦
      riemannZeta s * ((Real.log (Ideal.absNorm p.1.asIdeal) : ℂ) /
        ((f p.1 : ℂ) ^ s * (1 - (Ideal.absNorm p.1.asIdeal : ℂ) ^ (-s)))) :=
    houter.congr hinner_val
  have hzeta_ne : riemannZeta s ≠ 0 := riemannZeta_ne_zero_of_one_lt_re hs
  have hsum_H : Summable fun p : {p // p ∉ S} ↦
      (Real.log (Ideal.absNorm p.1.asIdeal) : ℂ) /
        ((f p.1 : ℂ) ^ s * (1 - (Ideal.absNorm p.1.asIdeal : ℂ) ^ (-s))) := by
    refine (hsum_H_mul.mul_left (riemannZeta s)⁻¹).congr fun p ↦ ?_
    rw [← mul_assoc, inv_mul_cancel₀ hzeta_ne, one_mul]
  let g : ({p : IsDedekindDomain.HeightOneSpectrum (𝓞 K) // p ∉ S} × ℕ) × ℕ → ℕ :=
    fun x ↦ x.1.1.1 |> fun p ↦ f p * Ideal.absNorm p.asIdeal ^ x.1.2 * (x.2 + 1)
  have hfib := hsumC.hasSum.tsum_fiberwise g
  have hfib_eq : ∀ n : ℕ, (∑' x : g ⁻¹' {n}, termC x) =
      LSeries.term (fun m ↦ (incrementB K S f hf_pos hf_sub m : ℂ)) s n := by
    intro n
    rcases eq_or_ne n 0 with rfl | hn
    · have hempty : IsEmpty (g ⁻¹' {0}) := by
        refine ⟨fun ⟨⟨⟨p, k⟩, r⟩, hx⟩ ↦ ?_⟩
        simp only [Set.mem_preimage, Set.mem_singleton_iff, g] at hx
        have hpos : 0 < f p.1 * Ideal.absNorm p.1.asIdeal ^ k * (r + 1) :=
          Nat.mul_pos (Nat.mul_pos (hf_pos p.1 p.2)
            (pow_pos (Nat.lt_of_lt_of_le (by decide) (two_le_absNorm_prime p.1)) k))
            (Nat.succ_pos r)
        omega
      simp
    · have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn
      rw [LSeries.term_of_ne_zero hn, prop_increment K S f hf_pos hf_sub hn1]
      let e : (g ⁻¹' {n}) ≃
          {pk : {p : IsDedekindDomain.HeightOneSpectrum (𝓞 K) // p ∉ S} × ℕ //
            f pk.1.1 * Ideal.absNorm pk.1.1.asIdeal ^ pk.2 ∣ n} :=
        { toFun x := ⟨x.1.1, x.1.2 + 1, by simpa [g] using x.2.symm⟩
          invFun y := ⟨⟨y.1, n / (f y.1.1.1 * Ideal.absNorm y.1.1.1.asIdeal ^ y.1.2) - 1⟩, by
            have hdvd : f y.1.1.1 * Ideal.absNorm y.1.1.1.asIdeal ^ y.1.2 ∣ n := y.2
            have hm_pos : 0 < f y.1.1.1 * Ideal.absNorm y.1.1.1.asIdeal ^ y.1.2 :=
              Nat.mul_pos (hf_pos y.1.1.1 y.1.1.2)
                (pow_pos (Nat.lt_of_lt_of_le (by decide) (two_le_absNorm_prime y.1.1.1)) _)
            have hdiv_pos : 1 ≤ n / (f y.1.1.1 * Ideal.absNorm y.1.1.1.asIdeal ^ y.1.2) :=
              Nat.div_pos (Nat.le_of_dvd hn1 hdvd) hm_pos
            simp only [Set.mem_preimage, Set.mem_singleton_iff, g]
            rw [Nat.sub_add_cancel hdiv_pos, Nat.mul_div_cancel' hdvd]⟩
          left_inv x := by
            rcases x with ⟨⟨⟨p, k⟩, r⟩, hx⟩
            simp only [Set.mem_preimage, Set.mem_singleton_iff, g] at hx
            have hm_pos : 0 < f p.1 * Ideal.absNorm p.1.asIdeal ^ k :=
              Nat.mul_pos (hf_pos p.1 p.2)
                (pow_pos (Nat.lt_of_lt_of_le (by decide) (two_le_absNorm_prime p.1)) k)
            ext
            · rfl
            · rfl
            · dsimp
              rw [← hx, Nat.mul_div_cancel_left _ hm_pos, Nat.add_sub_cancel]
          right_inv y := by ext <;> rfl }
      rw [← e.symm.tsum_eq]
      have hterm_eq : ∀ y : {pk : {p // p ∉ S} × ℕ //
            f pk.1.1 * Ideal.absNorm pk.1.1.asIdeal ^ pk.2 ∣ n},
          termC (e.symm y).1 = (Real.log (Ideal.absNorm y.1.1.1.asIdeal) : ℂ) / (n : ℂ) ^ s := by
        intro y
        have hhy := (e.symm y).2
        simp only [Set.mem_preimage, Set.mem_singleton_iff, g] at hhy
        dsimp [termC]
        change (Real.log (Ideal.absNorm y.1.1.1.asIdeal) : ℂ) /
          ((f y.1.1.1 * Ideal.absNorm y.1.1.1.asIdeal ^ y.1.2 *
            (n / (f y.1.1.1 * Ideal.absNorm y.1.1.1.asIdeal ^ y.1.2) - 1 + 1) : ℕ) : ℂ) ^ s =
          (Real.log (Ideal.absNorm y.1.1.1.asIdeal) : ℂ) / (n : ℂ) ^ s
        rw [show f y.1.1.1 * Ideal.absNorm y.1.1.1.asIdeal ^ y.1.2 *
            (n / (f y.1.1.1 * Ideal.absNorm y.1.1.1.asIdeal ^ y.1.2) - 1 + 1) = n from hhy]
      simp_rw [hterm_eq]
      let sf : Finset {p : IsDedekindDomain.HeightOneSpectrum (𝓞 K) // p ∉ S} :=
        ((hf_sub n).preimage Subtype.val_injective.injOn).toFinset
      let kf : Finset ℕ := Finset.range (n + 1)
      have hsub_supp : ∀ pk : {p // p ∉ S} × ℕ,
          f pk.1.1 * Ideal.absNorm pk.1.1.asIdeal ^ pk.2 ∣ n → pk ∈ sf ×ˢ kf := by
        intro pk hdvd
        have hle := Nat.le_of_dvd hn1 hdvd
        have hfp : f pk.1.1 ≤ n := le_trans
          (Nat.le_mul_of_pos_right _ (pow_pos
            (Nat.lt_of_lt_of_le (by decide) (two_le_absNorm_prime pk.1.1)) pk.2)) hle
        have hkp : pk.2 < n + 1 := by
          by_contra hge
          rw [not_lt] at hge
          have h2 : 2 ≤ Ideal.absNorm pk.1.1.asIdeal := two_le_absNorm_prime pk.1.1
          have hlt : n < 2 ^ pk.2 := lt_of_lt_of_le Nat.lt_two_pow_self
            (Nat.pow_le_pow_right (by decide) (Nat.le_of_succ_le hge))
          have hgt : n < f pk.1.1 * Ideal.absNorm pk.1.1.asIdeal ^ pk.2 := lt_of_lt_of_le hlt
            (le_trans (Nat.pow_le_pow_left h2 pk.2)
              (Nat.le_mul_of_pos_left _ (hf_pos pk.1.1 pk.1.2)))
          omega
        exact Finset.mem_product.mpr ⟨by simpa [sf] using ⟨pk.1.2, hfp⟩,
          Finset.mem_range.mpr hkp⟩
      have htsum_sub : (∑' y : {pk : {p // p ∉ S} × ℕ //
            f pk.1.1 * Ideal.absNorm pk.1.1.asIdeal ^ pk.2 ∣ n},
          (Real.log (Ideal.absNorm y.1.1.1.asIdeal) : ℂ) / (n : ℂ) ^ s) =
          ∑ pk ∈ sf ×ˢ kf,
            if f pk.1.1 * Ideal.absNorm pk.1.1.asIdeal ^ pk.2 ∣ n
            then (Real.log (Ideal.absNorm pk.1.1.asIdeal) : ℂ) / (n : ℂ) ^ s else 0 := by
        have hsub_eq := tsum_subtype ({pk : {p // p ∉ S} × ℕ |
            f pk.1.1 * Ideal.absNorm pk.1.1.asIdeal ^ pk.2 ∣ n})
          (fun pk ↦ (Real.log (Ideal.absNorm pk.1.1.asIdeal) : ℂ) / (n : ℂ) ^ s)
        change (∑' y : {pk : {p // p ∉ S} × ℕ |
            f pk.1.1 * Ideal.absNorm pk.1.1.asIdeal ^ pk.2 ∣ n},
          (Real.log (Ideal.absNorm y.1.1.1.asIdeal) : ℂ) / (n : ℂ) ^ s) = _
        rw [hsub_eq, tsum_eq_sum]
        · refine Finset.sum_congr rfl fun pk _ ↦ ?_
          simp [Set.indicator]
        · intro pk hpk
          simp only [Set.indicator, Set.mem_ofPred_eq]
          split_ifs with hdvd
          · exact absurd (hsub_supp pk hdvd) hpk
          · rfl
      have htsum_real : (∑' p : {p // p ∉ S}, Real.log (Ideal.absNorm p.1.asIdeal) *
            ∑' k : ℕ, if f p.1 * Ideal.absNorm p.1.asIdeal ^ k ∣ n then (1 : ℝ) else 0) =
          ∑ p ∈ sf, Real.log (Ideal.absNorm p.1.asIdeal) *
            ∑ k ∈ kf, if f p.1 * Ideal.absNorm p.1.asIdeal ^ k ∣ n then (1 : ℝ) else 0 := by
        have hinner (p : {p // p ∉ S}) :
            (∑' k : ℕ, if f p.1 * Ideal.absNorm p.1.asIdeal ^ k ∣ n then (1 : ℝ) else 0) =
              ∑ k ∈ kf, if f p.1 * Ideal.absNorm p.1.asIdeal ^ k ∣ n then (1 : ℝ) else 0 := by
          rw [tsum_eq_sum]
          intro k hk
          refine ite_eq_right fun hdvd ↦ ?_
          exact absurd (hsub_supp (p, k) hdvd) (fun hmem ↦ hk (Finset.mem_product.mp hmem).2)
        simp_rw [hinner]
        rw [tsum_eq_sum]
        intro p hp
        have hzero : (∑ k ∈ kf,
            if f p.1 * Ideal.absNorm p.1.asIdeal ^ k ∣ n then (1 : ℝ) else 0) = 0 := by
          refine Finset.sum_eq_zero fun k _ ↦ ite_eq_right fun hdvd ↦ ?_
          exact absurd (hsub_supp (p, k) hdvd) (fun hmem ↦ hp (Finset.mem_product.mp hmem).1)
        simp [hzero]
      rw [htsum_sub, htsum_real, Finset.sum_product]
      push_cast
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [Finset.mul_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      split_ifs <;> simp
  have hLS : LSeriesSummable (fun n ↦ (incrementB K S f hf_pos hf_sub n : ℂ)) s :=
    hfib.summable.congr hfib_eq
  refine ⟨hLS, hsum_H, ?_⟩
  rw [dirichletSeriesD_def, LSeries, dirichletSeriesH_def, ← tsum_mul_left]
  have heq1 : (∑' n : ℕ, LSeries.term (fun m ↦ (incrementB K S f hf_pos hf_sub m : ℂ)) s n) =
      ∑' x, termC x :=
    (hfib.congr_fun fun n ↦ (hfib_eq n).symm).tsum_eq
  have heq2 : (∑' x, termC x) = ∑' p : {p // p ∉ S},
      riemannZeta s * ((Real.log (Ideal.absNorm p.1.asIdeal) : ℂ) /
        ((f p.1 : ℂ) ^ s * (1 - (Ideal.absNorm p.1.asIdeal : ℂ) ^ (-s)))) := by
    calc ∑' x, termC x
        = ∑' x : {p // p ∉ S} × (ℕ × ℕ), termC ((x.1, x.2.1), x.2.2) :=
          ((Equiv.prodAssoc _ _ _).symm.tsum_eq termC).symm
      _ = ∑' p : {p // p ∉ S}, ∑' kr : ℕ × ℕ, termC ((p, kr.1), kr.2) := hreidx.tsum_prod
      _ = ∑' p : {p // p ∉ S}, riemannZeta s * ((Real.log (Ideal.absNorm p.1.asIdeal) : ℂ) /
            ((f p.1 : ℂ) ^ s * (1 - (Ideal.absNorm p.1.asIdeal : ℂ) ^ (-s)))) :=
          tsum_congr hinner_val
  rw [heq1, heq2]

/-! ### Sections 2 & 4: Linear prime growth, `S`-zeta logarithmic derivative, and `J_{K,f,S}` -/

/-- The asymptotic linear prime growth condition `f(p) = c N(p) + O(N(p)^{1 - δ})` on primes
`p ∉ S` with `c > 0` and `δ > 0`. -/
@[expose] def HasLinearPrimeGrowth (K : Type*) [Field K] [NumberField K]
    (S : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K)))
    (f : IsDedekindDomain.HeightOneSpectrum (𝓞 K) → ℕ) (c δ : ℝ) : Prop :=
  0 < c ∧ 0 < δ ∧ ∃ C : ℝ, 0 ≤ C ∧
    ∀ p : IsDedekindDomain.HeightOneSpectrum (𝓞 K), p ∉ S →
      |(f p : ℝ) - c * Ideal.absNorm p.asIdeal| ≤
        C * (Ideal.absNorm p.asIdeal : ℝ) ^ (1 - δ)

/-- Definitional unfolding of `HasLinearPrimeGrowth`. -/
theorem hasLinearPrimeGrowth_def (K : Type*) [Field K] [NumberField K]
    (S : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K)))
    (f : IsDedekindDomain.HeightOneSpectrum (𝓞 K) → ℕ) (c δ : ℝ) :
    HasLinearPrimeGrowth K S f c δ ↔
      0 < c ∧ 0 < δ ∧ ∃ C : ℝ, 0 ≤ C ∧
        ∀ p : IsDedekindDomain.HeightOneSpectrum (𝓞 K), p ∉ S →
          |(f p : ℝ) - c * Ideal.absNorm p.asIdeal| ≤
            C * (Ideal.absNorm p.asIdeal : ℝ) ^ (1 - δ) :=
  Iff.rfl

/-- Equivalence between `HasLinearPrimeGrowth` and the Landau `IsBigO` bound along
`Filter.cofinite` on `{p // p ∉ S}`. -/
theorem hasLinearPrimeGrowth_iff_isBigO (K : Type*) [Field K] [NumberField K]
    (S : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K)))
    (f : IsDedekindDomain.HeightOneSpectrum (𝓞 K) → ℕ) (c δ : ℝ) :
    HasLinearPrimeGrowth K S f c δ ↔
      0 < c ∧ 0 < δ ∧
        (fun p : {p : IsDedekindDomain.HeightOneSpectrum (𝓞 K) // p ∉ S} ↦
          (f p.1 : ℝ) - c * Ideal.absNorm p.1.asIdeal) =O[Filter.cofinite]
        (fun p : {p : IsDedekindDomain.HeightOneSpectrum (𝓞 K) // p ∉ S} ↦
          (Ideal.absNorm p.1.asIdeal : ℝ) ^ (1 - δ)) := by
  classical
  constructor
  · rintro ⟨hc, hδ, C, hC, hbd⟩
    refine ⟨hc, hδ, Asymptotics.IsBigO.of_bound C (Filter.Eventually.of_forall fun p ↦ ?_)⟩
    have hpos : 0 < (Ideal.absNorm p.1.asIdeal : ℝ) ^ (1 - δ) :=
      Real.rpow_pos_of_pos (absNorm_real_pos p.1) _
    rw [Real.norm_eq_abs, Real.norm_of_nonneg hpos.le]
    exact hbd p.1 p.2
  · rintro ⟨hc, hδ, hbig⟩
    refine ⟨hc, hδ, ?_⟩
    rw [Asymptotics.isBigO_iff] at hbig
    obtain ⟨C₀, hC₀⟩ := hbig
    have hfin : {p : {p : IsDedekindDomain.HeightOneSpectrum (𝓞 K) // p ∉ S} |
        ¬ ‖(f p.1 : ℝ) - c * Ideal.absNorm p.1.asIdeal‖ ≤
          C₀ * ‖(Ideal.absNorm p.1.asIdeal : ℝ) ^ (1 - δ)‖}.Finite :=
      Filter.eventually_cofinite.mp hC₀
    let F : Finset {p : IsDedekindDomain.HeightOneSpectrum (𝓞 K) // p ∉ S} := hfin.toFinset
    let C : ℝ := max C₀ 0 + ∑ q ∈ F,
      |(f q.1 : ℝ) - c * Ideal.absNorm q.1.asIdeal| /
        (Ideal.absNorm q.1.asIdeal : ℝ) ^ (1 - δ)
    refine ⟨C, add_nonneg (le_max_right _ _) (Finset.sum_nonneg fun q _ ↦ ?_), fun p hp ↦ ?_⟩
    · exact div_nonneg (abs_nonneg _) (Real.rpow_pos_of_pos (absNorm_real_pos q.1) _).le
    · let p' : {p // p ∉ S} := ⟨p, hp⟩
      have hpos : 0 < (Ideal.absNorm p.asIdeal : ℝ) ^ (1 - δ) :=
        Real.rpow_pos_of_pos (absNorm_real_pos p) _
      by_cases hpF : p' ∈ F
      · have hle : |(f p'.1 : ℝ) - c * Ideal.absNorm p'.1.asIdeal| /
            (Ideal.absNorm p'.1.asIdeal : ℝ) ^ (1 - δ) ≤ C := by
          calc |(f p'.1 : ℝ) - c * Ideal.absNorm p'.1.asIdeal| /
                (Ideal.absNorm p'.1.asIdeal : ℝ) ^ (1 - δ)
              ≤ ∑ q ∈ F, |(f q.1 : ℝ) - c * Ideal.absNorm q.1.asIdeal| /
                  (Ideal.absNorm q.1.asIdeal : ℝ) ^ (1 - δ) :=
                Finset.single_le_sum (f := fun q : {p : IsDedekindDomain.HeightOneSpectrum (𝓞 K) //
                    p ∉ S} ↦
                  |(f q.1 : ℝ) - c * Ideal.absNorm q.1.asIdeal| /
                    (Ideal.absNorm q.1.asIdeal : ℝ) ^ (1 - δ))
                  (fun q _ ↦ div_nonneg (abs_nonneg _)
                    (Real.rpow_pos_of_pos (absNorm_real_pos q.1) _).le) hpF
            _ ≤ C := le_add_of_nonneg_left (le_max_right _ _)
        rw [← div_le_iff₀ hpos]
        exact hle
      · have hnot := hpF
        rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, not_not, Real.norm_eq_abs,
          Real.norm_of_nonneg hpos.le] at hnot
        have hC₀_le : C₀ ≤ C := le_trans (le_max_left _ _)
          (le_add_of_nonneg_right (Finset.sum_nonneg fun q _ ↦
            div_nonneg (abs_nonneg _) (Real.rpow_pos_of_pos (absNorm_real_pos q.1) _).le))
        exact hnot.trans (mul_le_mul_of_nonneg_right hC₀_le hpos.le)

private lemma HasLinearPrimeGrowth.eventually_lower_bound {K : Type*} [Field K] [NumberField K]
    {S : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K))}
    {f : IsDedekindDomain.HeightOneSpectrum (𝓞 K) → ℕ} {c δ : ℝ}
    (hf : HasLinearPrimeGrowth K S f c δ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ p : IsDedekindDomain.HeightOneSpectrum (𝓞 K), p ∉ S →
      B ≤ Ideal.absNorm p.asIdeal → (c / 2) * Ideal.absNorm p.asIdeal ≤ f p := by
  obtain ⟨hc, hδ, C, hC, hbd⟩ := hf
  have htend : Filter.Tendsto (fun x : ℝ ↦ C * x ^ (-δ)) Filter.atTop (𝓝 0) := by
    simpa using (tendsto_rpow_neg_atTop hδ).const_mul C
  obtain ⟨B₀, hB₀⟩ := Filter.eventually_atTop.mp (htend.eventually (Iic_mem_nhds (half_pos hc)))
  refine ⟨max B₀ 1, le_trans zero_le_one (le_max_right _ _), fun p hp hBp ↦ ?_⟩
  have hN1 : (1 : ℝ) ≤ Ideal.absNorm p.asIdeal := le_trans (le_max_right _ _) hBp
  have hNB₀ : B₀ ≤ Ideal.absNorm p.asIdeal := le_trans (le_max_left _ _) hBp
  have hNpos : (0 : ℝ) < Ideal.absNorm p.asIdeal := by linarith
  have hCsmall : C * (Ideal.absNorm p.asIdeal : ℝ) ^ (-δ) ≤ c / 2 :=
    Set.mem_Iic.mp (hB₀ _ hNB₀)
  have hpow : (Ideal.absNorm p.asIdeal : ℝ) ^ (1 - δ) =
      (Ideal.absNorm p.asIdeal : ℝ) * (Ideal.absNorm p.asIdeal : ℝ) ^ (-δ) := by
    rw [sub_eq_add_neg, Real.rpow_add hNpos, Real.rpow_one]
  have hsub : c * Ideal.absNorm p.asIdeal - (f p : ℝ) ≤
      C * (Ideal.absNorm p.asIdeal : ℝ) ^ (1 - δ) := by
    have := neg_le_abs ((f p : ℝ) - c * Ideal.absNorm p.asIdeal)
    linarith [hbd p hp]
  calc (c / 2) * Ideal.absNorm p.asIdeal
      = c * Ideal.absNorm p.asIdeal - (c / 2) * Ideal.absNorm p.asIdeal := by ring
    _ ≤ c * Ideal.absNorm p.asIdeal -
          C * (Ideal.absNorm p.asIdeal : ℝ) ^ (-δ) * Ideal.absNorm p.asIdeal := by
        gcongr
    _ = c * Ideal.absNorm p.asIdeal - C * (Ideal.absNorm p.asIdeal : ℝ) ^ (1 - δ) := by
        rw [hpow]
        ring
    _ ≤ f p := by linarith

/-- Linear prime growth implies finite sublevel sets outside `S`. -/
theorem HasLinearPrimeGrowth.hasFiniteSublevel {K : Type*} [Field K] [NumberField K]
    {S : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K))}
    {f : IsDedekindDomain.HeightOneSpectrum (𝓞 K) → ℕ} {c δ : ℝ}
    (hf : HasLinearPrimeGrowth K S f c δ) :
    HasFiniteSublevel K S f := by
  intro M
  have hc : 0 < c := hf.1
  obtain ⟨B, hB, hlow⟩ := hf.eventually_lower_bound
  let M₀ : ℕ := Nat.ceil (max B ((2 * (M : ℝ)) / c))
  refine (Ring.HasFiniteQuotients.finite_absNorm_heightOneSpectrum_le (S := 𝓞 K) M₀).subset ?_
  rintro p ⟨hpS, hfp⟩
  rw [Set.mem_ofPred_eq]
  by_contra hlt
  rw [not_le] at hlt
  dsimp only [M₀] at hlt
  have hltR : max B ((2 * (M : ℝ)) / c) < Ideal.absNorm p.asIdeal :=
    lt_of_le_of_lt (Nat.le_ceil _) (by exact_mod_cast hlt)
  have hBp : B ≤ Ideal.absNorm p.asIdeal := le_trans (le_max_left _ _) hltR.le
  have hMp : (2 * (M : ℝ)) / c < Ideal.absNorm p.asIdeal := lt_of_le_of_lt (le_max_right _ _) hltR
  have h1 : (c / 2) * Ideal.absNorm p.asIdeal ≤ f p := hlow p hpS hBp
  have h2 : (M : ℝ) < (c / 2) * Ideal.absNorm p.asIdeal := by
    rw [div_lt_iff₀ hc] at hMp
    linarith
  have hfpR : (f p : ℝ) ≤ M := by exact_mod_cast hfp
  linarith

private lemma summable_log_mul_absNorm_rpow_neg {K : Type*} [Field K] [NumberField K]
    (S : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K))) {σ : ℝ} (hσ : 1 < σ) :
    Summable fun p : {p : IsDedekindDomain.HeightOneSpectrum (𝓞 K) // p ∉ S} ↦
      Real.log (Ideal.absNorm p.1.asIdeal) * (Ideal.absNorm p.1.asIdeal : ℝ) ^ (-σ) := by
  let σ' : ℝ := (1 + σ) / 2
  have hσ'1 : 1 < σ' := by dsimp [σ']; linarith
  have hε : 0 < σ - σ' := by dsimp [σ']; linarith
  have hmaj : Summable fun p : {p : IsDedekindDomain.HeightOneSpectrum (𝓞 K) // p ∉ S} ↦
      (σ - σ')⁻¹ * (Ideal.absNorm p.1.asIdeal : ℝ) ^ (-σ') :=
    ((TauCeti.summable_absNorm_rpow_primes_of_one_lt hσ'1).subtype _).mul_left _
  refine hmaj.of_nonneg_of_le (fun p ↦ mul_nonneg (log_absNorm_nonneg p.1) (by positivity))
    fun p ↦ ?_
  have hNpos : (0 : ℝ) < Ideal.absNorm p.1.asIdeal := absNorm_real_pos p.1
  have hlog : Real.log (Ideal.absNorm p.1.asIdeal) ≤
      (Ideal.absNorm p.1.asIdeal : ℝ) ^ (σ - σ') / (σ - σ') :=
    Real.log_le_rpow_div hNpos.le hε
  calc Real.log (Ideal.absNorm p.1.asIdeal) * (Ideal.absNorm p.1.asIdeal : ℝ) ^ (-σ)
      ≤ ((Ideal.absNorm p.1.asIdeal : ℝ) ^ (σ - σ') / (σ - σ')) *
          (Ideal.absNorm p.1.asIdeal : ℝ) ^ (-σ) := by
        gcongr
    _ = (σ - σ')⁻¹ *
          ((Ideal.absNorm p.1.asIdeal : ℝ) ^ (σ - σ') *
            (Ideal.absNorm p.1.asIdeal : ℝ) ^ (-σ)) := by
        rw [div_eq_inv_mul]
        ring
    _ = (σ - σ')⁻¹ * (Ideal.absNorm p.1.asIdeal : ℝ) ^ (-σ') := by
        rw [← Real.rpow_add hNpos, show σ - σ' + -σ = -σ' by ring]

/-- Under `HasLinearPrimeGrowth`, `∑_{p ∉ S} log N(p) * f(p)^{-σ}` converges for every
`1 < σ`. -/
theorem HasLinearPrimeGrowth.summable_log_mul_rpow_neg {K : Type*} [Field K] [NumberField K]
    {S : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K))}
    {f : IsDedekindDomain.HeightOneSpectrum (𝓞 K) → ℕ} {c δ : ℝ}
    (hf : HasLinearPrimeGrowth K S f c δ) {σ : ℝ} (hσ : 1 < σ) :
    Summable fun p : {p : IsDedekindDomain.HeightOneSpectrum (𝓞 K) // p ∉ S} ↦
      Real.log (Ideal.absNorm p.1.asIdeal) * (f p.1 : ℝ) ^ (-σ) := by
  have hc : 0 < c := hf.1
  obtain ⟨B, hB, hlow⟩ := hf.eventually_lower_bound
  have hmaj : Summable fun p : {p // p ∉ S} ↦
      (c / 2) ^ (-σ) *
        (Real.log (Ideal.absNorm p.1.asIdeal) * (Ideal.absNorm p.1.asIdeal : ℝ) ^ (-σ)) :=
    (summable_log_mul_absNorm_rpow_neg S hσ).mul_left _
  refine hmaj.of_norm_bounded_eventually ?_
  have hfin : {p : {p : IsDedekindDomain.HeightOneSpectrum (𝓞 K) // p ∉ S} |
      Ideal.absNorm p.1.asIdeal ≤ Nat.ceil B}.Finite :=
    ((Ring.HasFiniteQuotients.finite_absNorm_heightOneSpectrum_le (S := 𝓞 K)
      (Nat.ceil B)).preimage Subtype.val_injective.injOn)
  filter_upwards [hfin.compl_mem_cofinite] with p hp
  simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hp
  have hBp : B ≤ Ideal.absNorm p.1.asIdeal := le_trans (Nat.le_ceil B) (by exact_mod_cast hp.le)
  have hfp : (c / 2) * Ideal.absNorm p.1.asIdeal ≤ f p.1 := hlow p.1 p.2 hBp
  have hNpos : (0 : ℝ) < Ideal.absNorm p.1.asIdeal := absNorm_real_pos p.1
  have hc2pos : 0 < (c / 2) * Ideal.absNorm p.1.asIdeal := mul_pos (half_pos hc) hNpos
  have hpow : (f p.1 : ℝ) ^ (-σ) ≤ ((c / 2) * Ideal.absNorm p.1.asIdeal) ^ (-σ) :=
    Real.rpow_le_rpow_of_nonpos hc2pos hfp (by linarith)
  rw [Real.norm_of_nonneg (mul_nonneg (log_absNorm_nonneg p.1) (by positivity))]
  calc Real.log (Ideal.absNorm p.1.asIdeal) * (f p.1 : ℝ) ^ (-σ)
      ≤ Real.log (Ideal.absNorm p.1.asIdeal) * ((c / 2) * Ideal.absNorm p.1.asIdeal) ^ (-σ) := by
        gcongr
    _ = (c / 2) ^ (-σ) *
          (Real.log (Ideal.absNorm p.1.asIdeal) * (Ideal.absNorm p.1.asIdeal : ℝ) ^ (-σ)) := by
        rw [Real.mul_rpow (half_pos hc).le hNpos.le]
        ring

/-- The `S`-deleted Dedekind zeta function
`ζ_{K,S}(s) = ζ_K(s) ∏_{P ∈ S} (1 - N(P)^{-s})`. -/
@[expose] noncomputable def dedekindZetaS (K : Type*) [Field K] [NumberField K]
    (S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 K))) (s : ℂ) : ℂ :=
  NumberField.dedekindZeta K s * ∏ P ∈ S, (1 - (Ideal.absNorm P.asIdeal : ℂ) ^ (-s))

/-- Definitional unfolding of `dedekindZetaS`. -/
theorem dedekindZetaS_def (K : Type*) [Field K] [NumberField K]
    (S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 K))) (s : ℂ) :
    dedekindZetaS K S s =
      NumberField.dedekindZeta K s * ∏ P ∈ S, (1 - (Ideal.absNorm P.asIdeal : ℂ) ^ (-s)) :=
  rfl

/-- For `S = ∅`, `dedekindZetaS` reduces to `NumberField.dedekindZeta`. -/
@[simp]
theorem dedekindZetaS_empty (K : Type*) [Field K] [NumberField K] (s : ℂ) :
    dedekindZetaS K ∅ s = NumberField.dedekindZeta K s := by
  simp [dedekindZetaS]

/-- Comparison between `logDeriv (dedekindZetaS K S)` and `logDeriv (NumberField.dedekindZeta K)`
for `1 < s.re`. -/
theorem logDeriv_dedekindZetaS_eq_logDeriv_dedekindZeta_add (K : Type*) [Field K] [NumberField K]
    (S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 K))) {s : ℂ} (hs : 1 < s.re) :
    logDeriv (dedekindZetaS K S) s =
      logDeriv (NumberField.dedekindZeta K) s + ∑ P ∈ S,
        Complex.log (Ideal.absNorm P.asIdeal) / ((Ideal.absNorm P.asIdeal : ℂ) ^ s - 1) := by
  let χ := TauCeti.MultiplicativeIdealWeight.ofBadPrimes
    (S : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K))) S.finite_toSet
  have heq : dedekindZetaS K S =ᶠ[𝓝 s]
      LSeries (TauCeti.normCoeff K χ.toIdealArithmeticFunction) := by
    refine Filter.mem_of_superset ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds hs)
      fun z hz ↦ ?_
    exact (TauCeti.LSeries_ofBadPrimes S hz).symm
  rw [logDeriv_apply, heq.deriv_eq, heq.eq_of_nhds, ← logDeriv_apply]
  exact TauCeti.logDeriv_LSeries_ofBadPrimes S hs

private lemma hasSum_neg_logDeriv_dedekindZetaS_all (K : Type*) [Field K] [NumberField K]
    (S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 K))) {s : ℂ} (hs : 1 < s.re) :
    HasSum (Set.indicator {P : IsDedekindDomain.HeightOneSpectrum (𝓞 K) | P ∉ (S : Set _)}
      (fun P ↦ (Real.log (Ideal.absNorm P.asIdeal) : ℂ) /
        ((Ideal.absNorm P.asIdeal : ℂ) ^ s * (1 - (Ideal.absNorm P.asIdeal : ℂ) ^ (-s)))))
      (-logDeriv (dedekindZetaS K S) s) := by
  classical
  let χ := TauCeti.MultiplicativeIdealWeight.ofBadPrimes
    (S : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K))) S.finite_toSet
  have heq : dedekindZetaS K S =ᶠ[𝓝 s]
      LSeries (TauCeti.normCoeff K χ.toIdealArithmeticFunction) := by
    refine Filter.mem_of_superset ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds hs)
      fun z hz ↦ ?_
    exact (TauCeti.LSeries_ofBadPrimes S hz).symm
  have hld : logDeriv (dedekindZetaS K S) s =
      logDeriv (LSeries (TauCeti.normCoeff K χ.toIdealArithmeticFunction)) s := by
    rw [logDeriv_apply, heq.deriv_eq, heq.eq_of_nhds, ← logDeriv_apply]
  have hbd : ∀ I : (Ideal (𝓞 K))⁰, ‖χ.toIdealArithmeticFunction I‖ ≤ 1 := fun I ↦ by
    simp only [TauCeti.MultiplicativeIdealWeight.toIdealArithmeticFunction_apply, χ,
      TauCeti.MultiplicativeIdealWeight.ofBadPrimes_apply]
    split_ifs <;> simp
  have habs := TauCeti.idealAbscissaOfAbsConv_lt_re_of_bounded hbd hs
  have hsum := (χ.hasSum_logDeriv_eulerFactor habs).neg
  rw [← hld] at hsum
  refine hsum.congr_fun fun P ↦ ?_
  have heq_fac : (TauCeti.EulerProductData.ofMultiplicativeIdealWeight χ).eulerFactor P =ᶠ[𝓝 s]
      fun z ↦ (1 - χ P.asIdeal / (Ideal.absNorm P.asIdeal : ℂ) ^ z)⁻¹ := by
    refine Filter.mem_of_superset ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds hs)
      fun z hz ↦ ?_
    have hzsum : Summable (TauCeti.idealTerm K χ.toIdealArithmeticFunction z) :=
      TauCeti.summable_idealTerm_of_bounded_of_one_lt_re hbd hz
    exact TauCeti.MultiplicativeIdealWeight.eulerFactor_ofMultiplicativeIdealWeight χ P
      (χ.norm_div_lt_one_of_summable_idealTerm hzsum P)
  have hldP : logDeriv ((TauCeti.EulerProductData.ofMultiplicativeIdealWeight χ).eulerFactor P) s =
      logDeriv (fun z ↦ (1 - χ P.asIdeal / (Ideal.absNorm P.asIdeal : ℂ) ^ z)⁻¹) s := by
    rw [logDeriv_apply, heq_fac.deriv_eq, heq_fac.eq_of_nhds, ← logDeriv_apply]
  rw [hldP]
  by_cases hPS : P ∈ S
  · have hnot : P ∉ {Q : IsDedekindDomain.HeightOneSpectrum (𝓞 K) | Q ∉ (S : Set _)} := by
      simp [hPS]
    rw [Set.indicator_of_notMem hnot]
    have hconst : (fun z : ℂ ↦ (1 - χ P.asIdeal / (Ideal.absNorm P.asIdeal : ℂ) ^ z)⁻¹) =
        fun _ ↦ (1 : ℂ) := by
      funext z
      have hnot' : ¬ Ideal.IsPrimeTo P.asIdeal (S : Set _) := by
        rw [Ideal.isPrimeTo_asIdeal_iff]
        exact not_not_intro hPS
      simp [χ, hnot']
    rw [hconst]
    simp
  · have hmem : P ∈ {Q : IsDedekindDomain.HeightOneSpectrum (𝓞 K) | Q ∉ (S : Set _)} := by
      simp [hPS]
    rw [Set.indicator_of_mem hmem]
    have hfun : (fun z : ℂ ↦ (1 - χ P.asIdeal / (Ideal.absNorm P.asIdeal : ℂ) ^ z)⁻¹) =
        fun z ↦ (1 - (Ideal.absNorm P.asIdeal : ℂ) ^ (-z))⁻¹ := by
      funext z
      have hpr : Ideal.IsPrimeTo P.asIdeal (S : Set _) :=
        Ideal.isPrimeTo_asIdeal_iff.mpr hPS
      simp [χ, hpr, Complex.cpow_neg, one_div]
    rw [hfun]
    have hdiff : DifferentiableAt ℂ (fun z : ℂ ↦ 1 - (Ideal.absNorm P.asIdeal : ℂ) ^ (-z)) s :=
      ((differentiableAt_id.neg.const_cpow (Or.inl P.natCast_absNorm_ne_zero)).const_sub 1)
    have hne : 1 - (Ideal.absNorm P.asIdeal : ℂ) ^ (-s) ≠ 0 :=
      one_sub_absNorm_cpow_neg_ne_zero P (zero_lt_one.trans hs)
    have hinv : logDeriv (fun z ↦ (1 - (Ideal.absNorm P.asIdeal : ℂ) ^ (-z))⁻¹) s =
        -logDeriv (fun z ↦ 1 - (Ideal.absNorm P.asIdeal : ℂ) ^ (-z)) s := by
      rw [logDeriv_apply, logDeriv_apply]
      change deriv ((fun z ↦ 1 - (Ideal.absNorm P.asIdeal : ℂ) ^ (-z))⁻¹) s /
          (1 - (Ideal.absNorm P.asIdeal : ℂ) ^ (-s))⁻¹ =
        -(deriv (fun z ↦ 1 - (Ideal.absNorm P.asIdeal : ℂ) ^ (-z)) s /
          (1 - (Ideal.absNorm P.asIdeal : ℂ) ^ (-s)))
      rw [(hdiff.hasDerivAt.inv hne).deriv]
      field_simp
    rw [hinv, neg_neg, P.logDeriv_one_sub_absNorm_cpow_neg]
    have hlogC : Complex.log (Ideal.absNorm P.asIdeal : ℂ) =
        (Real.log (Ideal.absNorm P.asIdeal) : ℂ) := by
      rw [← Complex.natCast_log]
    have hden : (Ideal.absNorm P.asIdeal : ℂ) ^ s - 1 =
        (Ideal.absNorm P.asIdeal : ℂ) ^ s * (1 - (Ideal.absNorm P.asIdeal : ℂ) ^ (-s)) := by
      rw [mul_sub, mul_one, natCast_absNorm_cpow_mul_neg]
    rw [hlogC, hden]

/-- Summability of the prime-indexed logarithmic derivative series of `dedekindZetaS` on
`Re(s) > 1`. -/
theorem summable_neg_logDeriv_dedekindZetaS_term (K : Type*) [Field K] [NumberField K]
    (S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 K))) {s : ℂ} (hs : 1 < s.re) :
    Summable fun p : {p : IsDedekindDomain.HeightOneSpectrum (𝓞 K) // p ∉ (S : Set _)} ↦
      (Real.log (Ideal.absNorm p.1.asIdeal) : ℂ) /
        ((Ideal.absNorm p.1.asIdeal : ℂ) ^ s * (1 - (Ideal.absNorm p.1.asIdeal : ℂ) ^ (-s))) := by
  have h := (hasSum_neg_logDeriv_dedekindZetaS_all K S hs).summable.subtype
    (fun P ↦ P ∉ (S : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K))))
  refine h.congr fun p ↦ ?_
  dsimp only [Function.comp_apply]
  exact Set.indicator_of_mem
    (show p.1 ∈ {P : IsDedekindDomain.HeightOneSpectrum (𝓞 K) | P ∉ (S : Set _)} from
      Set.mem_ofPred_eq.mpr p.2) _

/-- For `1 < s.re`, `-logDeriv (dedekindZetaS K S) s` equals the prime series over `p ∉ S`. -/
theorem neg_logDeriv_dedekindZetaS_eq_tsum (K : Type*) [Field K] [NumberField K]
    (S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 K))) {s : ℂ} (hs : 1 < s.re) :
    -logDeriv (dedekindZetaS K S) s =
      ∑' p : {p : IsDedekindDomain.HeightOneSpectrum (𝓞 K) // p ∉ (S : Set _)},
        (Real.log (Ideal.absNorm p.1.asIdeal) : ℂ) /
          ((Ideal.absNorm p.1.asIdeal : ℂ) ^ s * (1 - (Ideal.absNorm p.1.asIdeal : ℂ) ^ (-s))) := by
  have hsum := hasSum_neg_logDeriv_dedekindZetaS_all K S hs
  rw [← hsum.tsum_eq]
  symm
  exact tsum_subtype ({P : IsDedekindDomain.HeightOneSpectrum (𝓞 K) | P ∉ (S : Set _)})
    (fun P ↦ (Real.log (Ideal.absNorm P.asIdeal) : ℂ) /
      ((Ideal.absNorm P.asIdeal : ℂ) ^ s * (1 - (Ideal.absNorm P.asIdeal : ℂ) ^ (-s))))

/-- The local comparison remainder
`R_p(s) = 1 / (f(p)^s (1 - N(p)^{-s})) - c^{-s} / (N(p)^s (1 - N(p)^{-s}))`. -/
@[expose] noncomputable def localRemainder (K : Type*) [Field K] [NumberField K]
    (c : ℝ) (f : IsDedekindDomain.HeightOneSpectrum (𝓞 K) → ℕ)
    (p : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) (s : ℂ) : ℂ :=
  1 / ((f p : ℂ) ^ s * (1 - (Ideal.absNorm p.asIdeal : ℂ) ^ (-s))) -
    (c : ℂ) ^ (-s) /
      ((Ideal.absNorm p.asIdeal : ℂ) ^ s * (1 - (Ideal.absNorm p.asIdeal : ℂ) ^ (-s)))

/-- Definitional unfolding of `localRemainder`. -/
theorem localRemainder_def (K : Type*) [Field K] [NumberField K]
    (c : ℝ) (f : IsDedekindDomain.HeightOneSpectrum (𝓞 K) → ℕ)
    (p : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) (s : ℂ) :
    localRemainder K c f p s =
      1 / ((f p : ℂ) ^ s * (1 - (Ideal.absNorm p.asIdeal : ℂ) ^ (-s))) -
        (c : ℂ) ^ (-s) /
          ((Ideal.absNorm p.asIdeal : ℂ) ^ s * (1 - (Ideal.absNorm p.asIdeal : ℂ) ^ (-s))) :=
  rfl

/-- On a closed bounded region `{s | σ₀ ≤ s.re ∧ ‖s‖ ≤ M}` with `max (1 - δ) 0 < σ₀`,
`localRemainder` satisfies `‖R_p(s)‖ ≤ C * N(p)^{-(σ₀ + δ)}` uniformly for `p ∉ S`. -/
theorem lem_localcomparison_box (K : Type*) [Field K] [NumberField K]
    (S : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K)))
    (f : IsDedekindDomain.HeightOneSpectrum (𝓞 K) → ℕ) {c δ σ₀ : ℝ}
    (hf_pos : ∀ p, p ∉ S → 1 ≤ f p) (hf_lin : HasLinearPrimeGrowth K S f c δ)
    (hσ₀ : max (1 - δ) 0 < σ₀) (M : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℂ, σ₀ ≤ s.re → ‖s‖ ≤ M →
      ∀ p : IsDedekindDomain.HeightOneSpectrum (𝓞 K), p ∉ S →
        ‖localRemainder K c f p s‖ ≤ C * (Ideal.absNorm p.asIdeal : ℝ) ^ (-(σ₀ + δ)) := by
  obtain ⟨hc, hδ, C₀, hC₀, hbd⟩ := hf_lin
  have hσ₀_pos : 0 < σ₀ := lt_of_le_of_lt (le_max_right _ _) hσ₀
  have hσ₀_δ : 0 < σ₀ + δ := add_pos hσ₀_pos hδ
  let M' : ℝ := max M 1
  have hM' : 1 ≤ M' := le_max_right _ _
  have hM'_ge : M ≤ M' := le_max_left _ _
  let η : ℝ := min (1 / 2) (2 / (3 * M'))
  have hη : 0 < η := lt_min (by norm_num) (by positivity)
  have htend : Filter.Tendsto (fun x : ℝ ↦ (C₀ / c) * x ^ (-δ)) Filter.atTop (𝓝 0) := by
    simpa using (tendsto_rpow_neg_atTop hδ).const_mul (C₀ / c)
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp (htend.eventually (Iic_mem_nhds hη))
  let N₀ : ℝ := max N₁ 2
  have hden_pos : 0 < 1 - (2 : ℝ) ^ (-σ₀) := by
    have := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.mpr hσ₀_pos)
    linarith
  let K_c : ℝ := max (c ^ (-M')) (c ^ (-σ₀))
  have hK_c : 0 < K_c := lt_max_of_lt_left (Real.rpow_pos_of_pos hc _)
  let C₁ : ℝ := (1 + K_c / (2 : ℝ) ^ σ₀) / (1 - (2 : ℝ) ^ (-σ₀)) * N₀ ^ (σ₀ + δ)
  let C₂ : ℝ := (K_c * (3 * M' * C₀ / c)) / (1 - (2 : ℝ) ^ (-σ₀))
  refine ⟨max C₁ C₂, le_max_of_le_right (by positivity), fun s hsσ hsM p hpS ↦ ?_⟩
  have hN2 : (2 : ℝ) ≤ Ideal.absNorm p.asIdeal := TauCeti.two_le_absNorm_asIdeal_real p
  have hNpos : (0 : ℝ) < Ideal.absNorm p.asIdeal := by linarith
  have hsre_le : s.re ≤ M' := le_trans (Complex.re_le_norm s) (le_trans hsM hM'_ge)
  have hc_bound : ‖(c : ℂ) ^ (-s)‖ ≤ K_c := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hc, Complex.neg_re]
    rcases le_total c 1 with hc1 | hc1
    · exact le_trans (Real.rpow_le_rpow_of_exponent_ge hc hc1 (by linarith)) (le_max_left _ _)
    · exact le_trans (Real.rpow_le_rpow_of_exponent_le hc1 (by linarith)) (le_max_right _ _)
  have h1sub_lower : 1 - (2 : ℝ) ^ (-σ₀) ≤ ‖1 - (Ideal.absNorm p.asIdeal : ℂ) ^ (-s)‖ := by
    have hnorm : ‖(Ideal.absNorm p.asIdeal : ℂ) ^ (-s)‖ ≤ (2 : ℝ) ^ (-σ₀) := by
      rw [Complex.norm_natCast_cpow_of_pos (Nat.lt_of_lt_of_le (by decide)
        (two_le_absNorm_prime p)), Complex.neg_re]
      calc (Ideal.absNorm p.asIdeal : ℝ) ^ (-s.re)
          ≤ (Ideal.absNorm p.asIdeal : ℝ) ^ (-σ₀) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
        _ ≤ (2 : ℝ) ^ (-σ₀) := Real.rpow_le_rpow_of_nonpos two_pos hN2 (by linarith)
    have htri := norm_sub_norm_le (1 : ℂ) ((Ideal.absNorm p.asIdeal : ℂ) ^ (-s))
    rw [norm_one] at htri
    linarith
  have h1sub_ne : 1 - (Ideal.absNorm p.asIdeal : ℂ) ^ (-s) ≠ 0 :=
    one_sub_absNorm_cpow_neg_ne_zero p (lt_of_lt_of_le hσ₀_pos hsσ)
  have h1sub_inv : ‖(1 - (Ideal.absNorm p.asIdeal : ℂ) ^ (-s))⁻¹‖ ≤ (1 - (2 : ℝ) ^ (-σ₀))⁻¹ := by
    rw [norm_inv]
    exact inv_anti₀ hden_pos h1sub_lower
  by_cases hNle : (Ideal.absNorm p.asIdeal : ℝ) ≤ N₀
  · have hfp_ge : (1 : ℝ) ≤ f p := by exact_mod_cast hf_pos p hpS
    have hfp_inv : ‖1 / ((f p : ℂ) ^ s * (1 - (Ideal.absNorm p.asIdeal : ℂ) ^ (-s)))‖ ≤
        (1 - (2 : ℝ) ^ (-σ₀))⁻¹ := by
      rw [one_div, mul_inv, norm_mul, norm_inv,
        Complex.norm_natCast_cpow_of_pos (hf_pos p hpS)]
      have hf_ge1 : (1 : ℝ) ≤ (f p : ℝ) ^ s.re :=
        Real.one_le_rpow hfp_ge (lt_of_lt_of_le hσ₀_pos hsσ).le
      have hf_inv1 : ((f p : ℝ) ^ s.re)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hf_ge1
      calc ((f p : ℝ) ^ s.re)⁻¹ * ‖(1 - (Ideal.absNorm p.asIdeal : ℂ) ^ (-s))⁻¹‖
          ≤ 1 * (1 - (2 : ℝ) ^ (-σ₀))⁻¹ := mul_le_mul hf_inv1 h1sub_inv (by positivity) zero_le_one
        _ = (1 - (2 : ℝ) ^ (-σ₀))⁻¹ := one_mul _
    have hNp_inv : ‖(c : ℂ) ^ (-s) /
        ((Ideal.absNorm p.asIdeal : ℂ) ^ s * (1 - (Ideal.absNorm p.asIdeal : ℂ) ^ (-s)))‖ ≤
        (K_c / (2 : ℝ) ^ σ₀) * (1 - (2 : ℝ) ^ (-σ₀))⁻¹ := by
      rw [div_eq_mul_inv, mul_inv, norm_mul, norm_mul, norm_inv,
        Complex.norm_natCast_cpow_of_pos (Nat.lt_of_lt_of_le (by decide)
          (two_le_absNorm_prime p))]
      have hNpow : (2 : ℝ) ^ σ₀ ≤ (Ideal.absNorm p.asIdeal : ℝ) ^ s.re := by
        calc (2 : ℝ) ^ σ₀ ≤ (2 : ℝ) ^ s.re :=
              Real.rpow_le_rpow_of_exponent_le one_le_two hsσ
          _ ≤ (Ideal.absNorm p.asIdeal : ℝ) ^ s.re :=
              Real.rpow_le_rpow (by positivity) hN2 (lt_of_lt_of_le hσ₀_pos hsσ).le
      have hNpow_inv : ((Ideal.absNorm p.asIdeal : ℝ) ^ s.re)⁻¹ ≤ ((2 : ℝ) ^ σ₀)⁻¹ :=
        inv_anti₀ (Real.rpow_pos_of_pos two_pos _) hNpow
      calc ‖(c : ℂ) ^ (-s)‖ * (((Ideal.absNorm p.asIdeal : ℝ) ^ s.re)⁻¹ *
            ‖(1 - (Ideal.absNorm p.asIdeal : ℂ) ^ (-s))⁻¹‖)
          ≤ K_c * (((2 : ℝ) ^ σ₀)⁻¹ * (1 - (2 : ℝ) ^ (-σ₀))⁻¹) := by
            gcongr
        _ = (K_c / (2 : ℝ) ^ σ₀) * (1 - (2 : ℝ) ^ (-σ₀))⁻¹ := by
            rw [div_eq_mul_inv]; ring
    have hrem : ‖localRemainder K c f p s‖ ≤
        (1 + K_c / (2 : ℝ) ^ σ₀) / (1 - (2 : ℝ) ^ (-σ₀)) := by
      rw [localRemainder_def]
      calc ‖1 / ((f p : ℂ) ^ s * (1 - (Ideal.absNorm p.asIdeal : ℂ) ^ (-s))) -
              (c : ℂ) ^ (-s) /
                ((Ideal.absNorm p.asIdeal : ℂ) ^ s * (1 - (Ideal.absNorm p.asIdeal : ℂ) ^ (-s)))‖
          ≤ ‖1 / ((f p : ℂ) ^ s * (1 - (Ideal.absNorm p.asIdeal : ℂ) ^ (-s)))‖ +
            ‖(c : ℂ) ^ (-s) /
              ((Ideal.absNorm p.asIdeal : ℂ) ^ s * (1 - (Ideal.absNorm p.asIdeal : ℂ) ^ (-s)))‖ :=
            norm_sub_le _ _
        _ ≤ (1 - (2 : ℝ) ^ (-σ₀))⁻¹ + (K_c / (2 : ℝ) ^ σ₀) * (1 - (2 : ℝ) ^ (-σ₀))⁻¹ :=
            add_le_add hfp_inv hNp_inv
        _ = (1 + K_c / (2 : ℝ) ^ σ₀) / (1 - (2 : ℝ) ^ (-σ₀)) := by
            rw [div_eq_mul_inv]; ring
    have hpow_le : (Ideal.absNorm p.asIdeal : ℝ) ^ (σ₀ + δ) ≤ N₀ ^ (σ₀ + δ) :=
      Real.rpow_le_rpow hNpos.le hNle hσ₀_δ.le
    have hmul_1 : 1 ≤ N₀ ^ (σ₀ + δ) * (Ideal.absNorm p.asIdeal : ℝ) ^ (-(σ₀ + δ)) := by
      calc (1 : ℝ) = (Ideal.absNorm p.asIdeal : ℝ) ^ (σ₀ + δ) *
              (Ideal.absNorm p.asIdeal : ℝ) ^ (-(σ₀ + δ)) := by
            rw [← Real.rpow_add hNpos, add_neg_cancel, Real.rpow_zero]
        _ ≤ N₀ ^ (σ₀ + δ) * (Ideal.absNorm p.asIdeal : ℝ) ^ (-(σ₀ + δ)) := by
            gcongr
    calc ‖localRemainder K c f p s‖
        ≤ ((1 + K_c / (2 : ℝ) ^ σ₀) / (1 - (2 : ℝ) ^ (-σ₀))) * 1 := by
          simpa using hrem
      _ ≤ ((1 + K_c / (2 : ℝ) ^ σ₀) / (1 - (2 : ℝ) ^ (-σ₀))) *
            (N₀ ^ (σ₀ + δ) * (Ideal.absNorm p.asIdeal : ℝ) ^ (-(σ₀ + δ))) := by
          gcongr
      _ = C₁ * (Ideal.absNorm p.asIdeal : ℝ) ^ (-(σ₀ + δ)) := by
          dsimp [C₁]; ring
      _ ≤ max C₁ C₂ * (Ideal.absNorm p.asIdeal : ℝ) ^ (-(σ₀ + δ)) := by
          gcongr
          exact le_max_left _ _
  · rw [not_le] at hNle
    have hN₁_le : N₁ ≤ Ideal.absNorm p.asIdeal := le_trans (le_max_left _ _) hNle.le
    let ε : ℝ := (f p : ℝ) / (c * Ideal.absNorm p.asIdeal) - 1
    have hε_abs : |ε| ≤ (C₀ / c) * (Ideal.absNorm p.asIdeal : ℝ) ^ (-δ) := by
      have hε_eq :
          ε = ((f p : ℝ) - c * Ideal.absNorm p.asIdeal) / (c * Ideal.absNorm p.asIdeal) := by
        dsimp [ε]
        field_simp
      rw [hε_eq, abs_div, abs_of_pos (mul_pos hc hNpos)]
      calc |(f p : ℝ) - c * Ideal.absNorm p.asIdeal| / (c * Ideal.absNorm p.asIdeal)
          ≤ (C₀ * (Ideal.absNorm p.asIdeal : ℝ) ^ (1 - δ)) / (c * Ideal.absNorm p.asIdeal) := by
            gcongr
            exact hbd p hpS
        _ = (C₀ / c) * ((Ideal.absNorm p.asIdeal : ℝ) ^ (1 - δ) / Ideal.absNorm p.asIdeal) := by
            ring
        _ = (C₀ / c) * (Ideal.absNorm p.asIdeal : ℝ) ^ (-δ) := by
            congr 1
            rw [sub_eq_add_neg, Real.rpow_add hNpos, Real.rpow_one,
              mul_div_cancel_left₀ _ hNpos.ne']
    have hε_η : |ε| ≤ η := hε_abs.trans (Set.mem_Iic.mp (hN₁ _ hN₁_le))
    have hε_half : |ε| ≤ 1 / 2 := hε_η.trans (min_le_left _ _)
    have hε_M : |ε| ≤ 2 / (3 * M') := hε_η.trans (min_le_right _ _)
    have h1ε_pos : 0 < 1 + ε := by linarith [(abs_le.mp hε_half).1]
    have hfp_eq : (f p : ℝ) = c * Ideal.absNorm p.asIdeal * (1 + ε) := by
      dsimp [ε]
      field_simp
      ring
    have hfp_cpow : ((f p : ℂ) ^ s)⁻¹ =
        (c : ℂ) ^ (-s) * (Ideal.absNorm p.asIdeal : ℂ) ^ (-s) * ((1 + ε : ℝ) : ℂ) ^ (-s) := by
      have hcast : (f p : ℂ) = (((c * Ideal.absNorm p.asIdeal : ℝ) * (1 + ε) : ℝ) : ℂ) := by
        rw [← hfp_eq]
        simp
      have hcN_nonneg : 0 ≤ c * Ideal.absNorm p.asIdeal := mul_nonneg hc.le hNpos.le
      rw [← Complex.cpow_neg, hcast, Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg hcN_nonneg
        h1ε_pos.le (-s), Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg hc.le hNpos.le (-s)]
      simp only [Complex.ofReal_natCast]
    have hrem_eq : localRemainder K c f p s =
        (c : ℂ) ^ (-s) * (Ideal.absNorm p.asIdeal : ℂ) ^ (-s) *
          (((1 + ε : ℝ) : ℂ) ^ (-s) - 1) * (1 - (Ideal.absNorm p.asIdeal : ℂ) ^ (-s))⁻¹ := by
      rw [localRemainder_def, one_div, mul_inv, hfp_cpow, div_eq_mul_inv, mul_inv,
        ← Complex.cpow_neg]
      ring
    have hlog_bound : ‖Complex.log (1 + (ε : ℂ))‖ ≤ (3 / 2) * |ε| := by
      have hεC : ‖(ε : ℂ)‖ ≤ 1 / 2 := by simpa [Complex.norm_real] using hε_half
      simpa [Complex.norm_real] using Complex.norm_log_one_add_half_le_self hεC
    have hexp_arg : ‖-s * Complex.log (1 + (ε : ℂ))‖ ≤ 1 := by
      rw [norm_mul, norm_neg]
      calc ‖s‖ * ‖Complex.log (1 + (ε : ℂ))‖
          ≤ M' * ((3 / 2) * |ε|) := by
            gcongr
            exact le_trans hsM hM'_ge
        _ ≤ M' * ((3 / 2) * (2 / (3 * M'))) := by gcongr
        _ = 1 := by field_simp
    have h1ε_cpow : ((1 + ε : ℝ) : ℂ) ^ (-s) = Complex.exp (-s * Complex.log (1 + (ε : ℂ))) := by
      have hne : ((1 + ε : ℝ) : ℂ) ≠ 0 := by exact_mod_cast h1ε_pos.ne'
      rw [Complex.cpow_def_of_ne_zero hne, Complex.ofReal_add, Complex.ofReal_one, mul_comm]
    have hdiff_bound : ‖((1 + ε : ℝ) : ℂ) ^ (-s) - 1‖ ≤
        (3 * M' * C₀ / c) * (Ideal.absNorm p.asIdeal : ℝ) ^ (-δ) := by
      rw [h1ε_cpow]
      calc ‖Complex.exp (-s * Complex.log (1 + (ε : ℂ))) - 1‖
          ≤ 2 * ‖-s * Complex.log (1 + (ε : ℂ))‖ := Complex.norm_exp_sub_one_le hexp_arg
        _ = 2 * (‖s‖ * ‖Complex.log (1 + (ε : ℂ))‖) := by rw [norm_mul, norm_neg]
        _ ≤ 2 * (M' * ((3 / 2) * |ε|)) := by gcongr; exact le_trans hsM hM'_ge
        _ = (3 * M') * |ε| := by ring
        _ ≤ (3 * M') * ((C₀ / c) * (Ideal.absNorm p.asIdeal : ℝ) ^ (-δ)) := by gcongr
        _ = (3 * M' * C₀ / c) * (Ideal.absNorm p.asIdeal : ℝ) ^ (-δ) := by ring
    have hNpow_bound : ‖(Ideal.absNorm p.asIdeal : ℂ) ^ (-s)‖ ≤
        (Ideal.absNorm p.asIdeal : ℝ) ^ (-σ₀) := by
      rw [Complex.norm_natCast_cpow_of_pos (Nat.lt_of_lt_of_le (by decide)
        (two_le_absNorm_prime p)), Complex.neg_re]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    rw [hrem_eq, norm_mul, norm_mul, norm_mul]
    calc ‖(c : ℂ) ^ (-s)‖ * ‖(Ideal.absNorm p.asIdeal : ℂ) ^ (-s)‖ *
          ‖((1 + ε : ℝ) : ℂ) ^ (-s) - 1‖ * ‖(1 - (Ideal.absNorm p.asIdeal : ℂ) ^ (-s))⁻¹‖
        ≤ K_c * (Ideal.absNorm p.asIdeal : ℝ) ^ (-σ₀) *
            ((3 * M' * C₀ / c) * (Ideal.absNorm p.asIdeal : ℝ) ^ (-δ)) *
            (1 - (2 : ℝ) ^ (-σ₀))⁻¹ := by
          gcongr
      _ = C₂ * ((Ideal.absNorm p.asIdeal : ℝ) ^ (-σ₀) *
            (Ideal.absNorm p.asIdeal : ℝ) ^ (-δ)) := by
          dsimp [C₂]
          rw [div_eq_mul_inv]
          ring
      _ = C₂ * (Ideal.absNorm p.asIdeal : ℝ) ^ (-(σ₀ + δ)) := by
          rw [← Real.rpow_add hNpos, show -σ₀ + -δ = -(σ₀ + δ) by ring]
      _ ≤ max C₁ C₂ * (Ideal.absNorm p.asIdeal : ℝ) ^ (-(σ₀ + δ)) := by
          gcongr
          exact le_max_right _ _

/-- **Local comparison estimate** (supporting Proposition 4.1 `prop:J`): on the sharp half-plane
`{s : ℂ | max (1 - δ) 0 < σ₀}`, for any compact subset `K_c ⊆ {s : ℂ | σ₀ ≤ s.re}`,
`localRemainder` satisfies `‖R_p(s)‖ ≤ C * N(p)^{-(σ₀ + δ)}` uniformly for `s ∈ K_c` and
`p ∉ S`. -/
theorem lem_localcomparison (K : Type*) [Field K] [NumberField K]
    (S : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K)))
    (f : IsDedekindDomain.HeightOneSpectrum (𝓞 K) → ℕ) {c δ σ₀ : ℝ}
    (hf_pos : ∀ p, p ∉ S → 1 ≤ f p) (hf_lin : HasLinearPrimeGrowth K S f c δ)
    (hσ₀ : max (1 - δ) 0 < σ₀) {K_c : Set ℂ} (hKc : IsCompact K_c)
    (hKc_sub : K_c ⊆ {s : ℂ | σ₀ ≤ s.re}) :
    ∃ C : ℝ, ∀ s ∈ K_c, ∀ p : IsDedekindDomain.HeightOneSpectrum (𝓞 K), p ∉ S →
      ‖localRemainder K c f p s‖ ≤ C * (Ideal.absNorm p.asIdeal : ℝ) ^ (-(σ₀ + δ)) := by
  obtain ⟨M, hM⟩ := hKc.isBounded.exists_norm_le
  obtain ⟨C, _, hC⟩ := lem_localcomparison_box K S f hf_pos hf_lin hσ₀ M
  exact ⟨C, fun s hs p hpS ↦ hC s (hKc_sub hs) (hM s hs) p hpS⟩

/-- The analytic correction series
`J_{K,f,S}(s) = ∑_{p ∉ S} log N(p) * localRemainder K c f p s`. -/
@[expose] noncomputable def seriesJ (K : Type*) [Field K] [NumberField K]
    (S : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K)))
    (f : IsDedekindDomain.HeightOneSpectrum (𝓞 K) → ℕ) (c : ℝ) (s : ℂ) : ℂ :=
  ∑' p : {p : IsDedekindDomain.HeightOneSpectrum (𝓞 K) // p ∉ S},
    (Real.log (Ideal.absNorm p.1.asIdeal) : ℂ) * localRemainder K c f p.1 s

/-- Definitional unfolding of `seriesJ`. -/
theorem seriesJ_def (K : Type*) [Field K] [NumberField K]
    (S : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K)))
    (f : IsDedekindDomain.HeightOneSpectrum (𝓞 K) → ℕ) (c : ℝ) (s : ℂ) :
    seriesJ K S f c s =
      ∑' p : {p : IsDedekindDomain.HeightOneSpectrum (𝓞 K) // p ∉ S},
        (Real.log (Ideal.absNorm p.1.asIdeal) : ℂ) * localRemainder K c f p.1 s :=
  rfl

/-- Holomorphy of `seriesJ` on the sharp half-plane `{s : ℂ | max (1 - δ) 0 < s.re}` for an
arbitrary prime set `S`. -/
theorem differentiableOn_seriesJ (K : Type*) [Field K] [NumberField K]
    (S : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K)))
    (f : IsDedekindDomain.HeightOneSpectrum (𝓞 K) → ℕ) {c δ : ℝ}
    (hf_pos : ∀ p, p ∉ S → 1 ≤ f p) (hf_lin : HasLinearPrimeGrowth K S f c δ) :
    DifferentiableOn ℂ (seriesJ K S f c) {s : ℂ | max (1 - δ) 0 < s.re} := by
  intro z hz
  rw [Set.mem_ofPred_eq] at hz
  let σ₀ : ℝ := (max (1 - δ) 0 + z.re) / 2
  have hσ₀ : max (1 - δ) 0 < σ₀ := by dsimp [σ₀]; linarith
  have hσ₀z : σ₀ < z.re := by dsimp [σ₀]; linarith
  let r : ℝ := (z.re - σ₀) / 2
  have hr : 0 < r := by dsimp [r]; linarith
  let B : Set ℂ := Metric.ball z r
  have hB_open : IsOpen B := Metric.isOpen_ball
  have hzB : z ∈ B := Metric.mem_ball_self hr
  have hB_re : ∀ w ∈ B, σ₀ ≤ w.re := by
    intro w hw
    have h1 : |w.re - z.re| ≤ ‖w - z‖ := by
      simpa [Complex.sub_re] using Complex.abs_re_le_norm (w - z)
    have h2 : ‖w - z‖ < r := by
      dsimp only [B] at hw
      rwa [Metric.mem_ball, dist_eq_norm] at hw
    have h3 : z.re - r ≤ w.re := by linarith [(abs_le.mp (le_trans h1 h2.le)).1]
    dsimp [r] at h3
    linarith
  have hB_norm : ∀ w ∈ B, ‖w‖ ≤ ‖z‖ + r := by
    intro w hw
    have h2 : ‖w - z‖ < r := by
      dsimp only [B] at hw
      rwa [Metric.mem_ball, dist_eq_norm] at hw
    calc ‖w‖ = ‖(w - z) + z‖ := by ring_nf
      _ ≤ ‖w - z‖ + ‖z‖ := norm_add_le _ _
      _ ≤ r + ‖z‖ := by linarith
      _ = ‖z‖ + r := add_comm _ _
  obtain ⟨C, hC, hbox⟩ := lem_localcomparison_box K S f hf_pos hf_lin hσ₀ (‖z‖ + r)
  have hσ_sum : 1 < σ₀ + δ := by
    have := lt_of_le_of_lt (le_max_left (1 - δ) 0) hσ₀
    linarith
  let u : {p : IsDedekindDomain.HeightOneSpectrum (𝓞 K) // p ∉ S} → ℝ := fun p ↦
    C * Real.log (Ideal.absNorm p.1.asIdeal) * (Ideal.absNorm p.1.asIdeal : ℝ) ^ (-(σ₀ + δ))
  have hu : Summable u := by
    have h1 := (summable_log_mul_absNorm_rpow_neg S hσ_sum).mul_left C
    refine h1.congr fun p ↦ ?_
    dsimp [u]
    ring
  have hterm_diff : ∀ p : {p : IsDedekindDomain.HeightOneSpectrum (𝓞 K) // p ∉ S},
      DifferentiableOn ℂ (fun w ↦ (Real.log (Ideal.absNorm p.1.asIdeal) : ℂ) *
        localRemainder K c f p.1 w) B := by
    intro p w hw
    have hw_pos : 0 < w.re := lt_of_lt_of_le
      (lt_of_le_of_lt (le_max_right _ _) hσ₀) (hB_re w hw)
    have hfc : (f p.1 : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := hf_pos p.1 p.2; omega)
    have hNc : (Ideal.absNorm p.1.asIdeal : ℂ) ≠ 0 := p.1.natCast_absNorm_ne_zero
    have hcc : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hf_lin.1.ne'
    have hsub_ne : 1 - (Ideal.absNorm p.1.asIdeal : ℂ) ^ (-w) ≠ 0 :=
      one_sub_absNorm_cpow_neg_ne_zero p.1 hw_pos
    have hpow_f : DifferentiableAt ℂ (fun s ↦ (f p.1 : ℂ) ^ s) w :=
      differentiableAt_id.const_cpow (Or.inl hfc)
    have hpow_N : DifferentiableAt ℂ (fun s ↦ (Ideal.absNorm p.1.asIdeal : ℂ) ^ s) w :=
      differentiableAt_id.const_cpow (Or.inl hNc)
    have hpow_Nneg : DifferentiableAt ℂ (fun s ↦ (Ideal.absNorm p.1.asIdeal : ℂ) ^ (-s)) w :=
      differentiableAt_id.neg.const_cpow (Or.inl hNc)
    have hpow_cneg : DifferentiableAt ℂ (fun s ↦ (c : ℂ) ^ (-s)) w :=
      differentiableAt_id.neg.const_cpow (Or.inl hcc)
    have h1sub_diff : DifferentiableAt ℂ
        (fun s ↦ 1 - (Ideal.absNorm p.1.asIdeal : ℂ) ^ (-s)) w :=
      hpow_Nneg.const_sub 1
    have hf_ne : (f p.1 : ℂ) ^ w ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl hfc)
    have hN_ne : (Ideal.absNorm p.1.asIdeal : ℂ) ^ w ≠ 0 :=
      Complex.cpow_ne_zero_iff.mpr (Or.inl hNc)
    have hterm1 : DifferentiableAt ℂ
        (fun s ↦ 1 / ((f p.1 : ℂ) ^ s * (1 - (Ideal.absNorm p.1.asIdeal : ℂ) ^ (-s)))) w :=
      (differentiableAt_const _).div (hpow_f.mul h1sub_diff) (mul_ne_zero hf_ne hsub_ne)
    have hterm2 : DifferentiableAt ℂ
        (fun s ↦ (c : ℂ) ^ (-s) /
          ((Ideal.absNorm p.1.asIdeal : ℂ) ^ s * (1 - (Ideal.absNorm p.1.asIdeal : ℂ) ^ (-s))))
        w :=
      hpow_cneg.div (hpow_N.mul h1sub_diff) (mul_ne_zero hN_ne hsub_ne)
    exact ((differentiableAt_const _).mul (hterm1.sub hterm2)).differentiableWithinAt
  have hbound : ∀ (p : {p : IsDedekindDomain.HeightOneSpectrum (𝓞 K) // p ∉ S}) (w : ℂ),
      w ∈ B → ‖(Real.log (Ideal.absNorm p.1.asIdeal) : ℂ) * localRemainder K c f p.1 w‖ ≤
        u p := by
    intro p w hw
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (log_absNorm_nonneg p.1)]
    have hle := hbox w (hB_re w hw) (hB_norm w hw) p.1 p.2
    calc Real.log (Ideal.absNorm p.1.asIdeal) * ‖localRemainder K c f p.1 w‖
        ≤ Real.log (Ideal.absNorm p.1.asIdeal) *
            (C * (Ideal.absNorm p.1.asIdeal : ℝ) ^ (-(σ₀ + δ))) := by
          gcongr
      _ = u p := by dsimp [u]; ring
  have hB_diff : DifferentiableOn ℂ (seriesJ K S f c) B :=
    (Complex.differentiableOn_tsum_of_summable_norm hu hterm_diff hB_open hbound).congr
      fun w _ ↦ seriesJ_def K S f c w
  exact (hB_diff.differentiableAt (hB_open.mem_nhds hzB)).differentiableWithinAt

/-- **Holomorphy and identity for `J_{K,f,S}`**: `seriesJ K S f c` is holomorphic on the sharp
half-plane `{s : ℂ | max (1 - δ) 0 < s.re}`, and for `1 < s.re` it equals
`dirichletSeriesH K S f s - (c : ℂ) ^ (-s) * (-logDeriv (dedekindZetaS K S) s)`. -/
theorem prop_Jholomorphic (K : Type*) [Field K] [NumberField K]
    (S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 K)))
    (f : IsDedekindDomain.HeightOneSpectrum (𝓞 K) → ℕ) {c δ : ℝ}
    (hf_pos : ∀ p, p ∉ (S : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K))) → 1 ≤ f p)
    (hf_lin : HasLinearPrimeGrowth K S f c δ) :
    DifferentiableOn ℂ (seriesJ K S f c) {s : ℂ | max (1 - δ) 0 < s.re} ∧
      ∀ s : ℂ, 1 < s.re →
        seriesJ K S f c s =
          dirichletSeriesH K S f s - (c : ℂ) ^ (-s) * (-logDeriv (dedekindZetaS K S) s) := by
  refine ⟨differentiableOn_seriesJ K (S : Set _) f hf_pos hf_lin, fun s hs ↦ ?_⟩
  have hsub : HasFiniteSublevel K (S : Set _) f := hf_lin.hasFiniteSublevel
  have hsum_f : Summable fun p : {p : IsDedekindDomain.HeightOneSpectrum (𝓞 K) //
        p ∉ (S : Set _)} ↦
      Real.log (Ideal.absNorm p.1.asIdeal) * (f p.1 : ℝ) ^ (-s.re) :=
    hf_lin.summable_log_mul_rpow_neg hs
  have hH_sum := (prop_dirichlet K (S : Set _) f hf_pos hsub hs hsum_f).2.1
  have hZ_sum := (summable_neg_logDeriv_dedekindZetaS_term K S hs).mul_left ((c : ℂ) ^ (-s))
  rw [seriesJ_def, dirichletSeriesH_def, neg_logDeriv_dedekindZetaS_eq_tsum K S hs,
    ← tsum_mul_left, ← hH_sum.tsum_sub hZ_sum]
  refine tsum_congr fun p ↦ ?_
  rw [localRemainder_def]
  ring

/-- **Dirichlet series decomposition**: for `1 < s.re`,
`D_{K,f,S}(s) = ζ(s) * (c^{-s} * (-ζ'_{K,S}(s) / ζ_{K,S}(s)) + J_{K,f,S}(s))`. -/
theorem cor_decomposition (K : Type*) [Field K] [NumberField K]
    (S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 K)))
    (f : IsDedekindDomain.HeightOneSpectrum (𝓞 K) → ℕ) {c δ : ℝ}
    (hf_pos : ∀ p, p ∉ (S : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K))) → 1 ≤ f p)
    (hf_sub : HasFiniteSublevel K (S : Set _) f)
    (hf_lin : HasLinearPrimeGrowth K S f c δ)
    {s : ℂ} (hs : 1 < s.re) :
    dirichletSeriesD K (S : Set _) f hf_pos hf_sub s =
      riemannZeta s *
        ((c : ℂ) ^ (-s) * (-logDeriv (dedekindZetaS K S) s) + seriesJ K S f c s) := by
  have hsum_f : Summable fun p : {p : IsDedekindDomain.HeightOneSpectrum (𝓞 K) //
        p ∉ (S : Set _)} ↦
      Real.log (Ideal.absNorm p.1.asIdeal) * (f p.1 : ℝ) ^ (-s.re) :=
    hf_lin.summable_log_mul_rpow_neg hs
  have hD := (prop_dirichlet K (S : Set _) f hf_pos hf_sub hs hsum_f).2.2
  have hJ := (prop_Jholomorphic K S f hf_pos hf_lin).2 s hs
  rw [hD, hJ]
  ring

/-! ### Benchmark sanity checks over `ℚ` -/

/-- Over `ℚ` with `S = ∅`, `f(p) = N(p)` satisfies `HasLinearPrimeGrowth` with `c = 1` and
`δ = 1`. -/
theorem hasLinearPrimeGrowth_rat_absNorm :
    HasLinearPrimeGrowth ℚ (∅ : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ)))
      (fun p ↦ Ideal.absNorm p.asIdeal) 1 1 :=
  ⟨one_pos, one_pos, 0, le_rfl, fun p _ ↦ by simp⟩

/-- Over `ℚ` with `S = ∅`, `f(p) = N(p) - 1` satisfies `HasLinearPrimeGrowth` with `c = 1` and
`δ = 1`. -/
theorem hasLinearPrimeGrowth_rat_absNorm_sub_one :
    HasLinearPrimeGrowth ℚ (∅ : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ)))
      (fun p ↦ Ideal.absNorm p.asIdeal - 1) 1 1 := by
  refine ⟨one_pos, one_pos, 1, zero_le_one, fun p _ ↦ ?_⟩
  have h2 : 2 ≤ Ideal.absNorm p.asIdeal := two_le_absNorm_prime p
  have hcast : ((Ideal.absNorm p.asIdeal - 1 : ℕ) : ℝ) = (Ideal.absNorm p.asIdeal : ℝ) - 1 := by
    exact_mod_cast Nat.cast_sub (by omega : 1 ≤ Ideal.absNorm p.asIdeal)
  rw [hcast, one_mul, sub_self, Real.rpow_zero, mul_one]
  norm_num

/-- When `f(p) = N(p)` and `c = 1`, `localRemainder` vanishes identically. -/
@[simp]
theorem localRemainder_absNorm (K : Type*) [Field K] [NumberField K]
    (p : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) (s : ℂ) :
    localRemainder K 1 (fun q ↦ Ideal.absNorm q.asIdeal) p s = 0 := by
  simp [localRemainder]

/-- For `K = ℚ`, `S = ∅`, `f(p) = N(p)`, and `c = 1`, `seriesJ` vanishes identically. -/
theorem seriesJ_rat_absNorm (s : ℂ) :
    seriesJ ℚ (∅ : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ)))
      (fun q ↦ Ideal.absNorm q.asIdeal) 1 s = 0 := by
  simp [seriesJ]

/-- For the classical factorial weight `f(p) = N(p)` over `ℚ`, `D(s)` equals
`ζ(s) (-ζ_ℚ'(s) / ζ_ℚ(s))` for `Re(s) > 1`. -/
theorem cor_decomposition_rat_absNorm
    (hf_pos : ∀ p, p ∉ (∅ : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ))) →
      1 ≤ Ideal.absNorm p.asIdeal)
    (hf_sub : HasFiniteSublevel ℚ ∅ (fun p ↦ Ideal.absNorm p.asIdeal))
    {s : ℂ} (hs : 1 < s.re) :
    dirichletSeriesD ℚ ∅ (fun p ↦ Ideal.absNorm p.asIdeal) hf_pos hf_sub s =
      riemannZeta s * (-logDeriv (NumberField.dedekindZeta ℚ) s) := by
  have h := cor_decomposition ℚ (∅ : Finset _) (fun p ↦ Ideal.absNorm p.asIdeal)
    (by simpa using hf_pos) (by simpa using hf_sub)
    (by simpa using hasLinearPrimeGrowth_rat_absNorm) hs
  have hded : dedekindZetaS ℚ ∅ = NumberField.dedekindZeta ℚ :=
    funext (dedekindZetaS_empty ℚ)
  rw [hded] at h
  simpa [seriesJ_rat_absNorm] using h

end Papers.arxiv_2603_13720

end
