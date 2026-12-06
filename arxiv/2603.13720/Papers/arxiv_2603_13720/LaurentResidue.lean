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

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.NumberTheory.Harmonic.ZetaAsymp
public import Papers.arxiv_2603_13720.DirichletSeries
public import TauCeti.NumberTheory.LFunctions.DedekindZeta.Basic
public import TauCeti.NumberTheory.NumberField.DedekindZeta

import PaperLib.NumberTheory.ClassFieldHecke.HeckeZeroExplicit
import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaMellinKernel
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Complex.RemovableSingularity
import TauCeti.NumberTheory.ArithmeticDirichletSeries.EulerProduct.Restrict
import TauCeti.NumberTheory.ArithmeticDirichletSeries.Prime.DedekindZeta

/-!
# Laurent Expansion and Residue of the Continued Dirichlet Series at `s = 1`

This module establishes the meromorphic continuation of `ζ_{K,S}(s)` and `D_{K,f,S}(s)`, the
Laurent expansion of `-ζ'_{K,S}(s) / ζ_{K,S}(s)` near `s = 1` (Section 4 of Diaz–Normanyo,
*Dirichlet Series and Stirling-Type Asymptotics for Generalized Legendre Factorials*,
`arXiv:2603.13720v2`), the double-pole Laurent expansion and residue of `D_{K,f,S}(s) x^s / s`
at `s = 1` (yielding `C_{K,f,Σ}`), and rectangular contour residue helpers, under standard Lean
axioms.

## Main declarations

* `dedekindZetaSC`, `analyticOnNhd_dedekindZetaSC`, `dedekindZetaSC_eq_dedekindZetaS`: the
  meromorphically continued `S`-deleted Dedekind zeta function
  `ζ_{K,S}(s) = ζ_K(s) ∏_{P ∈ S} (1 - N(P)^{-s})`, analytic on `ℂ \ {1}`.
* `dirichletSeriesDCont`, `dirichletSeriesDCont_eq_dirichletSeriesD`: the meromorphic continuation
  of `D_{K,f,S}(s)` via `dedekindZetaSC` and `seriesJ`.
* `dedekindZetaSRegLogDeriv`, `lem_zKSlogder_analyticAt`, `lem_zKSlogder`: the analytic regular
  part of `-ζ'_{K,S}(s) / ζ_{K,S}(s) - (s - 1)⁻¹` near `s = 1`, and the asymptotic bound
  `-ζ'_{K,S}(s) / ζ_{K,S}(s) = (s - 1)⁻¹ + O(1)`.
* `constA_KFS`, `constC_KFS`, `constA_KFS_real`, `constC_KFS_real`,
  `prop_polestructure_analyticAt`, `prop_polestructure`: the explicit Laurent coefficients
  `A_{K,f,S}, C_{K,f,S} ∈ ℝ` and the double-pole expansion
  `D_{K,f,S}(s) = (1/c)/(s - 1)² + A_{K,f,S}/(s - 1) + O(1)` as `s → 1`.
* `residueAtOne`, `residueAtOne_real`, `cor_residue_analyticAt`, `cor_residue`: the residue
  `(1/c) x log x + C_{K,f,S} x` of `D_{K,f,S}(s) x^s / s` at `s = 1`.
* `integral_boundary_rect_inv_sub_sq`, `integral_boundary_rect_eq_of_double_pole`,
  `integral_boundary_rect_eq_of_double_and_simple_pole`,
  `integral_boundary_rect_dirichletSeriesDCont_mul_cpow_div`: rectangle boundary residue helpers for
  contour shifting around the double pole at `s = 1` (and an optional simple pole).
* `dedekindZetaSRegLogDeriv_rat_empty_one`, `constA_KFS_rat_absNorm`, `constC_KFS_rat_absNorm`,
  `residueAtOne_rat_absNorm`: sanity check on `K = ℚ`, `S = ∅`, `f(p) = N(p)`, `c = 1`,
  recovering `C_{ℚ,f,∅} = -1` and the Stirling main term `x log x - x`.

## Source correspondence

* Section 4 (`sec:zeta-comparison`, Laurent expansion of `-ζ'_{K,Σ}/ζ_{K,Σ}` at `s = 1`):
  `dedekindZetaSRegLogDeriv`, `lem_zKSlogder_analyticAt`, `lem_zKSlogder`,
  `lem_zKSlogder_of_one_lt_re`, `lem_zKSlogder_nhdsGT`.
* Section 1 (`thm:main` constant `C_{K,f,Σ}`) and analytic pole/residue machinery supporting
  `MainTheorem.lean`: `constA_KFS`, `constA_KFS_real`, `constC_KFS`, `constC_KFS_real`,
  `prop_polestructure_analyticAt`, `prop_polestructure`, `residueAtOne`, `residueAtOne_real`,
  `cor_residue_analyticAt`, `cor_residue`.
-/

public section

namespace Papers.arxiv_2603_13720

open Complex Filter MeasureTheory Set
open scoped NumberField Topology

/-! ### Continued `S`-deleted Dedekind zeta and Dirichlet series -/

/-- The meromorphically continued `S`-deleted Dedekind zeta function
`ζ_{K,S}(s) = ζ_K(s) ∏_{P ∈ S} (1 - N(P)^{-s})`, constructed from `TauCeti.LFunctions.dedekindZetaC`
and agreeing with `dedekindZetaS K S` on `Re(s) > 1`. -/
@[expose] noncomputable def dedekindZetaSC (K : Type*) [Field K] [NumberField K]
    (S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 K))) (s : ℂ) : ℂ :=
  TauCeti.LFunctions.dedekindZetaC K s *
    ∏ P ∈ S, (1 - (Ideal.absNorm P.asIdeal : ℂ) ^ (-s))

/-- Definitional unfolding of `dedekindZetaSC`. -/
theorem dedekindZetaSC_def (K : Type*) [Field K] [NumberField K]
    (S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 K))) (s : ℂ) :
    dedekindZetaSC K S s =
      TauCeti.LFunctions.dedekindZetaC K s *
        ∏ P ∈ S, (1 - (Ideal.absNorm P.asIdeal : ℂ) ^ (-s)) :=
  rfl

/-- For `S = ∅`, `dedekindZetaSC` reduces to `TauCeti.LFunctions.dedekindZetaC`. -/
@[simp]
theorem dedekindZetaSC_empty (K : Type*) [Field K] [NumberField K] (s : ℂ) :
    dedekindZetaSC K ∅ s = TauCeti.LFunctions.dedekindZetaC K s := by
  simp [dedekindZetaSC]

private lemma differentiable_prod_eulerFactors (K : Type*) [Field K] [NumberField K]
    (S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 K))) :
    Differentiable ℂ (fun s : ℂ ↦ ∏ P ∈ S, (1 - (Ideal.absNorm P.asIdeal : ℂ) ^ (-s))) := by
  refine Differentiable.fun_finsetProd fun P _ ↦ ?_
  exact (differentiable_id.neg.const_cpow (Or.inl P.natCast_absNorm_ne_zero)).const_sub 1

/-- The meromorphically continued `S`-deleted Dedekind zeta function `dedekindZetaSC K S` is
analytic on `ℂ \ {1}`. -/
theorem analyticOnNhd_dedekindZetaSC (K : Type*) [Field K] [NumberField K]
    (S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 K))) :
    AnalyticOnNhd ℂ (dedekindZetaSC K S) {(1 : ℂ)}ᶜ := by
  intro s hs
  have hζ : AnalyticAt ℂ (TauCeti.LFunctions.dedekindZetaC K) s :=
    TauCeti.LFunctions.heckeContinuation_and_zeroExplicit_corollaries.{_, 0}.1 K s hs
  have hprod : AnalyticAt ℂ
      (fun z : ℂ ↦ ∏ P ∈ S, (1 - (Ideal.absNorm P.asIdeal : ℂ) ^ (-z))) s :=
    (differentiable_prod_eulerFactors K S).analyticAt s
  exact hζ.mul hprod

/-- For `1 < s.re`, `dedekindZetaSC K S` coincides with `dedekindZetaS K S`. -/
theorem dedekindZetaSC_eq_dedekindZetaS (K : Type*) [Field K] [NumberField K]
    (S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 K))) {s : ℂ} (hs : 1 < s.re) :
    dedekindZetaSC K S s = dedekindZetaS K S s := by
  rw [dedekindZetaSC_def, dedekindZetaS_def,
    TauCeti.LFunctions.heckeContinuation_and_zeroExplicit_corollaries.{_, 0}.2.1 K hs]

/-- On `{s : ℂ | 1 ≤ s.re} \ {1}`, `dedekindZetaSC K S` does not vanish. -/
theorem dedekindZetaSC_ne_zero_of_one_le_re (K : Type*) [Field K] [NumberField K]
    (S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 K)))
    {s : ℂ} (hs : 1 ≤ s.re) (hs1 : s ≠ 1) :
    dedekindZetaSC K S s ≠ 0 := by
  have hζ_ne : TauCeti.LFunctions.dedekindZetaC K s ≠ 0 := by
    rcases hs.lt_or_eq with hlt | heq
    · rw [TauCeti.LFunctions.heckeContinuation_and_zeroExplicit_corollaries.{_, 0}.2.1 K hlt]
      exact TauCeti.dedekindZeta_ne_zero_of_one_lt_re hlt
    · refine TauCeti.ne_zero_of_eqOn_dedekindZeta (K := K) heq.symm hs1 ?_ ?_
      · exact (TauCeti.LFunctions.heckeContinuation_and_zeroExplicit_corollaries.{_, 0}.1 K
          s hs1).differentiableAt
      · intro z hz
        exact TauCeti.LFunctions.heckeContinuation_and_zeroExplicit_corollaries.{_, 0}.2.1 K hz
  have hprod_ne : ∏ P ∈ S, (1 - (Ideal.absNorm P.asIdeal : ℂ) ^ (-s)) ≠ 0 :=
    TauCeti.prod_one_sub_absNorm_cpow_neg_ne_zero S (zero_lt_one.trans_le hs)
  exact mul_ne_zero hζ_ne hprod_ne

/-- The meromorphically continued Dirichlet series `D_{K,f,S}(s)`, defined via the continued
`S`-deleted Dedekind zeta function `dedekindZetaSC` and the holomorphic correction `seriesJ` as
`ζ(s) * (c^{-s} * (-ζ'_{K,S}(s) / ζ_{K,S}(s)) + J_{K,f,S}(s))`. -/
@[expose] noncomputable def dirichletSeriesDCont (K : Type*) [Field K] [NumberField K]
    (S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 K)))
    (f : IsDedekindDomain.HeightOneSpectrum (𝓞 K) → ℕ) (c : ℝ) (s : ℂ) : ℂ :=
  riemannZeta s *
    ((c : ℂ) ^ (-s) * (-logDeriv (dedekindZetaSC K S) s) + seriesJ K (S : Set _) f c s)

/-- Definitional unfolding of `dirichletSeriesDCont`. -/
theorem dirichletSeriesDCont_def (K : Type*) [Field K] [NumberField K]
    (S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 K)))
    (f : IsDedekindDomain.HeightOneSpectrum (𝓞 K) → ℕ) (c : ℝ) (s : ℂ) :
    dirichletSeriesDCont K S f c s =
      riemannZeta s *
        ((c : ℂ) ^ (-s) * (-logDeriv (dedekindZetaSC K S) s) + seriesJ K (S : Set _) f c s) :=
  rfl

/-- For `1 < s.re`, `-logDeriv (dedekindZetaSC K S) s` equals `-logDeriv (dedekindZetaS K S) s`. -/
theorem neg_logDeriv_dedekindZetaSC_eq_of_one_lt_re (K : Type*) [Field K] [NumberField K]
    (S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 K))) {s : ℂ} (hs : 1 < s.re) :
    -logDeriv (dedekindZetaSC K S) s = -logDeriv (dedekindZetaS K S) s := by
  have heq : dedekindZetaSC K S =ᶠ[𝓝 s] dedekindZetaS K S := by
    refine Filter.mem_of_superset ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds hs)
      fun z hz ↦ dedekindZetaSC_eq_dedekindZetaS K S hz
  rw [(logDeriv_congr_nhds heq).eq_of_nhds]

/-- For `1 < s.re` under positivity, sublevel finiteness, and `HasLinearPrimeGrowth`,
`dirichletSeriesDCont` agrees with the Dirichlet series `dirichletSeriesD`. -/
theorem dirichletSeriesDCont_eq_dirichletSeriesD (K : Type*) [Field K] [NumberField K]
    (S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 K)))
    (f : IsDedekindDomain.HeightOneSpectrum (𝓞 K) → ℕ) {c δ : ℝ}
    (hf_pos : ∀ p, p ∉ (S : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K))) → 1 ≤ f p)
    (hf_sub : HasFiniteSublevel K (S : Set _) f)
    (hf_lin : HasLinearPrimeGrowth K S f c δ) {s : ℂ} (hs : 1 < s.re) :
    dirichletSeriesDCont K S f c s =
      dirichletSeriesD K (S : Set _) f hf_pos hf_sub s := by
  rw [dirichletSeriesDCont_def, neg_logDeriv_dedekindZetaSC_eq_of_one_lt_re K S hs,
    cor_decomposition K S f hf_pos hf_sub hf_lin hs]

/-- Analyticity of `dirichletSeriesDCont K S f c` at any point `s ≠ 1` in the half-plane
`max (1 - δ) 0 < s.re` where `dedekindZetaSC K S s ≠ 0`. -/
theorem analyticAt_dirichletSeriesDCont (K : Type*) [Field K] [NumberField K]
    (S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 K)))
    (f : IsDedekindDomain.HeightOneSpectrum (𝓞 K) → ℕ) {c δ : ℝ}
    (hf_pos : ∀ p, p ∉ (S : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K))) → 1 ≤ f p)
    (hf_lin : HasLinearPrimeGrowth K S f c δ) {s : ℂ}
    (hs_re : max (1 - δ) 0 < s.re) (hs1 : s ≠ 1) (hzeta : dedekindZetaSC K S s ≠ 0) :
    AnalyticAt ℂ (dirichletSeriesDCont K S f c) s := by
  have hrz_on : AnalyticAt ℂ riemannZeta s := by
    have ho : IsOpen ({(1 : ℂ)}ᶜ : Set ℂ) := isOpen_compl_singleton
    exact (differentiableOn_riemannZeta.analyticOnNhd ho s hs1)
  have hcc : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hf_lin.1.ne'
  have hc_pow : AnalyticAt ℂ (fun z : ℂ ↦ (c : ℂ) ^ (-z)) s :=
    (differentiable_id.neg.const_cpow (Or.inl hcc)).analyticAt s
  have hdz : AnalyticAt ℂ (dedekindZetaSC K S) s := analyticOnNhd_dedekindZetaSC K S s hs1
  have hld : AnalyticAt ℂ (fun z ↦ -logDeriv (dedekindZetaSC K S) z) s :=
    (hdz.deriv.div hdz hzeta).neg
  have hJ : AnalyticAt ℂ (seriesJ K (S : Set _) f c) s :=
    (differentiableOn_seriesJ K (S : Set _) f hf_pos hf_lin).analyticAt
      ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds hs_re)
  exact hrz_on.mul ((hc_pow.mul hld).add hJ)

/-! ### Section 4 (`sec:zeta-comparison`): Logarithmic derivative of `ζ_{K,S}` near `s = 1` -/

/-- Explicit holomorphic regular part of `-ζ'_{K,S}(s) / ζ_{K,S}(s) - (s - 1)⁻¹` near `s = 1`,
constructed from the meromorphic continuation `(s - 1) ζ_K(s)` across `Re(s) = 1` and the finite
Euler-factor correction over `S`. -/
@[expose] noncomputable def dedekindZetaSRegLogDeriv (K : Type*) [Field K] [NumberField K]
    (S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 K))) (s : ℂ) : ℂ :=
  -logDeriv
      (fun z ↦ (z - 1) * (TauCeti.exists_differentiableOn_eq_dedekindZeta_sub K).choose z +
        (NumberField.dedekindZeta_residue K : ℂ)) s -
    ∑ P ∈ S, (Real.log (Ideal.absNorm P.asIdeal) : ℂ) /
      ((Ideal.absNorm P.asIdeal : ℂ) ^ s - 1)

/-- Definitional unfolding of `dedekindZetaSRegLogDeriv`. -/
theorem dedekindZetaSRegLogDeriv_def (K : Type*) [Field K] [NumberField K]
    (S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 K))) (s : ℂ) :
    dedekindZetaSRegLogDeriv K S s =
      -logDeriv
          (fun z ↦ (z - 1) * (TauCeti.exists_differentiableOn_eq_dedekindZeta_sub K).choose z +
            (NumberField.dedekindZeta_residue K : ℂ)) s -
        ∑ P ∈ S, (Real.log (Ideal.absNorm P.asIdeal) : ℂ) /
          ((Ideal.absNorm P.asIdeal : ℂ) ^ s - 1) :=
  rfl

private lemma dedekindZetaHP_props (K : Type*) [Field K] [NumberField K] :
    let U : Set ℂ := {s : ℂ | 1 - 1 / (Module.finrank ℚ K : ℝ) < s.re}
    let H : ℂ → ℂ := fun z ↦
      (z - 1) * (TauCeti.exists_differentiableOn_eq_dedekindZeta_sub K).choose z +
        (NumberField.dedekindZeta_residue K : ℂ)
    IsOpen U ∧
    AnalyticOnNhd ℂ H U ∧
    (∀ {s : ℂ}, 1 ≤ s.re → H s ≠ 0) ∧
    (∀ {z : ℂ}, z ∈ U →
      TauCeti.LFunctions.dedekindZetaC K =ᶠ[𝓝[≠] z] fun s ↦ H s / (s - 1)) ∧
    (∀ {s : ℂ}, s ∈ U → s ≠ 1 →
      TauCeti.LFunctions.dedekindZetaC K =ᶠ[𝓝 s] fun z ↦ H z / (z - 1)) := by
  intro U H
  have hG_diff : DifferentiableOn ℂ
      (TauCeti.exists_differentiableOn_eq_dedekindZeta_sub K).choose U :=
    (TauCeti.exists_differentiableOn_eq_dedekindZeta_sub K).choose_spec.1
  have hG_eq : ∀ s : ℂ, 1 < s.re →
      (TauCeti.exists_differentiableOn_eq_dedekindZeta_sub K).choose s =
        NumberField.dedekindZeta K s - (NumberField.dedekindZeta_residue K : ℂ) / (s - 1) :=
    (TauCeti.exists_differentiableOn_eq_dedekindZeta_sub K).choose_spec.2
  have hU_open : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hH_diff : DifferentiableOn ℂ H U :=
    ((differentiableOn_id.sub_const 1).mul hG_diff).add_const _
  have hH_ana : AnalyticOnNhd ℂ H U := hH_diff.analyticOnNhd hU_open
  have hsub {s : ℂ} (hs : 1 < s.re) : s - 1 ≠ 0 :=
    sub_ne_zero.mpr fun h ↦ by simp [h] at hs
  have hHζ {s : ℂ} (hs : 1 < s.re) : H s = (s - 1) * NumberField.dedekindZeta K s := by
    simp only [H, hG_eq s hs]
    field_simp [hsub hs]
    ring
  have hH0 {s : ℂ} (hs : 1 ≤ s.re) : H s ≠ 0 := by
    have hsU : s ∈ U :=
      TauCeti.setOf_one_le_re_subset_setOf_one_sub_one_div_finrank_lt_re K hs
    rcases hs.lt_or_eq with hlt | heq
    · rw [hHζ hlt]
      exact mul_ne_zero (hsub hlt) (TauCeti.dedekindZeta_ne_zero_of_one_lt_re hlt)
    · rcases eq_or_ne s 1 with rfl | hs1
      · simpa [H] using Complex.ofReal_ne_zero.mpr (NumberField.dedekindZeta_residue_pos K).ne'
      · have hne := TauCeti.ne_zero_of_eqOn_dedekindZeta (K := K) heq.symm hs1
          ((hH_diff.differentiableAt (hU_open.mem_nhds hsU)).div
            (differentiableAt_id.sub_const 1) (sub_ne_zero.mpr hs1))
          fun z (hz : 1 < z.re) ↦ by
            change H z / (z - 1) = NumberField.dedekindZeta K z
            rw [hHζ hz, mul_div_cancel_left₀ _ (hsub hz)]
        exact fun h ↦ hne (by simp [h])
  have hmero₁ : MeromorphicOn (TauCeti.LFunctions.dedekindZetaC K) U := fun z _ ↦
    (TauCeti.LFunctions.meromorphicNFOn_dedekindZetaC K).meromorphicOn z (Set.mem_univ z)
  have hmero₂ : MeromorphicOn (fun s ↦ H s / (s - 1)) U := fun s hs ↦
    (hH_ana s hs).meromorphicAt.div ((analyticAt_id.sub analyticAt_const).meromorphicAt)
  have h2U : (2 : ℂ) ∈ U :=
    TauCeti.setOf_one_le_re_subset_setOf_one_sub_one_div_finrank_lt_re K (by norm_num)
  have hev2 : TauCeti.LFunctions.dedekindZetaC K =ᶠ[𝓝[≠] (2 : ℂ)]
      fun s ↦ H s / (s - 1) := by
    refine Filter.Eventually.filter_mono nhdsWithin_le_nhds ?_
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
      (by norm_num : (1 : ℝ) < (2 : ℂ).re)] with s (hs : 1 < s.re)
    rw [TauCeti.LFunctions.heckeContinuation_and_zeroExplicit_corollaries.{_, 0}.2.1 K hs,
      hHζ hs, mul_div_cancel_left₀ _ (hsub hs)]
  have hev_nhdsNE {z : ℂ} (hz : z ∈ U) :
      TauCeti.LFunctions.dedekindZetaC K =ᶠ[𝓝[≠] z] fun s ↦ H s / (s - 1) :=
    hmero₁.eventuallyEq_of_isPreconnected hmero₂ (convex_halfSpace_re_gt _).isPreconnected
      h2U hz hev2
  have hev_nhds {s : ℂ} (hs : s ∈ U) (hs1 : s ≠ 1) :
      TauCeti.LFunctions.dedekindZetaC K =ᶠ[𝓝 s] fun z ↦ H z / (z - 1) := by
    have hc1 : ContinuousAt (TauCeti.LFunctions.dedekindZetaC K) s :=
      (TauCeti.LFunctions.heckeContinuation_and_zeroExplicit_corollaries.{_, 0}.1 K
        s hs1).continuousAt
    have hc2 : ContinuousAt (fun z ↦ H z / (z - 1)) s :=
      ((hH_ana s hs).div (analyticAt_id.sub analyticAt_const)
        (sub_ne_zero.mpr hs1)).continuousAt
    exact (hc1.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE hc2).mp (hev_nhdsNE hs)
  exact ⟨hU_open, hH_ana, hH0, hev_nhdsNE, hev_nhds⟩

/-- `dedekindZetaSRegLogDeriv K S` is analytic on `{s : ℂ | 1 ≤ s.re}`, and on
`{s : ℂ | 1 ≤ s.re} \ {1}` we have
`-logDeriv (dedekindZetaSC K S) s = (s - 1)⁻¹ + dedekindZetaSRegLogDeriv K S s`. -/
theorem analyticOnNhd_dedekindZetaSRegLogDeriv (K : Type*) [Field K] [NumberField K]
    (S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 K))) :
    AnalyticOnNhd ℂ (dedekindZetaSRegLogDeriv K S) {s : ℂ | 1 ≤ s.re} ∧
      ∀ {s : ℂ}, 1 ≤ s.re → s ≠ 1 →
        -logDeriv (dedekindZetaSC K S) s = (s - 1)⁻¹ + dedekindZetaSRegLogDeriv K S s := by
  obtain ⟨hU_open, hH_ana, hH0, _, hev_nhds⟩ := dedekindZetaHP_props K
  let H : ℂ → ℂ := fun z ↦
    (z - 1) * (TauCeti.exists_differentiableOn_eq_dedekindZeta_sub K).choose z +
      (NumberField.dedekindZeta_residue K : ℂ)
  have hana : AnalyticOnNhd ℂ (dedekindZetaSRegLogDeriv K S) {s : ℂ | 1 ≤ s.re} := by
    intro s hs
    have hsU : s ∈ {z : ℂ | 1 - 1 / (Module.finrank ℚ K : ℝ) < z.re} :=
      TauCeti.setOf_one_le_re_subset_setOf_one_sub_one_div_finrank_lt_re K hs
    have h1 : AnalyticAt ℂ (fun z ↦ -logDeriv H z) s :=
      (((hH_ana s hsU).deriv).div (hH_ana s hsU) (hH0 hs)).neg
    have h2 : AnalyticAt ℂ (fun z ↦ ∑ P ∈ S,
        (Real.log (Ideal.absNorm P.asIdeal) : ℂ) / ((Ideal.absNorm P.asIdeal : ℂ) ^ z - 1)) s := by
      refine Finset.analyticAt_fun_sum S fun P _ ↦ ?_
      refine analyticAt_const.div ?_ (P.absNorm_cpow_sub_one_ne_zero (zero_lt_one.trans_le hs))
      exact ((differentiable_id.const_cpow (Or.inl P.natCast_absNorm_ne_zero)).sub_const
        1).analyticAt s
    exact h1.sub h2
  refine ⟨hana, fun {s} hs hs1 ↦ ?_⟩
  have hsU : s ∈ {z : ℂ | 1 - 1 / (Module.finrank ℚ K : ℝ) < z.re} :=
    TauCeti.setOf_one_le_re_subset_setOf_one_sub_one_div_finrank_lt_re K hs
  have hs0 : 0 < s.re := zero_lt_one.trans_le hs
  have hζ_ne : TauCeti.LFunctions.dedekindZetaC K s ≠ 0 := by
    have heq := (hev_nhds hsU hs1).eq_of_nhds
    rw [heq]
    exact div_ne_zero (hH0 hs) (sub_ne_zero.mpr hs1)
  have hζ_diff : DifferentiableAt ℂ (TauCeti.LFunctions.dedekindZetaC K) s :=
    (TauCeti.LFunctions.heckeContinuation_and_zeroExplicit_corollaries.{_, 0}.1 K
      s hs1).differentiableAt
  have hprod_ne : ∏ P ∈ S, (1 - (Ideal.absNorm P.asIdeal : ℂ) ^ (-s)) ≠ 0 :=
    TauCeti.prod_one_sub_absNorm_cpow_neg_ne_zero S hs0
  have hprod_diff : DifferentiableAt ℂ
      (fun z ↦ ∏ P ∈ S, (1 - (Ideal.absNorm P.asIdeal : ℂ) ^ (-z))) s :=
    (differentiable_prod_eulerFactors K S).differentiableAt
  have hld_sc : logDeriv (dedekindZetaSC K S) s =
      logDeriv (TauCeti.LFunctions.dedekindZetaC K) s +
        logDeriv (fun z ↦ ∏ P ∈ S, (1 - (Ideal.absNorm P.asIdeal : ℂ) ^ (-z))) s := by
    rw [show dedekindZetaSC K S =
        fun z ↦ TauCeti.LFunctions.dedekindZetaC K z *
          ∏ P ∈ S, (1 - (Ideal.absNorm P.asIdeal : ℂ) ^ (-z)) from rfl]
    exact logDeriv_fun_mul s hζ_ne hprod_ne hζ_diff hprod_diff
  have hld_ζ : logDeriv (TauCeti.LFunctions.dedekindZetaC K) s = logDeriv H s - (s - 1)⁻¹ := by
    rw [(logDeriv_congr_nhds (hev_nhds hsU hs1)).eq_of_nhds]
    change logDeriv (fun z ↦ H z / (z - 1)) s = logDeriv H s - (s - 1)⁻¹
    have hdiv := logDeriv_fun_div (f := H) (g := fun z : ℂ ↦ z - 1) s (hH0 hs)
      (sub_ne_zero.mpr hs1) (hH_ana s hsU).differentiableAt (differentiableAt_id.sub_const 1)
    rw [hdiv, logDeriv_apply (fun z : ℂ ↦ z - 1), deriv_sub_const, deriv_id'', one_div]
  have hld_prod : logDeriv (fun z ↦ ∏ P ∈ S, (1 - (Ideal.absNorm P.asIdeal : ℂ) ^ (-z))) s =
      ∑ P ∈ S, (Real.log (Ideal.absNorm P.asIdeal) : ℂ) /
        ((Ideal.absNorm P.asIdeal : ℂ) ^ s - 1) := by
    have hfac : ∀ P ∈ S, (1 - (Ideal.absNorm P.asIdeal : ℂ) ^ (-s)) ≠ 0 := fun P hP ↦
      Finset.prod_ne_zero_iff.mp hprod_ne P hP
    have hfac_diff : ∀ P ∈ S,
        DifferentiableAt ℂ (fun z : ℂ ↦ 1 - (Ideal.absNorm P.asIdeal : ℂ) ^ (-z)) s :=
      fun P _ ↦ ((differentiableAt_id.neg.const_cpow
        (Or.inl P.natCast_absNorm_ne_zero)).const_sub 1)
    rw [logDeriv_fun_prod hfac hfac_diff]
    refine Finset.sum_congr rfl fun P _ ↦ ?_
    rw [P.logDeriv_one_sub_absNorm_cpow_neg, Complex.natCast_log]
  rw [hld_sc, hld_ζ, hld_prod, dedekindZetaSRegLogDeriv_def]
  ring

/-- **Logarithmic derivative of `ζ_{K,S}` near `s = 1` (Section 4 `sec:zeta-comparison`,
analytic regular-part form)**: `dedekindZetaSRegLogDeriv K S` is analytic at `s = 1`, and on a
punctured neighborhood `𝓝[≠] 1`,
`-logDeriv (dedekindZetaSC K S) s = (s - 1)⁻¹ + dedekindZetaSRegLogDeriv K S s`. -/
theorem lem_zKSlogder_analyticAt (K : Type*) [Field K] [NumberField K]
    (S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 K))) :
    AnalyticAt ℂ (dedekindZetaSRegLogDeriv K S) 1 ∧
      ∀ᶠ s in 𝓝[≠] (1 : ℂ),
        -logDeriv (dedekindZetaSC K S) s = (s - 1)⁻¹ + dedekindZetaSRegLogDeriv K S s := by
  obtain ⟨hU_open, hH_ana, hH0, hev_nhdsNE, hev_nhds⟩ := dedekindZetaHP_props K
  have hana_all := (analyticOnNhd_dedekindZetaSRegLogDeriv K S).1 1 (by norm_num)
  refine ⟨hana_all, ?_⟩
  let H : ℂ → ℂ := fun z ↦
    (z - 1) * (TauCeti.exists_differentiableOn_eq_dedekindZeta_sub K).choose z +
      (NumberField.dedekindZeta_residue K : ℂ)
  have h1U : (1 : ℂ) ∈ {z : ℂ | 1 - 1 / (Module.finrank ℚ K : ℝ) < z.re} :=
    TauCeti.setOf_one_le_re_subset_setOf_one_sub_one_div_finrank_lt_re K (by norm_num)
  have hH_ne : ∀ᶠ s in 𝓝 (1 : ℂ), H s ≠ 0 :=
    (hH_ana 1 h1U).continuousAt.eventually_ne (hH0 (by norm_num))
  have hre_pos : ∀ᶠ s in 𝓝 (1 : ℂ), 0 < s.re :=
    (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by norm_num : (0 : ℝ) < (1 : ℂ).re)
  have hU_mem : ∀ᶠ s in 𝓝 (1 : ℂ), s ∈ {z : ℂ | 1 - 1 / (Module.finrank ℚ K : ℝ) < z.re} :=
    hU_open.mem_nhds h1U
  have hld_eq : logDeriv (TauCeti.LFunctions.dedekindZetaC K) =ᶠ[𝓝[≠] (1 : ℂ)]
      fun s ↦ logDeriv H s - (s - 1)⁻¹ := by
    have hev_ld := logDeriv_congr_nhdsNE (hev_nhdsNE h1U)
    filter_upwards [hev_ld, self_mem_nhdsWithin, hU_mem.filter_mono nhdsWithin_le_nhds,
      hH_ne.filter_mono nhdsWithin_le_nhds] with s hs_ld hs1 hsU hsH
    have hs1' : s ≠ 1 := hs1
    rw [hs_ld]
    change logDeriv (fun z ↦ H z / (z - 1)) s = logDeriv H s - (s - 1)⁻¹
    have hdiv := logDeriv_fun_div (f := H) (g := fun z : ℂ ↦ z - 1) s hsH (sub_ne_zero.mpr hs1')
      (hH_ana s hsU).differentiableAt (differentiableAt_id.sub_const 1)
    rw [hdiv, logDeriv_apply (fun z : ℂ ↦ z - 1), deriv_sub_const, deriv_id'', one_div]
  filter_upwards [hld_eq, self_mem_nhdsWithin, hU_mem.filter_mono nhdsWithin_le_nhds,
    hH_ne.filter_mono nhdsWithin_le_nhds, hre_pos.filter_mono nhdsWithin_le_nhds]
    with s hs_ld hs1 hsU hsH hs0
  have hs1' : s ≠ 1 := hs1
  have hζ_ne : TauCeti.LFunctions.dedekindZetaC K s ≠ 0 := by
    have heq := hev_nhds hsU hs1'
    rw [heq.eq_of_nhds]
    exact div_ne_zero hsH (sub_ne_zero.mpr hs1')
  have hζ_diff : DifferentiableAt ℂ (TauCeti.LFunctions.dedekindZetaC K) s :=
    (TauCeti.LFunctions.heckeContinuation_and_zeroExplicit_corollaries.{_, 0}.1 K
      s hs1').differentiableAt
  have hprod_ne : ∏ P ∈ S, (1 - (Ideal.absNorm P.asIdeal : ℂ) ^ (-s)) ≠ 0 :=
    TauCeti.prod_one_sub_absNorm_cpow_neg_ne_zero S hs0
  have hprod_diff : DifferentiableAt ℂ
      (fun z ↦ ∏ P ∈ S, (1 - (Ideal.absNorm P.asIdeal : ℂ) ^ (-z))) s :=
    (differentiable_prod_eulerFactors K S).differentiableAt
  have hld_sc : logDeriv (dedekindZetaSC K S) s =
      logDeriv (TauCeti.LFunctions.dedekindZetaC K) s +
        logDeriv (fun z ↦ ∏ P ∈ S, (1 - (Ideal.absNorm P.asIdeal : ℂ) ^ (-z))) s := by
    rw [show dedekindZetaSC K S =
        fun z ↦ TauCeti.LFunctions.dedekindZetaC K z *
          ∏ P ∈ S, (1 - (Ideal.absNorm P.asIdeal : ℂ) ^ (-z)) from rfl]
    exact logDeriv_fun_mul s hζ_ne hprod_ne hζ_diff hprod_diff
  have hld_prod : logDeriv (fun z ↦ ∏ P ∈ S, (1 - (Ideal.absNorm P.asIdeal : ℂ) ^ (-z))) s =
      ∑ P ∈ S, (Real.log (Ideal.absNorm P.asIdeal) : ℂ) /
        ((Ideal.absNorm P.asIdeal : ℂ) ^ s - 1) := by
    have hfac : ∀ P ∈ S, (1 - (Ideal.absNorm P.asIdeal : ℂ) ^ (-s)) ≠ 0 := fun P hP ↦
      Finset.prod_ne_zero_iff.mp hprod_ne P hP
    have hfac_diff : ∀ P ∈ S,
        DifferentiableAt ℂ (fun z : ℂ ↦ 1 - (Ideal.absNorm P.asIdeal : ℂ) ^ (-z)) s :=
      fun P _ ↦ ((differentiableAt_id.neg.const_cpow
        (Or.inl P.natCast_absNorm_ne_zero)).const_sub 1)
    rw [logDeriv_fun_prod hfac hfac_diff]
    refine Finset.sum_congr rfl fun P _ ↦ ?_
    rw [P.logDeriv_one_sub_absNorm_cpow_neg, Complex.natCast_log]
  rw [hld_sc, hs_ld, hld_prod, dedekindZetaSRegLogDeriv_def]
  ring

/-- Limit of `-logDeriv (dedekindZetaSC K S) s - (s - 1)⁻¹` as `s → 1` along `𝓝[≠] 1`. -/
theorem tendsto_neg_logDeriv_dedekindZetaSC_sub_inv (K : Type*) [Field K] [NumberField K]
    (S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 K))) :
    Tendsto (fun s : ℂ ↦ -logDeriv (dedekindZetaSC K S) s - (s - 1)⁻¹) (𝓝[≠] (1 : ℂ))
      (𝓝 (dedekindZetaSRegLogDeriv K S 1)) := by
  obtain ⟨hana, hev⟩ := lem_zKSlogder_analyticAt K S
  refine (hana.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [hev] with s hs
  rw [hs, add_sub_cancel_left]

/-- **Logarithmic derivative of `ζ_{K,S}` near `s = 1` (Section 4 `sec:zeta-comparison`)**:
`-ζ'_{K,S}(s) / ζ_{K,S}(s) = (s - 1)⁻¹ + O(1)` as `s → 1`. -/
theorem lem_zKSlogder (K : Type*) [Field K] [NumberField K]
    (S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 K))) :
    (fun s : ℂ ↦ -logDeriv (dedekindZetaSC K S) s - (s - 1)⁻¹) =O[𝓝[≠] (1 : ℂ)]
      (fun _ ↦ (1 : ℝ)) := by
  obtain ⟨hana, hev⟩ := lem_zKSlogder_analyticAt K S
  have hbig : (dedekindZetaSRegLogDeriv K S) =O[𝓝[≠] (1 : ℂ)] (fun _ ↦ (1 : ℝ)) :=
    (hana.continuousAt.isBigO_one ℝ).mono nhdsWithin_le_nhds
  refine hbig.congr' ?_ EventuallyEq.rfl
  filter_upwards [hev] with s hs
  rw [hs, add_sub_cancel_left]

/-- Half-plane version of `lem_zKSlogder` for the Dirichlet-series logarithmic derivative
`-logDeriv (dedekindZetaS K S) s` on `𝓝[{s : ℂ | 1 < s.re}] 1`. -/
theorem lem_zKSlogder_of_one_lt_re (K : Type*) [Field K] [NumberField K]
    (S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 K))) :
    (fun s : ℂ ↦ -logDeriv (dedekindZetaS K S) s - (s - 1)⁻¹) =O[𝓝[{s : ℂ | 1 < s.re}] (1 : ℂ)]
      (fun _ ↦ (1 : ℝ)) := by
  have hle : 𝓝[{s : ℂ | 1 < s.re}] (1 : ℂ) ≤ 𝓝[≠] (1 : ℂ) :=
    nhdsWithin_mono _ fun z hz ↦ by
      rw [Set.mem_ofPred_eq] at hz
      intro h
      subst h
      norm_num at hz
  refine ((lem_zKSlogder K S).mono hle).congr' ?_ EventuallyEq.rfl
  filter_upwards [self_mem_nhdsWithin] with s hs
  rw [neg_logDeriv_dedekindZetaSC_eq_of_one_lt_re K S hs]

/-- Real right-limit version of `lem_zKSlogder` for `-logDeriv (dedekindZetaS K S)` along
`𝓝[>] (1 : ℝ)`. -/
theorem lem_zKSlogder_nhdsGT (K : Type*) [Field K] [NumberField K]
    (S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 K))) :
    (fun σ : ℝ ↦ -logDeriv (dedekindZetaS K S) (σ : ℂ) - ((σ : ℂ) - 1)⁻¹) =O[𝓝[>] (1 : ℝ)]
      (fun _ ↦ (1 : ℝ)) := by
  have htend : Tendsto (fun σ : ℝ ↦ (σ : ℂ)) (𝓝[>] (1 : ℝ)) (𝓝[≠] (1 : ℂ)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (Complex.continuous_ofReal.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) ?_
    filter_upwards [self_mem_nhdsWithin] with σ (hσ : 1 < σ)
    rw [Set.mem_compl_singleton_iff, ← Complex.ofReal_one, Ne, Complex.ofReal_inj]
    exact hσ.ne'
  refine ((lem_zKSlogder K S).comp_tendsto htend).congr' ?_ EventuallyEq.rfl
  filter_upwards [self_mem_nhdsWithin] with σ (hσ : 1 < σ)
  simp only [Function.comp_apply]
  rw [neg_logDeriv_dedekindZetaSC_eq_of_one_lt_re K S (by simpa using hσ)]

/-- On the real ray `(1, ∞)`, `-logDeriv (dedekindZetaS K S) (σ : ℂ)` is real. -/
theorem neg_logDeriv_dedekindZetaS_im_eq_zero (K : Type*) [Field K] [NumberField K]
    (S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 K))) {σ : ℝ} (hσ : 1 < σ) :
    (-logDeriv (dedekindZetaS K S) (σ : ℂ)).im = 0 := by
  rw [neg_logDeriv_dedekindZetaS_eq_tsum K S (by simpa using hσ)]
  have hreal : (∑' p : {p : IsDedekindDomain.HeightOneSpectrum (𝓞 K) // p ∉ (S : Set _)},
      (Real.log (Ideal.absNorm p.1.asIdeal) : ℂ) /
        ((Ideal.absNorm p.1.asIdeal : ℂ) ^ (σ : ℂ) *
          (1 - (Ideal.absNorm p.1.asIdeal : ℂ) ^ (-(σ : ℂ))))) =
      ((∑' p : {p : IsDedekindDomain.HeightOneSpectrum (𝓞 K) // p ∉ (S : Set _)},
        Real.log (Ideal.absNorm p.1.asIdeal) /
          ((Ideal.absNorm p.1.asIdeal : ℝ) ^ σ *
            (1 - (Ideal.absNorm p.1.asIdeal : ℝ) ^ (-σ))) : ℝ) : ℂ) := by
    rw [Complex.ofReal_tsum]
    refine tsum_congr fun p ↦ ?_
    have hN0 : (0 : ℝ) ≤ Ideal.absNorm p.1.asIdeal := Nat.cast_nonneg _
    have hcp1 : (Ideal.absNorm p.1.asIdeal : ℂ) ^ (σ : ℂ) =
        (((Ideal.absNorm p.1.asIdeal : ℝ) ^ σ : ℝ) : ℂ) := by
      rw [← Complex.ofReal_natCast, Complex.ofReal_cpow hN0]
    have hcp2 : (Ideal.absNorm p.1.asIdeal : ℂ) ^ (-(σ : ℂ)) =
        (((Ideal.absNorm p.1.asIdeal : ℝ) ^ (-σ) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_natCast, ← Complex.ofReal_neg, Complex.ofReal_cpow hN0]
    rw [hcp1, hcp2]
    push_cast
    rfl
  rw [hreal, Complex.ofReal_im]

/-- The constant term `dedekindZetaSRegLogDeriv K S 1` of `-ζ'_{K,S}/ζ_{K,S}` at `s = 1` is real. -/
theorem dedekindZetaSRegLogDeriv_one_im (K : Type*) [Field K] [NumberField K]
    (S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 K))) :
    (dedekindZetaSRegLogDeriv K S 1).im = 0 := by
  have htend : Tendsto (fun σ : ℝ ↦ (σ : ℂ)) (𝓝[>] (1 : ℝ)) (𝓝[≠] (1 : ℂ)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (Complex.continuous_ofReal.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) ?_
    filter_upwards [self_mem_nhdsWithin] with σ (hσ : 1 < σ)
    rw [Set.mem_compl_singleton_iff, ← Complex.ofReal_one, Ne, Complex.ofReal_inj]
    exact hσ.ne'
  have hlim : Tendsto
      (fun σ : ℝ ↦ (-logDeriv (dedekindZetaSC K S) (σ : ℂ) - ((σ : ℂ) - 1)⁻¹).im)
      (𝓝[>] (1 : ℝ)) (𝓝 (dedekindZetaSRegLogDeriv K S 1).im) :=
    (Complex.continuous_im.continuousAt.tendsto).comp
      ((tendsto_neg_logDeriv_dedekindZetaSC_sub_inv K S).comp htend)
  have hev : (fun σ : ℝ ↦ (-logDeriv (dedekindZetaSC K S) (σ : ℂ) - ((σ : ℂ) - 1)⁻¹).im) =ᶠ[
      𝓝[>] (1 : ℝ)] 0 := by
    filter_upwards [self_mem_nhdsWithin] with σ (hσ : 1 < σ)
    have hinv : (((σ : ℂ) - 1)⁻¹).im = 0 := by
      have hcast : ((σ : ℂ) - 1)⁻¹ = (((σ - 1)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
      rw [hcast, Complex.ofReal_im]
    rw [Pi.zero_apply, Complex.sub_im, neg_logDeriv_dedekindZetaSC_eq_of_one_lt_re K S
      (by simpa using hσ), neg_logDeriv_dedekindZetaS_im_eq_zero K S hσ, hinv, sub_zero]
  exact tendsto_nhds_unique hlim (tendsto_const_nhds.congr' hev.symm)

/-! ### Section 1 (`thm:main` analytic helpers): Double-pole Laurent expansion and residue at `s =
  1` -/

/-- The subleading Laurent coefficient `A_{K,f,S}` of `D_{K,f,S}(s)` at `s = 1`, defined
explicitly by `c⁻¹ * (a_{K,S} + γ - log c) + J_{K,f,S}(1)`, where `a_{K,S}` is the constant term
of `-ζ'_{K,S}/ζ_{K,S}` at `s = 1`, `γ` is the Euler–Mascheroni constant, and `J_{K,f,S}` is the
analytic correction series. -/
@[expose] noncomputable def constA_KFS (K : Type*) [Field K] [NumberField K]
    (S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 K)))
    (f : IsDedekindDomain.HeightOneSpectrum (𝓞 K) → ℕ) (c : ℝ) : ℂ :=
  (c : ℂ)⁻¹ * (dedekindZetaSRegLogDeriv K S 1 +
    (Real.eulerMascheroniConstant : ℂ) - (Real.log c : ℂ)) +
    seriesJ K (S : Set _) f c 1

/-- Definitional unfolding of `constA_KFS`. -/
theorem constA_KFS_def (K : Type*) [Field K] [NumberField K]
    (S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 K)))
    (f : IsDedekindDomain.HeightOneSpectrum (𝓞 K) → ℕ) (c : ℝ) :
    constA_KFS K S f c =
      (c : ℂ)⁻¹ * (dedekindZetaSRegLogDeriv K S 1 +
        (Real.eulerMascheroniConstant : ℂ) - (Real.log c : ℂ)) +
        seriesJ K (S : Set _) f c 1 :=
  rfl

/-- The linear-term residue constant `C_{K,f,S} = A_{K,f,S} - 1 / c` appearing in the
asymptotic expansion `S_{K,f,S}(x) = (1 / c) x log x + C_{K,f,S} x + ...`. -/
@[expose] noncomputable def constC_KFS (K : Type*) [Field K] [NumberField K]
    (S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 K)))
    (f : IsDedekindDomain.HeightOneSpectrum (𝓞 K) → ℕ) (c : ℝ) : ℂ :=
  constA_KFS K S f c - (c : ℂ)⁻¹

/-- Definitional unfolding of `constC_KFS`. -/
theorem constC_KFS_def (K : Type*) [Field K] [NumberField K]
    (S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 K)))
    (f : IsDedekindDomain.HeightOneSpectrum (𝓞 K) → ℕ) (c : ℝ) :
    constC_KFS K S f c = constA_KFS K S f c - (c : ℂ)⁻¹ :=
  rfl

/-- The real value of `constA_KFS`. -/
@[expose] noncomputable def constA_KFS_real (K : Type*) [Field K] [NumberField K]
    (S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 K)))
    (f : IsDedekindDomain.HeightOneSpectrum (𝓞 K) → ℕ) (c : ℝ) : ℝ :=
  (constA_KFS K S f c).re

/-- Definitional unfolding of `constA_KFS_real`. -/
theorem constA_KFS_real_def (K : Type*) [Field K] [NumberField K]
    (S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 K)))
    (f : IsDedekindDomain.HeightOneSpectrum (𝓞 K) → ℕ) (c : ℝ) :
    constA_KFS_real K S f c = (constA_KFS K S f c).re :=
  rfl

/-- The real constant `C_{K,f,S} ∈ ℝ` in the asymptotic expansion of `S_{K,f,S}(x)`. -/
@[expose] noncomputable def constC_KFS_real (K : Type*) [Field K] [NumberField K]
    (S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 K)))
    (f : IsDedekindDomain.HeightOneSpectrum (𝓞 K) → ℕ) (c : ℝ) : ℝ :=
  (constC_KFS K S f c).re

/-- Definitional unfolding of `constC_KFS_real`. -/
theorem constC_KFS_real_def (K : Type*) [Field K] [NumberField K]
    (S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 K)))
    (f : IsDedekindDomain.HeightOneSpectrum (𝓞 K) → ℕ) (c : ℝ) :
    constC_KFS_real K S f c = (constC_KFS K S f c).re :=
  rfl

/-- The value `seriesJ K S f c 1` is real (`im = 0`). -/
theorem seriesJ_one_im (K : Type*) [Field K] [NumberField K]
    (S : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K)))
    (f : IsDedekindDomain.HeightOneSpectrum (𝓞 K) → ℕ) (c : ℝ) :
    (seriesJ K S f c 1).im = 0 := by
  have hreal : seriesJ K S f c 1 =
      ((∑' p : {p : IsDedekindDomain.HeightOneSpectrum (𝓞 K) // p ∉ S},
        Real.log (Ideal.absNorm p.1.asIdeal) *
          (1 / ((f p.1 : ℝ) * (1 - (Ideal.absNorm p.1.asIdeal : ℝ)⁻¹)) -
            c⁻¹ / ((Ideal.absNorm p.1.asIdeal : ℝ) *
              (1 - (Ideal.absNorm p.1.asIdeal : ℝ)⁻¹))) : ℝ) : ℂ) := by
    rw [seriesJ_def, Complex.ofReal_tsum]
    refine tsum_congr fun p ↦ ?_
    rw [localRemainder_def]
    have h1 : (f p.1 : ℂ) ^ (1 : ℂ) = (f p.1 : ℂ) := Complex.cpow_one _
    have h2 : (Ideal.absNorm p.1.asIdeal : ℂ) ^ (1 : ℂ) = (Ideal.absNorm p.1.asIdeal : ℂ) :=
      Complex.cpow_one _
    have h3 : (Ideal.absNorm p.1.asIdeal : ℂ) ^ (-1 : ℂ) = (Ideal.absNorm p.1.asIdeal : ℂ)⁻¹ := by
      rw [Complex.cpow_neg, Complex.cpow_one]
    have h4 : (c : ℂ) ^ (-1 : ℂ) = (c : ℂ)⁻¹ := by
      rw [Complex.cpow_neg, Complex.cpow_one]
    rw [h1, h2, h3, h4]
    push_cast
    rfl
  rw [hreal, Complex.ofReal_im]

/-- `constA_KFS K S f c` is real (`im = 0`). -/
theorem constA_KFS_im (K : Type*) [Field K] [NumberField K]
    (S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 K)))
    (f : IsDedekindDomain.HeightOneSpectrum (𝓞 K) → ℕ) (c : ℝ) :
    (constA_KFS K S f c).im = 0 := by
  have hc_inv_re : ((c : ℂ)⁻¹) = ((c⁻¹ : ℝ) : ℂ) := by push_cast; rfl
  have hreg : dedekindZetaSRegLogDeriv K S 1 = ((dedekindZetaSRegLogDeriv K S 1).re : ℂ) :=
    Complex.ext rfl (dedekindZetaSRegLogDeriv_one_im K S)
  have hJ : seriesJ K (S : Set _) f c 1 = ((seriesJ K (S : Set _) f c 1).re : ℂ) :=
    Complex.ext rfl (seriesJ_one_im K (S : Set _) f c)
  rw [constA_KFS_def, hc_inv_re, hreg, hJ]
  norm_cast

/-- `constC_KFS K S f c` is real (`im = 0`). -/
theorem constC_KFS_im (K : Type*) [Field K] [NumberField K]
    (S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 K)))
    (f : IsDedekindDomain.HeightOneSpectrum (𝓞 K) → ℕ) (c : ℝ) :
    (constC_KFS K S f c).im = 0 := by
  rw [constC_KFS_def, Complex.sub_im, constA_KFS_im, ← Complex.ofReal_inv, Complex.ofReal_im,
    sub_zero]

/-- Casting `constA_KFS_real` to `ℂ` recovers `constA_KFS`. -/
theorem ofReal_constA_KFS_real (K : Type*) [Field K] [NumberField K]
    (S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 K)))
    (f : IsDedekindDomain.HeightOneSpectrum (𝓞 K) → ℕ) (c : ℝ) :
    (constA_KFS_real K S f c : ℂ) = constA_KFS K S f c :=
  Complex.ext rfl (constA_KFS_im K S f c).symm

/-- Casting `constC_KFS_real` to `ℂ` recovers `constC_KFS`. -/
theorem ofReal_constC_KFS_real (K : Type*) [Field K] [NumberField K]
    (S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 K)))
    (f : IsDedekindDomain.HeightOneSpectrum (𝓞 K) → ℕ) (c : ℝ) :
    (constC_KFS_real K S f c : ℂ) = constC_KFS K S f c :=
  Complex.ext rfl (constC_KFS_im K S f c).symm

/-- Relation `constC_KFS_real K S f c = constA_KFS_real K S f c - c⁻¹` in `ℝ`. -/
theorem constC_KFS_real_eq (K : Type*) [Field K] [NumberField K]
    (S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 K)))
    (f : IsDedekindDomain.HeightOneSpectrum (𝓞 K) → ℕ) (c : ℝ) :
    constC_KFS_real K S f c = constA_KFS_real K S f c - c⁻¹ := by
  rw [constC_KFS_real_def, constA_KFS_real_def, constC_KFS_def, Complex.sub_re,
    ← Complex.ofReal_inv, Complex.ofReal_re]

/-- Under `hf_pos` and `HasLinearPrimeGrowth`, `seriesJ K (S : Set _) f c` is analytic at `1`. -/
theorem seriesJ_analyticAt_one (K : Type*) [Field K] [NumberField K]
    (S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 K)))
    (f : IsDedekindDomain.HeightOneSpectrum (𝓞 K) → ℕ) {c δ : ℝ}
    (hf_pos : ∀ p, p ∉ (S : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K))) → 1 ≤ f p)
    (hf_lin : HasLinearPrimeGrowth K S f c δ) :
    AnalyticAt ℂ (seriesJ K (S : Set _) f c) 1 := by
  have hmax : max (1 - δ) 0 < (1 : ℂ).re := by
    simpa using max_lt (sub_lt_self 1 hf_lin.2.1) zero_lt_one
  exact (differentiableOn_seriesJ K (S : Set _) f hf_pos hf_lin).analyticAt
    ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds hmax)

/-- **Double-pole Laurent expansion of `D_{K,f,S}(s)` at `s = 1` (analytic remainder form,
supporting `thm:main`)**: under `hf_pos` and `HasLinearPrimeGrowth`,
`dirichletSeriesDCont K S f c s - ((c : ℂ)⁻¹ / (s - 1)^2 + constA_KFS K S f c / (s - 1))`
agrees on a punctured neighborhood `𝓝[≠] 1` with a function analytic at `1`. -/
theorem prop_polestructure_analyticAt (K : Type*) [Field K] [NumberField K]
    (S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 K)))
    (f : IsDedekindDomain.HeightOneSpectrum (𝓞 K) → ℕ) {c δ : ℝ}
    (hf_pos : ∀ p, p ∉ (S : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K))) → 1 ≤ f p)
    (hf_lin : HasLinearPrimeGrowth K S f c δ) :
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g 1 ∧
      ∀ᶠ s in 𝓝[≠] (1 : ℂ),
        dirichletSeriesDCont K S f c s -
          ((c : ℂ)⁻¹ / (s - 1) ^ 2 + constA_KFS K S f c / (s - 1)) = g s := by
  obtain ⟨hR_ana, hR_ev⟩ := lem_zKSlogder_analyticAt K S
  have hJ_ana : AnalyticAt ℂ (seriesJ K (S : Set _) f c) 1 :=
    seriesJ_analyticAt_one K S f hf_pos hf_lin
  have hζ₀_ana : AnalyticAt ℂ riemannZeta₀ 1 := differentiable_riemannZeta₀.analyticAt 1
  have hcc : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hf_lin.1.ne'
  let fc : ℂ → ℂ := fun s ↦ (c : ℂ) ^ (-s)
  have hfc_diff : Differentiable ℂ fc := differentiable_id.neg.const_cpow (Or.inl hcc)
  have hfc_ana : AnalyticAt ℂ fc 1 := hfc_diff.analyticAt 1
  have hfc_one : fc 1 = (c : ℂ)⁻¹ := by
    dsimp [fc]
    rw [Complex.cpow_neg, Complex.cpow_one]
  have hfc_deriv : deriv fc 1 = -(c : ℂ)⁻¹ * (Real.log c : ℂ) := by
    have hd : HasDerivAt fc ((c : ℂ) ^ (-(1 : ℂ)) * Complex.log (c : ℂ) * (-1)) 1 :=
      (hasDerivAt_id (1 : ℂ)).neg.const_cpow (Or.inl hcc)
    rw [hd.deriv, Complex.cpow_neg, Complex.cpow_one, Complex.ofReal_log hf_lin.1.le]
    ring
  let gK : ℂ → ℂ := dslope (dedekindZetaSRegLogDeriv K S) 1
  let gJ : ℂ → ℂ := dslope (seriesJ K (S : Set _) f c) 1
  let gζ : ℂ → ℂ := dslope riemannZeta₀ 1
  let gc : ℂ → ℂ := dslope (dslope fc 1) 1
  have hgK_ana : AnalyticAt ℂ gK 1 := hR_ana.dslope 1
  have hgJ_ana : AnalyticAt ℂ gJ 1 := hJ_ana.dslope 1
  have hgζ_ana : AnalyticAt ℂ gζ 1 := hζ₀_ana.dslope 1
  have hgc_ana : AnalyticAt ℂ gc 1 := (hfc_ana.dslope 1).dslope 1
  let B_KFS : ℂ :=
    (c : ℂ)⁻¹ * (dedekindZetaSRegLogDeriv K S 1 - (Real.log c : ℂ)) +
      seriesJ K (S : Set _) f c 1
  let H₁ : ℂ → ℂ := fun s ↦
    (c : ℂ)⁻¹ * gK s - (c : ℂ)⁻¹ * (Real.log c : ℂ) * dedekindZetaSRegLogDeriv K S s +
      gc s + (s - 1) * gc s * dedekindZetaSRegLogDeriv K S s + gJ s
  let gD : ℂ → ℂ := fun s ↦
    H₁ s + (Real.eulerMascheroniConstant : ℂ) * B_KFS + (c : ℂ)⁻¹ * gζ s +
      (s - 1) * ((Real.eulerMascheroniConstant : ℂ) * H₁ s + gζ s * B_KFS) +
      (s - 1) ^ 2 * gζ s * H₁ s
  have hH₁_ana : AnalyticAt ℂ H₁ 1 :=
    ((((analyticAt_const.mul hgK_ana).sub
      ((analyticAt_const.mul analyticAt_const).mul hR_ana)).add hgc_ana).add
      (((analyticAt_id.sub analyticAt_const).mul hgc_ana).mul hR_ana)).add hgJ_ana
  have hgD_ana : AnalyticAt ℂ gD 1 :=
    (((hH₁_ana.add (analyticAt_const.mul analyticAt_const)).add
      (analyticAt_const.mul hgζ_ana)).add
      ((analyticAt_id.sub analyticAt_const).mul
        ((analyticAt_const.mul hH₁_ana).add (hgζ_ana.mul analyticAt_const)))).add
      ((((analyticAt_id.sub analyticAt_const).pow 2).mul hgζ_ana).mul hH₁_ana)
  refine ⟨gD, hgD_ana, ?_⟩
  filter_upwards [hR_ev, self_mem_nhdsWithin] with s hsR hs1
  have hs1' : s ≠ 1 := hs1
  have hw_ne : s - 1 ≠ 0 := sub_ne_zero.mpr hs1'
  have hR_exp : dedekindZetaSRegLogDeriv K S s =
      dedekindZetaSRegLogDeriv K S 1 + (s - 1) * gK s := by
    have := sub_smul_dslope (dedekindZetaSRegLogDeriv K S) 1 s
    rw [smul_eq_mul] at this
    change (s - 1) * gK s = dedekindZetaSRegLogDeriv K S s - dedekindZetaSRegLogDeriv K S 1 at this
    linear_combination -this
  have hJ_exp : seriesJ K (S : Set _) f c s =
      seriesJ K (S : Set _) f c 1 + (s - 1) * gJ s := by
    have := sub_smul_dslope (seriesJ K (S : Set _) f c) 1 s
    rw [smul_eq_mul] at this
    change (s - 1) * gJ s = seriesJ K (S : Set _) f c s - seriesJ K (S : Set _) f c 1 at this
    linear_combination -this
  have hζ_exp : riemannZeta s =
      (s - 1)⁻¹ + (Real.eulerMascheroniConstant : ℂ) + (s - 1) * gζ s := by
    have h1 := riemannZeta_eq_inv_sub_add hs1'
    have h2 := sub_smul_dslope riemannZeta₀ 1 s
    rw [smul_eq_mul, riemannZeta₀_one] at h2
    change (s - 1) * gζ s = riemannZeta₀ s - (Real.eulerMascheroniConstant : ℂ) at h2
    linear_combination h1 - h2
  have hfc_exp : (c : ℂ) ^ (-s) =
      (c : ℂ)⁻¹ - (c : ℂ)⁻¹ * (Real.log c : ℂ) * (s - 1) + (s - 1) ^ 2 * gc s := by
    have h1 := sub_smul_dslope fc 1 s
    have h2 := sub_smul_dslope (dslope fc 1) 1 s
    rw [smul_eq_mul, hfc_one] at h1
    rw [smul_eq_mul, dslope_same, hfc_deriv] at h2
    change (s - 1) * dslope fc 1 s = fc s - (c : ℂ)⁻¹ at h1
    change (s - 1) * gc s = dslope fc 1 s - -(c : ℂ)⁻¹ * (Real.log c : ℂ) at h2
    have hfc_s : fc s = (c : ℂ) ^ (-s) := rfl
    linear_combination -hfc_s - h1 - (s - 1) * h2
  have hA_eq : constA_KFS K S f c = B_KFS + (c : ℂ)⁻¹ * (Real.eulerMascheroniConstant : ℂ) := by
    rw [constA_KFS_def]
    dsimp only [B_KFS]
    ring
  rw [dirichletSeriesDCont_def, hsR, hζ_exp, hfc_exp, hJ_exp, hA_eq]
  dsimp only [gD, H₁, B_KFS]
  rw [hR_exp]
  field_simp [hw_ne]
  ring

/-- **Double-pole Laurent expansion of `D_{K,f,S}(s)` at `s = 1` (supporting `thm:main`)**:
`D_{K,f,S}(s)` has a double pole at `s = 1`, with
`D_{K,f,S}(s) - ((1/c)/(s - 1)² + A_{K,f,S}/(s - 1)) = O(1)` as `s → 1`. -/
theorem prop_polestructure (K : Type*) [Field K] [NumberField K]
    (S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 K)))
    (f : IsDedekindDomain.HeightOneSpectrum (𝓞 K) → ℕ) {c δ : ℝ}
    (hf_pos : ∀ p, p ∉ (S : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K))) → 1 ≤ f p)
    (hf_lin : HasLinearPrimeGrowth K S f c δ) :
    (fun s : ℂ ↦ dirichletSeriesDCont K S f c s -
      ((c : ℂ)⁻¹ / (s - 1) ^ 2 + constA_KFS K S f c / (s - 1))) =O[𝓝[≠] (1 : ℂ)]
        (fun _ ↦ (1 : ℝ)) := by
  obtain ⟨g, hg_ana, hg_ev⟩ := prop_polestructure_analyticAt K S f hf_pos hf_lin
  exact ((hg_ana.continuousAt.isBigO_one ℝ).mono nhdsWithin_le_nhds).congr'
    (EventuallyEq.symm hg_ev) EventuallyEq.rfl

/-- Half-plane version of `prop_polestructure` for the Dirichlet series `dirichletSeriesD` on
`𝓝[{s : ℂ | 1 < s.re}] 1`. -/
theorem prop_polestructure_dirichletSeriesD (K : Type*) [Field K] [NumberField K]
    (S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 K)))
    (f : IsDedekindDomain.HeightOneSpectrum (𝓞 K) → ℕ) {c δ : ℝ}
    (hf_pos : ∀ p, p ∉ (S : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K))) → 1 ≤ f p)
    (hf_sub : HasFiniteSublevel K (S : Set _) f)
    (hf_lin : HasLinearPrimeGrowth K S f c δ) :
    (fun s : ℂ ↦ dirichletSeriesD K (S : Set _) f hf_pos hf_sub s -
      ((c : ℂ)⁻¹ / (s - 1) ^ 2 + constA_KFS K S f c / (s - 1))) =O[𝓝[{s : ℂ | 1 < s.re}] 1]
        (fun _ ↦ (1 : ℝ)) := by
  have hle : 𝓝[{s : ℂ | 1 < s.re}] (1 : ℂ) ≤ 𝓝[≠] (1 : ℂ) :=
    nhdsWithin_mono _ fun z hz ↦ by
      rw [Set.mem_ofPred_eq] at hz
      intro h
      subst h
      norm_num at hz
  refine ((prop_polestructure K S f hf_pos hf_lin).mono hle).congr' ?_ EventuallyEq.rfl
  filter_upwards [self_mem_nhdsWithin] with s hs
  rw [dirichletSeriesDCont_eq_dirichletSeriesD K S f hf_pos hf_sub hf_lin hs]

/-- Real right-limit double-pole bound `D_{K,f,S}(b) = O((b - 1)^{-2})` as `b → 1⁺`, used in
the Perron truncation estimate. -/
theorem dirichletSeriesD_isBigO_inv_sub_sq_nhdsGT (K : Type*) [Field K] [NumberField K]
    (S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 K)))
    (f : IsDedekindDomain.HeightOneSpectrum (𝓞 K) → ℕ) {c δ : ℝ}
    (hf_pos : ∀ p, p ∉ (S : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K))) → 1 ≤ f p)
    (hf_sub : HasFiniteSublevel K (S : Set _) f)
    (hf_lin : HasLinearPrimeGrowth K S f c δ) :
    (fun b : ℝ ↦ dirichletSeriesD K (S : Set _) f hf_pos hf_sub (b : ℂ)) =O[𝓝[>] (1 : ℝ)]
      (fun b : ℝ ↦ (b - 1) ^ (-2 : ℤ)) := by
  have htend : Tendsto (fun b : ℝ ↦ (b : ℂ)) (𝓝[>] (1 : ℝ)) (𝓝[≠] (1 : ℂ)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (Complex.continuous_ofReal.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) ?_
    filter_upwards [self_mem_nhdsWithin] with b (hb : 1 < b)
    rw [Set.mem_compl_singleton_iff, ← Complex.ofReal_one, Ne, Complex.ofReal_inj]
    exact hb.ne'
  have hrem : (fun b : ℝ ↦ dirichletSeriesD K (S : Set _) f hf_pos hf_sub (b : ℂ) -
      ((c : ℂ)⁻¹ / ((b : ℂ) - 1) ^ 2 + constA_KFS K S f c / ((b : ℂ) - 1))) =O[𝓝[>] (1 : ℝ)]
        (fun _ ↦ (1 : ℝ)) := by
    refine ((prop_polestructure K S f hf_pos hf_lin).comp_tendsto htend).congr' ?_
      EventuallyEq.rfl
    filter_upwards [self_mem_nhdsWithin] with b (hb : 1 < b)
    simp only [Function.comp_apply]
    rw [dirichletSeriesDCont_eq_dirichletSeriesD K S f hf_pos hf_sub hf_lin (by simpa using hb)]
  have h1_le : (fun _ : ℝ ↦ (1 : ℝ)) =O[𝓝[>] (1 : ℝ)] (fun b : ℝ ↦ (b - 1) ^ (-2 : ℤ)) := by
    refine Asymptotics.IsBigO.of_bound 1 ?_
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (1 : ℝ) < 2)] with b ⟨hb1, hb2⟩
    have hpos : 0 < b - 1 := sub_pos.mpr hb1
    have hle1 : (b - 1) ^ 2 ≤ 1 := by nlinarith
    rw [norm_one, one_mul, Real.norm_of_nonneg (zpow_nonneg hpos.le _), zpow_neg, zpow_two, ← sq]
    exact one_le_inv_iff₀.mpr ⟨sq_pos_of_pos hpos, hle1⟩
  have h2_le : (fun b : ℝ ↦ (c : ℂ)⁻¹ / ((b : ℂ) - 1) ^ 2) =O[𝓝[>] (1 : ℝ)]
      (fun b : ℝ ↦ (b - 1) ^ (-2 : ℤ)) := by
    refine Asymptotics.IsBigO.of_bound ‖(c : ℂ)⁻¹‖ ?_
    filter_upwards [self_mem_nhdsWithin] with b (hb : 1 < b)
    have hpos : 0 < b - 1 := sub_pos.mpr hb
    have hcast : ((b : ℂ) - 1) ^ 2 = (((b - 1) ^ 2 : ℝ) : ℂ) := by push_cast; rfl
    rw [norm_div, hcast, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _),
      Real.norm_of_nonneg (zpow_nonneg hpos.le _), div_eq_mul_inv, zpow_neg, zpow_two, ← sq]
  have h1_term : (fun b : ℝ ↦ constA_KFS K S f c / ((b : ℂ) - 1)) =O[𝓝[>] (1 : ℝ)]
      (fun b : ℝ ↦ (b - 1) ^ (-2 : ℤ)) := by
    refine Asymptotics.IsBigO.of_bound ‖constA_KFS K S f c‖ ?_
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (1 : ℝ) < 2)] with b ⟨hb1, hb2⟩
    have hpos : 0 < b - 1 := sub_pos.mpr hb1
    have hcast : ((b : ℂ) - 1) = (((b - 1 : ℝ) : ℂ)) := by push_cast; rfl
    rw [norm_div, hcast, Complex.norm_real, Real.norm_of_nonneg hpos.le,
      Real.norm_of_nonneg (zpow_nonneg hpos.le _), div_eq_mul_inv, zpow_neg, zpow_two, ← sq,
      inv_eq_one_div, inv_eq_one_div]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    have hsq : (b - 1) ^ 2 ≤ b - 1 := by nlinarith
    exact one_div_le_one_div_of_le (sq_pos_of_pos hpos) hsq
  have hmain := (hrem.trans h1_le).add (h2_le.add h1_term)
  refine hmain.congr' ?_ EventuallyEq.rfl
  filter_upwards with b
  ring

/-- The residue of `D_{K,f,S}(s) * (x^s / s)` at `s = 1`, equal to
`(1 / c) * x * log x + C_{K,f,S} * x`. -/
@[expose] noncomputable def residueAtOne (K : Type*) [Field K] [NumberField K]
    (S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 K)))
    (f : IsDedekindDomain.HeightOneSpectrum (𝓞 K) → ℕ) (c x : ℝ) : ℂ :=
  (1 / (c : ℂ)) * (x : ℂ) * (Real.log x : ℂ) + constC_KFS K S f c * (x : ℂ)

/-- Definitional unfolding of `residueAtOne`. -/
theorem residueAtOne_def (K : Type*) [Field K] [NumberField K]
    (S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 K)))
    (f : IsDedekindDomain.HeightOneSpectrum (𝓞 K) → ℕ) (c x : ℝ) :
    residueAtOne K S f c x =
      (1 / (c : ℂ)) * (x : ℂ) * (Real.log x : ℂ) + constC_KFS K S f c * (x : ℂ) :=
  rfl

/-- Real value of `residueAtOne`: `(1 / c) * x * log x + C_{K,f,S} * x`. -/
@[expose] noncomputable def residueAtOne_real (K : Type*) [Field K] [NumberField K]
    (S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 K)))
    (f : IsDedekindDomain.HeightOneSpectrum (𝓞 K) → ℕ) (c x : ℝ) : ℝ :=
  c⁻¹ * x * Real.log x + constC_KFS_real K S f c * x

/-- Definitional unfolding of `residueAtOne_real`. -/
theorem residueAtOne_real_def (K : Type*) [Field K] [NumberField K]
    (S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 K)))
    (f : IsDedekindDomain.HeightOneSpectrum (𝓞 K) → ℕ) (c x : ℝ) :
    residueAtOne_real K S f c x = c⁻¹ * x * Real.log x + constC_KFS_real K S f c * x :=
  rfl

/-- `residueAtOne K S f c x` is real (`im = 0`). -/
theorem residueAtOne_im (K : Type*) [Field K] [NumberField K]
    (S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 K)))
    (f : IsDedekindDomain.HeightOneSpectrum (𝓞 K) → ℕ) (c x : ℝ) :
    (residueAtOne K S f c x).im = 0 := by
  have hC := ofReal_constC_KFS_real K S f c
  rw [residueAtOne_def, ← hC, one_div]
  norm_cast

/-- Casting `residueAtOne_real` to `ℂ` recovers `residueAtOne`. -/
theorem ofReal_residueAtOne_real (K : Type*) [Field K] [NumberField K]
    (S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 K)))
    (f : IsDedekindDomain.HeightOneSpectrum (𝓞 K) → ℕ) (c x : ℝ) :
    (residueAtOne_real K S f c x : ℂ) = residueAtOne K S f c x := by
  rw [residueAtOne_real_def, residueAtOne_def, ← ofReal_constC_KFS_real K S f c, one_div]
  push_cast
  rfl

/-- **Residue of `D_{K,f,S}(s) * (x^s / s)` at `s = 1` (analytic remainder form, supporting
`thm:main`)**: for `0 < x`,
`D_{K,f,S}(s) * (x^s / s) - ((1/c) x / (s - 1)² + residueAtOne K S f c x / (s - 1))`
agrees on `𝓝[≠] 1` with a function analytic at `1`. -/
theorem cor_residue_analyticAt (K : Type*) [Field K] [NumberField K]
    (S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 K)))
    (f : IsDedekindDomain.HeightOneSpectrum (𝓞 K) → ℕ) {c δ : ℝ}
    (hf_pos : ∀ p, p ∉ (S : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K))) → 1 ≤ f p)
    (hf_lin : HasLinearPrimeGrowth K S f c δ) {x : ℝ} (hx : 0 < x) :
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g 1 ∧
      ∀ᶠ s in 𝓝[≠] (1 : ℂ),
        dirichletSeriesDCont K S f c s * ((x : ℂ) ^ s / s) -
          ((1 / (c : ℂ)) * (x : ℂ) / (s - 1) ^ 2 + residueAtOne K S f c x / (s - 1)) = g s := by
  obtain ⟨gD, hgD_ana, hgD_ev⟩ := prop_polestructure_analyticAt K S f hf_pos hf_lin
  have hx0 : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
  let φ : ℂ → ℂ := fun s ↦ (x : ℂ) ^ s / s
  have hpow_diff : Differentiable ℂ (fun s : ℂ ↦ (x : ℂ) ^ s) :=
    differentiable_id.const_cpow (Or.inl hx0)
  have hφ_ana : AnalyticAt ℂ φ 1 :=
    (hpow_diff.analyticAt 1).div (analyticAt_id) one_ne_zero
  have hφ_one : φ 1 = (x : ℂ) := by
    dsimp [φ]
    rw [Complex.cpow_one, div_one]
  have hφ_deriv : deriv φ 1 = (x : ℂ) * (Real.log x : ℂ) - (x : ℂ) := by
    have hpow_d : HasDerivAt (fun s : ℂ ↦ (x : ℂ) ^ s)
        ((x : ℂ) ^ (1 : ℂ) * Complex.log (x : ℂ) * 1) 1 :=
      (hasDerivAt_id (1 : ℂ)).const_cpow (Or.inl hx0)
    have hd : HasDerivAt φ
        ((((x : ℂ) ^ (1 : ℂ) * Complex.log (x : ℂ) * 1) * 1 - (x : ℂ) ^ (1 : ℂ) * 1) /
          (1 : ℂ) ^ 2) 1 :=
      hpow_d.div (hasDerivAt_id (1 : ℂ)) one_ne_zero
    rw [hd.deriv, Complex.cpow_one, Complex.ofReal_log hx.le]
    ring
  let φ₂ : ℂ → ℂ := dslope (dslope φ 1) 1
  have hφ₂_ana : AnalyticAt ℂ φ₂ 1 := (hφ_ana.dslope 1).dslope 1
  let L₁ : ℂ := (x : ℂ) * (Real.log x : ℂ) - (x : ℂ)
  let gR : ℂ → ℂ := fun s ↦
    (c : ℂ)⁻¹ * φ₂ s + constA_KFS K S f c * L₁ + gD s * (x : ℂ) +
      (s - 1) * (constA_KFS K S f c * φ₂ s + gD s * L₁) +
      (s - 1) ^ 2 * gD s * φ₂ s
  have hgR_ana : AnalyticAt ℂ gR 1 :=
    ((((analyticAt_const.mul hφ₂_ana).add analyticAt_const).add
      (hgD_ana.mul analyticAt_const)).add
      ((analyticAt_id.sub analyticAt_const).mul
        ((analyticAt_const.mul hφ₂_ana).add (hgD_ana.mul analyticAt_const)))).add
      ((((analyticAt_id.sub analyticAt_const).pow 2).mul hgD_ana).mul hφ₂_ana)
  refine ⟨gR, hgR_ana, ?_⟩
  filter_upwards [hgD_ev, self_mem_nhdsWithin] with s hsD hs1
  have hs1' : s ≠ 1 := hs1
  have hw_ne : s - 1 ≠ 0 := sub_ne_zero.mpr hs1'
  have hD_exp : dirichletSeriesDCont K S f c s =
      (c : ℂ)⁻¹ / (s - 1) ^ 2 + constA_KFS K S f c / (s - 1) + gD s :=
    sub_eq_iff_eq_add'.mp hsD
  have hφ_exp : (x : ℂ) ^ s / s = (x : ℂ) + (s - 1) * L₁ + (s - 1) ^ 2 * φ₂ s := by
    have h1 := sub_smul_dslope φ 1 s
    have h2 := sub_smul_dslope (dslope φ 1) 1 s
    rw [smul_eq_mul, hφ_one] at h1
    rw [smul_eq_mul, dslope_same, hφ_deriv] at h2
    change (s - 1) * dslope φ 1 s = φ s - (x : ℂ) at h1
    change (s - 1) * φ₂ s = dslope φ 1 s - L₁ at h2
    have hφ_s : φ s = (x : ℂ) ^ s / s := rfl
    linear_combination -hφ_s - h1 - (s - 1) * h2
  rw [hD_exp, hφ_exp, residueAtOne_def, constC_KFS_def]
  dsimp only [gR, L₁]
  field_simp [hw_ne]
  ring

/-- **Residue of `D_{K,f,S}(s) * (x^s / s)` at `s = 1` (supporting `thm:main`)**: for `0 < x`,
the residue of `D_{K,f,S}(s) * (x^s / s)` at `s = 1` is `(1/c) x log x + C_{K,f,S} x`, i.e.
`D_{K,f,S}(s) * (x^s / s) - ((1/c) x / (s - 1)² + residueAtOne K S f c x / (s - 1)) = O(1)`
as `s → 1`. -/
theorem cor_residue (K : Type*) [Field K] [NumberField K]
    (S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 K)))
    (f : IsDedekindDomain.HeightOneSpectrum (𝓞 K) → ℕ) {c δ : ℝ}
    (hf_pos : ∀ p, p ∉ (S : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K))) → 1 ≤ f p)
    (hf_lin : HasLinearPrimeGrowth K S f c δ) {x : ℝ} (hx : 0 < x) :
    (fun s : ℂ ↦ dirichletSeriesDCont K S f c s * ((x : ℂ) ^ s / s) -
      ((1 / (c : ℂ)) * (x : ℂ) / (s - 1) ^ 2 +
        residueAtOne K S f c x / (s - 1))) =O[𝓝[≠] (1 : ℂ)] (fun _ ↦ (1 : ℝ)) := by
  obtain ⟨g, hg_ana, hg_ev⟩ := cor_residue_analyticAt K S f hf_pos hf_lin hx
  exact ((hg_ana.continuousAt.isBigO_one ℝ).mono nhdsWithin_le_nhds).congr'
    (EventuallyEq.symm hg_ev) EventuallyEq.rfl

/-- Punctured-neighborhood limit of the regular part of `D_{K,f,S}(s) * (x^s / s)` at `s = 1`. -/
theorem cor_residue_tendsto (K : Type*) [Field K] [NumberField K]
    (S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 K)))
    (f : IsDedekindDomain.HeightOneSpectrum (𝓞 K) → ℕ) {c δ : ℝ}
    (hf_pos : ∀ p, p ∉ (S : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K))) → 1 ≤ f p)
    (hf_lin : HasLinearPrimeGrowth K S f c δ) {x : ℝ} (hx : 0 < x) :
    ∃ L : ℂ, Tendsto
      (fun s : ℂ ↦ dirichletSeriesDCont K S f c s * ((x : ℂ) ^ s / s) -
        ((1 / (c : ℂ)) * (x : ℂ) / (s - 1) ^ 2 + residueAtOne K S f c x / (s - 1)))
      (𝓝[≠] (1 : ℂ)) (𝓝 L) := by
  obtain ⟨g, hg_ana, hg_ev⟩ := cor_residue_analyticAt K S f hf_pos hf_lin hx
  exact ⟨g 1, (hg_ana.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr'
    (EventuallyEq.symm hg_ev)⟩

/-! ### Double-pole rectangle residue helpers -/

/-- The rectangle boundary integral of `((u - p) ^ 2)⁻¹` around any point `p` strictly inside the
rectangle vanishes identically (since `-(u - p)⁻¹` is a global primitive on `ℂ \ {p}`). -/
theorem integral_boundary_rect_inv_sub_sq {z w p : ℂ}
    (hp : p ∈ Set.Ioo z.re w.re ×ℂ Set.Ioo z.im w.im) :
    (∫ x : ℝ in z.re..w.re, (((x : ℂ) + (z.im : ℂ) * I - p) ^ 2)⁻¹) -
      (∫ x : ℝ in z.re..w.re, (((x : ℂ) + (w.im : ℂ) * I - p) ^ 2)⁻¹) +
      I * (∫ y : ℝ in z.im..w.im, (((w.re : ℂ) + (y : ℂ) * I - p) ^ 2)⁻¹) -
      I * (∫ y : ℝ in z.im..w.im, (((z.re : ℂ) + (y : ℂ) * I - p) ^ 2)⁻¹) = 0 := by
  have hderiv_horiz : ∀ {y₀ : ℝ} (hy₀ : y₀ ≠ p.im) (x : ℝ),
      HasDerivAt (fun t : ℝ ↦ -(((t : ℂ) + (y₀ : ℂ) * I - p)⁻¹))
        ((((x : ℂ) + (y₀ : ℂ) * I - p) ^ 2)⁻¹) x := by
    intro y₀ hy₀ x
    have hlin : HasDerivAt (fun t : ℝ ↦ (t : ℂ) + (y₀ : ℂ) * I - p) 1 x := by
      simpa using ((Complex.ofRealCLM.hasDerivAt (x := x)).add_const ((y₀ : ℂ) * I)).sub_const p
    have hne : (x : ℂ) + (y₀ : ℂ) * I - p ≠ 0 := fun h ↦
      hy₀ (by simpa [sub_eq_zero] using congrArg Complex.im h)
    exact (hlin.inv hne).fun_neg.congr_deriv (by ring)
  have hderiv_vert : ∀ {x₀ : ℝ} (hx₀ : x₀ ≠ p.re) (y : ℝ),
      HasDerivAt (fun t : ℝ ↦ -(((x₀ : ℂ) + (t : ℂ) * I - p)⁻¹))
        (I * (((x₀ : ℂ) + (y : ℂ) * I - p) ^ 2)⁻¹) y := by
    intro x₀ hx₀ y
    have hlin : HasDerivAt (fun t : ℝ ↦ (x₀ : ℂ) + (t : ℂ) * I - p) I y := by
      simpa using (((Complex.ofRealCLM.hasDerivAt (x := y)).mul_const I).const_add
        (x₀ : ℂ)).sub_const p
    have hne : (x₀ : ℂ) + (y : ℂ) * I - p ≠ 0 := fun h ↦
      hx₀ (by simpa [sub_eq_zero] using congrArg Complex.re h)
    refine (hlin.inv hne).fun_neg.congr_deriv ?_
    ring
  have hint_h : ∀ {y₀ : ℝ}, y₀ ≠ p.im →
      IntervalIntegrable (fun x : ℝ ↦ (((x : ℂ) + (y₀ : ℂ) * I - p) ^ 2)⁻¹) volume z.re w.re :=
    fun {y₀} hy₀ ↦
      ((((Complex.continuous_ofReal.add continuous_const).sub continuous_const).pow 2).inv₀
        fun x hx ↦ by
          have h0 : (x : ℂ) + (y₀ : ℂ) * I - p = 0 := by simpa using hx
          exact hy₀ (by simpa [sub_eq_zero] using congrArg Complex.im h0)
      ).continuousOn.intervalIntegrable
  have hint_v : ∀ {x₀ : ℝ}, x₀ ≠ p.re →
      IntervalIntegrable (fun y : ℝ ↦ I * (((x₀ : ℂ) + (y : ℂ) * I - p) ^ 2)⁻¹)
        volume z.im w.im :=
    fun {x₀} hx₀ ↦
      (continuous_const.mul
        ((((continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).sub
          continuous_const).pow 2).inv₀ fun y hy ↦ by
            have h0 : (x₀ : ℂ) + (y : ℂ) * I - p = 0 := by simpa using hy
            exact hx₀ (by simpa [sub_eq_zero] using congrArg Complex.re h0)
      )).continuousOn.intervalIntegrable
  rw [← intervalIntegral.integral_const_mul I
        (f := fun y : ℝ ↦ (((w.re : ℂ) + (y : ℂ) * I - p) ^ 2)⁻¹),
    ← intervalIntegral.integral_const_mul I
        (f := fun y : ℝ ↦ (((z.re : ℂ) + (y : ℂ) * I - p) ^ 2)⁻¹),
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hderiv_horiz hp.2.1.ne x)
      (hint_h hp.2.1.ne),
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hderiv_horiz hp.2.2.ne' x)
      (hint_h hp.2.2.ne'),
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ ↦ hderiv_vert hp.1.2.ne' y)
      (hint_v hp.1.2.ne'),
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ ↦ hderiv_vert hp.1.1.ne y)
      (hint_v hp.1.1.ne)]
  ring

private lemma rect_edge_integrable_of_diff {f : ℂ → ℂ} {z w p : ℂ}
    (hp : p ∈ Set.Ioo z.re w.re ×ℂ Set.Ioo z.im w.im)
    (hdiff : ∀ u ∈ Complex.Rectangle z w, u ≠ p → DifferentiableAt ℂ f u) :
    (∀ y₀ ∈ ({z.im, w.im} : Set ℝ),
      IntervalIntegrable (fun x : ℝ ↦ f ((x : ℂ) + (y₀ : ℂ) * I)) volume z.re w.re) ∧
    (∀ x₀ ∈ ({z.re, w.re} : Set ℝ),
      IntervalIntegrable (fun y : ℝ ↦ f ((x₀ : ℂ) + (y : ℂ) * I)) volume z.im w.im) := by
  constructor
  · intro y₀ hy₀
    have hy₀_mem : y₀ ∈ Set.uIcc z.im w.im := by
      rcases hy₀ with rfl | rfl
      · exact Set.left_mem_uIcc
      · exact Set.right_mem_uIcc
    have hy₀_ne : y₀ ≠ p.im := by
      rcases hy₀ with rfl | rfl
      · exact hp.2.1.ne
      · exact hp.2.2.ne'
    refine ContinuousOn.intervalIntegrable ?_
    intro x hx
    have hx_mem : (x : ℂ) + (y₀ : ℂ) * I ∈ Complex.Rectangle z w :=
      ⟨by simpa using hx, by simpa using hy₀_mem⟩
    have hne : (x : ℂ) + (y₀ : ℂ) * I ≠ p := fun h ↦
      hy₀_ne (by simpa using congrArg Complex.im h)
    refine ContinuousAt.continuousWithinAt ?_
    exact (hdiff _ hx_mem hne).continuousAt.comp
      (f := fun t : ℝ ↦ (t : ℂ) + (y₀ : ℂ) * I) (by fun_prop)
  · intro x₀ hx₀
    have hx₀_mem : x₀ ∈ Set.uIcc z.re w.re := by
      rcases hx₀ with rfl | rfl
      · exact Set.left_mem_uIcc
      · exact Set.right_mem_uIcc
    have hx₀_ne : x₀ ≠ p.re := by
      rcases hx₀ with rfl | rfl
      · exact hp.1.1.ne
      · exact hp.1.2.ne'
    refine ContinuousOn.intervalIntegrable ?_
    intro y hy
    have hy_mem : (x₀ : ℂ) + (y : ℂ) * I ∈ Complex.Rectangle z w :=
      ⟨by simpa using hx₀_mem, by simpa using hy⟩
    have hne : (x₀ : ℂ) + (y : ℂ) * I ≠ p := fun h ↦
      hx₀_ne (by simpa using congrArg Complex.re h)
    refine ContinuousAt.continuousWithinAt ?_
    exact (hdiff _ hy_mem hne).continuousAt.comp
      (f := fun t : ℝ ↦ (x₀ : ℂ) + (t : ℂ) * I) (by fun_prop)

/-- Rectangle residue theorem for a double pole `p` strictly inside the rectangle: if `f` is
holomorphic on `Complex.Rectangle z w` except at `p`, and
`f(u) - (a₂ / (u - p)² + a₁ / (u - p))` has a finite limit `L` as `u → p`, then the
counterclockwise boundary integral of `f` equals `2 * π * I * a₁`. -/
theorem integral_boundary_rect_eq_of_double_pole {f : ℂ → ℂ} {z w p a₂ a₁ L : ℂ}
    (hp : p ∈ Set.Ioo z.re w.re ×ℂ Set.Ioo z.im w.im)
    (hdiff : ∀ u ∈ Complex.Rectangle z w, u ≠ p → DifferentiableAt ℂ f u)
    (htend : Tendsto (fun u ↦ f u - (a₂ / (u - p) ^ 2 + a₁ / (u - p))) (𝓝[≠] p) (𝓝 L)) :
    (∫ x : ℝ in z.re..w.re, f ((x : ℂ) + (z.im : ℂ) * I)) -
      (∫ x : ℝ in z.re..w.re, f ((x : ℂ) + (w.im : ℂ) * I)) +
      I * (∫ y : ℝ in z.im..w.im, f ((w.re : ℂ) + (y : ℂ) * I)) -
      I * (∫ y : ℝ in z.im..w.im, f ((z.re : ℂ) + (y : ℂ) * I)) =
      2 * (Real.pi : ℂ) * I * a₁ := by
  let f₁ : ℂ → ℂ := fun u ↦ f u - a₂ / (u - p) ^ 2
  have hdiff₁ : ∀ u ∈ Complex.Rectangle z w, u ≠ p → DifferentiableAt ℂ f₁ u := by
    intro u hu hup
    refine (hdiff u hu hup).sub ?_
    exact (differentiableAt_const a₂).div
      ((differentiableAt_id.sub (differentiableAt_const p)).pow 2)
      (pow_ne_zero 2 (sub_ne_zero.mpr hup))
  have htend₁ : Tendsto (fun u ↦ f₁ u - a₁ * (u - p)⁻¹) (𝓝[≠] p) (𝓝 L) := by
    refine htend.congr fun u ↦ ?_
    dsimp only [f₁]
    rw [div_eq_mul_inv]
    ring
  have hsimple := ExplicitPrimeAbundancy.integral_boundary_rect_eq_of_simple_pole
    hp hdiff₁ htend₁
  have hdiff_sq : ∀ u ∈ Complex.Rectangle z w, u ≠ p →
      DifferentiableAt ℂ (fun v ↦ a₂ * ((v - p) ^ 2)⁻¹) u := by
    intro u _ hup
    exact (differentiableAt_const a₂).mul
      (((differentiableAt_id.sub (differentiableAt_const p)).pow 2).inv
        (pow_ne_zero 2 (sub_ne_zero.mpr hup)))
  obtain ⟨hf_h, hf_v⟩ := rect_edge_integrable_of_diff hp hdiff
  obtain ⟨hsq_h, hsq_v⟩ := rect_edge_integrable_of_diff hp hdiff_sq
  have hsplit_h : ∀ y₀ ∈ ({z.im, w.im} : Set ℝ),
      (∫ x : ℝ in z.re..w.re, f₁ ((x : ℂ) + (y₀ : ℂ) * I)) =
        (∫ x : ℝ in z.re..w.re, f ((x : ℂ) + (y₀ : ℂ) * I)) -
          a₂ * (∫ x : ℝ in z.re..w.re, (((x : ℂ) + (y₀ : ℂ) * I - p) ^ 2)⁻¹) := by
    intro y₀ hy₀
    have hcongr : (fun x : ℝ ↦ f₁ ((x : ℂ) + (y₀ : ℂ) * I)) =
        fun x : ℝ ↦ f ((x : ℂ) + (y₀ : ℂ) * I) -
          a₂ * (((x : ℂ) + (y₀ : ℂ) * I - p) ^ 2)⁻¹ := by
      funext x
      simp [f₁, div_eq_mul_inv]
    rw [hcongr, intervalIntegral.integral_sub (hf_h y₀ hy₀) (hsq_h y₀ hy₀),
      intervalIntegral.integral_const_mul]
  have hsplit_v : ∀ x₀ ∈ ({z.re, w.re} : Set ℝ),
      (∫ y : ℝ in z.im..w.im, f₁ ((x₀ : ℂ) + (y : ℂ) * I)) =
        (∫ y : ℝ in z.im..w.im, f ((x₀ : ℂ) + (y : ℂ) * I)) -
          a₂ * (∫ y : ℝ in z.im..w.im, (((x₀ : ℂ) + (y : ℂ) * I - p) ^ 2)⁻¹) := by
    intro x₀ hx₀
    have hcongr : (fun y : ℝ ↦ f₁ ((x₀ : ℂ) + (y : ℂ) * I)) =
        fun y : ℝ ↦ f ((x₀ : ℂ) + (y : ℂ) * I) -
          a₂ * (((x₀ : ℂ) + (y : ℂ) * I - p) ^ 2)⁻¹ := by
      funext y
      simp [f₁, div_eq_mul_inv]
    rw [hcongr, intervalIntegral.integral_sub (hf_v x₀ hx₀) (hsq_v x₀ hx₀),
      intervalIntegral.integral_const_mul]
  rw [hsplit_h z.im (by simp), hsplit_h w.im (by simp),
    hsplit_v w.re (by simp), hsplit_v z.re (by simp)] at hsimple
  have hsq_zero := integral_boundary_rect_inv_sub_sq hp
  linear_combination hsimple + a₂ * hsq_zero

/-- Rectangle residue theorem for a double pole `p` and a distinct simple pole `q` strictly inside
the rectangle (for instance `p = 1` and an exceptional real zero `q = β_K`). -/
theorem integral_boundary_rect_eq_of_double_and_simple_pole {f : ℂ → ℂ} {z w p q a₂ a₁ b₁ Lp Lq : ℂ}
    (hp : p ∈ Set.Ioo z.re w.re ×ℂ Set.Ioo z.im w.im)
    (hq : q ∈ Set.Ioo z.re w.re ×ℂ Set.Ioo z.im w.im)
    (hpq : p ≠ q)
    (hdiff : ∀ u ∈ Complex.Rectangle z w, u ≠ p → u ≠ q → DifferentiableAt ℂ f u)
    (htend_p : Tendsto (fun u ↦ f u - (a₂ / (u - p) ^ 2 + a₁ / (u - p))) (𝓝[≠] p) (𝓝 Lp))
    (htend_q : Tendsto (fun u ↦ f u - b₁ / (u - q)) (𝓝[≠] q) (𝓝 Lq)) :
    (∫ x : ℝ in z.re..w.re, f ((x : ℂ) + (z.im : ℂ) * I)) -
      (∫ x : ℝ in z.re..w.re, f ((x : ℂ) + (w.im : ℂ) * I)) +
      I * (∫ y : ℝ in z.im..w.im, f ((w.re : ℂ) + (y : ℂ) * I)) -
      I * (∫ y : ℝ in z.im..w.im, f ((z.re : ℂ) + (y : ℂ) * I)) =
      2 * (Real.pi : ℂ) * I * (a₁ + b₁) := by
  classical
  have hre_le : z.re ≤ w.re := (hp.1.1.trans hp.1.2).le
  have him_le : z.im ≤ w.im := (hp.2.1.trans hp.2.2).le
  let g : ℂ → ℂ := fun u ↦ if u = q then Lq else f u - b₁ / (u - q)
  have hdiff_g : ∀ u ∈ Complex.Rectangle z w, u ≠ p → DifferentiableAt ℂ g u := by
    intro u hu hup
    by_cases huq : u = q
    · subst huq
      have hopen : IsOpen (Set.Ioo z.re w.re ×ℂ Set.Ioo z.im w.im \ {p}) :=
        (isOpen_Ioo.reProdIm isOpen_Ioo).sdiff isClosed_singleton
      have hu_mem : u ∈ Set.Ioo z.re w.re ×ℂ Set.Ioo z.im w.im \ {p} := ⟨hq, hpq.symm⟩
      have hsub : Set.Ioo z.re w.re ×ℂ Set.Ioo z.im w.im \ {p} ∈ 𝓝 u := hopen.mem_nhds hu_mem
      have hdiffOn_compl :
          DifferentiableOn ℂ g ((Set.Ioo z.re w.re ×ℂ Set.Ioo z.im w.im \ {p}) \ {u}) := by
        intro v hv
        have hv_in : v ∈ Complex.Rectangle z w :=
          ⟨Set.uIcc_of_le hre_le ▸ Set.Ioo_subset_Icc_self hv.1.1.1,
            Set.uIcc_of_le him_le ▸ Set.Ioo_subset_Icc_self hv.1.1.2⟩
        have hvp : v ≠ p := hv.1.2
        have hvu : v ≠ u := hv.2
        have hne_ev : ∀ᶠ t in 𝓝 v, t ≠ u := isOpen_ne.mem_nhds hvu
        have hdv : DifferentiableAt ℂ (fun t ↦ f t - b₁ / (t - u)) v :=
          (hdiff v hv_in hvp hvu).sub
            ((differentiableAt_const b₁).div (differentiableAt_id.sub (differentiableAt_const u))
              (sub_ne_zero.mpr hvu))
        exact (hdv.congr_of_eventuallyEq
          (hne_ev.mono fun t ht ↦ by simp [g, ht])).differentiableWithinAt
      have hcont_at : ContinuousAt g u := by
        rw [← continuousWithinAt_compl_self, ContinuousWithinAt, show g u = Lq by simp [g]]
        exact htend_q.congr' (eventually_nhdsWithin_of_forall fun v hv ↦ by
          have hvu : v ≠ u := Set.mem_compl_singleton_iff.mp hv
          simp [g, hvu])
      have hdiffOn_all :
          DifferentiableOn ℂ g (Set.Ioo z.re w.re ×ℂ Set.Ioo z.im w.im \ {p}) :=
        (Complex.differentiableOn_compl_singleton_and_continuousAt_iff hsub).mp
          ⟨hdiffOn_compl, hcont_at⟩
      exact hdiffOn_all.differentiableAt hsub
    · have hne_ev : ∀ᶠ t in 𝓝 u, t ≠ q := isOpen_ne.mem_nhds huq
      have hdu : DifferentiableAt ℂ (fun t ↦ f t - b₁ / (t - q)) u :=
        (hdiff u hu hup huq).sub
          ((differentiableAt_const b₁).div (differentiableAt_id.sub (differentiableAt_const q))
            (sub_ne_zero.mpr huq))
      exact hdu.congr_of_eventuallyEq (hne_ev.mono fun t ht ↦ by simp [g, ht])
  have htend_g : Tendsto (fun u ↦ g u - (a₂ / (u - p) ^ 2 + a₁ / (u - p))) (𝓝[≠] p)
      (𝓝 (Lp - b₁ / (p - q))) := by
    have hq_ev : ∀ᶠ u in 𝓝[≠] p, u ≠ q :=
      mem_nhdsWithin_of_mem_nhds ((isOpen_compl_singleton (x := q)).mem_nhds hpq)
    have hsub_t : Tendsto (fun u ↦ b₁ / (u - q)) (𝓝[≠] p) (𝓝 (b₁ / (p - q))) :=
      ((continuousAt_const.div (continuousAt_id.sub continuousAt_const)
        (sub_ne_zero.mpr hpq)).tendsto).mono_left nhdsWithin_le_nhds
    refine (htend_p.sub hsub_t).congr' ?_
    filter_upwards [hq_ev] with u huq
    simp only [g, ite_eq_right huq]
    ring
  have hg_int := integral_boundary_rect_eq_of_double_pole hp hdiff_g htend_g
  have hinv_q := ExplicitPrimeAbundancy.integral_boundary_rect_inv_sub hq
  have hdiff_q : ∀ u ∈ Complex.Rectangle z w, u ≠ q →
      DifferentiableAt ℂ (fun v ↦ b₁ * (v - q)⁻¹) u := fun u _ huq ↦
    (differentiableAt_const b₁).mul
      ((differentiableAt_id.sub (differentiableAt_const q)).inv (sub_ne_zero.mpr huq))
  obtain ⟨hg_h, hg_v⟩ := rect_edge_integrable_of_diff hp hdiff_g
  obtain ⟨hq_h, hq_v⟩ := rect_edge_integrable_of_diff hq hdiff_q
  have hsplit_h : ∀ y₀ ∈ ({z.im, w.im} : Set ℝ),
      (∫ x : ℝ in z.re..w.re, f ((x : ℂ) + (y₀ : ℂ) * I)) =
        (∫ x : ℝ in z.re..w.re, g ((x : ℂ) + (y₀ : ℂ) * I)) +
          b₁ * (∫ x : ℝ in z.re..w.re, ((x : ℂ) + (y₀ : ℂ) * I - q)⁻¹) := by
    intro y₀ hy₀
    have hy₀_ne : y₀ ≠ q.im := by
      rcases hy₀ with rfl | rfl
      · exact hq.2.1.ne
      · exact hq.2.2.ne'
    have hcongr : (fun x : ℝ ↦ f ((x : ℂ) + (y₀ : ℂ) * I)) =
        fun x : ℝ ↦ g ((x : ℂ) + (y₀ : ℂ) * I) +
          b₁ * ((x : ℂ) + (y₀ : ℂ) * I - q)⁻¹ := by
      funext x
      have hne : (x : ℂ) + (y₀ : ℂ) * I ≠ q := fun h ↦
        hy₀_ne (by simpa using congrArg Complex.im h)
      simp [g, hne, div_eq_mul_inv]
    rw [hcongr, intervalIntegral.integral_add (hg_h y₀ hy₀) (hq_h y₀ hy₀),
      intervalIntegral.integral_const_mul]
  have hsplit_v : ∀ x₀ ∈ ({z.re, w.re} : Set ℝ),
      (∫ y : ℝ in z.im..w.im, f ((x₀ : ℂ) + (y : ℂ) * I)) =
        (∫ y : ℝ in z.im..w.im, g ((x₀ : ℂ) + (y : ℂ) * I)) +
          b₁ * (∫ y : ℝ in z.im..w.im, ((x₀ : ℂ) + (y : ℂ) * I - q)⁻¹) := by
    intro x₀ hx₀
    have hx₀_ne : x₀ ≠ q.re := by
      rcases hx₀ with rfl | rfl
      · exact hq.1.1.ne
      · exact hq.1.2.ne'
    have hcongr : (fun y : ℝ ↦ f ((x₀ : ℂ) + (y : ℂ) * I)) =
        fun y : ℝ ↦ g ((x₀ : ℂ) + (y : ℂ) * I) +
          b₁ * ((x₀ : ℂ) + (y : ℂ) * I - q)⁻¹ := by
      funext y
      have hne : (x₀ : ℂ) + (y : ℂ) * I ≠ q := fun h ↦
        hx₀_ne (by simpa using congrArg Complex.re h)
      simp [g, hne, div_eq_mul_inv]
    rw [hcongr, intervalIntegral.integral_add (hg_v x₀ hx₀) (hq_v x₀ hx₀),
      intervalIntegral.integral_const_mul]
  rw [hsplit_h z.im (by simp), hsplit_h w.im (by simp),
    hsplit_v w.re (by simp), hsplit_v z.re (by simp)]
  linear_combination hg_int + b₁ * hinv_q

/-- Specialization of `integral_boundary_rect_eq_of_double_pole` to
`dirichletSeriesDCont K S f c u * (x ^ u / u)` on any rectangle around `1` inside
`{u : ℂ | max (1 - δ) 0 < u.re}` on which `dedekindZetaSC K S` has no zeros away from `1`. -/
theorem integral_boundary_rect_dirichletSeriesDCont_mul_cpow_div (K : Type*) [Field K]
    [NumberField K] (S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 K)))
    (f : IsDedekindDomain.HeightOneSpectrum (𝓞 K) → ℕ) {c δ x : ℝ} {z w : ℂ}
    (hf_pos : ∀ p, p ∉ (S : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K))) → 1 ≤ f p)
    (hf_lin : HasLinearPrimeGrowth K S f c δ) (hx : 0 < x)
    (hz_re : max (1 - δ) 0 < z.re)
    (h1 : (1 : ℂ) ∈ Set.Ioo z.re w.re ×ℂ Set.Ioo z.im w.im)
    (hne : ∀ u ∈ Complex.Rectangle z w, u ≠ 1 → dedekindZetaSC K S u ≠ 0) :
    (∫ t : ℝ in z.re..w.re,
        dirichletSeriesDCont K S f c ((t : ℂ) + (z.im : ℂ) * I) *
          ((x : ℂ) ^ ((t : ℂ) + (z.im : ℂ) * I) / ((t : ℂ) + (z.im : ℂ) * I))) -
      (∫ t : ℝ in z.re..w.re,
        dirichletSeriesDCont K S f c ((t : ℂ) + (w.im : ℂ) * I) *
          ((x : ℂ) ^ ((t : ℂ) + (w.im : ℂ) * I) / ((t : ℂ) + (w.im : ℂ) * I))) +
      I * (∫ y : ℝ in z.im..w.im,
        dirichletSeriesDCont K S f c ((w.re : ℂ) + (y : ℂ) * I) *
          ((x : ℂ) ^ ((w.re : ℂ) + (y : ℂ) * I) / ((w.re : ℂ) + (y : ℂ) * I))) -
      I * (∫ y : ℝ in z.im..w.im,
        dirichletSeriesDCont K S f c ((z.re : ℂ) + (y : ℂ) * I) *
          ((x : ℂ) ^ ((z.re : ℂ) + (y : ℂ) * I) / ((z.re : ℂ) + (y : ℂ) * I))) =
      2 * (Real.pi : ℂ) * I * residueAtOne K S f c x := by
  have hz_le : z.re ≤ w.re := by simpa using (h1.1.1.trans h1.1.2).le
  have hx0 : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
  obtain ⟨L, hL⟩ := cor_residue_tendsto K S f hf_pos hf_lin hx
  refine integral_boundary_rect_eq_of_double_pole (L := L) h1 (fun u hu hu1 ↦ ?_) hL
  have hu_re : z.re ≤ u.re := by
    have hre := hu.1
    rw [Set.uIcc_of_le hz_le] at hre
    exact hre.1
  have hu_max : max (1 - δ) 0 < u.re := lt_of_lt_of_le hz_re hu_re
  have hu_pos : 0 < u.re := lt_of_le_of_lt (le_max_right _ _) hu_max
  have hu0 : u ≠ 0 := fun h ↦ by simp [h] at hu_pos
  have hD : DifferentiableAt ℂ (dirichletSeriesDCont K S f c) u :=
    (analyticAt_dirichletSeriesDCont K S f hf_pos hf_lin hu_max hu1
      (hne u hu hu1)).differentiableAt
  have hker : DifferentiableAt ℂ (fun v : ℂ ↦ (x : ℂ) ^ v / v) u :=
    (differentiableAt_id.const_cpow (Or.inl hx0)).div differentiableAt_id hu0
  exact hD.mul hker

/-! ### Benchmark check over `ℚ`: Stirling constant `-1` -/

/-- For `K = ℚ` and `S = ∅`, the constant term of `-ζ'_ℚ / ζ_ℚ` at `s = 1` equals `-γ`. -/
theorem dedekindZetaSRegLogDeriv_rat_empty_one :
    dedekindZetaSRegLogDeriv ℚ ∅ 1 = -(Real.eulerMascheroniConstant : ℂ) := by
  have hev : (fun s : ℂ ↦ -logDeriv (dedekindZetaSC ℚ ∅) s - (s - 1)⁻¹) =ᶠ[𝓝[≠] (1 : ℂ)]
      (fun s : ℂ ↦ -logDeriv riemannZeta s - (s - 1)⁻¹) := by
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hs1 : s ≠ 1 := hs
    have heq : dedekindZetaSC ℚ ∅ =ᶠ[𝓝 s] riemannZeta := by
      filter_upwards [(isOpen_compl_singleton (x := (1 : ℂ))).mem_nhds hs1] with z hz
      rw [dedekindZetaSC_empty]
      exact TauCeti.LFunctions.dedekindZetaC_rat_eq_riemannZeta hz
    rw [(logDeriv_congr_nhds heq).eq_of_nhds]
  have hlim₁ := tendsto_neg_logDeriv_dedekindZetaSC_sub_inv ℚ ∅
  have hlim₂ : Tendsto (fun s : ℂ ↦ -logDeriv riemannZeta s - (s - 1)⁻¹) (𝓝[≠] (1 : ℂ))
      (𝓝 (-(Real.eulerMascheroniConstant : ℂ))) := by
    have hlog := (Asymptotics.isLittleO_one_iff ℂ).mp
      _root_.log_deriv_riemannZeta_add_inv_sub_sub_isLittleO
    have hsub := hlog.add (tendsto_const_nhds (x := (Real.eulerMascheroniConstant : ℂ)))
    rw [zero_add] at hsub
    refine hsub.neg.congr fun s ↦ ?_
    rw [logDeriv_apply]
    ring
  exact tendsto_nhds_unique (hlim₁.congr' hev) hlim₂

/-- For `K = ℚ`, `S = ∅`, `f(p) = N(p)`, and `c = 1`, `constA_KFS` vanishes. -/
theorem constA_KFS_rat_absNorm :
    constA_KFS ℚ ∅ (fun p ↦ Ideal.absNorm p.asIdeal) 1 = 0 := by
  rw [constA_KFS_def, dedekindZetaSRegLogDeriv_rat_empty_one, Finset.coe_empty,
    seriesJ_rat_absNorm]
  simp

/-- For `K = ℚ`, `S = ∅`, `f(p) = N(p)`, and `c = 1`, `constC_KFS = -1`. -/
theorem constC_KFS_rat_absNorm :
    constC_KFS ℚ ∅ (fun p ↦ Ideal.absNorm p.asIdeal) 1 = -1 := by
  simp [constC_KFS_def, constA_KFS_rat_absNorm]

/-- For `K = ℚ`, `S = ∅`, `f(p) = N(p)`, and `c = 1`, `constC_KFS_real = -1`. -/
theorem constC_KFS_real_rat_absNorm :
    constC_KFS_real ℚ ∅ (fun p ↦ Ideal.absNorm p.asIdeal) 1 = -1 := by
  simp [constC_KFS_real_def, constC_KFS_rat_absNorm]

/-- For `K = ℚ`, `S = ∅`, `f(p) = N(p)`, and `c = 1`, `residueAtOne` recovers the Stirling
main term `x log x - x`. -/
theorem residueAtOne_rat_absNorm (x : ℝ) :
    residueAtOne ℚ ∅ (fun p ↦ Ideal.absNorm p.asIdeal) 1 x =
      (x : ℂ) * (Real.log x : ℂ) - (x : ℂ) := by
  rw [residueAtOne_def, constC_KFS_rat_absNorm]
  simp
  ring

end Papers.arxiv_2603_13720

end
