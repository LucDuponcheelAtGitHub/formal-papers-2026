module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Zhibo Cheng, Yuchao He, Sunan Wang, Yonghui Xia, "Finite inverse nodal problems for singular
weighted Sturm--Liouville equations: variational selection and spectral matching",
arXiv:2609.16481 (v2), https://arxiv.org/abs/2609.16481. Original paper copyright (c) 2026
the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2609_16481.ConstraintGeometry
public import Papers.arxiv_2609_16481.LpCalculus
public import Papers.arxiv_2609_16481.RadialEnergy
public import Papers.arxiv_2609_16481.RadialWeakCont
public import Papers.arxiv_2609_16481.SpectralMatching
public import Papers.arxiv_2609_16481.SubintervalGluing

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Sobolev.W1p.Basic
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Variational Selection and Radial Euler--Lagrange Equations (`arXiv:2609.16481`)

Existence of minimum-norm potentials on full-vector and single-node constraint sets, piecewise
radial Lane--Emden Euler--Lagrange equations on nodal
subintervals, single-node critical potential structure with opposing
nonlinearity signs, boundary behavior, exact subinterval zero counts, and the mass-balance
identity, and the $L^p_w$--$L^{2p^\dagger}_w$ norm identity under standard Lean axioms, from
Zhibo Cheng, Yuchao He, Sunan
Wang, and Yonghui Xia, *Finite inverse nodal problems for singular weighted Sturm--Liouville
equations: variational selection and spectral matching* (`arXiv:2609.16481v2`,
`radial_inverse_nodal260916.tex`).

## Main declarations

- **Variational existence**:
  `exists_minimizer_fullNodalLevelSet`, `exists_minimizer_singleNodalLevelSet`.
- **Full-vector Euler--Lagrange equations**: `thm_EL_full`.
- **Single-node critical structure**: `thm_single_critical`.
- **Norm identity**: `norm_sub_eq_of_singleCritical_recovery`,
  `cor_norm_identity`.

## Source correspondence & errata

Corresponds to `radial_inverse_nodal260916.tex`
(`arXiv:2609.16481v2`), Section 4 (`\label{sec:variational}`, lines 1643--1842).
Source discrepancies: None.
-/

public section

noncomputable section

namespace Papers.arxiv_2609_16481

open Filter MeasureTheory Metric Set TopologicalSpace intervalIntegral
open scoped ENNReal InnerProductSpace NNReal Topology

/-! ### 1. Private Analytical and Measure-Theoretic Helpers -/

private lemma one_lt_toReal_of_nat_div_two_lt {n : ℕ} {p : ℝ≥0∞} (hn : 2 ≤ n)
    (hpn : (n : ℝ) / 2 < p.toReal) : 1 < p.toReal := by
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  linarith

private lemma one_lt_of_nat_div_two_lt {n : ℕ} {p : ℝ≥0∞} (hn : 2 ≤ n) (hp : p ≠ ∞)
    (hpn : (n : ℝ) / 2 < p.toReal) : 1 < p :=
  (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hp).mp
    (by simpa using one_lt_toReal_of_nat_div_two_lt hn hpn)

private lemma setIntegral_radialMeasure_Ioo' {n : ℕ} {R a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ R)
    (g : ℝ → ℝ) :
    ∫ r in Ioo a b, g r ∂(radialMeasure n R) = ∫ r in Ioo a b, g r * radialWeight n r := by
  rw [← MeasureTheory.integral_indicator measurableSet_Ioo, integral_radialMeasure]
  calc ∫ r in Ioo 0 R, r ^ (n - 1) • (Ioo a b).indicator g r
      = ∫ r in Ioo 0 R, (Ioo a b).indicator (fun s ↦ g s * radialWeight n s) r :=
        setIntegral_congr_fun measurableSet_Ioo fun r _ ↦ by
          by_cases hr : r ∈ Ioo a b <;> simp [hr, radialWeight_def, smul_eq_mul, mul_comm]
    _ = ∫ r in Ioo a b, g r * radialWeight n r := by
        rw [setIntegral_indicator measurableSet_Ioo, inter_eq_right.mpr (Ioo_subset_Ioo ha hb)]

private lemma memLp_sub_phiP_conj {n : ℕ} {R : ℝ} {p : ℝ≥0∞} (hn : 2 ≤ n) (hp : p ≠ ∞)
    (hpn : (n : ℝ) / 2 < p.toReal) (q_hat q₀ : Lp ℝ p (radialMeasure n R)) (A : ℝ) :
    MemLp (fun r ↦ A * phiP p.toReal (q_hat r - q₀ r)) (ENNReal.conjExponent p)
      (radialMeasure n R) := by
  have hp1 := one_lt_of_nat_div_two_lt hn hp hpn
  refine ((memLp_phiP hp1 hp (q_hat - q₀)).const_mul A).ae_eq ?_
  filter_upwards [Lp.coeFn_sub q_hat q₀] with r hr
  simp only [Pi.sub_apply] at hr ⊢
  rw [hr]

private lemma integrableOn_inv_absurd {δ : ℝ} (hδ : 0 < δ)
    (hI : IntegrableOn (fun r : ℝ ↦ r⁻¹) (Ioo 0 δ) volume) : False := by
  let C : ℝ := ∫ r in Ioo 0 δ, r⁻¹
  have hC : 0 ≤ C := setIntegral_nonneg measurableSet_Ioo fun _ hr ↦ inv_nonneg.mpr hr.1.le
  let ε : ℝ := δ * Real.exp (-(C + 1))
  have hε_pos : 0 < ε := mul_pos hδ (Real.exp_pos _)
  have hexp_lt : Real.exp (-(C + 1)) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hεδ : ε < δ := mul_lt_of_lt_one_right hδ hexp_lt
  have hle_int : ∫ r in ε..δ, r⁻¹ ≤ C := by
    let f : ℝ → ℝ := fun r ↦ if 0 < r then r⁻¹ else 0
    have hf_nn : ∀ r : ℝ, 0 ≤ f r := fun r ↦ by
      dsimp only [f]
      split_ifs with hr
      · exact inv_nonneg.mpr hr.le
      · exact le_rfl
    have hf_int : IntegrableOn f (Ioo 0 δ) volume :=
      hI.congr_fun (fun r hr ↦ by
        dsimp only [f]; exact (ite_eq_left_iff.mpr fun h ↦ absurd hr.1 h).symm) measurableSet_Ioo
    rw [intervalIntegral.integral_of_le hεδ.le, integral_Ioc_eq_integral_Ioo]
    calc ∫ r in Ioo ε δ, r⁻¹
        = ∫ r in Ioo ε δ, f r :=
          setIntegral_congr_fun measurableSet_Ioo fun r hr ↦ by
            dsimp only [f]
            exact (ite_eq_left_iff.mpr fun h ↦ absurd (hε_pos.trans hr.1) h).symm
      _ ≤ ∫ r in Ioo 0 δ, f r :=
          setIntegral_mono_set hf_int (ae_of_all _ hf_nn)
            (Ioo_subset_Ioo_left hε_pos.le).eventuallySubset
      _ = C := setIntegral_congr_fun measurableSet_Ioo fun r hr ↦ by
          dsimp only [f]; exact ite_eq_left_iff.mpr fun h ↦ absurd hr.1 h
  have hderiv : ∀ r ∈ uIcc ε δ, HasDerivAt Real.log r⁻¹ r := fun r hr ↦ by
    rw [uIcc_of_le hεδ.le] at hr
    exact Real.hasDerivAt_log (hε_pos.trans_le hr.1).ne'
  have hii : IntervalIntegrable (fun r : ℝ ↦ r⁻¹) volume ε δ :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hεδ.le).mpr
      (hI.mono_set (Ioo_subset_Ioo_left hε_pos.le))
  have hlog : ∫ r in ε..δ, r⁻¹ = C + 1 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hii,
      ← Real.log_div hδ.ne' hε_pos.ne']
    have hdiv : δ / ε = Real.exp (C + 1) := by
      dsimp only [ε]; rw [Real.exp_neg]; field_simp [hδ.ne']
    rw [hdiv, Real.log_exp]
  linarith

private lemma tendsto_weighted_derivRep_nhdsGT_zero {n : ℕ} {R : ℝ} {p : ℝ≥0∞}
    (hn : 2 ≤ n) (hR : 0 < R) (hp : p ≠ ∞) (hpn : (n : ℝ) / 2 < p.toReal)
    {q : Lp ℝ p (radialMeasure n R)} {lam : ℝ} {u : RadialH10 n R}
    (heig : IsWeakRadialEigenSol hn hR hp hpn q lam u) :
    Tendsto (fun r ↦ radialWeight n r * radialEigDerivRep n R (by omega) u r)
      (𝓝[>] 0) (𝓝 0) := by
  let _ : Fact (1 ≤ p) := fact_one_le_of_nat_div_two_lt hn hp hpn
  have hn1 : 1 ≤ n := by omega
  let E := radialRep n R hn1 u
  let E' := radialEigDerivRep n R hn1 u
  let W : ℝ → ℝ := fun r ↦ radialWeight n r * E' r
  let F : ℝ → ℝ := fun τ ↦ radialWeight n τ * ((q τ - lam) * E τ)
  have heig' := (isWeakRadialEigenSol_def hn hR hp hpn q lam u).mp heig
  have hF_int : IntegrableOn F (Ioo 0 R) volume := by
    have hqu : Integrable (fun r ↦ q r * E r) (radialMeasure n R) :=
      (integrable_mul_radialValL_of_lp hn hR hp hpn q u).congr
        ((radialRep_ae_eq_radialValL u).symm.mono fun r hr ↦ by dsimp only; rw [hr])
    have hlu : Integrable (fun r ↦ lam * E r) (radialMeasure n R) :=
      (((Lp.memLp (radialValL n R hn1 u)).integrable one_le_two).const_mul lam).congr
        ((radialRep_ae_eq_radialValL u).symm.mono fun r hr ↦ by dsimp only; rw [hr])
    have htot : Integrable (fun r ↦ (q r - lam) * E r) (radialMeasure n R) :=
      (hqu.sub hlu).congr (ae_of_all _ fun r ↦ by dsimp only [Pi.sub_apply]; ring)
    simpa only [radialMeasure_def, F, radialWeight_def, smul_eq_mul] using
      (integrable_radialMeasureOn_iff (n := n) (a := 0) (b := R) le_rfl).mp htot
  have hF_ii : IntervalIntegrable F volume 0 R :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hR.le).mpr hF_int
  have hprim : ContinuousOn (fun s ↦ ∫ τ in R..s, F τ) (Icc 0 R) := by
    simpa only [uIcc_of_le hR.le] using
      intervalIntegral.continuousOn_primitive_interval' hF_ii right_mem_uIcc
  let L : ℝ := W R - ∫ τ in 0..R, F τ
  have hW_eq : ∀ r ∈ Ioo 0 R, W r = W R + ∫ τ in R..r, F τ := fun r hr ↦ by
    have hsub := heig'.weighted_derivRep_sub_eq_integral (integrable_zero _ _ _)
      ⟨hr.1, hr.2.le⟩ ⟨hR, le_rfl⟩
    simp only [Pi.zero_apply, sub_zero] at hsub
    have hW_sub : W R - W r = ∫ τ in r..R, F τ := by
      simpa only [W, F, E', E, radialEigDerivRep_apply] using hsub
    rw [intervalIntegral.integral_symm r R, ← hW_sub]
    ring
  have hW_tend : Tendsto W (𝓝[>] 0) (𝓝 L) := by
    have hnhds : 𝓝[>] (0 : ℝ) ≤ 𝓝[Icc 0 R] (0 : ℝ) := nhdsWithin_le_iff.mpr
      (Filter.mem_of_superset (inter_mem_nhdsWithin (Ioi 0) (Iio_mem_nhds hR))
        Ioo_subset_Icc_self)
    have hlim : Tendsto (fun s ↦ W R + ∫ τ in R..s, F τ) (𝓝[>] 0) (𝓝 L) := by
      have hlim0 := ((hprim 0 ⟨le_rfl, hR.le⟩).mono_left hnhds).const_add (W R)
      simpa only [L, intervalIntegral.integral_symm 0 R, sub_eq_add_neg] using hlim0
    exact hlim.congr' (Filter.eventually_of_mem (inter_mem_nhdsWithin (Ioi 0) (Iio_mem_nhds hR))
      fun r hr ↦ (hW_eq r hr).symm)
  by_cases hL : L = 0
  · rwa [hL] at hW_tend
  exfalso
  obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ :=
    Metric.tendsto_nhdsWithin_nhds.mp hW_tend (|L| / 2) (half_pos (abs_pos.mpr hL))
  let δ : ℝ := min (min δ₀ R) 1
  have hδ_pos : 0 < δ := lt_min (lt_min hδ₀_pos hR) zero_lt_one
  have hδ_le_δ₀ : δ ≤ δ₀ := (min_le_left _ _).trans (min_le_left _ _)
  have hδ_le_R : δ ≤ R := (min_le_left _ _).trans (min_le_right _ _)
  have hδ_le_one : δ ≤ 1 := min_le_right _ _
  have hsq_d : IntegrableOn (fun r ↦ r ^ (n - 1) * radialDerivL n R hn1 u r ^ 2) (Ioo 0 R) := by
    simpa [smul_eq_mul, Real.norm_eq_abs, sq_abs] using
      (integrable_radialMeasureOn_iff (n := n) (a := 0) (b := R) le_rfl).mp
        (Lp.memLp (radialDerivL n R hn1 u)).integrable_sq
  have hsq_E' : IntegrableOn (fun r ↦ r ^ (n - 1) * E' r ^ 2) (Ioo 0 R) := by
    refine hsq_d.congr_fun_ae ?_
    rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioo]
    filter_upwards [ae_radialMeasure_iff.mp
      (heig'.derivRep_ae_eq_radialDerivL (integrable_zero _ _ _))] with r hr hrI
    dsimp only [E']
    rw [radialEigDerivRep_apply, hr hrI]
  have hbound : IntegrableOn (fun r ↦ (4 / L ^ 2) * (r ^ (n - 1) * E' r ^ 2)) (Ioo 0 δ) :=
    (hsq_E'.mono_set (Ioo_subset_Ioo_right hδ_le_R)).const_mul (4 / L ^ 2)
  have hinv_int : IntegrableOn (fun r : ℝ ↦ r⁻¹) (Ioo 0 δ) volume := by
    refine hbound.mono' measurable_inv.aestronglyMeasurable ?_
    rw [ae_restrict_iff' measurableSet_Ioo]
    refine ae_of_all _ fun r hr ↦ ?_
    have hr_pos : 0 < r := hr.1
    have hr_lt_δ₀ : dist r 0 < δ₀ := by
      simpa only [Real.dist_eq, sub_zero, abs_of_pos hr_pos] using hr.2.trans_le hδ_le_δ₀
    have hW_ball : |W r - L| < |L| / 2 := by
      simpa only [Real.dist_eq] using hδ₀ hr_pos hr_lt_δ₀
    have hW_abs : |L| / 2 ≤ |W r| := by
      have htri : |L| - |W r| ≤ |W r - L| :=
        (abs_sub_abs_le_abs_sub L (W r)).trans_eq (abs_sub_comm L (W r))
      linarith [htri, hW_ball]
    have hW_sq : L ^ 2 / 4 ≤ W r ^ 2 := by
      have h1 : (|L| / 2) ^ 2 ≤ |W r| ^ 2 := pow_le_pow_left₀ (by positivity) hW_abs 2
      simpa only [div_pow, sq_abs, show (2 : ℝ) ^ 2 = 4 by norm_num] using h1
    have hr_pow_le : r ^ (n - 1) ≤ r := by
      simpa only [pow_one] using
        pow_le_pow_of_le_one hr_pos.le (hr.2.trans_le hδ_le_one).le (by omega : 1 ≤ n - 1)
    have hpow_pos : 0 < r ^ (n - 1) := pow_pos hr_pos _
    have hinv_le : r⁻¹ ≤ (r ^ (n - 1))⁻¹ := inv_anti₀ hpow_pos hr_pow_le
    have hmain : r⁻¹ ≤ (4 / L ^ 2) * (r ^ (n - 1) * E' r ^ 2) := by
      have hstep : (L ^ 2 / 4) * r⁻¹ ≤ W r ^ 2 * (r ^ (n - 1))⁻¹ :=
        mul_le_mul hW_sq hinv_le (inv_nonneg.mpr hr_pos.le) (sq_nonneg _)
      have hW_id : W r ^ 2 * (r ^ (n - 1))⁻¹ = r ^ (n - 1) * E' r ^ 2 := by
        dsimp only [W]
        rw [radialWeight_def, mul_pow]
        field_simp [hpow_pos.ne']
      rw [hW_id] at hstep
      calc r⁻¹ = (4 / L ^ 2) * ((L ^ 2 / 4) * r⁻¹) := by field_simp [hL, hr_pos.ne']
        _ ≤ (4 / L ^ 2) * (r ^ (n - 1) * E' r ^ 2) :=
          mul_le_mul_of_nonneg_left hstep (by positivity)
    simpa only [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr_pos)] using hmain
  exact integrableOn_inv_absurd hδ_pos hinv_int

private lemma isLocalW11On_congr {f g f' g' : ℝ → ℝ} {I : Set ℝ} (hI : IsOpen I)
    (hf : IsLocalW11On f f' I) (hfg : EqOn f g I) (hfg' : EqOn f' g' I) :
    IsLocalW11On g g' I := by
  refine ⟨hf.continuousOn.congr hfg.symm, fun a b hab ↦ ?_, ?_⟩
  · exact (hf.absolutelyContinuousOnInterval hab).congr (hfg.mono hab)
  · filter_upwards [hf.ae_hasDerivAt] with r hr hrI
    rw [← hfg' hrI]
    exact (hr hrI).congr_of_eventuallyEq (Filter.eventually_of_mem (hI.mem_nhds hrI) hfg.symm)

private lemma isRadialCriticalSolOn_congr {n : ℕ} {p lam η : ℝ} {q₀ q₀' U₁ U₂ U₁' U₂' : ℝ → ℝ}
    {I : Set ℝ} (hI : IsOpen I) (h : IsRadialCriticalSolOn n p lam η q₀ q₀' I U₁ U₁')
    (hU : EqOn U₁ U₂ I) (hU' : EqOn U₁' U₂' I) :
    IsRadialCriticalSolOn n p lam η q₀ q₀' I U₂ U₂' := by
  refine ⟨h.subset_Ioi, h.isLocalW11On_potential, fun r hr ↦ ?_, ?_⟩
  · rw [← hU' hr]
    exact (h.hasDerivAt_sol hr).congr_of_eventuallyEq
      (Filter.eventually_of_mem (hI.mem_nhds hr) hU.symm)
  · refine isLocalW11On_congr hI h.isLocalW11On_deriv hU' fun r hr ↦ ?_
    simp only [radialCriticalAccel_apply, hU hr, hU' hr]

private lemma scaled_eigen_ode_and_w11 {n : ℕ} {R : ℝ} {p : ℝ≥0∞} (hn : 2 ≤ n) (hR : 0 < R)
    (hp : p ≠ ∞) (hpn : (n : ℝ) / 2 < p.toReal) (q₀ : Lp ℝ p (radialMeasure n R))
    {q_hat : Lp ℝ p (radialMeasure n R)} {lam : ℝ} {u : RadialH10 n R}
    (heig : IsWeakRadialEigenSol hn hR hp hpn q_hat lam u) {a b : ℝ} (ha : 0 ≤ a) (hbR : b ≤ R)
    (scale η : ℝ)
    (hq_eq : ∀ᵐ r, r ∈ Ioo a b →
      q_hat r - q₀ r = η * |scale * radialRep n R (by omega) u r| ^
        (2 * conjugateExp p.toReal - 2)) :
    let U : ℝ → ℝ := fun r ↦ scale * radialRep n R (by omega) u r
    let U' : ℝ → ℝ := fun r ↦ scale * radialEigDerivRep n R (by omega) u r
    (∀ r ∈ Ioo a b, HasDerivAt U (U' r) r) ∧
    (∀ᵐ r, r ∈ Ioo a b → HasDerivAt (fun s ↦ radialWeight n s * U' s)
      (radialWeight n r * ((q₀ r - lam) * U r +
        η * |U r| ^ (2 * conjugateExp p.toReal - 2) * U r)) r) ∧
    IsLocalW11On U' (radialCriticalAccel n p.toReal lam η q₀ U U') (Ioo a b) ∧
    (∀ q₀_fn q₀' : ℝ → ℝ, (∀ᵐ r, r ∈ Ioo a b → q₀ r = q₀_fn r) →
      IsLocalW11On q₀_fn q₀' (Ioo a b) →
      IsRadialCriticalSolOn n p.toReal lam η q₀_fn q₀' (Ioo a b) U U') := by
  have hn1 : 1 ≤ n := by omega
  let E := radialRep n R hn1 u
  let E' := radialEigDerivRep n R hn1 u
  let U : ℝ → ℝ := fun r ↦ scale * E r
  let U' : ℝ → ℝ := fun r ↦ scale * E' r
  have hsubI : Ioo a b ⊆ Ioo 0 R := Ioo_subset_Ioo ha hbR
  have hsubIoc : Ioo a b ⊆ Ioc 0 R := hsubI.trans Ioo_subset_Ioc_self
  have hU_deriv : ∀ r ∈ Ioo a b, HasDerivAt U (U' r) r := fun r hr ↦
    (heig.hasDerivAt_radialRep (hsubI hr)).const_mul scale
  have heig' := (isWeakRadialEigenSol_def hn hR hp hpn q_hat lam u).mp heig
  have hW_deriv : ∀ᵐ r, r ∈ Ioo a b → HasDerivAt (fun s ↦ radialWeight n s * U' s)
      (radialWeight n r * ((q₀ r - lam) * U r +
        η * |U r| ^ (2 * conjugateExp p.toReal - 2) * U r)) r := by
    have hfun_in : (fun s ↦ radialWeight n s * E' s) =
        fun s ↦ radialWeight n s * radialInhomDerivRep n R hn1 u s := by
      ext s; dsimp only [E']; rw [radialEigDerivRep_apply]
    filter_upwards [heig'.ae_hasDerivAt_weighted_derivRep (integrable_zero _ _ _), hq_eq]
      with r hdr hq hrI
    have hdr0 : HasDerivAt (fun s ↦ radialWeight n s * E' s)
        (radialWeight n r * ((q_hat r - lam) * E r - (0 : ℝ → ℝ) r)) r := by
      rw [hfun_in]; exact hdr (hsubI hrI)
    have hdr' := hdr0.const_mul scale
    have hfun : (fun s ↦ scale * (radialWeight n s * E' s)) =
        fun s ↦ radialWeight n s * U' s := funext fun s ↦ by dsimp only [U']; ring
    rw [hfun] at hdr'
    refine hdr'.congr_deriv ?_
    have hq' := hq hrI
    simp only [Pi.zero_apply, sub_zero]
    have hdiff : q_hat r - lam = q₀ r - lam + η * |U r| ^ (2 * conjugateExp p.toReal - 2) := by
      linarith
    calc scale * (radialWeight n r * ((q_hat r - lam) * E r))
        = radialWeight n r * ((q_hat r - lam) * U r) := by dsimp only [U]; ring
      _ = radialWeight n r * ((q₀ r - lam) * U r +
            η * |U r| ^ (2 * conjugateExp p.toReal - 2) * U r) := by rw [hdiff]; ring
  have hU'_cont : ContinuousOn U' (Ioo a b) :=
    (heig.continuousOn_derivRep.mono hsubIoc).const_mul scale
  have hU'_ac : ∀ c d : ℝ, uIcc c d ⊆ Ioo a b → AbsolutelyContinuousOnInterval U' c d := by
    intro c d hcd
    wlog hcd_le : c ≤ d generalizing c d
    · exact (this d c (uIcc_comm c d ▸ hcd) (le_of_not_ge hcd_le)).symm
    have hcd_sub : Icc c d ⊆ Ioo a b := uIcc_of_le hcd_le ▸ hcd
    have hc_pos : 0 < c := (hsubI (hcd_sub (left_mem_Icc.mpr hcd_le))).1
    have hd_le_R : d ≤ R := (hsubI (hcd_sub (right_mem_Icc.mpr hcd_le))).2.le
    have hW_ac := heig.absolutelyContinuousOnInterval_weighted_derivRep hc_pos hcd_le hd_le_R
    have hinv_cd : ContDiffOn ℝ 1 (fun r : ℝ ↦ scale / radialWeight n r) (uIcc c d) := by
      refine contDiffOn_const.div ?_ fun r hr ↦ ?_
      · exact (contDiffOn_id.pow (n - 1) : ContDiffOn ℝ 1 _ _).congr fun r _ ↦
          (radialWeight_def n r).symm
      · rw [uIcc_of_le hcd_le] at hr
        exact (radialWeight_pos (hc_pos.trans_le hr.1)).ne'
    refine (hinv_cd.absolutelyContinuousOnInterval.fun_mul hW_ac).congr fun r hr ↦ ?_
    rw [uIcc_of_le hcd_le] at hr
    have hw_ne : radialWeight n r ≠ 0 := (radialWeight_pos (hc_pos.trans_le hr.1)).ne'
    dsimp only [U', E']
    field_simp [hw_ne]
  have hU'_ae : ∀ᵐ r, r ∈ Ioo a b →
      HasDerivAt U' (radialCriticalAccel n p.toReal lam η q₀ U U' r) r := by
    filter_upwards [hW_deriv] with r hdr hrI
    have hr_pos : 0 < r := (hsubI hrI).1
    have hw_pos : 0 < radialWeight n r := radialWeight_pos hr_pos
    have hw_deriv : HasDerivAt (radialWeight n) (((n : ℝ) - 1) * r ^ (n - 2)) r := by
      have hn1_cast : (((n - 1 : ℕ) : ℝ)) = (n : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega), Nat.cast_one]
      have hpow := (hasDerivAt_pow (n - 1) r).congr_of_eventuallyEq
        (Eventually.of_forall fun s ↦ radialWeight_def n s)
      rwa [show n - 1 - 1 = n - 2 by omega, hn1_cast] at hpow
    have hdiv := (hdr hrI).div hw_deriv hw_pos.ne'
    have hcongr : (fun s ↦ (radialWeight n s * U' s) / radialWeight n s) =ᶠ[𝓝 r] U' := by
      filter_upwards [Ioi_mem_nhds hr_pos] with s hs
      exact mul_div_cancel_left₀ _ (radialWeight_pos hs).ne'
    refine (hdiv.congr_of_eventuallyEq hcongr.symm).congr_deriv ?_
    have hw_eq : radialWeight n r = r ^ (n - 2) * r := by
      rw [radialWeight_def, show n - 1 = (n - 2) + 1 by omega, pow_succ]
    have hr2_ne : r ^ (n - 2) ≠ 0 := (pow_pos hr_pos _).ne'
    rw [radialCriticalAccel_apply, hw_eq]
    field_simp [hr_pos.ne', hr2_ne]
    ring
  have hU'_w11 : IsLocalW11On U' (radialCriticalAccel n p.toReal lam η q₀ U U') (Ioo a b) :=
    ⟨hU'_cont, hU'_ac, hU'_ae⟩
  refine ⟨hU_deriv, hW_deriv, hU'_w11, fun q₀_fn q₀' hq_ae hq₀' ↦ ?_⟩
  refine ⟨fun _ hr ↦ (hsubI hr).1, hq₀', hU_deriv,
    ⟨hU'_w11.continuousOn, fun _ _ hsub ↦ hU'_w11.absolutelyContinuousOnInterval hsub, ?_⟩⟩
  filter_upwards [hU'_w11.ae_hasDerivAt, hq_ae] with r hdr hrq hrI
  have hacc : radialCriticalAccel n p.toReal lam η q₀ U U' r =
      radialCriticalAccel n p.toReal lam η q₀_fn U U' r := by
    simp only [radialCriticalAccel_apply, hrq hrI]
  rw [← hacc]
  exact hdr hrI

/-! ### 2. Variational Existence -/

section VariationalExistence

/-- **Variational existence for the full nodal problem (`\label{thm:existence}`, (i))**:
for `n ≥ 2`, `m ≥ 2`, `p > n / 2` (`p ≠ ∞`), `tau ∈ Ω_{m-1}(R)`, and `q₀ ∈ L^p_w(0, R)`,
the distance `q ↦ ‖q - q₀‖` attains its minimum on `fullNodalLevelSet hn hR hp hpn m tau`. -/
theorem exists_minimizer_fullNodalLevelSet {n m : ℕ} {R : ℝ} {p : ℝ≥0∞} (hn : 2 ≤ n) (hm : 2 ≤ m)
    (hR : 0 < R) (hp : p ≠ ∞) (hpn : (n : ℝ) / 2 < p.toReal) {tau : Fin (m - 1) → ℝ}
    (htau : tau ∈ admissibleNodalSet R (m - 1)) (q₀ : Lp ℝ p (radialMeasure n R)) :
    ∃ q_hat ∈ fullNodalLevelSet hn hR hp hpn m tau,
      IsMinOn (fun q ↦ ‖q - q₀‖) (fullNodalLevelSet hn hR hp hpn m tau) q_hat := by
  let _ : Fact (1 ≤ p) := fact_one_le_of_nat_div_two_lt hn hp hpn
  have hp1 : 1 < p := one_lt_of_nat_div_two_lt hn hp hpn
  have hne : (fullNodalLevelSet hn hR hp hpn m tau).Nonempty :=
    nonempty_fullNodalLevelSet hn hm hR hp hpn htau
  have hset : fullNodalLevelSet hn hR hp hpn m tau =
      (fun q : Lp ℝ p (radialMeasure n R) ↦ nodalVec hn hR hp hpn q m) ⁻¹' {tau} := by
    ext q; simp
  have hclosed : TauCeti.IsWeakSeqClosed (fullNodalLevelSet hn hR hp hpn m tau) := by
    rw [hset]
    exact isWeakSeqClosed_nodalVec_preimage hn hR hp hpn m isClosed_singleton
  exact exists_isMinOn_norm_sub_Lp hp1 hp q₀ hne hclosed

/-- **Variational existence for the single-node problem (`\label{thm:existence}`, (ii))**:
for `n ≥ 2`, `p > n / 2` (`p ≠ ∞`), `j : Fin (m - 1)` (`m ≥ 2`), `Tstar ∈ (0, R)`, and
`q₀ ∈ L^p_w(0, R)`, `q ↦ ‖q - q₀‖` attains its minimum on
`singleNodalLevelSet hn hR hp hpn m j Tstar`. -/
theorem exists_minimizer_singleNodalLevelSet {n m : ℕ} {R : ℝ} {p : ℝ≥0∞} (hn : 2 ≤ n)
    (hR : 0 < R) (hp : p ≠ ∞) (hpn : (n : ℝ) / 2 < p.toReal) (j : Fin (m - 1)) {Tstar : ℝ}
    (hT : Tstar ∈ Ioo 0 R) (q₀ : Lp ℝ p (radialMeasure n R)) :
    ∃ q_hat ∈ singleNodalLevelSet hn hR hp hpn m j Tstar,
      IsMinOn (fun q ↦ ‖q - q₀‖) (singleNodalLevelSet hn hR hp hpn m j Tstar) q_hat := by
  let _ : Fact (1 ≤ p) := fact_one_le_of_nat_div_two_lt hn hp hpn
  have hm : 2 ≤ m := by have := j.isLt; omega
  have hp1 : 1 < p := one_lt_of_nat_div_two_lt hn hp hpn
  have hne : (singleNodalLevelSet hn hR hp hpn m j Tstar).Nonempty :=
    thm_nonempty_single hn hm hR hp hpn j hT
  have hset : singleNodalLevelSet hn hR hp hpn m j Tstar =
      (fun q : Lp ℝ p (radialMeasure n R) ↦ nodalRadius hn hR hp hpn q m j) ⁻¹' {Tstar} := by
    ext q; simp
  have hclosed : TauCeti.IsWeakSeqClosed (singleNodalLevelSet hn hR hp hpn m j Tstar) := by
    rw [hset]
    exact isWeakSeqClosed_nodalRadius_preimage hn hR hp hpn m j isClosed_singleton
  exact exists_isMinOn_norm_sub_Lp hp1 hp q₀ hne hclosed

end VariationalExistence

/-! ### 3. Full-Vector Euler--Lagrange Equations -/

section FullEulerLagrange

/-- **Full-vector Euler--Lagrange theorem**: if `q_hat ≠ q₀` minimizes
`q ↦ ‖q - q₀‖` over `fullNodalLevelSet hn hR hp hpn m tau` (`m ≥ 2`), then there exist
Lagrange multipliers `c : Fin (m - 1) → ℝ` and piecewise constant coefficients `Γ : Fin m → ℝ`
such that `‖q_hat - q₀‖^(1 - p) φ_p(q_hat - q₀) = ∑ j, c j H_j(·; q_hat) E_hat²` a.e.,
`q_hat - q₀` satisfies the inverted power law on each nodal subinterval `I_k`, for `Γ k ≠ 0`
the rescaled eigenfunction `U_k` solves the nonlinear radial critical ODE on `I_k` unconditionally
in `W^{1,1}_{loc}` (and `IsRadialCriticalSolOn` whenever `q₀ ∈ W^{1,1}_{loc}(I_k)`), and for
`Γ k = 0` we have `q_hat = q₀` a.e. on `I_k` and `E_hat` solves the linear radial ODE with
potential `q₀` on `I_k`. -/
theorem thm_EL_full {n m : ℕ} {R : ℝ} {p : ℝ≥0∞} (hn : 2 ≤ n) (hm : 2 ≤ m) (hR : 0 < R)
    (hp : p ≠ ∞) (hpn : (n : ℝ) / 2 < p.toReal) {tau : Fin (m - 1) → ℝ}
    {q₀ q_hat : Lp ℝ p (radialMeasure n R)}
    (hq_mem : q_hat ∈ fullNodalLevelSet hn hR hp hpn m tau) (hq_ne : q_hat ≠ q₀)
    (hmin : IsMinOn (fun q ↦ ‖q - q₀‖) (fullNodalLevelSet hn hR hp hpn m tau) q_hat) :
    let E_hat := radialRep n R (by omega) (radialEigFun hn hR hp hpn q_hat m)
    let E_hat' := radialEigDerivRep n R (by omega) (radialEigFun hn hR hp hpn q_hat m)
    let lam_hat := radialEigval hn hR hp hpn q_hat m
    let τExt := nodalPartitionExt R tau
    ∃ (c : Fin (m - 1) → ℝ) (Γ : Fin m → ℝ),
      (∀ᵐ r ∂(radialMeasure n R),
        ‖q_hat - q₀‖ ^ (1 - p.toReal) * phiP p.toReal (q_hat r - q₀ r) =
          ∑ j : Fin (m - 1), c j * nodalKernel hn hR hp hpn q_hat m j r * E_hat r ^ 2) ∧
      ∀ k : Fin m,
        let I_k := Ioo (τExt k.castSucc) (τExt k.succ)
        (∀ r ∈ I_k, ∑ j : Fin (m - 1), c j * nodalKernel hn hR hp hpn q_hat m j r = Γ k) ∧
        (∀ᵐ r, r ∈ I_k →
          q_hat r - q₀ r = ‖q_hat - q₀‖ * Real.sign (Γ k) * |Γ k| ^ (conjugateExp p.toReal - 1) *
            |E_hat r| ^ (2 * conjugateExp p.toReal - 2)) ∧
        (Γ k ≠ 0 →
          let scale_k :=
            (‖q_hat - q₀‖ * |Γ k| ^ (conjugateExp p.toReal - 1)) ^
              (1 / (2 * conjugateExp p.toReal - 2))
          let U_k : ℝ → ℝ := fun r ↦ scale_k * E_hat r
          let U_k' : ℝ → ℝ := fun r ↦ scale_k * E_hat' r
          (∀ r ∈ I_k, HasDerivAt U_k (U_k' r) r) ∧
          (∀ᵐ r, r ∈ I_k → HasDerivAt (fun s ↦ radialWeight n s * U_k' s)
            (radialWeight n r * ((q₀ r - lam_hat) * U_k r +
              Real.sign (Γ k) * |U_k r| ^ (2 * conjugateExp p.toReal - 2) * U_k r)) r) ∧
          IsLocalW11On U_k'
            (radialCriticalAccel n p.toReal lam_hat (Real.sign (Γ k)) q₀ U_k U_k') I_k ∧
          (∀ q₀_fn q₀' : ℝ → ℝ, (∀ᵐ r, r ∈ I_k → q₀ r = q₀_fn r) →
            IsLocalW11On q₀_fn q₀' I_k →
            IsRadialCriticalSolOn n p.toReal lam_hat (Real.sign (Γ k))
              q₀_fn q₀' I_k U_k U_k')) ∧
        (Γ k = 0 →
          (∀ᵐ r, r ∈ I_k → q_hat r = q₀ r) ∧
          (∀ r ∈ I_k, HasDerivAt E_hat (E_hat' r) r) ∧
          (∀ᵐ r, r ∈ I_k → HasDerivAt (fun s ↦ radialWeight n s * E_hat' s)
            (radialWeight n r * ((q₀ r - lam_hat) * E_hat r)) r) ∧
          IsLocalW11On E_hat'
            (radialCriticalAccel n p.toReal lam_hat 0 q₀ E_hat E_hat') I_k) := by
  let _ : Fact (1 ≤ p) := fact_one_le_of_nat_div_two_lt hn hp hpn
  have hp1 : 1 < p := one_lt_of_nat_div_two_lt hn hp hpn
  have hp_gt : 1 < p.toReal := one_lt_toReal_of_nat_div_two_lt hn hpn
  have hnorm_pos : 0 < ‖q_hat - q₀‖ := norm_sub_pos_iff.mpr hq_ne
  let E_hat_fun := radialEigFun hn hR hp hpn q_hat m
  let E_hat := radialRep n R (by omega) E_hat_fun
  let E_hat' := radialEigDerivRep n R (by omega) E_hat_fun
  let lam_hat := radialEigval hn hR hp hpn q_hat m
  let τExt := nodalPartitionExt R tau
  have heig : IsWeakRadialEigenSol hn hR hp hpn q_hat lam_hat E_hat_fun :=
    isWeakRadialEigenSol_radialEigFun hn hR hp hpn q_hat m
  have hnodal : nodalVec hn hR hp hpn q_hat m = tau :=
    (mem_fullNodalLevelSet_iff hn hR hp hpn).mp hq_mem
  have htau : tau ∈ admissibleNodalSet R (m - 1) :=
    hnodal ▸ nodalVec_mem_admissibleNodalSet hn hR hp hpn q_hat m
  have hτ_mono : StrictMono τExt := strictMono_nodalPartitionExt hR htau
  have hτ0 : τExt 0 = 0 := nodalPartitionExt_zero R tau
  have hτR : τExt (Fin.last m) = R := nodalPartitionExt_last R (by omega) tau
  let f : Lp ℝ p (radialMeasure n R) → Fin (m - 1) → ℝ := fun q ↦ nodalVec hn hR hp hpn q m
  let Df := fderiv ℝ f q_hat
  have hf : ContDiffAt ℝ 1 f q_hat := contDiffAt_nodalVec hn hR hp hpn m q_hat
  have hf' : HasFDerivAt f Df q_hat := (hf.differentiableAt one_ne_zero).hasFDerivAt
  have hproj : ∀ j : Fin (m - 1),
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (m - 1) ↦ ℝ) j).comp Df =
        fderiv ℝ (fun q' ↦ nodalRadius hn hR hp hpn q' m j) q_hat := fun j ↦
    proj_comp_fderiv_nodalVec hn hR hp hpn q_hat m j
  have hli : LinearIndependent ℝ
      (fun j : Fin (m - 1) ↦
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (m - 1) ↦ ℝ) j).comp Df) := by
    rw [funext hproj]
    exact linearIndependent_fderiv_nodalRadius hn hR hp hpn q_hat m
  have hmin' : ∃ U ∈ 𝓝 q_hat, ∀ q ∈ U, f q = f q_hat → ‖q_hat - q₀‖ ≤ ‖q - q₀‖ :=
    ⟨Set.univ, Filter.univ_mem, fun q _ hfq ↦
      hmin ((mem_fullNodalLevelSet_iff hn hR hp hpn).mpr (hfq.trans hnodal))⟩
  obtain ⟨c, hc⟩ := lagrange_multiplier_rule_of_linearIndependent hmin'
    (hasFDerivAt_norm_sub_Lp hp1 hp hq_ne) hf hf' hli
  let g : ℝ → ℝ := fun r ↦
    ‖q_hat - q₀‖ ^ (1 - p.toReal) * phiP p.toReal (q_hat r - q₀ r) -
      ∑ j : Fin (m - 1), c j * nodalKernel hn hR hp hpn q_hat m j r * E_hat r ^ 2
  have hg_mem : MemLp g (ENNReal.conjExponent p) (radialMeasure n R) := by
    have h1 := memLp_sub_phiP_conj hn hp hpn q_hat q₀ (‖q_hat - q₀‖ ^ (1 - p.toReal))
    have h2 : MemLp (fun r ↦ ∑ j : Fin (m - 1),
        c j * nodalKernel hn hR hp hpn q_hat m j r * E_hat r ^ 2)
        (ENNReal.conjExponent p) (radialMeasure n R) := by
      have hterm : ∀ j : Fin (m - 1),
          MemLp (fun r ↦ c j * nodalKernel hn hR hp hpn q_hat m j r * E_hat r ^ 2)
            (ENNReal.conjExponent p) (radialMeasure n R) := fun j ↦ by
        simpa only [mul_assoc] using (memLp_nodalGrad hn hR hp hpn q_hat m j).const_mul (c j)
      exact (memLp_finsetSum' (Finset.univ : Finset (Fin (m - 1))) fun j _ ↦ hterm j).ae_eq
        (ae_of_all _ fun r ↦ by simp only [Finset.sum_apply])
    exact h1.sub h2
  have hg_zero : ∀ h : Lp ℝ p (radialMeasure n R), ∫ r, g r * h r ∂(radialMeasure n R) = 0 := by
    intro h
    have hi1 : Integrable (fun r ↦
        (‖q_hat - q₀‖ ^ (1 - p.toReal) * phiP p.toReal (q_hat r - q₀ r)) * h r)
        (radialMeasure n R) :=
      (memLp_sub_phiP_conj hn hp hpn q_hat q₀ (‖q_hat - q₀‖ ^ (1 - p.toReal))).integrable_mul
        (Lp.memLp h)
    have hij : ∀ j ∈ (Finset.univ : Finset (Fin (m - 1))),
        Integrable (fun r ↦
          c j * (nodalKernel hn hR hp hpn q_hat m j r * E_hat r ^ 2 * h r))
          (radialMeasure n R) := fun j _ ↦
      ((memLp_nodalGrad hn hR hp hpn q_hat m j).integrable_mul (Lp.memLp h)).const_mul (c j)
    have hsplit : (fun r ↦ g r * h r) = fun r ↦
        (‖q_hat - q₀‖ ^ (1 - p.toReal) * phiP p.toReal (q_hat r - q₀ r)) * h r -
          ∑ j : Fin (m - 1),
            c j * (nodalKernel hn hR hp hpn q_hat m j r * E_hat r ^ 2 * h r) := by
      ext r; dsimp only [g]; rw [sub_mul, Finset.sum_mul]
      congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_; ring
    have hi2 : Integrable (fun r ↦ ∑ j : Fin (m - 1),
        c j * (nodalKernel hn hR hp hpn q_hat m j r * E_hat r ^ 2 * h r))
        (radialMeasure n R) :=
      MeasureTheory.integrable_finsetSum _ hij
    rw [hsplit, MeasureTheory.integral_sub hi1 hi2, integral_finsetSum _ hij]
    have hLHS : ∫ r, (‖q_hat - q₀‖ ^ (1 - p.toReal) * phiP p.toReal (q_hat r - q₀ r)) * h r
          ∂(radialMeasure n R) =
        ((‖q_hat - q₀‖ ^ (1 - p.toReal)) • (p.toReal⁻¹ • lpNormRpowDeriv (q_hat - q₀))) h := by
      rw [norm_sub_Lp_deriv_apply hp1 hp q_hat q₀ h, ← MeasureTheory.integral_const_mul]
      refine MeasureTheory.integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub q_hat q₀] with r hr
      dsimp only [Pi.sub_apply] at hr ⊢; rw [hr]; ring
    have hRHS : ∑ j : Fin (m - 1), ∫ r,
          c j * (nodalKernel hn hR hp hpn q_hat m j r * E_hat r ^ 2 * h r)
          ∂(radialMeasure n R) =
        ∑ j : Fin (m - 1), c j * Df h j := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [MeasureTheory.integral_const_mul]
      congr 1
      change _ = ((ContinuousLinearMap.proj (R := ℝ)
        (φ := fun _ : Fin (m - 1) ↦ ℝ) j).comp Df) h
      rw [hproj j, fderiv_nodalRadius_apply]
    rw [hLHS, hRHS, hc h, sub_self]
  have hae_EL : ∀ᵐ r ∂(radialMeasure n R),
      ‖q_hat - q₀‖ ^ (1 - p.toReal) * phiP p.toReal (q_hat r - q₀ r) =
        ∑ j : Fin (m - 1), c j * nodalKernel hn hR hp hpn q_hat m j r * E_hat r ^ 2 := by
    filter_upwards [ae_eq_zero_of_integral_mul_eq_zero_Lp Fact.out hg_mem hg_zero] with r hr
    exact sub_eq_zero.mp hr
  let Γ : Fin m → ℝ := fun k ↦
    ∑ j : Fin (m - 1), c j * nodalKernel hn hR hp hpn q_hat m j
      ((τExt k.castSucc + τExt k.succ) / 2)
  refine ⟨c, Γ, hae_EL, fun k ↦ ?_⟩
  let I_k := Ioo (τExt k.castSucc) (τExt k.succ)
  have hτ_k_lt : τExt k.castSucc < τExt k.succ := hτ_mono k.castSucc_lt_succ
  have hτ_k_nonneg : 0 ≤ τExt k.castSucc :=
    hτ0.symm.trans_le (hτ_mono.monotone (Fin.zero_le k.castSucc))
  have hτ_k_le_R : τExt k.succ ≤ R :=
    (hτ_mono.monotone (Fin.le_last k.succ)).trans_eq hτR
  have hI_k_sub : I_k ⊆ Ioo 0 R := Ioo_subset_Ioo hτ_k_nonneg hτ_k_le_R
  have hker_const : ∀ r ∈ I_k,
      ∑ j : Fin (m - 1), c j * nodalKernel hn hR hp hpn q_hat m j r = Γ k := fun r hr ↦ by
    let mid := (τExt k.castSucc + τExt k.succ) / 2
    have hmid : mid ∈ I_k := ⟨by dsimp only [mid]; linarith, by dsimp only [mid]; linarith⟩
    refine Finset.sum_congr rfl fun j _ ↦ congrArg (c j * ·) ?_
    have hTj : nodalRadius hn hR hp hpn q_hat m j = τExt ⟨j.1 + 1, by omega⟩ := by
      rw [nodalRadius_apply, hnodal]
      exact (nodalPartitionExt_succ R tau j).symm
    rcases le_or_gt k.1 j.1 with hkj | hjk
    · have hle : k.succ ≤ (⟨j.1 + 1, by omega⟩ : Fin (m + 1)) := Fin.mk_le_mk.mpr (by omega)
      have hτ_le := hτ_mono.monotone hle
      rw [nodalKernel_eq_left hn hR hp hpn q_hat m j (hTj ▸ hr.2.trans_le hτ_le),
        nodalKernel_eq_left hn hR hp hpn q_hat m j (hTj ▸ hmid.2.trans_le hτ_le)]
    · have hle : (⟨j.1 + 1, by omega⟩ : Fin (m + 1)) ≤ k.castSucc := Fin.mk_le_mk.mpr (by omega)
      have hτ_le := hτ_mono.monotone hle
      rw [nodalKernel_eq_right hn hR hp hpn q_hat m j (hTj ▸ hτ_le.trans hr.1.le),
        nodalKernel_eq_right hn hR hp hpn q_hat m j (hTj ▸ hτ_le.trans hmid.1.le)]
  have hq_piece : ∀ᵐ r, r ∈ I_k →
      q_hat r - q₀ r = ‖q_hat - q₀‖ * Real.sign (Γ k) * |Γ k| ^ (conjugateExp p.toReal - 1) *
        |E_hat r| ^ (2 * conjugateExp p.toReal - 2) := by
    filter_upwards [ae_radialMeasure_iff.mp hae_EL] with r hr hrI
    have hEL := hr (hI_k_sub hrI)
    have hsum_eq : ∑ j : Fin (m - 1), c j * nodalKernel hn hR hp hpn q_hat m j r * E_hat r ^ 2 =
        Γ k * E_hat r ^ 2 := by
      rw [← hker_const r hrI, Finset.sum_mul]
    rw [hsum_eq] at hEL
    exact eq_smul_rpow_mul_sq_of_phiP_eq hp_gt hnorm_pos hEL
  refine ⟨hker_const, hq_piece, fun hΓ ↦ ?_, fun hΓ0 ↦ ?_⟩
  · let scale_k :=
      (‖q_hat - q₀‖ * |Γ k| ^ (conjugateExp p.toReal - 1)) ^ (1 / (2 * conjugateExp p.toReal - 2))
    have hα_pos : 0 < 2 * conjugateExp p.toReal - 2 := two_mul_conjugateExp_sub_two_pos hp_gt
    have hA_pos : 0 < ‖q_hat - q₀‖ * |Γ k| ^ (conjugateExp p.toReal - 1) :=
      mul_pos hnorm_pos (Real.rpow_pos_of_pos (abs_pos.mpr hΓ) _)
    have hscale_pos : 0 < scale_k := Real.rpow_pos_of_pos hA_pos _
    have hscale_pow : scale_k ^ (2 * conjugateExp p.toReal - 2) =
        ‖q_hat - q₀‖ * |Γ k| ^ (conjugateExp p.toReal - 1) := by
      dsimp only [scale_k]
      rw [← Real.rpow_mul hA_pos.le, one_div_mul_cancel hα_pos.ne', Real.rpow_one]
    have hq_scaled : ∀ᵐ r, r ∈ I_k →
        q_hat r - q₀ r = Real.sign (Γ k) * |scale_k * E_hat r| ^
          (2 * conjugateExp p.toReal - 2) := by
      filter_upwards [hq_piece] with r hr hrI
      rw [hr hrI, abs_mul, abs_of_pos hscale_pos,
        Real.mul_rpow hscale_pos.le (abs_nonneg _), hscale_pow]
      ring
    exact scaled_eigen_ode_and_w11 hn hR hp hpn q₀ heig hτ_k_nonneg hτ_k_le_R scale_k
      (Real.sign (Γ k)) hq_scaled
  · have hq_eq0 : ∀ᵐ r, r ∈ I_k → q_hat r = q₀ r := by
      filter_upwards [hq_piece] with r hr hrI
      have hdiff0 := hr hrI
      rw [hΓ0, Real.sign_zero, mul_zero, zero_mul, zero_mul] at hdiff0
      exact sub_eq_zero.mp hdiff0
    have hq_scaled0 : ∀ᵐ r, r ∈ I_k →
        q_hat r - q₀ r = (0 : ℝ) * |(1 : ℝ) * E_hat r| ^ (2 * conjugateExp p.toReal - 2) := by
      filter_upwards [hq_eq0] with r hr hrI
      rw [hr hrI, sub_self, zero_mul]
    have hode :=
      scaled_eigen_ode_and_w11 hn hR hp hpn q₀ heig hτ_k_nonneg hτ_k_le_R 1 0 hq_scaled0
    refine ⟨hq_eq0, fun r hr ↦ ?_, ?_, ?_⟩
    · simpa only [one_mul] using hode.1 r hr
    · exact hode.2.1.mono fun r hr hrI ↦ by
        simpa only [one_mul, zero_mul, add_zero] using hr hrI
    · exact isLocalW11On_congr isOpen_Ioo hode.2.2.1 (fun r _ ↦ one_mul _) fun r _ ↦ by
        dsimp only [E_hat_fun, lam_hat]
        simp only [radialCriticalAccel_apply, one_mul, zero_mul, add_zero]

end FullEulerLagrange

/-! ### 4. Single-Node Critical Potential Structure and Norm Identity -/

section SingleCriticalAndNorm

/-- **Single-node critical potential theorem**:
if `q_hat ≠ q₀` minimizes `q ↦ ‖q - q₀‖` over `singleNodalLevelSet hn hR hp hpn m j Tstar`,
then `Tstar ∈ (0, R)`, `E_hat Tstar = 0`, and there exist `ε ∈ {-1, 1}`, `a, b > 0`, and
piecewise rescaled profile `(U, U')` solving the opposing-sign Lane--Emden ODEs on `(0, Tstar)`
and `(Tstar, R)` with `r^{n-1} U'(r) → 0` as `r → 0⁺`, `U(Tstar) = 0 = U(R)`, matching
`ballNodalRestrict` and `annulusNodalRestrict`, exact subinterval zero counts `j.1` in
`(0, Tstar)` and `m - 1 - (j.1 + 1)` in `(Tstar, R)`, the mass-balance identity
`∫_{(0, Tstar)} U² w = ∫_{(Tstar, R)} U² w`, and recovery `q_hat = q₀ ± ε |U|^{2p†-2}`. -/
theorem thm_single_critical {n m : ℕ} {R : ℝ} {p : ℝ≥0∞} (hn : 2 ≤ n) (hR : 0 < R) (hp : p ≠ ∞)
    (hpn : (n : ℝ) / 2 < p.toReal) (j : Fin (m - 1)) {Tstar : ℝ}
    {q₀ q_hat : Lp ℝ p (radialMeasure n R)}
    (hq_mem : q_hat ∈ singleNodalLevelSet hn hR hp hpn m j Tstar) (hq_ne : q_hat ≠ q₀)
    (hmin : IsMinOn (fun q ↦ ‖q - q₀‖) (singleNodalLevelSet hn hR hp hpn m j Tstar) q_hat) :
    let E_hat_fun := radialEigFun hn hR hp hpn q_hat m
    let E_hat := radialRep n R (by omega) E_hat_fun
    let E_hat' := radialEigDerivRep n R (by omega) E_hat_fun
    let lam_hat := radialEigval hn hR hp hpn q_hat m
    let IL := Ioo 0 Tstar
    let IR := Ioo Tstar R
    ∃ (hT : Tstar ∈ Ioo 0 R) (hE_T : E_hat Tstar = 0) (ε a b : ℝ) (U U' : ℝ → ℝ),
      (ε = -1 ∨ ε = 1) ∧ 0 < a ∧ 0 < b ∧
      (∀ r ∈ IL, U r = a ^ (1 / (2 * conjugateExp p.toReal - 2)) * E_hat r ∧
        U' r = a ^ (1 / (2 * conjugateExp p.toReal - 2)) * E_hat' r) ∧
      (∀ r ∈ IR, U r = b ^ (1 / (2 * conjugateExp p.toReal - 2)) * E_hat r ∧
        U' r = b ^ (1 / (2 * conjugateExp p.toReal - 2)) * E_hat' r) ∧
      (∀ᵐ r, r ∈ IL →
        q_hat r - q₀ r = ε * a * |E_hat r| ^ (2 * conjugateExp p.toReal - 2) ∧
        q_hat r = q₀ r + ε * |U r| ^ (2 * conjugateExp p.toReal - 2)) ∧
      (∀ᵐ r, r ∈ IR →
        q_hat r - q₀ r = -(ε * b * |E_hat r| ^ (2 * conjugateExp p.toReal - 2)) ∧
        q_hat r = q₀ r - ε * |U r| ^ (2 * conjugateExp p.toReal - 2)) ∧
      (∀ r ∈ IL, HasDerivAt U (U' r) r) ∧
      (∀ᵐ r, r ∈ IL → HasDerivAt (fun s ↦ radialWeight n s * U' s)
        (radialWeight n r * ((q₀ r - lam_hat) * U r +
          ε * |U r| ^ (2 * conjugateExp p.toReal - 2) * U r)) r) ∧
      IsLocalW11On U' (radialCriticalAccel n p.toReal lam_hat ε q₀ U U') IL ∧
      (∀ q₀_fn q₀' : ℝ → ℝ, (∀ᵐ r, r ∈ IL → q₀ r = q₀_fn r) →
        IsLocalW11On q₀_fn q₀' IL →
        IsRadialCriticalSolOn n p.toReal lam_hat ε q₀_fn q₀' IL U U') ∧
      (∀ r ∈ IR, HasDerivAt U (U' r) r) ∧
      (∀ᵐ r, r ∈ IR → HasDerivAt (fun s ↦ radialWeight n s * U' s)
        (radialWeight n r * ((q₀ r - lam_hat) * U r -
          ε * |U r| ^ (2 * conjugateExp p.toReal - 2) * U r)) r) ∧
      IsLocalW11On U' (radialCriticalAccel n p.toReal lam_hat (-ε) q₀ U U') IR ∧
      (∀ q₀_fn q₀' : ℝ → ℝ, (∀ᵐ r, r ∈ IR → q₀ r = q₀_fn r) →
        IsLocalW11On q₀_fn q₀' IR →
        IsRadialCriticalSolOn n p.toReal lam_hat (-ε) q₀_fn q₀' IR U U') ∧
      Tendsto (fun r ↦ radialWeight n r * U' r) (𝓝[>] 0) (𝓝 0) ∧
      U Tstar = 0 ∧ U R = 0 ∧
      (let _ : Fact (1 ≤ p) := fact_one_le_of_nat_div_two_lt hn hp hpn
       let uL := ballNodalRestrict (by omega) hT.1 hT.2.le E_hat_fun hE_T
       let uR := annulusNodalRestrict (by omega) hT.1 hT.2 le_rfl E_hat_fun hE_T
         (radialRep_R E_hat_fun)
       uL ≠ 0 ∧ IsWeakRadialEigenSol hn hT.1 hp hpn (radialRestrictMeasure hT.2.le q_hat)
         lam_hat uL ∧
       uR ≠ 0 ∧ ∀ v : AnnulusH10 Tstar R,
         annulusForm hT.1 hT.2 (radialRestrictLp hT.1.le le_rfl q_hat) uR v =
           lam_hat * ⟪annulusValL n Tstar R hT.1 hT.2 uR,
             annulusValL n Tstar R hT.1 hT.2 v⟫_ℝ) ∧
      {r ∈ IL | U r = 0}.ncard = j.1 ∧
      {r ∈ IR | U r = 0}.ncard = m - 1 - (j.1 + 1) ∧
      ∫ r in IL, U r ^ 2 * radialWeight n r = ∫ r in IR, U r ^ 2 * radialWeight n r ∧
      MemLp U (twoMulConjExp p) (radialMeasure n R) := by
  let _ : Fact (1 ≤ p) := fact_one_le_of_nat_div_two_lt hn hp hpn
  have hm : 2 ≤ m := by have := j.isLt; omega
  have hp1 : 1 < p := one_lt_of_nat_div_two_lt hn hp hpn
  have hp_gt : 1 < p.toReal := one_lt_toReal_of_nat_div_two_lt hn hpn
  have hnorm_pos : 0 < ‖q_hat - q₀‖ := norm_sub_pos_iff.mpr hq_ne
  have hT_eq : nodalRadius hn hR hp hpn q_hat m j = Tstar :=
    (mem_singleNodalLevelSet_iff hn hR hp hpn).mp hq_mem
  have hT : Tstar ∈ Ioo 0 R := hT_eq ▸ nodalRadius_mem_Ioo hn hR hp hpn q_hat m j
  let E_hat_fun := radialEigFun hn hR hp hpn q_hat m
  let E_hat := radialRep n R (by omega) E_hat_fun
  let E_hat' := radialEigDerivRep n R (by omega) E_hat_fun
  let lam_hat := radialEigval hn hR hp hpn q_hat m
  have heig : IsWeakRadialEigenSol hn hR hp hpn q_hat lam_hat E_hat_fun :=
    isWeakRadialEigenSol_radialEigFun hn hR hp hpn q_hat m
  have hE_T : E_hat Tstar = 0 :=
    (radialRep_radialEigFun_eq_zero_iff hn hR hp hpn q_hat (by omega) hT).mpr ⟨j, hT_eq.symm⟩
  let f : Lp ℝ p (radialMeasure n R) → ℝ := fun q ↦ nodalRadius hn hR hp hpn q m j
  let Df := fderiv ℝ f q_hat
  have hf : ContDiffAt ℝ 1 f q_hat := contDiffAt_nodalRadius hn hR hp hpn m q_hat j
  have hf' : HasFDerivAt f Df q_hat := (hf.differentiableAt one_ne_zero).hasFDerivAt
  have hDf : Df ≠ 0 := fderiv_nodalRadius_ne_zero hn hR hp hpn q_hat m j
  have hmin' : ∃ U ∈ 𝓝 q_hat, ∀ q ∈ U, f q = f q_hat → ‖q_hat - q₀‖ ≤ ‖q - q₀‖ :=
    ⟨Set.univ, Filter.univ_mem, fun q _ hfq ↦
      hmin ((mem_singleNodalLevelSet_iff hn hR hp hpn).mpr (hfq.trans hT_eq))⟩
  obtain ⟨c, hc⟩ := lagrange_multiplier_real hmin' (hasFDerivAt_norm_sub_Lp hp1 hp hq_ne)
    hf hf' hDf
  let g : ℝ → ℝ := fun r ↦
    ‖q_hat - q₀‖ ^ (1 - p.toReal) * phiP p.toReal (q_hat r - q₀ r) -
      c * nodalKernel hn hR hp hpn q_hat m j r * E_hat r ^ 2
  have hg_mem : MemLp g (ENNReal.conjExponent p) (radialMeasure n R) := by
    have h1 := memLp_sub_phiP_conj hn hp hpn q_hat q₀ (‖q_hat - q₀‖ ^ (1 - p.toReal))
    have h2 : MemLp (fun r ↦ c * nodalKernel hn hR hp hpn q_hat m j r * E_hat r ^ 2)
        (ENNReal.conjExponent p) (radialMeasure n R) := by
      simpa only [mul_assoc] using (memLp_nodalGrad hn hR hp hpn q_hat m j).const_mul c
    exact h1.sub h2
  have hg_zero : ∀ h : Lp ℝ p (radialMeasure n R), ∫ r, g r * h r ∂(radialMeasure n R) = 0 := by
    intro h
    have hi1 : Integrable (fun r ↦
        (‖q_hat - q₀‖ ^ (1 - p.toReal) * phiP p.toReal (q_hat r - q₀ r)) * h r)
        (radialMeasure n R) :=
      (memLp_sub_phiP_conj hn hp hpn q_hat q₀ (‖q_hat - q₀‖ ^ (1 - p.toReal))).integrable_mul
        (Lp.memLp h)
    have hi2 : Integrable (fun r ↦
        c * (nodalKernel hn hR hp hpn q_hat m j r * E_hat r ^ 2 * h r)) (radialMeasure n R) :=
      ((memLp_nodalGrad hn hR hp hpn q_hat m j).integrable_mul (Lp.memLp h)).const_mul c
    have hsplit : (fun r ↦ g r * h r) = fun r ↦
        (‖q_hat - q₀‖ ^ (1 - p.toReal) * phiP p.toReal (q_hat r - q₀ r)) * h r -
          c * (nodalKernel hn hR hp hpn q_hat m j r * E_hat r ^ 2 * h r) := by
      ext r; dsimp only [g]; ring
    rw [hsplit, MeasureTheory.integral_sub hi1 hi2, MeasureTheory.integral_const_mul]
    have hLHS : ∫ r, (‖q_hat - q₀‖ ^ (1 - p.toReal) * phiP p.toReal (q_hat r - q₀ r)) * h r
          ∂(radialMeasure n R) =
        ((‖q_hat - q₀‖ ^ (1 - p.toReal)) • (p.toReal⁻¹ • lpNormRpowDeriv (q_hat - q₀))) h := by
      rw [norm_sub_Lp_deriv_apply hp1 hp q_hat q₀ h, ← MeasureTheory.integral_const_mul]
      refine MeasureTheory.integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub q_hat q₀] with r hr
      dsimp only [Pi.sub_apply] at hr ⊢; rw [hr]; ring
    have hRHS : c * ∫ r, nodalKernel hn hR hp hpn q_hat m j r * E_hat r ^ 2 * h r
        ∂(radialMeasure n R) = c * Df h := by
      congr 1; exact (fderiv_nodalRadius_apply hn hR hp hpn q_hat m j h).symm
    rw [hLHS, hRHS, hc h, sub_self]
  have hae_EL : ∀ᵐ r ∂(radialMeasure n R),
      ‖q_hat - q₀‖ ^ (1 - p.toReal) * phiP p.toReal (q_hat r - q₀ r) =
        c * nodalKernel hn hR hp hpn q_hat m j r * E_hat r ^ 2 := by
    filter_upwards [ae_eq_zero_of_integral_mul_eq_zero_Lp Fact.out hg_mem hg_zero] with r hr
    exact sub_eq_zero.mp hr
  have hc_ne : c ≠ 0 := by
    intro hc0
    apply hq_ne
    rw [← sub_eq_zero]
    apply Lp.ext
    filter_upwards [Lp.coeFn_sub q_hat q₀, hae_EL, Lp.coeFn_zero ℝ p (radialMeasure n R)]
      with r hsub hr h0
    rw [hc0, zero_mul, zero_mul] at hr
    have hinv := eq_smul_rpow_mul_sq_of_phiP_eq hp_gt hnorm_pos
      (show ‖q_hat - q₀‖ ^ (1 - p.toReal) * phiP p.toReal (q_hat r - q₀ r) = 0 * E_hat r ^ 2 by
        simpa using hr)
    rw [Real.sign_zero, mul_zero, zero_mul, zero_mul] at hinv
    rw [hsub, Pi.sub_apply, hinv, h0]; rfl
  let ε : ℝ := Real.sign c
  have hε : ε = -1 ∨ ε = 1 := by
    rcases lt_or_gt_of_ne hc_ne with hlt | hgt
    · exact Or.inl (Real.sign_of_neg hlt)
    · exact Or.inr (Real.sign_of_pos hgt)
  let A_hat := nodalLeftMass hn hR hp hpn q_hat m j
  let B_hat := nodalRightMass hn hR hp hpn q_hat m j
  let denom := radialWeight n Tstar * E_hat' Tstar ^ 2
  have hA_pos : 0 < A_hat := nodalLeftMass_pos hn hR hp hpn q_hat m j
  have hB_pos : 0 < B_hat := nodalRightMass_pos hn hR hp hpn q_hat m j
  have hd_ne : E_hat' Tstar ≠ 0 :=
    radialEigDerivRep_ne_zero_of_eq_zero heig (radialEigFun_ne_zero hn hR hp hpn q_hat m)
      (Ioo_subset_Ioc_self hT) hE_T
  have hdenom_pos : 0 < denom := mul_pos (radialWeight_pos hT.1) (sq_pos_of_ne_zero hd_ne)
  have hcp_gt : 1 < conjugateExp p.toReal := one_lt_conjugateExp hp_gt
  have hα_pos : 0 < 2 * conjugateExp p.toReal - 2 := two_mul_conjugateExp_sub_two_pos hp_gt
  let a : ℝ := ‖q_hat - q₀‖ * |c * (B_hat / denom)| ^ (conjugateExp p.toReal - 1)
  let b : ℝ := ‖q_hat - q₀‖ * |c * (A_hat / denom)| ^ (conjugateExp p.toReal - 1)
  have ha_pos : 0 < a := mul_pos hnorm_pos
    (Real.rpow_pos_of_pos (abs_pos.mpr (mul_ne_zero hc_ne (div_pos hB_pos hdenom_pos).ne')) _)
  have hb_pos : 0 < b := mul_pos hnorm_pos
    (Real.rpow_pos_of_pos (abs_pos.mpr (mul_ne_zero hc_ne (div_pos hA_pos hdenom_pos).ne')) _)
  let scaleL := a ^ (1 / (2 * conjugateExp p.toReal - 2))
  let scaleR := b ^ (1 / (2 * conjugateExp p.toReal - 2))
  have hscaleL_pos : 0 < scaleL := Real.rpow_pos_of_pos ha_pos _
  have hscaleR_pos : 0 < scaleR := Real.rpow_pos_of_pos hb_pos _
  have hscaleL_pow : scaleL ^ (2 * conjugateExp p.toReal - 2) = a := by
    dsimp only [scaleL]
    rw [← Real.rpow_mul ha_pos.le, one_div_mul_cancel hα_pos.ne', Real.rpow_one]
  have hscaleR_pow : scaleR ^ (2 * conjugateExp p.toReal - 2) = b := by
    dsimp only [scaleR]
    rw [← Real.rpow_mul hb_pos.le, one_div_mul_cancel hα_pos.ne', Real.rpow_one]
  let U : ℝ → ℝ := fun r ↦ (if r < Tstar then scaleL else scaleR) * E_hat r
  let U' : ℝ → ℝ := fun r ↦ (if r < Tstar then scaleL else scaleR) * E_hat' r
  let UL : ℝ → ℝ := fun r ↦ scaleL * E_hat r
  let UL' : ℝ → ℝ := fun r ↦ scaleL * E_hat' r
  let UR : ℝ → ℝ := fun r ↦ scaleR * E_hat r
  let UR' : ℝ → ℝ := fun r ↦ scaleR * E_hat' r
  have hUL_eq : EqOn UL U (Ioo 0 Tstar) := fun r hr ↦ by
    dsimp only [UL, U]; rw [ite_eq_left_iff.mpr fun h ↦ absurd hr.2 h]
  have hUL'_eq : EqOn UL' U' (Ioo 0 Tstar) := fun r hr ↦ by
    dsimp only [UL', U']; rw [ite_eq_left_iff.mpr fun h ↦ absurd hr.2 h]
  have hUR_eq : EqOn UR U (Ioo Tstar R) := fun r hr ↦ by
    dsimp only [UR, U]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h hr.1.not_gt]
  have hUR'_eq : EqOn UR' U' (Ioo Tstar R) := fun r hr ↦ by
    dsimp only [UR', U']; rw [ite_eq_right_iff.mpr fun h ↦ absurd h hr.1.not_gt]
  have hq_left_diff : ∀ᵐ r, r ∈ Ioo 0 Tstar →
      q_hat r - q₀ r = ε * a * |E_hat r| ^ (2 * conjugateExp p.toReal - 2) := by
    filter_upwards [ae_radialMeasure_iff.mp hae_EL] with r hr hrI
    have hEL := hr ⟨hrI.1, hrI.2.trans hT.2⟩
    rw [nodalKernel_eq_left hn hR hp hpn q_hat m j (hT_eq.symm ▸ hrI.2), hT_eq] at hEL
    have hinv := eq_smul_rpow_mul_sq_of_phiP_eq hp_gt hnorm_pos hEL
    have hsgn : Real.sign (c * (B_hat / denom)) = ε := by
      have hk := div_pos hB_pos hdenom_pos
      rcases lt_or_gt_of_ne hc_ne with hlt | hgt
      · rw [Real.sign_of_neg (mul_neg_of_neg_of_pos hlt hk),
          show ε = -1 from Real.sign_of_neg hlt]
      · rw [Real.sign_of_pos (mul_pos hgt hk), show ε = 1 from Real.sign_of_pos hgt]
    rw [hsgn] at hinv
    rw [hinv]
    dsimp only [a]
    ring
  have hq_right_diff : ∀ᵐ r, r ∈ Ioo Tstar R →
      q_hat r - q₀ r = -(ε * b * |E_hat r| ^ (2 * conjugateExp p.toReal - 2)) := by
    filter_upwards [ae_radialMeasure_iff.mp hae_EL] with r hr hrI
    have hEL := hr ⟨hT.1.trans hrI.1, hrI.2⟩
    rw [nodalKernel_eq_right hn hR hp hpn q_hat m j (hT_eq.symm ▸ hrI.1.le), hT_eq] at hEL
    have hEL' : ‖q_hat - q₀‖ ^ (1 - p.toReal) * phiP p.toReal (q_hat r - q₀ r) =
        (-(c * (A_hat / denom))) * E_hat r ^ 2 := by
      rw [hEL]; ring
    have hinv := eq_smul_rpow_mul_sq_of_phiP_eq hp_gt hnorm_pos hEL'
    have hsgn : Real.sign (-(c * (A_hat / denom))) = -ε := by
      have hk := div_pos hA_pos hdenom_pos
      rcases lt_or_gt_of_ne hc_ne with hlt | hgt
      · rw [Real.sign_neg, Real.sign_of_neg (mul_neg_of_neg_of_pos hlt hk),
          show ε = -1 from Real.sign_of_neg hlt]
      · rw [Real.sign_neg, Real.sign_of_pos (mul_pos hgt hk),
          show ε = 1 from Real.sign_of_pos hgt]
    rw [hsgn, abs_neg] at hinv
    rw [hinv]
    dsimp only [b]
    ring
  have hq_left_rec : ∀ᵐ r, r ∈ Ioo 0 Tstar →
      q_hat r = q₀ r + ε * |U r| ^ (2 * conjugateExp p.toReal - 2) := by
    filter_upwards [hq_left_diff] with r hr hrI
    have heq := hr hrI
    rw [← hUL_eq hrI]
    dsimp only [UL]
    rw [abs_mul, abs_of_pos hscaleL_pos, Real.mul_rpow hscaleL_pos.le (abs_nonneg _),
      hscaleL_pow]
    linarith
  have hq_right_rec : ∀ᵐ r, r ∈ Ioo Tstar R →
      q_hat r = q₀ r - ε * |U r| ^ (2 * conjugateExp p.toReal - 2) := by
    filter_upwards [hq_right_diff] with r hr hrI
    have heq := hr hrI
    rw [← hUR_eq hrI]
    dsimp only [UR]
    rw [abs_mul, abs_of_pos hscaleR_pos, Real.mul_rpow hscaleR_pos.le (abs_nonneg _),
      hscaleR_pow]
    linarith
  have hL_ode := scaled_eigen_ode_and_w11 hn hR hp hpn q₀ heig le_rfl hT.2.le scaleL ε (by
    filter_upwards [hq_left_rec] with r hr hrI
    have h1 := hr hrI
    rw [← hUL_eq hrI] at h1
    dsimp only [UL, E_hat, E_hat_fun] at h1
    exact sub_eq_iff_eq_add'.mpr h1)
  have hR_ode := scaled_eigen_ode_and_w11 hn hR hp hpn q₀ heig hT.1.le le_rfl scaleR (-ε) (by
    filter_upwards [hq_right_rec] with r hr hrI
    have h1 := hr hrI
    rw [← hUR_eq hrI] at h1
    dsimp only [UR, E_hat, E_hat_fun] at h1
    linarith)
  have hL_deriv : ∀ r ∈ Ioo 0 Tstar, HasDerivAt U (U' r) r := fun r hr ↦ by
    rw [← hUL'_eq hr]
    exact (hL_ode.1 r hr).congr_of_eventuallyEq
      (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hr) hUL_eq.symm)
  have hL_wderiv : ∀ᵐ r, r ∈ Ioo 0 Tstar → HasDerivAt (fun s ↦ radialWeight n s * U' s)
      (radialWeight n r * ((q₀ r - lam_hat) * U r +
        ε * |U r| ^ (2 * conjugateExp p.toReal - 2) * U r)) r := by
    filter_upwards [hL_ode.2.1] with r hr hrI
    have hder := (hr hrI).congr_of_eventuallyEq
      (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hrI) fun s hs ↦
        congrArg (radialWeight n s * ·) (hUL'_eq hs).symm)
    refine hder.congr_deriv ?_
    have h1 : UL r = U r := hUL_eq hrI
    change radialWeight n r * ((q₀ r - lam_hat) * UL r +
        ε * |UL r| ^ (2 * conjugateExp p.toReal - 2) * UL r) =
      radialWeight n r * ((q₀ r - lam_hat) * U r +
        ε * |U r| ^ (2 * conjugateExp p.toReal - 2) * U r)
    rw [h1]
  have hL_w11 :
      IsLocalW11On U' (radialCriticalAccel n p.toReal lam_hat ε q₀ U U') (Ioo 0 Tstar) :=
    isLocalW11On_congr isOpen_Ioo hL_ode.2.2.1 hUL'_eq fun r hr ↦ by
      simp only [radialCriticalAccel_apply]
      rw [← hUL_eq hr, ← hUL'_eq hr]
  have hL_sol : ∀ q₀_fn q₀' : ℝ → ℝ, (∀ᵐ r, r ∈ Ioo 0 Tstar → q₀ r = q₀_fn r) →
      IsLocalW11On q₀_fn q₀' (Ioo 0 Tstar) →
      IsRadialCriticalSolOn n p.toReal lam_hat ε q₀_fn q₀' (Ioo 0 Tstar) U U' :=
    fun q₀_fn q₀' hq_ae hq₀' ↦
      isRadialCriticalSolOn_congr isOpen_Ioo (hL_ode.2.2.2 q₀_fn q₀' hq_ae hq₀') hUL_eq hUL'_eq
  have hR_deriv : ∀ r ∈ Ioo Tstar R, HasDerivAt U (U' r) r := fun r hr ↦ by
    rw [← hUR'_eq hr]
    exact (hR_ode.1 r hr).congr_of_eventuallyEq
      (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hr) hUR_eq.symm)
  have hR_wderiv : ∀ᵐ r, r ∈ Ioo Tstar R → HasDerivAt (fun s ↦ radialWeight n s * U' s)
      (radialWeight n r * ((q₀ r - lam_hat) * U r -
        ε * |U r| ^ (2 * conjugateExp p.toReal - 2) * U r)) r := by
    filter_upwards [hR_ode.2.1] with r hr hrI
    have hder := (hr hrI).congr_of_eventuallyEq
      (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hrI) fun s hs ↦
        congrArg (radialWeight n s * ·) (hUR'_eq hs).symm)
    refine hder.congr_deriv ?_
    have h1 : UR r = U r := hUR_eq hrI
    change radialWeight n r * ((q₀ r - lam_hat) * UR r +
        (-ε) * |UR r| ^ (2 * conjugateExp p.toReal - 2) * UR r) =
      radialWeight n r * ((q₀ r - lam_hat) * U r -
        ε * |U r| ^ (2 * conjugateExp p.toReal - 2) * U r)
    rw [h1]; ring
  have hR_w11 : IsLocalW11On U' (radialCriticalAccel n p.toReal lam_hat (-ε) q₀ U U')
      (Ioo Tstar R) :=
    isLocalW11On_congr isOpen_Ioo hR_ode.2.2.1 hUR'_eq fun r hr ↦ by
      simp only [radialCriticalAccel_apply]
      rw [← hUR_eq hr, ← hUR'_eq hr]
  have hR_sol : ∀ q₀_fn q₀' : ℝ → ℝ, (∀ᵐ r, r ∈ Ioo Tstar R → q₀ r = q₀_fn r) →
      IsLocalW11On q₀_fn q₀' (Ioo Tstar R) →
      IsRadialCriticalSolOn n p.toReal lam_hat (-ε) q₀_fn q₀' (Ioo Tstar R) U U' :=
    fun q₀_fn q₀' hq_ae hq₀' ↦
      isRadialCriticalSolOn_congr isOpen_Ioo (hR_ode.2.2.2 q₀_fn q₀' hq_ae hq₀') hUR_eq hUR'_eq
  have hbd_zero : Tendsto (fun r ↦ radialWeight n r * U' r) (𝓝[>] 0) (𝓝 0) := by
    have hE0 := (tendsto_weighted_derivRep_nhdsGT_zero hn hR hp hpn heig).const_mul scaleL
    rw [mul_zero] at hE0
    refine hE0.congr' ?_
    filter_upwards [inter_mem_nhdsWithin (Ioi 0) (Iio_mem_nhds hT.1)] with r hr
    rw [← hUL'_eq ⟨hr.1, hr.2⟩]
    dsimp only [UL']; ring
  have hU_Tstar : U Tstar = 0 := by simp [U, hE_T]
  have hU_R : U R = 0 := by simp [U, E_hat, radialRep_R]
  have hball_ne : ballNodalRestrict (by omega) hT.1 hT.2.le E_hat_fun hE_T ≠ 0 := by
    refine ballNodalRestrict_ne_zero (by omega) hT.1 hT.2.le ?_
    let r₁ : ℝ := min (nodalRadius hn hR hp hpn q_hat m ⟨0, by omega⟩) Tstar / 2
    have hj0_pos : 0 < nodalRadius hn hR hp hpn q_hat m ⟨0, by omega⟩ :=
      (nodalRadius_mem_Ioo hn hR hp hpn q_hat m ⟨0, by omega⟩).1
    have hr1_pos : 0 < r₁ := half_pos (lt_min hj0_pos hT.1)
    have hr1_ltT : r₁ < Tstar := (half_lt_self (lt_min hj0_pos hT.1)).trans_le (min_le_right _ _)
    have hr1_lt0 : r₁ < nodalRadius hn hR hp hpn q_hat m ⟨0, by omega⟩ :=
      (half_lt_self (lt_min hj0_pos hT.1)).trans_le (min_le_left _ _)
    have hpos := radialRep_radialEigFun_pos_first hn hR hp hpn q_hat (m := m) (by omega) hr1_pos
      (by rw [dite_eq_left hm]; exact hr1_lt0)
    exact ⟨r₁, ⟨hr1_pos, hr1_ltT⟩, hpos.ne'⟩
  have hann_ne : annulusNodalRestrict (by omega) hT.1 hT.2 le_rfl E_hat_fun hE_T
      (radialRep_R E_hat_fun) ≠ 0 := by
    refine annulusNodalRestrict_ne_zero (by omega) hT.1 hT.2 le_rfl ?_
    have hnot : ¬ ∀ r ∈ Ioo Tstar R, E_hat r = 0 := fun h0 ↦ by
      have hB0 : B_hat = 0 := by
        dsimp only [B_hat]; rw [nodalRightMass_def, hT_eq]
        exact setIntegral_eq_zero_of_ae_eq_zero (ae_of_all _ fun r hr ↦ by
          have hr0 := h0 r hr
          dsimp only [E_hat, E_hat_fun] at hr0
          rw [hr0, zero_pow two_ne_zero])
      exact hB_pos.ne' hB0
    push Not at hnot
    exact hnot
  have hrestrict_props :
      let uL := ballNodalRestrict (by omega) hT.1 hT.2.le E_hat_fun hE_T
      let uR := annulusNodalRestrict (by omega) hT.1 hT.2 le_rfl E_hat_fun hE_T
        (radialRep_R E_hat_fun)
      uL ≠ 0 ∧ IsWeakRadialEigenSol hn hT.1 hp hpn (radialRestrictMeasure hT.2.le q_hat)
        lam_hat uL ∧
      uR ≠ 0 ∧ ∀ v : AnnulusH10 Tstar R,
        annulusForm hT.1 hT.2 (radialRestrictLp hT.1.le le_rfl q_hat) uR v =
          lam_hat * ⟪annulusValL n Tstar R hT.1 hT.2 uR,
            annulusValL n Tstar R hT.1 hT.2 v⟫_ℝ :=
    ⟨hball_ne, isWeakRadialEigenSol_ballNodalRestrict hn hT.1 hT.2.le hp hpn heig hE_T,
      hann_ne, annulusForm_annulusNodalRestrict_of_eig hn hT.1 hT.2 le_rfl hp hpn heig hE_T
        (radialRep_R E_hat_fun)⟩
  have hzerosL : {r ∈ Ioo 0 Tstar | U r = 0}.ncard = j.1 := by
    let gL : Fin j.1 → ℝ := fun k ↦ nodalRadius hn hR hp hpn q_hat m ⟨k.1, by omega⟩
    have hgL_inj : Function.Injective gL := fun x y hxy ↦ by
      have h1 := (strictMono_nodalVec hn hR hp hpn q_hat m).injective
        (by simpa only [gL, nodalRadius_apply] using hxy)
      exact Fin.ext (by simpa using congrArg Fin.val h1)
    have hset : {r ∈ Ioo 0 Tstar | U r = 0} = Set.range gL := by
      ext r; constructor
      · rintro ⟨hr, hUr⟩
        rw [← hUL_eq hr] at hUr
        have hEr : E_hat r = 0 := (mul_eq_zero.mp hUr).resolve_left hscaleL_pos.ne'
        obtain ⟨k, rfl⟩ := (radialRep_radialEigFun_eq_zero_iff hn hR hp hpn q_hat (by omega)
          ⟨hr.1, hr.2.trans hT.2⟩).mp hEr
        have hk_lt : k < j := by
          rw [← (strictMono_nodalVec hn hR hp hpn q_hat m).lt_iff_lt,
            ← nodalRadius_apply, ← nodalRadius_apply, hT_eq]
          exact hr.2
        exact ⟨⟨k.1, hk_lt⟩, rfl⟩
      · rintro ⟨k, rfl⟩
        have hk_mem := nodalRadius_mem_Ioo hn hR hp hpn q_hat m ⟨k.1, by omega⟩
        have hk_lt : gL k < Tstar := by
          dsimp only [gL]
          rw [← hT_eq, nodalRadius_apply, nodalRadius_apply]
          exact strictMono_nodalVec hn hR hp hpn q_hat m (Fin.mk_lt_mk.mpr k.isLt)
        have hEk : E_hat (gL k) = 0 :=
          (radialRep_radialEigFun_eq_zero_iff hn hR hp hpn q_hat (by omega) hk_mem).mpr
            ⟨⟨k.1, by omega⟩, rfl⟩
        refine ⟨⟨hk_mem.1, hk_lt⟩, ?_⟩
        rw [← hUL_eq ⟨hk_mem.1, hk_lt⟩]
        dsimp only [UL]
        rw [hEk, mul_zero]
    rw [hset, Set.ncard_range_of_injective hgL_inj, Nat.card_fin]
  have hzerosR : {r ∈ Ioo Tstar R | U r = 0}.ncard = m - 1 - (j.1 + 1) := by
    let gR : Fin (m - 1 - (j.1 + 1)) → ℝ := fun k ↦
      nodalRadius hn hR hp hpn q_hat m ⟨j.1 + 1 + k.1, by omega⟩
    have hgR_inj : Function.Injective gR := fun x y hxy ↦ by
      have h1 := (strictMono_nodalVec hn hR hp hpn q_hat m).injective
        (by simpa only [gR, nodalRadius_apply] using hxy)
      have h2 := congrArg Fin.val h1
      dsimp only at h2
      exact Fin.ext (by omega)
    have hset : {r ∈ Ioo Tstar R | U r = 0} = Set.range gR := by
      ext r; constructor
      · rintro ⟨hr, hUr⟩
        rw [← hUR_eq hr] at hUr
        have hEr : E_hat r = 0 := (mul_eq_zero.mp hUr).resolve_left hscaleR_pos.ne'
        obtain ⟨k, rfl⟩ := (radialRep_radialEigFun_eq_zero_iff hn hR hp hpn q_hat (by omega)
          ⟨hT.1.trans hr.1, hr.2⟩).mp hEr
        have hk_gt : j < k := by
          rw [← (strictMono_nodalVec hn hR hp hpn q_hat m).lt_iff_lt,
            ← nodalRadius_apply, ← nodalRadius_apply, hT_eq]
          exact hr.1
        have hkl : j.1 + 1 ≤ k.1 := hk_gt
        have hk_eq : (⟨j.1 + 1 + (k.1 - (j.1 + 1)), by omega⟩ : Fin (m - 1)) = k :=
          Fin.ext (by dsimp only; omega)
        exact ⟨⟨k.1 - (j.1 + 1), by omega⟩, by dsimp only [gR]; rw [hk_eq]⟩
      · rintro ⟨k, rfl⟩
        have hk_mem := nodalRadius_mem_Ioo hn hR hp hpn q_hat m ⟨j.1 + 1 + k.1, by omega⟩
        have hk_gt : Tstar < gR k := by
          dsimp only [gR]
          rw [← hT_eq, nodalRadius_apply, nodalRadius_apply]
          exact strictMono_nodalVec hn hR hp hpn q_hat m (Fin.mk_lt_mk.mpr (by omega))
        have hEk : E_hat (gR k) = 0 :=
          (radialRep_radialEigFun_eq_zero_iff hn hR hp hpn q_hat (by omega) hk_mem).mpr
            ⟨⟨j.1 + 1 + k.1, by omega⟩, rfl⟩
        refine ⟨⟨hk_gt, hk_mem.2⟩, ?_⟩
        rw [← hUR_eq ⟨hk_gt, hk_mem.2⟩]
        dsimp only [UR]
        rw [hEk, mul_zero]
    rw [hset, Set.ncard_range_of_injective hgR_inj, Nat.card_fin]
  have hmass_bal : ∫ r in Ioo 0 Tstar, U r ^ 2 * radialWeight n r =
      ∫ r in Ioo Tstar R, U r ^ 2 * radialWeight n r := by
    have hK_eq : a ^ (1 / (conjugateExp p.toReal - 1)) * A_hat =
        b ^ (1 / (conjugateExp p.toReal - 1)) * B_hat := by
      have hK_a : a ^ (1 / (conjugateExp p.toReal - 1)) =
          ‖q_hat - q₀‖ ^ (1 / (conjugateExp p.toReal - 1)) * (|c| * B_hat / denom) := by
        dsimp only [a]
        rw [Real.mul_rpow hnorm_pos.le (Real.rpow_nonneg (abs_nonneg _) _),
          ← Real.rpow_mul (abs_nonneg _), mul_one_div_cancel (sub_pos.mpr hcp_gt).ne',
          Real.rpow_one, abs_mul, abs_of_pos (div_pos hB_pos hdenom_pos), mul_div_assoc']
      have hK_b : b ^ (1 / (conjugateExp p.toReal - 1)) =
          ‖q_hat - q₀‖ ^ (1 / (conjugateExp p.toReal - 1)) * (|c| * A_hat / denom) := by
        dsimp only [b]
        rw [Real.mul_rpow hnorm_pos.le (Real.rpow_nonneg (abs_nonneg _) _),
          ← Real.rpow_mul (abs_nonneg _), mul_one_div_cancel (sub_pos.mpr hcp_gt).ne',
          Real.rpow_one, abs_mul, abs_of_pos (div_pos hA_pos hdenom_pos), mul_div_assoc']
      rw [hK_a, hK_b]; ring
    have hL_sq : scaleL ^ 2 = a ^ (1 / (conjugateExp p.toReal - 1)) := by
      dsimp only [scaleL]
      rw [← Real.rpow_two, ← Real.rpow_mul ha_pos.le]
      congr 1; field_simp [(sub_pos.mpr hcp_gt).ne']
    have hR_sq : scaleR ^ 2 = b ^ (1 / (conjugateExp p.toReal - 1)) := by
      dsimp only [scaleR]
      rw [← Real.rpow_two, ← Real.rpow_mul hb_pos.le]
      congr 1; field_simp [(sub_pos.mpr hcp_gt).ne']
    have hL_int : ∫ r in Ioo 0 Tstar, U r ^ 2 * radialWeight n r =
        a ^ (1 / (conjugateExp p.toReal - 1)) * A_hat := by
      have hcongr : EqOn (fun r ↦ U r ^ 2 * radialWeight n r)
          (fun r ↦ scaleL ^ 2 * (E_hat r ^ 2 * radialWeight n r)) (Ioo 0 Tstar) := fun r hr ↦ by
        dsimp only; rw [← hUL_eq hr]; dsimp only [UL]; ring
      rw [setIntegral_congr_fun measurableSet_Ioo hcongr, MeasureTheory.integral_const_mul,
        ← setIntegral_radialMeasure_Ioo' le_rfl hT.2.le, ← hT_eq, ← nodalLeftMass_def, hL_sq]
    have hR_int : ∫ r in Ioo Tstar R, U r ^ 2 * radialWeight n r =
        b ^ (1 / (conjugateExp p.toReal - 1)) * B_hat := by
      have hcongr : EqOn (fun r ↦ U r ^ 2 * radialWeight n r)
          (fun r ↦ scaleR ^ 2 * (E_hat r ^ 2 * radialWeight n r)) (Ioo Tstar R) := fun r hr ↦ by
        dsimp only; rw [← hUR_eq hr]; dsimp only [UR]; ring
      rw [setIntegral_congr_fun measurableSet_Ioo hcongr, MeasureTheory.integral_const_mul,
        ← setIntegral_radialMeasure_Ioo' hT.1.le le_rfl, ← hT_eq, ← nodalRightMass_def, hR_sq]
    rw [hL_int, hR_int, hK_eq]
  have hU_mem : MemLp U (twoMulConjExp p) (radialMeasure n R) := by
    have hE_mem : MemLp E_hat (twoMulConjExp p) (radialMeasure n R) :=
      (radialValL_memLp_two_mul_conj hn hR hp hpn E_hat_fun).ae_eq
        (radialRep_ae_eq_radialValL E_hat_fun).symm
    have hcoeff_meas : Measurable (fun r : ℝ ↦ if r < Tstar then scaleL else scaleR) :=
      Measurable.ite measurableSet_Iio measurable_const measurable_const
    refine (hE_mem.const_mul (max scaleL scaleR)).mono
      (hcoeff_meas.aestronglyMeasurable.mul hE_mem.aestronglyMeasurable)
      (ae_of_all _ fun r ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (le_max_of_le_left hscaleL_pos.le)]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    split_ifs <;> simp [abs_of_pos hscaleL_pos, abs_of_pos hscaleR_pos]
  refine ⟨hT, hE_T, ε, a, b, U, U', hε, ha_pos, hb_pos,
    fun r hr ↦ ⟨(hUL_eq hr).symm, (hUL'_eq hr).symm⟩,
    fun r hr ↦ ⟨(hUR_eq hr).symm, (hUR'_eq hr).symm⟩, ?_, ?_,
    hL_deriv, hL_wderiv, hL_w11, hL_sol,
    hR_deriv, hR_wderiv, hR_w11, hR_sol,
    hbd_zero, hU_Tstar, hU_R, hrestrict_props, hzerosL, hzerosR, hmass_bal, hU_mem⟩
  · filter_upwards [hq_left_diff, hq_left_rec] with r h1 h2 hrI; exact ⟨h1 hrI, h2 hrI⟩
  · filter_upwards [hq_right_diff, hq_right_rec] with r h1 h2 hrI; exact ⟨h1 hrI, h2 hrI⟩

/-- **Norm identity from single-critical potential recovery**: for any `U ∈ L^{2p†}_w(0, R)`
satisfying `q_hat = q₀ + ε |U|^{2p†-2}` a.e. on `(0, Tstar)` and `q_hat = q₀ - ε |U|^{2p†-2}`
a.e. on `(Tstar, R)` with `ε ∈ {-1, 1}`, both the explicit integral identity and the `L^{2p†}_w`
norm identity `‖q_hat - q₀‖ = ‖U‖_{2p†,w}^{2/(p-1)}` hold. -/
theorem norm_sub_eq_of_singleCritical_recovery {n : ℕ} {R Tstar ε : ℝ} {p : ℝ≥0∞}
    (hn : 2 ≤ n) (hp : p ≠ ∞) (hpn : (n : ℝ) / 2 < p.toReal)
    {q₀ q_hat : Lp ℝ p (radialMeasure n R)} {U : ℝ → ℝ} (hε : ε = -1 ∨ ε = 1)
    (hrecL : ∀ᵐ r, r ∈ Ioo 0 Tstar →
      q_hat r = q₀ r + ε * |U r| ^ (2 * conjugateExp p.toReal - 2))
    (hrecR : ∀ᵐ r, r ∈ Ioo Tstar R →
      q_hat r = q₀ r - ε * |U r| ^ (2 * conjugateExp p.toReal - 2))
    (hU : MemLp U (twoMulConjExp p) (radialMeasure n R)) :
    let _ : Fact (1 ≤ p) := fact_one_le_of_nat_div_two_lt hn hp hpn
    let _ : Fact (1 ≤ (twoMulConjExp p : ℝ≥0∞)) :=
      ⟨by exact_mod_cast (le_trans one_le_two (two_le_twoMulConjExp hn hp hpn))⟩
    ‖q_hat - q₀‖ =
      ((∫ r, |U r| ^ (2 * conjugateExp p.toReal) ∂(radialMeasure n R)) ^
        (1 / (2 * conjugateExp p.toReal))) ^ (2 / (p.toReal - 1)) ∧
    ‖q_hat - q₀‖ =
      ‖hU.toLp U‖ ^ (2 / (p.toReal - 1)) := by
  let _ : Fact (1 ≤ p) := fact_one_le_of_nat_div_two_lt hn hp hpn
  let _ : Fact (1 ≤ (twoMulConjExp p : ℝ≥0∞)) :=
    ⟨by exact_mod_cast (le_trans one_le_two (two_le_twoMulConjExp hn hp hpn))⟩
  have hp1 : 1 < p := one_lt_of_nat_div_two_lt hn hp hpn
  have hp_gt : 1 < p.toReal := one_lt_toReal_of_nat_div_two_lt hn hpn
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp1).ne'
  have hp_pos : 0 < p.toReal := zero_lt_one.trans hp_gt
  have hp1_ne : p.toReal - 1 ≠ 0 := (sub_pos.mpr hp_gt).ne'
  have h2p_eq : ((twoMulConjExp p : ℝ≥0∞)).toReal = 2 * conjugateExp p.toReal := by
    rw [twoMulConjExp_def, ENNReal.coe_mul, ENNReal.coe_ofNat,
      ENNReal.coe_toNNReal (ennreal_conjExponent_ne_top hp1),
      ENNReal.toReal_mul, ENNReal.toReal_ofNat, toReal_conjExponent_eq_conjugateExp hp1 hp]
  have h2p_ne0 : (twoMulConjExp p : ℝ≥0∞) ≠ 0 := by
    have h2 : (0 : ℝ≥0) < twoMulConjExp p :=
      lt_of_lt_of_le (by norm_num) (two_le_twoMulConjExp hn hp hpn)
    exact ENNReal.coe_ne_zero.mpr h2.ne'
  have h2p_top : (twoMulConjExp p : ℝ≥0∞) ≠ ∞ := ENNReal.coe_ne_top
  have hneT : ∀ᵐ r : ℝ ∂volume, r ≠ Tstar := by rw [ae_iff]; simp [measure_singleton Tstar]
  have hae_abs : ∀ᵐ r ∂(radialMeasure n R),
      ‖(q_hat - q₀) r‖ ^ p.toReal = |U r| ^ (2 * conjugateExp p.toReal) := by
    filter_upwards [Lp.coeFn_sub q_hat q₀,
      ae_radialMeasure_iff.mpr (hrecL.and (hrecR.and hneT) |>.mono fun r ⟨hl, hr, hnt⟩ hrI ↦
        Or.elim (lt_or_gt_of_ne hnt) (fun hlt ↦ Or.inl (hl ⟨hrI.1, hlt⟩))
          (fun hgt ↦ Or.inr (hr ⟨hgt, hrI.2⟩)))] with r hsub hcases
    rw [hsub, Pi.sub_apply, Real.norm_eq_abs]
    have habs_diff : |q_hat r - q₀ r| = |U r| ^ (2 * conjugateExp p.toReal - 2) := by
      have hε_abs : |ε| = 1 := by rcases hε with rfl | rfl <;> simp
      rcases hcases with hl | hr
      · rw [hl, add_sub_cancel_left, abs_mul, hε_abs, one_mul,
          abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
      · rw [hr, sub_sub_cancel_left, abs_neg, abs_mul, hε_abs, one_mul,
          abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
    rw [habs_diff, ← Real.rpow_mul (abs_nonneg _),
      two_mul_conjugateExp_sub_two_mul_eq hp_gt.ne']
  have hpow : ‖q_hat - q₀‖ ^ p.toReal =
      ∫ r, |U r| ^ (2 * conjugateExp p.toReal) ∂(radialMeasure n R) := by
    rw [← Lp.integral_norm_rpow_eq_norm_rpow hp0 hp (q_hat - q₀)]
    exact MeasureTheory.integral_congr_ae hae_abs
  have hU_int : ∫ r, |U r| ^ (2 * conjugateExp p.toReal) ∂(radialMeasure n R) =
      ‖hU.toLp U‖ ^ (2 * conjugateExp p.toReal) := by
    rw [← h2p_eq, ← Lp.integral_norm_rpow_eq_norm_rpow h2p_ne0 h2p_top (hU.toLp U)]
    refine MeasureTheory.integral_congr_ae (hU.coeFn_toLp.symm.mono fun r hr ↦ ?_)
    dsimp only; rw [hr, Real.norm_eq_abs, h2p_eq]
  have hint_nn : 0 ≤ ∫ r, |U r| ^ (2 * conjugateExp p.toReal) ∂(radialMeasure n R) :=
    integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _
  have hmain : ‖q_hat - q₀‖ =
      (∫ r, |U r| ^ (2 * conjugateExp p.toReal) ∂(radialMeasure n R)) ^ (1 / p.toReal) := by
    calc ‖q_hat - q₀‖
        = (‖q_hat - q₀‖ ^ p.toReal) ^ p.toReal⁻¹ :=
          (Real.rpow_rpow_inv (norm_nonneg _) hp_pos.ne').symm
      _ = (∫ r, |U r| ^ (2 * conjugateExp p.toReal) ∂(radialMeasure n R)) ^ (1 / p.toReal) := by
          rw [hpow, one_div]
  have hexp1 : (1 / (2 * conjugateExp p.toReal)) * (2 / (p.toReal - 1)) = 1 / p.toReal := by
    rw [conjugateExp_def]; field_simp [hp_pos.ne', hp1_ne]
  have hexp2 : (2 * conjugateExp p.toReal) * (1 / p.toReal) = 2 / (p.toReal - 1) := by
    rw [conjugateExp_def]; field_simp [hp_pos.ne', hp1_ne]
  refine ⟨?_, ?_⟩
  · conv_rhs => rw [← Real.rpow_mul hint_nn, hexp1]
    exact hmain
  · rw [hmain, hU_int, ← Real.rpow_mul (norm_nonneg _), hexp2]

/-- **Norm identity corollary**: in the setting of
`thm_single_critical`, the critical profile `U` satisfies
`‖q_hat - q₀‖_{p,w} = ‖U‖_{2p†,w}^{2 / (p - 1)}`, stated both as an explicit weighted integral
and in `Lp ℝ (twoMulConjExp p) (radialMeasure n R)`. -/
theorem cor_norm_identity {n m : ℕ} {R : ℝ} {p : ℝ≥0∞} (hn : 2 ≤ n) (hR : 0 < R) (hp : p ≠ ∞)
    (hpn : (n : ℝ) / 2 < p.toReal) (j : Fin (m - 1)) {Tstar : ℝ}
    {q₀ q_hat : Lp ℝ p (radialMeasure n R)}
    (hq_mem : q_hat ∈ singleNodalLevelSet hn hR hp hpn m j Tstar) (hq_ne : q_hat ≠ q₀)
    (hmin : IsMinOn (fun q ↦ ‖q - q₀‖) (singleNodalLevelSet hn hR hp hpn m j Tstar) q_hat) :
    let _ : Fact (1 ≤ p) := fact_one_le_of_nat_div_two_lt hn hp hpn
    let _ : Fact (1 ≤ (twoMulConjExp p : ℝ≥0∞)) :=
      ⟨by exact_mod_cast (le_trans one_le_two (two_le_twoMulConjExp hn hp hpn))⟩
    ∃ (ε a b : ℝ) (U : ℝ → ℝ) (hU : MemLp U (twoMulConjExp p) (radialMeasure n R)),
      (ε = -1 ∨ ε = 1) ∧ 0 < a ∧ 0 < b ∧
      (∀ r ∈ Ioo 0 Tstar, U r = a ^ (1 / (2 * conjugateExp p.toReal - 2)) *
        radialRep n R (by omega) (radialEigFun hn hR hp hpn q_hat m) r) ∧
      (∀ r ∈ Ioo Tstar R, U r = b ^ (1 / (2 * conjugateExp p.toReal - 2)) *
        radialRep n R (by omega) (radialEigFun hn hR hp hpn q_hat m) r) ∧
      (∀ᵐ r, r ∈ Ioo 0 Tstar →
        q_hat r = q₀ r + ε * |U r| ^ (2 * conjugateExp p.toReal - 2)) ∧
      (∀ᵐ r, r ∈ Ioo Tstar R →
        q_hat r = q₀ r - ε * |U r| ^ (2 * conjugateExp p.toReal - 2)) ∧
      ‖q_hat - q₀‖ =
        ((∫ r, |U r| ^ (2 * conjugateExp p.toReal) ∂(radialMeasure n R)) ^
          (1 / (2 * conjugateExp p.toReal))) ^ (2 / (p.toReal - 1)) ∧
      ‖q_hat - q₀‖ =
        ‖hU.toLp U‖ ^ (2 / (p.toReal - 1)) := by
  obtain ⟨_, _, ε, a, b, U, _, hε, ha, hb, hUL, hUR, hrecL, hrecR,
      _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hU⟩ :=
    thm_single_critical hn hR hp hpn j hq_mem hq_ne hmin
  have hL : ∀ᵐ r, r ∈ Ioo 0 Tstar →
      q_hat r = q₀ r + ε * |U r| ^ (2 * conjugateExp p.toReal - 2) :=
    hrecL.mono fun r hr hrI ↦ (hr hrI).2
  have hR' : ∀ᵐ r, r ∈ Ioo Tstar R →
      q_hat r = q₀ r - ε * |U r| ^ (2 * conjugateExp p.toReal - 2) :=
    hrecR.mono fun r hr hrI ↦ (hr hrI).2
  obtain ⟨hid₁, hid₂⟩ := norm_sub_eq_of_singleCritical_recovery hn hp hpn hε hL hR' hU
  exact ⟨ε, a, b, U, hU, hε, ha, hb, fun r hr ↦ (hUL r hr).1, fun r hr ↦ (hUR r hr).1,
    hL, hR', hid₁, hid₂⟩

end SingleCriticalAndNorm

end Papers.arxiv_2609_16481

end
