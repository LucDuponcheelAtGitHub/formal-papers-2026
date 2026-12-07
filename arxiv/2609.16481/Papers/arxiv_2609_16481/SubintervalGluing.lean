module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Zhibo Cheng, Yuchao He, Sunan Wang, Yonghui Xia, "Finite inverse nodal problems for singular
weighted Sturm--Liouville equations: variational selection and spectral matching",
arXiv:2609.16481 (v2), https://arxiv.org/abs/2609.16481. Original paper copyright (c) 2026
the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
public import Papers.arxiv_2609_16481.RadialEigenRegularity
public import Papers.arxiv_2609_16481.SubintervalGroundState
public import TauCeti.Analysis.Sobolev.WeakDeriv.Basic

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Sobolev.W1p.CompactSupport
import TauCeti.Analysis.Sobolev.W1p.Extension
import TauCeti.Analysis.Sobolev.W1p.Interval.Basic
import TauCeti.Analysis.Sobolev.W1p.Interval.Trace
import TauCeti.Analysis.Sobolev.W1p.Restriction
import TauCeti.Analysis.Sobolev.W1p.VanishingBoundary
import TauCeti.Analysis.Sobolev.WeakDeriv.Interval
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Subinterval Green Formulas, Nodal Restriction, and Flux Gluing (`arXiv:2609.16481`)

One-dimensional integration-by-parts (Green) formulas for zero-extended subinterval solutions on
$(0, b)$ and $(a, b)$ ($0 < a < b \le R$), nodal-interval restriction operators for radial
functions vanishing at interior nodes, and alternating-sign piecewise weighted flux gluing across
finitely many nodal subintervals under standard Lean axioms, from Zhibo Cheng, Yuchao He, Sunan
Wang, and Yonghui Xia, *Finite inverse nodal problems for singular weighted Sturm--Liouville
equations: variational selection and spectral matching* (`arXiv:2609.16481v2`).

## Main declarations

- **Nodal-interval restriction**: `annulusNodalRestrict`, `annulusRep_annulusNodalRestrict`,
  `annulusValL_annulusNodalRestrict_ae`, `gradient_annulusNodalRestrict_ae`,
  `radialRep_annulusExtendL_annulusNodalRestrict`, `annulusEigDerivRep_annulusNodalRestrict`,
  `annulusNodalRestrict_ne_zero`, `annulusForm_annulusNodalRestrict_of_eig`,
  `eq_annulusFirstEig_of_nodal_eigfun`, `ballNodalRestrict`, `radialValL_ballNodalRestrict_ae`,
  `radialDerivL_ballNodalRestrict_ae`, `radialRep_ballNodalRestrict`,
  `radialEigDerivRep_ballNodalRestrict`, `ballNodalRestrict_ne_zero`,
  `isWeakRadialEigenSol_ballNodalRestrict`.
- **1D Green formulas**: `radialForm_annulusExtendL_sub_lam`, `radialForm_ballExtendL_sub_lam`.
- **Multi-interval flux gluing**: `fluxGlueLeftDeriv`, `fluxGlueRightDeriv`, `fluxGlueWeight`,
  `fluxGlueWeight_pos`, `fluxGluedEigenfun`, `isWeakRadialEigenSol_fluxGluedEigenfun`,
  `fluxGluedEigenfun_ne_zero`, `fluxGluedEigenfun_sign_on_Ioo`,
  `radialRep_fluxGluedEigenfun_eq_zero_at_node`, `radialRep_fluxGluedEigenfun_eq_zero_iff`.

## Source correspondence & errata

Corresponds to `radial_inverse_nodal260916.tex`
(`arXiv:2609.16481v2`), Section 3 (`\eqref{eq:flux-gluing}`, lines 1433--1505) and Section 7
(`\label{thm:multi-node-matching}`, lines 2466--2615).
Source discrepancies: None.
-/

public section

noncomputable section

namespace Papers.arxiv_2609_16481

open Bornology Filter MeasureTheory Metric Set TopologicalSpace intervalIntegral
open scoped Distributions ENNReal Gradient InnerProductSpace NNReal Topology

attribute [local instance] TauCeti.W1p0.instNormedAddCommGroup TauCeti.W1p0.instInnerProductSpace

/-! ### 1. Private Weak-Derivative, Extension, and Integration-by-Parts Helpers -/

private lemma ae_ne (c : ℝ) : ∀ᵐ r : ℝ ∂volume, r ≠ c := by rw [ae_iff]; simp [measure_singleton c]

private lemma integrableOn_Ioo_of_lp_radialMeasure_sub {n : ℕ} {R a b : ℝ}
    (ha : 0 < a) (hb : b ≤ R) (f : Lp ℝ 2 (radialMeasure n R)) :
    IntegrableOn (f : ℝ → ℝ) (Ioo a b) volume := by
  let _ : IsFiniteMeasure (volume.restrict (Ioo a b)) := Real.isFiniteMeasure_restrict_Ioo a b
  obtain ⟨g, hg_sm, hg_ae⟩ := Lp.aestronglyMeasurable f
  have hsm : AEStronglyMeasurable (f : ℝ → ℝ) (volume.restrict (Ioo a b)) := ⟨g, hg_sm,
    (ae_restrict_iff' measurableSet_Ioo).mpr ((ae_radialMeasure_iff.mp hg_ae).mono
      fun r hr hrab ↦ hr ⟨ha.trans hrab.1, hrab.2.trans_le hb⟩)⟩
  have hap : 0 < a ^ (n - 1) := pow_pos ha _
  have hint : IntegrableOn (fun r ↦ (a ^ (n - 1))⁻¹ * (r ^ (n - 1) * (f r) ^ 2))
      (Ioo a b) volume :=
    ((((integrable_radialMeasureOn_iff (n := n) (a := 0) (b := R) le_rfl).mp
      (Lp.memLp f).integrable_sq).mono_set (Ioo_subset_Ioo ha.le hb)).congr_fun
        (fun r _ ↦ by simp [smul_eq_mul]) measurableSet_Ioo).const_mul _
  refine (MemLp.integrable one_le_two <| (memLp_two_iff_integrable_sq hsm).mpr <|
    hint.mono' (hsm.pow 2) ?_)
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← mul_le_mul_iff_right₀ hap, ← mul_assoc,
    mul_inv_cancel₀ hap.ne', one_mul]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ha.le hr.1.le _) (sq_nonneg _)

private lemma radialDerivL_annulusExtendL_ae {n : ℕ} {a b R : ℝ} (hn : 1 ≤ n) (ha : 0 < a)
    (hab : a < b) (hbR : b ≤ R) (u : AnnulusH10 a b) :
    (radialDerivL n R hn (annulusExtendL hn ha hab hbR u) : ℝ → ℝ) =ᵐ[radialMeasure n R]
      (Ioo a b).indicator
        (TauCeti.W1p.gradient (u : TauCeti.W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2)) := by
  let u_ext := annulusExtendL hn ha hab hbR u
  rw [EventuallyEq, ae_radialMeasure_iff]
  filter_upwards [ae_hasDerivAt_radialRep (hn := hn) u_ext,
    TauCeti.W1p.ae_hasDerivAt_intervalRepresentativeL hab
      (u : TauCeti.W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2), (ae_ne a).and (ae_ne b)]
    with r hd_ext hd_ab hne_ab hr
  have hd_ann : HasDerivAt (annulusRep hab u) (radialDerivL n R hn u_ext r) r :=
    (hd_ext hr).congr_of_eventuallyEq (Filter.eventually_of_mem (Ioo_mem_nhds hr.1 hr.2)
      fun s _ ↦ (radialRep_annulusExtendL hn ha hab hbR u s).symm)
  by_cases hrab : r ∈ Ioo a b
  · rw [Set.indicator_of_mem hrab]
    refine hd_ann.unique
      ((hd_ab (uIoc_of_le hab.le ▸ Ioo_subset_Ioc_self hrab)).congr_of_eventuallyEq
        (Filter.eventually_of_mem (Ioo_mem_nhds hrab.1 hrab.2) fun s _ ↦ annulusRep_def hab u s))
  · rw [Set.indicator_of_notMem hrab]
    rcases lt_or_ge r a with hra | hra
    · exact hd_ann.unique ((hasDerivAt_const r (0 : ℝ)).congr_of_eventuallyEq
        (Filter.eventually_of_mem (Iio_mem_nhds hra) fun _ hs ↦
          annulusRep_eq_zero_of_le hab u hs.le))
    · exact hd_ann.unique ((hasDerivAt_const r (0 : ℝ)).congr_of_eventuallyEq
        (Filter.eventually_of_mem (Ioi_mem_nhds (lt_of_le_of_ne (le_of_not_gt fun hrb ↦
          hrab ⟨lt_of_le_of_ne hra hne_ab.1.symm, hrb⟩) hne_ab.2.symm))
          fun _ hs ↦ annulusRep_eq_zero_of_ge hab u hs.le))

private lemma radialDerivL_ballExtendL_ae {n : ℕ} {b R : ℝ} (hn : 1 ≤ n) (hb : 0 < b)
    (hbR : b ≤ R) (u : RadialH10 n b) :
    (radialDerivL n R hn (ballExtendL hn hbR u) : ℝ → ℝ) =ᵐ[radialMeasure n R]
      (Iio b).indicator (radialDerivL n b hn u : ℝ → ℝ) := by
  let u_ext := ballExtendL hn hbR u
  have hd_b := ((hasWeakLineDerivOn_radialValL_Ioo hn le_rfl hbR u_ext).congr_ae (by
    change (radialValL n R hn u_ext : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 b)] _
    rw [EventuallyEq, ae_restrict_iff' measurableSet_Ioo]
    exact (ae_radialMeasure_iff.mp (radialValL_ballExtendL_ae_on_ball hn hbR u)).mono
      fun r hr hrI ↦ hr hrI)).ae_eq (hasWeakLineDerivOn_radialValL hn u)
  have hd_out : (radialDerivL n R hn u_ext : ℝ → ℝ) =ᵐ[volume.restrict (Ioo b R)] (0 : ℝ → ℝ) :=
    ((hasWeakLineDerivOn_radialValL_Ioo hn hb.le le_rfl u_ext).congr_ae (by
      change (radialValL n R hn u_ext : ℝ → ℝ) =ᵐ[volume.restrict (Ioo b R)] _
      rw [EventuallyEq, ae_restrict_iff' measurableSet_Ioo]
      exact (ae_radialMeasure_iff.mp (radialValL_ballExtendL_ae_zero_of_ge hn hbR u)).mono
        fun r hr hrI ↦ hr ⟨hb.trans hrI.1, hrI.2⟩ hrI.1.le)).ae_eq
      (TauCeti.hasWeakLineDerivOn_zero (μ := volume) (Ω := ⟨Ioo b R, isOpen_Ioo⟩) (v := (1 : ℝ)))
  rw [EventuallyEq, ae_radialMeasure_iff]
  filter_upwards [(ae_restrict_iff' measurableSet_Ioo).mp hd_b,
    (ae_restrict_iff' measurableSet_Ioo).mp hd_out, ae_ne b] with r hrb hrout hne hrI
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · rw [Set.indicator_of_mem (mem_Iio.mpr hlt)]; exact hrb ⟨hrI.1, hlt⟩
  · rw [Set.indicator_of_notMem (not_lt.mpr hgt.le)]; exact hrout ⟨hgt, hrI.2⟩

private lemma radialRep_ballExtendL_aux {n : ℕ} {b R : ℝ} (hn : 1 ≤ n) (hb : 0 < b)
    (hbR : b ≤ R) (u : RadialH10 n b) (r : ℝ) :
    radialRep n R hn (ballExtendL hn hbR u) r = radialRep n b hn u r := by
  by_cases hr : r ∈ Ioc 0 R
  · rw [radialRep_of_mem _ hr, show ∫ s in r..R,
        (radialDerivL n R hn (ballExtendL hn hbR u) : ℝ → ℝ) s =
        ∫ s in r..R, (Iio b).indicator (radialDerivL n b hn u : ℝ → ℝ) s from
      intervalIntegral.integral_congr_ae (by
        filter_upwards [ae_radialMeasure_iff.mp (radialDerivL_ballExtendL_ae hn hb hbR u),
          ae_ne R] with s hs hsR hm
        exact hs ⟨hr.1.trans (uIoc_of_le hr.2 ▸ hm).1,
          lt_of_le_of_ne (uIoc_of_le hr.2 ▸ hm).2 hsR⟩)]
    rcases le_or_gt r b with hrb | hbr
    · have hi1 : IntervalIntegrable ((Iio b).indicator (radialDerivL n b hn u : ℝ → ℝ))
          volume r b := (intervalIntegrable_iff_integrableOn_Ioo_of_le hrb).mpr
        ((integrableOn_Ioo_of_lp_radialMeasure_sub hr.1 le_rfl (radialDerivL n b hn u)).congr_fun
          (fun s hs ↦ (Set.indicator_of_mem (mem_Iio.mpr hs.2) _).symm) measurableSet_Ioo)
      have hi2 : IntervalIntegrable ((Iio b).indicator (radialDerivL n b hn u : ℝ → ℝ))
          volume b R := (intervalIntegrable_iff_integrableOn_Ioc_of_le hbR).mpr
        (integrableOn_zero.congr_fun
          (fun s hs ↦ (Set.indicator_of_notMem (not_lt.mpr hs.1.le) _).symm) measurableSet_Ioc)
      rw [← intervalIntegral.integral_add_adjacent_intervals hi1 hi2,
        intervalIntegral.integral_congr_ae ((ae_ne b).mono fun s hsb hs ↦
          Set.indicator_of_mem (mem_Iio.mpr (lt_of_le_of_ne (uIoc_of_le hrb ▸ hs).2 hsb)) _),
        (intervalIntegral.integral_congr_ae (ae_of_all _ fun s hs ↦
          Set.indicator_of_notMem (not_lt.mpr (uIoc_of_le hbR ▸ hs).1.le) _)).trans
          intervalIntegral.integral_zero, add_zero,
        integral_radialDerivL_eq_radialRep_sub hr.1 hrb le_rfl u, radialRep_R, zero_sub, neg_neg]
    · rw [(intervalIntegral.integral_congr_ae (ae_of_all _ fun s hs ↦ Set.indicator_of_notMem
          (not_lt.mpr (hbr.le.trans (uIoc_of_le hr.2 ▸ hs).1.le)) _)).trans
          intervalIntegral.integral_zero, neg_zero, radialRep_of_notMem _ fun h ↦ hbr.not_ge h.2]
  · rw [radialRep_of_notMem _ hr, radialRep_of_notMem _ fun h ↦ hr ⟨h.1, h.2.trans hbR⟩]

private lemma radialRep_eq_zero_of_ge {n : ℕ} {b : ℝ} {hn : 1 ≤ n} (u : RadialH10 n b)
    {r : ℝ} (hr : b ≤ r) : radialRep n b hn u r = 0 :=
  hr.eq_or_lt.elim (fun h ↦ h ▸ radialRep_R u) fun h ↦ radialRep_of_notMem u fun m ↦ h.not_ge m.2

private lemma integral_radialMeasure_indicator_Ioo {n : ℕ} {a b R : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hbR : b ≤ R) (f : ℝ → ℝ) :
    ∫ r, (Ioo a b).indicator f r ∂(radialMeasure n R) = ∫ r in a..b, radialWeight n r * f r := by
  rw [integral_radialMeasure]
  have hcongr : EqOn (fun r ↦ r ^ (n - 1) • (Ioo a b).indicator f r)
      ((Ioo a b).indicator (fun r ↦ radialWeight n r * f r)) (Ioo 0 R) := fun r _ ↦ by
    by_cases hr : r ∈ Ioo a b <;> simp [hr, radialWeight_def, smul_eq_mul]
  rw [setIntegral_congr_fun measurableSet_Ioo hcongr, setIntegral_indicator measurableSet_Ioo,
    inter_eq_right.mpr (Ioo_subset_Ioo ha hbR), ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le hab]

private lemma integral_radialMeasure_eq_radialMeasureOn {n : ℕ} {a b R : ℝ} (ha : 0 ≤ a)
    (hbR : b ≤ R) {f g : ℝ → ℝ} (hf : f =ᵐ[radialMeasure n R] (Ioo a b).indicator g) :
    ∫ r, f r ∂(radialMeasure n R) = ∫ r, g r ∂(radialMeasureOn n a b) := by
  rw [MeasureTheory.integral_congr_ae hf, MeasureTheory.integral_indicator measurableSet_Ioo,
    ← radialMeasureOn_eq_restrict_radialMeasure ha hbR]

private lemma integral_radialMeasure_eq_ball {n : ℕ} {b R : ℝ} (hbR : b ≤ R) {f g : ℝ → ℝ}
    (hf : f =ᵐ[radialMeasure n R] (Iio b).indicator g) :
    ∫ r, f r ∂(radialMeasure n R) = ∫ r, g r ∂(radialMeasure n b) := by
  rw [MeasureTheory.integral_congr_ae hf, MeasureTheory.integral_indicator measurableSet_Iio,
    ← radialMeasure_eq_restrict_Iio hbR]

private lemma radialForm_sub_lam_of_ibp_Ioo {n : ℕ} {a b R : ℝ} {p : ℝ≥0∞} (hn : 2 ≤ n)
    (ha : 0 < a) (hab : a < b) (hbR : b ≤ R) (hp : p ≠ ∞) (hpn : (n : ℝ) / 2 < p.toReal)
    (q : Lp ℝ p (radialMeasure n R)) (lam : ℝ) (u_ext ψ : RadialH10 n R) (U D : ℝ → ℝ)
    (hU_cont : ContinuousOn U (Icc a b))
    (hD_ac : AbsolutelyContinuousOnInterval (fun r ↦ radialWeight n r * D r) a b)
    (hD_ae_deriv : ∀ᵐ r, r ∈ uIoc a b →
      HasDerivAt (fun s ↦ radialWeight n s * D s) (radialWeight n r * ((q r - lam) * U r)) r)
    (hu_val : (fun r ↦ radialValL n R (by omega) u_ext r * radialValL n R (by omega) ψ r)
        =ᵐ[radialMeasure n R] (Ioo a b).indicator (fun r ↦ U r * radialRep n R (by omega) ψ r))
    (hu_der : (fun r ↦ radialDerivL n R (by omega) u_ext r * radialDerivL n R (by omega) ψ r)
        =ᵐ[radialMeasure n R]
        (Ioo a b).indicator (fun r ↦ D r * radialDerivL n R (by omega) ψ r)) :
    radialForm hn (ha.trans (hab.trans_le hbR)) hp hpn q u_ext ψ -
      lam * ⟪radialValL n R (by omega) u_ext, radialValL n R (by omega) ψ⟫_ℝ =
      radialWeight n b * D b * radialRep n R (by omega) ψ b -
        radialWeight n a * D a * radialRep n R (by omega) ψ a := by
  have hn1 : 1 ≤ n := by omega
  have hψ_ae : ∀ᵐ r, r ∈ uIoc a b →
      HasDerivAt (radialRep n R hn1 ψ) (radialDerivL n R hn1 ψ r) r := by
    filter_upwards [ae_hasDerivAt_radialRep (hn := hn1) ψ, ae_ne b] with r hr hne hm
    exact hr ⟨ha.trans (uIoc_of_le hab.le ▸ hm).1,
      (lt_of_le_of_ne (uIoc_of_le hab.le ▸ hm).2 hne).trans_le hbR⟩
  have hibp := hD_ac.integral_mul_deriv_eq_deriv_mul_of_ae_hasDerivAt
    (absolutelyContinuousOnInterval_radialRep ha hab.le hbR ψ) hD_ae_deriv hψ_ae
  have hdir_eq : radialDirichletForm n R u_ext ψ =
      ∫ r in a..b, (radialWeight n r * D r) * radialDerivL n R hn1 ψ r := by
    rw [radialDirichletForm_eq_integral_radialDerivL hn1 u_ext ψ,
      MeasureTheory.integral_congr_ae hu_der, integral_radialMeasure_indicator_Ioo ha.le hab.le hbR]
    exact intervalIntegral.integral_congr fun r _ ↦ by ring
  have hpot_eq : ∫ r, q r * (radialValL n R hn1 u_ext r * radialValL n R hn1 ψ r)
      ∂(radialMeasure n R) =
      ∫ r in a..b, radialWeight n r * (q r * (U r * radialRep n R hn1 ψ r)) := by
    refine (MeasureTheory.integral_congr_ae (hu_val.mono fun r hr ↦ ?_)).trans
      (integral_radialMeasure_indicator_Ioo ha.le hab.le hbR _)
    dsimp only at hr ⊢; rw [hr]; by_cases h : r ∈ Ioo a b <;> simp [h]
  have hmass_eq : lam * ⟪radialValL n R hn1 u_ext, radialValL n R hn1 ψ⟫_ℝ =
      ∫ r in a..b, radialWeight n r * (lam * (U r * radialRep n R hn1 ψ r)) := by
    rw [L2.inner_def, ← MeasureTheory.integral_const_mul]
    refine (MeasureTheory.integral_congr_ae (hu_val.mono fun r hr ↦ ?_)).trans
      (integral_radialMeasure_indicator_Ioo ha.le hab.le hbR _)
    dsimp only at hr ⊢
    rw [RCLike.inner_apply, conj_trivial, mul_comm (radialValL n R hn1 ψ r), hr]
    by_cases h : r ∈ Ioo a b <;> simp [h]
  have hq_int : IntegrableOn (fun r ↦ radialWeight n r * q r) (Icc a b) volume := by
    rw [IntegrableOn, ← Measure.restrict_congr_set Ioo_ae_eq_Icc]
    exact (((integrable_radialMeasureOn_iff (n := n) (a := 0) (b := R) le_rfl).mp
      (integrable_radialMeasure_of_lp hn hp hpn q)).mono_set
        (Ioo_subset_Ioo ha.le hbR)).congr_fun
      (fun r _ ↦ by simp [radialWeight_def, smul_eq_mul]) measurableSet_Ioo
  have hψ_cont : ContinuousOn (radialRep n R hn1 ψ) (Icc a b) :=
    (continuousOn_radialRep ψ).mono fun r hr ↦ ⟨ha.trans_le hr.1, hr.2.trans hbR⟩
  have hi1 : IntervalIntegrable
      (fun r ↦ radialWeight n r * (q r * (U r * radialRep n R hn1 ψ r))) volume a b :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hab.le).mpr
      ((hq_int.mul_continuousOn (hU_cont.mul hψ_cont) isCompact_Icc).congr_fun
        (fun r _ ↦ by dsimp only [Pi.mul_apply]; ring) measurableSet_Icc)
  have hi2 : IntervalIntegrable
      (fun r ↦ radialWeight n r * (lam * (U r * radialRep n R hn1 ψ r))) volume a b :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hab.le).mpr (((show ContinuousOn
      (radialWeight n) (Icc a b) from funext (radialWeight_def n) ▸ continuousOn_pow (n - 1)).mul
      (continuousOn_const.mul (hU_cont.mul hψ_cont))).integrableOn_Icc)
  have hsub_int : (∫ r in a..b, radialWeight n r * (q r * (U r * radialRep n R hn1 ψ r))) -
      (∫ r in a..b, radialWeight n r * (lam * (U r * radialRep n R hn1 ψ r))) =
      ∫ r in a..b, radialWeight n r * ((q r - lam) * U r) * radialRep n R hn1 ψ r := by
    rw [← intervalIntegral.integral_sub hi1 hi2]
    exact intervalIntegral.integral_congr fun r _ ↦ by ring
  rw [radialForm_apply, hdir_eq, hpot_eq, hmass_eq, hibp, ← hsub_int]; ring

/-! ### 2. Nodal-Interval Restriction Operators -/

private lemma annulusNodalRestrict_hasWeakFDerivOn {n : ℕ} {a b R : ℝ} (hn : 1 ≤ n)
    (ha : 0 < a) (hbR : b ≤ R) (u : RadialH10 n R) :
    TauCeti.HasWeakFDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩
      ((annulusLpEquiv n a b 2 ha).symm (radialRestrictLp ha.le hbR (radialValL n R hn u)))
      (fun r ↦ innerSL ℝ ((annulusLpEquiv n a b 2 ha).symm
        (radialRestrictLp ha.le hbR (radialDerivL n R hn u)) r)) := by
  have hac := Measure.absolutelyContinuous_of_le_smul
    (volume_le_smul_radialMeasureOn (n := n) (b := b) ha)
  rw [TauCeti.hasWeakFDerivOn_iff]; intro v
  refine (((by simpa only [smul_eq_mul, mul_one] using
    (hasWeakLineDerivOn_radialValL_Ioo hn ha.le hbR u).smul_direction v :
      TauCeti.HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩ (radialValL n R hn u : ℝ → ℝ)
        (v • (radialDerivL n R hn u : ℝ → ℝ)) v).congr_ae
    ((annulusLpEquiv_symm_ae ha _).trans (hac.ae_eq (radialRestrictLp_ae ha.le hbR _))).symm
      )).congr_ae_deriv ?_
  filter_upwards [(annulusLpEquiv_symm_ae ha _).trans
    (hac.ae_eq (radialRestrictLp_ae ha.le hbR (radialDerivL n R hn u)))] with r hr
  rw [Pi.smul_apply, smul_eq_mul, hr, innerSL_apply_apply, RCLike.inner_apply, conj_trivial,
    mul_comm]

private def annulusNodalRestrictW1p {n : ℕ} {a b R : ℝ} (hn : 1 ≤ n) (ha : 0 < a)
    (hbR : b ≤ R) (u : RadialH10 n R) : TauCeti.W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2 :=
  TauCeti.W1p.mk
    ((annulusLpEquiv n a b 2 ha).symm (radialRestrictLp ha.le hbR (radialValL n R hn u)))
    ((annulusLpEquiv n a b 2 ha).symm (radialRestrictLp ha.le hbR (radialDerivL n R hn u)))
    (annulusNodalRestrict_hasWeakFDerivOn hn ha hbR u)

private lemma intervalRepresentativeL_annulusNodalRestrictW1p {n : ℕ} {a b R : ℝ} (hn : 1 ≤ n)
    (ha : 0 < a) (hab : a < b) (hbR : b ≤ R) (u : RadialH10 n R) (t : Icc a b) :
    TauCeti.W1p.intervalRepresentativeL hab (annulusNodalRestrictW1p hn ha hbR u) t =
      radialRep n R hn u t := by
  let g : C(Icc a b, ℝ) := ⟨fun s ↦ radialRep n R hn u s,
    continuousOn_iff_continuous_domRestrict.mp ((continuousOn_radialRep u).mono
      fun _ hr ↦ ⟨ha.trans_le hr.1, hr.2.trans hbR⟩)⟩
  change _ = g t
  refine congrArg (fun f : C(Icc a b, ℝ) ↦ f t) ?_
  rw [TauCeti.W1p.intervalRepresentativeL_eq_iff, annulusNodalRestrictW1p, TauCeti.W1p.value_mk]
  have hac := Measure.absolutelyContinuous_of_le_smul
    (volume_le_smul_radialMeasureOn (n := n) (b := b) ha)
  have h2 : (radialValL n R hn u : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)]
      (radialRep n R hn u : ℝ → ℝ) := by
    rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioo]
    exact (ae_radialMeasure_iff.mp (radialRep_ae_eq_radialValL u).symm).mono
      fun r hr hrI ↦ hr ⟨ha.trans hrI.1, hrI.2.trans_le hbR⟩
  filter_upwards [(annulusLpEquiv_symm_ae ha _).trans
    (hac.ae_eq (radialRestrictLp_ae ha.le hbR (radialValL n R hn u))), h2,
    ae_restrict_mem measurableSet_Ioo] with r hr1 hr2 hrI
  rw [hr1, hr2, projIcc_of_mem hab.le (Ioo_subset_Icc_self hrI)]; rfl

/-- Restrict a global `u ∈ RadialH10 n R` that vanishes at `a` and `b` (`0 < a < b ≤ R`) to
an element of `AnnulusH10 a b`. -/
def annulusNodalRestrict {n : ℕ} {a b R : ℝ} (hn : 1 ≤ n) (ha : 0 < a) (hab : a < b)
    (hbR : b ≤ R) (u : RadialH10 n R) (ha0 : radialRep n R hn u a = 0)
    (hb0 : radialRep n R hn u b = 0) : AnnulusH10 a b :=
  ⟨annulusNodalRestrictW1p hn ha hbR u,
    (TauCeti.W1p.mem_w1p0Submodule_iff_intervalTraceL_eq_zero
        (by norm_num : (2 : ℝ≥0∞) ≠ ∞) hab _).mpr (by
      rw [TauCeti.W1p.intervalTraceL_apply]
      exact Prod.ext
        ((intervalRepresentativeL_annulusNodalRestrictW1p hn ha hab hbR u _).trans ha0)
        ((intervalRepresentativeL_annulusNodalRestrictW1p hn ha hab hbR u _).trans hb0))⟩

/-- Continuous representative agreement on `[a, b]` for `annulusNodalRestrict`. -/
theorem annulusRep_annulusNodalRestrict {n : ℕ} {a b R : ℝ} (hn : 1 ≤ n) (ha : 0 < a)
    (hab : a < b) (hbR : b ≤ R) (u : RadialH10 n R) (ha0 : radialRep n R hn u a = 0)
    (hb0 : radialRep n R hn u b = 0) {r : ℝ} (hr : r ∈ Icc a b) :
    annulusRep hab (annulusNodalRestrict hn ha hab hbR u ha0 hb0) r = radialRep n R hn u r := by
  rw [annulusRep_def, projIcc_of_mem hab.le hr]
  exact intervalRepresentativeL_annulusNodalRestrictW1p hn ha hab hbR u ⟨r, hr⟩

/-- `annulusValL` of `annulusNodalRestrict` agrees a.e. on `(a, b)` with `radialValL`. -/
theorem annulusValL_annulusNodalRestrict_ae {n : ℕ} {a b R : ℝ} (hn : 1 ≤ n) (ha : 0 < a)
    (hab : a < b) (hbR : b ≤ R) (u : RadialH10 n R) (ha0 : radialRep n R hn u a = 0)
    (hb0 : radialRep n R hn u b = 0) :
    (annulusValL n a b ha hab (annulusNodalRestrict hn ha hab hbR u ha0 hb0) : ℝ → ℝ)
        =ᵐ[radialMeasureOn n a b] radialValL n R hn u := by
  refine (annulusValL_ae ha hab _).trans ?_
  change (TauCeti.W1p.value (annulusNodalRestrictW1p hn ha hbR u) : ℝ → ℝ)
    =ᵐ[radialMeasureOn n a b] _
  rw [annulusNodalRestrictW1p, TauCeti.W1p.value_mk]
  exact ((Measure.absolutelyContinuous_of_le_smul
    (radialMeasureOn_le_smul_volume (n := n) (b := b) ha)).ae_eq
      (annulusLpEquiv_symm_ae ha _)).trans (radialRestrictLp_ae ha.le hbR _)

/-- Weak gradient of `annulusNodalRestrict` agrees a.e. on `(a, b)` with `radialDerivL`. -/
theorem gradient_annulusNodalRestrict_ae {n : ℕ} {a b R : ℝ} (hn : 1 ≤ n) (ha : 0 < a)
    (hab : a < b) (hbR : b ≤ R) (u : RadialH10 n R) (ha0 : radialRep n R hn u a = 0)
    (hb0 : radialRep n R hn u b = 0) :
    (TauCeti.W1p.gradient ((annulusNodalRestrict hn ha hab hbR u ha0 hb0 : AnnulusH10 a b) :
        TauCeti.W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2) : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)]
      radialDerivL n R hn u := by
  change (TauCeti.W1p.gradient (annulusNodalRestrictW1p hn ha hbR u) : ℝ → ℝ)
    =ᵐ[volume.restrict (Ioo a b)] _
  rw [annulusNodalRestrictW1p, TauCeti.W1p.gradient_mk]
  exact (annulusLpEquiv_symm_ae ha _).trans
    ((Measure.absolutelyContinuous_of_le_smul
      (volume_le_smul_radialMeasureOn (n := n) (b := b) ha)).ae_eq
      (radialRestrictLp_ae ha.le hbR _))

/-- Zero-extending `annulusNodalRestrict u` gives `radialRep u` on `[a, b]` and `0` outside. -/
theorem radialRep_annulusExtendL_annulusNodalRestrict {n : ℕ} {a b R : ℝ} (hn : 1 ≤ n)
    (ha : 0 < a) (hab : a < b) (hbR : b ≤ R) (u : RadialH10 n R)
    (ha0 : radialRep n R hn u a = 0) (hb0 : radialRep n R hn u b = 0) (r : ℝ) :
    radialRep n R hn
        (annulusExtendL hn ha hab hbR (annulusNodalRestrict hn ha hab hbR u ha0 hb0)) r =
      if r ∈ Icc a b then radialRep n R hn u r else 0 := by
  rw [radialRep_annulusExtendL]; split_ifs with hr
  · exact annulusRep_annulusNodalRestrict hn ha hab hbR u ha0 hb0 hr
  · exact (not_and_or.mp hr).elim (fun h ↦ annulusRep_eq_zero_of_le hab _ (not_le.mp h).le)
      fun h ↦ annulusRep_eq_zero_of_ge hab _ (not_le.mp h).le

/-- Derivative agreement on `[a, b]` between `annulusNodalRestrict u` and a weak radial
eigenfunction `u`. -/
theorem annulusEigDerivRep_annulusNodalRestrict {n : ℕ} {a b R : ℝ} {p : ℝ≥0∞} (hn : 2 ≤ n)
    (ha : 0 < a) (hab : a < b) (hbR : b ≤ R) (hp : p ≠ ∞) (hpn : (n : ℝ) / 2 < p.toReal)
    {q : Lp ℝ p (radialMeasure n R)} {lam : ℝ} {u : RadialH10 n R}
    (heig : IsWeakRadialEigenSol hn (ha.trans (hab.trans_le hbR)) hp hpn q lam u)
    (ha0 : radialRep n R (by omega) u a = 0) (hb0 : radialRep n R (by omega) u b = 0)
    {r : ℝ} (hr : r ∈ Icc a b) :
    annulusEigDerivRep hab (annulusNodalRestrict (by omega) ha hab hbR u ha0 hb0) r =
      radialEigDerivRep n R (by omega) u r := by
  rw [isWeakRadialEigenSol_def] at heig
  have hsub : Icc a b ⊆ Ioc 0 R := fun _ ht ↦ ⟨ha.trans_le ht.1, ht.2.trans hbR⟩
  have hder := ((heig.hasDerivWithinAt_radialRep_Ioc (integrable_zero _ _ _)
    (hsub hr)).mono hsub).congr
    (fun s hs ↦ annulusRep_annulusNodalRestrict (by omega) ha hab hbR u ha0 hb0 hs)
    (annulusRep_annulusNodalRestrict (by omega) ha hab hbR u ha0 hb0 hr)
  rw [annulusEigDerivRep_def, hder.derivWithin (uniqueDiffOn_Icc hab r hr),
    radialEigDerivRep_apply]

/-- If `radialRep u` is nonzero at some point in `(a, b)`, then `annulusNodalRestrict u ≠ 0`. -/
theorem annulusNodalRestrict_ne_zero {n : ℕ} {a b R : ℝ} (hn : 1 ≤ n) (ha : 0 < a) (hab : a < b)
    (hbR : b ≤ R) {u : RadialH10 n R} {ha0 : radialRep n R hn u a = 0}
    {hb0 : radialRep n R hn u b = 0} (hne : ∃ r ∈ Ioo a b, radialRep n R hn u r ≠ 0) :
    annulusNodalRestrict hn ha hab hbR u ha0 hb0 ≠ 0 := by
  obtain ⟨r, hr, hnz⟩ := hne; intro hz; apply hnz
  rw [← annulusRep_annulusNodalRestrict hn ha hab hbR u ha0 hb0 (Ioo_subset_Icc_self hr), hz,
    annulusRep_zero]

/-- **Eigenvalue equation on `(a, b)` for nodal restrictions**: if `u` is a weak radial
eigenfunction for `(q, lam)` vanishing at `a` and `b`, then `annulusNodalRestrict u` solves the
annulus weak eigenvalue equation for `(q|_{(a,b)}, lam)`. -/
theorem annulusForm_annulusNodalRestrict_of_eig {n : ℕ} {a b R : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hn : 2 ≤ n) (ha : 0 < a) (hab : a < b) (hbR : b ≤ R) (hp : p ≠ ∞)
    (hpn : (n : ℝ) / 2 < p.toReal) {q : Lp ℝ p (radialMeasure n R)} {lam : ℝ}
    {u : RadialH10 n R}
    (heig : IsWeakRadialEigenSol hn (ha.trans (hab.trans_le hbR)) hp hpn q lam u)
    (ha0 : radialRep n R (by omega) u a = 0) (hb0 : radialRep n R (by omega) u b = 0) :
    ∀ v : AnnulusH10 a b,
      annulusForm ha hab (radialRestrictLp ha.le hbR q)
          (annulusNodalRestrict (by omega) ha hab hbR u ha0 hb0) v =
        lam * ⟪annulusValL n a b ha hab (annulusNodalRestrict (by omega) ha hab hbR u ha0 hb0),
          annulusValL n a b ha hab v⟫_ℝ := by
  intro v; have hn1 : 1 ≤ n := by omega
  let u_ab := annulusNodalRestrict hn1 ha hab hbR u ha0 hb0
  let v_ext := annulusExtendL hn1 ha hab hbR v
  have hv := (isWeakRadialEigenSol_iff.mp heig) v_ext
  have hu_ae := annulusValL_annulusNodalRestrict_ae hn1 ha hab hbR u ha0 hb0
  have hgrad_ae := gradient_annulusNodalRestrict_ae hn1 ha hab hbR u ha0 hb0
  have hdir : radialDirichletForm n R u v_ext = annulusDirichletForm n a b u_ab v := by
    have hcongr : EqOn (fun r ↦ r ^ (n - 1) • (Ioo a b).indicator
        (fun s ↦ radialDerivL n R hn1 u s *
          TauCeti.W1p.gradient (v : TauCeti.W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2) s) r)
        ((Ioo a b).indicator (fun r ↦ radialDerivL n R hn1 u r *
          TauCeti.W1p.gradient (v : TauCeti.W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2) r *
          radialWeight n r)) (Ioo 0 R) := fun r _ ↦ by
      simp only [Set.indicator_apply, radialWeight_def, smul_eq_mul]; split_ifs <;> ring
    rw [radialDirichletForm_eq_integral_radialDerivL hn1 u v_ext, annulusDirichletForm_apply]
    trans ∫ r, (Ioo a b).indicator (fun s ↦ radialDerivL n R hn1 u s *
        TauCeti.W1p.gradient (v : TauCeti.W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2) s) r
        ∂(radialMeasure n R)
    · refine MeasureTheory.integral_congr_ae
        ((radialDerivL_annulusExtendL_ae hn1 ha hab hbR v).mono fun r hr ↦ ?_)
      dsimp only; rw [hr]; by_cases h : r ∈ Ioo a b <;> simp [h]
    · rw [integral_radialMeasure, setIntegral_congr_fun measurableSet_Ioo hcongr,
        setIntegral_indicator measurableSet_Ioo, inter_eq_right.mpr (Ioo_subset_Ioo ha.le hbR)]
      exact setIntegral_congr_ae measurableSet_Ioo
        (((ae_restrict_iff' measurableSet_Ioo).mp hgrad_ae).mono fun r hr hrI ↦ by rw [hr hrI])
  have hpot : ∫ r, q r * (radialValL n R hn1 u r * radialValL n R hn1 v_ext r)
      ∂(radialMeasure n R) = ∫ r, radialRestrictLp ha.le hbR q r *
        (annulusValL n a b ha hab u_ab r * annulusValL n a b ha hab v r)
        ∂(radialMeasureOn n a b) := by
    trans ∫ r, q r * (radialValL n R hn1 u r * annulusValL n a b ha hab v r)
        ∂(radialMeasureOn n a b)
    · refine integral_radialMeasure_eq_radialMeasureOn ha.le hbR
        ((radialValL_annulusExtendL_ae hn1 ha hab hbR v).mono fun r hr ↦ ?_)
      dsimp only; rw [hr]; by_cases h : r ∈ Ioo a b <;> simp [h]
    · refine MeasureTheory.integral_congr_ae ?_
      filter_upwards [radialRestrictLp_ae ha.le hbR q, hu_ae] with r hq hu'; rw [hq, hu']
  have hmass : ⟪radialValL n R hn1 u, radialValL n R hn1 v_ext⟫_ℝ =
      ⟪annulusValL n a b ha hab u_ab, annulusValL n a b ha hab v⟫_ℝ := by
    rw [L2.inner_def, L2.inner_def]
    trans ∫ r, ⟪radialValL n R hn1 u r, annulusValL n a b ha hab v r⟫_ℝ ∂(radialMeasureOn n a b)
    · refine integral_radialMeasure_eq_radialMeasureOn ha.le hbR
        ((radialValL_annulusExtendL_ae hn1 ha hab hbR v).mono fun r hr ↦ ?_)
      dsimp only; rw [RCLike.inner_apply, conj_trivial, hr]; by_cases h : r ∈ Ioo a b <;> simp [h]
    · refine MeasureTheory.integral_congr_ae ?_
      filter_upwards [hu_ae] with r hu'; simp only [RCLike.inner_apply, conj_trivial]; rw [hu']
  rw [radialForm_apply] at hv; rw [annulusForm_apply, ← hdir, ← hpot, ← hmass, hv]

/-- **Subinterval principal eigenvalue identification on `(a, b)`**: if a weak radial
eigenfunction `u` for `(q, lam)` vanishes at `a` and `b` (`0 < a < b ≤ R`) and has no zeros in
`(a, b)`, then `lam = annulusFirstEig ha hab (radialRestrictLp ha.le hbR q)`. -/
theorem eq_annulusFirstEig_of_nodal_eigfun {n : ℕ} {a b R : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hn : 2 ≤ n) (ha : 0 < a) (hab : a < b) (hbR : b ≤ R) (hp : p ≠ ∞)
    (hpn : (n : ℝ) / 2 < p.toReal) {q : Lp ℝ p (radialMeasure n R)} {lam : ℝ}
    {u : RadialH10 n R}
    (heig : IsWeakRadialEigenSol hn (ha.trans (hab.trans_le hbR)) hp hpn q lam u)
    (ha0 : radialRep n R (by omega) u a = 0) (hb0 : radialRep n R (by omega) u b = 0)
    (hnz : ∀ r ∈ Ioo a b, radialRep n R (by omega) u r ≠ 0) :
    annulusNodalRestrict (by omega) ha hab hbR u ha0 hb0 ≠ 0 ∧
      lam = annulusFirstEig ha hab (radialRestrictLp ha.le hbR q) := by
  let u_ab := annulusNodalRestrict (by omega) ha hab hbR u ha0 hb0
  have hne : u_ab ≠ 0 := annulusNodalRestrict_ne_zero (by omega) ha hab hbR
    ⟨(a + b) / 2, ⟨by linarith, by linarith⟩, hnz _ ⟨by linarith, by linarith⟩⟩
  refine ⟨hne, eq_annulusFirstEig_of_eigfun_ne_zero ha hab (radialRestrictLp ha.le hbR q)
    (annulusForm_annulusNodalRestrict_of_eig hn ha hab hbR hp hpn heig ha0 hb0) fun r hr ↦ ?_⟩
  rw [annulusRep_annulusNodalRestrict (by omega) ha hab hbR u ha0 hb0 (Ioo_subset_Icc_self hr)]
  exact hnz r hr

private lemma exists_radialCutoff_split {n : ℕ} {b R : ℝ} (hn : 1 ≤ n) (hb : 0 < b)
    (u : RadialH10 n R) :
    ∃ (ρ : ℝ → ℝ) (hρ_cd : ContDiff ℝ _ ρ)
      (hρ_const : ∀ r ∈ Metric.ball (0 : ℝ) (b / 3), ρ r = ρ 0)
      (hη_const : ∀ r ∈ Metric.ball (0 : ℝ) (b / 3), 1 - ρ r = 1 - ρ 0),
      (∀ r ≤ b / 3, ρ r = 0) ∧ (∀ r, 2 * b / 3 ≤ r → ρ r = 1) ∧
      u = radialCutoffMulL n R (fun r ↦ 1 - ρ r) (contDiff_const.sub hρ_cd) (by positivity)
            hη_const u +
          radialCutoffMulL n R ρ hρ_cd (by positivity) hρ_const u := by
  obtain ⟨ρ, hρ_cd, hρ_le, hρ_ge, _⟩ := exists_smoothCutoff (show b / 3 < 2 * b / 3 by linarith)
  have hρ_c : ∀ r ∈ Metric.ball (0 : ℝ) (b / 3), ρ r = ρ 0 := fun r hr ↦ by
    rw [hρ_le r (abs_lt.mp (by simpa [Metric.mem_ball, dist_zero_right] using hr)).2.le,
      hρ_le 0 (by positivity)]
  refine ⟨ρ, hρ_cd, hρ_c, fun r hr ↦ by rw [hρ_c r hr], hρ_le, hρ_ge, ?_⟩
  apply radialValL_injective hn; rw [map_add]; apply Lp.ext
  filter_upwards [Lp.coeFn_add (radialValL n R hn _) (radialValL n R hn _),
    radialValL_radialCutoffMulL_ae hn (fun r ↦ 1 - ρ r) (contDiff_const.sub hρ_cd)
      (by positivity : (0 : ℝ) < b / 3) (fun r hr ↦ by rw [hρ_c r hr]) u,
    radialValL_radialCutoffMulL_ae hn ρ hρ_cd (by positivity : (0 : ℝ) < b / 3) hρ_c u]
    with r hadd h1 h2
  rw [hadd, Pi.add_apply, h1, h2]; ring

private lemma restrictL_mem_w1p0Submodule_ball {n : ℕ} {b R : ℝ} (hn : 1 ≤ n) (hb : 0 < b)
    (hbR : b ≤ R) (u : RadialH10 n R) (hb0 : radialRep n R hn u b = 0) :
    TauCeti.W1p.restrictL (radialBall_le_radialBall (n := n) hbR)
        ((u : TauCeti.W1p0 volume (radialBall n R) 2) : TauCeti.W1p volume (radialBall n R) 2) ∈
      TauCeti.w1p0Submodule volume (radialBall n b) 2 := by
  obtain ⟨ρ, hρ_cd, hρ_const, hη_const, hρ_le, hρ_ge, hu_split⟩ :=
    exists_radialCutoff_split hn hb u
  have ha : (0 : ℝ) < b / 3 := by positivity
  let η : ℝ → ℝ := fun r ↦ 1 - ρ r
  have hη_cd : ContDiff ℝ _ η := contDiff_const.sub hρ_cd
  let u₁ := radialCutoffMulL n R η hη_cd ha hη_const u
  let u₂ := radialCutoffMulL n R ρ hρ_cd ha hρ_const u
  let toW (z : RadialH10 n R) : TauCeti.W1p volume (radialBall n R) 2 :=
    (z : TauCeti.W1p0 volume (radialBall n R) 2)
  let res := TauCeti.W1p.restrictL (mu := volume) (p := 2) (radialBall_le_radialBall (n := n) hbR)
  have hsub := SetLike.coe_subset_coe.mpr (radialBall_le_radialBall (n := n) hbR)
  have hw₁_mem : res (toW u₁) ∈ TauCeti.w1p0Submodule volume (radialBall n b) 2 := by
    refine TauCeti.W1p.mem_w1p0Submodule_of_isCompact (ENNReal.ofNat_ne_top (n := 2))
      (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) (2 * b / 3))
      (fun x hx ↦ mem_radialBall_iff.mpr ((mem_closedBall_zero_iff.mp hx).trans_lt (by linarith)))
      ?_
    filter_upwards [TauCeti.W1p.value_restrictL_ae (radialBall_le_radialBall (n := n) hbR)
      (toW u₁), ae_restrict_of_ae_restrict_of_subset hsub
      (value_radialCutoffMulL_ae η hη_cd ha hη_const u)] with x hx1 hx2 hxK
    rw [hx1, hx2]; dsimp [η]
    rw [hρ_ge ‖x‖ (le_of_not_gt fun hlt ↦ hxK (mem_closedBall_zero_iff.mpr hlt.le)), sub_self,
      zero_mul]
  have hw₂_mem : res (toW u₂) ∈ TauCeti.w1p0Submodule volume (radialBall n b) 2 := by
    let g : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ ρ ‖x‖ * radialRep n R hn u ‖x‖
    have hg_cont : ContinuousOn g (closure (radialBall n b : Set (EuclideanSpace ℝ (Fin n)))) := by
      refine ContinuousOn.mono (fun x hx ↦ ?_)
        (isClosed_closedBall.closure_subset_iff.mpr (coe_radialBall n b ▸ ball_subset_closedBall))
      rcases lt_or_ge ‖x‖ (b / 3) with hlt | hge
      · exact continuousWithinAt_const.congr_of_eventuallyEq (mem_nhdsWithin_of_mem_nhds
          (Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hlt))
            fun y hy ↦ by dsimp [g]; rw [hρ_le ‖y‖ (mem_ball_zero_iff.mp hy).le, zero_mul]))
          (by dsimp [g]; rw [hρ_le ‖x‖ hlt.le, zero_mul])
      · have hcont_U : ContinuousOn g (Metric.closedBall 0 b ∩ {y | (b / 3) / 2 < ‖y‖}) :=
          (hρ_cd.continuous.comp continuous_norm).continuousOn.mul
            ((continuousOn_radialRep u).comp continuous_norm.continuousOn fun y hy ↦
              ⟨(half_pos ha).trans hy.2, (mem_closedBall_zero_iff.mp hy.1).trans hbR⟩)
        exact (hcont_U x ⟨hx, by change (b / 3) / 2 < ‖x‖; linarith⟩).mono_of_mem_nhdsWithin
          (inter_mem_nhdsWithin _ ((isOpen_Ioi.preimage continuous_norm).mem_nhds
            (show (b / 3) / 2 < ‖x‖ by linarith)))
    have hg_front : ∀ x ∈ frontier (radialBall n b : Set (EuclideanSpace ℝ (Fin n))), g x = 0 := by
      intro x hx; rw [coe_radialBall, frontier, Metric.isOpen_ball.interior_eq] at hx
      dsimp [g]; rw [le_antisymm (mem_closedBall_zero_iff.mp (closure_ball_subset_closedBall hx.1))
        (not_lt.mp (mt mem_ball_zero_iff.mpr hx.2)), hb0, mul_zero]
    have hw₂_ae : TauCeti.W1p.value (res (toW u₂)) =ᵐ[volume.restrict (radialBall n b)] g := by
      filter_upwards [TauCeti.W1p.value_restrictL_ae (radialBall_le_radialBall (n := n) hbR)
          (toW u₂), ae_restrict_of_ae_restrict_of_subset hsub
          (value_radialCutoffMulL_ae ρ hρ_cd ha hρ_const u),
        ae_restrict_of_ae_restrict_of_subset hsub (radialValL_ae (hn := hn) u),
        ae_restrict_of_ae_restrict_of_subset hsub
          ((ae_comp_norm_ball_iff hn R _).mpr (radialRep_ae_eq_radialValL u))]
        with x hx1 hx2 hx3 hx4
      rw [hx1, hx2, hx3, ← hx4]
    exact TauCeti.W1p.mem_w1p0Submodule_of_continuousOn_closure (ENNReal.ofNat_ne_top (n := 2))
      (isBounded_radialBall n b) hg_cont hg_front hw₂_ae
  rw [show res (toW u) = res (toW u₁) + res (toW u₂) from by
    rw [← map_add]; exact congrArg res (congrArg toW hu_split)]
  exact (TauCeti.w1p0Submodule volume (radialBall n b) 2).toSubmodule.add_mem hw₁_mem hw₂_mem

private lemma restrictL_mem_radialH10 {n : ℕ} {b R : ℝ} (hn : 1 ≤ n) (hb : 0 < b)
    (hbR : b ≤ R) (u : RadialH10 n R) (hb0 : radialRep n R hn u b = 0) :
    (⟨TauCeti.W1p.restrictL (radialBall_le_radialBall hbR)
        ((u : TauCeti.W1p0 volume (radialBall n R) 2) : TauCeti.W1p volume (radialBall n R) 2),
      restrictL_mem_w1p0Submodule_ball hn hb hbR u hb0⟩ :
        TauCeti.W1p0 volume (radialBall n b) 2) ∈ radialH10Submodule n b := by
  rw [radialH10Submodule_def, ClosedSubmodule.mem_comap, TauCeti.W1p0.valueL_apply,
    mem_radialLpSubspace_iff_exists_radial_ae hn]
  refine ⟨(radialValL n R hn u : ℝ → ℝ), ?_⟩
  filter_upwards [TauCeti.W1p.value_restrictL_ae (radialBall_le_radialBall hbR)
    ((u : TauCeti.W1p0 volume (radialBall n R) 2) : TauCeti.W1p volume (radialBall n R) 2),
    ae_restrict_of_ae_restrict_of_subset (SetLike.coe_subset_coe.mpr
      (radialBall_le_radialBall (n := n) hbR)) (radialValL_ae (hn := hn) u)]
    with x hx1 hx2; exact hx1.trans hx2

/-- Restrict a global `u ∈ RadialH10 n R` vanishing at `b ∈ (0, R]` (`radialRep u b = 0`) to
an element of `RadialH10 n b`, without assuming continuity of `u` at the origin. -/
def ballNodalRestrict {n : ℕ} {b R : ℝ} (hn : 1 ≤ n) (hb : 0 < b) (hbR : b ≤ R)
    (u : RadialH10 n R) (hb0 : radialRep n R hn u b = 0) : RadialH10 n b :=
  ⟨⟨TauCeti.W1p.restrictL (radialBall_le_radialBall hbR)
      ((u : TauCeti.W1p0 volume (radialBall n R) 2) : TauCeti.W1p volume (radialBall n R) 2),
    restrictL_mem_w1p0Submodule_ball hn hb hbR u hb0⟩,
    restrictL_mem_radialH10 hn hb hbR u hb0⟩

/-- `radialValL` of `ballNodalRestrict` agrees `radialMeasure n b`-a.e. with `radialValL`. -/
theorem radialValL_ballNodalRestrict_ae {n : ℕ} {b R : ℝ} (hn : 1 ≤ n) (hb : 0 < b)
    (hbR : b ≤ R) (u : RadialH10 n R) (hb0 : radialRep n R hn u b = 0) :
    (radialValL n b hn (ballNodalRestrict hn hb hbR u hb0) : ℝ → ℝ) =ᵐ[radialMeasure n b]
      radialValL n R hn u := by
  rw [Filter.EventuallyEq, ← ae_comp_norm_ball_iff hn b]
  filter_upwards [radialValL_ae (hn := hn) (ballNodalRestrict hn hb hbR u hb0),
    TauCeti.W1p.value_restrictL_ae (radialBall_le_radialBall hbR)
      ((u : TauCeti.W1p0 volume (radialBall n R) 2) : TauCeti.W1p volume (radialBall n R) 2),
    ae_restrict_of_ae_restrict_of_subset
      (SetLike.coe_subset_coe.mpr (radialBall_le_radialBall (n := n) hbR))
      (radialValL_ae (hn := hn) u)] with x hx1 hx2 hx3
  exact hx1.symm.trans (hx2.trans hx3)

/-- `radialDerivL` of `ballNodalRestrict` agrees `radialMeasure n b`-a.e. with `radialDerivL`. -/
theorem radialDerivL_ballNodalRestrict_ae {n : ℕ} {b R : ℝ} (hn : 1 ≤ n) (hb : 0 < b)
    (hbR : b ≤ R) (u : RadialH10 n R) (hb0 : radialRep n R hn u b = 0) :
    (radialDerivL n b hn (ballNodalRestrict hn hb hbR u hb0) : ℝ → ℝ) =ᵐ[radialMeasure n b]
      radialDerivL n R hn u := by
  have h1 : TauCeti.HasWeakLineDerivOn volume ⟨Ioo 0 b, isOpen_Ioo⟩
      (radialValL n b hn (ballNodalRestrict hn hb hbR u hb0) : ℝ → ℝ)
      (radialDerivL n R hn u : ℝ → ℝ) 1 := by
    refine (hasWeakLineDerivOn_radialValL_Ioo hn le_rfl hbR u).congr_ae ?_
    change _ =ᵐ[volume.restrict (Ioo 0 b)] _
    rw [EventuallyEq, ae_restrict_iff' measurableSet_Ioo]
    exact (ae_radialMeasure_iff.mp (radialValL_ballNodalRestrict_ae hn hb hbR u hb0)).mono
      fun r hr hrI ↦ (hr hrI).symm
  rw [EventuallyEq, ae_radialMeasure_iff]
  exact (ae_restrict_iff' measurableSet_Ioo).mp
    ((hasWeakLineDerivOn_radialValL hn (ballNodalRestrict hn hb hbR u hb0)).ae_eq h1)

/-- Continuous representative agreement on `(0, b]` for `ballNodalRestrict`. -/
theorem radialRep_ballNodalRestrict {n : ℕ} {b R : ℝ} (hn : 1 ≤ n) (hb : 0 < b) (hbR : b ≤ R)
    (u : RadialH10 n R) (hb0 : radialRep n R hn u b = 0) {r : ℝ} (hr : r ∈ Ioc 0 b) :
    radialRep n b hn (ballNodalRestrict hn hb hbR u hb0) r = radialRep n R hn u r := by
  rw [radialRep_of_mem _ hr, show ∫ s in r..b,
      (radialDerivL n b hn (ballNodalRestrict hn hb hbR u hb0) : ℝ → ℝ) s =
      ∫ s in r..b, (radialDerivL n R hn u : ℝ → ℝ) s from intervalIntegral.integral_congr_ae (by
    filter_upwards [ae_radialMeasure_iff.mp (radialDerivL_ballNodalRestrict_ae hn hb hbR u hb0),
      ae_ne b] with s hs hsb hsmem
    exact hs ⟨hr.1.trans (uIoc_of_le hr.2 ▸ hsmem).1,
      lt_of_le_of_ne (uIoc_of_le hr.2 ▸ hsmem).2 hsb⟩),
    integral_radialDerivL_eq_radialRep_sub hr.1 hr.2 hbR u, hb0, zero_sub, neg_neg]

/-- Derivative agreement on `(0, b]` between `ballNodalRestrict u` and a weak radial
eigenfunction `u`. -/
theorem radialEigDerivRep_ballNodalRestrict {n : ℕ} {b R : ℝ} {p : ℝ≥0∞} (hn : 2 ≤ n)
    (hb : 0 < b) (hbR : b ≤ R) (hp : p ≠ ∞) (hpn : (n : ℝ) / 2 < p.toReal)
    {q : Lp ℝ p (radialMeasure n R)} {lam : ℝ} {u : RadialH10 n R}
    (heig : IsWeakRadialEigenSol hn (hb.trans_le hbR) hp hpn q lam u)
    (hb0 : radialRep n R (by omega) u b = 0) {r : ℝ} (hr : r ∈ Ioc 0 b) :
    radialEigDerivRep n b (by omega) (ballNodalRestrict (by omega) hb hbR u hb0) r =
      radialEigDerivRep n R (by omega) u r := by
  rw [isWeakRadialEigenSol_def] at heig
  have hsub : Ioc 0 b ⊆ Ioc 0 R := fun _ ht ↦ ⟨ht.1, ht.2.trans hbR⟩
  have hder := ((heig.hasDerivWithinAt_radialRep_Ioc (integrable_zero _ _ _)
    (hsub hr)).mono hsub).congr
    (fun s hs ↦ radialRep_ballNodalRestrict (by omega) hb hbR u hb0 hs)
    (radialRep_ballNodalRestrict (by omega) hb hbR u hb0 hr)
  rw [radialEigDerivRep_apply, radialInhomDerivRep_def,
    hder.derivWithin (uniqueDiffOn_Ioc 0 b r hr), radialEigDerivRep_apply]

/-- If `radialRep u` is nonzero at some point in `(0, b)`, then `ballNodalRestrict u ≠ 0`. -/
theorem ballNodalRestrict_ne_zero {n : ℕ} {b R : ℝ} (hn : 1 ≤ n) (hb : 0 < b) (hbR : b ≤ R)
    {u : RadialH10 n R} {hb0 : radialRep n R hn u b = 0}
    (hne : ∃ r ∈ Ioo 0 b, radialRep n R hn u r ≠ 0) :
    ballNodalRestrict hn hb hbR u hb0 ≠ 0 := by
  obtain ⟨r, hr, hnz⟩ := hne; intro hz; apply hnz
  rw [← radialRep_ballNodalRestrict hn hb hbR u hb0 (Ioo_subset_Ioc_self hr), hz, radialRep_zero]

/-- **Eigenvalue equation on `(0, b)` for left-ball nodal restrictions**: if `u` is a weak radial
eigenfunction for `(q, lam)` vanishing at `b`, then `ballNodalRestrict u` satisfies
`IsWeakRadialEigenSol` on `(0, b)` with potential `radialRestrictMeasure hbR q` and eigenvalue
`lam`. -/
theorem isWeakRadialEigenSol_ballNodalRestrict {n : ℕ} {b R : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hn : 2 ≤ n) (hb : 0 < b) (hbR : b ≤ R) (hp : p ≠ ∞) (hpn : (n : ℝ) / 2 < p.toReal)
    {q : Lp ℝ p (radialMeasure n R)} {lam : ℝ} {u : RadialH10 n R}
    (heig : IsWeakRadialEigenSol hn (hb.trans_le hbR) hp hpn q lam u)
    (hb0 : radialRep n R (by omega) u b = 0) :
    IsWeakRadialEigenSol hn hb hp hpn (radialRestrictMeasure hbR q) lam
      (ballNodalRestrict (by omega) hb hbR u hb0) := by
  rw [isWeakRadialEigenSol_iff]; intro v; have hn1 : 1 ≤ n := by omega
  let u_b := ballNodalRestrict hn1 hb hbR u hb0; let v_ext := ballExtendL hn1 hbR v
  have hv := (isWeakRadialEigenSol_iff.mp heig) v_ext
  have hu_ae := radialValL_ballNodalRestrict_ae hn1 hb hbR u hb0
  have hsub := SetLike.coe_subset_coe.mpr (radialBall_le_radialBall (n := n) hbR)
  have hdir : radialDirichletForm n R u v_ext = radialDirichletForm n b u_b v := by
    rw [radialDirichletForm_def, radialDirichletForm_def, L2.inner_def, L2.inner_def]
    have hgrad_v : radialGradL n R v_ext = TauCeti.extendByZeroLpₗᵢ ℝ volume
        (radialBall n b).isOpen.nullMeasurableSet hsub (radialGradL n b v) := by
      rw [radialGradL_apply, radialGradL_apply, coe_ballExtendL,
        TauCeti.W1p0.gradient_extendByZeroL]
    have hgrad_u : (radialGradL n R u : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
        =ᵐ[volume.restrict (radialBall n b)] radialGradL n b u_b := by
      rw [radialGradL_apply, radialGradL_apply]
      exact (TauCeti.W1p.gradient_restrictL_ae (radialBall_le_radialBall (n := n) hbR)
        ((u : TauCeti.W1p0 volume (radialBall n R) 2) :
          TauCeti.W1p volume (radialBall n R) 2)).symm
    refine congrArg ((sphereArea n)⁻¹ * ·) ?_
    trans ∫ x in radialBall n R, (radialBall n b : Set (EuclideanSpace ℝ (Fin n))).indicator
        (fun y ↦ ⟪radialGradL n R u y, radialGradL n b v y⟫_ℝ) x
    · refine MeasureTheory.integral_congr_ae ?_
      filter_upwards [hgrad_v ▸ TauCeti.coeFn_extendByZeroLpₗᵢ ℝ
        (radialBall n b).isOpen.nullMeasurableSet hsub (radialGradL n b v)] with x hx
      rw [hx]; by_cases h : x ∈ (radialBall n b : Set (EuclideanSpace ℝ (Fin n))) <;> simp [h]
    · rw [MeasureTheory.integral_indicator (radialBall n b).isOpen.measurableSet,
        Measure.restrict_restrict (radialBall n b).isOpen.measurableSet, inter_eq_left.mpr hsub]
      exact MeasureTheory.integral_congr_ae (hgrad_u.mono fun x hx ↦ by dsimp only; rw [hx])
  have hpot : ∫ r, q r * (radialValL n R hn1 u r * radialValL n R hn1 v_ext r)
      ∂(radialMeasure n R) = ∫ r, radialRestrictMeasure hbR q r *
        (radialValL n b hn1 u_b r * radialValL n b hn1 v r) ∂(radialMeasure n b) := by
    trans ∫ r, q r * (radialValL n R hn1 u r * radialValL n b hn1 v r) ∂(radialMeasure n b)
    · refine integral_radialMeasure_eq_ball hbR
        ((radialValL_ballExtendL_ae hn1 hbR v).mono fun r hr ↦ ?_)
      dsimp only; rw [hr]; by_cases h : r ∈ Iio b <;> simp [h]
    · refine MeasureTheory.integral_congr_ae ?_
      filter_upwards [radialRestrictMeasure_ae hbR q, hu_ae] with r hq hu'; rw [hq, hu']
  have hmass : ⟪radialValL n R hn1 u, radialValL n R hn1 v_ext⟫_ℝ =
      ⟪radialValL n b hn1 u_b, radialValL n b hn1 v⟫_ℝ := by
    rw [L2.inner_def, L2.inner_def]
    trans ∫ r, ⟪radialValL n R hn1 u r, radialValL n b hn1 v r⟫_ℝ ∂(radialMeasure n b)
    · refine integral_radialMeasure_eq_ball hbR
        ((radialValL_ballExtendL_ae hn1 hbR v).mono fun r hr ↦ ?_)
      dsimp only; rw [RCLike.inner_apply, conj_trivial, hr]; by_cases h : r ∈ Iio b <;> simp [h]
    · refine MeasureTheory.integral_congr_ae ?_
      filter_upwards [hu_ae] with r hu'; simp only [RCLike.inner_apply, conj_trivial]; rw [hu']
  rw [radialForm_apply] at hv; rw [radialForm_apply, ← hdir, ← hpot, ← hmass, hv]

/-! ### 3. 1D Green / Integration-by-Parts Formulas for Extended Solutions -/

/-- **1D Green / integration-by-parts formula on `(a, b)`**: for any eigenfunction
`u ∈ AnnulusH10 a b` with eigenvalue `lam` on `q|_{(a, b)}` and any global test function
`ψ ∈ RadialH10 n R`,
`a_q(annulusExtendL u, ψ) - lam ⟪annulusExtendL u, ψ⟫_w = w(b) u'(b⁻) ψ(b) - w(a) u'(a⁺) ψ(a)`. -/
theorem radialForm_annulusExtendL_sub_lam {n : ℕ} {a b R : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hn : 2 ≤ n) (ha : 0 < a) (hab : a < b) (hbR : b ≤ R) (hp : p ≠ ∞)
    (hpn : (n : ℝ) / 2 < p.toReal) (q : Lp ℝ p (radialMeasure n R)) {lam : ℝ}
    {u : AnnulusH10 a b}
    (heig : ∀ v : AnnulusH10 a b, annulusForm ha hab (radialRestrictLp ha.le hbR q) u v =
      lam * ⟪annulusValL n a b ha hab u, annulusValL n a b ha hab v⟫_ℝ)
    (ψ : RadialH10 n R) :
    radialForm hn (ha.trans (hab.trans_le hbR)) hp hpn q
        (annulusExtendL (by omega) ha hab hbR u) ψ -
      lam * ⟪radialValL n R (by omega) (annulusExtendL (by omega) ha hab hbR u),
        radialValL n R (by omega) ψ⟫_ℝ =
      radialWeight n b * annulusEigDerivRep hab u b * radialRep n R (by omega) ψ b -
        radialWeight n a * annulusEigDerivRep hab u a * radialRep n R (by omega) ψ a := by
  have hn1 : 1 ≤ n := by omega
  let q_ab := radialRestrictLp ha.le hbR q; let u_ext := annulusExtendL hn1 ha hab hbR u
  obtain ⟨_, hd_ae, _, hd_ac, hd_ae_deriv, _⟩ := annulus_eigfun_regularity ha hab q_ab heig
  have hd_ae_deriv' : ∀ᵐ r, r ∈ uIoc a b →
      HasDerivAt (fun s ↦ radialWeight n s * annulusEigDerivRep hab u s)
        (radialWeight n r * ((q r - lam) * annulusRep hab u r)) r := by
    filter_upwards [hd_ae_deriv, (ae_radialMeasureOn_iff ha.le).mp
      (radialRestrictLp_ae ha.le hbR q), ae_ne b] with r hdr hq hne hm
    have hm' : r ∈ Ioc a b := uIoc_of_le hab.le ▸ hm
    exact (hdr hm).congr_deriv (by
      dsimp only [q_ab]; rw [hq ⟨hm'.1, lt_of_le_of_ne hm'.2 hne⟩]; ring)
  have hu_val : (fun r ↦ radialValL n R hn1 u_ext r * radialValL n R hn1 ψ r)
      =ᵐ[radialMeasure n R]
      (Ioo a b).indicator (fun r ↦ annulusRep hab u r * radialRep n R hn1 ψ r) := by
    have hrep_on : annulusRep hab u =ᵐ[(radialMeasure n R).restrict (Ioo a b)]
        annulusValL n a b ha hab u :=
      radialMeasureOn_eq_restrict_radialMeasure ha.le hbR ▸ annulusRep_ae ha hab u
    filter_upwards [radialValL_annulusExtendL_ae hn1 ha hab hbR u,
      radialRep_ae_eq_radialValL (hn := hn1) ψ, (ae_restrict_iff' measurableSet_Ioo).mp hrep_on]
      with r h1 h2 h3
    rw [h1, ← h2]; by_cases hrab : r ∈ Ioo a b
    · rw [Set.indicator_of_mem hrab, Set.indicator_of_mem hrab, h3 hrab]
    · simp [hrab]
  have hu_der : (fun r ↦ radialDerivL n R hn1 u_ext r * radialDerivL n R hn1 ψ r)
      =ᵐ[radialMeasure n R]
      (Ioo a b).indicator (fun r ↦ annulusEigDerivRep hab u r * radialDerivL n R hn1 ψ r) := by
    have hd_ae_rad : ∀ᵐ r ∂(radialMeasure n R), r ∈ Ioo a b →
        TauCeti.W1p.gradient (u : TauCeti.W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2) r =
          annulusEigDerivRep hab u r := ae_radialMeasure_iff.mpr
      (((ae_radialMeasureOn_iff ha.le).mp ((Measure.absolutelyContinuous_of_le_smul
        (radialMeasureOn_le_smul_volume (n := n) (b := b) ha)).ae_eq hd_ae)).mono
        fun r hr _ hrab ↦ hr hrab)
    filter_upwards [radialDerivL_annulusExtendL_ae hn1 ha hab hbR u, hd_ae_rad] with r h1 h2
    rw [h1]; by_cases hrab : r ∈ Ioo a b
    · rw [Set.indicator_of_mem hrab, Set.indicator_of_mem hrab, h2 hrab]
    · simp [hrab]
  exact radialForm_sub_lam_of_ibp_Ioo hn ha hab hbR hp hpn q lam u_ext ψ
    (annulusRep hab u) (annulusEigDerivRep hab u) (continuous_annulusRep hab u).continuousOn
    hd_ac hd_ae_deriv' hu_val hu_der

/-- **1D Green / integration-by-parts formula on `(0, b)`**: for any eigenfunction
`u ∈ RadialH10 n b` with eigenvalue `lam` on `q|_{(0, b)}` and any global test function
`ψ ∈ RadialH10 n R`,
`a_q(ballExtendL u, ψ) - lam ⟪ballExtendL u, ψ⟫_w = w(b) u'(b⁻) ψ(b)`. -/
theorem radialForm_ballExtendL_sub_lam {n : ℕ} {b R : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hn : 2 ≤ n) (hb : 0 < b) (hbR : b ≤ R) (hp : p ≠ ∞) (hpn : (n : ℝ) / 2 < p.toReal)
    (q : Lp ℝ p (radialMeasure n R)) {lam : ℝ} {u : RadialH10 n b}
    (heig : IsWeakRadialEigenSol hn hb hp hpn (radialRestrictMeasure hbR q) lam u)
    (ψ : RadialH10 n R) :
    radialForm hn (hb.trans_le hbR) hp hpn q (ballExtendL (by omega) hbR u) ψ -
      lam * ⟪radialValL n R (by omega) (ballExtendL (by omega) hbR u),
        radialValL n R (by omega) ψ⟫_ℝ =
      radialWeight n b * radialEigDerivRep n b (by omega) u b *
        radialRep n R (by omega) ψ b := by
  have hn1 : 1 ≤ n := by omega
  have hR : 0 < R := hb.trans_le hbR
  let a : ℝ := b / 3
  have ⟨ha, hab, hcb⟩ : 0 < a ∧ a < b ∧ 2 * b / 3 < b :=
    ⟨by positivity, by dsimp [a]; linarith, by linarith⟩
  obtain ⟨ρ, hρ_cd, hρ_const, hη_const, hρ_le, hρ_ge, hψ_split⟩ :=
    exists_radialCutoff_split hn1 hb ψ
  let η : ℝ → ℝ := fun r ↦ 1 - ρ r; have hη_cd : ContDiff ℝ _ η := contDiff_const.sub hρ_cd
  let ψ₁ := radialCutoffMulL n R η hη_cd ha hη_const ψ
  let ψ₂ := radialCutoffMulL n R ρ hρ_cd ha hρ_const ψ
  have hψ₁_b0 : radialRep n R hn1 ψ₁ b = 0 := by
    rw [radialRep_radialCutoffMulL hn1 η hη_cd ha hη_const ψ ⟨hb, hbR⟩]
    dsimp [η]; rw [hρ_ge b hcb.le, sub_self, zero_mul]
  let ψ₁_b : RadialH10 n b := ballNodalRestrict hn1 hb hbR ψ₁ hψ₁_b0
  have hψ₁_ext : ballExtendL hn1 hbR ψ₁_b = ψ₁ := by
    apply radialValL_injective hn1; apply Lp.ext
    have h_on : (radialValL n b hn1 ψ₁_b : ℝ → ℝ) =ᵐ[(radialMeasure n R).restrict (Iio b)]
        radialValL n R hn1 ψ₁ :=
      radialMeasure_eq_restrict_Iio hbR ▸ radialValL_ballNodalRestrict_ae hn1 hb hbR ψ₁ hψ₁_b0
    filter_upwards [radialValL_ballExtendL_ae hn1 hbR ψ₁_b, (ae_restrict_iff' measurableSet_Iio).mp
      h_on, radialValL_radialCutoffMulL_ae hn1 η hη_cd ha hη_const ψ] with r h1 h2 h3
    rw [h1]; by_cases hrb : r ∈ Iio b
    · rw [Set.indicator_of_mem hrb, h2 hrb]
    · rw [Set.indicator_of_notMem hrb, h3]; dsimp [η]
      rw [hρ_ge r (hcb.le.trans (not_lt.mp hrb)), sub_self, zero_mul]
  have hterm₁ : radialForm hn hR hp hpn q (ballExtendL hn1 hbR u) ψ₁ -
      lam * ⟪radialValL n R hn1 (ballExtendL hn1 hbR u), radialValL n R hn1 ψ₁⟫_ℝ = 0 := by
    rw [← hψ₁_ext, radialForm_ballExtendL hn hb hbR hp hpn q u ψ₁_b,
      inner_radialValL_ballExtendL hn1 hbR u ψ₁_b, (isWeakRadialEigenSol_iff.mp heig) ψ₁_b,
      sub_self]
  have h_ac := heig.absolutelyContinuousOnInterval_weighted_derivRep ha hab.le le_rfl
  rw [isWeakRadialEigenSol_def] at heig
  have hd_ae_deriv : ∀ᵐ r, r ∈ uIoc a b →
      HasDerivAt (fun s ↦ radialWeight n s * radialEigDerivRep n b hn1 u s)
        (radialWeight n r * ((q r - lam) * radialRep n b hn1 u r)) r := by
    filter_upwards [heig.ae_hasDerivAt_weighted_derivRep (integrable_zero _ _ _),
      ae_radialMeasure_iff.mp (radialRestrictMeasure_ae hbR q), ae_ne b] with r hdr hq hne hm
    have hIoo : r ∈ Ioo 0 b := ⟨ha.trans (uIoc_of_le hab.le ▸ hm).1,
      lt_of_le_of_ne (uIoc_of_le hab.le ▸ hm).2 hne⟩
    exact ((hdr hIoo).congr_of_eventuallyEq (Eventually.of_forall fun s ↦ by
      simp [radialEigDerivRep_apply])).congr_deriv (by rw [hq hIoo, Pi.zero_apply, sub_zero])
  have hu_val : (fun r ↦ radialValL n R hn1 (ballExtendL hn1 hbR u) r *
        radialValL n R hn1 ψ₂ r) =ᵐ[radialMeasure n R]
      (Ioo a b).indicator (fun r ↦ radialRep n b hn1 u r * radialRep n R hn1 ψ₂ r) := by
    have hu_on : (radialRep n b hn1 u : ℝ → ℝ) =ᵐ[(radialMeasure n R).restrict (Iio b)]
        radialValL n b hn1 u :=
      radialMeasure_eq_restrict_Iio hbR ▸ radialRep_ae_eq_radialValL (hn := hn1) u
    filter_upwards [radialValL_ballExtendL_ae hn1 hbR u,
      radialValL_radialCutoffMulL_ae hn1 ρ hρ_cd ha hρ_const ψ,
      radialRep_ae_eq_radialValL (hn := hn1) ψ₂,
      (ae_restrict_iff' measurableSet_Iio).mp hu_on] with r h1 h2 h3 h4
    rw [h1, ← h3]; by_cases hrab : r ∈ Ioo a b
    · rw [Set.indicator_of_mem hrab, Set.indicator_of_mem (mem_Iio.mpr hrab.2), ← h4 hrab.2]
    · rw [Set.indicator_of_notMem hrab]
      rcases not_and_or.mp hrab with hra | hrb
      · rw [h3, show radialValL n R hn1 ψ₂ r = 0 by
          rw [h2, hρ_le r (not_lt.mp hra), zero_mul], mul_zero]
      · rw [Set.indicator_of_notMem (show r ∉ Iio b from hrb), zero_mul]
  have hu_der : (fun r ↦ radialDerivL n R hn1 (ballExtendL hn1 hbR u) r *
        radialDerivL n R hn1 ψ₂ r) =ᵐ[radialMeasure n R]
      (Ioo a b).indicator
        (fun r ↦ radialEigDerivRep n b hn1 u r * radialDerivL n R hn1 ψ₂ r) := by
    have hderiv_on : radialInhomDerivRep n b hn1 u =ᵐ[(radialMeasure n R).restrict (Iio b)]
        radialDerivL n b hn1 u :=
      radialMeasure_eq_restrict_Iio hbR ▸ heig.derivRep_ae_eq_radialDerivL (integrable_zero _ _ _)
    filter_upwards [radialDerivL_ballExtendL_ae hn1 hb hbR u,
      radialDerivL_radialCutoffMulL_ae hn1 ρ hρ_cd ha hρ_const ψ,
      (ae_restrict_iff' measurableSet_Iio).mp hderiv_on,
      ae_radialMeasure_iff.mpr (((ae_ne a).and (ae_ne b)).mono fun _ h _ ↦ h)] with r h1 h2 hdu hne
    rw [h1]; by_cases hrab : r ∈ Ioo a b
    · rw [Set.indicator_of_mem hrab, Set.indicator_of_mem (mem_Iio.mpr hrab.2),
        ← hdu hrab.2, radialEigDerivRep_apply]
    · rw [Set.indicator_of_notMem hrab]
      rcases not_and_or.mp hrab with hra | hrb
      · have hlt : r < a := lt_of_le_of_ne (not_lt.mp hra) hne.1
        have hd0 : deriv ρ r = 0 := ((hasDerivAt_const r (0 : ℝ)).congr_of_eventuallyEq
          (Filter.eventually_of_mem (Iio_mem_nhds hlt) fun s hs ↦ hρ_le s hs.le)).deriv
        rw [show radialDerivL n R hn1 ψ₂ r = 0 by
          rw [h2, hρ_le r hlt.le, hd0, zero_mul, zero_mul, add_zero], mul_zero]
      · rw [Set.indicator_of_notMem (show r ∉ Iio b from hrb), zero_mul]
  have hterm₂ := radialForm_sub_lam_of_ibp_Ioo hn ha hab hbR hp hpn q lam
    (ballExtendL hn1 hbR u) ψ₂ (radialRep n b hn1 u) (radialEigDerivRep n b hn1 u)
    ((continuousOn_radialRep u).mono fun r hr ↦ ⟨ha.trans_le hr.1, hr.2⟩)
    h_ac hd_ae_deriv hu_val hu_der
  rw [radialRep_radialCutoffMulL hn1 ρ hρ_cd ha hρ_const ψ ⟨ha, (hab.trans_le hbR).le⟩,
    hρ_le a le_rfl, zero_mul, radialRep_radialCutoffMulL hn1 ρ hρ_cd ha hρ_const ψ ⟨hb, hbR⟩,
    hρ_ge b hcb.le, one_mul, mul_zero, sub_zero] at hterm₂
  have hadd := congrArg₂ (· + ·) hterm₁ hterm₂
  rw [zero_add] at hadd; rw [← hadd, hψ_split, map_add, map_add, inner_add_right]; ring

/-! ### 4. Multi-Interval Piecewise Alternating-Sign Flux Gluing -/

private lemma tau_one_pos {m : ℕ} (hm : 1 ≤ m) {τ : Fin (m + 1) → ℝ} (hτ0 : τ 0 = 0)
    (hmono : StrictMono τ) : 0 < τ ⟨1, by omega⟩ :=
  hτ0.symm.trans_lt (hmono (Fin.lt_def.mpr Nat.zero_lt_one))

private lemma tau_pos {m : ℕ} {τ : Fin (m + 1) → ℝ} (hτ0 : τ 0 = 0) (hmono : StrictMono τ)
    (k : Fin (m - 1)) : 0 < τ ⟨k.1 + 1, by omega⟩ :=
  hτ0.symm.trans_lt (hmono (Fin.lt_def.mpr (Nat.zero_lt_succ k.1) :
    (0 : Fin (m + 1)) < ⟨k.1 + 1, by omega⟩))

private lemma tau_lt {m : ℕ} {τ : Fin (m + 1) → ℝ} (hmono : StrictMono τ) (k : Fin (m - 1)) :
    τ ⟨k.1 + 1, by omega⟩ < τ ⟨k.1 + 2, by omega⟩ :=
  hmono (Fin.lt_def.mpr (Nat.lt_succ_self (k.1 + 1)))

private lemma tau_le {m : ℕ} {R : ℝ} {τ : Fin (m + 1) → ℝ} (hτR : τ (Fin.last m) = R)
    (hmono : StrictMono τ) (k : Fin (m - 1)) : τ ⟨k.1 + 2, by omega⟩ ≤ R :=
  (hmono.monotone (Fin.le_last (⟨k.1 + 2, by omega⟩ : Fin (m + 1)))).trans_eq hτR

/-- Right-endpoint derivative of the left piece meeting at interior node `τ (k + 1)`
(`0 ≤ k < m - 1`). -/
def fluxGlueLeftDeriv {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) {τ : Fin (m + 1) → ℝ}
    (hmono : StrictMono τ) (φ₀ : RadialH10 n (τ ⟨1, by omega⟩))
    (φ : ∀ k : Fin (m - 1), AnnulusH10 (τ ⟨k.1 + 1, by omega⟩) (τ ⟨k.1 + 2, by omega⟩))
    (k : Fin (m - 1)) : ℝ :=
  if hk : k.1 = 0 then radialEigDerivRep n (τ ⟨1, by omega⟩) hn φ₀ (τ ⟨1, by omega⟩)
  else annulusEigDerivRep (hmono (Fin.lt_def.mpr (Nat.lt_succ_self (k.1 - 1 + 1))))
    (φ ⟨k.1 - 1, by omega⟩) (τ ⟨k.1 + 1, by omega⟩)

/-- Definitional formula for `fluxGlueLeftDeriv` at `k = 0`. -/
@[simp]
theorem fluxGlueLeftDeriv_zero {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) {τ : Fin (m + 1) → ℝ}
    (hmono : StrictMono τ) (φ₀ : RadialH10 n (τ ⟨1, by omega⟩))
    (φ : ∀ k : Fin (m - 1), AnnulusH10 (τ ⟨k.1 + 1, by omega⟩) (τ ⟨k.1 + 2, by omega⟩))
    (hk : 0 < m - 1) :
    fluxGlueLeftDeriv hn hm hmono φ₀ φ ⟨0, hk⟩ =
      radialEigDerivRep n (τ ⟨1, by omega⟩) hn φ₀ (τ ⟨1, by omega⟩) := by
  rw [fluxGlueLeftDeriv]; simp

/-- Definitional formula for `fluxGlueLeftDeriv` at `k = j + 1`. -/
@[simp]
theorem fluxGlueLeftDeriv_succ {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) {τ : Fin (m + 1) → ℝ}
    (hmono : StrictMono τ) (φ₀ : RadialH10 n (τ ⟨1, by omega⟩))
    (φ : ∀ k : Fin (m - 1), AnnulusH10 (τ ⟨k.1 + 1, by omega⟩) (τ ⟨k.1 + 2, by omega⟩))
    {j : ℕ} (hj : j + 1 < m - 1) :
    fluxGlueLeftDeriv hn hm hmono φ₀ φ ⟨j + 1, hj⟩ =
      annulusEigDerivRep (hmono (Fin.lt_def.mpr (Nat.lt_succ_self (j + 1))))
        (φ ⟨j, by omega⟩) (τ ⟨j + 2, by omega⟩) := by
  rw [fluxGlueLeftDeriv, dite_eq_right_of_eq_false (eq_false (Nat.succ_ne_zero j))]; rfl

/-- Left-endpoint derivative of the right piece meeting at interior node `τ (k + 1)`
(`0 ≤ k < m - 1`). -/
def fluxGlueRightDeriv {m : ℕ} {τ : Fin (m + 1) → ℝ} (hmono : StrictMono τ)
    (φ : ∀ k : Fin (m - 1), AnnulusH10 (τ ⟨k.1 + 1, by omega⟩) (τ ⟨k.1 + 2, by omega⟩))
    (k : Fin (m - 1)) : ℝ :=
  annulusEigDerivRep (hmono (Fin.lt_def.mpr (Nat.lt_succ_self (k.1 + 1)))) (φ k)
    (τ ⟨k.1 + 1, by omega⟩)

/-- Definitional formula for `fluxGlueRightDeriv`. -/
theorem fluxGlueRightDeriv_def {m : ℕ} {τ : Fin (m + 1) → ℝ} (hmono : StrictMono τ)
    (φ : ∀ k : Fin (m - 1), AnnulusH10 (τ ⟨k.1 + 1, by omega⟩) (τ ⟨k.1 + 2, by omega⟩))
    (k : Fin (m - 1)) :
    fluxGlueRightDeriv hmono φ k =
      annulusEigDerivRep (hmono (Fin.lt_def.mpr (Nat.lt_succ_self (k.1 + 1)))) (φ k)
        (τ ⟨k.1 + 1, by omega⟩) := by rw [fluxGlueRightDeriv]

private def fluxGlueWeightNat {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) {τ : Fin (m + 1) → ℝ}
    (hmono : StrictMono τ) (φ₀ : RadialH10 n (τ ⟨1, by omega⟩))
    (φ : ∀ k : Fin (m - 1), AnnulusH10 (τ ⟨k.1 + 1, by omega⟩) (τ ⟨k.1 + 2, by omega⟩)) :
    ℕ → ℝ
  | 0 => 1
  | k + 1 => if hk : k < m - 1 then fluxGlueWeightNat hn hm hmono φ₀ φ k *
      (-fluxGlueLeftDeriv hn hm hmono φ₀ φ ⟨k, hk⟩ / fluxGlueRightDeriv hmono φ ⟨k, hk⟩) else 0

/-- Positive recursive flux-matching weights `a : Fin m → ℝ` defined by `a 0 = 1` and
`a (k + 1) = a k * (-φ_k'(τ_{k+1}^-) / φ_{k+1}'(τ_{k+1}^+))`. -/
def fluxGlueWeight {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) {τ : Fin (m + 1) → ℝ}
    (hmono : StrictMono τ) (φ₀ : RadialH10 n (τ ⟨1, by omega⟩))
    (φ : ∀ k : Fin (m - 1), AnnulusH10 (τ ⟨k.1 + 1, by omega⟩) (τ ⟨k.1 + 2, by omega⟩))
    (k : Fin m) : ℝ := fluxGlueWeightNat hn hm hmono φ₀ φ k.1

/-- `fluxGlueWeight` at index `0` equals `1`. -/
@[simp]
theorem fluxGlueWeight_zero {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) {τ : Fin (m + 1) → ℝ}
    (hmono : StrictMono τ) (φ₀ : RadialH10 n (τ ⟨1, by omega⟩))
    (φ : ∀ k : Fin (m - 1), AnnulusH10 (τ ⟨k.1 + 1, by omega⟩) (τ ⟨k.1 + 2, by omega⟩)) :
    fluxGlueWeight hn hm hmono φ₀ φ ⟨0, hm⟩ = 1 := by rw [fluxGlueWeight, fluxGlueWeightNat]

/-- Recursive step formula for `fluxGlueWeight` at interior node `k : Fin (m - 1)`. -/
theorem fluxGlueWeight_succ {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) {τ : Fin (m + 1) → ℝ}
    (hmono : StrictMono τ) (φ₀ : RadialH10 n (τ ⟨1, by omega⟩))
    (φ : ∀ k : Fin (m - 1), AnnulusH10 (τ ⟨k.1 + 1, by omega⟩) (τ ⟨k.1 + 2, by omega⟩))
    (k : Fin (m - 1)) :
    fluxGlueWeight hn hm hmono φ₀ φ ⟨k.1 + 1, by omega⟩ =
      fluxGlueWeight hn hm hmono φ₀ φ ⟨k.1, by omega⟩ *
        (-fluxGlueLeftDeriv hn hm hmono φ₀ φ k / fluxGlueRightDeriv hmono φ k) := by
  rw [fluxGlueWeight, fluxGlueWeight, fluxGlueWeightNat]; simp only [k.isLt, ↓reduceDIte]

/-- Positivity of every `fluxGlueWeight` under alternating Hopf boundary derivative signs. -/
theorem fluxGlueWeight_pos {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) {τ : Fin (m + 1) → ℝ}
    (hmono : StrictMono τ) (φ₀ : RadialH10 n (τ ⟨1, by omega⟩))
    (φ : ∀ k : Fin (m - 1), AnnulusH10 (τ ⟨k.1 + 1, by omega⟩) (τ ⟨k.1 + 2, by omega⟩))
    (hd₀ : radialEigDerivRep n (τ ⟨1, by omega⟩) hn φ₀ (τ ⟨1, by omega⟩) < 0)
    (hd_left : ∀ k : Fin (m - 1), 0 < fluxGlueRightDeriv hmono φ k)
    (hd_right : ∀ k : Fin (m - 1),
      annulusEigDerivRep (hmono (Fin.lt_def.mpr (Nat.lt_succ_self (k.1 + 1))))
        (φ k) (τ ⟨k.1 + 2, by omega⟩) < 0) :
    ∀ k : Fin m, 0 < fluxGlueWeight hn hm hmono φ₀ φ k := by
  intro ⟨i, hi⟩
  induction i with
  | zero => exact (fluxGlueWeight_zero hn hm hmono φ₀ φ).symm ▸ zero_lt_one
  | succ j ih =>
    let j' : Fin (m - 1) := ⟨j, by omega⟩
    have hneg : fluxGlueLeftDeriv hn hm hmono φ₀ φ j' < 0 := by
      rcases j with _ | j0
      · exact (fluxGlueLeftDeriv_zero hn hm hmono φ₀ φ j'.isLt).symm ▸ hd₀
      · exact (fluxGlueLeftDeriv_succ hn hm hmono φ₀ φ j'.isLt).symm ▸ hd_right ⟨j0, by omega⟩
    rw [show (⟨j + 1, hi⟩ : Fin m) = ⟨j'.1 + 1, by omega⟩ from rfl, fluxGlueWeight_succ]
    exact mul_pos (ih (by omega)) (div_pos (neg_pos.mpr hneg) (hd_left j'))

/-- Piecewise alternating-sign flux-glued global element in `RadialH10 n R` formed from a
positive left-ball solution `φ₀` on `(0, τ 1)` and positive annulus solutions `φ k` on
`(τ (k+1), τ (k+2))`. -/
def fluxGluedEigenfun {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) {R : ℝ} {τ : Fin (m + 1) → ℝ}
    (hτ0 : τ 0 = 0) (hτR : τ (Fin.last m) = R) (hmono : StrictMono τ)
    (φ₀ : RadialH10 n (τ ⟨1, by omega⟩))
    (φ : ∀ k : Fin (m - 1), AnnulusH10 (τ ⟨k.1 + 1, by omega⟩) (τ ⟨k.1 + 2, by omega⟩)) :
    RadialH10 n R :=
  let a := fluxGlueWeight hn hm hmono φ₀ φ
  ballExtendL hn ((hmono.monotone (Fin.le_last (⟨1, by omega⟩ : Fin (m + 1)))).trans_eq hτR)
      (a ⟨0, hm⟩ • φ₀) +
    ∑ k : Fin (m - 1), ((-1 : ℝ) ^ (k.1 + 1) * a ⟨k.1 + 1, by omega⟩) •
      annulusExtendL hn
        (hτ0.symm.trans_lt (hmono (Fin.lt_def.mpr (Nat.zero_lt_succ k.1) :
          (0 : Fin (m + 1)) < ⟨k.1 + 1, by omega⟩)))
        (hmono (Fin.lt_def.mpr (Nat.lt_succ_self (k.1 + 1))))
        ((hmono.monotone (Fin.le_last (⟨k.1 + 2, by omega⟩ : Fin (m + 1)))).trans_eq hτR) (φ k)

/-- Definitional formula for `fluxGluedEigenfun`. -/
theorem fluxGluedEigenfun_def {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) {R : ℝ} {τ : Fin (m + 1) → ℝ}
    (hτ0 : τ 0 = 0) (hτR : τ (Fin.last m) = R) (hmono : StrictMono τ)
    (φ₀ : RadialH10 n (τ ⟨1, by omega⟩))
    (φ : ∀ k : Fin (m - 1), AnnulusH10 (τ ⟨k.1 + 1, by omega⟩) (τ ⟨k.1 + 2, by omega⟩)) :
    fluxGluedEigenfun hn hm hτ0 hτR hmono φ₀ φ =
      let a := fluxGlueWeight hn hm hmono φ₀ φ
      ballExtendL hn ((hmono.monotone (Fin.le_last (⟨1, by omega⟩ : Fin (m + 1)))).trans_eq hτR)
          (a ⟨0, hm⟩ • φ₀) +
        ∑ k : Fin (m - 1), ((-1 : ℝ) ^ (k.1 + 1) * a ⟨k.1 + 1, by omega⟩) • annulusExtendL hn
          (hτ0.symm.trans_lt (hmono (Fin.lt_def.mpr (Nat.zero_lt_succ k.1) :
            (0 : Fin (m + 1)) < ⟨k.1 + 1, by omega⟩)))
          (hmono (Fin.lt_def.mpr (Nat.lt_succ_self (k.1 + 1))))
          ((hmono.monotone (Fin.le_last (⟨k.1 + 2, by omega⟩ : Fin (m + 1)))).trans_eq hτR)
          (φ k) := by rw [fluxGluedEigenfun]

private lemma fluxGlue_ball_term {n : ℕ} {b R : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hn : 2 ≤ n) {hn1 : 1 ≤ n} (hb : 0 < b) (hbR : b ≤ R) {hR : 0 < R} (hp : p ≠ ∞)
    (hpn : (n : ℝ) / 2 < p.toReal) (q : Lp ℝ p (radialMeasure n R)) {lam : ℝ} {u : RadialH10 n b}
    (heig : IsWeakRadialEigenSol hn hb hp hpn (radialRestrictMeasure hbR q) lam u)
    (ψ : RadialH10 n R) (c R₀ : ℝ)
    (hR₀ : c * (radialWeight n b * radialEigDerivRep n b (by omega) u b *
      radialRep n R (by omega) ψ b) = R₀) :
    radialForm hn hR hp hpn q (ballExtendL hn1 hbR (c • u)) ψ -
      lam * ⟪radialValL n R (by omega) (ballExtendL hn1 hbR (c • u)),
        radialValL n R (by omega) ψ⟫_ℝ = R₀ := by
  simp only [map_smul, smul_apply, smul_eq_mul, real_inner_smul_left]
  rw [mul_left_comm lam c, ← mul_sub,
    radialForm_ballExtendL_sub_lam hn hb hbR hp hpn q heig ψ, hR₀]

private lemma fluxGlue_annulus_term {n : ℕ} {a b R : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hn : 2 ≤ n) {hn1 : 1 ≤ n} (ha : 0 < a) (hab : a < b) (hbR : b ≤ R) {hR : 0 < R}
    (hp : p ≠ ∞) (hpn : (n : ℝ) / 2 < p.toReal) (q : Lp ℝ p (radialMeasure n R)) {lam : ℝ}
    {u : AnnulusH10 a b}
    (heig : ∀ v : AnnulusH10 a b, annulusForm ha hab (radialRestrictLp ha.le hbR q) u v =
      lam * ⟪annulusValL n a b ha hab u, annulusValL n a b ha hab v⟫_ℝ)
    (ψ : RadialH10 n R) (c R_hi R_lo : ℝ)
    (hhi : R_hi = c * (radialWeight n b * annulusEigDerivRep hab u b *
      radialRep n R (by omega) ψ b))
    (hlo : c * (radialWeight n a * annulusEigDerivRep hab u a * radialRep n R (by omega) ψ a) =
      R_lo) :
    radialForm hn hR hp hpn q (c • annulusExtendL hn1 ha hab hbR u) ψ -
      lam * ⟪radialValL n R (by omega) (c • annulusExtendL hn1 ha hab hbR u),
        radialValL n R (by omega) ψ⟫_ℝ = R_hi - R_lo := by
  simp only [map_smul, smul_apply, smul_eq_mul, real_inner_smul_left]
  rw [mul_left_comm lam c, ← mul_sub,
    radialForm_annulusExtendL_sub_lam hn ha hab hbR hp hpn q heig ψ, mul_sub, ← hhi, hlo]

private lemma radialForm_sub_lam_add_sum {n : ℕ} {R : ℝ} {p : ℝ≥0∞} (hn : 2 ≤ n)
    (hR : 0 < R) (hp : p ≠ ∞) (hpn : (n : ℝ) / 2 < p.toReal) (q : Lp ℝ p (radialMeasure n R))
    (lam : ℝ) (u₀ ψ : RadialH10 n R) {ι : Type*} (s : Finset ι) (g : ι → RadialH10 n R) :
    radialForm hn hR hp hpn q (u₀ + ∑ k ∈ s, g k) ψ -
        lam * ⟪radialValL n R (by omega) (u₀ + ∑ k ∈ s, g k),
          radialValL n R (by omega) ψ⟫_ℝ =
      (radialForm hn hR hp hpn q u₀ ψ -
        lam * ⟪radialValL n R (by omega) u₀, radialValL n R (by omega) ψ⟫_ℝ) +
      ∑ k ∈ s, (radialForm hn hR hp hpn q (g k) ψ -
        lam * ⟪radialValL n R (by omega) (g k), radialValL n R (by omega) ψ⟫_ℝ) := by
  simp only [map_add, add_apply, map_sum, FunLike.coe_sum, Finset.sum_apply,
    inner_add_left, sum_inner, mul_add, Finset.mul_sum]
  rw [add_sub_add_comm, ← Finset.sum_sub_distrib]

private def fluxGlueBoundaryFlux {n m : ℕ} {R : ℝ} (hn1 : 1 ≤ n) (hm : 1 ≤ m)
    {τ : Fin (m + 1) → ℝ} (hmono : StrictMono τ) (φ₀ : RadialH10 n (τ ⟨1, by omega⟩))
    (φ : ∀ k : Fin (m - 1), AnnulusH10 (τ ⟨k.1 + 1, by omega⟩) (τ ⟨k.1 + 2, by omega⟩))
    (ψ : RadialH10 n R) : ℕ → ℝ
  | 0 => fluxGlueWeight hn1 hm hmono φ₀ φ ⟨0, hm⟩ * radialWeight n (τ ⟨1, by omega⟩) *
      radialEigDerivRep n (τ ⟨1, by omega⟩) hn1 φ₀ (τ ⟨1, by omega⟩) *
      radialRep n R hn1 ψ (τ ⟨1, by omega⟩)
  | j + 1 => if hj : j < m - 1 then
      ((-1 : ℝ) ^ (j + 1) * fluxGlueWeight hn1 hm hmono φ₀ φ ⟨j + 1, by omega⟩) *
        (radialWeight n (τ ⟨j + 2, by omega⟩) * annulusEigDerivRep (tau_lt hmono ⟨j, hj⟩)
          (φ ⟨j, hj⟩) (τ ⟨j + 2, by omega⟩) * radialRep n R hn1 ψ (τ ⟨j + 2, by omega⟩)) else 0

/-- **Piecewise flux gluing produces a global weak radial eigenfunction**: if `φ₀` solves the
left-ball eigenvalue equation at `lam` on `(0, τ 1)` and each `φ k` solves the annulus eigenvalue
equation at `lam` on `(τ (k+1), τ (k+2))` with nonzero left-endpoint derivative at `τ (k+1)`,
then `fluxGluedEigenfun` satisfies `IsWeakRadialEigenSol hn hR hp hpn q lam`. -/
theorem isWeakRadialEigenSol_fluxGluedEigenfun {n m : ℕ} {R : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hn : 2 ≤ n) (hm : 1 ≤ m) (hR : 0 < R) (hp : p ≠ ∞) (hpn : (n : ℝ) / 2 < p.toReal)
    (q : Lp ℝ p (radialMeasure n R)) {τ : Fin (m + 1) → ℝ} (hτ0 : τ 0 = 0)
    (hτR : τ (Fin.last m) = R) (hmono : StrictMono τ) {lam : ℝ}
    {φ₀ : RadialH10 n (τ ⟨1, by omega⟩)}
    {φ : ∀ k : Fin (m - 1), AnnulusH10 (τ ⟨k.1 + 1, by omega⟩) (τ ⟨k.1 + 2, by omega⟩)}
    (hφ₀ : IsWeakRadialEigenSol hn (R := τ ⟨1, by omega⟩)
      (hτ0.symm.trans_lt (hmono (Fin.lt_def.mpr Nat.zero_lt_one))) hp hpn
      (radialRestrictMeasure
        ((hmono.monotone (Fin.le_last (⟨1, by omega⟩ : Fin (m + 1)))).trans_eq hτR) q) lam φ₀)
    (hφ : ∀ (k : Fin (m - 1)) (v : AnnulusH10 (τ ⟨k.1 + 1, by omega⟩) (τ ⟨k.1 + 2, by omega⟩)),
      annulusForm (a := τ ⟨k.1 + 1, by omega⟩) (b := τ ⟨k.1 + 2, by omega⟩)
        (hτ0.symm.trans_lt (hmono (Fin.lt_def.mpr (Nat.zero_lt_succ k.1))))
        (hmono (Fin.lt_def.mpr (Nat.lt_succ_self (k.1 + 1))))
        (radialRestrictLp
          (hτ0.symm.trans_lt (hmono (Fin.lt_def.mpr (Nat.zero_lt_succ k.1) :
            (0 : Fin (m + 1)) < ⟨k.1 + 1, by omega⟩))).le
          ((hmono.monotone (Fin.le_last (⟨k.1 + 2, by omega⟩ : Fin (m + 1)))).trans_eq hτR) q)
        (φ k) v =
        lam * ⟪annulusValL n (τ ⟨k.1 + 1, by omega⟩) (τ ⟨k.1 + 2, by omega⟩)
            (hτ0.symm.trans_lt (hmono (Fin.lt_def.mpr (Nat.zero_lt_succ k.1))))
            (hmono (Fin.lt_def.mpr (Nat.lt_succ_self (k.1 + 1)))) (φ k),
          annulusValL n (τ ⟨k.1 + 1, by omega⟩) (τ ⟨k.1 + 2, by omega⟩)
            (hτ0.symm.trans_lt (hmono (Fin.lt_def.mpr (Nat.zero_lt_succ k.1))))
            (hmono (Fin.lt_def.mpr (Nat.lt_succ_self (k.1 + 1)))) v⟫_ℝ)
    (hd_ne : ∀ k : Fin (m - 1), fluxGlueRightDeriv hmono φ k ≠ 0) :
    IsWeakRadialEigenSol hn hR hp hpn q lam
      (fluxGluedEigenfun (by omega) hm hτ0 hτR hmono φ₀ φ) := by
  have hn1 : 1 ≤ n := by omega
  rw [isWeakRadialEigenSol_iff]; intro ψ; apply sub_eq_zero.mp
  let a := fluxGlueWeight hn1 hm hmono φ₀ φ
  let R_flux := fluxGlueBoundaryFlux hn1 hm hmono φ₀ φ ψ
  have hR_left : ∀ k : Fin (m - 1), R_flux k.1 =
      (-1 : ℝ) ^ k.1 * a ⟨k.1, by omega⟩ * radialWeight n (τ ⟨k.1 + 1, by omega⟩) *
        fluxGlueLeftDeriv hn1 hm hmono φ₀ φ k *
        radialRep n R hn1 ψ (τ ⟨k.1 + 1, by omega⟩) := fun ⟨i, hi⟩ ↦ by
    rcases i with _ | j
    · simp only [R_flux, fluxGlueBoundaryFlux, pow_zero, one_mul,
        fluxGlueLeftDeriv_zero hn1 hm hmono φ₀ φ hi, a]
    · rw [show R_flux (j + 1) = fluxGlueBoundaryFlux hn1 hm hmono φ₀ φ ψ (j + 1) from rfl,
        fluxGlueBoundaryFlux, dite_eq_left (by omega), fluxGlueLeftDeriv_succ hn1 hm hmono φ₀ φ hi]
      dsimp [a]; ring
  have hmatch : ∀ k : Fin (m - 1), ((-1 : ℝ) ^ (k.1 + 1) * a ⟨k.1 + 1, by omega⟩) *
      (radialWeight n (τ ⟨k.1 + 1, by omega⟩) * fluxGlueRightDeriv hmono φ k *
        radialRep n R hn1 ψ (τ ⟨k.1 + 1, by omega⟩)) = R_flux k.1 := fun k ↦ by
    have hcancel : a ⟨k.1 + 1, by omega⟩ * fluxGlueRightDeriv hmono φ k =
        -(a ⟨k.1, by omega⟩ * fluxGlueLeftDeriv hn1 hm hmono φ₀ φ k) := by
      dsimp [a]; rw [fluxGlueWeight_succ hn1 hm hmono φ₀ φ k]; field_simp [hd_ne k]
    rw [hR_left k, pow_succ]
    linear_combination ((-1 : ℝ) ^ k.1 * -1 * radialWeight n (τ ⟨k.1 + 1, by omega⟩) *
      radialRep n R hn1 ψ (τ ⟨k.1 + 1, by omega⟩)) * hcancel
  have htel : R_flux 0 + ∑ k : Fin (m - 1), (R_flux (k.1 + 1) - R_flux k.1) = R_flux (m - 1) := by
    rw [Fin.sum_univ_eq_sum_range (fun k ↦ R_flux (k + 1) - R_flux k) (m - 1),
      Finset.sum_range_sub R_flux (m - 1)]; ring
  have hlast : R_flux (m - 1) = 0 := by
    rcases Nat.eq_or_lt_of_le hm with rfl | hm2
    · have hψR : radialRep n R hn1 ψ (τ ⟨1, by omega⟩) = 0 := by
        rw [show (⟨1, by omega⟩ : Fin 2) = Fin.last 1 from rfl, hτR, radialRep_R]
      rw [show R_flux (1 - 1) = fluxGlueBoundaryFlux hn1 hm hmono φ₀ φ ψ 0 from rfl,
        fluxGlueBoundaryFlux, hψR, mul_zero]
    · obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero (show m - 1 ≠ 0 by omega)
      have hψR : radialRep n R hn1 ψ (τ ⟨j + 2, by omega⟩) = 0 := by
        rw [show (⟨j + 2, by omega⟩ : Fin (m + 1)) = Fin.last m from
          Fin.ext (by change j + 2 = m; omega), hτR, radialRep_R]
      rw [hj, show R_flux (j + 1) = fluxGlueBoundaryFlux hn1 hm hmono φ₀ φ ψ (j + 1) from rfl,
        fluxGlueBoundaryFlux, dite_eq_left (by omega), hψR, mul_zero, mul_zero]
  rw [fluxGluedEigenfun_def, radialForm_sub_lam_add_sum]
  calc _ = R_flux 0 + ∑ k : Fin (m - 1), (R_flux (k.1 + 1) - R_flux k.1) := by
        refine congrArg₂ (· + ·) ?_ (Finset.sum_congr rfl fun k _ ↦ ?_)
        · refine fluxGlue_ball_term hn (tau_one_pos hm hτ0 hmono) _ hp hpn q hφ₀ ψ _ (R_flux 0)
            (by rw [show R_flux 0 = fluxGlueBoundaryFlux hn1 hm hmono φ₀ φ ψ 0 from rfl,
              fluxGlueBoundaryFlux]; ring)
        · refine fluxGlue_annulus_term hn (tau_pos hτ0 hmono k) (tau_lt hmono k)
            (tau_le hτR hmono k) hp hpn q (hφ k) ψ _ _ _ ?_ ?_
          · rw [show R_flux (k.1 + 1) = fluxGlueBoundaryFlux hn1 hm hmono φ₀ φ ψ (k.1 + 1) from rfl,
              fluxGlueBoundaryFlux, dite_eq_left k.isLt]
          · rw [← fluxGlueRightDeriv_def hmono φ k]; exact hmatch k
    _ = R_flux (m - 1) := htel
    _ = 0 := hlast

private lemma radialRep_finset_sum {n : ℕ} {R : ℝ} {hn : 1 ≤ n} {ι : Type*} (s : Finset ι)
    (f : ι → RadialH10 n R) (r : ℝ) :
    radialRep n R hn (∑ i ∈ s, f i) r = ∑ i ∈ s, radialRep n R hn (f i) r :=
  map_sum (AddMonoidHom.mk ⟨fun u ↦ radialRep n R hn u r, radialRep_zero r⟩
    fun u v ↦ radialRep_add u v r) f s

private lemma radialRep_fluxGluedEigenfun_eq {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) {R : ℝ}
    {τ : Fin (m + 1) → ℝ} (hτ0 : τ 0 = 0) (hτR : τ (Fin.last m) = R) (hmono : StrictMono τ)
    (φ₀ : RadialH10 n (τ ⟨1, by omega⟩))
    (φ : ∀ k : Fin (m - 1), AnnulusH10 (τ ⟨k.1 + 1, by omega⟩) (τ ⟨k.1 + 2, by omega⟩))
    (r : ℝ) :
    radialRep n R hn (fluxGluedEigenfun hn hm hτ0 hτR hmono φ₀ φ) r =
      fluxGlueWeight hn hm hmono φ₀ φ ⟨0, hm⟩ * radialRep n (τ ⟨1, by omega⟩) hn φ₀ r +
        ∑ k : Fin (m - 1), ((-1 : ℝ) ^ (k.1 + 1) *
          fluxGlueWeight hn hm hmono φ₀ φ ⟨k.1 + 1, by omega⟩) *
          annulusRep (tau_lt hmono k) (φ k) r := by
  rw [fluxGluedEigenfun_def, radialRep_add, radialRep_finset_sum, map_smul, radialRep_smul,
    radialRep_ballExtendL_aux hn (tau_one_pos hm hτ0 hmono) _ φ₀ r]
  refine congrArg (_ + ·) (Finset.sum_congr rfl fun k _ ↦ ?_)
  rw [radialRep_smul, radialRep_annulusExtendL]

private lemma radialRep_fluxGluedEigenfun_eq_ball {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) {R : ℝ}
    {τ : Fin (m + 1) → ℝ} (hτ0 : τ 0 = 0) (hτR : τ (Fin.last m) = R) (hmono : StrictMono τ)
    (φ₀ : RadialH10 n (τ ⟨1, by omega⟩))
    (φ : ∀ k : Fin (m - 1), AnnulusH10 (τ ⟨k.1 + 1, by omega⟩) (τ ⟨k.1 + 2, by omega⟩))
    {r : ℝ} (hr : r ≤ τ ⟨1, by omega⟩) :
    radialRep n R hn (fluxGluedEigenfun hn hm hτ0 hτR hmono φ₀ φ) r =
      radialRep n (τ ⟨1, by omega⟩) hn φ₀ r := by
  rw [radialRep_fluxGluedEigenfun_eq, fluxGlueWeight_zero, one_mul, Finset.sum_eq_zero
    fun k _ ↦ by rw [annulusRep_eq_zero_of_le _ _ (hr.trans (hmono.monotone
      (Fin.le_def.mpr (by change 1 ≤ k.1 + 1; omega)))), mul_zero], add_zero]

/-- `fluxGluedEigenfun` is nonzero whenever `φ₀ ≠ 0`. -/
theorem fluxGluedEigenfun_ne_zero {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) {R : ℝ}
    {τ : Fin (m + 1) → ℝ} (hτ0 : τ 0 = 0) (hτR : τ (Fin.last m) = R) (hmono : StrictMono τ)
    {φ₀ : RadialH10 n (τ ⟨1, by omega⟩)}
    (φ : ∀ k : Fin (m - 1), AnnulusH10 (τ ⟨k.1 + 1, by omega⟩) (τ ⟨k.1 + 2, by omega⟩))
    (hφ₀_ne : φ₀ ≠ 0) :
    fluxGluedEigenfun hn hm hτ0 hτR hmono φ₀ φ ≠ 0 := by
  intro hz; apply hφ₀_ne; apply radialValL_injective hn; rw [map_zero]; apply Lp.ext
  have hrep0 : ∀ r ∈ Ioo 0 (τ ⟨1, by omega⟩),
      radialRep n (τ ⟨1, by omega⟩) hn φ₀ r = 0 := fun r hr ↦ by
    simpa [radialRep_fluxGluedEigenfun_eq_ball hn hm hτ0 hτR hmono φ₀ φ hr.2.le] using
      congrArg (fun u ↦ radialRep n R hn u r) hz
  filter_upwards [(radialRep_ae_eq_radialValL (hn := hn) φ₀).symm,
    ae_radialMeasure_iff.mpr (ae_of_all _ hrep0), Lp.coeFn_zero ℝ 2 _] with r hr1 hr2 hr3
  rw [hr1, hr2, hr3]; rfl

/-- **Strict alternating signs on every nodal subinterval**: on `(τ k, τ (k + 1))`,
`(-1)^k * radialRep (fluxGluedEigenfun ...) r > 0`. -/
theorem fluxGluedEigenfun_sign_on_Ioo {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) {R : ℝ}
    {τ : Fin (m + 1) → ℝ} (hτ0 : τ 0 = 0) (hτR : τ (Fin.last m) = R) (hmono : StrictMono τ)
    {φ₀ : RadialH10 n (τ ⟨1, by omega⟩)}
    {φ : ∀ k : Fin (m - 1), AnnulusH10 (τ ⟨k.1 + 1, by omega⟩) (τ ⟨k.1 + 2, by omega⟩)}
    (hφ₀_pos : ∀ r ∈ Ioo 0 (τ ⟨1, by omega⟩), 0 < radialRep n (τ ⟨1, by omega⟩) hn φ₀ r)
    (hφ_pos : ∀ k : Fin (m - 1),
      ∀ r ∈ Ioo (τ ⟨k.1 + 1, by omega⟩) (τ ⟨k.1 + 2, by omega⟩),
        0 < annulusRep (hmono (Fin.lt_def.mpr (Nat.lt_succ_self (k.1 + 1)))) (φ k) r)
    (hd₀ : radialEigDerivRep n (τ ⟨1, by omega⟩) hn φ₀ (τ ⟨1, by omega⟩) < 0)
    (hd_left : ∀ k : Fin (m - 1), 0 < fluxGlueRightDeriv hmono φ k)
    (hd_right : ∀ k : Fin (m - 1),
      annulusEigDerivRep (hmono (Fin.lt_def.mpr (Nat.lt_succ_self (k.1 + 1))))
        (φ k) (τ ⟨k.1 + 2, by omega⟩) < 0)
    (k : Fin m) {r : ℝ} (hr : r ∈ Ioo (τ k.castSucc) (τ k.succ)) :
    0 < (-1 : ℝ) ^ k.1 * radialRep n R hn (fluxGluedEigenfun hn hm hτ0 hτR hmono φ₀ φ) r := by
  have hw_pos := fluxGlueWeight_pos hn hm hmono φ₀ φ hd₀ hd_left hd_right
  rcases hk : k.1 with _ | j
  · rw [show k.castSucc = 0 from Fin.ext hk, show k.succ = ⟨1, by omega⟩ from
      Fin.ext (by simp [hk]), hτ0] at hr
    rw [radialRep_fluxGluedEigenfun_eq_ball hn hm hτ0 hτR hmono φ₀ φ hr.2.le, pow_zero, one_mul]
    exact hφ₀_pos r hr
  · let j' : Fin (m - 1) := ⟨j, by omega⟩
    rw [show k.castSucc = ⟨j'.1 + 1, by omega⟩ from Fin.ext (by simp [j', hk]),
      show k.succ = ⟨j'.1 + 2, by omega⟩ from Fin.ext (by simp [j', hk])] at hr
    have hsum_eq : ∑ i : Fin (m - 1), ((-1 : ℝ) ^ (i.1 + 1) *
        fluxGlueWeight hn hm hmono φ₀ φ ⟨i.1 + 1, by omega⟩) * annulusRep (tau_lt hmono i)
        (φ i) r = ((-1 : ℝ) ^ (j'.1 + 1) * fluxGlueWeight hn hm hmono φ₀ φ ⟨j'.1 + 1, by omega⟩) *
        annulusRep (tau_lt hmono j') (φ j') r :=
      Finset.sum_eq_single j' (fun i _ hij ↦ (lt_or_gt_of_ne (Fin.val_ne_of_ne hij)).elim
        (fun _ ↦ by rw [annulusRep_eq_zero_of_ge _ _ ((hmono.monotone (Fin.le_def.mpr
          (by change i.1 + 2 ≤ j'.1 + 1; omega))).trans hr.1.le), mul_zero])
        (fun _ ↦ by rw [annulusRep_eq_zero_of_le _ _ (hr.2.le.trans (hmono.monotone (Fin.le_def.mpr
          (by change j'.1 + 2 ≤ i.1 + 1; omega)))), mul_zero])) (by simp)
    have hpow : (-1 : ℝ) ^ (j + 1) * (-1 : ℝ) ^ (j'.1 + 1) = 1 := by
      dsimp [j']; rw [← pow_add, ← two_mul, pow_mul]; norm_num
    rw [radialRep_fluxGluedEigenfun_eq hn hm hτ0 hτR hmono φ₀ φ r,
      radialRep_eq_zero_of_ge φ₀ ((hmono.monotone (Fin.le_def.mpr
        (by change 1 ≤ j'.1 + 1; omega))).trans hr.1.le), mul_zero, zero_add, hsum_eq,
      ← mul_assoc, ← mul_assoc, hpow, one_mul]
    exact mul_pos (hw_pos ⟨j'.1 + 1, by omega⟩) (hφ_pos j' r hr)

/-- `radialRep` of `fluxGluedEigenfun` vanishes at every interior node `τ (k + 1)`. -/
theorem radialRep_fluxGluedEigenfun_eq_zero_at_node {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) {R : ℝ}
    {τ : Fin (m + 1) → ℝ} (hτ0 : τ 0 = 0) (hτR : τ (Fin.last m) = R) (hmono : StrictMono τ)
    (φ₀ : RadialH10 n (τ ⟨1, by omega⟩))
    (φ : ∀ k : Fin (m - 1), AnnulusH10 (τ ⟨k.1 + 1, by omega⟩) (τ ⟨k.1 + 2, by omega⟩))
    (k : Fin (m - 1)) :
    radialRep n R hn (fluxGluedEigenfun hn hm hτ0 hτR hmono φ₀ φ) (τ ⟨k.1 + 1, by omega⟩) = 0 := by
  rw [radialRep_fluxGluedEigenfun_eq hn hm hτ0 hτR hmono φ₀ φ,
    radialRep_eq_zero_of_ge φ₀ (hmono.monotone (Fin.le_def.mpr (by change 1 ≤ k.1 + 1; omega))),
    mul_zero, zero_add]
  exact Finset.sum_eq_zero fun i _ ↦ (lt_or_ge i.1 k.1).elim
    (fun _ ↦ by rw [annulusRep_eq_zero_of_ge _ _ (hmono.monotone (Fin.le_def.mpr
      (by change i.1 + 2 ≤ k.1 + 1; omega))), mul_zero])
    (fun _ ↦ by rw [annulusRep_eq_zero_of_le _ _ (hmono.monotone (Fin.le_def.mpr
      (by change k.1 + 1 ≤ i.1 + 1; omega))), mul_zero])

private lemma exists_fin_mem_Ico_of_strictMono {m : ℕ} {τ : Fin (m + 1) → ℝ}
    (hmono : StrictMono τ) {r : ℝ} (hr0 : τ 0 < r) (hrR : r < τ (Fin.last m)) :
    ∃ k : Fin m, τ k.castSucc ≤ r ∧ r < τ k.succ := by
  classical
  let S := Finset.univ.filter (fun i : Fin (m + 1) ↦ τ i ≤ r)
  have h0S : (0 : Fin (m + 1)) ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr0.le⟩
  let i := S.max' ⟨0, h0S⟩
  have hi_le : τ i ≤ r := (Finset.mem_filter.mp (S.max'_mem ⟨0, h0S⟩)).2
  refine ⟨⟨i.1, by simpa [Fin.lt_def] using hmono.lt_iff_lt.mp (hi_le.trans_lt hrR)⟩,
    by simpa [Fin.castSucc] using hi_le, not_le.mp fun hle ↦ ?_⟩
  have hle_max := S.le_max' _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩)
  simp only [Fin.le_def, Fin.val_succ] at hle_max; change i.1 + 1 ≤ i.1 at hle_max; omega

/-- **Exact interior zero set of `fluxGluedEigenfun`**: for `r ∈ (0, R)`,
`radialRep (fluxGluedEigenfun ...) r = 0` if and only if `r = τ (k + 1)` for some `k : Fin (m - 1)`.
-/
theorem radialRep_fluxGluedEigenfun_eq_zero_iff {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) {R : ℝ}
    {τ : Fin (m + 1) → ℝ} (hτ0 : τ 0 = 0) (hτR : τ (Fin.last m) = R) (hmono : StrictMono τ)
    {φ₀ : RadialH10 n (τ ⟨1, by omega⟩)}
    {φ : ∀ k : Fin (m - 1), AnnulusH10 (τ ⟨k.1 + 1, by omega⟩) (τ ⟨k.1 + 2, by omega⟩)}
    (hφ₀_pos : ∀ r ∈ Ioo 0 (τ ⟨1, by omega⟩), 0 < radialRep n (τ ⟨1, by omega⟩) hn φ₀ r)
    (hφ_pos : ∀ k : Fin (m - 1),
      ∀ r ∈ Ioo (τ ⟨k.1 + 1, by omega⟩) (τ ⟨k.1 + 2, by omega⟩),
        0 < annulusRep (hmono (Fin.lt_def.mpr (Nat.lt_succ_self (k.1 + 1)))) (φ k) r)
    (hd₀ : radialEigDerivRep n (τ ⟨1, by omega⟩) hn φ₀ (τ ⟨1, by omega⟩) < 0)
    (hd_left : ∀ k : Fin (m - 1), 0 < fluxGlueRightDeriv hmono φ k)
    (hd_right : ∀ k : Fin (m - 1),
      annulusEigDerivRep (hmono (Fin.lt_def.mpr (Nat.lt_succ_self (k.1 + 1))))
        (φ k) (τ ⟨k.1 + 2, by omega⟩) < 0)
    {r : ℝ} (hr : r ∈ Ioo 0 R) :
    radialRep n R hn (fluxGluedEigenfun hn hm hτ0 hτR hmono φ₀ φ) r = 0 ↔
      ∃ k : Fin (m - 1), r = τ ⟨k.1 + 1, by omega⟩ := by
  refine ⟨fun hz ↦ ?_, fun ⟨k, hk⟩ ↦ hk ▸
    radialRep_fluxGluedEigenfun_eq_zero_at_node hn hm hτ0 hτR hmono φ₀ φ k⟩
  obtain ⟨k, hle, hlt⟩ := exists_fin_mem_Ico_of_strictMono hmono (hτ0.symm ▸ hr.1) (hτR.symm ▸ hr.2)
  rcases hle.eq_or_lt with heq | hgt
  · have hk0 : k.1 ≠ 0 := fun h0 ↦ by
      rw [show k.castSucc = 0 from Fin.ext h0, hτ0] at heq; exact hr.1.ne heq
    refine ⟨⟨k.1 - 1, by omega⟩, ?_⟩; rw [← heq]; congr 1
    exact Fin.ext (by simp only [Fin.val_castSucc]; omega)
  · have hpos := fluxGluedEigenfun_sign_on_Ioo hn hm hτ0 hτR hmono hφ₀_pos hφ_pos hd₀ hd_left
      hd_right k ⟨hgt, hlt⟩
    rw [hz, mul_zero] at hpos; exact absurd hpos (lt_irrefl 0)

end Papers.arxiv_2609_16481

end
