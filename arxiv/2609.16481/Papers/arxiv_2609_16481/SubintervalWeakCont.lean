module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Zhibo Cheng, Yuchao He, Sunan Wang, Yonghui Xia, "Finite inverse nodal problems for singular
weighted Sturm--Liouville equations: variational selection and spectral matching",
arXiv:2609.16481 (v2), https://arxiv.org/abs/2609.16481. Original paper copyright (c) 2026
the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.LocallyConvex.WeakSpace
public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
public import Papers.arxiv_2609_16481.AnnulusSpaces
public import Papers.arxiv_2609_16481.RadialH10Deriv
public import Papers.arxiv_2609_16481.SubintervalGroundState
public import Papers.arxiv_2609_16481.SubintervalSpaces

import PaperLib.Analysis.Variational.DirectMethod
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Normed.Module.DoubleDual
import TauCeti.Analysis.Normed.Module.WeakSpace.Bounded
import TauCeti.Analysis.Normed.Module.WeakSpace.EberleinSmulian
import TauCeti.Analysis.Normed.Module.WeakSpace.SeqCompact
import TauCeti.Analysis.Sobolev.W1p.LevelSet
import TauCeti.Analysis.Sobolev.W1p.Truncation
import TauCeti.Analysis.Sobolev.WeakDeriv.Interval
import TauCeti.MeasureTheory.Function.Holder
import TauCeti.MeasureTheory.Function.Lp.Duality
import TauCeti.MeasureTheory.Function.Lp.ExtendByZero
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Ball Ground States and Weak Sequential Continuity (`arXiv:2609.16481`)

Principal eigenfunction positivity, simplicity, and right-endpoint Hopf sign on $(0, b)$ and weak
sequential continuity of principal eigenvalues on $(0, b)$ and $(a, b)$ under standard Lean axioms
for Zhibo Cheng, Yuchao He, Sunan Wang, and Yonghui Xia, *Finite inverse nodal problems for
singular weighted Sturm--Liouville equations: variational selection and spectral matching*
(`arXiv:2609.16481v2`, `radial_inverse_nodal260916.tex`).

## Main declarations

- **Ball ground states & Hopf sign**: `radialRep_ballExtendL`, `ballEigDerivRep`,
  `ball_eigfun_regularity`, `ballEigDerivRep_ne_zero_of_eq_zero`, `ball_eigenvalue_simple`,
  `ball_firstEig_strict_sign`, `ballGroundState`, `ballGroundState_pos`,
  `ballGroundState_deriv_right_neg`, `eq_radialFirstEig_of_eigfun_ne_zero`.
- **Weak sequential continuity of principal eigenvalues**: `tendsto_compact_of_weakSpace`,
  `weak_limit_form_le`, `tendsto_weak_potential_pair`, `radialSqLp`,
  `tendsto_radialFirstEig_of_weak`, `tendsto_annulusFirstEig_of_weak`,
  `tendsto_radialFirstEig_of_tendsto_weakSpace`, `tendsto_annulusFirstEig_of_tendsto_weakSpace`,
  `tendsto_radialFirstEig_restrict_of_weak`, `tendsto_annulusFirstEig_restrict_of_weak`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2609_16481

open Bornology Filter MeasureTheory Metric Set TopologicalSpace intervalIntegral
open scoped Distributions ENNReal Gradient InnerProductSpace NNReal Topology

attribute [local instance] TauCeti.W1p0.instNormedAddCommGroup TauCeti.W1p0.instInnerProductSpace

/-! ### 1. Ball Principal Eigenfunction Positivity and Hopf Right-Endpoint Sign (`0 < b ≤ R`) -/

/-- Extending `u ∈ RadialH10 n b` by zero to `(0, R)` agrees pointwise on `(0, R]` with
`radialRep n b hn u` (and vanishes on `(b, R]`). -/
theorem radialRep_ballExtendL {n : ℕ} {b R : ℝ} (hn : 1 ≤ n) (hb : 0 < b) (hbR : b ≤ R)
    (u : RadialH10 n b) (r : ℝ) :
    radialRep n R hn (ballExtendL hn hbR u) r = radialRep n b hn u r := by
  by_cases hr : r ∈ Ioc 0 R
  · have hae : radialRep n R hn (ballExtendL hn hbR u) =ᵐ[volume.restrict (Ioo 0 R)]
        fun s ↦ if s < b then radialRep n b hn u s else 0 := by
      rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioo]
      filter_upwards [ae_radialMeasure_iff.mp (radialRep_ae_eq_radialValL (ballExtendL hn hbR u)),
        ae_radialMeasure_iff.mp (radialValL_ballExtendL_ae hn hbR u),
        ae_radialMeasure_iff.mp (radialRep_ae_eq_radialValL (hn := hn) u)] with s h1 h2 h3 hs
      rw [h1 hs, h2 hs]
      by_cases hsb : s < b
      · rw [indicator_of_mem (mem_Iio.mpr hsb), ite_eq_left_iff.mpr (fun h ↦ absurd hsb h),
          h3 ⟨hs.1, hsb⟩]
      · rw [indicator_of_notMem (mt mem_Iio.mp hsb), ite_eq_right_iff.mpr fun h ↦ absurd h hsb]
    have hc1 := continuousOn_radialRep (hn := hn) (ballExtendL hn hbR u)
    rcases le_or_gt r b with hrb | hbr
    · have hae1 : radialRep n R hn (ballExtendL hn hbR u) =ᵐ[volume.restrict (Ioo 0 b)]
          radialRep n b hn u := by
        filter_upwards [ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_right hbR) hae,
          ae_restrict_mem measurableSet_Ioo] with s hs hsI; simpa [hsI.2] using hs
      exact ((Measure.eqOn_open_of_ae_eq hae1 isOpen_Ioo
        (hc1.mono (Ioo_subset_Ioc_self.trans (Ioc_subset_Ioc_right hbR)))
        ((continuousOn_radialRep (hn := hn) u).mono Ioo_subset_Ioc_self)).of_subset_closure
        (hc1.mono (Ioc_subset_Ioc_right hbR)) (continuousOn_radialRep (hn := hn) u)
        Ioo_subset_Ioc_self (Ioc_subset_Icc_self.trans (closure_Ioo hb.ne).ge)) ⟨hr.1, hrb⟩
    · have hae2 : radialRep n R hn (ballExtendL hn hbR u) =ᵐ[volume.restrict (Ioo b R)]
          fun _ ↦ (0 : ℝ) := by
        filter_upwards [ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_left hb.le) hae,
          ae_restrict_mem measurableSet_Ioo] with s hs hsI; simpa [not_lt.mpr hsI.1.le] using hs
      exact ((Measure.eqOn_open_of_ae_eq hae2 isOpen_Ioo
        (hc1.mono (Ioo_subset_Ioc_self.trans (Ioc_subset_Ioc_left hb.le)))
        continuousOn_const).of_subset_closure (hc1.mono (Ioc_subset_Ioc_left hb.le))
        continuousOn_const Ioo_subset_Ioc_self (Ioc_subset_Icc_self.trans
          (closure_Ioo (hbr.trans_le hr.2).ne).ge)) ⟨hbr, hr.2⟩ |>.trans
        (radialRep_of_notMem _ fun h ↦ hbr.not_ge h.2).symm
  · rw [radialRep_of_notMem _ hr, radialRep_of_notMem _ fun h ↦ hr ⟨h.1, h.2.trans hbR⟩]

/-- Classical 1D derivative `derivWithin (radialRep n b hn u) (Ioc 0 b)` on `(0, b]`. -/
def ballEigDerivRep {n : ℕ} {b : ℝ} (hn : 1 ≤ n) (u : RadialH10 n b) (r : ℝ) : ℝ :=
  derivWithin (radialRep n b hn u) (Ioc 0 b) r

/-- Definitional formula for `ballEigDerivRep`. -/
theorem ballEigDerivRep_def {n : ℕ} {b : ℝ} (hn : 1 ≤ n) (u : RadialH10 n b) (r : ℝ) :
    ballEigDerivRep hn u r = derivWithin (radialRep n b hn u) (Ioc 0 b) r := by
  rw [ballEigDerivRep]

private lemma integrableOn_radialWeight_mul {n : ℕ} {b a : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (ha : 0 ≤ a) (q : Lp ℝ p (radialMeasure n b)) :
    IntegrableOn (fun r ↦ radialWeight n r * q r) (Ioo a b) volume :=
  (show IntegrableOn (fun r ↦ radialWeight n r * q r) (Ioo 0 b) volume by
    simpa [radialWeight_def, smul_eq_mul] using
      (integrable_radialMeasureOn_iff (n := n) le_rfl).mp
        ((Lp.memLp q).integrable Fact.out)).mono_set (Ioo_subset_Ioo ha le_rfl)

private lemma ball_eigfun_weak_line_deriv {n : ℕ} {b a : ℝ} {p : ℝ≥0∞} (hn : 2 ≤ n) (hb : 0 < b)
    (hp : p ≠ ∞) (hpn : (n : ℝ) / 2 < p.toReal) (q : Lp ℝ p (radialMeasure n b)) {lam : ℝ}
    {u : RadialH10 n b}
    (heig : ∀ v : RadialH10 n b, radialForm hn hb hp hpn q u v =
      lam * ⟪radialValL n b (by omega) u, radialValL n b (by omega) v⟫_ℝ)
    (ha : 0 < a) :
    TauCeti.HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩
      (fun r ↦ radialWeight n r * radialDerivL n b (by omega) u r)
      (fun r ↦ radialWeight n r * (q r - lam) * radialRep n b (by omega) u r) 1 := by
  have hn1 : 1 ≤ n := by omega
  let _ : Fact (1 ≤ p) := fact_one_le_of_nat_div_two_lt hn hp hpn
  have hu_cont : ContinuousOn (radialRep n b hn1 u) (Icc a b) :=
    (continuousOn_radialRep (hn := hn1) u).mono fun _ hr ↦ ⟨ha.trans_le hr.1, hr.2⟩
  have hw_cont : ContinuousOn (radialWeight n) (Icc a b) := by
    rw [show radialWeight n = fun r ↦ r ^ (n - 1) from funext (radialWeight_def n)]
    exact continuousOn_pow (n - 1)
  have hq_Icc : IntegrableOn (fun r ↦ radialWeight n r * q r) (Icc a b) volume := by
    rw [IntegrableOn, Measure.restrict_congr_set Ioo_ae_eq_Icc.symm]
    exact integrableOn_radialWeight_mul ha.le q
  have hqlam_Icc : IntegrableOn (fun r ↦ radialWeight n r * (q r - lam)) (Icc a b) volume :=
    (hq_Icc.sub
      (hw_cont.mul (continuousOn_const : ContinuousOn (fun _ ↦ lam) _)).integrableOn_Icc)
      |>.congr_fun (fun _ _ ↦ by dsimp only [Pi.sub_apply, Pi.mul_apply]; ring) measurableSet_Icc
  rw [TauCeti.hasWeakLineDerivOn_iff_testFunction]
  have hgrad_int : IntegrableOn (fun r ↦ radialWeight n r * radialDerivL n b hn1 u r)
      (Ioo a b) volume :=
    (show IntegrableOn (fun r ↦ radialWeight n r * radialDerivL n b hn1 u r)
        (Ioo 0 b) volume by
      simpa [radialWeight_def, smul_eq_mul] using
        (integrable_radialMeasureOn_iff (n := n) le_rfl).mp
          ((Lp.memLp (radialDerivL n b hn1 u)).integrable one_le_two)).mono_set
      (Ioo_subset_Ioo ha.le le_rfl)
  refine ⟨inferInstance, hgrad_int.locallyIntegrableOn,
    ((hqlam_Icc.mul_continuousOn hu_cont isCompact_Icc).mono_set
      Ioo_subset_Icc_self).locallyIntegrableOn, fun φ ↦ ?_⟩
  let φb : 𝓓((⟨Ioo 0 b, isOpen_Ioo⟩ : Opens ℝ), ℝ) :=
    ⟨φ, φ.contDiff, φ.hasCompactSupport, φ.tsupport_subset.trans (Ioo_subset_Ioo ha.le le_rfl)⟩
  let v : RadialH10 n b := radialTestFunc n b hn1 φb
  have hv_val := radialValL_radialTestFunc_ae hn1 φb
  have hline : ∀ r, lineDeriv ℝ (φ : ℝ → ℝ) r 1 = deriv (φ : ℝ → ℝ) r := fun r ↦ by
    rw [(φ.contDiff.differentiable (by simp) r).lineDeriv_eq_fderiv,
      (φ.contDiff.differentiable (by simp) r).hasDerivAt.hasFDerivAt.fderiv]; simp
  have hL : (∫ r, lineDeriv ℝ (φ : ℝ → ℝ) r 1 •
      (radialWeight n r * radialDerivL n b hn1 u r)) = radialDirichletForm n b u v := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero fun r hr ↦ by
        rw [hline r, Function.notMem_support.mp fun h ↦
          hr (Ioo_subset_Ioo ha.le le_rfl (φ.tsupport_subset (support_deriv_subset h))), zero_smul],
      radialDirichletForm_eq_integral_radialDerivL hn1 u v, integral_radialMeasure]
    refine setIntegral_congr_ae measurableSet_Ioo ?_
    filter_upwards [ae_radialMeasure_iff.mp (radialDerivL_radialTestFunc_ae hn1 φb)]
      with r hvd hrI
    rw [hline r, hvd hrI, show (φb : ℝ → ℝ) = φ from rfl, smul_eq_mul, smul_eq_mul,
      radialWeight_def]; ring
  have hrad : ∀ f : ℝ → ℝ, (∫ r, φ r * (f r * radialRep n b hn1 u r) ∂(radialMeasure n b)) =
      ∫ r in Ioo a b, φ r * (radialWeight n r * f r * radialRep n b hn1 u r) := fun f ↦ by
    have hz : ∀ r ∉ Ioo a b, r ^ (n - 1) • (φ r * (f r * radialRep n b hn1 u r)) = 0 :=
      fun r hr ↦ by
        rw [image_eq_zero_of_notMem_tsupport fun h ↦ hr (φ.tsupport_subset h), zero_mul, smul_zero]
    rw [integral_radialMeasure, setIntegral_eq_integral_of_forall_compl_eq_zero fun r hr ↦
        hz r fun h ↦ hr (Ioo_subset_Ioo ha.le le_rfl h),
      ← setIntegral_eq_integral_of_forall_compl_eq_zero hz]
    exact setIntegral_congr_fun measurableSet_Ioo fun r _ ↦ by
      rw [smul_eq_mul, radialWeight_def]; ring
  have hR : (∫ r, (φ : ℝ → ℝ) r • (radialWeight n r * (q r - lam) * radialRep n b hn1 u r)) =
      (∫ r, q r * (radialValL n b hn1 u r * radialValL n b hn1 v r) ∂(radialMeasure n b)) -
      lam * ⟪radialValL n b hn1 u, radialValL n b hn1 v⟫_ℝ := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero fun r hr ↦ by
        rw [image_eq_zero_of_notMem_tsupport fun h ↦ hr (φ.tsupport_subset h), zero_smul],
      L2.inner_def]
    have hpot : (∫ r, q r * (radialValL n b hn1 u r * radialValL n b hn1 v r)
        ∂(radialMeasure n b)) =
        ∫ r in Ioo a b, φ r * (radialWeight n r * q r * radialRep n b hn1 u r) :=
      (MeasureTheory.integral_congr_ae (by
        filter_upwards [(radialRep_ae_eq_radialValL (hn := hn1) u).symm, hv_val] with r hu' hv'
        rw [hu', hv', show (φb : ℝ → ℝ) = φ from rfl]; ring)).trans (hrad (q : ℝ → ℝ))
    have hmass : lam * (∫ r, ⟪radialValL n b hn1 u r, radialValL n b hn1 v r⟫_ℝ
        ∂(radialMeasure n b)) =
        ∫ r in Ioo a b, φ r * (radialWeight n r * lam * radialRep n b hn1 u r) := by
      rw [← MeasureTheory.integral_const_mul]
      exact (MeasureTheory.integral_congr_ae (by
        filter_upwards [(radialRep_ae_eq_radialValL (hn := hn1) u).symm, hv_val] with r hu' hv'
        rw [RCLike.inner_apply, conj_trivial, hu', hv', show (φb : ℝ → ℝ) = φ from rfl]
        ring)).trans (hrad (fun _ ↦ lam))
    have hi1 : IntegrableOn (fun r ↦ (φ : ℝ → ℝ) r * (radialWeight n r * q r *
        radialRep n b hn1 u r)) (Ioo a b) :=
      ((hq_Icc.mul_continuousOn (φ.continuous.continuousOn.mul hu_cont) isCompact_Icc).congr_fun
        (fun _ _ ↦ by dsimp only [Pi.mul_apply]; ring) measurableSet_Icc).mono_set
          Ioo_subset_Icc_self
    have hi2 : IntegrableOn (fun r ↦ (φ : ℝ → ℝ) r * (radialWeight n r * lam *
        radialRep n b hn1 u r)) (Ioo a b) :=
      (φ.continuous.continuousOn.mul ((hw_cont.mul continuousOn_const).mul
        hu_cont)).integrableOn_Icc.mono_set Ioo_subset_Icc_self
    rw [hpot, hmass, ← integral_sub hi1 hi2]
    exact setIntegral_congr_fun measurableSet_Ioo fun _ _ ↦ by
      dsimp only [Pi.sub_apply, smul_eq_mul]; ring
  have heq := heig v; rw [radialForm_apply] at heq; rw [hL, hR]; linarith

/-- Weak-to-classical ODE regularity on `[a, b]` (`0 < a < b`) for any eigenfunction
`u ∈ RadialH10 n b` of `radialForm hn hb hp hpn q`. -/
theorem ball_eigfun_regularity {n : ℕ} {b a : ℝ} {p : ℝ≥0∞} (hn : 2 ≤ n) (hb : 0 < b)
    (hp : p ≠ ∞) (hpn : (n : ℝ) / 2 < p.toReal) (q : Lp ℝ p (radialMeasure n b)) {lam : ℝ}
    {u : RadialH10 n b}
    (heig : ∀ v : RadialH10 n b, radialForm hn hb hp hpn q u v =
      lam * ⟪radialValL n b (by omega) u, radialValL n b (by omega) v⟫_ℝ)
    (ha : 0 < a) (hab : a < b) :
    ContinuousOn (ballEigDerivRep (by omega) u) (Icc a b) ∧
    ((radialDerivL n b (by omega) u : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)]
      ballEigDerivRep (by omega) u) ∧
    (∀ r ∈ Icc a b, HasDerivWithinAt (radialRep n b (by omega) u)
      (ballEigDerivRep (by omega) u r) (Icc a b) r) ∧
    AbsolutelyContinuousOnInterval
      (fun r ↦ radialWeight n r * ballEigDerivRep (by omega) u r) a b ∧
    (∀ᵐ r, r ∈ uIoc a b → HasDerivAt (fun s ↦ radialWeight n s * ballEigDerivRep (by omega) u s)
      (radialWeight n r * (q r - lam) * radialRep n b (by omega) u r) r) ∧
    (∀ s ∈ Icc a b, ∀ t ∈ Icc a b,
      radialWeight n t * ballEigDerivRep (by omega) u t -
        radialWeight n s * ballEigDerivRep (by omega) u s =
        ∫ τ in s..t, radialWeight n τ * (q τ - lam) * radialRep n b (by omega) u τ) := by
  let _ : Fact (1 ≤ p) := fact_one_le_of_nat_div_two_lt hn hp hpn
  have ha2 : 0 < a / 2 := half_pos ha; have ha2b : a / 2 < b := by linarith
  have hsub : Icc a b ⊆ Icc (a / 2) b := Icc_subset_Icc_left (by linarith)
  obtain ⟨hd_cont, hd_ae, hd_deriv, hd_ac, hd_ae_deriv, hd_ftc⟩ := weak_sl_regularity_Icc ha2 ha2b
    ((continuousOn_radialRep (hn := by omega) u).mono fun _ hr ↦ ⟨ha2.trans_le hr.1, hr.2⟩)
    (fun s hs t ht ↦ by
      rcases le_total s t with hst | hts
      · exact integral_radialDerivL_eq_radialRep_sub (ha2.trans_le hs.1) hst ht.2 u
      · rw [intervalIntegral.integral_symm t s,
          integral_radialDerivL_eq_radialRep_sub (ha2.trans_le ht.1) hts hs.2 u]; ring)
    (integrableOn_radialWeight_mul ha2.le q)
    (ball_eigfun_weak_line_deriv hn hb hp hpn q heig ha2)
  have hd_eq : EqOn (derivWithin (radialRep n b (by omega) u) (Icc (a / 2) b))
      (ballEigDerivRep (by omega) u) (Icc a b) := fun r hr ↦ by
    rw [ballEigDerivRep_def]
    exact derivWithin_congr_set (eventuallyEqSet_iff.mpr
      (Filter.eventually_of_mem (Ioi_mem_nhds (by linarith [hr.1])) fun s hs ↦
        ⟨fun h ↦ ⟨ha2.trans hs, h.2⟩, fun h ↦ ⟨le_of_lt hs, h.2⟩⟩))
  have hne_b : ∀ᵐ r : ℝ ∂volume, r ≠ b := by rw [ae_iff]; simp [measure_singleton b]
  refine ⟨(hd_cont.mono hsub).congr fun _ hr ↦ (hd_eq hr).symm,
    Filter.EventuallyEq.trans
      (ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo (half_le_self ha.le) le_rfl) hd_ae)
      ((ae_restrict_iff' measurableSet_Ioo).mpr (ae_of_all _ fun _ hr ↦
        hd_eq (Ioo_subset_Icc_self hr))),
    fun r hr ↦ hd_eq hr ▸ (hd_deriv r (hsub hr)).mono hsub,
    (hd_ac.mono (by rw [uIcc_of_le hab.le, uIcc_of_le ha2b.le]; exact hsub)).congr
      (by rw [uIcc_of_le hab.le]; exact fun _ hr ↦ congrArg _ (hd_eq hr)), ?_,
    fun s hs t ht ↦ by rw [← hd_eq ht, ← hd_eq hs]; exact hd_ftc s (hsub hs) t (hsub ht)⟩
  filter_upwards [hd_ae_deriv, hne_b] with r hr hrb hmem
  have hmem' : r ∈ Ioc a b := uIoc_of_le hab.le ▸ hmem
  exact (hr (uIoc_of_le ha2b.le ▸ ⟨by linarith [hmem'.1], hmem'.2⟩)).congr_of_eventuallyEq
    (Filter.eventually_of_mem (Ioo_mem_nhds hmem'.1 (lt_of_le_of_ne hmem'.2 hrb)) fun _ hs ↦
      congrArg _ (hd_eq (Ioo_subset_Icc_self hs)).symm)

private lemma eq_zero_of_radialRep_eq_zero {n : ℕ} {b : ℝ} (hn : 1 ≤ n) {u : RadialH10 n b}
    (h0 : ∀ r ∈ Ioo 0 b, radialRep n b hn u r = 0) : u = 0 :=
  radialValL_injective hn <| (map_zero (radialValL n b hn)).symm ▸ Lp.ext
    (Filter.EventuallyEq.trans (radialRep_ae_eq_radialValL (hn := hn) u).symm
      (Filter.EventuallyEq.trans (ae_radialMeasure_iff.mpr (ae_of_all volume h0))
        (Lp.coeFn_zero ℝ 2 (radialMeasure n b)).symm))

/-- Every zero in `(0, b]` of a nonzero eigenfunction `u ∈ RadialH10 n b` is simple. -/
theorem ballEigDerivRep_ne_zero_of_eq_zero {n : ℕ} {b : ℝ} {p : ℝ≥0∞} (hn : 2 ≤ n) (hb : 0 < b)
    (hp : p ≠ ∞) (hpn : (n : ℝ) / 2 < p.toReal) (q : Lp ℝ p (radialMeasure n b)) {lam : ℝ}
    {u : RadialH10 n b} (hu_ne : u ≠ 0)
    (heig : ∀ v : RadialH10 n b, radialForm hn hb hp hpn q u v =
      lam * ⟪radialValL n b (by omega) u, radialValL n b (by omega) v⟫_ℝ)
    {r₀ : ℝ} (hr₀ : r₀ ∈ Ioc 0 b) (hu0 : radialRep n b (by omega) u r₀ = 0) :
    ballEigDerivRep (by omega) u r₀ ≠ 0 := by
  let _ : Fact (1 ≤ p) := fact_one_le_of_nat_div_two_lt hn hp hpn
  intro hd0; apply hu_ne; apply eq_zero_of_radialRep_eq_zero (by omega); intro r hr
  let a : ℝ := min (r / 2) (r₀ / 2)
  have ha : 0 < a := lt_min (half_pos hr.1) (half_pos hr₀.1)
  have hab : a < b := (min_le_left _ _).trans_lt (by linarith [hr.2])
  obtain ⟨hd_cont, _, hd_deriv, _, _, hd_ftc⟩ := ball_eigfun_regularity hn hb hp hpn q heig ha hab
  have hu_cont : ContinuousOn (radialRep n b (by omega) u) (Icc a b) :=
    (continuousOn_radialRep (hn := by omega) u).mono fun _ hs ↦ ⟨ha.trans_le hs.1, hs.2⟩
  have hu_ftc : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b,
      radialRep n b (by omega) u t - radialRep n b (by omega) u s =
        ∫ τ in s..t, ballEigDerivRep (by omega) u τ := fun s hs t ht ↦ by
    wlog hst : s ≤ t generalizing s t
    · rw [intervalIntegral.integral_symm t s, ← this t ht s hs (le_of_not_ge hst)]; ring
    exact (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hst
      (hu_cont.mono (Icc_subset_Icc hs.1 ht.2))
      (fun τ hτ ↦ (hd_deriv τ ⟨hs.1.trans hτ.1.le, hτ.2.le.trans ht.2⟩).hasDerivAt
        (Icc_mem_nhds (lt_of_le_of_lt hs.1 hτ.1) (lt_of_lt_of_le hτ.2 ht.2)))
      ((hd_cont.mono (Icc_subset_Icc hs.1 ht.2)).intervalIntegrable_of_Icc hst)).symm
  exact (sl_eq_zero_on_Icc ha hu_cont hd_cont (integrableOn_radialWeight_mul ha.le q)
    hu_ftc hd_ftc ⟨(min_le_right _ _).trans (by linarith [hr₀.1]), hr₀.2⟩ hu0 hd0 r
    ⟨(min_le_left _ _).trans (by linarith [hr.1]), hr.2.le⟩).1

/-- **Simplicity of Dirichlet eigenvalues on `(0, b)`**: any two eigenfunctions in `RadialH10 n b`
with the same eigenvalue are proportional (matched by their right-endpoint derivatives at `b`). -/
theorem ball_eigenvalue_simple {n : ℕ} {b : ℝ} {p : ℝ≥0∞} (hn : 2 ≤ n) (hb : 0 < b)
    (hp : p ≠ ∞) (hpn : (n : ℝ) / 2 < p.toReal) (q : Lp ℝ p (radialMeasure n b)) {lam : ℝ}
    {u₁ u₂ : RadialH10 n b} (hu₁ : u₁ ≠ 0)
    (heig₁ : ∀ v : RadialH10 n b, radialForm hn hb hp hpn q u₁ v =
      lam * ⟪radialValL n b (by omega) u₁, radialValL n b (by omega) v⟫_ℝ)
    (heig₂ : ∀ v : RadialH10 n b, radialForm hn hb hp hpn q u₂ v =
      lam * ⟪radialValL n b (by omega) u₂, radialValL n b (by omega) v⟫_ℝ) :
    ∃ c : ℝ, u₂ = c • u₁ := by
  have hd₁_ne : ballEigDerivRep (by omega) u₁ b ≠ 0 :=
    ballEigDerivRep_ne_zero_of_eq_zero hn hb hp hpn q hu₁ heig₁ ⟨hb, le_rfl⟩ (radialRep_R u₁)
  let c : ℝ := ballEigDerivRep (by omega) u₂ b / ballEigDerivRep (by omega) u₁ b
  refine ⟨c, ?_⟩
  by_contra hne
  have ha : 0 < b / 2 := half_pos hb; have hab : b / 2 < b := half_lt_self hb
  obtain ⟨_, _, hd₁_der, _, _, _⟩ := ball_eigfun_regularity hn hb hp hpn q heig₁ ha hab
  obtain ⟨_, _, hd₂_der, _, _, _⟩ := ball_eigfun_regularity hn hb hp hpn q heig₂ ha hab
  have h1 : HasDerivWithinAt (radialRep n b (by omega) (u₂ - c • u₁))
      (ballEigDerivRep (by omega) u₂ b - c * ballEigDerivRep (by omega) u₁ b) (Icc (b / 2) b) b :=
    ((hd₂_der b (right_mem_Icc.mpr hab.le)).sub
      ((hd₁_der b (right_mem_Icc.mpr hab.le)).const_mul c)).congr
      (fun _ _ ↦ by rw [radialRep_sub, radialRep_smul]; rfl)
      (by rw [radialRep_sub, radialRep_smul]; rfl)
  have hcongr : derivWithin (radialRep n b (by omega) (u₂ - c • u₁)) (Icc (b / 2) b) b =
      ballEigDerivRep (by omega) (u₂ - c • u₁) b := by
    rw [ballEigDerivRep_def]
    exact derivWithin_congr_set (eventuallyEqSet_iff.mpr
      (Filter.eventually_of_mem (Ioi_mem_nhds hab) fun _ hs ↦
        ⟨fun h ↦ ⟨ha.trans hs, h.2⟩, fun h ↦ ⟨le_of_lt hs, h.2⟩⟩))
  have hw_der_b : ballEigDerivRep (by omega) (u₂ - c • u₁) b = 0 := by
    rw [← hcongr, h1.derivWithin (uniqueDiffOn_Icc hab b (right_mem_Icc.mpr hab.le))]
    dsimp [c]; field_simp [hd₁_ne]; ring
  exact ballEigDerivRep_ne_zero_of_eq_zero hn hb hp hpn q (sub_ne_zero.mpr hne) (fun v ↦ by
    simp only [map_sub, map_smul, sub_apply, smul_apply, smul_eq_mul, inner_sub_left,
      real_inner_smul_left, heig₁ v, heig₂ v]; ring) ⟨hb, le_rfl⟩ (radialRep_R _) hw_der_b

private lemma exists_ballAbs {n : ℕ} {b : ℝ} (hn : 1 ≤ n) (u : RadialH10 n b) :
    ∃ uAbs : RadialH10 n b,
      ((radialValL n b hn uAbs : ℝ → ℝ) =ᵐ[radialMeasure n b] fun r ↦ |radialValL n b hn u r|) ∧
      radialDirichletForm n b uAbs uAbs = radialDirichletForm n b u u := by
  let hp2 : (2 : ℝ≥0∞) ≠ ∞ := ENNReal.ofNat_ne_top
  let uw : TauCeti.W1p (volume : Measure (EuclideanSpace ℝ (Fin n))) (radialBall n b) 2 :=
    (u : TauCeti.W1p0 volume (radialBall n b) 2)
  let v0 : TauCeti.W1p0 (volume : Measure (EuclideanSpace ℝ (Fin n))) (radialBall n b) 2 :=
    ⟨TauCeti.W1p.posPart hp2 uw, TauCeti.W1p.posPart_mem_w1p0Submodule hp2 u.1.2⟩ +
    ⟨TauCeti.W1p.posPart hp2 (-uw), TauCeti.W1p.posPart_mem_w1p0Submodule hp2 (-u.1).2⟩
  have hv_ae : (TauCeti.W1p.value (v0 : TauCeti.W1p volume (radialBall n b) 2) :
      EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[
        volume.restrict (radialBall n b : Set (EuclideanSpace ℝ (Fin n)))]
      fun x ↦ |radialValL n b hn u ‖x‖| := by
    change TauCeti.W1p.value (TauCeti.W1p.posPart hp2 uw + TauCeti.W1p.posPart hp2 (-uw)) =ᵐ[_] _
    filter_upwards [TauCeti.W1p.value_add_ae (TauCeti.W1p.posPart hp2 uw)
        (TauCeti.W1p.posPart hp2 (-uw)),
      TauCeti.W1p.value_posPart hp2 uw ▸ Lp.coeFn_posPart (TauCeti.W1p.value uw),
      TauCeti.W1p.value_posPart hp2 (-uw) ▸ Lp.coeFn_posPart (TauCeti.W1p.value (-uw)),
      TauCeti.W1p.value_neg_ae uw, radialValL_ae (hn := hn) u] with x hadd hp1 hp2' hneg hrad
    rw [hadd, Pi.add_apply, hp1, hp2', hneg, Pi.neg_apply, hrad]
    rcases le_total 0 (radialValL n b hn u ‖x‖) with h0 | h0
    · rw [max_eq_left h0, max_eq_right (by linarith), add_zero, abs_of_nonneg h0]
    · rw [max_eq_right h0, max_eq_left (by linarith), zero_add, abs_of_nonpos h0]
  let uAbs : RadialH10 n b := ⟨v0, by
    rw [ClosedSubmodule.mem_toSubmodule_iff, radialH10Submodule_def, ClosedSubmodule.mem_comap,
      TauCeti.W1p0.valueL_apply, mem_radialLpSubspace_iff_exists_radial_ae hn]
    exact ⟨fun r ↦ |radialValL n b hn u r|, hv_ae⟩⟩
  refine ⟨uAbs, (ae_comp_norm_ball_iff hn b _).mp
      ((radialValL_ae (hn := hn) uAbs).symm.trans hv_ae), ?_⟩
  rw [radialDirichletForm_def, radialDirichletForm_def, L2.inner_def, L2.inner_def]
  refine congrArg ((sphereArea n)⁻¹ * ·) (MeasureTheory.integral_congr_ae ?_)
  have hgrad_eq : (uAbs : TauCeti.W1p volume (radialBall n b) 2) =
      TauCeti.W1p.posPart hp2 uw + TauCeti.W1p.posPart hp2 (-uw) := rfl
  filter_upwards [gradient_posPart_add_neg_sq_ae uw] with x hx
  simpa only [real_inner_self_eq_norm_sq, radialGradL_apply, hgrad_eq] using hx

/-- Any nonzero principal eigenfunction on `(0, b)` has strict constant sign on `Ioo 0 b`. -/
theorem ball_firstEig_strict_sign {n : ℕ} {b : ℝ} {p : ℝ≥0∞} (hn : 2 ≤ n) (hb : 0 < b)
    (hp : p ≠ ∞) (hpn : (n : ℝ) / 2 < p.toReal) (q : Lp ℝ p (radialMeasure n b))
    {u : RadialH10 n b} (hu_ne : u ≠ 0)
    (heig : ∀ v : RadialH10 n b, radialForm hn hb hp hpn q u v =
      radialFirstEig hn hb hp hpn q *
        ⟪radialValL n b (by omega) u, radialValL n b (by omega) v⟫_ℝ) :
    (∀ r ∈ Ioo 0 b, 0 < radialRep n b (by omega) u r) ∨
      (∀ r ∈ Ioo 0 b, radialRep n b (by omega) u r < 0) := by
  obtain ⟨uAbs, hval_abs, hdir_eq⟩ := exists_ballAbs (by omega) u
  have hnorm_sq : ‖radialValL n b (by omega) uAbs‖ ^ 2 = ‖radialValL n b (by omega) u‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, L2.inner_def, L2.inner_def]
    exact MeasureTheory.integral_congr_ae (hval_abs.mono fun _ hr ↦ by
      simp only [RCLike.inner_apply, conj_trivial, hr, ← sq, sq_abs])
  have hpot_eq : (∫ r, q r * (radialValL n b (by omega) uAbs r * radialValL n b (by omega) uAbs r)
      ∂(radialMeasure n b)) =
      ∫ r, q r * (radialValL n b (by omega) u r * radialValL n b (by omega) u r)
        ∂(radialMeasure n b) := MeasureTheory.integral_congr_ae
    (hval_abs.mono fun _ hr ↦ by dsimp only; rw [hr, ← sq, sq_abs, sq])
  have hform_eq : radialForm hn hb hp hpn q uAbs uAbs =
      radialFirstEig hn hb hp hpn q * ‖radialValL n b (by omega) uAbs‖ ^ 2 := by
    rw [radialForm_apply hn hb hp hpn q uAbs uAbs, hdir_eq, hpot_eq,
      ← radialForm_apply hn hb hp hpn q u u, heig u, real_inner_self_eq_norm_sq, hnorm_sq]
  obtain ⟨c, hc⟩ := ball_eigenvalue_simple hn hb hp hpn q hu_ne heig
    (eq_mul_inner_of_rayleigh_eq (radialForm_symm hn hb hp hpn q)
      (radialFirstEig_mul_norm_radialValL_sq_le hn hb hp hpn q) hform_eq)
  have hrep_abs : ∀ r ∈ Ioo 0 b,
      radialRep n b (by omega) uAbs r = |radialRep n b (by omega) u r| := by
    have hae : radialRep n b (by omega) uAbs =ᵐ[volume.restrict (Ioo 0 b)]
        fun r ↦ |radialRep n b (by omega) u r| := by
      rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioo]
      filter_upwards [ae_radialMeasure_iff.mp (radialRep_ae_eq_radialValL (hn := by omega) uAbs),
        ae_radialMeasure_iff.mp hval_abs,
        ae_radialMeasure_iff.mp (radialRep_ae_eq_radialValL (hn := by omega) u)]
        with r h1 h2 h3 hr; rw [h1 hr, h2 hr, h3 hr]
    exact Measure.eqOn_open_of_ae_eq hae isOpen_Ioo
      ((continuousOn_radialRep (hn := by omega) uAbs).mono Ioo_subset_Ioc_self)
      ((continuousOn_radialRep (hn := by omega) u).abs.mono Ioo_subset_Ioc_self)
  obtain ⟨r₁, hr₁, hnz₁⟩ : ∃ r₁ ∈ Ioo 0 b, radialRep n b (by omega) u r₁ ≠ 0 := by
    by_contra! hall0; exact hu_ne (eq_zero_of_radialRep_eq_zero (by omega) hall0)
  have hc_val : c = 1 ∨ c = -1 := by
    have hev := hrep_abs r₁ hr₁; rw [hc, radialRep_smul] at hev
    rcases lt_or_gt_of_ne hnz₁ with hneg | hpos
    · right; rw [abs_of_neg hneg] at hev
      exact mul_right_cancel₀ hnz₁ (hev.trans (neg_one_mul _).symm)
    · left; rw [abs_of_pos hpos] at hev
      exact mul_right_cancel₀ hnz₁ (hev.trans (one_mul _).symm)
  have hno_zero : ∀ r₀ ∈ Ioo 0 b, radialRep n b (by omega) u r₀ ≠ 0 := fun r₀ hr₀ hz ↦ by
    have hder := ((ball_eigfun_regularity hn hb hp hpn q heig (half_pos hr₀.1)
      (by linarith [hr₀.2])).2.2.1 r₀ ⟨by linarith [hr₀.1], hr₀.2.le⟩).hasDerivAt
      (Icc_mem_nhds (by linarith [hr₀.1]) hr₀.2)
    have hd0 : ballEigDerivRep (by omega) u r₀ = 0 := by
      rcases hc_val with rfl | rfl
      · refine IsLocalMin.hasDerivAt_eq_zero ?_ hder
        filter_upwards [Ioo_mem_nhds hr₀.1 hr₀.2] with r hr
        have h1 := hrep_abs r hr; rw [hc, one_smul] at h1; rw [hz, h1]; exact abs_nonneg _
      · refine IsLocalMax.hasDerivAt_eq_zero ?_ hder
        filter_upwards [Ioo_mem_nhds hr₀.1 hr₀.2] with r hr
        have h1 := hrep_abs r hr; rw [hc, radialRep_smul] at h1
        linarith only [hz, h1, abs_nonneg (radialRep n b (by omega) u r)]
    exact ballEigDerivRep_ne_zero_of_eq_zero hn hb hp hpn q hu_ne heig
      (Ioo_subset_Ioc_self hr₀) hz hd0
  rcases hc_val with rfl | rfl
  · left; intro r hr; have h1 := hrep_abs r hr; rw [hc, one_smul] at h1
    exact lt_of_le_of_ne (h1.symm ▸ abs_nonneg _) (hno_zero r hr).symm
  · right; intro r hr; have h1 := hrep_abs r hr; rw [hc, radialRep_smul] at h1
    exact lt_of_le_of_ne (by linarith only [h1, abs_nonneg (radialRep n b (by omega) u r)])
      (hno_zero r hr)

/-- Canonical `L²_w`-normalized positive principal eigenfunction on `(0, b)` (`0 < b`). -/
def ballGroundState {n : ℕ} {b : ℝ} {p : ℝ≥0∞} (hn : 2 ≤ n) (hb : 0 < b) (hp : p ≠ ∞)
    (hpn : (n : ℝ) / 2 < p.toReal) (q : Lp ℝ p (radialMeasure n b)) : RadialH10 n b :=
  let u₀ := (exists_radialFirstEig_eigfun hn hb hp hpn q).choose
  let sgn : ℝ := if 0 < radialRep n b (by omega) u₀ (b / 2) then 1 else -1
  (sgn * ‖radialValL n b (by omega) u₀‖⁻¹) • u₀

/-- Definitional formula for `ballGroundState`. -/
theorem ballGroundState_def {n : ℕ} {b : ℝ} {p : ℝ≥0∞} (hn : 2 ≤ n) (hb : 0 < b) (hp : p ≠ ∞)
    (hpn : (n : ℝ) / 2 < p.toReal) (q : Lp ℝ p (radialMeasure n b)) :
    ballGroundState hn hb hp hpn q =
      let u₀ := (exists_radialFirstEig_eigfun hn hb hp hpn q).choose
      let sgn : ℝ := if 0 < radialRep n b (by omega) u₀ (b / 2) then 1 else -1
      (sgn * ‖radialValL n b (by omega) u₀‖⁻¹) • u₀ := by
  rw [ballGroundState]

/-- `ballGroundState` has unit `L²_w(0, b)` norm. -/
theorem norm_radialValL_ballGroundState {n : ℕ} {b : ℝ} {p : ℝ≥0∞} (hn : 2 ≤ n) (hb : 0 < b)
    (hp : p ≠ ∞) (hpn : (n : ℝ) / 2 < p.toReal) (q : Lp ℝ p (radialMeasure n b)) :
    ‖radialValL n b (by omega) (ballGroundState hn hb hp hpn q)‖ = 1 := by
  rw [ballGroundState_def]
  set u₀ := (exists_radialFirstEig_eigfun hn hb hp hpn q).choose
  have hu₀_ne : u₀ ≠ 0 := (exists_radialFirstEig_eigfun hn hb hp hpn q).choose_spec.1
  have hn0 : ‖radialValL n b (by omega) u₀‖ ≠ 0 := norm_ne_zero_iff.mpr fun h ↦
    hu₀_ne (radialValL_injective (by omega) (h.trans (map_zero _).symm))
  rw [map_smul, norm_smul, Real.norm_eq_abs, abs_mul, abs_inv, abs_of_nonneg (norm_nonneg _)]
  have hsgn : |if 0 < radialRep n b (by omega) u₀ (b / 2) then (1 : ℝ) else -1| = 1 := by
    split_ifs <;> simp
  rw [hsgn, one_mul, inv_mul_cancel₀ hn0]

/-- `ballGroundState` is nonzero. -/
theorem ballGroundState_ne_zero {n : ℕ} {b : ℝ} {p : ℝ≥0∞} (hn : 2 ≤ n) (hb : 0 < b)
    (hp : p ≠ ∞) (hpn : (n : ℝ) / 2 < p.toReal) (q : Lp ℝ p (radialMeasure n b)) :
    ballGroundState hn hb hp hpn q ≠ 0 := fun h ↦ by
  simpa [h] using norm_radialValL_ballGroundState hn hb hp hpn q

/-- `ballGroundState` solves the weak principal eigenvalue equation on `(0, b)`. -/
theorem radialForm_ballGroundState {n : ℕ} {b : ℝ} {p : ℝ≥0∞} (hn : 2 ≤ n) (hb : 0 < b)
    (hp : p ≠ ∞) (hpn : (n : ℝ) / 2 < p.toReal) (q : Lp ℝ p (radialMeasure n b))
    (v : RadialH10 n b) :
    radialForm hn hb hp hpn q (ballGroundState hn hb hp hpn q) v =
      radialFirstEig hn hb hp hpn q *
        ⟪radialValL n b (by omega) (ballGroundState hn hb hp hpn q),
          radialValL n b (by omega) v⟫_ℝ := by
  rw [ballGroundState_def]
  have heig := (exists_radialFirstEig_eigfun hn hb hp hpn q).choose_spec.2
  simp only [map_smul, smul_apply, smul_eq_mul, real_inner_smul_left, heig v]; ring

/-- `ballGroundState` is strictly positive on `(0, b)`. -/
theorem ballGroundState_pos {n : ℕ} {b : ℝ} {p : ℝ≥0∞} (hn : 2 ≤ n) (hb : 0 < b) (hp : p ≠ ∞)
    (hpn : (n : ℝ) / 2 < p.toReal) (q : Lp ℝ p (radialMeasure n b)) {r : ℝ} (hr : r ∈ Ioo 0 b) :
    0 < radialRep n b (by omega) (ballGroundState hn hb hp hpn q) r := by
  rw [ballGroundState_def]
  set u₀ := (exists_radialFirstEig_eigfun hn hb hp hpn q).choose
  obtain ⟨hu₀_ne, heig₀⟩ := (exists_radialFirstEig_eigfun hn hb hp hpn q).choose_spec
  have hnorm_pos : 0 < ‖radialValL n b (by omega) u₀‖⁻¹ := inv_pos.mpr (norm_pos_iff.mpr fun h ↦
    hu₀_ne (radialValL_injective (by omega) (h.trans (map_zero _).symm)))
  have hmid : b / 2 ∈ Ioo 0 b := ⟨half_pos hb, half_lt_self hb⟩
  rw [radialRep_smul]
  rcases ball_firstEig_strict_sign hn hb hp hpn q hu₀_ne heig₀ with hpos | hneg
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd (hpos _ hmid) h, one_mul]
    exact mul_pos hnorm_pos (hpos r hr)
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt_of_gt (hneg _ hmid))]
    nlinarith [hneg r hr]

/-- **Right Hopf boundary derivative sign on `(0, b)`**: `φ₁'(b⁻) < 0`. -/
theorem ballGroundState_deriv_right_neg {n : ℕ} {b : ℝ} {p : ℝ≥0∞} (hn : 2 ≤ n) (hb : 0 < b)
    (hp : p ≠ ∞) (hpn : (n : ℝ) / 2 < p.toReal) (q : Lp ℝ p (radialMeasure n b)) :
    ballEigDerivRep (by omega) (ballGroundState hn hb hp hpn q) b < 0 := by
  let φ := ballGroundState hn hb hp hpn q
  have hne := ballEigDerivRep_ne_zero_of_eq_zero hn hb hp hpn q
    (ballGroundState_ne_zero hn hb hp hpn q) (radialForm_ballGroundState hn hb hp hpn q)
    ⟨hb, le_rfl⟩ (radialRep_R φ)
  have hab : b / 2 < b := half_lt_self hb
  have hder := (ball_eigfun_regularity hn hb hp hpn q
    (radialForm_ballGroundState hn hb hp hpn q) (half_pos hb) hab).2.2.1 b
    (right_mem_Icc.mpr hab.le)
  let _ : (𝓝[Ioo (b / 2) b] b).NeBot := by rw [nhdsWithin_Ioo_eq_nhdsLT hab]; infer_instance
  have hslope := (hasDerivWithinAt_iff_tendsto_slope.mp hder).mono_left
    (nhdsWithin_mono b fun r hr ↦ ⟨Ioo_subset_Icc_self hr, hr.2.ne⟩)
  refine lt_of_le_of_ne (le_of_tendsto hslope (eventually_nhdsWithin_of_forall fun r hr ↦ ?_)) hne
  dsimp [slope]; rw [radialRep_R φ, sub_zero]
  exact mul_nonpos_of_nonpos_of_nonneg (inv_nonpos.mpr (sub_neg.mpr hr.2).le)
    (ballGroundState_pos hn hb hp hpn q ⟨(half_pos hb).trans hr.1, hr.2⟩).le

/-- Any eigenfunction on `(0, b)` that never vanishes on `Ioo 0 b` has eigenvalue equal to
`radialFirstEig hn hb hp hpn q`. -/
theorem eq_radialFirstEig_of_eigfun_ne_zero {n : ℕ} {b : ℝ} {p : ℝ≥0∞} (hn : 2 ≤ n) (hb : 0 < b)
    (hp : p ≠ ∞) (hpn : (n : ℝ) / 2 < p.toReal) (q : Lp ℝ p (radialMeasure n b)) {lam : ℝ}
    {u : RadialH10 n b}
    (heig : ∀ v : RadialH10 n b, radialForm hn hb hp hpn q u v =
      lam * ⟪radialValL n b (by omega) u, radialValL n b (by omega) v⟫_ℝ)
    (hnz : ∀ r ∈ Ioo 0 b, radialRep n b (by omega) u r ≠ 0) :
    lam = radialFirstEig hn hb hp hpn q := by
  let φ := ballGroundState hn hb hp hpn q
  have h1 := heig φ; have h2 := radialForm_ballGroundState hn hb hp hpn q u
  rw [radialForm_symm hn hb hp hpn q φ u, real_inner_comm] at h2
  refine sub_eq_zero.mp ((mul_eq_zero.mp (by linarith : (lam - radialFirstEig hn hb hp hpn q) *
      ⟪radialValL n b (by omega) u, radialValL n b (by omega) φ⟫_ℝ = 0)).resolve_right ?_)
  have hint_pos : 0 < ∫ r, |radialValL n b (by omega) u r| * radialValL n b (by omega) φ r
      ∂(radialMeasure n b) := by
    have hae_pos : ∀ᵐ r ∂(radialMeasure n b),
        0 < |radialValL n b (by omega) u r| * radialValL n b (by omega) φ r := by
      filter_upwards [(radialRep_ae_eq_radialValL (hn := by omega) u).symm,
        (radialRep_ae_eq_radialValL (hn := by omega) φ).symm,
        ae_radialMeasure_iff.mpr (ae_of_all _ fun _ hr ↦ hr)] with r hu hφ hr
      rw [hu, hφ]; exact mul_pos (abs_pos.mpr (hnz r hr)) (ballGroundState_pos hn hb hp hpn q hr)
    rw [integral_pos_iff_support_of_nonneg_ae (hae_pos.mono fun _ h ↦ h.le)
      (((Lp.memLp (radialValL n b (by omega) u)).norm.integrable_mul
        (Lp.memLp (radialValL n b (by omega) φ))).congr
          (ae_of_all _ fun _ ↦ by dsimp only [Pi.mul_apply]; rw [Real.norm_eq_abs]))]
    exact pos_iff_ne_zero.mpr fun h0 ↦
      Measure.measure_univ_ne_zero.mpr (neZero_radialMeasure hb).out
        (measure_mono_null_ae (hae_pos.mono fun _ hr _ ↦ hr.ne') h0)
  rw [L2.inner_def]
  rcases strict_sign_of_continuousOn_Ioo hb
      ((continuousOn_radialRep (hn := by omega) u).mono Ioo_subset_Ioc_self) hnz with hpos | hneg
  · refine (hint_pos.trans_eq (MeasureTheory.integral_congr_ae ?_)).ne'
    filter_upwards [(radialRep_ae_eq_radialValL (hn := by omega) u).symm,
      ae_radialMeasure_iff.mpr (ae_of_all _ hpos)] with r hu hr
    simp only [RCLike.inner_apply, conj_trivial, hu, abs_of_pos hr, mul_comm]
  · refine (neg_pos.mp (hint_pos.trans_eq ?_)).ne
    rw [← MeasureTheory.integral_neg]; refine MeasureTheory.integral_congr_ae ?_
    filter_upwards [(radialRep_ae_eq_radialValL (hn := by omega) u).symm,
      ae_radialMeasure_iff.mpr (ae_of_all _ hneg)] with r hu hr
    simp only [RCLike.inner_apply, conj_trivial, hu, abs_of_neg hr]; ring

/-! ### 2. Weak Sequential Continuity of Principal Eigenvalues -/

/-- Uniform absolute-value bound for a convergent real sequence. -/
theorem abs_bdd_of_tendsto {f : ℕ → ℝ} {L : ℝ} (hf : Tendsto f atTop (𝓝 L)) :
    ∃ B : ℝ, ∀ k, |f k| ≤ B := by
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hf 1 zero_lt_one
  refine ⟨max (|L| + 1) ((Finset.range (N + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.succ_pos N)⟩
    fun k ↦ |f k|), fun k ↦ ?_⟩
  rcases lt_or_ge k N with hk | hk
  · exact (Finset.le_sup' (fun j ↦ |f j|) (Finset.mem_range.mpr (hk.trans (Nat.lt_succ_self N))))
      |>.trans (le_max_right _ _)
  · have h1 := Real.dist_eq (f k) L ▸ hN k hk
    exact (le_of_lt (by linarith [(abs_lt.mp h1).1, (abs_lt.mp h1).2,
      abs_sub_abs_le_abs_sub (f k) L])).trans (le_max_left _ _)

private lemma abs_integral_mul_sub_le {μ : Measure ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    [Fact (1 ≤ ENNReal.conjExponent p)] {M : ℝ} (q' : Lp ℝ p μ) (hqM : ‖q'‖ ≤ M)
    (f g : Lp ℝ (ENNReal.conjExponent p) μ) :
    |∫ r, q' r * (f r - g r) ∂μ| ≤ M * ‖f - g‖ := by
  have heq : ∫ r, q' r * (f r - g r) ∂μ = ∫ r, q' r * (f - g : Lp ℝ _ μ) r ∂μ :=
    MeasureTheory.integral_congr_ae
      ((Lp.coeFn_sub f g).mono fun _ hr ↦ by dsimp only; rw [hr, Pi.sub_apply])
  have h1 := TauCeti.enorm_integral_mul_le (μ := μ) (p := p) (q := ENNReal.conjExponent p)
    (u := (q' : ℝ → ℝ)) (v := ((f - g : Lp ℝ _ μ) : ℝ → ℝ))
  rw [← Lp.eNorm_def, ← Lp.eNorm_def, ← ofReal_norm, ← ofReal_norm, ← ofReal_norm,
    ← ENNReal.ofReal_mul (norm_nonneg _),
    ENNReal.ofReal_le_ofReal_iff (mul_nonneg (norm_nonneg _) (norm_nonneg _)),
    Real.norm_eq_abs, ← heq] at h1
  exact h1.trans (mul_le_mul_of_nonneg_right hqM (norm_nonneg _))

/-- Convergence of bilinear pairing between weakly convergent `Lᵖ` and strongly convergent
`L^{p†}` sequences. -/
theorem tendsto_weak_potential_pair {μ : Measure ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {M : ℝ} {q_seq : ℕ → Lp ℝ p μ} {q : Lp ℝ p μ} (hbd : ∀ k, ‖q_seq k‖ ≤ M)
    [Fact (1 ≤ ENNReal.conjExponent p)]
    (hweak : ∀ g : Lp ℝ (ENNReal.conjExponent p) μ,
      Tendsto (fun k ↦ ∫ r, q_seq k r * g r ∂μ) atTop (𝓝 (∫ r, q r * g r ∂μ)))
    {φ : ℕ → ℕ} (hφ : StrictMono φ)
    {f : ℕ → Lp ℝ (ENNReal.conjExponent p) μ} {f₀ : Lp ℝ (ENNReal.conjExponent p) μ}
    (hf : Tendsto f atTop (𝓝 f₀)) :
    Tendsto (fun i ↦ ∫ r, q_seq (φ i) r * f i r ∂μ) atTop (𝓝 (∫ r, q r * f₀ r ∂μ)) := by
  have hM : 0 ≤ M := (norm_nonneg (q_seq 0)).trans (hbd 0)
  have hdiff : Tendsto (fun i ↦ ∫ r, q_seq (φ i) r * (f i r - f₀ r) ∂μ) atTop (𝓝 0) :=
    squeeze_zero_norm (fun i ↦ abs_integral_mul_sub_le (q_seq (φ i)) (hbd (φ i)) (f i) f₀)
      (by simpa using (hf.sub_const f₀).norm.const_mul M)
  have hsum : Tendsto (fun i ↦ ∫ r, q_seq (φ i) r * f i r ∂μ) atTop
      (𝓝 (0 + ∫ r, q r * f₀ r ∂μ)) := by
    refine (hdiff.add ((hweak f₀).comp hφ.tendsto_atTop)).congr fun i ↦ ?_
    have hi1 : Integrable (fun r ↦ q_seq (φ i) r * (f i r - f₀ r)) μ :=
      ((Lp.memLp (q_seq (φ i))).integrable_mul (Lp.memLp (f i - f₀))).congr
        ((Lp.coeFn_sub (f i) f₀).mono fun _ hr ↦ by dsimp only; rw [Pi.mul_apply, hr, Pi.sub_apply])
    have hi2 : Integrable (fun r ↦ q_seq (φ i) r * f₀ r) μ :=
      (Lp.memLp (q_seq (φ i))).integrable_mul (Lp.memLp f₀)
    dsimp only [Function.comp_def]; rw [← integral_add hi1 hi2]
    exact MeasureTheory.integral_congr_ae (ae_of_all _ fun _ ↦ by ring)
  rwa [zero_add] at hsum

/-- A compact operator maps weakly convergent bounded sequences to norm-convergent sequences. -/
theorem tendsto_compact_of_weakSpace {V H : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup H] [NormedSpace ℝ H] {T : V →L[ℝ] H} (hT : IsCompactOperator T)
    {C : ℝ} {u : ℕ → V} {w₀ : V} (hu_bd : ∀ i, ‖u i‖ ≤ C)
    (hw : Tendsto (fun i ↦ toWeakSpace ℝ V (u i)) atTop (𝓝 (toWeakSpace ℝ V w₀))) :
    Tendsto (fun i ↦ T (u i)) atTop (𝓝 (T w₀)) :=
  TauCeti.tendsto_of_tendsto_toWeakSpace_of_isCompact (hT.isCompact_closure_image_closedBall C)
    (Filter.Eventually.of_forall fun i ↦ subset_closure
      ⟨u i, by simpa [Metric.mem_closedBall, dist_zero_right] using hu_bd i, rfl⟩)
    (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mpr fun f ↦
      (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hw) (f.comp T))

/-- Weak lower semicontinuity of a symmetric nonnegative continuous bilinear form plus tail. -/
theorem weak_limit_form_le {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {D : V →L[ℝ] V →L[ℝ] ℝ} (hD_symm : ∀ u v, D u v = D v u) (hD_nn : ∀ u, 0 ≤ D u u)
    {u : ℕ → V} {w₀ : V} {P : ℕ → ℝ} {P₀ L : ℝ}
    (hw : Tendsto (fun i ↦ toWeakSpace ℝ V (u i)) atTop (𝓝 (toWeakSpace ℝ V w₀)))
    (hP : Tendsto P atTop (𝓝 P₀)) (hle : ∀ i, D (u i) (u i) + P i ≤ L) :
    D w₀ w₀ + P₀ ≤ L := by
  have hD_lim : Tendsto (fun i ↦ 2 * D w₀ (u i) - D w₀ w₀) atTop (𝓝 (D w₀ w₀)) := by
    have h1 := ((TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hw) (D w₀)).const_mul 2
      |>.sub (tendsto_const_nhds (x := D w₀ w₀))
    rw [show 2 * D w₀ w₀ - D w₀ w₀ = D w₀ w₀ by ring] at h1; exact h1.congr fun _ ↦ rfl
  refine le_of_tendsto (hD_lim.add hP) (Filter.Eventually.of_forall fun i ↦ ?_)
  have hnn := hD_nn (u i - w₀); simp only [map_sub, sub_apply, hD_symm (u i) w₀] at hnn
  linarith [hle i]

private lemma tendsto_rayleigh_of_weak {V H : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [CompleteSpace V] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {D : V →L[ℝ] V →L[ℝ] ℝ} {J : V →L[ℝ] H} (hD_symm : ∀ u v, D u v = D v u)
    (hD_nn : ∀ u, 0 ≤ D u u) (hJ_comp : IsCompactOperator J) {P : ℕ → V → ℝ} {P₀ : V → ℝ}
    {lam : ℕ → ℝ} {lam₀ : ℝ} {u₀ : V} {u : ℕ → V}
    (hu₀_norm : ‖J u₀‖ = 1) (hlam₀_le : ∀ v : V, lam₀ * ‖J v‖ ^ 2 ≤ D v v + P₀ v)
    (hlam_le : ∀ k v, lam k * ‖J v‖ ^ 2 ≤ D v v + P k v)
    (hu_norm : ∀ k, ‖J (u k)‖ = 1) (hu_eq : ∀ k, D (u k) (u k) + P k (u k) = lam k)
    (hP_u₀ : Tendsto (fun k ↦ P k u₀) atTop (𝓝 (P₀ u₀)))
    (hlam₀_eq : D u₀ u₀ + P₀ u₀ = lam₀) (hu_bd : ∃ C : ℝ, ∀ k, ‖u k‖ ≤ C)
    (hP_sub : ∀ (φ : ℕ → ℕ) (w₀ : V), StrictMono φ →
      Tendsto (fun i ↦ toWeakSpace ℝ V (u (φ i))) atTop (𝓝 (toWeakSpace ℝ V w₀)) →
      Tendsto (fun i ↦ P (φ i) (u (φ i))) atTop (𝓝 (P₀ w₀))) :
    Tendsto lam atTop (𝓝 lam₀) := by
  have hup : ∀ ε > 0, ∀ᶠ k in atTop, lam k ≤ lam₀ + ε := fun ε hε ↦ by
    filter_upwards [eventually_atTop.mpr (Metric.tendsto_atTop.mp hP_u₀ ε hε)] with k hk
    have h1 := hlam_le k u₀; rw [hu₀_norm, one_pow, mul_one] at h1; rw [Real.dist_eq] at hk
    linarith [(abs_lt.mp hk).2]
  have hlow : ∀ ε > 0, ∀ᶠ k in atTop, lam₀ - ε ≤ lam k := fun ε hε ↦ by
    by_contra hnot; rw [Filter.not_eventually] at hnot
    obtain ⟨φ, hφ_mono, hφ_lt⟩ := Filter.extraction_of_frequently_atTop hnot
    obtain ⟨C, hC⟩ := hu_bd
    obtain ⟨w₀, ψ, hψ_mono, hw_lim⟩ := TauCeti.tendsto_subseq_toWeakSpace_of_isCompact_closure
      (TauCeti.isCompact_closure_toWeakSpace_of_isBounded (𝕜 := ℝ)
        TauCeti.surjective_inclusionInDoubleDual_of_innerProductSpace
        (isBounded_closedBall (x := (0 : V)) (r := C)))
      (u := fun i ↦ u (φ i)) fun i ↦ by
        simpa [Metric.mem_closedBall, dist_zero_right] using hC (φ i)
    let η : ℕ → ℕ := φ ∘ ψ
    have hw₀_norm : ‖J w₀‖ = 1 := tendsto_nhds_unique
      (tendsto_compact_of_weakSpace hJ_comp (fun i ↦ hC (η i)) hw_lim).norm (by simp [hu_norm])
    have hlim_le := weak_limit_form_le hD_symm hD_nn (u := fun i ↦ u (η i)) hw_lim
      (hP_sub η w₀ (hφ_mono.comp hψ_mono) hw_lim)
      (fun i ↦ ((hu_eq (η i)).trans_lt (not_le.mp (hφ_lt (ψ i)))).le)
    have hlam₀_w := hlam₀_le w₀; rw [hw₀_norm, one_pow, mul_one] at hlam₀_w; linarith
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (hup (ε / 2) (half_pos hε))
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp (hlow (ε / 2) (half_pos hε))
  refine ⟨max N₁ N₂, fun k hk ↦ ?_⟩; rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith [hN₂ k ((le_max_right N₁ N₂).trans hk)],
    by linarith [hN₁ k ((le_max_left N₁ N₂).trans hk)]⟩

private lemma holderTriple_twoMulConjExp {n : ℕ} {p : ℝ≥0∞} (hn : 2 ≤ n) (hp : p ≠ ∞)
    (hpn : (n : ℝ) / 2 < p.toReal) :
    ENNReal.HolderTriple (twoMulConjExp p : ℝ≥0∞) (twoMulConjExp p : ℝ≥0∞)
      (ENNReal.conjExponent p) := by
  let _ : Fact (1 ≤ p) := fact_one_le_of_nat_div_two_lt hn hp hpn
  have hp1 : 1 < p := (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hp).mp
    (by have : (2 : ℝ) ≤ n := (by exact_mod_cast hn); rw [ENNReal.toReal_one]; linarith)
  refine ⟨?_⟩
  rw [twoMulConjExp_def, ENNReal.coe_mul, ENNReal.coe_ofNat, ENNReal.coe_toNNReal
      ((ENNReal.HolderConjugate.lt_top_iff_one_lt (ENNReal.conjExponent p) p).mpr hp1).ne,
    ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num)), ← two_mul,
    ← mul_assoc, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]

/-- Pointwise square of a `RadialH10` function lies in `L^{p†}_w(0, b)`. -/
theorem radialSqLp_memLp {n : ℕ} {b : ℝ} {p : ℝ≥0∞} (hn : 2 ≤ n) (hb : 0 < b) (hp : p ≠ ∞)
    (hpn : (n : ℝ) / 2 < p.toReal) (v : RadialH10 n b) :
    MemLp (fun r ↦ radialValL n b (by omega) v r * radialValL n b (by omega) v r)
      (ENNReal.conjExponent p) (radialMeasure n b) :=
  have := holderTriple_twoMulConjExp hn hp hpn
  (ContinuousLinearMap.mul ℝ ℝ).memLp_of_bilin (ENNReal.conjExponent p)
    (radialValL_memLp_two_mul_conj hn hb hp hpn v) (radialValL_memLp_two_mul_conj hn hb hp hpn v)

/-- Squared `RadialH10` function bundled in `L^{p†}_w(0, b)`. -/
def radialSqLp {n : ℕ} {b : ℝ} {p : ℝ≥0∞} (hn : 2 ≤ n) (hb : 0 < b) (hp : p ≠ ∞)
    (hpn : (n : ℝ) / 2 < p.toReal) (v : RadialH10 n b) :
    Lp ℝ (ENNReal.conjExponent p) (radialMeasure n b) := (radialSqLp_memLp hn hb hp hpn v).toLp _

/-- Definitional formula for `radialSqLp`. -/
theorem radialSqLp_def {n : ℕ} {b : ℝ} {p : ℝ≥0∞} (hn : 2 ≤ n) (hb : 0 < b) (hp : p ≠ ∞)
    (hpn : (n : ℝ) / 2 < p.toReal) (v : RadialH10 n b) :
    radialSqLp hn hb hp hpn v = (radialSqLp_memLp hn hb hp hpn v).toLp _ := by
  rw [radialSqLp]

/-- Almost-everywhere evaluation of `radialSqLp`. -/
theorem radialSqLp_ae {n : ℕ} {b : ℝ} {p : ℝ≥0∞} (hn : 2 ≤ n) (hb : 0 < b) (hp : p ≠ ∞)
    (hpn : (n : ℝ) / 2 < p.toReal) (v : RadialH10 n b) :
    (radialSqLp hn hb hp hpn v : ℝ → ℝ) =ᵐ[radialMeasure n b]
      fun r ↦ radialValL n b (by omega) v r * radialValL n b (by omega) v r := by
  rw [radialSqLp_def]
  exact (radialSqLp_memLp hn hb hp hpn v).coeFn_toLp

/-- Integral pairing identity using `radialSqLp`. -/
theorem radialSqLp_integral_eq {n : ℕ} {b : ℝ} {p : ℝ≥0∞} (hn : 2 ≤ n) (hb : 0 < b)
    (hp : p ≠ ∞) (hpn : (n : ℝ) / 2 < p.toReal) (q' : Lp ℝ p (radialMeasure n b))
    (v : RadialH10 n b) :
    ∫ r, q' r * (radialValL n b (by omega) v r * radialValL n b (by omega) v r)
        ∂(radialMeasure n b) =
      ∫ r, q' r * radialSqLp hn hb hp hpn v r ∂(radialMeasure n b) :=
  MeasureTheory.integral_congr_ae
    ((radialSqLp_memLp hn hb hp hpn v).coeFn_toLp.mono fun _ h ↦ by dsimp [radialSqLp]; rw [h])

/-- Weak `RadialH10` convergence implies strong `L^{p†}_w` convergence of `radialSqLp`. -/
theorem tendsto_radialSqLp_of_tendsto_weakSpace {n : ℕ} {b C : ℝ} {p : ℝ≥0∞}
    (hn : 2 ≤ n) (hb : 0 < b) (hp : p ≠ ∞) (hpn : (n : ℝ) / 2 < p.toReal)
    [Fact (1 ≤ ENNReal.conjExponent p)] {u : ℕ → RadialH10 n b} {w₀ : RadialH10 n b}
    (hu_bd : ∀ i, ‖u i‖ ≤ C)
    (hw : Tendsto (fun i ↦ toWeakSpace ℝ (RadialH10 n b) (u i)) atTop
      (𝓝 (toWeakSpace ℝ (RadialH10 n b) w₀))) :
    Tendsto (fun i ↦ radialSqLp hn hb hp hpn (u i)) atTop
      (𝓝 (radialSqLp hn hb hp hpn w₀)) := by
  have := holderTriple_twoMulConjExp hn hp hpn
  have h2p := two_le_twoMulConjExp hn hp hpn; have hqsub := subcritical_twoMulConjExp hn hp hpn
  have h1_le_2p : Fact (1 ≤ (twoMulConjExp p : ℝ≥0∞)) :=
    ⟨by exact_mod_cast (le_trans one_le_two h2p : (1 : ℝ≥0) ≤ twoMulConjExp p)⟩
  let E := radialSobolevEmbed n b (by omega) hb (twoMulConjExp p) h2p hqsub
  have hE_lim := tendsto_compact_of_weakSpace
    (isCompactOperator_radialSobolevEmbed n b (by omega) hb (twoMulConjExp p) h2p hqsub) hu_bd hw
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun i ↦ ?_) (by
    simpa [E] using (hE_lim.sub_const (E w₀)).norm.mul (hE_lim.norm.add_const ‖E w₀‖))
  let f1 : Lp ℝ (twoMulConjExp p) (radialMeasure n b) := E (u i) - E w₀
  let f2 : Lp ℝ (twoMulConjExp p) (radialMeasure n b) := E (u i) + E w₀
  have hae : (radialSqLp hn hb hp hpn (u i) - radialSqLp hn hb hp hpn w₀ :
      Lp ℝ (ENNReal.conjExponent p) (radialMeasure n b)) =ᵐ[radialMeasure n b]
      fun r ↦ f1 r * f2 r := by
    filter_upwards [Lp.coeFn_sub (radialSqLp hn hb hp hpn (u i)) (radialSqLp hn hb hp hpn w₀),
      (radialSqLp_memLp hn hb hp hpn (u i)).coeFn_toLp,
      (radialSqLp_memLp hn hb hp hpn w₀).coeFn_toLp,
      radialSobolevEmbed_ae (hn := by omega) (hR := hb) (q := twoMulConjExp p)
        (hq2 := h2p) (hqn := hqsub) (u i),
      radialSobolevEmbed_ae (hn := by omega) (hR := hb) (q := twoMulConjExp p)
        (hq2 := h2p) (hqn := hqsub) w₀,
      Lp.coeFn_sub (E (u i)) (E w₀), Lp.coeFn_add (E (u i)) (E w₀)]
      with r hs1 h1 h2 he1 he0 hsub hadd
    rw [hs1, Pi.sub_apply]; dsimp [radialSqLp]
    have hf1 : f1 r = (E (u i) : ℝ → ℝ) r - (E w₀ : ℝ → ℝ) r := hsub
    have hf2 : f2 r = (E (u i) : ℝ → ℝ) r + (E w₀ : ℝ → ℝ) r := hadd
    rw [h1, h2, hf1, hf2]; dsimp [E]; rw [he1, he0]; ring
  have he := (eLpNorm_congr_ae hae).le.trans
    (MeasureTheory.eLpNorm_le_eNorm_mul_eLpNorm_mul_eLpNorm (ContinuousLinearMap.mul ℝ ℝ)
      (p := twoMulConjExp p) (q := twoMulConjExp p) (r := ENNReal.conjExponent p)
      (Lp.aestronglyMeasurable f1) (Lp.aestronglyMeasurable f2))
  have he1 : ‖radialSqLp hn hb hp hpn (u i) - radialSqLp hn hb hp hpn w₀‖ₑ ≤
      ‖f1‖ₑ * ‖f2‖ₑ := by
    rw [Lp.eNorm_def, Lp.eNorm_def, Lp.eNorm_def]
    exact he.trans ((mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by simp : ‖ContinuousLinearMap.mul ℝ ℝ‖ₑ ≤ 1) bot_le)
        bot_le).trans_eq (by rw [one_mul]))
  rw [← ofReal_norm, ← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (norm_nonneg _),
    ENNReal.ofReal_le_ofReal_iff (mul_nonneg (norm_nonneg _) (norm_nonneg _))] at he1
  exact he1.trans (mul_le_mul_of_nonneg_left (norm_add_le _ _) (norm_nonneg _))

private lemma radialDirichletForm_add_pot_ballGroundState {n : ℕ} {b : ℝ} {p : ℝ≥0∞}
    (hn : 2 ≤ n) (hb : 0 < b) (hp : p ≠ ∞) (hpn : (n : ℝ) / 2 < p.toReal)
    (q : Lp ℝ p (radialMeasure n b)) :
    radialDirichletForm n b (ballGroundState hn hb hp hpn q) (ballGroundState hn hb hp hpn q) +
      ∫ r, q r * (radialValL n b (by omega) (ballGroundState hn hb hp hpn q) r *
        radialValL n b (by omega) (ballGroundState hn hb hp hpn q) r) ∂(radialMeasure n b) =
      radialFirstEig hn hb hp hpn q := by
  have heq := radialForm_ballGroundState hn hb hp hpn q (ballGroundState hn hb hp hpn q)
  rwa [radialForm_apply, real_inner_self_eq_norm_sq,
    norm_radialValL_ballGroundState hn hb hp hpn q, one_pow, mul_one] at heq

private lemma radialDirichletForm_ballGroundState_le {n : ℕ} {b M B : ℝ} {p : ℝ≥0∞}
    (hn : 2 ≤ n) (hb : 0 < b) (hp : p ≠ ∞) (hpn : (n : ℝ) / 2 < p.toReal)
    {q : Lp ℝ p (radialMeasure n b)} (hqM : ‖q‖ ≤ M) (hlam : radialFirstEig hn hb hp hpn q ≤ B) :
    radialDirichletForm n b (ballGroundState hn hb hp hpn q) (ballGroundState hn hb hp hpn q) ≤
      2 * (B + radialFormBoundConst n b p (1 / 2) M) := by
  have hlow := radialForm_lower_bound hn hb hp hpn hqM (ballGroundState hn hb hp hpn q)
  have heq := radialDirichletForm_add_pot_ballGroundState hn hb hp hpn q
  rw [radialForm_apply, norm_radialValL_ballGroundState hn hb hp hpn q, one_pow,
    show radialFormBoundConst n b p (1 / 2) M * 1 = radialFormBoundConst n b p (1 / 2) M
      from mul_one _] at hlow; linarith

/-- Weak sequential continuity of `radialFirstEig` on `(0, b)` (`0 < b`): if `‖q_k‖ ≤ M` and
`q_k ⇀ q` against every `L^{p†}_w(0, b)` test function, then `λ_L(q_k; b) → λ_L(q; b)`. -/
theorem tendsto_radialFirstEig_of_weak {n : ℕ} {b M : ℝ} {p : ℝ≥0∞} (hn : 2 ≤ n) (hb : 0 < b)
    (hp : p ≠ ∞) (hpn : (n : ℝ) / 2 < p.toReal)
    {q_seq : ℕ → Lp ℝ p (radialMeasure n b)} {q : Lp ℝ p (radialMeasure n b)}
    (hbd : ∀ k, ‖q_seq k‖ ≤ M)
    (hweak : ∀ g : Lp ℝ (ENNReal.conjExponent p) (radialMeasure n b),
      Tendsto (fun k ↦ ∫ r, q_seq k r * g r ∂(radialMeasure n b)) atTop
        (𝓝 (∫ r, q r * g r ∂(radialMeasure n b)))) :
    Tendsto (fun k ↦ radialFirstEig hn hb hp hpn (q_seq k)) atTop
      (𝓝 (radialFirstEig hn hb hp hpn q)) := by
  let _ : Fact (1 ≤ p) := fact_one_le_of_nat_div_two_lt hn hp hpn
  have h1_le_conj : Fact (1 ≤ ENNReal.conjExponent p) :=
    ⟨ENNReal.HolderConjugate.one_le (p := ENNReal.conjExponent p) (q := p)⟩
  let u₀ := ballGroundState hn hb hp hpn q
  let u : ℕ → RadialH10 n b := fun k ↦ ballGroundState hn hb hp hpn (q_seq k)
  let P : ℕ → RadialH10 n b → ℝ := fun k v ↦
    ∫ r, q_seq k r * (radialValL n b (by omega) v r * radialValL n b (by omega) v r)
      ∂(radialMeasure n b)
  let P₀ : RadialH10 n b → ℝ := fun v ↦
    ∫ r, q r * (radialValL n b (by omega) v r * radialValL n b (by omega) v r)
      ∂(radialMeasure n b)
  have hP_u₀ : Tendsto (fun k ↦ P k u₀) atTop (𝓝 (P₀ u₀)) := by
    simpa only [P, P₀, radialSqLp_integral_eq hn hb hp hpn] using hweak (radialSqLp hn hb hp hpn u₀)
  have hlam_up : ∃ B : ℝ, ∀ k, radialFirstEig hn hb hp hpn (q_seq k) ≤ B := by
    obtain ⟨Bbd, hBbd⟩ := abs_bdd_of_tendsto hP_u₀
    refine ⟨radialDirichletForm n b u₀ u₀ + Bbd, fun k ↦ ?_⟩
    have h1 := radialFirstEig_mul_norm_radialValL_sq_le hn hb hp hpn (q_seq k) u₀
    rw [norm_radialValL_ballGroundState hn hb hp hpn q, one_pow, mul_one, radialForm_apply] at h1
    linarith [(abs_le.mp (hBbd k)).2]
  have hu_bd : ∃ C : ℝ, ∀ k, ‖u k‖ ≤ C := by
    obtain ⟨Bbd, hBbd⟩ := hlam_up
    let Cdir : ℝ := 2 * (Bbd + radialFormBoundConst n b p (1 / 2) M)
    refine ⟨Real.sqrt (sphereArea n * (max Cdir 0 + 1)), fun k ↦ ?_⟩
    have hdir := radialDirichletForm_ballGroundState_le hn hb hp hpn (hbd k) (hBbd k)
    refine (Real.sqrt_sq (norm_nonneg _)).symm.trans_le (Real.sqrt_le_sqrt ?_)
    rw [norm_sq_radialH10_eq (hn := by omega), norm_radialValL_ballGroundState hn hb hp hpn,
      one_pow]
    exact mul_le_mul_of_nonneg_left (by linarith [le_max_left Cdir 0]) (sphereArea_nonneg n)
  refine tendsto_rayleigh_of_weak (D := radialDirichletForm n b) (J := radialValL n b (by omega))
    radialDirichletForm_symm radialDirichletForm_self_nonneg
    (isCompactOperator_radialValL n b (by omega)) (norm_radialValL_ballGroundState hn hb hp hpn q)
    (fun v ↦ by simpa only [radialForm_apply] using
      radialFirstEig_mul_norm_radialValL_sq_le hn hb hp hpn q v)
    (fun k v ↦ by simpa only [radialForm_apply] using
      radialFirstEig_mul_norm_radialValL_sq_le hn hb hp hpn (q_seq k) v)
    (fun k ↦ norm_radialValL_ballGroundState hn hb hp hpn (q_seq k))
    (fun k ↦ radialDirichletForm_add_pot_ballGroundState hn hb hp hpn (q_seq k))
    hP_u₀ (radialDirichletForm_add_pot_ballGroundState hn hb hp hpn q)
    hu_bd fun φ w₀ hφ hw ↦ ?_
  obtain ⟨C, hC⟩ := hu_bd
  simpa only [P, P₀, radialSqLp_integral_eq hn hb hp hpn] using tendsto_weak_potential_pair hbd
    hweak hφ (tendsto_radialSqLp_of_tendsto_weakSpace hn hb hp hpn (fun i ↦ hC (φ i)) hw)

/-- Pointwise square of an `AnnulusH10` representative lies in `L^{p'}_w(a, b)`. -/
theorem annulusSqLp_memLp {n : ℕ} {a b : ℝ} {p' : ℝ≥0∞} (ha : 0 < a) (hab : a < b)
    (v : AnnulusH10 a b) :
    MemLp (fun r ↦ annulusRep hab v r * annulusRep hab v r) p' (radialMeasureOn n a b) := by
  have hc := (continuous_annulusRep hab v).mul (continuous_annulusRep hab v)
  obtain ⟨K, hK⟩ := isCompact_Icc.bddAbove_image hc.norm.continuousOn
  exact (memLp_top_of_bound hc.aestronglyMeasurable (max K 0)
    ((ae_radialMeasureOn_iff ha.le).mpr (ae_of_all _ fun _ hr ↦
      (hK ⟨_, Ioo_subset_Icc_self hr, rfl⟩).trans (le_max_left _ _)))).mono_exponent le_top

/-- Weak `AnnulusH10` convergence implies strong `L^{p'}_w` convergence of squares. -/
theorem tendsto_annulusSqLp_of_tendsto_weakSpace {n : ℕ} {a b : ℝ} {p' : ℝ≥0∞}
    [Fact (1 ≤ p')] (ha : 0 < a) (hab : a < b) {u : ℕ → AnnulusH10 a b} {w₀ : AnnulusH10 a b}
    (hw : Tendsto (fun i ↦ toWeakSpace ℝ (AnnulusH10 a b) (u i)) atTop
      (𝓝 (toWeakSpace ℝ (AnnulusH10 a b) w₀))) :
    Tendsto (fun i ↦ (annulusSqLp_memLp (n := n) (p' := p') ha hab (u i)).toLp
        (fun r ↦ annulusRep hab (u i) r * annulusRep hab (u i) r)) atTop
      (𝓝 ((annulusSqLp_memLp (n := n) (p' := p') ha hab w₀).toLp
        (fun r ↦ annulusRep hab w₀ r * annulusRep hab w₀ r))) := by
  have hunif : TendstoUniformlyOn (fun i r ↦ annulusRep hab (u i) r) (annulusRep hab w₀)
      atTop (Icc a b) := by
    have h0 := tendstoUniformlyOn_radialRep_of_tendsto_weakSpace (hn := le_rfl) ha
      (u := fun k ↦ annulusExtendL le_rfl ha hab le_rfl (u k))
      (u₀ := annulusExtendL le_rfl ha hab le_rfl w₀)
      (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mpr fun f ↦
        (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hw)
          (f.comp (annulusExtendL le_rfl ha hab le_rfl)))
    simp only [radialRep_annulusExtendL] at h0
    rwa [show radialRep 1 b le_rfl (annulusExtendL le_rfl ha hab le_rfl w₀) = annulusRep hab w₀
      from funext (radialRep_annulusExtendL le_rfl ha hab le_rfl w₀)] at h0
  obtain ⟨Kw, hKw⟩ := isCompact_Icc.bddAbove_image
    (continuous_abs.comp (continuous_annulusRep hab w₀)).continuousOn
  let L : ℝ := 2 * max Kw 0 + 2
  let Cμ : ℝ := (measureUnivNNReal (radialMeasureOn n a b) : ℝ) ^ p'.toReal⁻¹ + 1
  have hL : 0 < L := by positivity
  have hCμ : 0 < Cμ := by positivity
  rw [tendsto_iff_norm_sub_tendsto_zero, Metric.tendsto_atTop]; intro ε hε
  let δ : ℝ := min 1 ((ε / Cμ) / L)
  have hδ : 0 < δ := lt_min zero_lt_one (div_pos (div_pos hε hCμ) hL)
  refine eventually_atTop.mp ?_
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hunif δ hδ] with i hi
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
  have hae_le : ∀ᵐ r ∂(radialMeasureOn n a b), ‖((annulusSqLp_memLp (n := n) (p' := p') ha hab
      (u i)).toLp _ - (annulusSqLp_memLp (n := n) (p' := p') ha hab w₀).toLp _ :
      Lp ℝ p' (radialMeasureOn n a b)) r‖ ≤ ε / Cμ := by
    filter_upwards [Lp.coeFn_sub
        ((annulusSqLp_memLp (n := n) (p' := p') ha hab (u i)).toLp _)
        ((annulusSqLp_memLp (n := n) (p' := p') ha hab w₀).toLp _),
      (annulusSqLp_memLp (n := n) (p' := p') ha hab (u i)).coeFn_toLp,
      (annulusSqLp_memLp (n := n) (p' := p') ha hab w₀).coeFn_toLp,
      (ae_radialMeasureOn_iff ha.le).mpr (ae_of_all _ fun r hr ↦ hr)] with r hsub h1 h2 hr
    rw [hsub, Pi.sub_apply, h1, h2, Real.norm_eq_abs]
    have hhr := Ioo_subset_Icc_self hr
    have hd1 : |annulusRep hab (u i) r - annulusRep hab w₀ r| < δ := by
      simpa [Real.dist_eq, abs_sub_comm] using hi r hhr
    have h2' : |annulusRep hab w₀ r| ≤ max Kw 0 := (hKw ⟨r, hhr, rfl⟩).trans (le_max_left _ _)
    have htri := (congrArg abs (show annulusRep hab (u i) r + annulusRep hab w₀ r =
      (annulusRep hab (u i) r - annulusRep hab w₀ r) + 2 * annulusRep hab w₀ r by
        ring)).trans_le (abs_add_le _ _)
    rw [abs_mul, abs_two] at htri
    rw [show annulusRep hab (u i) r * annulusRep hab (u i) r - annulusRep hab w₀ r *
        annulusRep hab w₀ r = (annulusRep hab (u i) r - annulusRep hab w₀ r) *
          (annulusRep hab (u i) r + annulusRep hab w₀ r) by ring, abs_mul]
    exact (mul_le_mul hd1.le (by dsimp [L]; linarith [hd1.le, min_le_left 1 ((ε / Cμ) / L)])
      (abs_nonneg _) hδ.le).trans
      ((mul_le_mul_of_nonneg_right (min_le_right _ _) hL.le).trans_eq (div_mul_cancel₀ _ hL.ne'))
  exact (Lp.norm_le_of_ae_bound (div_pos hε hCμ).le hae_le).trans_lt
    ((mul_lt_mul_of_pos_right (by dsimp [Cμ]; linarith)
      (div_pos hε hCμ)).trans_eq (mul_div_cancel₀ ε hCμ.ne'))

private lemma annulusDirichletForm_add_pot_annulusGroundState {n : ℕ} {a b : ℝ} {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (ha : 0 < a) (hab : a < b) (q : Lp ℝ p (radialMeasureOn n a b)) :
    annulusDirichletForm n a b (annulusGroundState ha hab q) (annulusGroundState ha hab q) +
      ∫ r, q r * (annulusValL n a b ha hab (annulusGroundState ha hab q) r *
        annulusValL n a b ha hab (annulusGroundState ha hab q) r) ∂(radialMeasureOn n a b) =
      annulusFirstEig ha hab q := by
  have heq := annulusForm_annulusGroundState ha hab q (annulusGroundState ha hab q)
  rwa [annulusForm_apply, real_inner_self_eq_norm_sq,
    norm_annulusValL_annulusGroundState ha hab q, one_pow, mul_one] at heq

private lemma annulusDirichletForm_annulusGroundState_le {n : ℕ} {a b M B : ℝ} {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (ha : 0 < a) (hab : a < b) {q : Lp ℝ p (radialMeasureOn n a b)}
    (hqM : ‖q‖ ≤ M) (hlam : annulusFirstEig ha hab q ≤ B) :
    annulusDirichletForm n a b (annulusGroundState ha hab q) (annulusGroundState ha hab q) ≤
      2 * (B + annulusFormBoundConst n a b p (1 / 2) M) := by
  set u := annulusGroundState ha hab q
  have hnorm : ‖annulusValL n a b ha hab u‖ = 1 := norm_annulusValL_annulusGroundState ha hab q
  have hlow := annulusForm_lower_bound ha hab hqM u
  have heq : annulusForm ha hab q u u = annulusFirstEig ha hab q := by
    rw [annulusForm_annulusGroundState ha hab q u, real_inner_self_eq_norm_sq, hnorm,
      one_pow, mul_one]
  have hbnd : annulusFormBoundConst n a b p (1 / 2) M * ‖annulusValL n a b ha hab u‖ ^ 2 =
      annulusFormBoundConst n a b p (1 / 2) M := by rw [hnorm, one_pow, mul_one]
  rw [heq, hbnd] at hlow; linarith

/-- Weak sequential continuity of `annulusFirstEig` on `(a, b)` (`0 < a < b`): if `‖q_k‖ ≤ M` and
`q_k ⇀ q` against every `L^{p†}_w(a, b)` test function, then `λ(q_k; a, b) → λ(q; a, b)`. -/
theorem tendsto_annulusFirstEig_of_weak {n : ℕ} {a b M : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (ha : 0 < a) (hab : a < b)
    {q_seq : ℕ → Lp ℝ p (radialMeasureOn n a b)} {q : Lp ℝ p (radialMeasureOn n a b)}
    (hbd : ∀ k, ‖q_seq k‖ ≤ M)
    (hweak : ∀ g : Lp ℝ (ENNReal.conjExponent p) (radialMeasureOn n a b),
      Tendsto (fun k ↦ ∫ r, q_seq k r * g r ∂(radialMeasureOn n a b)) atTop
        (𝓝 (∫ r, q r * g r ∂(radialMeasureOn n a b)))) :
    Tendsto (fun k ↦ annulusFirstEig ha hab (q_seq k)) atTop (𝓝 (annulusFirstEig ha hab q)) := by
  let p' := ENNReal.conjExponent p
  have h1_le_conj : Fact (1 ≤ p') := ⟨ENNReal.HolderConjugate.one_le (p := p') (q := p)⟩
  let sqLp : AnnulusH10 a b → Lp ℝ p' (radialMeasureOn n a b) := fun v ↦
    (annulusSqLp_memLp (n := n) (p' := p') ha hab v).toLp
      (fun r ↦ annulusRep hab v r * annulusRep hab v r)
  have hsqLp_int : ∀ (q' : Lp ℝ p (radialMeasureOn n a b)) (v : AnnulusH10 a b),
      ∫ r, q' r * (annulusValL n a b ha hab v r * annulusValL n a b ha hab v r)
        ∂(radialMeasureOn n a b) = ∫ r, q' r * sqLp v r ∂(radialMeasureOn n a b) := fun q' v ↦
    MeasureTheory.integral_congr_ae (by
      filter_upwards [annulusRep_ae ha hab v,
        (annulusSqLp_memLp (n := n) (p' := p') ha hab v).coeFn_toLp] with r hr1 hr2
      dsimp [sqLp]; rw [← hr1, hr2])
  let u₀ := annulusGroundState ha hab q
  let u : ℕ → AnnulusH10 a b := fun k ↦ annulusGroundState ha hab (q_seq k)
  let P : ℕ → AnnulusH10 a b → ℝ := fun k v ↦
    ∫ r, q_seq k r * (annulusValL n a b ha hab v r * annulusValL n a b ha hab v r)
      ∂(radialMeasureOn n a b)
  let P₀ : AnnulusH10 a b → ℝ := fun v ↦
    ∫ r, q r * (annulusValL n a b ha hab v r * annulusValL n a b ha hab v r)
      ∂(radialMeasureOn n a b)
  have hP_u₀ : Tendsto (fun k ↦ P k u₀) atTop (𝓝 (P₀ u₀)) := by
    simpa only [P, P₀, hsqLp_int] using hweak (sqLp u₀)
  have hlam_up : ∃ B : ℝ, ∀ k, annulusFirstEig ha hab (q_seq k) ≤ B := by
    obtain ⟨B, hB⟩ := abs_bdd_of_tendsto hP_u₀
    refine ⟨annulusDirichletForm n a b u₀ u₀ + B, fun k ↦ ?_⟩
    have h1 := annulusFirstEig_mul_norm_annulusValL_sq_le ha hab (q_seq k) u₀
    rw [norm_annulusValL_annulusGroundState ha hab q, one_pow, mul_one, annulusForm_apply] at h1
    linarith [(abs_le.mp (hB k)).2]
  have hu_bd : ∃ C : ℝ, ∀ k, ‖u k‖ ≤ C := by
    obtain ⟨B, hB⟩ := hlam_up
    let Cdir : ℝ := 2 * (B + annulusFormBoundConst n a b p (1 / 2) M)
    have ha_pow : 0 < a ^ (n - 1) := pow_pos ha (n - 1)
    refine ⟨Real.sqrt ((a ^ (n - 1))⁻¹ * (max Cdir 0 + 1)), fun k ↦ ?_⟩
    have hdir := annulusDirichletForm_annulusGroundState_le ha hab (hbd k) (hB k)
    have hnsq := norm_sq_annulusH10_le_mul_dirichlet_add_mass (n := n) ha hab (u k)
    rw [norm_annulusValL_annulusGroundState ha hab (q_seq k), one_pow] at hnsq
    refine (Real.sqrt_sq (norm_nonneg _)).symm.trans_le (Real.sqrt_le_sqrt ?_)
    rw [inv_mul_eq_div, le_div_iff₀ ha_pow, mul_comm]; linarith [le_max_left Cdir 0]
  refine tendsto_rayleigh_of_weak (D := annulusDirichletForm n a b)
    (J := annulusValL n a b ha hab) (annulusDirichletForm_symm (n := n) (a := a) (b := b))
    (annulusDirichletForm_self_nonneg (n := n) (a := a) (b := b) ha.le)
    (isCompactOperator_annulusValL n a b ha hab) (norm_annulusValL_annulusGroundState ha hab q)
    (fun v ↦ by simpa only [annulusForm_apply] using
      annulusFirstEig_mul_norm_annulusValL_sq_le ha hab q v)
    (fun k v ↦ by simpa only [annulusForm_apply] using
      annulusFirstEig_mul_norm_annulusValL_sq_le ha hab (q_seq k) v)
    (fun k ↦ norm_annulusValL_annulusGroundState ha hab (q_seq k))
    (fun k ↦ annulusDirichletForm_add_pot_annulusGroundState ha hab (q_seq k))
    hP_u₀ (annulusDirichletForm_add_pot_annulusGroundState ha hab q) hu_bd fun φ w₀ hφ hw ↦ ?_
  simpa only [P, P₀, hsqLp_int] using tendsto_weak_potential_pair hbd hweak hφ
    (tendsto_annulusSqLp_of_tendsto_weakSpace (n := n) (p' := p') ha hab hw)

/-- Weak sequential continuity of `radialFirstEig` under `toWeakSpace` convergence in
`Lᵖ_w(0, b)`. -/
theorem tendsto_radialFirstEig_of_tendsto_weakSpace {n : ℕ} {b : ℝ} {p : ℝ≥0∞} (hn : 2 ≤ n)
    (hb : 0 < b) (hp : p ≠ ∞) (hpn : (n : ℝ) / 2 < p.toReal)
    {q_seq : ℕ → Lp ℝ p (radialMeasure n b)} {q : Lp ℝ p (radialMeasure n b)} :
    let _ : Fact (1 ≤ p) := fact_one_le_of_nat_div_two_lt hn hp hpn
    Tendsto (fun k ↦ toWeakSpace ℝ (Lp ℝ p (radialMeasure n b)) (q_seq k)) atTop
      (𝓝 (toWeakSpace ℝ (Lp ℝ p (radialMeasure n b)) q)) →
    Tendsto (fun k ↦ radialFirstEig hn hb hp hpn (q_seq k)) atTop
      (𝓝 (radialFirstEig hn hb hp hpn q)) := by
  intro _ hweak
  let _ : Fact (1 ≤ ENNReal.conjExponent p) :=
    ⟨ENNReal.HolderConjugate.one_le (p := ENNReal.conjExponent p) (q := p)⟩
  obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.mp hweak.isBounded_range_of_toWeakSpace
  refine tendsto_radialFirstEig_of_weak hn hb hp hpn (fun k ↦ hM _ ⟨k, rfl⟩) fun g ↦ ?_
  simpa only [Lp.toDual_apply, mul_comm (g _)] using
    (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hweak)
      (Lp.toDual ℝ (radialMeasure n b) (ENNReal.conjExponent p) p g)

/-- Weak sequential continuity of `annulusFirstEig` under `toWeakSpace` convergence in
`Lᵖ_w(a, b)`. -/
theorem tendsto_annulusFirstEig_of_tendsto_weakSpace {n : ℕ} {a b : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (ha : 0 < a) (hab : a < b)
    {q_seq : ℕ → Lp ℝ p (radialMeasureOn n a b)} {q : Lp ℝ p (radialMeasureOn n a b)}
    (hweak : Tendsto (fun k ↦ toWeakSpace ℝ (Lp ℝ p (radialMeasureOn n a b)) (q_seq k)) atTop
      (𝓝 (toWeakSpace ℝ (Lp ℝ p (radialMeasureOn n a b)) q))) :
    Tendsto (fun k ↦ annulusFirstEig ha hab (q_seq k)) atTop (𝓝 (annulusFirstEig ha hab q)) := by
  let _ : Fact (1 ≤ ENNReal.conjExponent p) :=
    ⟨ENNReal.HolderConjugate.one_le (p := ENNReal.conjExponent p) (q := p)⟩
  obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.mp hweak.isBounded_range_of_toWeakSpace
  refine tendsto_annulusFirstEig_of_weak ha hab (fun k ↦ hM _ ⟨k, rfl⟩) fun g ↦ ?_
  simpa only [Lp.toDual_apply, mul_comm (g _)] using
    (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hweak)
      (Lp.toDual ℝ (radialMeasureOn n a b) (ENNReal.conjExponent p) p g)

private def radialExtendByZeroLp {n : ℕ} {a b R : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (ha : 0 ≤ a) (hbR : b ≤ R) (g : Lp ℝ p (radialMeasureOn n a b)) :
    Lp ℝ p (radialMeasure n R) :=
  Lp.LpToLpOfMeasureLeSMul (c := 1) ENNReal.one_ne_top (by rw [one_smul, Measure.restrict_univ])
    (TauCeti.extendByZeroLpₗᵢ ℝ (radialMeasure n R) measurableSet_Ioo.nullMeasurableSet
      (Set.subset_univ _)
      (Lp.LpToLpOfMeasureLeSMul (c := 1) ENNReal.one_ne_top
        (by rw [one_smul, ← radialMeasureOn_eq_restrict_radialMeasure ha hbR]) g))

private lemma integral_mul_radialExtendByZeroLp {n : ℕ} {a b R : ℝ} {p : ℝ≥0∞}
    [Fact (1 ≤ p)] [Fact (1 ≤ ENNReal.conjExponent p)] (ha : 0 ≤ a) (hbR : b ≤ R)
    (q' : Lp ℝ p (radialMeasure n R))
    (g : Lp ℝ (ENNReal.conjExponent p) (radialMeasureOn n a b)) :
    ∫ r, q' r * radialExtendByZeroLp ha hbR g r ∂(radialMeasure n R) =
      ∫ r, radialRestrictLp ha hbR q' r * g r ∂(radialMeasureOn n a b) := by
  have hle1 : (radialMeasure n R).restrict (Ioo a b) ≤ (1 : ℝ≥0∞) • radialMeasureOn n a b := by
    rw [one_smul, ← radialMeasureOn_eq_restrict_radialMeasure ha hbR]
  have hle2 : radialMeasure n R ≤ (1 : ℝ≥0∞) • (radialMeasure n R).restrict Set.univ := by
    rw [one_smul, Measure.restrict_univ]
  set g₁ := Lp.LpToLpOfMeasureLeSMul ENNReal.one_ne_top hle1 g
  set g₂ := TauCeti.extendByZeroLpₗᵢ ℝ (radialMeasure n R)
    measurableSet_Ioo.nullMeasurableSet (Set.subset_univ _) g₁
  have hcoe2 : (g₂ : ℝ → ℝ) =ᵐ[radialMeasure n R] (Ioo a b).indicator (g₁ : ℝ → ℝ) := by
    simpa only [Measure.restrict_univ] using TauCeti.coeFn_extendByZeroLpₗᵢ ℝ
      (μ := radialMeasure n R) measurableSet_Ioo.nullMeasurableSet (Set.subset_univ _) g₁
  have hae_g : (radialExtendByZeroLp ha hbR g : ℝ → ℝ) =ᵐ[radialMeasure n R]
      (Ioo a b).indicator (g : ℝ → ℝ) := by
    filter_upwards [Lp.coeFn_LpToLpOfMeasureLeSMul ENNReal.one_ne_top hle2 g₂, hcoe2,
      (ae_restrict_iff' measurableSet_Ioo).mp
        (Lp.coeFn_LpToLpOfMeasureLeSMul ENNReal.one_ne_top hle1 g)] with r h3 h2 h1
    rw [show (radialExtendByZeroLp ha hbR g : ℝ → ℝ) r =
      (Lp.LpToLpOfMeasureLeSMul ENNReal.one_ne_top hle2 g₂ : ℝ → ℝ) r from rfl, h3, h2]
    by_cases hr : r ∈ Ioo a b
    · simp only [indicator_of_mem hr]; exact h1 hr
    · simp only [indicator_of_notMem hr]
  have hae : (fun r ↦ q' r * radialExtendByZeroLp ha hbR g r) =ᵐ[radialMeasure n R]
      (Ioo a b).indicator (fun r ↦ q' r * g r) := hae_g.mono fun r hr ↦ by
    dsimp only; rw [hr]; by_cases h : r ∈ Ioo a b <;> simp [h]
  rw [MeasureTheory.integral_congr_ae hae, MeasureTheory.integral_indicator measurableSet_Ioo,
    ← radialMeasureOn_eq_restrict_radialMeasure ha hbR]
  exact MeasureTheory.integral_congr_ae
    ((radialRestrictLp_ae ha hbR q').mono fun _ hr ↦ by dsimp only; rw [hr])

/-- Weak sequential continuity of restricted `radialFirstEig` when `q_k ⇀ q` on `(0, R)`. -/
theorem tendsto_radialFirstEig_restrict_of_weak {n : ℕ} {b R M : ℝ} {p : ℝ≥0∞} (hn : 2 ≤ n)
    (hb : 0 < b) (hbR : b ≤ R) (hp : p ≠ ∞) (hpn : (n : ℝ) / 2 < p.toReal)
    {q_seq : ℕ → Lp ℝ p (radialMeasure n R)} {q : Lp ℝ p (radialMeasure n R)}
    (hbd : ∀ k, ‖q_seq k‖ ≤ M)
    (hweak : ∀ g : Lp ℝ (ENNReal.conjExponent p) (radialMeasure n R),
      Tendsto (fun k ↦ ∫ r, q_seq k r * g r ∂(radialMeasure n R)) atTop
        (𝓝 (∫ r, q r * g r ∂(radialMeasure n R)))) :
    let _ : Fact (1 ≤ p) := fact_one_le_of_nat_div_two_lt hn hp hpn
    Tendsto (fun k ↦ radialFirstEig hn hb hp hpn (radialRestrictMeasure hbR (q_seq k))) atTop
      (𝓝 (radialFirstEig hn hb hp hpn (radialRestrictMeasure hbR q))) := by
  intro _
  let _ : Fact (1 ≤ ENNReal.conjExponent p) :=
    ⟨ENNReal.HolderConjugate.one_le (p := ENNReal.conjExponent p) (q := p)⟩
  refine tendsto_radialFirstEig_of_weak hn hb hp hpn
    (fun k ↦ (norm_radialRestrictMeasure_le hbR (q_seq k)).trans (hbd k)) fun g ↦ ?_
  have hL : ∀ k, ∫ r, q_seq k r * radialExtendByZeroLp (a := 0) (b := b) le_rfl hbR g r
      ∂(radialMeasure n R) =
      ∫ r, radialRestrictMeasure hbR (q_seq k) r * g r ∂(radialMeasure n b) := fun k ↦ by
    rw [radialRestrictMeasure_def]; exact integral_mul_radialExtendByZeroLp le_rfl hbR (q_seq k) g
  have hR : ∫ r, q r * radialExtendByZeroLp (a := 0) (b := b) le_rfl hbR g r
      ∂(radialMeasure n R) =
      ∫ r, radialRestrictMeasure hbR q r * g r ∂(radialMeasure n b) := by
    rw [radialRestrictMeasure_def]; exact integral_mul_radialExtendByZeroLp le_rfl hbR q g
  simpa only [hL, hR] using hweak (radialExtendByZeroLp (a := 0) (b := b) le_rfl hbR g)

/-- Weak sequential continuity of restricted `annulusFirstEig` when `q_k ⇀ q` on `(0, R)`. -/
theorem tendsto_annulusFirstEig_restrict_of_weak {n : ℕ} {a b R M : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (ha : 0 < a) (hab : a < b) (hbR : b ≤ R)
    {q_seq : ℕ → Lp ℝ p (radialMeasure n R)} {q : Lp ℝ p (radialMeasure n R)}
    (hbd : ∀ k, ‖q_seq k‖ ≤ M)
    (hweak : ∀ g : Lp ℝ (ENNReal.conjExponent p) (radialMeasure n R),
      Tendsto (fun k ↦ ∫ r, q_seq k r * g r ∂(radialMeasure n R)) atTop
        (𝓝 (∫ r, q r * g r ∂(radialMeasure n R)))) :
    Tendsto (fun k ↦ annulusFirstEig ha hab (radialRestrictLp ha.le hbR (q_seq k))) atTop
      (𝓝 (annulusFirstEig ha hab (radialRestrictLp ha.le hbR q))) := by
  let _ : Fact (1 ≤ ENNReal.conjExponent p) :=
    ⟨ENNReal.HolderConjugate.one_le (p := ENNReal.conjExponent p) (q := p)⟩
  refine tendsto_annulusFirstEig_of_weak ha hab
    (fun k ↦ (norm_radialRestrictLp_le ha.le hbR (q_seq k)).trans (hbd k)) fun g ↦ ?_
  simpa only [integral_mul_radialExtendByZeroLp ha.le hbR] using
    hweak (radialExtendByZeroLp ha.le hbR g)


end Papers.arxiv_2609_16481

end
