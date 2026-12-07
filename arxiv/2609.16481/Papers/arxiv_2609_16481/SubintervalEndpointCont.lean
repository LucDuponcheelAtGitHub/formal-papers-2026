module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Zhibo Cheng, Yuchao He, Sunan Wang, Yonghui Xia, "Finite inverse nodal problems for singular
weighted Sturm--Liouville equations: variational selection and spectral matching",
arXiv:2609.16481 (v2), https://arxiv.org/abs/2609.16481. Original paper copyright (c) 2026
the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Analysis.LocallyConvex.WeakSpace
public import Papers.arxiv_2609_16481.AnnulusSpaces
public import Papers.arxiv_2609_16481.RadialH10Deriv
public import Papers.arxiv_2609_16481.SubintervalGroundState
public import Papers.arxiv_2609_16481.SubintervalMonotonicity
public import Papers.arxiv_2609_16481.SubintervalSpaces
public import Papers.arxiv_2609_16481.SubintervalWeakCont

import PaperLib.Analysis.Variational.DirectMethod
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Analysis.Normed.Module.DoubleDual
import TauCeti.Analysis.Normed.Module.WeakSpace.EberleinSmulian
import TauCeti.Analysis.Normed.Module.WeakSpace.SeqCompact
import TauCeti.Analysis.Sobolev.W1p.CompactSupport
import TauCeti.Analysis.Sobolev.W1p.Extension
import TauCeti.Analysis.Sobolev.W1p.Interval.Trace
import TauCeti.Analysis.Sobolev.W1p.Restriction
import TauCeti.Analysis.Sobolev.W1p.Zero
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Endpoint Continuity of Principal Eigenvalues on Subintervals (`arXiv:2609.16481`)

Continuity of the principal Dirichlet eigenvalues `b ↦ radialFirstEig (q|_{0..b})` on $(0, R]$
and `(a, b) ↦ annulusFirstEig (q|_{a..b})` on `{0 < a < b ≤ R}` for fixed potential $q$
under standard Lean axioms, for Zhibo Cheng, Yuchao He, Sunan Wang, and Yonghui Xia, *Finite
inverse nodal problems for singular weighted Sturm--Liouville equations: variational selection and
spectral matching* (`arXiv:2609.16481v2`,
`radial_inverse_nodal260916.tex`).

## Main declarations

- `continuousOn_radialFirstEig_endpoint`
- `continuousOn_annulusFirstEig_endpoints`

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2609_16481

open Bornology Filter MeasureTheory Metric Set TopologicalSpace intervalIntegral
open scoped Distributions ENNReal Gradient InnerProductSpace NNReal Topology

attribute [local instance] TauCeti.W1p0.instNormedAddCommGroup TauCeti.W1p0.instInnerProductSpace

private lemma cutoff_delta_le {b₀ : ℝ} (hb₀ : 0 < b₀) (k : ℕ) :
    2 * (b₀ / (4 * (k + 2 : ℝ))) ≤ b₀ / 2 := by
  have hk : (2 : ℝ) ≤ (k : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) k]
  calc 2 * (b₀ / (4 * ((k : ℝ) + 2))) = (b₀ / 2) / ((k : ℝ) + 2) := by
        have : (k : ℝ) + 2 ≠ 0 := by linarith
        field_simp [this]; ring
    _ ≤ (b₀ / 2) / 2 := div_le_div_of_nonneg_left (half_pos hb₀).le two_pos hk
    _ ≤ b₀ / 2 := div_le_self (half_pos hb₀).le one_le_two

private lemma cutoff_eta_const {b₀ : ℝ} (hb₀ : 0 < b₀) (k : ℕ) {r : ℝ}
    (hr : r ∈ Metric.ball (0 : ℝ) (b₀ / 2)) :
    1 - Real.smoothTransition ((r - (b₀ - 2 * (b₀ / (4 * (k + 2 : ℝ))))) /
        (b₀ / (4 * (k + 2 : ℝ)))) =
      1 - Real.smoothTransition ((0 - (b₀ - 2 * (b₀ / (4 * (k + 2 : ℝ))))) /
        (b₀ / (4 * (k + 2 : ℝ)))) := by
  rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt] at hr
  have hδ : 0 < b₀ / (4 * (k + 2 : ℝ)) := div_pos hb₀ (by positivity)
  have hle := cutoff_delta_le hb₀ k
  rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr (by linarith [hr.2])) hδ.le),
    Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr (by linarith [hb₀])) hδ.le)]

private lemma radialCutoffSeq_tendsto {n : ℕ} {b₀ R : ℝ} (hn : 1 ≤ n) (hb₀ : b₀ ∈ Ioc 0 R)
    (W : RadialH10 n R) (hW_zero : ∀ r ∈ Icc b₀ R, radialRep n R hn W r = 0) :
    let δ : ℕ → ℝ := fun k ↦ b₀ / (4 * (k + 2 : ℝ))
    let η : ℕ → ℝ → ℝ := fun k r ↦ 1 - Real.smoothTransition ((r - (b₀ - 2 * δ k)) / δ k)
    let hη_cd : ∀ k, ContDiff ℝ (⊤ : ℕ∞) (η k) := fun _ ↦
      contDiff_const.sub (Real.smoothTransition.contDiff.comp
        ((contDiff_id.sub contDiff_const).div_const _))
    Tendsto (fun k ↦ radialCutoffMulL n R (η k) (hη_cd k) (half_pos hb₀.1)
      (fun _ hr ↦ cutoff_eta_const hb₀.1 k hr) W) atTop (𝓝 W) := by
  intro δ η hη_cd
  have hδ_pos : ∀ k, 0 < δ k := fun k ↦ div_pos hb₀.1 (by positivity)
  have hδ_le : ∀ k, 2 * δ k ≤ b₀ / 2 := cutoff_delta_le hb₀.1
  let W_seq : ℕ → RadialH10 n R := fun k ↦
    radialCutoffMulL n R (η k) (hη_cd k) (half_pos hb₀.1)
      (fun _ hr ↦ cutoff_eta_const hb₀.1 k hr) W
  have hδ_tend : Tendsto δ atTop (𝓝 0) := by
    simpa [δ, div_eq_mul_inv, mul_inv, mul_assoc] using (tendsto_const_nhds (x := b₀)).mul
      (((tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).inv_tendsto_atTop).mul_const
        (4 : ℝ)⁻¹)
  have hη_one : ∀ k r, r ≤ b₀ - 2 * δ k → η k r = 1 := fun k r hr ↦ by
    dsimp [η]; rw [Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hr) (hδ_pos k).le), sub_zero]
  have hη_zero : ∀ k r, b₀ - δ k ≤ r → η k r = 0 := fun k r hr ↦ by
    dsimp [η]; rw [Real.smoothTransition.one_of_one_le ((one_le_div (hδ_pos k)).mpr (by linarith)),
      sub_self]
  have hη_sub_bd : ∀ k r, |η k r - 1| ≤ 1 := fun k r ↦
    abs_le.mpr ⟨by linarith [Real.smoothTransition.le_one ((r - (b₀ - 2 * δ k)) / δ k)],
      by linarith [Real.smoothTransition.nonneg ((r - (b₀ - 2 * δ k)) / δ k)]⟩
  have tendsto_cutoff_sub : ∀ (F : Lp ℝ 2 (radialMeasure n R)),
      (∀ᵐ r ∂(radialMeasure n R), r < b₀ ∨ F r = 0) →
      Tendsto (fun k ↦ ∫ r, ((η k r - 1) * F r) ^ 2 ∂(radialMeasure n R)) atTop (𝓝 0) := by
    intro F hF0
    rw [show (0 : ℝ) = ∫ _ : ℝ, (0 : ℝ) ∂(radialMeasure n R) from by simp]
    refine tendsto_integral_of_dominated_convergence (fun r ↦ (F r) ^ 2) (fun k ↦ ?_)
      (((Lp.memLp F).integrable_sq).congr (ae_of_all _ fun r ↦ by simp))
      (fun k ↦ ae_of_all _ fun r ↦ ?_) ?_
    · exact (((((hη_cd k).continuous.sub continuous_const).aestronglyMeasurable).mul
        (Lp.aestronglyMeasurable F)).pow 2).congr (ae_of_all _ fun _ ↦ rfl)
    · rw [Real.norm_eq_abs, abs_sq, mul_pow]
      have h1 : (η k r - 1) ^ 2 ≤ 1 := by
        rw [← sq_abs]
        exact (pow_le_pow_left₀ (abs_nonneg _) (hη_sub_bd k r) 2).trans_eq (one_pow 2)
      exact mul_le_of_le_one_left (sq_nonneg _) h1
    · filter_upwards [hF0] with r hr
      rcases hr with hlt | hF
      · have hev : ∀ᶠ k in atTop, r ≤ b₀ - 2 * δ k :=
          ((hδ_tend.const_mul 2).const_sub b₀ |>.eventually
            (Ioi_mem_nhds (by simpa only [mul_zero, sub_zero] using hlt))).mono fun _ h ↦ h.le
        exact tendsto_const_nhds.congr' (hev.mono fun k hk ↦ by
          dsimp only; rw [hη_one k r hk, sub_self, zero_mul, zero_pow two_ne_zero])
      · simp [hF]
  obtain ⟨M₀, hM₀⟩ := isCompact_Icc (a := (0 : ℝ)) (b := 1).bddAbove_image
    ((@Real.smoothTransition.contDiff 1).continuous_deriv le_rfl).norm.continuousOn
  let M : ℝ := max M₀ 1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hdη_eq : ∀ k r, deriv (η k) r =
      -((δ k)⁻¹ * deriv Real.smoothTransition ((r - (b₀ - 2 * δ k)) / δ k)) := fun k r ↦ by
    have hlin : HasDerivAt (fun x ↦ (x - (b₀ - 2 * δ k)) / δ k) (δ k)⁻¹ r := by
      simpa using ((hasDerivAt_id r).sub_const (b₀ - 2 * δ k)).div_const (δ k)
    have hs := ((@Real.smoothTransition.contDiff 1).differentiable (by simp)
      ((r - (b₀ - 2 * δ k)) / δ k)).hasDerivAt
    have hcomp : HasDerivAt (Real.smoothTransition ∘ fun x ↦ (x - (b₀ - 2 * δ k)) / δ k)
        (deriv Real.smoothTransition ((r - (b₀ - 2 * δ k)) / δ k) * (δ k)⁻¹) r :=
      HasDerivAt.comp r hs hlin
    have hd : HasDerivAt (fun x ↦ 1 - Real.smoothTransition ((x - (b₀ - 2 * δ k)) / δ k))
        (0 - deriv Real.smoothTransition ((r - (b₀ - 2 * δ k)) / δ k) * (δ k)⁻¹) r :=
      (hasDerivAt_const r (1 : ℝ)).sub hcomp
    change deriv (fun x ↦ 1 - Real.smoothTransition ((x - (b₀ - 2 * δ k)) / δ k)) r = _
    rw [hd.deriv]; ring
  have hdη_zero : ∀ k r, r ∉ Icc (b₀ - 2 * δ k) (b₀ - δ k) → deriv (η k) r = 0 := fun k r hr ↦ by
    rcases not_and_or.mp hr with hr_lt | hr_gt
    · exact ((Filter.eventuallyEq_of_mem (Iio_mem_nhds (not_le.mp hr_lt)) fun s hs ↦
        hη_one k s hs.le).deriv_eq).trans (deriv_const r 1)
    · exact ((Filter.eventuallyEq_of_mem (Ioi_mem_nhds (not_le.mp hr_gt)) fun s hs ↦
        hη_zero k s hs.le).deriv_eq).trans (deriv_const r 0)
  have hdη_bd : ∀ k r, |deriv (η k) r| ≤ M / δ k := fun k r ↦ by
    by_cases hr : r ∈ Icc (b₀ - 2 * δ k) (b₀ - δ k)
    · have hx : (r - (b₀ - 2 * δ k)) / δ k ∈ Icc 0 1 :=
        ⟨div_nonneg (sub_nonneg.mpr hr.1) (hδ_pos k).le,
          (div_le_one (hδ_pos k)).mpr (by linarith [hr.2])⟩
      rw [hdη_eq, abs_neg, abs_mul, abs_inv, abs_of_pos (hδ_pos k)]
      exact (mul_le_mul_of_nonneg_left ((hM₀ ⟨_, hx, rfl⟩).trans (le_max_left _ _))
        (inv_nonneg.mpr (hδ_pos k).le)).trans_eq (div_eq_inv_mul _ _).symm
    · rw [hdη_zero k r hr, abs_zero]; exact div_nonneg hM_pos.le (hδ_pos k).le
  have hval_lim : Tendsto (fun k ↦ ‖radialValL n R hn (W_seq k - W)‖ ^ 2) atTop (𝓝 0) := by
    have hsq : ∀ k, ‖radialValL n R hn (W_seq k - W)‖ ^ 2 =
        ∫ r, ((η k r - 1) * radialValL n R hn W r) ^ 2 ∂(radialMeasure n R) := fun k ↦ by
      rw [← Lp.integral_norm_sq_eq_norm_sq]
      refine MeasureTheory.integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub (radialValL n R hn (W_seq k)) (radialValL n R hn W),
        radialValL_radialCutoffMulL_ae hn (η k) (hη_cd k) (half_pos hb₀.1)
          (fun _ hr ↦ cutoff_eta_const hb₀.1 k hr) W] with r hs hmul
      rw [map_sub, hs, Pi.sub_apply, hmul, Real.norm_eq_abs, sq_abs]
      exact congrArg (· ^ 2) (by ring)
    simp_rw [hsq]
    refine tendsto_cutoff_sub (radialValL n R hn W) ?_
    filter_upwards [ae_radialMeasure_iff.mpr (ae_of_all _ fun _ hr ↦ hr),
      (radialRep_ae_eq_radialValL (hn := hn) W).symm] with r hr hrep
    by_cases hrb : r < b₀
    · exact Or.inl hrb
    · exact Or.inr (hrep ▸ hW_zero r ⟨not_lt.mp hrb, hr.2.le⟩)
  let g := radialDerivL n R hn W
  have hg_mem_half : MemLp (g : ℝ → ℝ) 2 (volume.restrict (Ioo (b₀ / 2) b₀)) :=
    memLp_Ioo_of_radialMeasure (half_pos hb₀.1) hb₀.2 g
  have hg_int_half : IntegrableOn (fun s ↦ (g s) ^ 2) (Ioo (b₀ / 2) b₀) volume :=
    (hg_mem_half.integrable_sq).congr (ae_of_all _ fun s ↦ by simp)
  have hI_lim : Tendsto (fun k ↦ ∫ s in Ioo (b₀ / 2) b₀,
      (Ioo (b₀ - 2 * δ k) b₀).indicator (fun s ↦ (g s) ^ 2) s) atTop (𝓝 0) := by
    rw [show (0 : ℝ) = ∫ _ in Ioo (b₀ / 2) b₀, (0 : ℝ) from by simp]
    refine tendsto_integral_of_dominated_convergence (fun s ↦ (g s) ^ 2)
      (fun _ ↦ hg_int_half.aestronglyMeasurable.indicator measurableSet_Ioo) hg_int_half
      (fun _ ↦ ae_of_all _ fun s ↦ ?_) ?_
    · rw [Real.norm_eq_abs, abs_of_nonneg (indicator_nonneg (fun _ _ ↦ sq_nonneg _) _)]
      exact indicator_le_self' (fun _ _ ↦ sq_nonneg _) _
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      have hev : ∀ᶠ k in atTop, s ≤ b₀ - 2 * δ k :=
        ((hδ_tend.const_mul 2).const_sub b₀).eventually (Ioi_mem_nhds (by simpa using hs.2))
          |>.mono fun _ hk ↦ hk.le
      exact tendsto_const_nhds.congr' (hev.mono fun k hk ↦ by
        dsimp only
        rw [indicator_of_notMem (show s ∉ Ioo (b₀ - 2 * δ k) b₀ from fun h ↦ not_lt.mpr hk h.1)])
  have hderiv_1 : Tendsto (fun k ↦ ∫ r, ((η k r - 1) * g r) ^ 2 ∂(radialMeasure n R))
      atTop (𝓝 0) := by
    refine tendsto_cutoff_sub g ?_
    have hne_b : ∀ᵐ r : ℝ ∂volume, r ≠ b₀ := by rw [ae_iff]; simp [measure_singleton b₀]
    refine ae_radialMeasure_iff.mpr ?_
    filter_upwards [ae_hasDerivAt_radialRep (hn := hn) (R := R) W, hne_b] with r hd hrne hr
    rcases lt_or_gt_of_ne hrne with hlt | hgt
    · exact Or.inl hlt
    · right
      have h0 : radialRep n R hn W =ᶠ[𝓝 r] fun _ ↦ (0 : ℝ) :=
        Filter.eventuallyEq_of_mem (Ioo_mem_nhds hgt hr.2) fun s hs ↦
          hW_zero s ⟨hs.1.le, hs.2.le⟩
      exact (hd hr).unique ((hasDerivAt_const r 0).congr_of_eventuallyEq h0)
  have hint2 : ∀ k, Integrable (fun r ↦ (deriv (η k) r * radialValL n R hn W r) ^ 2)
      (radialMeasure n R) := fun k ↦ by
    refine (((Lp.memLp (radialValL n R hn W)).integrable_sq).const_mul ((M / δ k) ^ 2)).mono'
      ((((hη_cd k).continuous_deriv (by simp)).aestronglyMeasurable.mul
        (Lp.aestronglyMeasurable _)).pow 2) (ae_of_all _ fun r ↦ ?_)
    rw [Real.norm_eq_abs, abs_sq, mul_pow]
    exact mul_le_mul_of_nonneg_right
      ((sq_abs _).symm.trans_le (pow_le_pow_left₀ (abs_nonneg _) (hdη_bd k r) 2))
      (sq_nonneg (radialValL n R hn W r))
  have hderiv_2 : Tendsto (fun k ↦ ∫ r, (deriv (η k) r * radialValL n R hn W r) ^ 2
      ∂(radialMeasure n R)) atTop (𝓝 0) := by
    let C₀ : ℝ := 2 * b₀ ^ (n - 1) * M ^ 2
    refine squeeze_zero (fun k ↦ integral_nonneg fun _ ↦ sq_nonneg _) (fun k ↦ ?_)
      (by simpa [C₀] using hI_lim.const_mul C₀)
    have hsub_half : Ioo (b₀ - 2 * δ k) b₀ ⊆ Ioo (b₀ / 2) b₀ :=
      Ioo_subset_Ioo_left (by linarith [hδ_le k])
    have hmem_k : MemLp (g : ℝ → ℝ) 2 (volume.restrict (Ioo (b₀ - 2 * δ k) b₀)) :=
      hg_mem_half.mono_measure (Measure.restrict_mono hsub_half le_rfl)
    let I_k : ℝ := ∫ s in Ioo (b₀ / 2) b₀,
      (Ioo (b₀ - 2 * δ k) b₀).indicator (fun s ↦ (g s) ^ 2) s
    have hIk_eq : ∫ s in Ioo (b₀ - 2 * δ k) b₀, (g s) ^ 2 = I_k := by
      dsimp [I_k]; rw [MeasureTheory.integral_indicator measurableSet_Ioo,
        Measure.restrict_restrict measurableSet_Ioo, inter_eq_left.mpr hsub_half]
    have hrep_bd : ∀ r ∈ Icc (b₀ - 2 * δ k) (b₀ - δ k),
        (radialRep n R hn W r) ^ 2 ≤ 2 * δ k * I_k := fun r hr ↦ by
      have hr_pos : 0 < r := by linarith [hb₀.1, hδ_le k, hr.1]
      have hr_b₀ : r ≤ b₀ := by linarith [hr.2, hδ_pos k]
      have hftc : radialRep n R hn W r = - ∫ s in r..b₀, (g : ℝ → ℝ) s := by
        have h := integral_radialDerivL_eq_radialRep_sub (hn := hn) hr_pos hr_b₀ hb₀.2 W
        rw [hW_zero b₀ (left_mem_Icc.mpr hb₀.2), zero_sub] at h; linarith
      have hIoc_mem : IntegrableOn (fun s ↦ |(g : ℝ → ℝ) s|) (Ioc (b₀ - 2 * δ k) b₀) volume := by
        rw [IntegrableOn, Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
        exact (hmem_k.integrable one_le_two).norm
      have habs_le : |radialRep n R hn W r| ≤ ∫ s in Ioo (b₀ - 2 * δ k) b₀, |(g : ℝ → ℝ) s| := by
        rw [hftc, abs_neg, intervalIntegral.integral_of_le hr_b₀]
        calc |∫ s in Ioc r b₀, (g : ℝ → ℝ) s|
            ≤ ∫ s in Ioc r b₀, |(g : ℝ → ℝ) s| := by
              simpa only [Real.norm_eq_abs] using
                (MeasureTheory.norm_integral_le_integral_norm (f := fun s ↦ (g : ℝ → ℝ) s)
                  (μ := volume.restrict (Ioc r b₀)))
          _ ≤ ∫ s in Ioc (b₀ - 2 * δ k) b₀, |(g : ℝ → ℝ) s| :=
              setIntegral_mono_set hIoc_mem (ae_of_all _ fun _ ↦ abs_nonneg _)
                (Ioc_subset_Ioc_left hr.1).eventuallySubset
          _ = ∫ s in Ioo (b₀ - 2 * δ k) b₀, |(g : ℝ → ℝ) s| := by
              rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
      have hcs := sq_setIntegral_Ioo_abs_le (by linarith [hδ_pos k] : b₀ - 2 * δ k ≤ b₀) hmem_k
      rw [show b₀ - (b₀ - 2 * δ k) = 2 * δ k by ring, hIk_eq] at hcs
      calc (radialRep n R hn W r) ^ 2 = |radialRep n R hn W r| ^ 2 := (sq_abs _).symm
        _ ≤ (∫ s in Ioo (b₀ - 2 * δ k) b₀, |(g : ℝ → ℝ) s|) ^ 2 :=
            pow_le_pow_left₀ (abs_nonneg _) habs_le 2
        _ ≤ 2 * δ k * I_k := hcs
    let B_k : ℝ := b₀ ^ (n - 1) * ((M / δ k) ^ 2 * (2 * δ k * I_k))
    have hsub_Icc : Icc (b₀ - 2 * δ k) (b₀ - δ k) ⊆ Ioo 0 R := fun r hr ↦
      ⟨by linarith [hb₀.1, hδ_le k, hr.1], by linarith [hr.2, hδ_pos k, hb₀.2]⟩
    have hae_eq_rep : (fun r ↦ (deriv (η k) r * radialValL n R hn W r) ^ 2) =ᵐ[radialMeasure n R]
        fun r ↦ (deriv (η k) r * radialRep n R hn W r) ^ 2 :=
      (radialRep_ae_eq_radialValL (hn := hn) W).symm.mono fun r hr ↦ by dsimp only; rw [hr]
    rw [MeasureTheory.integral_congr_ae hae_eq_rep, integral_radialMeasure]
    have hint_Ioo : IntegrableOn
        (fun r ↦ r ^ (n - 1) * (deriv (η k) r * radialRep n R hn W r) ^ 2) (Ioo 0 R) volume := by
      simpa [smul_eq_mul] using (integrable_radialMeasureOn_iff le_rfl).mp
        ((hint2 k).congr hae_eq_rep)
    have hind_eq : EqOn (fun r ↦ r ^ (n - 1) • (deriv (η k) r * radialRep n R hn W r) ^ 2)
        ((Icc (b₀ - 2 * δ k) (b₀ - δ k)).indicator
          (fun r ↦ r ^ (n - 1) * (deriv (η k) r * radialRep n R hn W r) ^ 2)) (Ioo 0 R) := by
      intro r _
      by_cases hr : r ∈ Icc (b₀ - 2 * δ k) (b₀ - δ k) <;> simp [hr, hdη_zero k r, smul_eq_mul]
    rw [setIntegral_congr_fun measurableSet_Ioo hind_eq,
      MeasureTheory.integral_indicator measurableSet_Icc,
      Measure.restrict_restrict measurableSet_Icc, inter_eq_left.mpr hsub_Icc]
    have hle_const : ∫ r in Icc (b₀ - 2 * δ k) (b₀ - δ k),
          r ^ (n - 1) * (deriv (η k) r * radialRep n R hn W r) ^ 2 ≤
        ∫ _ in Icc (b₀ - 2 * δ k) (b₀ - δ k), B_k := by
      refine integral_mono_ae (hint_Ioo.mono_set hsub_Icc)
        (integrableOn_const (C := B_k) measure_Icc_lt_top.ne) ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with r hr
      have hr_pow : r ^ (n - 1) ≤ b₀ ^ (n - 1) :=
        pow_le_pow_left₀ (by linarith [hb₀.1, hδ_le k, hr.1]) (by linarith [hr.2, hδ_pos k]) _
      have hd_sq : (deriv (η k) r) ^ 2 ≤ (M / δ k) ^ 2 :=
        (sq_abs _).symm.trans_le (pow_le_pow_left₀ (abs_nonneg _) (hdη_bd k r) 2)
      rw [mul_pow]
      exact mul_le_mul hr_pow (mul_le_mul hd_sq (hrep_bd r hr) (sq_nonneg _)
          (pow_nonneg (div_nonneg hM_pos.le (hδ_pos k).le) 2))
        (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (pow_nonneg hb₀.1.le _)
    refine hle_const.trans_eq ?_
    rw [setIntegral_const, Measure.real_def, Real.volume_Icc,
      show (b₀ - δ k) - (b₀ - 2 * δ k) = δ k by ring,
      ENNReal.toReal_ofReal (hδ_pos k).le, smul_eq_mul]
    dsimp [B_k, C₀, I_k]; have hδ0 : δ k ≠ 0 := (hδ_pos k).ne'; field_simp [hδ0]
  have hderiv_lim : Tendsto (fun k ↦ ‖radialDerivL n R hn (W_seq k - W)‖ ^ 2) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ ↦ sq_nonneg _) (fun k ↦ ?_)
      (by simpa using (hderiv_1.const_mul 2).add (hderiv_2.const_mul 2))
    have hint1 : Integrable (fun r ↦ ((η k r - 1) * g r) ^ 2) (radialMeasure n R) := by
      refine (((Lp.memLp (radialDerivL n R hn W)).integrable_sq).const_mul 1).mono'
        ((((hη_cd k).continuous.sub continuous_const).aestronglyMeasurable.mul
          (Lp.aestronglyMeasurable _)).pow 2) (ae_of_all _ fun r ↦ ?_)
      rw [Real.norm_eq_abs, abs_sq, mul_pow, one_mul]
      have h1 : (η k r - 1) ^ 2 ≤ 1 := by
        rw [← sq_abs]
        exact (pow_le_pow_left₀ (abs_nonneg _) (hη_sub_bd k r) 2).trans_eq (one_pow 2)
      exact mul_le_of_le_one_left (sq_nonneg _) h1
    rw [← Lp.integral_norm_sq_eq_norm_sq, ← MeasureTheory.integral_const_mul,
      ← MeasureTheory.integral_const_mul,
      ← integral_add (hint1.const_mul 2) ((hint2 k).const_mul 2)]
    refine integral_mono_ae ((Lp.memLp _).integrable_norm_pow two_ne_zero)
      ((hint1.const_mul 2).add ((hint2 k).const_mul 2)) ?_
    filter_upwards [Lp.coeFn_sub (radialDerivL n R hn (W_seq k)) (radialDerivL n R hn W),
      radialDerivL_radialCutoffMulL_ae hn (η k) (hη_cd k) (half_pos hb₀.1)
        (fun _ hr ↦ cutoff_eta_const hb₀.1 k hr) W] with r hs hmul
    rw [map_sub, hs, Pi.sub_apply, hmul, Real.norm_eq_abs, sq_abs]
    have hle : ((η k r * g r + deriv (η k) r * radialValL n R hn W r) - g r) ^ 2 =
        ((η k r - 1) * g r + deriv (η k) r * radialValL n R hn W r) ^ 2 := by ring
    rw [hle]; nlinarith [sq_nonneg ((η k r - 1) * g r - deriv (η k) r * radialValL n R hn W r)]
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hsq_lim : Tendsto (fun k ↦ ‖W_seq k - W‖ ^ 2) atTop (𝓝 0) := by
    simp_rw [norm_sq_radialH10_eq_1d hn]
    simpa using tendsto_const_nhds.mul (hderiv_lim.add hval_lim)
  exact (hsq_lim.sqrt.congr fun k ↦ Real.sqrt_sq (norm_nonneg (W_seq k - W))).trans_eq
    (congrArg 𝓝 Real.sqrt_zero)

private lemma exists_ballExtendL_eq_of_support {n : ℕ} {b₁ R c : ℝ} (hn : 1 ≤ n)
    (hb₁R : b₁ ≤ R) (hcb : c < b₁) (W : RadialH10 n R)
    (hzero : ∀ᵐ x ∂volume.restrict (radialBall n R : Set (EuclideanSpace ℝ (Fin n))),
      c ≤ ‖x‖ → TauCeti.W1p.value ((W : TauCeti.W1p0 volume (radialBall n R) 2) :
        TauCeti.W1p volume (radialBall n R) 2) x = 0) :
    ∃ u₁ : RadialH10 n b₁, ballExtendL hn hb₁R u₁ = W := by
  let K : Set (EuclideanSpace ℝ (Fin n)) := Metric.closedBall 0 c
  have hK_sub : K ⊆ (radialBall n b₁ : Set (EuclideanSpace ℝ (Fin n))) := fun x hx ↦
    mem_radialBall_iff.mpr ((mem_closedBall_zero_iff.mp hx).trans_lt hcb)
  let w₁ : TauCeti.W1p volume (radialBall n b₁) 2 :=
    TauCeti.W1p.restrictL (radialBall_le_radialBall hb₁R)
      ((W : TauCeti.W1p0 volume (radialBall n R) 2) : TauCeti.W1p volume (radialBall n R) 2)
  have hw₁_w1p0 : w₁ ∈ TauCeti.w1p0Submodule volume (radialBall n b₁) 2 := by
    refine TauCeti.W1p.mem_w1p0Submodule_of_isCompact ENNReal.ofNat_ne_top
      (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) c) hK_sub ?_
    have hval_res := TauCeti.W1p.value_restrictL_ae (mu := volume) (p := 2)
      (radialBall_le_radialBall hb₁R)
      ((W : TauCeti.W1p0 volume (radialBall n R) 2) : TauCeti.W1p volume (radialBall n R) 2)
    have hzero_b₁ := ae_restrict_of_ae_restrict_of_subset
      (SetLike.coe_subset_coe.mpr (radialBall_le_radialBall hb₁R)) hzero
    filter_upwards [hval_res, hzero_b₁] with x hx1 hx2 hxK
    rw [hx1, hx2 (le_of_not_ge fun h ↦ hxK (mem_closedBall_zero_iff.mpr h))]
  have hw₁_rad : (⟨w₁, hw₁_w1p0⟩ : TauCeti.W1p0 volume (radialBall n b₁) 2) ∈
      radialH10Submodule n b₁ := by
    rw [radialH10Submodule_def, ClosedSubmodule.mem_comap, TauCeti.W1p0.valueL_apply,
      mem_radialLpSubspace_iff_exists_radial_ae hn]
    exact ⟨(radialValL n R hn W : ℝ → ℝ),
      (TauCeti.W1p.value_restrictL_ae (radialBall_le_radialBall hb₁R) _).trans
        (ae_restrict_of_ae_restrict_of_subset
          (SetLike.coe_subset_coe.mpr (radialBall_le_radialBall hb₁R))
          (radialValL_ae (hn := hn) W))⟩
  let u₁ : RadialH10 n b₁ := ⟨⟨w₁, hw₁_w1p0⟩, hw₁_rad⟩
  refine ⟨u₁, ?_⟩
  apply Subtype.ext; apply Subtype.ext; apply TauCeti.W1p.ext_value; apply Lp.ext
  have h1 : (TauCeti.W1p.value (((ballExtendL hn hb₁R u₁ : RadialH10 n R) :
      TauCeti.W1p0 volume (radialBall n R) 2) : TauCeti.W1p volume (radialBall n R) 2) :
      EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict (radialBall n R)]
      (radialBall n b₁ : Set (EuclideanSpace ℝ (Fin n))).indicator
        (TauCeti.W1p.value w₁) := by
    rw [coe_ballExtendL, TauCeti.W1p0.value_extendByZeroL]
    exact TauCeti.coeFn_extendByZeroLpₗᵢ ℝ (radialBall n b₁).isOpen.nullMeasurableSet
      (SetLike.coe_subset_coe.mpr (radialBall_le_radialBall hb₁R)) (TauCeti.W1p.value w₁)
  have h2 : ∀ᵐ x ∂volume.restrict (radialBall n b₁ : Set (EuclideanSpace ℝ (Fin n))),
      TauCeti.W1p.value w₁ x = TauCeti.W1p.value ((W : TauCeti.W1p0 volume (radialBall n R) 2) :
        TauCeti.W1p volume (radialBall n R) 2) x :=
    TauCeti.W1p.value_restrictL_ae (radialBall_le_radialBall hb₁R) _
  have h2' : ∀ᵐ x ∂volume.restrict (radialBall n R : Set (EuclideanSpace ℝ (Fin n))),
      x ∈ (radialBall n b₁ : Set (EuclideanSpace ℝ (Fin n))) →
      TauCeti.W1p.value w₁ x = TauCeti.W1p.value ((W : TauCeti.W1p0 volume (radialBall n R) 2) :
        TauCeti.W1p volume (radialBall n R) 2) x :=
    (ae_restrict_iff' (radialBall n R).isOpen.measurableSet).mpr <|
      (ae_restrict_iff' (radialBall n b₁).isOpen.measurableSet).mp h2 |>.mono fun x hx _ hxb ↦
        hx hxb
  filter_upwards [h1, h2', hzero] with x hx1 hx2 hx3
  rw [hx1]
  by_cases hxb : x ∈ (radialBall n b₁ : Set (EuclideanSpace ℝ (Fin n)))
  · rw [indicator_of_mem hxb, hx2 hxb]
  · have hge : c ≤ ‖x‖ := hcb.le.trans (le_of_not_gt (mt mem_radialBall_iff.mpr hxb))
    rw [indicator_of_notMem hxb, hx3 hge]

private lemma exists_lt_radialForm_div_lt {n : ℕ} {b₀ R L : ℝ} {p : ℝ≥0∞}
    (hn : 2 ≤ n) (hb₀ : b₀ ∈ Ioc 0 R) (hp : p ≠ ∞) (hpn : (n : ℝ) / 2 < p.toReal)
    (q : Lp ℝ p (radialMeasure n R)) (W : RadialH10 n R)
    (hW_norm : ‖radialValL n R (by omega) W‖ = 1)
    (hW_zero : ∀ r ∈ Icc b₀ R, radialRep n R (by omega) W r = 0)
    (hW_lt : radialForm hn (hb₀.1.trans_le hb₀.2) hp hpn q W W < L) :
    let _ : Fact (1 ≤ p) := fact_one_le_of_nat_div_two_lt hn hp hpn
    ∃ b₁ : ℝ, ∃ hb₁ : b₁ ∈ Ioo 0 b₀,
      radialFirstEig hn hb₁.1 hp hpn (radialRestrictMeasure (hb₁.2.le.trans hb₀.2) q) < L := by
  intro _
  have hR : 0 < R := hb₀.1.trans_le hb₀.2
  have hn1 : 1 ≤ n := by omega
  let δ : ℕ → ℝ := fun k ↦ b₀ / (4 * (k + 2 : ℝ))
  have hδ_pos : ∀ k, 0 < δ k := fun k ↦ div_pos hb₀.1 (by positivity)
  have hδ_le : ∀ k, 2 * δ k ≤ b₀ / 2 := cutoff_delta_le hb₀.1
  let η : ℕ → ℝ → ℝ := fun k r ↦ 1 - Real.smoothTransition ((r - (b₀ - 2 * δ k)) / δ k)
  have hη_cd : ∀ k, ContDiff ℝ (⊤ : ℕ∞) (η k) := fun k ↦
    contDiff_const.sub (Real.smoothTransition.contDiff.comp
      ((contDiff_id.sub contDiff_const).div_const _))
  have hη_zero : ∀ k r, b₀ - δ k ≤ r → η k r = 0 := fun k r hr ↦ by
    dsimp [η]; rw [Real.smoothTransition.one_of_one_le ((one_le_div (hδ_pos k)).mpr (by linarith)),
      sub_self]
  let W_seq : ℕ → RadialH10 n R := fun k ↦
    radialCutoffMulL n R (η k) (hη_cd k) (half_pos hb₀.1)
      (fun _ hr ↦ cutoff_eta_const hb₀.1 k hr) W
  have hW_lim : Tendsto W_seq atTop (𝓝 W) := radialCutoffSeq_tendsto hn1 hb₀ W hW_zero
  have hval_lim : Tendsto (fun k ↦ ‖radialValL n R hn1 (W_seq k)‖ ^ 2) atTop (𝓝 1) := by
    have h1 := (((radialValL n R hn1).continuous.tendsto W).comp hW_lim).norm.pow 2
    simpa [hW_norm] using h1
  have hform_lim : Tendsto (fun k ↦ radialForm hn hR hp hpn q (W_seq k) (W_seq k)) atTop
      (𝓝 (radialForm hn hR hp hpn q W W)) :=
    ((radialForm hn hR hp hpn q).continuous₂.tendsto (W, W)).comp (hW_lim.prodMk_nhds hW_lim)
  have hquo_lim : Tendsto (fun k ↦ radialForm hn hR hp hpn q (W_seq k) (W_seq k) /
      ‖radialValL n R hn1 (W_seq k)‖ ^ 2) atTop (𝓝 (radialForm hn hR hp hpn q W W)) := by
    have h1 := hform_lim.div hval_lim one_ne_zero; rwa [div_one] at h1
  obtain ⟨k, hval_pos, hk_lt⟩ :=
    ((hval_lim.eventually (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))).and
      (hquo_lim.eventually (Iio_mem_nhds hW_lt))).exists
  let b₁ : ℝ := b₀ - δ k / 2
  have hb₁ : b₁ ∈ Ioo 0 b₀ := by
    dsimp [b₁]; exact ⟨by linarith [hb₀.1, hδ_le k, hδ_pos k], by linarith [hδ_pos k]⟩
  have hb₁R : b₁ ≤ R := hb₁.2.le.trans hb₀.2
  have hcb : b₀ - δ k < b₁ := by dsimp [b₁]; linarith [hδ_pos k]
  obtain ⟨u₁, hu₁_ext⟩ := exists_ballExtendL_eq_of_support hn1 hb₁R hcb (W_seq k) (by
    filter_upwards [value_radialCutoffMulL_ae (η k) (hη_cd k) (half_pos hb₀.1)
      (fun _ hr ↦ cutoff_eta_const hb₀.1 k hr) W] with x hx hxge
    rw [hx, hη_zero k ‖x‖ hxge, zero_mul])
  refine ⟨b₁, hb₁, ?_⟩
  have hray := radialFirstEig_mul_norm_radialValL_sq_le hn hb₁.1 hp hpn
    (radialRestrictMeasure hb₁R q) u₁
  rw [← radialForm_ballExtendL hn hb₁.1 hb₁R hp hpn q u₁ u₁,
    ← norm_radialValL_ballExtendL hn1 hb₁R u₁, hu₁_ext] at hray
  exact ((le_div_iff₀ (by linarith)).mpr hray).trans_lt hk_lt


/-- Endpoint continuity of `b ↦ radialFirstEig (q|_{0..b})` on `Ioc 0 R` for fixed `q`. -/
theorem continuousOn_radialFirstEig_endpoint {n : ℕ} {R : ℝ} {p : ℝ≥0∞} (hn : 2 ≤ n) (hp : p ≠ ∞)
    (hpn : (n : ℝ) / 2 < p.toReal) (q : Lp ℝ p (radialMeasure n R)) :
    let _ : Fact (1 ≤ p) := fact_one_le_of_nat_div_two_lt hn hp hpn
    ContinuousOn (fun b ↦ if hb : b ∈ Ioc 0 R then
      radialFirstEig hn hb.1 hp hpn (radialRestrictMeasure hb.2 q) else 0) (Ioc 0 R) := by
  intro _
  let f : ℝ → ℝ := fun b ↦ if hb : b ∈ Ioc 0 R then
    radialFirstEig hn hb.1 hp hpn (radialRestrictMeasure hb.2 q) else 0
  have hf_eq : ∀ {b : ℝ} (hb : b ∈ Ioc 0 R),
      f b = radialFirstEig hn hb.1 hp hpn (radialRestrictMeasure hb.2 q) :=
    fun hb ↦ dite_eq_left hb
  intro b₀ hb₀
  have hR : 0 < R := hb₀.1.trans_le hb₀.2
  rw [Metric.continuousWithinAt_iff]; intro ε hε
  have hup_lt : ∃ δ₁ > 0, ∀ b ∈ Ioc 0 R, |b - b₀| < δ₁ → f b - f b₀ < ε := by
    let u₀ := ballGroundState hn hb₀.1 hp hpn (radialRestrictMeasure hb₀.2 q)
    let U₀ : RadialH10 n R := ballExtendL (by omega) hb₀.2 u₀
    have hU₀_norm : ‖radialValL n R (by omega) U₀‖ = 1 :=
      (norm_radialValL_ballExtendL (by omega) hb₀.2 u₀).trans
        (norm_radialValL_ballGroundState hn hb₀.1 hp hpn _)
    have hU₀_zero : ∀ r ∈ Icc b₀ R, radialRep n R (by omega) U₀ r = 0 := fun r hr ↦ by
      rw [show U₀ = ballExtendL (by omega) hb₀.2 u₀ from rfl,
        radialRep_ballExtendL (by omega) hb₀.1 hb₀.2 u₀]
      rcases eq_or_lt_of_le hr.1 with rfl | hlt
      · exact radialRep_R u₀
      · exact radialRep_of_notMem _ fun h ↦ hlt.not_ge h.2
    have hU₀_lt : radialForm hn hR hp hpn q U₀ U₀ < f b₀ + ε := by
      rw [show U₀ = ballExtendL (by omega) hb₀.2 u₀ from rfl,
        radialForm_ballExtendL hn hb₀.1 hb₀.2 hp hpn q u₀ u₀, hf_eq hb₀]
      have h := radialForm_ballGroundState hn hb₀.1 hp hpn (radialRestrictMeasure hb₀.2 q) u₀
      rw [real_inner_self_eq_norm_sq, norm_radialValL_ballGroundState hn hb₀.1 hp hpn _,
        one_pow, mul_one] at h; linarith
    obtain ⟨b₁, hb₁, hb₁_lt⟩ := exists_lt_radialForm_div_lt hn hb₀ hp hpn q U₀ hU₀_norm hU₀_zero
      hU₀_lt
    refine ⟨b₀ - b₁, sub_pos.mpr hb₁.2, fun b hb hdist ↦ ?_⟩
    rw [abs_lt] at hdist
    have hf_anti := radialFirstEig_strictAnti_right hn hb₁.1 (by linarith : b₁ < b) hb.2 hp hpn q
    rw [hf_eq hb]; linarith [hf_anti.trans hb₁_lt]
  have hlow_lt : ∃ δ₂ > 0, ∀ b ∈ Ioc 0 R, |b - b₀| < δ₂ → f b₀ - f b < ε := by
    by_contra hnot; push Not at hnot
    choose b hb_mem hdist hgap using fun k : ℕ ↦ hnot (1 / (k + 1 : ℝ)) (by positivity)
    have hb_tend : Tendsto b atTop (𝓝 b₀) := by
      rw [Metric.tendsto_atTop]; intro r hr; obtain ⟨N, hN⟩ := exists_nat_one_div_lt hr
      refine ⟨N, fun k hk ↦ (hdist k).trans_le ((one_div_le_one_div_of_le (by positivity)
        (by exact_mod_cast Nat.succ_le_succ hk)).trans hN.le)⟩
    let u_ext : ℕ → RadialH10 n R := fun k ↦ ballExtendL (by omega) (hb_mem k).2
      (ballGroundState hn (hb_mem k).1 hp hpn (radialRestrictMeasure (hb_mem k).2 q))
    have hu_norm : ∀ k, ‖radialValL n R (by omega) (u_ext k)‖ = 1 := fun k ↦
      (norm_radialValL_ballExtendL (by omega) (hb_mem k).2 _).trans
        (norm_radialValL_ballGroundState hn (hb_mem k).1 hp hpn _)
    have hu_form : ∀ k, radialForm hn hR hp hpn q (u_ext k) (u_ext k) = f (b k) := fun k ↦ by
      rw [hf_eq (hb_mem k), radialForm_ballExtendL hn (hb_mem k).1 (hb_mem k).2 hp hpn q]
      have h := radialForm_ballGroundState hn (hb_mem k).1 hp hpn
        (radialRestrictMeasure (hb_mem k).2 q)
        (ballGroundState hn (hb_mem k).1 hp hpn (radialRestrictMeasure (hb_mem k).2 q))
      rwa [real_inner_self_eq_norm_sq, norm_radialValL_ballGroundState, one_pow, mul_one] at h
    let Cdir : ℝ := 2 * (f b₀ + radialFormBoundConst n R p (1 / 2) ‖q‖)
    let C₀ : ℝ := Real.sqrt (sphereArea n * (max Cdir 0 + 1))
    have hu_bd : ∀ k, ‖u_ext k‖ ≤ C₀ := fun k ↦ by
      have hlow := radialForm_lower_bound hn hR hp hpn (le_refl ‖q‖) (u_ext k)
      rw [hu_form k, hu_norm k, one_pow, mul_one] at hlow
      have hdir : radialDirichletForm n R (u_ext k) (u_ext k) ≤ Cdir := by
        dsimp [Cdir]; linarith [hgap k]
      refine (Real.sqrt_sq (norm_nonneg _)).symm.trans_le (Real.sqrt_le_sqrt ?_)
      rw [norm_sq_radialH10_eq (hn := by omega), hu_norm k, one_pow]
      exact mul_le_mul_of_nonneg_left (by linarith [le_max_left Cdir 0]) (sphereArea_nonneg n)
    obtain ⟨W, φ, hφ_mono, hw_lim⟩ := TauCeti.tendsto_subseq_toWeakSpace_of_isCompact_closure
      (TauCeti.isCompact_closure_toWeakSpace_of_isBounded (𝕜 := ℝ)
        TauCeti.surjective_inclusionInDoubleDual_of_innerProductSpace
        (isBounded_closedBall (x := (0 : RadialH10 n R)) (r := C₀)))
      (u := u_ext) fun k ↦ by simpa [Metric.mem_closedBall, dist_zero_right] using hu_bd k
    have hW_norm : ‖radialValL n R (by omega) W‖ = 1 := tendsto_nhds_unique
      (tendsto_compact_of_weakSpace (isCompactOperator_radialValL n R (by omega))
        (fun i ↦ hu_bd (φ i)) hw_lim).norm (by simp [hu_norm])
    have h1_le_conj : Fact (1 ≤ ENNReal.conjExponent p) :=
      ⟨ENNReal.HolderConjugate.one_le (p := ENNReal.conjExponent p) (q := p)⟩
    have hpot_lim : Tendsto (fun i ↦ ∫ r, q r * (radialValL n R (by omega) (u_ext (φ i)) r *
        radialValL n R (by omega) (u_ext (φ i)) r) ∂(radialMeasure n R)) atTop
        (𝓝 (∫ r, q r * (radialValL n R (by omega) W r * radialValL n R (by omega) W r)
          ∂(radialMeasure n R))) := by
      simp_rw [radialSqLp_integral_eq hn hR hp hpn q]
      exact tendsto_weak_potential_pair (μ := radialMeasure n R) (q_seq := fun _ ↦ q)
        (fun _ ↦ le_rfl) (fun _ ↦ tendsto_const_nhds) strictMono_id
        (tendsto_radialSqLp_of_tendsto_weakSpace hn hR hp hpn (fun i ↦ hu_bd (φ i)) hw_lim)
    have hW_form_le : radialForm hn hR hp hpn q W W ≤ f b₀ - ε := by
      rw [radialForm_apply hn hR hp hpn q W W]
      refine weak_limit_form_le (D := radialDirichletForm n R) radialDirichletForm_symm
        radialDirichletForm_self_nonneg hw_lim hpot_lim fun i ↦ ?_
      rw [← radialForm_apply hn hR hp hpn q, hu_form (φ i)]; linarith [hgap (φ i)]
    have hW_zero_gt : ∀ r ∈ Ioc b₀ R, radialRep n R (by omega) W r = 0 := fun r hr ↦ by
      have h_ev : ∀ᶠ i in atTop, radialRep n R (by omega) (u_ext (φ i)) r = 0 := by
        filter_upwards [(hb_tend.comp hφ_mono.tendsto_atTop).eventually (Iio_mem_nhds hr.1)]
          with i hi
        rw [radialRep_ballExtendL (by omega) (hb_mem (φ i)).1 (hb_mem (φ i)).2]
        exact radialRep_of_notMem _ fun h ↦ hi.not_ge h.2
      exact tendsto_nhds_unique (tendsto_radialRep_of_tendsto_weakSpace hw_lim
        ⟨hb₀.1.trans hr.1, hr.2⟩) (tendsto_const_nhds.congr' (h_ev.mono fun _ h ↦ h.symm))
    have hW_zero : ∀ r ∈ Icc b₀ R, radialRep n R (by omega) W r = 0 := fun r hr ↦ by
      rcases eq_or_lt_of_le hr.1 with rfl | hgt
      · rcases eq_or_lt_of_le hb₀.2 with rfl | hbR
        · exact radialRep_R W
        · let seq : ℕ → ℝ := fun m ↦ b₀ + min ((R - b₀) / 2) (((m : ℝ) + 1)⁻¹)
          have hm_pos : ∀ m : ℕ, (0 : ℝ) < min ((R - b₀) / 2) (((m : ℝ) + 1)⁻¹) := fun m ↦
            lt_min (half_pos (sub_pos.mpr hbR)) (inv_pos.mpr (by positivity))
          have hmem : ∀ m, seq m ∈ Ioc 0 R := fun m ↦
            ⟨by linarith [hb₀.1, hm_pos m],
              by linarith [min_le_left ((R - b₀) / 2) (((m : ℝ) + 1)⁻¹)]⟩
          have ht : Tendsto seq atTop (𝓝[Ioc 0 R] b₀) := by
            rw [tendsto_nhdsWithin_iff]
            refine ⟨?_, Eventually.of_forall hmem⟩
            have hmin : Tendsto (fun m : ℕ ↦ min ((R - b₀) / 2) (((m : ℝ) + 1)⁻¹)) atTop
                (𝓝 0) :=
              tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
                (tendsto_add_atTop_iff_nat 1 |>.mpr tendsto_inv_atTop_nhds_zero_nat)
                (fun m ↦ (hm_pos m).le) (fun m ↦ (min_le_right _ _).trans_eq (by push_cast; rfl))
            simpa [seq] using tendsto_const_nhds.add hmin
          have hlim := ((continuousOn_radialRep (hn := by omega) W b₀ hb₀).tendsto).comp ht
          refine tendsto_nhds_unique hlim (tendsto_const_nhds.congr fun m ↦ ?_)
          exact (hW_zero_gt (seq m) ⟨by linarith [hm_pos m], (hmem m).2⟩).symm
      · exact hW_zero_gt r ⟨hgt, hr.2⟩
    obtain ⟨b₁, hb₁, hb₁_lt⟩ := exists_lt_radialForm_div_lt hn hb₀ hp hpn q W hW_norm hW_zero
      (lt_of_le_of_lt hW_form_le (sub_lt_self _ hε))
    have hcontra := radialFirstEig_strictAnti_right hn hb₁.1 hb₁.2 hb₀.2 hp hpn q
    rw [hf_eq hb₀] at hb₁_lt; linarith
  obtain ⟨δ₁, hδ₁, h1⟩ := hup_lt; obtain ⟨δ₂, hδ₂, h2⟩ := hlow_lt
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun b hb hdist ↦ ?_⟩
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith [h2 b hb (hdist.trans_le (min_le_right _ _))],
    by linarith [h1 b hb (hdist.trans_le (min_le_left _ _))]⟩

private lemma annulusRep_tendsto_of_tendsto_weakSpace {a b : ℝ} (ha : 0 < a) (hab : a < b)
    {u : ℕ → AnnulusH10 a b} {w₀ : AnnulusH10 a b}
    (hw : Tendsto (fun i ↦ toWeakSpace ℝ (AnnulusH10 a b) (u i)) atTop
      (𝓝 (toWeakSpace ℝ (AnnulusH10 a b) w₀))) (r : ℝ) :
    Tendsto (fun i ↦ annulusRep hab (u i) r) atTop (𝓝 (annulusRep hab w₀ r)) := by
  by_cases hr : r ∈ Ioc 0 b
  · have h1 := tendsto_radialRep_of_tendsto_weakSpace (hn := le_rfl)
      (u := fun i ↦ annulusExtendL le_rfl ha hab le_rfl (u i))
      (u₀ := annulusExtendL le_rfl ha hab le_rfl w₀)
      (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mpr fun f ↦
        (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hw)
          (f.comp (annulusExtendL le_rfl ha hab le_rfl))) hr
    simpa [radialRep_annulusExtendL le_rfl ha hab le_rfl] using h1
  · rcases le_or_gt r 0 with hr0 | hr0
    · simp [annulusRep_eq_zero_of_le hab _ (hr0.trans ha.le)]
    · simp [annulusRep_eq_zero_of_ge hab _ (le_of_not_gt fun hrb ↦ hr ⟨hr0, hrb.le⟩)]

private lemma annulus_testFunc_extendByZeroL_eq {a₀ b₀ c₁ c₂ : ℝ} (hc₁ : a₀ < c₁) (hc₂ : c₂ < b₀)
    (φ : 𝓓((⟨Ioo a₀ b₀, isOpen_Ioo⟩ : Opens ℝ), ℝ))
    (hK_c : ∀ r ∈ tsupport (φ : ℝ → ℝ), r ∈ Ioo c₁ c₂) :
    let φc : 𝓓((⟨Ioo c₁ c₂, isOpen_Ioo⟩ : Opens ℝ), ℝ) :=
      ⟨φ, φ.contDiff, φ.hasCompactSupport, hK_c⟩
    let vc : AnnulusH10 c₁ c₂ := ⟨TauCeti.W1p.ofTestFunctionₗ volume ⟨Ioo c₁ c₂, isOpen_Ioo⟩ 2 φc,
      TauCeti.W1p.ofTestFunctionₗ_mem_w1p0Submodule φc⟩
    let v₀ : AnnulusH10 a₀ b₀ := ⟨TauCeti.W1p.ofTestFunctionₗ volume ⟨Ioo a₀ b₀, isOpen_Ioo⟩ 2 φ,
      TauCeti.W1p.ofTestFunctionₗ_mem_w1p0Submodule φ⟩
    TauCeti.W1p0.extendByZeroL (Ioo_subset_Ioo hc₁.le hc₂.le :
      (⟨Ioo c₁ c₂, isOpen_Ioo⟩ : Opens ℝ) ≤ ⟨Ioo a₀ b₀, isOpen_Ioo⟩) vc = v₀ := by
  intro φc vc v₀
  let hsub : (⟨Ioo c₁ c₂, isOpen_Ioo⟩ : Opens ℝ) ≤ ⟨Ioo a₀ b₀, isOpen_Ioo⟩ :=
    Ioo_subset_Ioo hc₁.le hc₂.le
  apply Subtype.ext; apply TauCeti.W1p.ext_value; apply Lp.ext
  have h1 := annulus_extendByZeroL_ae_value hsub vc
  have hvc_ae := (ae_restrict_iff' measurableSet_Ioo).mp
    (TauCeti.W1p.value_ofTestFunctionₗ_ae (mu := volume) (Omega := ⟨Ioo c₁ c₂, isOpen_Ioo⟩)
      (p := 2) φc)
  filter_upwards [h1, (ae_restrict_iff' measurableSet_Ioo).mpr
    (hvc_ae.mono fun r hr _ hmem ↦ hr hmem),
    TauCeti.W1p.value_ofTestFunctionₗ_ae (mu := volume) (Omega := ⟨Ioo a₀ b₀, isOpen_Ioo⟩)
      (p := 2) φ] with r hr1 hrvc hrv0
  change TauCeti.W1p.value ((TauCeti.W1p0.extendByZeroL hsub vc : AnnulusH10 a₀ b₀) :
    TauCeti.W1p volume ⟨Ioo a₀ b₀, isOpen_Ioo⟩ 2) r =
    TauCeti.W1p.value (v₀ : TauCeti.W1p volume ⟨Ioo a₀ b₀, isOpen_Ioo⟩ 2) r
  rw [hr1, hrv0]
  by_cases hmem : r ∈ Ioo c₁ c₂
  · rw [indicator_of_mem hmem, hrvc hmem]; rfl
  · rw [indicator_of_notMem hmem, image_eq_zero_of_notMem_tsupport fun h ↦ hmem (hK_c r h)]

private lemma exists_testFunc_annulus_close {n : ℕ} {a₀ b₀ R ε : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (ha₀ : 0 < a₀) (hab₀ : a₀ < b₀) (hb₀R : b₀ ≤ R) (hε : 0 < ε)
    (q : Lp ℝ p (radialMeasure n R)) :
    ∃ (c₁ c₂ : ℝ) (hc₁ : a₀ < c₁) (hc₁₂ : c₁ < c₂) (hc₂ : c₂ < b₀) (ψ : AnnulusH10 c₁ c₂),
      ‖annulusValL n c₁ c₂ (ha₀.trans hc₁) hc₁₂ ψ‖ = 1 ∧
      annulusForm (ha₀.trans hc₁) hc₁₂
        (radialRestrictLp (ha₀.trans hc₁).le (hc₂.le.trans hb₀R) q) ψ ψ <
        annulusFirstEig ha₀ hab₀ (radialRestrictLp ha₀.le hb₀R q) + ε := by
  classical
  let q₀ := radialRestrictLp ha₀.le hb₀R q
  let u₀ := annulusGroundState ha₀ hab₀ q₀
  have hu₀_norm : ‖annulusValL n a₀ b₀ ha₀ hab₀ u₀‖ = 1 :=
    norm_annulusValL_annulusGroundState ha₀ hab₀ q₀
  have hu₀_form : annulusForm ha₀ hab₀ q₀ u₀ u₀ = annulusFirstEig ha₀ hab₀ q₀ := by
    have h := annulusForm_annulusGroundState ha₀ hab₀ q₀ u₀
    rwa [real_inner_self_eq_norm_sq, hu₀_norm, one_pow, mul_one] at h
  let F : AnnulusH10 a₀ b₀ → ℝ := fun v ↦
    annulusForm ha₀ hab₀ q₀ v v / ‖annulusValL n a₀ b₀ ha₀ hab₀ v‖ ^ 2
  have hF_cont : ContinuousAt F u₀ := ContinuousAt.div
    ((annulusForm ha₀ hab₀ q₀).continuous₂.continuousAt.comp
      (continuous_id.prodMk continuous_id).continuousAt)
    (((annulusValL n a₀ b₀ ha₀ hab₀).continuous.norm.pow 2).continuousAt)
    (by rw [hu₀_norm]; norm_num)
  have hFu₀ : F u₀ < annulusFirstEig ha₀ hab₀ q₀ + ε := by
    dsimp [F]; rw [hu₀_form, hu₀_norm, one_pow, div_one]; linarith
  have hNu₀ : 0 < ‖annulusValL n a₀ b₀ ha₀ hab₀ u₀‖ := by rw [hu₀_norm]; exact zero_lt_one
  have hmem_nhds : {v : AnnulusH10 a₀ b₀ |
      F v < annulusFirstEig ha₀ hab₀ q₀ + ε ∧
      0 < ‖annulusValL n a₀ b₀ ha₀ hab₀ v‖} ∈ 𝓝 u₀ :=
    (hF_cont.eventually (Iio_mem_nhds hFu₀)).and
      ((annulusValL n a₀ b₀ ha₀ hab₀).continuous.norm.continuousAt.eventually
        (Ioi_mem_nhds hNu₀))
  have hdense : DenseRange (fun φ : 𝓓((⟨Ioo a₀ b₀, isOpen_Ioo⟩ : Opens ℝ), ℝ) ↦
      (⟨TauCeti.W1p.ofTestFunctionₗ volume ⟨Ioo a₀ b₀, isOpen_Ioo⟩ 2 φ,
        TauCeti.W1p.ofTestFunctionₗ_mem_w1p0Submodule φ⟩ : AnnulusH10 a₀ b₀)) := by
    intro u; rw [closure_subtype]
    have himg : ((↑) : AnnulusH10 a₀ b₀ → TauCeti.W1p volume ⟨Ioo a₀ b₀, isOpen_Ioo⟩ 2) ''
        Set.range (fun φ : 𝓓((⟨Ioo a₀ b₀, isOpen_Ioo⟩ : Opens ℝ), ℝ) ↦
          (⟨TauCeti.W1p.ofTestFunctionₗ volume ⟨Ioo a₀ b₀, isOpen_Ioo⟩ 2 φ,
            TauCeti.W1p.ofTestFunctionₗ_mem_w1p0Submodule φ⟩ : AnnulusH10 a₀ b₀)) =
        Set.range (TauCeti.W1p.ofTestFunctionₗ volume ⟨Ioo a₀ b₀, isOpen_Ioo⟩ 2) := by
      ext w; simp
    rw [himg, ← TauCeti.coe_w1p0Submodule]; exact u.2
  obtain ⟨φ, hφ_lt, hφ_pos⟩ := hdense.mem_nhds hmem_nhds
  let K : Set ℝ := tsupport (φ : ℝ → ℝ)
  have hK_cpt : IsCompact K := φ.hasCompactSupport
  have hK_sub : K ⊆ Ioo a₀ b₀ := φ.tsupport_subset
  let c₁ : ℝ := if K.Nonempty then (a₀ + sInf K) / 2 else a₀ + (b₀ - a₀) / 3
  let c₂ : ℝ := if K.Nonempty then (sSup K + b₀) / 2 else a₀ + 2 * (b₀ - a₀) / 3
  have hK_c : ∀ r ∈ K, r ∈ Ioo c₁ c₂ := fun r hr ↦ by
    have hne : K.Nonempty := ⟨r, hr⟩
    rw [show c₁ = (a₀ + sInf K) / 2 from ite_eq_left_iff.mpr fun h ↦ absurd hne h,
      show c₂ = (sSup K + b₀) / 2 from ite_eq_left_iff.mpr fun h ↦ absurd hne h]
    exact ⟨by linarith [(hK_sub (hK_cpt.isClosed.csInf_mem hne hK_cpt.bddBelow)).1,
        csInf_le hK_cpt.bddBelow hr],
      by linarith [(hK_sub (hK_cpt.isClosed.csSup_mem hne hK_cpt.bddAbove)).2,
        le_csSup hK_cpt.bddAbove hr]⟩
  have hc₁ : a₀ < c₁ := by
    by_cases hne : K.Nonempty
    · rw [show c₁ = (a₀ + sInf K) / 2 from ite_eq_left_iff.mpr fun h ↦ absurd hne h]
      linarith [(hK_sub (hK_cpt.isClosed.csInf_mem hne hK_cpt.bddBelow)).1]
    · rw [show c₁ = a₀ + (b₀ - a₀) / 3 from ite_eq_right_iff.mpr fun h ↦ absurd h hne]; linarith
  have hc₂ : c₂ < b₀ := by
    by_cases hne : K.Nonempty
    · rw [show c₂ = (sSup K + b₀) / 2 from ite_eq_left_iff.mpr fun h ↦ absurd hne h]
      linarith [(hK_sub (hK_cpt.isClosed.csSup_mem hne hK_cpt.bddAbove)).2]
    · rw [show c₂ = a₀ + 2 * (b₀ - a₀) / 3 from ite_eq_right_iff.mpr fun h ↦ absurd h hne]
      linarith
  have hc₁₂ : c₁ < c₂ := by
    by_cases hne : K.Nonempty
    · obtain ⟨r, hr⟩ := hne; exact (hK_c r hr).1.trans (hK_c r hr).2
    · rw [show c₁ = a₀ + (b₀ - a₀) / 3 from ite_eq_right_iff.mpr fun h ↦ absurd h hne,
        show c₂ = a₀ + 2 * (b₀ - a₀) / 3 from ite_eq_right_iff.mpr fun h ↦ absurd h hne]; linarith
  let φc : 𝓓((⟨Ioo c₁ c₂, isOpen_Ioo⟩ : Opens ℝ), ℝ) :=
    ⟨φ, φ.contDiff, φ.hasCompactSupport, fun r hr ↦ hK_c r hr⟩
  let vc : AnnulusH10 c₁ c₂ := ⟨TauCeti.W1p.ofTestFunctionₗ volume ⟨Ioo c₁ c₂, isOpen_Ioo⟩ 2 φc,
    TauCeti.W1p.ofTestFunctionₗ_mem_w1p0Submodule φc⟩
  let v₀ : AnnulusH10 a₀ b₀ := ⟨TauCeti.W1p.ofTestFunctionₗ volume ⟨Ioo a₀ b₀, isOpen_Ioo⟩ 2 φ,
    TauCeti.W1p.ofTestFunctionₗ_mem_w1p0Submodule φ⟩
  have hext : TauCeti.W1p0.extendByZeroL (Ioo_subset_Ioo hc₁.le hc₂.le :
      (⟨Ioo c₁ c₂, isOpen_Ioo⟩ : Opens ℝ) ≤ ⟨Ioo a₀ b₀, isOpen_Ioo⟩) vc = v₀ :=
    annulus_testFunc_extendByZeroL_eq hc₁ hc₂ φ hK_c
  have hvc_norm : ‖annulusValL n c₁ c₂ (ha₀.trans hc₁) hc₁₂ vc‖ =
      ‖annulusValL n a₀ b₀ ha₀ hab₀ v₀‖ := by
    rw [← norm_annulusValL_extendByZeroL ha₀ hc₁.le hc₁₂ hc₂.le vc, hext]
  have hvc_form : annulusForm (ha₀.trans hc₁) hc₁₂
      (radialRestrictLp (ha₀.trans hc₁).le (hc₂.le.trans hb₀R) q) vc vc =
      annulusForm ha₀ hab₀ q₀ v₀ v₀ :=
    (annulus_extendByZeroL_form (ha₀.trans hc₁) ha₀ hc₁.le hc₁₂ hc₂.le hab₀
      (hc₂.le.trans hb₀R) hb₀R q vc v₀ hext.symm).symm
  let c_sc : ℝ := ‖annulusValL n c₁ c₂ (ha₀.trans hc₁) hc₁₂ vc‖⁻¹
  have hvc_pos : 0 < ‖annulusValL n c₁ c₂ (ha₀.trans hc₁) hc₁₂ vc‖ := by
    rw [hvc_norm]; exact hφ_pos
  let ψ : AnnulusH10 c₁ c₂ := c_sc • vc
  have hψ_norm : ‖annulusValL n c₁ c₂ (ha₀.trans hc₁) hc₁₂ ψ‖ = 1 := by
    rw [show ψ = c_sc • vc from rfl, map_smul, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hvc_pos), inv_mul_cancel₀ hvc_pos.ne']
  refine ⟨c₁, c₂, hc₁, hc₁₂, hc₂, ψ, hψ_norm, ?_⟩
  have hq_eq : annulusForm (ha₀.trans hc₁) hc₁₂
      (radialRestrictLp (ha₀.trans hc₁).le (hc₂.le.trans hb₀R) q) ψ ψ = F v₀ := by
    let Q := annulusForm (ha₀.trans hc₁) hc₁₂
      (radialRestrictLp (ha₀.trans hc₁).le (hc₂.le.trans hb₀R) q)
    have hsm : Q (c_sc • vc) (c_sc • vc) = c_sc * c_sc * Q vc vc := by
      simp only [map_smul, smul_apply, smul_eq_mul]; ring
    have hce : c_sc = ‖annulusValL n a₀ b₀ ha₀ hab₀ v₀‖⁻¹ := by simp [c_sc, hvc_norm]
    have hqf : Q vc vc = annulusForm ha₀ hab₀ q₀ v₀ v₀ := hvc_form
    change Q (c_sc • vc) (c_sc • vc) = _
    rw [hsm, hqf, hce]
    change _ = annulusForm ha₀ hab₀ q₀ v₀ v₀ / ‖annulusValL n a₀ b₀ ha₀ hab₀ v₀‖ ^ 2
    ring
  exact hq_eq.symm ▸ hφ_lt

private lemma annulus_extendByZeroL_groundState_form {n : ℕ} {a b δ R : ℝ} {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (ha : 0 < a) (hδ : 0 < δ) (hδa : δ ≤ a) (hab : a < b) (hbR : b ≤ R)
    (hδR : δ < R) (q : Lp ℝ p (radialMeasure n R)) :
    let u := annulusGroundState ha hab (radialRestrictLp ha.le hbR q)
    let u_ext : AnnulusH10 δ R := TauCeti.W1p0.extendByZeroL (Ioo_subset_Ioo hδa hbR :
      (⟨Ioo a b, isOpen_Ioo⟩ : Opens ℝ) ≤ ⟨Ioo δ R, isOpen_Ioo⟩) u
    annulusForm hδ hδR (radialRestrictLp hδ.le (le_refl R) q) u_ext u_ext =
      annulusFirstEig ha hab (radialRestrictLp ha.le hbR q) := by
  intro u u_ext
  rw [annulus_extendByZeroL_form ha hδ hδa hab hbR hδR hbR (le_refl R) q u u_ext rfl]
  have h := annulusForm_annulusGroundState ha hab (radialRestrictLp ha.le hbR q) u
  rwa [real_inner_self_eq_norm_sq, norm_annulusValL_annulusGroundState, one_pow, mul_one] at h

private lemma annulus_norm_le_of_form_le {n : ℕ} {δ R L : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hδ : 0 < δ) (hδR : δ < R) (qδ : Lp ℝ p (radialMeasureOn n δ R)) (v : AnnulusH10 δ R)
    (hv_norm : ‖annulusValL n δ R hδ hδR v‖ = 1)
    (hv_form : annulusForm hδ hδR qδ v v ≤ L) :
    ‖v‖ ≤ Real.sqrt ((δ ^ (n - 1))⁻¹ *
      (max (2 * (L + annulusFormBoundConst n δ R p (1 / 2) ‖qδ‖)) 0 + 1)) := by
  have hlow := annulusForm_lower_bound (n := n) hδ hδR (le_refl ‖qδ‖) v
  rw [hv_norm, one_pow (M := ℝ), mul_one] at hlow
  have hnsq : δ ^ (n - 1) * ‖v‖ ^ 2 ≤ annulusDirichletForm n δ R v v + 1 := by
    simpa [hv_norm] using norm_sq_annulusH10_le_mul_dirichlet_add_mass (n := n) hδ hδR v
  have hdp : 0 < δ ^ (n - 1) := pow_pos hδ _
  refine (Real.sqrt_sq (norm_nonneg _)).symm.trans_le (Real.sqrt_le_sqrt ?_)
  rw [inv_mul_eq_div, le_div_iff₀ hdp, mul_comm]
  linarith [le_max_left (2 * (L + annulusFormBoundConst n δ R p (1 / 2) ‖qδ‖)) 0]

private lemma annulus_weakLimit_restrict_extend {n : ℕ} {a₀ b₀ δ R : ℝ} (hδ : 0 < δ)
    (hδa : δ < a₀) (hab₀ : a₀ < b₀) (hb₀R : b₀ ≤ R) (hδR : δ < R) (W : AnnulusH10 δ R)
    (hW_zero_le : ∀ r ≤ a₀, annulusRep hδR W r = 0)
    (hW_zero_ge : ∀ r ≥ b₀, annulusRep hδR W r = 0) :
    ∃ w₀ : AnnulusH10 a₀ b₀,
      TauCeti.W1p0.extendByZeroL (Ioo_subset_Ioo hδa.le hb₀R :
        (⟨Ioo a₀ b₀, isOpen_Ioo⟩ : Opens ℝ) ≤ ⟨Ioo δ R, isOpen_Ioo⟩) w₀ = W ∧
      ‖annulusValL n a₀ b₀ (hδ.trans hδa) hab₀ w₀‖ = ‖annulusValL n δ R hδ hδR W‖ := by
  have hsub0 : (⟨Ioo a₀ b₀, isOpen_Ioo⟩ : Opens ℝ) ≤ ⟨Ioo δ R, isOpen_Ioo⟩ :=
    Ioo_subset_Ioo hδa.le hb₀R
  let w₀_w1p : TauCeti.W1p volume ⟨Ioo a₀ b₀, isOpen_Ioo⟩ 2 :=
    TauCeti.W1p.restrictL hsub0 (W : TauCeti.W1p volume ⟨Ioo δ R, isOpen_Ioo⟩ 2)
  let w_rep : C(Icc a₀ b₀, ℝ) :=
    ⟨fun t ↦ annulusRep hδR W t.1, (continuous_annulusRep hδR W).continuousOn.domRestrict⟩
  have hw_rep_eq : TauCeti.W1p.intervalRepresentativeL hab₀ w₀_w1p = w_rep := by
    rw [TauCeti.W1p.intervalRepresentativeL_eq_iff]
    have hsub_ae : ∀ᵐ r ∂(volume.restrict (Ioo a₀ b₀)),
        annulusRep hδR W r = TauCeti.W1p.value (W : TauCeti.W1p volume ⟨Ioo δ R, isOpen_Ioo⟩ 2) r :=
      ae_mono (Measure.restrict_mono (Ioo_subset_Ioo hδa.le hb₀R) le_rfl)
        (annulusRep_ae_volume hδR W)
    filter_upwards [TauCeti.W1p.value_restrictL_ae (p := 2) hsub0 _, hsub_ae,
      ae_restrict_mem measurableSet_Ioo] with r hr1 hr2 hrI
    rw [hr1, ← hr2, projIcc_of_mem hab₀.le (Ioo_subset_Icc_self hrI)]; rfl
  have hw₀_mem : w₀_w1p ∈ TauCeti.w1p0Submodule volume ⟨Ioo a₀ b₀, isOpen_Ioo⟩ 2 := by
    rw [TauCeti.W1p.mem_w1p0Submodule_iff_intervalTraceL_eq_zero (p := 2) ENNReal.ofNat_ne_top hab₀,
      TauCeti.W1p.intervalTraceL_apply, hw_rep_eq]
    exact Prod.ext (hW_zero_le a₀ le_rfl) (hW_zero_ge b₀ le_rfl)
  let w₀ : AnnulusH10 a₀ b₀ := ⟨w₀_w1p, hw₀_mem⟩
  have hW_eq_ext : TauCeti.W1p0.extendByZeroL hsub0 w₀ = W := by
    apply Subtype.ext; apply TauCeti.W1p.ext_value; apply Lp.ext
    have h1 := annulus_extendByZeroL_ae_value hsub0 w₀
    have h2 : ∀ᵐ r ∂(volume.restrict (Ioo δ R)), r ∈ Ioo a₀ b₀ →
        TauCeti.W1p.value w₀_w1p r =
          TauCeti.W1p.value (W : TauCeti.W1p volume ⟨Ioo δ R, isOpen_Ioo⟩ 2) r :=
      (ae_restrict_iff' measurableSet_Ioo).mpr <|
        (ae_restrict_iff' measurableSet_Ioo).mp (TauCeti.W1p.value_restrictL_ae (p := 2) hsub0 _)
          |>.mono fun r hr _ hmem ↦ hr hmem
    filter_upwards [h1, h2, annulusRep_ae_volume hδR W] with r hr1 hr2 hr3
    change TauCeti.W1p.value ((TauCeti.W1p0.extendByZeroL hsub0 w₀ : AnnulusH10 δ R) :
      TauCeti.W1p volume ⟨Ioo δ R, isOpen_Ioo⟩ 2) r =
      TauCeti.W1p.value (W : TauCeti.W1p volume ⟨Ioo δ R, isOpen_Ioo⟩ 2) r
    rw [hr1]
    by_cases hmem : r ∈ Ioo a₀ b₀
    · rw [indicator_of_mem hmem, hr2 hmem]
    · rw [indicator_of_notMem hmem, ← hr3]
      rcases not_and_or.mp hmem with hle | hge
      · exact (hW_zero_le r (not_lt.mp hle)).symm
      · exact (hW_zero_ge r (not_lt.mp hge)).symm
  refine ⟨w₀, hW_eq_ext, ?_⟩
  rw [← norm_annulusValL_extendByZeroL hδ hδa.le hab₀ hb₀R w₀, hW_eq_ext]

private lemma annulusFirstEig_lower_semicont {n : ℕ} {R : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (q : Lp ℝ p (radialMeasure n R)) (x₀ : ℝ × ℝ) (ha₀ : 0 < x₀.1) (hab₀ : x₀.1 < x₀.2)
    (hb₀R : x₀.2 ≤ R) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ₂ > 0, ∀ x : ℝ × ℝ, ∀ hx : 0 < x.1 ∧ x.1 < x.2 ∧ x.2 ≤ R, dist x x₀ < δ₂ →
      annulusFirstEig ha₀ hab₀ (radialRestrictLp ha₀.le hb₀R q) -
        annulusFirstEig hx.1 hx.2.1 (radialRestrictLp hx.1.le hx.2.2 q) < ε := by
  by_contra hnot; push Not at hnot
  let S : Set (ℝ × ℝ) := {x : ℝ × ℝ | 0 < x.1 ∧ x.1 < x.2 ∧ x.2 ≤ R}
  let f : ℝ × ℝ → ℝ := fun x ↦ if hx : 0 < x.1 ∧ x.1 < x.2 ∧ x.2 ≤ R then
    annulusFirstEig hx.1 hx.2.1 (radialRestrictLp hx.1.le hx.2.2 q) else 0
  have hf_eq : ∀ {y : ℝ × ℝ} (hy : y ∈ S),
      f y = annulusFirstEig hy.1 hy.2.1 (radialRestrictLp hy.1.le hy.2.2 q) :=
    fun {y} hy ↦ dite_eq_left hy
  have hex : ∀ k : ℕ, ∃ x ∈ S, dist x x₀ < min (x₀.1 / 2) (1 / (k + 1 : ℝ)) ∧
      ε ≤ f x₀ - f x := fun k ↦ by
    obtain ⟨y, hy, hdy, hgap⟩ :=
      hnot (min (x₀.1 / 2) (1 / (k + 1 : ℝ))) (lt_min (half_pos ha₀) (by positivity))
    exact ⟨y, hy, hdy, by rw [hf_eq ⟨ha₀, hab₀, hb₀R⟩, hf_eq hy]; exact hgap⟩
  choose x hx_mem hdist hgap using hex
  have hx_tend : Tendsto x atTop (𝓝 x₀) := by
    rw [Metric.tendsto_atTop]; intro r hr; obtain ⟨N, hN⟩ := exists_nat_one_div_lt hr
    refine ⟨N, fun k hk ↦ (hdist k).trans_le ((min_le_right _ _).trans ?_)⟩
    exact (one_div_le_one_div_of_le (by positivity)
      (by exact_mod_cast Nat.succ_le_succ hk)).trans hN.le
  let δ : ℝ := x₀.1 / 2
  have hδ : 0 < δ := half_pos ha₀
  have hδ_le : ∀ k, δ ≤ (x k).1 := fun k ↦ by
    have h1 : |(x k).1 - x₀.1| < x₀.1 / 2 :=
      ((le_max_left |(x k).1 - x₀.1| |(x k).2 - x₀.2|).trans_lt
        (by simpa [Prod.dist_eq, Real.dist_eq] using hdist k)).trans_le (min_le_left _ _)
    dsimp [δ]; linarith [(abs_lt.mp h1).1]
  have hδR : δ < R := (half_lt_self ha₀).trans (hab₀.trans_le hb₀R)
  let qδ := radialRestrictLp hδ.le (le_refl R) q
  let u_ext : ℕ → AnnulusH10 δ R := fun k ↦ TauCeti.W1p0.extendByZeroL
    (Ioo_subset_Ioo (hδ_le k) (hx_mem k).2.2 :
      (⟨Ioo (x k).1 (x k).2, isOpen_Ioo⟩ : Opens ℝ) ≤ ⟨Ioo δ R, isOpen_Ioo⟩)
    (annulusGroundState (hx_mem k).1 (hx_mem k).2.1
      (radialRestrictLp (hx_mem k).1.le (hx_mem k).2.2 q))
  have hu_norm : ∀ k, ‖annulusValL n δ R hδ hδR (u_ext k)‖ = 1 := fun k ↦
    (norm_annulusValL_extendByZeroL hδ (hδ_le k) (hx_mem k).2.1 (hx_mem k).2.2 _).trans
      (norm_annulusValL_annulusGroundState (hx_mem k).1 (hx_mem k).2.1 _)
  have hu_form : ∀ k, annulusForm hδ hδR qδ (u_ext k) (u_ext k) = f (x k) := fun k ↦ by
    rw [hf_eq (hx_mem k)]
    exact annulus_extendByZeroL_groundState_form (hx_mem k).1 hδ (hδ_le k) (hx_mem k).2.1
      (hx_mem k).2.2 hδR q
  let C₀ : ℝ := Real.sqrt ((δ ^ (n - 1))⁻¹ *
    (max (2 * (f x₀ + annulusFormBoundConst n δ R p (1 / 2) ‖qδ‖)) 0 + 1))
  have hu_bd : ∀ k, ‖u_ext k‖ ≤ C₀ := fun k ↦
    annulus_norm_le_of_form_le hδ hδR qδ (u_ext k) (hu_norm k)
      (by rw [hu_form k]; linarith [hgap k])
  obtain ⟨W, φ, hφ_mono, hw_lim⟩ := TauCeti.tendsto_subseq_toWeakSpace_of_isCompact_closure
    (TauCeti.isCompact_closure_toWeakSpace_of_isBounded (𝕜 := ℝ)
      TauCeti.surjective_inclusionInDoubleDual_of_innerProductSpace
      (isBounded_closedBall (x := (0 : AnnulusH10 δ R)) (r := C₀)))
    (u := u_ext) fun k ↦ by simpa [Metric.mem_closedBall, dist_zero_right] using hu_bd k
  have hW_norm : ‖annulusValL n δ R hδ hδR W‖ = 1 := tendsto_nhds_unique
    (tendsto_compact_of_weakSpace (isCompactOperator_annulusValL n δ R hδ hδR)
      (fun i ↦ hu_bd (φ i)) hw_lim).norm (by simp [hu_norm])
  let p' := ENNReal.conjExponent p
  have h1_le_conj : Fact (1 ≤ p') := ⟨ENNReal.HolderConjugate.one_le (p := p') (q := p)⟩
  let sqLp : AnnulusH10 δ R → Lp ℝ p' (radialMeasureOn n δ R) := fun v ↦
    (annulusSqLp_memLp (n := n) (p' := p') hδ hδR v).toLp
      (fun r ↦ annulusRep hδR v r * annulusRep hδR v r)
  have hsqLp_int : ∀ v : AnnulusH10 δ R,
      ∫ r, qδ r * (annulusValL n δ R hδ hδR v r * annulusValL n δ R hδ hδR v r)
        ∂(radialMeasureOn n δ R) = ∫ r, qδ r * sqLp v r ∂(radialMeasureOn n δ R) := fun v ↦
    MeasureTheory.integral_congr_ae (by
      filter_upwards [annulusRep_ae hδ hδR v,
        (annulusSqLp_memLp (n := n) (p' := p') hδ hδR v).coeFn_toLp] with r hr1 hr2
      dsimp [sqLp]; rw [← hr1, hr2])
  have hpot_lim : Tendsto (fun i ↦ ∫ r, qδ r * (annulusValL n δ R hδ hδR (u_ext (φ i)) r *
      annulusValL n δ R hδ hδR (u_ext (φ i)) r) ∂(radialMeasureOn n δ R)) atTop
      (𝓝 (∫ r, qδ r * (annulusValL n δ R hδ hδR W r * annulusValL n δ R hδ hδR W r)
        ∂(radialMeasureOn n δ R))) := by
    simp_rw [hsqLp_int]
    exact tendsto_weak_potential_pair (μ := radialMeasureOn n δ R) (q_seq := fun _ ↦ qδ)
      (fun _ ↦ le_rfl) (fun _ ↦ tendsto_const_nhds) strictMono_id
      (tendsto_annulusSqLp_of_tendsto_weakSpace (n := n) (p' := p') hδ hδR hw_lim)
  have hW_form_le : annulusForm hδ hδR qδ W W ≤ f x₀ - ε := by
    rw [annulusForm_apply]
    refine weak_limit_form_le (D := annulusDirichletForm n δ R) annulusDirichletForm_symm
      (annulusDirichletForm_self_nonneg hδ.le) hw_lim hpot_lim fun i ↦ ?_
    rw [← annulusForm_apply, hu_form (φ i)]; linarith [hgap (φ i)]
  have hx1_tend : Tendsto (fun i ↦ (x (φ i)).1) atTop (𝓝 x₀.1) :=
    (continuous_fst.tendsto x₀).comp (hx_tend.comp hφ_mono.tendsto_atTop)
  have hx2_tend : Tendsto (fun i ↦ (x (φ i)).2) atTop (𝓝 x₀.2) :=
    (continuous_snd.tendsto x₀).comp (hx_tend.comp hφ_mono.tendsto_atTop)
  have hW_zero_lt : ∀ r < x₀.1, annulusRep hδR W r = 0 := fun r hlt ↦ by
    have h_ev : ∀ᶠ i in atTop, annulusRep hδR (u_ext (φ i)) r = 0 := by
      filter_upwards [hx1_tend.eventually (Ioi_mem_nhds hlt)] with i hi
      rw [annulusRep_extendByZeroL (hδ_le (φ i)) (hx_mem (φ i)).2.1 (hx_mem (φ i)).2.2]
      exact annulusRep_eq_zero_of_le (hx_mem (φ i)).2.1 _ hi.le
    exact tendsto_nhds_unique (annulusRep_tendsto_of_tendsto_weakSpace hδ hδR hw_lim r)
      (tendsto_const_nhds.congr' (h_ev.mono fun _ h ↦ h.symm))
  have hW_zero_gt : ∀ r > x₀.2, annulusRep hδR W r = 0 := fun r hgt ↦ by
    have h_ev : ∀ᶠ i in atTop, annulusRep hδR (u_ext (φ i)) r = 0 := by
      filter_upwards [hx2_tend.eventually (Iio_mem_nhds hgt)] with i hi
      rw [annulusRep_extendByZeroL (hδ_le (φ i)) (hx_mem (φ i)).2.1 (hx_mem (φ i)).2.2]
      exact annulusRep_eq_zero_of_ge (hx_mem (φ i)).2.1 _ hi.le
    exact tendsto_nhds_unique (annulusRep_tendsto_of_tendsto_weakSpace hδ hδR hw_lim r)
      (tendsto_const_nhds.congr' (h_ev.mono fun _ h ↦ h.symm))
  have hinv_tend : Tendsto (fun m : ℕ ↦ ((m : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
    simpa [Nat.cast_add, Nat.cast_one] using
      (tendsto_add_atTop_iff_nat 1).mpr tendsto_inv_atTop_nhds_zero_nat
  have hW_zero_le : ∀ r ≤ x₀.1, annulusRep hδR W r = 0 := fun r hr ↦ by
    rcases lt_or_eq_of_le hr with hlt | rfl
    · exact hW_zero_lt r hlt
    · have ht := ((continuous_annulusRep hδR W).continuousAt (x := x₀.1)).tendsto.comp
        (by simpa using (tendsto_const_nhds (x := x₀.1)).sub hinv_tend)
      refine tendsto_nhds_unique ht (tendsto_const_nhds.congr fun m ↦ ?_)
      have hm_pos : (0 : ℝ) < ((m : ℝ) + 1)⁻¹ := by positivity
      exact (hW_zero_lt (x₀.1 - ((m : ℝ) + 1)⁻¹) (by linarith)).symm
  have hW_zero_ge : ∀ r ≥ x₀.2, annulusRep hδR W r = 0 := fun r hr ↦ by
    rcases lt_or_eq_of_le hr with hgt | rfl
    · exact hW_zero_gt r hgt
    · have ht := ((continuous_annulusRep hδR W).continuousAt (x := x₀.2)).tendsto.comp
        (by simpa using (tendsto_const_nhds (x := x₀.2)).add hinv_tend)
      refine tendsto_nhds_unique ht (tendsto_const_nhds.congr fun m ↦ ?_)
      have hm_pos : (0 : ℝ) < ((m : ℝ) + 1)⁻¹ := by positivity
      exact (hW_zero_gt (x₀.2 + ((m : ℝ) + 1)⁻¹) (by linarith)).symm
  obtain ⟨w₀, hW_eq_ext, hw₀_norm⟩ := annulus_weakLimit_restrict_extend hδ (half_lt_self ha₀)
    hab₀ hb₀R hδR W hW_zero_le hW_zero_ge
  have hw₀_form : annulusForm ha₀ hab₀ (radialRestrictLp ha₀.le hb₀R q) w₀ w₀ =
      annulusForm hδ hδR qδ W W :=
    (annulus_extendByZeroL_form ha₀ hδ (half_lt_self ha₀).le hab₀ hb₀R hδR
      hb₀R (le_refl R) q w₀ W hW_eq_ext.symm).symm
  have hray := annulusFirstEig_mul_norm_annulusValL_sq_le ha₀ hab₀
    (radialRestrictLp ha₀.le hb₀R q) w₀
  rw [hw₀_norm, hW_norm, one_pow, mul_one, hw₀_form] at hray
  have hfx₀ : annulusFirstEig ha₀ hab₀ (radialRestrictLp ha₀.le hb₀R q) = f x₀ :=
    (hf_eq ⟨ha₀, hab₀, hb₀R⟩).symm
  linarith

/-- Endpoint continuity of `(a, b) ↦ annulusFirstEig (q|_{a..b})` on `{0 < a < b ≤ R}`. -/
theorem continuousOn_annulusFirstEig_endpoints {n : ℕ} {R : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (q : Lp ℝ p (radialMeasure n R)) :
    ContinuousOn (fun x : ℝ × ℝ ↦ if hx : 0 < x.1 ∧ x.1 < x.2 ∧ x.2 ≤ R then
      annulusFirstEig hx.1 hx.2.1 (radialRestrictLp hx.1.le hx.2.2 q) else 0)
      {x : ℝ × ℝ | 0 < x.1 ∧ x.1 < x.2 ∧ x.2 ≤ R} := by
  let S : Set (ℝ × ℝ) := {x : ℝ × ℝ | 0 < x.1 ∧ x.1 < x.2 ∧ x.2 ≤ R}
  let f : ℝ × ℝ → ℝ := fun x ↦ if hx : 0 < x.1 ∧ x.1 < x.2 ∧ x.2 ≤ R then
    annulusFirstEig hx.1 hx.2.1 (radialRestrictLp hx.1.le hx.2.2 q) else 0
  have hf_eq : ∀ {y : ℝ × ℝ} (hy : y ∈ S),
      f y = annulusFirstEig hy.1 hy.2.1 (radialRestrictLp hy.1.le hy.2.2 q) :=
    fun {y} hy ↦ dite_eq_left hy
  intro x₀ hx₀
  rcases hx₀ with ⟨ha₀, hab₀, hb₀R⟩
  rw [Metric.continuousWithinAt_iff]; intro ε hε
  have hup_lt : ∃ δ₁ > 0, ∀ x ∈ S, dist x x₀ < δ₁ → f x - f x₀ < ε := by
    obtain ⟨c₁, c₂, hc₁, hc₁₂, hc₂, ψ, hψ_norm, hψ_lt⟩ :=
      exists_testFunc_annulus_close ha₀ hab₀ hb₀R hε q
    refine ⟨min (c₁ - x₀.1) (x₀.2 - c₂), lt_min (sub_pos.mpr hc₁) (sub_pos.mpr hc₂),
      fun x hx hdist ↦ ?_⟩
    have hdx1 : |x.1 - x₀.1| < min (c₁ - x₀.1) (x₀.2 - c₂) :=
      (le_max_left |x.1 - x₀.1| |x.2 - x₀.2|).trans_lt
        (by simpa [Prod.dist_eq, Real.dist_eq] using hdist)
    have hdx2 : |x.2 - x₀.2| < min (c₁ - x₀.1) (x₀.2 - c₂) :=
      (le_max_right |x.1 - x₀.1| |x.2 - x₀.2|).trans_lt
        (by simpa [Prod.dist_eq, Real.dist_eq] using hdist)
    rw [abs_lt] at hdx1 hdx2
    have hac : x.1 ≤ c₁ := by linarith [min_le_left (c₁ - x₀.1) (x₀.2 - c₂)]
    have hcb : c₂ ≤ x.2 := by linarith [min_le_right (c₁ - x₀.1) (x₀.2 - c₂)]
    let ψx : AnnulusH10 x.1 x.2 := TauCeti.W1p0.extendByZeroL (Ioo_subset_Ioo hac hcb :
      (⟨Ioo c₁ c₂, isOpen_Ioo⟩ : Opens ℝ) ≤ ⟨Ioo x.1 x.2, isOpen_Ioo⟩) ψ
    have hψx_norm : ‖annulusValL n x.1 x.2 hx.1 hx.2.1 ψx‖ = 1 :=
      (norm_annulusValL_extendByZeroL hx.1 hac hc₁₂ hcb ψ).trans hψ_norm
    have hψx_form : annulusForm hx.1 hx.2.1 (radialRestrictLp hx.1.le hx.2.2 q) ψx ψx =
        annulusForm (ha₀.trans hc₁) hc₁₂
          (radialRestrictLp (ha₀.trans hc₁).le (hc₂.le.trans hb₀R) q) ψ ψ :=
      annulus_extendByZeroL_form (ha₀.trans hc₁) hx.1 hac hc₁₂ hcb hx.2.1
        (hc₂.le.trans hb₀R) hx.2.2 q ψ ψx rfl
    have hray := annulusFirstEig_mul_norm_annulusValL_sq_le hx.1 hx.2.1
      (radialRestrictLp hx.1.le hx.2.2 q) ψx
    rw [hψx_norm, one_pow, mul_one, hψx_form] at hray
    rw [hf_eq hx, hf_eq ⟨ha₀, hab₀, hb₀R⟩]; linarith
  obtain ⟨δ₂, hδ₂, hlow_lt⟩ := annulusFirstEig_lower_semicont q x₀ ha₀ hab₀ hb₀R hε
  obtain ⟨δ₁, hδ₁, h1⟩ := hup_lt
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun x hx hdist ↦ ?_⟩
  rw [Real.dist_eq, abs_lt]
  have h2 := hlow_lt x hx (hdist.trans_le (min_le_right _ _))
  rw [← hf_eq ⟨ha₀, hab₀, hb₀R⟩, ← hf_eq hx] at h2
  exact ⟨by linarith, by linarith [h1 x hx (hdist.trans_le (min_le_left _ _))]⟩


end Papers.arxiv_2609_16481

end
