module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shashank K. Shukla, Gobinda Rakshit, Akshay
   S. Rane, "Projection-based approximations for eigenvalue problems of Fredholm integral
   operators with Green's kernels", arXiv:2602.16191, https://arxiv.org/abs/2602.16191. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

import Papers.arxiv_2602_16191.BanachOsborn
public import Papers.arxiv_2602_16191.GreensRegularity
public import Papers.arxiv_2602_16191.PiecewisePolyProjections

import PaperLib.Analysis.Normed.ComplexificationSpectrum
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.ContDiff.ClosedInterval
import TauCeti.Analysis.Calculus.IteratedDeriv.Within
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Superconvergence Bounds for Galerkin Projections of Green's Kernels

Formalizes Section 4.1 (Proposition 4.1) of
`SKS-GR-ASR_v3.tex` (`arXiv:2602.16191v1`):

* Subinterval Jackson approximation error `exists_subOrthoProj_error_const_on_subInterval`.
* Superconvergence of $\mathcal{K}(I - P_n)$ on $C^{2r+1}([0, 1])$ for $r \ge 1$
  (`exists_fredholmContOp_sub_orthoProj_bound_of_one_le`).
* $O(h^2)$ superconvergence on $C^1([0, 1])$ for all $r \ge 0$
  (`exists_fredholmContOp_sub_orthoProj_bound_of_contDiffOne`).
* Global $L^\infty$ operator norm bound on $\mathcal{K}(I - P_n)$
  (`exists_fredholmLInfOp_sub_orthoProj_bound`, `exists_fredholmContOp_sub_orthoProj_bound`).
-/

public section

noncomputable section

open Complex ContinuousLinearMap Filter MeasureTheory Metric Set Topology TauCeti
open scoped BigOperators ContDiff ENNReal Interval Polynomial Real

namespace Papers.arxiv_2602_16191

/-! ### 1. Subinterval Jackson Estimates and Kernel Slice Regularity -/

private lemma exists_bound_compact {S : Set (ℝ × ℝ)} (hS : IsCompact S) {F : ℝ × ℝ → ℝ}
    (hF : ContinuousOn F S) : ∃ M : ℝ, 0 ≤ M ∧ ∀ p ∈ S, |F p| ≤ M :=
  ⟨max 0 (sSup ((fun p ↦ |F p|) '' S)), le_max_left 0 _, fun p hp ↦
    (le_csSup (hS.image_of_continuousOn hF.abs).bddAbove ⟨p, hp, rfl⟩).trans (le_max_right 0 _)⟩

private lemma iteratedDerivWithin_affineFromUnit_subInterval {n : ℕ} (hn : 1 ≤ n) (j : Fin n)
    {x : ℝ → ℝ} {β : ℕ} (hx : ContDiffOn ℝ β x (subInterval n j)) :
    ∀ k ≤ β, ∀ u ∈ unitIcc,
      iteratedDerivWithin k (fun s ↦ x (affineFromUnit n j s)) unitIcc u =
        (meshStep n) ^ k * iteratedDerivWithin k x (subInterval n j) (affineFromUnit n j u)
  | 0, _, u, _ => by simp [iteratedDerivWithin_zero]
  | k + 1, hk, u, hu => by
    have hud_sub : UniqueDiffOn ℝ (subInterval n j) := uniqueDiffOn_Icc (gridPt_lt_succ hn j.1)
    have hmaps : MapsTo (affineFromUnit n j) unitIcc (subInterval n j) :=
      fun _ hs ↦ (affineFromUnit_mem_subInterval_iff hn j).mpr hs
    have hφ : HasDerivAt (affineFromUnit n j) (meshStep n) u := by
      change HasDerivAt (fun s ↦ gridPt n j.1 + s * meshStep n) (meshStep n) u
      simpa only [id_eq, one_mul] using
        ((hasDerivAt_id u).mul_const (meshStep n)).const_add (gridPt n j.1)
    have h₁ : DifferentiableWithinAt ℝ (iteratedDerivWithin k x (subInterval n j))
        (subInterval n j) (affineFromUnit n j u) :=
      hx.differentiableOn_iteratedDerivWithin (Nat.cast_lt.mpr (Nat.lt_of_succ_le hk)) hud_sub _
        (hmaps hu)
    have hc : DifferentiableWithinAt ℝ
        (fun s ↦ iteratedDerivWithin k x (subInterval n j) (affineFromUnit n j s)) unitIcc u :=
      h₁.comp u hφ.differentiableAt.differentiableWithinAt hmaps
    rw [iteratedDerivWithin_succ, derivWithin_congr
        (fun s hs ↦ iteratedDerivWithin_affineFromUnit_subInterval hn j hx k
          (Nat.le_of_succ_le hk) s hs)
        (iteratedDerivWithin_affineFromUnit_subInterval hn j hx k (Nat.le_of_succ_le hk) u hu),
      derivWithin_const_mul _ hc, ← Function.comp_def,
      derivWithin.scomp u h₁ hφ.differentiableAt.differentiableWithinAt hmaps,
      hφ.hasDerivWithinAt.derivWithin (uniqueDiffOn_unitIcc.uniqueDiffWithinAt hu), smul_eq_mul,
      iteratedDerivWithin_succ, pow_succ]
    ring

lemma exists_subOrthoProj_error_const_on_subInterval (r β : ℕ) (hβ1 : 1 ≤ β)
    (hβ2 : β ≤ 2 * r + 1) :
    ∃ C₃ > 0, ∀ (n : ℕ) (hn : 1 ≤ n) (j : Fin n) (x : ℝ → ℝ),
      ContDiffOn ℝ β x (subInterval n j) →
      ∀ t ∈ subInterval n j,
        |x t - subOrthoProjFun n r hn j x t| ≤
          C₃ * sSup ((fun s ↦ |iteratedDerivWithin β x (subInterval n j) s|) ''
            subInterval n j) * (meshStep n) ^ β := by
  obtain ⟨C_J, hCJ_pos, hCJ⟩ := exists_jackson_poly_unit r β hβ1 hβ2
  let K : ℝ := 1 + (2 * ((2 * r + 1 : ℕ) : ℝ) + 1) ^ 2
  refine ⟨K * C_J, mul_pos (by positivity) hCJ_pos, fun n hn j x hx t ht ↦ ?_⟩
  let y : ℝ → ℝ := fun u ↦ x (affineFromUnit n j u)
  have hmaps : MapsTo (affineFromUnit n j) unitIcc (subInterval n j) :=
    fun _ hu ↦ (affineFromUnit_mem_subInterval_iff hn j).mpr hu
  have hy_cd : ContDiffOn ℝ β y unitIcc :=
    hx.comp (contDiff_const.add (contDiff_id.mul contDiff_const)).contDiffOn hmaps
  obtain ⟨p, hp_deg, hp⟩ := hCJ y hy_cd
  have hu : affineToUnit n j t ∈ unitIcc := (affineToUnit_mem_Icc_iff hn j).mpr ht
  have hlin : Polynomial.legendreProj (2 * r + 1) y (affineToUnit n j t) -
      p.eval (affineToUnit n j t) =
      Polynomial.legendreProj (2 * r + 1) (fun s ↦ y s - p.eval s) (affineToUnit n j t) := by
    rw [← Polynomial.legendreProj_eval_eq_of_degree_lt (degree_lt_of_natDegree_le hp_deg)
      (affineToUnit n j t), Polynomial.legendreProj_apply, Polynomial.legendreProj_apply,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [← sub_mul, Polynomial.legendreCoeff_def, Polynomial.legendreCoeff_def,
      Polynomial.legendreCoeff_def,
      ← intervalIntegral.integral_sub (f := fun s ↦ y s * Polynomial.shiftedLegendreOrthonormal m s)
        (g := fun s ↦ p.eval s * Polynomial.shiftedLegendreOrthonormal m s)
        ((hy_cd.continuousOn.mul (Polynomial.continuous_shiftedLegendreOrthonormal
          m).continuousOn).intervalIntegrable_of_Icc zero_le_one)
        ((p.continuous.continuousOn.mul (Polynomial.continuous_shiftedLegendreOrthonormal
          m).continuousOn).intervalIntegrable_of_Icc zero_le_one)]
    congr 1; exact intervalIntegral.integral_congr fun s _ ↦ by ring
  have habs_proj : |Polynomial.legendreProj (2 * r + 1) (fun s ↦ y s - p.eval s)
      (affineToUnit n j t)| ≤
      (2 * ((2 * r + 1 : ℕ) : ℝ) + 1) ^ 2 *
        (C_J * sSup ((fun s ↦ |iteratedDerivWithin β y unitIcc s|) '' unitIcc)) := by
    have hM_nn : 0 ≤ C_J * sSup ((fun s ↦ |iteratedDerivWithin β y unitIcc s|) '' unitIcc) :=
      (abs_nonneg (y 0 - p.eval 0)).trans (hp 0 ⟨le_rfl, zero_le_one⟩)
    rw [Polynomial.legendreProj_apply]
    have hterm (m : ℕ) (hm : m ∈ Finset.range (2 * r + 1)) :
        |Polynomial.legendreCoeff (fun s ↦ y s - p.eval s) m *
          Polynomial.shiftedLegendreOrthonormal m (affineToUnit n j t)| ≤
          (2 * ((2 * r + 1 : ℕ) : ℝ) + 1) *
            (C_J * sSup ((fun s ↦ |iteratedDerivWithin β y unitIcc s|) '' unitIcc)) := by
      have hm_lt : m < 2 * r + 1 := Finset.mem_range.mp hm
      rw [abs_mul, Polynomial.legendreCoeff_def]
      have hc_le : |∫ s in (0 : ℝ)..1,
          (y s - p.eval s) * Polynomial.shiftedLegendreOrthonormal m s| ≤
          (C_J * sSup ((fun s ↦ |iteratedDerivWithin β y unitIcc s|) '' unitIcc)) *
            Real.sqrt (2 * (m : ℝ) + 1) := by
        rw [← Real.norm_eq_abs]
        refine (intervalIntegral.norm_integral_le_of_norm_le_const
          (C := (C_J * sSup ((fun s ↦ |iteratedDerivWithin β y unitIcc s|) '' unitIcc)) *
            Real.sqrt (2 * (m : ℝ) + 1)) fun s hs ↦ ?_).trans_eq (by simp)
        rw [uIoc_of_le zero_le_one] at hs; rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul (hp s (Ioc_subset_Icc_self hs))
          (Polynomial.abs_shiftedLegendreOrthonormal_le m (Ioc_subset_Icc_self hs))
          (abs_nonneg _) hM_nn
      refine (mul_le_mul hc_le (Polynomial.abs_shiftedLegendreOrthonormal_le m hu)
        (abs_nonneg _) (by positivity)).trans ?_
      rw [mul_assoc, Real.mul_self_sqrt (by positivity), mul_comm]
      have hm_le : (m : ℝ) ≤ ((2 * r + 1 : ℕ) : ℝ) := Nat.cast_le.mpr hm_lt.le
      nlinarith [hM_nn]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum hterm).trans ?_)
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hnn : (0 : ℝ) ≤ ((2 * r + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
    nlinarith [sq_nonneg ((2 * r + 1 : ℕ) : ℝ)]
  rw [subOrthoProjFun_eq_legendreProj,
    show x t = y (affineToUnit n j t) from by
      dsimp only [y]; rw [affineFromUnit_affineToUnit hn j t] ]
  have htri : |y (affineToUnit n j t) - Polynomial.legendreProj (2 * r + 1) y
      (affineToUnit n j t)| ≤
      |y (affineToUnit n j t) - p.eval (affineToUnit n j t)| +
        |Polynomial.legendreProj (2 * r + 1) (fun s ↦ y s - p.eval s) (affineToUnit n j t)| := by
    rw [← hlin, abs_sub_comm (Polynomial.legendreProj (2 * r + 1) y _) _]; exact abs_sub_le _ _ _
  have hud_sub : UniqueDiffOn ℝ (subInterval n j) := uniqueDiffOn_Icc (gridPt_lt_succ hn j.1)
  have hSx_bdd : BddAbove ((fun s ↦ |iteratedDerivWithin β x (subInterval n j) s|) ''
      subInterval n j) := (isCompact_Icc.image_of_continuousOn
    ((hx.continuousOn_iteratedDerivWithin le_rfl hud_sub).abs)).bddAbove
  have hSy_le : sSup ((fun s ↦ |iteratedDerivWithin β y unitIcc s|) '' unitIcc) ≤
      sSup ((fun s ↦ |iteratedDerivWithin β x (subInterval n j) s|) '' subInterval n j) *
        (meshStep n) ^ β := by
    refine csSup_le (Set.Nonempty.image _ ⟨0, le_rfl, zero_le_one⟩) fun _ ⟨u', hu', hEq⟩ ↦ ?_
    rw [← hEq]; dsimp only
    rw [iteratedDerivWithin_affineFromUnit_subInterval hn j hx β le_rfl u' hu', abs_mul,
      abs_of_nonneg (pow_nonneg (meshStep_nonneg n) β), mul_comm]
    exact mul_le_mul_of_nonneg_right (le_csSup hSx_bdd ⟨affineFromUnit n j u', hmaps hu', rfl⟩)
      (pow_nonneg (meshStep_nonneg n) β)
  have hsum1 : |y (affineToUnit n j t) - p.eval (affineToUnit n j t)| +
      |Polynomial.legendreProj (2 * r + 1) (fun s ↦ y s - p.eval s) (affineToUnit n j t)| ≤
      K * (C_J * sSup ((fun s ↦ |iteratedDerivWithin β y unitIcc s|) '' unitIcc)) :=
    (add_le_add (hp _ hu) habs_proj).trans_eq (by dsimp [K]; ring)
  exact (htri.trans hsum1).trans
    ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hSy_le hCJ_pos.le)
      (by positivity)).trans_eq (by ring))

private lemma partialDerivWithin2D_zero_eq (k : ℕ) (F : ℝ × ℝ → ℝ) (S : Set (ℝ × ℝ))
    (p : ℝ × ℝ) :
    partialDerivWithin2D 0 k F S p =
      iteratedFDerivWithin ℝ k F S p (fun _ : Fin k ↦ ((0 : ℝ), (1 : ℝ))) := by
  rw [partialDerivWithin2D_def]
  have hcast : ∀ (m : ℕ) (hm : m = k) (v : Fin m → ℝ × ℝ),
      iteratedFDerivWithin ℝ m F S p v = iteratedFDerivWithin ℝ k F S p (v ∘ Fin.cast hm.symm) := by
    intro m hm v; subst hm; rfl
  rw [hcast (0 + k) (Nat.zero_add k)]
  congr 1; funext i
  dsimp only [Function.comp_apply]
  have hidx : i.cast (Nat.zero_add k).symm = Fin.natAdd 0 i := Fin.ext (by simp)
  rw [hidx, Fin.append_right]

private lemma iteratedDerivWithin_slice {S : Set (ℝ × ℝ)}
    (hs_ud : UniqueDiffOn ℝ S) {F : ℝ × ℝ → ℝ} {m : ℕ} (hF : ContDiffOn ℝ m F S)
    {s a b : ℝ} (hab : a < b) (hmaps : MapsTo (fun t ↦ (s, t)) (Icc a b) S) :
    ∀ k ≤ m, ∀ t ∈ Icc a b,
      iteratedDerivWithin k (fun u ↦ F (s, u)) (Icc a b) t =
        partialDerivWithin2D 0 k F S (s, t)
  | 0, _, t, _ => by simp [iteratedDerivWithin_zero, partialDerivWithin2D_zero_eq]
  | k + 1, hk, t, ht => by
    have hd_k := iteratedDerivWithin_slice hs_ud hF hab hmaps k (by omega)
    have hud_ab : UniqueDiffOn ℝ (Icc a b) := uniqueDiffOn_Icc hab
    let v₀ : Fin k → ℝ × ℝ := fun _ ↦ ((0 : ℝ), (1 : ℝ))
    have hderiv_oo : ∀ u ∈ Ioo a b,
        HasDerivAt (fun v ↦ partialDerivWithin2D 0 k F S (s, v))
          (partialDerivWithin2D 0 (k + 1) F S (s, u)) u := fun u hu ↦ by
      have hdiff : DifferentiableWithinAt ℝ (iteratedFDerivWithin ℝ k F S) S (s, u) :=
        hF.differentiableOn_iteratedFDerivWithin (by exact_mod_cast hk) hs_ud (s, u)
          (hmaps (Ioo_subset_Icc_self hu))
      let eval := ContinuousMultilinearMap.apply ℝ (fun _ : Fin k ↦ ℝ × ℝ) ℝ v₀
      have hcurve : HasDerivAt (fun v : ℝ ↦ (s, v)) ((0 : ℝ), (1 : ℝ)) u :=
        (hasDerivAt_const u s).prodMk (hasDerivAt_id u)
      have hd_w : HasDerivWithinAt (eval ∘ iteratedFDerivWithin ℝ k F S ∘ fun v ↦ (s, v))
          (eval (fderivWithin ℝ (iteratedFDerivWithin ℝ k F S) S (s, u) ((0 : ℝ), (1 : ℝ))))
          (Ioo a b) u :=
        (eval.hasFDerivAt.comp_hasFDerivWithinAt (s, u)
          hdiff.hasFDerivWithinAt).comp_hasDerivWithinAt
          u hcurve.hasDerivWithinAt fun _ hv ↦ hmaps (Ioo_subset_Icc_self hv)
      have hcons := iteratedFDerivWithin_succ_apply_left (𝕜 := ℝ) (f := F) (s := S) (x := (s, u))
        (n := k) (Fin.cons ((0 : ℝ), (1 : ℝ)) v₀)
      simp only [Fin.cons_zero, Fin.tail_cons] at hcons
      have hfun_eq : (fun v ↦ partialDerivWithin2D 0 k F S (s, v)) =
          eval ∘ iteratedFDerivWithin ℝ k F S ∘ fun v ↦ (s, v) := by
        funext v; simp only [Function.comp_apply, partialDerivWithin2D_zero_eq, eval,
          ContinuousMultilinearMap.apply_apply, v₀]
      have hval_eq : eval (fderivWithin ℝ (iteratedFDerivWithin ℝ k F S) S (s, u)
          ((0 : ℝ), (1 : ℝ))) = partialDerivWithin2D 0 (k + 1) F S (s, u) := by
        change fderivWithin ℝ (iteratedFDerivWithin ℝ k F S) S (s, u) ((0 : ℝ), (1 : ℝ)) v₀ = _
        rw [← hcons, partialDerivWithin2D_zero_eq]
        congr 1; funext i; exact Fin.cases rfl (fun _ ↦ rfl) i
      rw [hfun_eq, ← hval_eq]
      exact hd_w.hasDerivAt (isOpen_Ioo.mem_nhds hu)
    have hc_next : ContinuousOn (fun v ↦ partialDerivWithin2D 0 (k + 1) F S (s, v)) (Icc a b) :=
      (partialDerivWithin2D_continuousOn hs_ud hF (by omega : 0 + (k + 1) ≤ m)).comp
        (continuous_const.prodMk continuous_id).continuousOn hmaps
    have hderiv_icc : ∀ u ∈ Icc a b,
        HasDerivWithinAt (fun v ↦ partialDerivWithin2D 0 k F S (s, v))
          (partialDerivWithin2D 0 (k + 1) F S (s, u)) (Icc a b) u := fun u hu ↦
      TauCeti.hasDerivWithinAt_Icc_of_continuousOn
        ((partialDerivWithin2D_continuousOn hs_ud hF (by omega : 0 + k ≤ m)).comp
          (continuous_const.prodMk continuous_id).continuousOn hmaps) hc_next hderiv_oo hu
    rw [iteratedDerivWithin_succ, derivWithin_congr (fun u hu ↦ hd_k u hu) (hd_k t ht)]
    exact (hderiv_icc t ht).derivWithin (hud_ab.uniqueDiffWithinAt ht)

private lemma contDiffOn_and_iteratedDerivWithin_slice {S : Set (ℝ × ℝ)}
    (hs_ud : UniqueDiffOn ℝ S) {F : ℝ × ℝ → ℝ} {m : ℕ} (hF : ContDiffOn ℝ m F S)
    {s a b : ℝ} (hab : a < b) (hmaps : MapsTo (fun t ↦ (s, t)) (Icc a b) S)
    (k : ℕ) (hk : k ≤ m) :
    ContDiffOn ℝ k (fun t ↦ F (s, t)) (Icc a b) ∧
      ∀ t ∈ Icc a b,
        iteratedDerivWithin k (fun u ↦ F (s, u)) (Icc a b) t =
          partialDerivWithin2D 0 k F S (s, t) := by
  refine ⟨?_, iteratedDerivWithin_slice hs_ud hF hab hmaps k hk⟩
  refine TauCeti.contDiffOn_Icc_of_continuous_jet
    (J := fun q ↦ if q = 0 then fun v ↦ F (s, v)
      else fun v ↦ partialDerivWithin2D 0 q F S (s, v))
    (fun _ _ ↦ rfl) (fun q hq ↦ ?_) (fun q hq u hu ↦ ?_)
  · rcases q with _ | q
    · exact (hF.continuousOn).comp (continuous_const.prodMk continuous_id).continuousOn hmaps
    · exact (partialDerivWithin2D_continuousOn hs_ud hF (by omega : 0 + (q + 1) ≤ m)).comp
        (continuous_const.prodMk continuous_id).continuousOn hmaps
  · have hd_q : ∀ v ∈ Icc a b,
        (if q = 0 then fun w ↦ F (s, w) else fun w ↦ partialDerivWithin2D 0 q F S (s, w)) v =
          partialDerivWithin2D 0 q F S (s, v) := fun v _ ↦ by
      rcases q with _ | q
      · simp [partialDerivWithin2D_zero_eq]
      · rfl
    have hq1_le : q + 1 ≤ m := by omega
    have hderiv_oo : ∀ w ∈ Ioo a b,
        HasDerivAt (fun v ↦ partialDerivWithin2D 0 q F S (s, v))
          (partialDerivWithin2D 0 (q + 1) F S (s, w)) w := fun w hw ↦ by
      have hdiff : DifferentiableWithinAt ℝ (iteratedFDerivWithin ℝ q F S) S (s, w) :=
        hF.differentiableOn_iteratedFDerivWithin (by exact_mod_cast hq1_le) hs_ud (s, w)
          (hmaps (Ioo_subset_Icc_self hw))
      let v₀ : Fin q → ℝ × ℝ := fun _ ↦ ((0 : ℝ), (1 : ℝ))
      let eval := ContinuousMultilinearMap.apply ℝ (fun _ : Fin q ↦ ℝ × ℝ) ℝ v₀
      have hcurve : HasDerivAt (fun v : ℝ ↦ (s, v)) ((0 : ℝ), (1 : ℝ)) w :=
        (hasDerivAt_const w s).prodMk (hasDerivAt_id w)
      have hd_w : HasDerivWithinAt (eval ∘ iteratedFDerivWithin ℝ q F S ∘ fun v ↦ (s, v))
          (eval (fderivWithin ℝ (iteratedFDerivWithin ℝ q F S) S (s, w) ((0 : ℝ), (1 : ℝ))))
          (Ioo a b) w :=
        (eval.hasFDerivAt.comp_hasFDerivWithinAt (s, w)
          hdiff.hasFDerivWithinAt).comp_hasDerivWithinAt
          w hcurve.hasDerivWithinAt fun _ hv ↦ hmaps (Ioo_subset_Icc_self hv)
      have hcons := iteratedFDerivWithin_succ_apply_left (𝕜 := ℝ) (f := F) (s := S) (x := (s, w))
        (n := q) (Fin.cons ((0 : ℝ), (1 : ℝ)) v₀)
      simp only [Fin.cons_zero, Fin.tail_cons] at hcons
      have hfun_eq : (fun v ↦ partialDerivWithin2D 0 q F S (s, v)) =
          eval ∘ iteratedFDerivWithin ℝ q F S ∘ fun v ↦ (s, v) := by
        funext v; simp only [Function.comp_apply, partialDerivWithin2D_zero_eq, eval,
          ContinuousMultilinearMap.apply_apply, v₀]
      have hval_eq : eval (fderivWithin ℝ (iteratedFDerivWithin ℝ q F S) S (s, w)
          ((0 : ℝ), (1 : ℝ))) = partialDerivWithin2D 0 (q + 1) F S (s, w) := by
        change fderivWithin ℝ (iteratedFDerivWithin ℝ q F S) S (s, w) ((0 : ℝ), (1 : ℝ)) v₀ = _
        rw [← hcons, partialDerivWithin2D_zero_eq]
        congr 1; funext i; exact Fin.cases rfl (fun _ ↦ rfl) i
      rw [hfun_eq, ← hval_eq]
      exact hd_w.hasDerivAt (isOpen_Ioo.mem_nhds hw)
    have hderiv_icc := TauCeti.hasDerivWithinAt_Icc_of_continuousOn
      ((partialDerivWithin2D_continuousOn hs_ud hF (by omega : 0 + q ≤ m)).comp
        (continuous_const.prodMk continuous_id).continuousOn hmaps)
      ((partialDerivWithin2D_continuousOn hs_ud hF (by omega : 0 + (q + 1) ≤ m)).comp
        (continuous_const.prodMk continuous_id).continuousOn hmaps)
      hderiv_oo (Ioo_subset_Icc_self hu)
    exact (hderiv_icc.congr hd_q (hd_q u (Ioo_subset_Icc_self hu))).hasDerivAt
      (Icc_mem_nhds hu.1 hu.2)

private lemma abs_greensKernel_sub_diag_le {r : ℕ} {κ₁ κ₂ : ℝ × ℝ → ℝ}
    (hκ : IsGreensKernel r κ₁ κ₂) {s t : ℝ} (hs : s ∈ unitIcc) (ht : t ∈ unitIcc) :
    |greensPiecewiseKernel κ₁ κ₂ s t - greensPiecewiseKernel κ₁ κ₂ s s| ≤
      greensKernelConst r κ₁ κ₂ * |t - s| := by
  have h1le : 0 + 1 ≤ 2 * r + 2 := by omega
  rcases le_total t s with hts | hst
  · rw [greensPiecewiseKernel_of_le κ₁ κ₂ hts, greensPiecewiseKernel_diag]
    rcases eq_or_lt_of_le hts with rfl | hlt
    · simp
    · have hsl := contDiffOn_and_iteratedDerivWithin_slice uniqueDiffOn_omegaLower hκ.1 hlt
        (fun v hv ↦ ⟨ht.1.trans hv.1, hv.2, hs.2⟩) 1 h1le
      have hbd := abs_partialDerivWithin2D_le_greensKernelConst hκ (j := 0) (k := 1) h1le
      have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := fun v ↦ κ₁ (s, v))
        (f' := fun v ↦ partialDerivWithin2D 0 1 κ₁ omegaLower (s, v))
        (fun v hv ↦ by
          have hd := (hsl.1.differentiableOn one_ne_zero v hv).hasDerivWithinAt
          rw [← iteratedDerivWithin_one, hsl.2 v hv] at hd; exact hd)
        (fun v hv ↦ by rw [Real.norm_eq_abs]; exact hbd.1 (s, v) ⟨ht.1.trans hv.1, hv.2, hs.2⟩)
        (convex_Icc t s) ⟨hts, le_rfl⟩ ⟨le_rfl, hts⟩
      simpa only [Real.norm_eq_abs] using hmv
  · rcases eq_or_lt_of_le hst with rfl | hlt
    · simp
    · rw [greensPiecewiseKernel_of_gt κ₁ κ₂ hlt, greensPiecewiseKernel_diag, hκ.2.2 s hs]
      have hsl := contDiffOn_and_iteratedDerivWithin_slice uniqueDiffOn_omegaUpper hκ.2.1 hlt
        (fun v hv ↦ ⟨hs.1, hv.1, hv.2.trans ht.2⟩) 1 h1le
      have hbd := abs_partialDerivWithin2D_le_greensKernelConst hκ (j := 0) (k := 1) h1le
      have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := fun v ↦ κ₂ (s, v))
        (f' := fun v ↦ partialDerivWithin2D 0 1 κ₂ omegaUpper (s, v))
        (fun v hv ↦ by
          have hd := (hsl.1.differentiableOn one_ne_zero v hv).hasDerivWithinAt
          rw [← iteratedDerivWithin_one, hsl.2 v hv] at hd; exact hd)
        (fun v hv ↦ by rw [Real.norm_eq_abs]; exact hbd.2 (s, v) ⟨hs.1, hv.1, hv.2.trans ht.2⟩)
        (convex_Icc s t) ⟨le_rfl, hlt.le⟩ ⟨hlt.le, le_rfl⟩
      simpa only [Real.norm_eq_abs] using hmv

lemma abs_greensKernel_fst_sub_le {r : ℕ} {κ₁ κ₂ : ℝ × ℝ → ℝ}
    (hκ : IsGreensKernel r κ₁ κ₂) {s s₀ t : ℝ} (hs : s ∈ unitIcc) (hs₀ : s₀ ∈ unitIcc)
    (ht : t ∈ unitIcc) :
    |greensPiecewiseKernel κ₁ κ₂ s t - greensPiecewiseKernel κ₁ κ₂ s₀ t| ≤
      greensKernelConst r κ₁ κ₂ * |s - s₀| := by
  have h1le : 1 + 0 ≤ 2 * r + 2 := by omega
  have hbd := abs_partialDerivWithin2D_le_greensKernelConst hκ (j := 1) (k := 0) h1le
  have hlow : ∀ {a b : ℝ}, t ≤ a → a ≤ b → b ≤ 1 →
      |κ₁ (a, t) - κ₁ (b, t)| ≤ greensKernelConst r κ₁ κ₂ * |a - b| := fun {a b} hta hab hb1 ↦ by
    rcases eq_or_lt_of_le hab with rfl | hlt
    · simp
    · have hmaps : MapsTo (fun v : ℝ ↦ (v, t)) (Icc a b) omegaLower :=
        fun v hv ↦ ⟨ht.1, hta.trans hv.1, hv.2.trans hb1⟩
      obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope (fun w ↦ κ₁ (w, t))
        (fun w ↦ partialDerivWithin2D 1 0 κ₁ omegaLower (w, t)) hlt
        (by simpa only [Function.comp_def, id_eq] using
          hκ.1.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn hmaps)
        (fun v hv ↦ by
          simpa [partialDerivWithin2D_def] using
            hasDerivAt_partialDerivWithin2D_lower (j := 0) (k := 0) hκ h1le ht.1
              ⟨hta.trans_lt hv.1, hv.2.trans_le hb1⟩)
      have hdiff : κ₁ (b, t) - κ₁ (a, t) =
          partialDerivWithin2D 1 0 κ₁ omegaLower (ξ, t) * (b - a) := by
        rw [hslope]; field_simp [sub_ne_zero.mpr hlt.ne']
      rw [abs_sub_comm, hdiff, abs_mul, abs_sub_comm b a]
      exact mul_le_mul_of_nonneg_right (hbd.1 (ξ, t) (hmaps (Ioo_subset_Icc_self hξ)))
        (abs_nonneg _)
  have hupp : ∀ {a b : ℝ}, 0 ≤ a → a ≤ b → b ≤ t →
      |κ₂ (a, t) - κ₂ (b, t)| ≤ greensKernelConst r κ₁ κ₂ * |a - b| := fun {a b} ha0 hab hbt ↦ by
    rcases eq_or_lt_of_le hab with rfl | hlt
    · simp
    · have hmaps : MapsTo (fun v : ℝ ↦ (v, t)) (Icc a b) omegaUpper :=
        fun v hv ↦ ⟨ha0.trans hv.1, hv.2.trans hbt, ht.2⟩
      obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope (fun w ↦ κ₂ (w, t))
        (fun w ↦ partialDerivWithin2D 1 0 κ₂ omegaUpper (w, t)) hlt
        (by simpa only [Function.comp_def, id_eq] using
          hκ.2.1.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn hmaps)
        (fun v hv ↦ by
          simpa [partialDerivWithin2D_def] using
            hasDerivAt_partialDerivWithin2D_upper (j := 0) (k := 0) hκ h1le ht.2
              ⟨ha0.trans_lt hv.1, hv.2.trans_le hbt⟩)
      have hdiff : κ₂ (b, t) - κ₂ (a, t) =
          partialDerivWithin2D 1 0 κ₂ omegaUpper (ξ, t) * (b - a) := by
        rw [hslope]; field_simp [sub_ne_zero.mpr hlt.ne']
      rw [abs_sub_comm, hdiff, abs_mul, abs_sub_comm b a]
      exact mul_le_mul_of_nonneg_right (hbd.2 (ξ, t) (hmaps (Ioo_subset_Icc_self hξ)))
        (abs_nonneg _)
  rcases le_total t s with hts | hst <;> rcases le_total t s₀ with hts₀ | hs₀t
  · rw [greensPiecewiseKernel_of_le κ₁ κ₂ hts, greensPiecewiseKernel_of_le κ₁ κ₂ hts₀]
    rcases le_total s s₀ with hss₀ | hs₀s
    · exact hlow hts hss₀ hs₀.2
    · rw [abs_sub_comm (κ₁ (s, t)), abs_sub_comm s s₀]; exact hlow hts₀ hs₀s hs.2
  · rw [greensPiecewiseKernel_of_le κ₁ κ₂ hts,
      show greensPiecewiseKernel κ₁ κ₂ s₀ t = κ₂ (s₀, t) by
        rcases eq_or_lt_of_le hs₀t with rfl | hlt
        · rw [greensPiecewiseKernel_diag, hκ.2.2 _ ht]
        · exact greensPiecewiseKernel_of_gt κ₁ κ₂ hlt]
    have htri : |κ₁ (s, t) - κ₂ (s₀, t)| ≤ |κ₁ (t, t) - κ₁ (s, t)| + |κ₂ (s₀, t) - κ₂ (t, t)| := by
      rw [← hκ.2.2 t ht, abs_sub_comm (κ₁ (t, t)), abs_sub_comm (κ₂ (s₀, t)) (κ₁ (t, t))]
      exact abs_sub_le _ _ _
    refine htri.trans ((add_le_add (hlow le_rfl hts hs.2) (hupp hs₀.1 hs₀t le_rfl)).trans_eq ?_)
    rw [abs_of_nonpos (sub_nonpos.mpr hts), abs_of_nonpos (sub_nonpos.mpr hs₀t),
      abs_of_nonneg (sub_nonneg.mpr (hs₀t.trans hts))]; ring
  · rw [show greensPiecewiseKernel κ₁ κ₂ s t = κ₂ (s, t) by
        rcases eq_or_lt_of_le hst with rfl | hlt
        · rw [greensPiecewiseKernel_diag, hκ.2.2 _ ht]
        · exact greensPiecewiseKernel_of_gt κ₁ κ₂ hlt,
      greensPiecewiseKernel_of_le κ₁ κ₂ hts₀]
    have htri : |κ₂ (s, t) - κ₁ (s₀, t)| ≤ |κ₂ (s, t) - κ₂ (t, t)| + |κ₁ (t, t) - κ₁ (s₀, t)| := by
      rw [← hκ.2.2 t ht]
      exact abs_sub_le (κ₂ (s, t)) (κ₁ (t, t)) (κ₁ (s₀, t))
    refine htri.trans ((add_le_add (hupp hs.1 hst le_rfl) (hlow le_rfl hts₀ hs₀.2)).trans_eq ?_)
    rw [abs_of_nonpos (sub_nonpos.mpr hst), abs_of_nonpos (sub_nonpos.mpr hts₀),
      abs_of_nonpos (sub_nonpos.mpr (hst.trans hts₀))]; ring
  · rw [show greensPiecewiseKernel κ₁ κ₂ s t = κ₂ (s, t) by
        rcases eq_or_lt_of_le hst with rfl | hlt
        · rw [greensPiecewiseKernel_diag, hκ.2.2 _ ht]
        · exact greensPiecewiseKernel_of_gt κ₁ κ₂ hlt,
      show greensPiecewiseKernel κ₁ κ₂ s₀ t = κ₂ (s₀, t) by
        rcases eq_or_lt_of_le hs₀t with rfl | hlt
        · rw [greensPiecewiseKernel_diag, hκ.2.2 _ ht]
        · exact greensPiecewiseKernel_of_gt κ₁ κ₂ hlt]
    rcases le_total s s₀ with hss₀ | hs₀s
    · exact hupp hs.1 hss₀ hs₀t
    · rw [abs_sub_comm (κ₂ (s, t)), abs_sub_comm s s₀]; exact hupp hs₀.1 hs₀s hst

/-! ### 2. Subinterval Orthogonality and Proposition `pro1` -/

lemma integral_unit_eq_sum_subInterval {n : ℕ} (hn : 1 ≤ n) {f : ℝ → ℝ}
    (hf : IntervalIntegrable f volume 0 1) :
    ∫ t in (0 : ℝ)..1, f t =
      ∑ j : Fin n, ∫ t in gridPt n j.1..gridPt n (j.1 + 1), f t := by
  have hrec : ∀ m ≤ n, ∫ t in (0 : ℝ)..gridPt n m, f t =
      ∑ j ∈ Finset.range m, ∫ t in gridPt n j..gridPt n (j + 1), f t := by
    intro m
    induction m with
    | zero => intro _; simp [gridPt_zero]
    | succ m ih =>
      intro hm
      have h0m : (0 : ℝ) ≤ gridPt n m := (gridPt_mem_Icc (by omega : m ≤ n)).1
      have hms : gridPt n m ≤ gridPt n (m + 1) := (gridPt_lt_succ hn m).le
      have hs1 : gridPt n (m + 1) ≤ 1 := (gridPt_mem_Icc hm).2
      rw [Finset.sum_range_succ, ← ih (by omega)]
      exact (intervalIntegral.integral_add_adjacent_intervals
        (hf.mono_set (uIcc_subset_uIcc left_mem_uIcc (mem_uIcc.mpr (Or.inl ⟨h0m, hms.trans hs1⟩))))
        (hf.mono_set (uIcc_subset_uIcc (mem_uIcc.mpr (Or.inl ⟨h0m, hms.trans hs1⟩))
          (mem_uIcc.mpr (Or.inl ⟨h0m.trans hms, hs1⟩))))).symm
  have h := hrec n le_rfl
  rwa [gridPt_self hn, ← Fin.sum_univ_eq_sum_range] at h

private lemma integral_sub_subOrthoProjFun_mul_eval (n r : ℕ) (hn : 1 ≤ n) (j : Fin n)
    {x : ℝ → ℝ} (hx : IntervalIntegrable x volume (gridPt n j.1) (gridPt n (j.1 + 1)))
    {p : ℝ[X]} (hp : p.natDegree ≤ 2 * r) :
    ∫ t in gridPt n j.1..gridPt n (j.1 + 1),
      (x t - subOrthoProjFun n r hn j x t) * p.eval t = 0 := by
  have hle := (gridPt_lt_succ hn j.1).le
  rw [← integral_sub_orthoProjFun_mul_eval n r hn j hx hp,
    intervalIntegral.integral_of_le hle, intervalIntegral.integral_of_le hle]
  exact setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ by
    rw [orthoProjFun_eq_subOrthoProjFun x (Ioc_subset_subIntervalPart hn j ht)]

private lemma subOrthoProjFun_eq_poly_eval (n r : ℕ) (hn : 1 ≤ n) (j : Fin n) (g : ℝ → ℝ) :
    ∃ p : ℝ[X], p.natDegree ≤ 2 * r ∧ ∀ t : ℝ, p.eval t = subOrthoProjFun n r hn j g t := by
  let L : ℝ[X] := Polynomial.C (2 / meshStep n) * (Polynomial.X - Polynomial.C (gridPt n j.1)) - 1
  have hL_deg : L.natDegree ≤ 1 :=
    (Polynomial.natDegree_sub_le _ _).trans (max_le ((Polynomial.natDegree_C_mul_le _ _).trans
      (by rw [Polynomial.natDegree_X_sub_C])) (by simp))
  let c : Fin (2 * r + 1) → ℝ := fun η ↦
    (∫ s in gridPt n j.1..gridPt n (j.1 + 1), g s * piecewiseLegendreBasis n r hn j η s) *
      ((1 / Real.sqrt (meshStep n)) * Real.sqrt (2 * (η.1 : ℝ) + 1))
  let q : Fin (2 * r + 1) → ℝ[X] := fun η ↦
    Polynomial.C (c η) * (Polynomial.legendre η.1).comp L
  have hq_deg : ∀ η : Fin (2 * r + 1), (q η).natDegree ≤ 2 * r := fun η ↦
    (Polynomial.natDegree_C_mul_le _ _).trans (Polynomial.natDegree_comp_le.trans
      (by rw [Polynomial.natDegree_legendre]; exact (Nat.mul_le_mul_left η.1 hL_deg).trans
            (by omega)))
  have hsum_deg : ∀ s : Finset (Fin (2 * r + 1)), (∑ η ∈ s, q η).natDegree ≤ 2 * r := by
    intro s; induction s using Finset.induction_on with
    | empty => simp
    | @insert a s _ ih =>
      rw [Finset.sum_insert ‹a ∉ s›]
      exact (Polynomial.natDegree_add_le _ _).trans (max_le (hq_deg a) ih)
  refine ⟨∑ η : Fin (2 * r + 1), q η, hsum_deg Finset.univ, fun t ↦ ?_⟩
  have hev := map_sum (Polynomial.evalRingHom t) q Finset.univ
  simp only [Polynomial.coe_evalRingHom] at hev
  rw [hev]
  refine Finset.sum_congr rfl fun η _ ↦ ?_
  simp only [q, c, L, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_comp,
    Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_one,
    Polynomial.shiftedLegendreOrthonormal_apply]
  rw [show 2 / meshStep n * (t - gridPt n j.1) - 1 = 2 * affineToUnit n j t - 1 by
    rw [affineToUnit_def]; ring]
  ring

private lemma integral_mul_sub_subOrthoProjFun_eq_const (n r : ℕ) (hn : 1 ≤ n) (j : Fin n)
    {g w : ℝ → ℝ} (hg : ContinuousOn g (subInterval n j))
    (hw : IntervalIntegrable w volume (gridPt n j.1) (gridPt n (j.1 + 1))) (c : ℝ) :
    ∫ t in gridPt n j.1..gridPt n (j.1 + 1), g t * (w t - subOrthoProjFun n r hn j w t) =
      ∫ t in gridPt n j.1..gridPt n (j.1 + 1),
        (g t - c) * (w t - subOrthoProjFun n r hn j w t) := by
  have horth : ∫ t in gridPt n j.1..gridPt n (j.1 + 1),
      c * (w t - subOrthoProjFun n r hn j w t) = 0 := by
    have h0 := integral_sub_subOrthoProjFun_mul_eval n r hn j hw (p := Polynomial.C c) (by simp)
    simpa [mul_comm] using h0
  obtain ⟨pw, _, hpw⟩ := subOrthoProjFun_eq_poly_eval n r hn j w
  have hPw_cont : Continuous (subOrthoProjFun n r hn j w) := by
    simpa [hpw] using pw.continuous
  have hsub_int : IntervalIntegrable (fun t ↦ w t - subOrthoProjFun n r hn j w t) volume
      (gridPt n j.1) (gridPt n (j.1 + 1)) :=
    hw.sub (hPw_cont.intervalIntegrable _ _)
  have hg_uicc : ContinuousOn g (uIcc (gridPt n j.1) (gridPt n (j.1 + 1))) := by
    simpa [uIcc_of_le (gridPt_lt_succ hn j.1).le, subInterval_def] using hg
  have h1 : IntervalIntegrable (fun t ↦ g t * (w t - subOrthoProjFun n r hn j w t)) volume
      (gridPt n j.1) (gridPt n (j.1 + 1)) := hsub_int.continuousOn_mul hg_uicc
  have hsub_fn : (fun t ↦ (g t - c) * (w t - subOrthoProjFun n r hn j w t)) =
      fun t ↦ g t * (w t - subOrthoProjFun n r hn j w t) -
        c * (w t - subOrthoProjFun n r hn j w t) := funext fun t ↦ by ring
  rw [hsub_fn, intervalIntegral.integral_sub h1 (hsub_int.const_mul c), horth, sub_zero]

lemma integral_mul_sub_subOrthoProjFun_eq_sub (n r : ℕ) (hn : 1 ≤ n) (j : Fin n)
    {g w : ℝ → ℝ} (hg : ContinuousOn g (subInterval n j))
    (hw : IntervalIntegrable w volume (gridPt n j.1) (gridPt n (j.1 + 1))) :
    ∫ t in gridPt n j.1..gridPt n (j.1 + 1), g t * (w t - subOrthoProjFun n r hn j w t) =
      ∫ t in gridPt n j.1..gridPt n (j.1 + 1),
        (g t - subOrthoProjFun n r hn j g t) * (w t - subOrthoProjFun n r hn j w t) := by
  obtain ⟨pg, hpg_deg, hpg⟩ := subOrthoProjFun_eq_poly_eval n r hn j g
  obtain ⟨pw, _, hpw⟩ := subOrthoProjFun_eq_poly_eval n r hn j w
  have horth : ∫ t in gridPt n j.1..gridPt n (j.1 + 1),
      subOrthoProjFun n r hn j g t * (w t - subOrthoProjFun n r hn j w t) = 0 := by
    have h0 := integral_sub_subOrthoProjFun_mul_eval n r hn j hw hpg_deg
    simpa [hpw, hpg, mul_comm] using h0
  have hPw_cont : Continuous (subOrthoProjFun n r hn j w) := by simpa [hpw] using pw.continuous
  have hPg_cont : Continuous (subOrthoProjFun n r hn j g) := by simpa [hpg] using pg.continuous
  have hsub_int : IntervalIntegrable (fun t ↦ w t - subOrthoProjFun n r hn j w t) volume
      (gridPt n j.1) (gridPt n (j.1 + 1)) := hw.sub (hPw_cont.intervalIntegrable _ _)
  have hg_uicc : ContinuousOn g (uIcc (gridPt n j.1) (gridPt n (j.1 + 1))) := by
    simpa [uIcc_of_le (gridPt_lt_succ hn j.1).le, subInterval_def] using hg
  have h1 := hsub_int.continuousOn_mul hg_uicc
  have h2 := hsub_int.continuousOn_mul hPg_cont.continuousOn
  have hsub_fn : (fun t ↦ (g t - subOrthoProjFun n r hn j g t) *
        (w t - subOrthoProjFun n r hn j w t)) =
      fun t ↦ g t * (w t - subOrthoProjFun n r hn j w t) -
        subOrthoProjFun n r hn j g t * (w t - subOrthoProjFun n r hn j w t) :=
    funext fun t ↦ by ring
  rw [hsub_fn, intervalIntegral.integral_sub h1 h2, horth, sub_zero]

private lemma integral_mul_sub_subOrthoProjFun_eq_left (n r : ℕ) (hn : 1 ≤ n) (j : Fin n)
    {g w : ℝ → ℝ} (hg : ContinuousOn g (subInterval n j))
    (hw : IntervalIntegrable w volume (gridPt n j.1) (gridPt n (j.1 + 1))) :
    ∫ t in gridPt n j.1..gridPt n (j.1 + 1), g t * (w t - subOrthoProjFun n r hn j w t) =
      ∫ t in gridPt n j.1..gridPt n (j.1 + 1),
        (g t - subOrthoProjFun n r hn j g t) * w t := by
  obtain ⟨pg, _, hpg⟩ := subOrthoProjFun_eq_poly_eval n r hn j g
  obtain ⟨pw, hpw_deg, hpw⟩ := subOrthoProjFun_eq_poly_eval n r hn j w
  have hg_uicc : ContinuousOn g (uIcc (gridPt n j.1) (gridPt n (j.1 + 1))) := by
    simpa [uIcc_of_le (gridPt_lt_succ hn j.1).le, subInterval_def] using hg
  have horth : ∫ t in gridPt n j.1..gridPt n (j.1 + 1),
      (g t - subOrthoProjFun n r hn j g t) * subOrthoProjFun n r hn j w t = 0 := by
    have h0 := integral_sub_subOrthoProjFun_mul_eval n r hn j hg_uicc.intervalIntegrable hpw_deg
    simpa [hpw] using h0
  have hPg_cont : Continuous (subOrthoProjFun n r hn j g) := by simpa [hpg] using pg.continuous
  have hPw_cont : Continuous (subOrthoProjFun n r hn j w) := by simpa [hpw] using pw.continuous
  have h1 : IntervalIntegrable (fun t ↦ (g t - subOrthoProjFun n r hn j g t) * w t) volume
      (gridPt n j.1) (gridPt n (j.1 + 1)) :=
    hw.continuousOn_mul (hg_uicc.sub hPg_cont.continuousOn)
  have h2 : IntervalIntegrable
      (fun t ↦ (g t - subOrthoProjFun n r hn j g t) * subOrthoProjFun n r hn j w t) volume
      (gridPt n j.1) (gridPt n (j.1 + 1)) :=
    ((hg_uicc.sub hPg_cont.continuousOn).mul hPw_cont.continuousOn).intervalIntegrable
  have hsub_fn : (fun t ↦ (g t - subOrthoProjFun n r hn j g t) *
        (w t - subOrthoProjFun n r hn j w t)) =
      fun t ↦ (g t - subOrthoProjFun n r hn j g t) * w t -
        (g t - subOrthoProjFun n r hn j g t) * subOrthoProjFun n r hn j w t :=
    funext fun t ↦ by ring
  rw [integral_mul_sub_subOrthoProjFun_eq_sub n r hn j hg hw, hsub_fn,
    intervalIntegral.integral_sub h1 h2, horth, sub_zero]

private lemma abs_subOrthoProjFun_le (n r : ℕ) (hn : 1 ≤ n) (j : Fin n) (u : UnitLInf)
    {t : ℝ} (ht : t ∈ subInterval n j) :
    |subOrthoProjFun n r hn j u t| ≤ 2 * (2 * (r : ℝ) + 1) ^ 2 * ‖u‖ := by
  rw [subOrthoProjFun_def]
  have hle := (gridPt_lt_succ hn j.1).le
  have hterm (η : Fin (2 * r + 1)) :
      |(∫ s in gridPt n j.1..gridPt n (j.1 + 1), u s * piecewiseLegendreBasis n r hn j η s) *
        ((1 / Real.sqrt (meshStep n)) *
          Polynomial.shiftedLegendreOrthonormal η.1 (affineToUnit n j t))| ≤
        2 * (2 * (r : ℝ) + 1) * ‖u‖ := by
    rw [abs_mul, intervalIntegral.integral_of_le hle]
    have hae : ∀ᵐ s ∂volume.restrict (Ioc (gridPt n j.1) (gridPt n (j.1 + 1))),
        ‖u s * piecewiseLegendreBasis n r hn j η s‖ ≤
          ‖u‖ * ((1 / Real.sqrt (meshStep n)) * Real.sqrt (2 * (η.1 : ℝ) + 1)) := by
      have hae_u : ∀ᵐ s ∂volume.restrict unitIcc, ‖u s‖ ≤ ‖u‖ := Lp.ae_norm_le_norm_top u
      have hmono := Measure.restrict_mono
        (Ioc_subset_Icc_self.trans (subInterval_subset j)) le_rfl (μ := volume)
      filter_upwards [ae_mono hmono hae_u] with s hs
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul hs (abs_piecewiseLegendreBasis_le n r hn j η s)
        (abs_nonneg _) (norm_nonneg u)
    have hint_le : |∫ s in Ioc (gridPt n j.1) (gridPt n (j.1 + 1)),
        u s * piecewiseLegendreBasis n r hn j η s| ≤
        Real.sqrt (meshStep n) * Real.sqrt (2 * (η.1 : ℝ) + 1) * ‖u‖ := by
      refine (norm_integral_le_of_norm_le
        (integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)) hae).trans_eq ?_
      rw [setIntegral_const, Measure.real, Real.volume_Ioc,
        ENNReal.toReal_ofReal (sub_nonneg.mpr hle), gridPt_succ, add_sub_cancel_left, smul_eq_mul]
      have hsq : Real.sqrt (meshStep n) ≠ 0 := (Real.sqrt_pos.mpr (meshStep_pos hn)).ne'
      have hm : meshStep n * (1 / Real.sqrt (meshStep n)) = Real.sqrt (meshStep n) := by
        calc meshStep n * (1 / Real.sqrt (meshStep n))
            = (Real.sqrt (meshStep n) * Real.sqrt (meshStep n)) * (1 / Real.sqrt (meshStep n)) := by
                rw [Real.mul_self_sqrt (meshStep_nonneg n)]
          _ = Real.sqrt (meshStep n) := by field_simp [hsq]
      calc meshStep n * (‖u‖ * ((1 / Real.sqrt (meshStep n)) * Real.sqrt (2 * (η.1 : ℝ) + 1)))
          = (meshStep n * (1 / Real.sqrt (meshStep n))) * Real.sqrt (2 * (η.1 : ℝ) + 1) * ‖u‖ := by
              ring
        _ = Real.sqrt (meshStep n) * Real.sqrt (2 * (η.1 : ℝ) + 1) * ‖u‖ := by rw [hm]
    have hpt : |(1 / Real.sqrt (meshStep n)) *
        Polynomial.shiftedLegendreOrthonormal η.1 (affineToUnit n j t)| ≤
        (1 / Real.sqrt (meshStep n)) * Real.sqrt (2 * (η.1 : ℝ) + 1) := by
      rw [abs_mul, abs_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left (Polynomial.abs_shiftedLegendreOrthonormal_le η.1
        ((affineToUnit_mem_Icc_iff hn j).mpr ht)) (by positivity)
    refine (mul_le_mul hint_le hpt (abs_nonneg _) (by positivity)).trans ?_
    have hsq_h : Real.sqrt (meshStep n) * (1 / Real.sqrt (meshStep n)) = 1 :=
      mul_one_div_cancel (Real.sqrt_pos.mpr (meshStep_pos hn)).ne'
    have hsq_η : Real.sqrt (2 * (η.1 : ℝ) + 1) * Real.sqrt (2 * (η.1 : ℝ) + 1) =
        2 * (η.1 : ℝ) + 1 := Real.mul_self_sqrt (by positivity)
    rw [show (Real.sqrt (meshStep n) * Real.sqrt (2 * (η.1 : ℝ) + 1) * ‖u‖) *
        ((1 / Real.sqrt (meshStep n)) * Real.sqrt (2 * (η.1 : ℝ) + 1)) =
        (2 * (η.1 : ℝ) + 1) * ‖u‖ from by
      calc _ = (Real.sqrt (meshStep n) * (1 / Real.sqrt (meshStep n))) *
            (Real.sqrt (2 * (η.1 : ℝ) + 1) * Real.sqrt (2 * (η.1 : ℝ) + 1)) * ‖u‖ := by ring
        _ = _ := by rw [hsq_h, hsq_η, one_mul] ]
    have hη_le : (η.1 : ℝ) ≤ 2 * (r : ℝ) := by
      have h1 : η.1 ≤ 2 * r := Nat.lt_succ_iff.mp η.2
      exact_mod_cast h1
    exact mul_le_mul_of_nonneg_right (by linarith [hη_le]) (norm_nonneg u)
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun η _ ↦ hterm η).trans_eq ?_)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add,
    Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]; ring

lemma slice_subOrthoProj_le_of_contDiff {r β m : ℕ} (_hβ1 : 1 ≤ β) (_hβ2 : β ≤ 2 * r + 1)
    {F₁ F₂ : ℝ × ℝ → ℝ} (hF₁ : ContDiffOn ℝ m F₁ omegaLower) (hF₂ : ContDiffOn ℝ m F₂ omegaUpper)
    (hβm : β ≤ m) {M : ℝ} (_hM : 0 ≤ M)
    (hbd₁ : ∀ p ∈ omegaLower, |partialDerivWithin2D 0 β F₁ omegaLower p| ≤ M)
    (hbd₂ : ∀ p ∈ omegaUpper, |partialDerivWithin2D 0 β F₂ omegaUpper p| ≤ M)
    {C₃ : ℝ} (hC₃_pos : 0 < C₃)
    (hC₃ : ∀ (n : ℕ) (hn : 1 ≤ n) (j : Fin n) (x : ℝ → ℝ),
      ContDiffOn ℝ β x (subInterval n j) → ∀ t ∈ subInterval n j,
        |x t - subOrthoProjFun n r hn j x t| ≤
          C₃ * sSup ((fun s ↦ |iteratedDerivWithin β x (subInterval n j) s|) ''
            subInterval n j) * (meshStep n) ^ β)
    {n : ℕ} (hn : 1 ≤ n) {i j : Fin n} (hij : j ≠ i) {s : ℝ} (hs : s ∈ subIntervalPart n hn i)
    {t : ℝ} (ht : t ∈ Ioo (gridPt n j.1) (gridPt n (j.1 + 1))) :
    |greensPiecewiseKernel F₁ F₂ s t -
        subOrthoProjFun n r hn j (fun u ↦ greensPiecewiseKernel F₁ F₂ s u) t| ≤
      C₃ * M * (meshStep n) ^ β := by
  have hs_icc : s ∈ unitIcc := subIntervalPart_subset_Icc hn i hs
  have hs_sub : s ∈ subInterval n i := subIntervalPart_subset_subInterval hn i hs
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
  · have hjs : gridPt n (j.1 + 1) ≤ s := (gridPt_mono n (Nat.succ_le_of_lt hlt)).trans hs_sub.1
    have hcongr : ∀ u ∈ subInterval n j, greensPiecewiseKernel F₁ F₂ s u = F₁ (s, u) :=
      fun u hu ↦ greensPiecewiseKernel_of_le F₁ F₂ (hu.2.trans hjs)
    have hproj_eq : subOrthoProjFun n r hn j (fun u ↦ greensPiecewiseKernel F₁ F₂ s u) t =
        subOrthoProjFun n r hn j (fun u ↦ F₁ (s, u)) t := by
      rw [subOrthoProjFun_def, subOrthoProjFun_def]; refine Finset.sum_congr rfl fun η _ ↦ ?_
      congr 1; refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun u hu ↦ ?_)
      rw [uIoc_of_le (gridPt_lt_succ hn j.1).le] at hu
      rw [hcongr u (Ioc_subset_Icc_self hu)]
    rw [hcongr t (Ioo_subset_Icc_self ht), hproj_eq]
    have hmaps : MapsTo (fun u ↦ (s, u)) (subInterval n j) omegaLower :=
      fun u hu ↦ ⟨(gridPt_mem_Icc j.2.le).1.trans hu.1, hu.2.trans hjs, hs_icc.2⟩
    have hsl := contDiffOn_and_iteratedDerivWithin_slice uniqueDiffOn_omegaLower hF₁
      (gridPt_lt_succ hn j.1) hmaps β hβm
    refine (hC₃ n hn j (fun u ↦ F₁ (s, u)) hsl.1 t (Ioo_subset_Icc_self ht)).trans ?_
    have hsup : sSup ((fun u ↦ |iteratedDerivWithin β (fun v ↦ F₁ (s, v)) (subInterval n j) u|) ''
        subInterval n j) ≤ M := by
      refine csSup_le (Set.Nonempty.image _ ⟨gridPt n j.1, le_rfl, (gridPt_lt_succ hn j.1).le⟩) ?_
      rintro _ ⟨u, hu, rfl⟩
      rw [subInterval_def] at hu ⊢; dsimp only
      rw [hsl.2 u hu]; exact hbd₁ (s, u) (hmaps hu)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsup hC₃_pos.le)
      (pow_nonneg (meshStep_nonneg n) β)
  · have hsj : s ≤ gridPt n j.1 := hs_sub.2.trans (gridPt_mono n (Nat.succ_le_of_lt hgt))
    have hproj_eq : subOrthoProjFun n r hn j (fun u ↦ greensPiecewiseKernel F₁ F₂ s u) t =
        subOrthoProjFun n r hn j (fun u ↦ F₂ (s, u)) t := by
      rw [subOrthoProjFun_def, subOrthoProjFun_def]; refine Finset.sum_congr rfl fun η _ ↦ ?_
      congr 1; refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun u hu ↦ ?_)
      rw [uIoc_of_le (gridPt_lt_succ hn j.1).le] at hu
      rw [greensPiecewiseKernel_of_gt F₁ F₂ (hsj.trans_lt hu.1)]
    rw [greensPiecewiseKernel_of_gt F₁ F₂ (hsj.trans_lt ht.1), hproj_eq]
    have hmaps : MapsTo (fun u ↦ (s, u)) (subInterval n j) omegaUpper :=
      fun u hu ↦ ⟨hs_icc.1, hsj.trans hu.1, hu.2.trans (gridPt_mem_Icc j.2).2⟩
    have hsl := contDiffOn_and_iteratedDerivWithin_slice uniqueDiffOn_omegaUpper hF₂
      (gridPt_lt_succ hn j.1) hmaps β hβm
    refine (hC₃ n hn j (fun u ↦ F₂ (s, u)) hsl.1 t (Ioo_subset_Icc_self ht)).trans ?_
    have hsup : sSup ((fun u ↦ |iteratedDerivWithin β (fun v ↦ F₂ (s, v)) (subInterval n j) u|) ''
        subInterval n j) ≤ M := by
      refine csSup_le (Set.Nonempty.image _ ⟨gridPt n j.1, le_rfl, (gridPt_lt_succ hn j.1).le⟩) ?_
      rintro _ ⟨u, hu, rfl⟩
      rw [subInterval_def] at hu ⊢; dsimp only
      rw [hsl.2 u hu]; exact hbd₂ (s, u) (hmaps hu)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsup hC₃_pos.le)
      (pow_nonneg (meshStep_nonneg n) β)

private noncomputable abbrev orthoProjUnit (n r : ℕ) (hn : 1 ≤ n) : UnitLInf →L[ℝ] UnitLInf :=
  orthoProjLInf n r hn

private lemma fredholmLInfToCont_sub_orthoProj_eq_sum {r : ℕ} {κ₁ κ₂ : ℝ × ℝ → ℝ}
    (hκ : IsGreensKernel r κ₁ κ₂) (n : ℕ) (hn : 1 ≤ n) (u : UnitLInf) (s : unitIcc) :
    fredholmLInfToCont hκ ((1 - orthoProjUnit n r hn) u) s =
      ∑ j : Fin n, ∫ t in gridPt n j.1..gridPt n (j.1 + 1),
        greensPiecewiseKernel κ₁ κ₂ s.1 t * (u t - subOrthoProjFun n r hn j u t) := by
  have hsub : (1 - orthoProjUnit n r hn) u = u - orthoProjUnit n r hn u := rfl
  rw [hsub, fredholmLInfToCont_apply]
  have hK_cont : ContinuousOn (fun t ↦ greensPiecewiseKernel κ₁ κ₂ s.1 t) unitIcc :=
    (continuousOn_greensPiecewiseKernel_of_isGreensKernel hκ).comp
      (continuous_const.prodMk continuous_id).continuousOn fun _ ht ↦ ⟨s.2, ht⟩
  have hR_int : IntervalIntegrable (fun t ↦ greensPiecewiseKernel κ₁ κ₂ s.1 t *
      (u t - orthoProjFun n r hn u t)) volume 0 1 := by
    have hu_int : IntervalIntegrable (u : ℝ → ℝ) volume 0 1 := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one, IntegrableOn,
        ← inter_eq_left.mpr Ioc_subset_Icc_self, ← Measure.restrict_restrict measurableSet_Ioc]
      exact ((Lp.memLp u).integrable (le_top : (1 : ℝ≥0∞) ≤ ⊤)).integrableOn
    have hP_int : IntervalIntegrable (orthoProjFun n r hn u) volume 0 1 := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one, IntegrableOn,
        ← inter_eq_left.mpr Ioc_subset_Icc_self, ← Measure.restrict_restrict measurableSet_Ioc]
      exact (((Lp.memLp (orthoProjLInf n r hn u)).ae_eq
        (orthoProjLInf_ae_eq_orthoProjFun n r hn u)).integrable
        (le_top : (1 : ℝ≥0∞) ≤ ⊤)).integrableOn
    exact (hu_int.sub hP_int).continuousOn_mul (by simpa [uIcc_of_le zero_le_one] using hK_cont)
  have hae : ∀ᵐ t ∂volume, t ∈ uIoc 0 1 →
      greensPiecewiseKernel κ₁ κ₂ s.1 t * (u - orthoProjUnit n r hn u) t =
        greensPiecewiseKernel κ₁ κ₂ s.1 t * (u t - orthoProjFun n r hn u t) := by
    have hae_sub : ((u - orthoProjUnit n r hn u : UnitLInf) : ℝ → ℝ) =ᵐ[unitMeasure]
        fun t ↦ u t - orthoProjFun n r hn u t :=
      (Lp.coeFn_sub u (orthoProjUnit n r hn u)).trans
        ((Filter.EventuallyEq.refl _ (u : ℝ → ℝ)).sub (orthoProjLInf_ae_eq_orthoProjFun n r hn u))
    have hmono : ∀ᵐ t ∂volume.restrict unitIcc,
        ((u - orthoProjUnit n r hn u : UnitLInf) : ℝ → ℝ) t =
          u t - orthoProjFun n r hn u t := hae_sub
    rw [← ae_restrict_iff' measurableSet_uIoc, uIoc_of_le zero_le_one]
    filter_upwards [ae_mono (Measure.restrict_mono Ioc_subset_Icc_self le_rfl) hmono] with t ht
    rw [ht]
  rw [intervalIntegral.integral_congr_ae hae, integral_unit_eq_sum_subInterval hn hR_int]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hle := (gridPt_lt_succ hn j.1).le
  rw [intervalIntegral.integral_of_le hle, intervalIntegral.integral_of_le hle]
  exact setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ by
    rw [orthoProjFun_eq_subOrthoProjFun u (Ioc_subset_subIntervalPart hn j ht)]

private lemma meshStep_pow_le_of_le {n a b : ℕ} (hn : 1 ≤ n) (hab : a ≤ b) :
    (meshStep n) ^ b ≤ (meshStep n) ^ a :=
  pow_le_pow_of_le_one (meshStep_nonneg n)
    (by rw [meshStep_def, div_le_one (Nat.cast_pos.mpr hn)]; exact_mod_cast hn) hab

lemma card_erase_mul_meshStep_le (n : ℕ) (hn : 1 ≤ n) (i : Fin n) :
    ((Finset.univ.erase i).card : ℝ) * meshStep n ≤ 1 := by
  rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
  have h1 : ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n 1
  calc ((n - 1 : ℕ) : ℝ) * meshStep n
      ≤ (n : ℝ) * meshStep n := mul_le_mul_of_nonneg_right h1 (meshStep_nonneg n)
    _ = 1 := by rw [meshStep_def]; exact mul_one_div_cancel (Nat.cast_ne_zero.mpr (by omega))

private lemma exists_fredholmContOp_sub_orthoProj_bound_of_contDiff_order
    {r β : ℕ} (hβ1 : 1 ≤ β) (hβ2 : β ≤ 2 * r + 1) {κ₁ κ₂ : ℝ × ℝ → ℝ}
    (hκ : IsGreensKernel r κ₁ κ₂) :
    ∃ C > 0, ∀ (n : ℕ) (hn : 1 ≤ n) (x : C(unitIcc, ℝ)),
      ContDiffOn ℝ β (fun t ↦ x (Set.projIcc 0 1 zero_le_one t)) unitIcc →
      ‖fredholmContOp hκ x - fredholmLInfToCont hκ (orthoProjLInf n r hn (unitContToLInf x))‖ ≤
        C * sSup ((fun s ↦ |iteratedDerivWithin β (fun t ↦ x (Set.projIcc 0 1 zero_le_one t))
          unitIcc s|) '' unitIcc) * (meshStep n) ^ (min (2 * β) (β + 2)) := by
  obtain ⟨C₃, hC₃_pos, hC₃⟩ := exists_subOrthoProj_error_const r β hβ1 hβ2
  obtain ⟨C₃', hC₃'_pos, hC₃'⟩ := exists_subOrthoProj_error_const_on_subInterval r β hβ1 hβ2
  let C₁ : ℝ := greensKernelConst r κ₁ κ₂
  have hC₁ : 0 ≤ C₁ := greensKernelConst_nonneg r κ₁ κ₂
  have hbd_k := abs_partialDerivWithin2D_le_greensKernelConst hκ (j := 0) (k := β)
    (by exact Nat.le_succ_of_le (by omega))
  refine ⟨C₁ * C₃ + C₃' * C₁ * C₃ + 1, by positivity, fun n hn x hx ↦ ?_⟩
  let x_ext : ℝ → ℝ := fun t ↦ x (Set.projIcc 0 1 zero_le_one t)
  let S_x : ℝ := sSup ((fun s ↦ |iteratedDerivWithin β x_ext unitIcc s|) '' unitIcc)
  have hSx : 0 ≤ S_x := sSup_iteratedDerivWithin_nonneg hx
  have hSx_sub (j : Fin n) :
      sSup ((fun s ↦ |iteratedDerivWithin β x_ext (Icc 0 1) s|) '' subInterval n j) ≤ S_x := by
    refine csSup_le (Set.Nonempty.image _ ⟨gridPt n j.1, le_rfl, (gridPt_lt_succ hn j.1).le⟩) ?_
    rintro _ ⟨v, hv, rfl⟩
    exact le_csSup (isCompact_unitIcc.image_of_continuousOn
      ((hx.continuousOn_iteratedDerivWithin le_rfl uniqueDiffOn_unitIcc).abs)).bddAbove
      ⟨v, subInterval_subset j hv, rfl⟩
  have hh : 0 ≤ meshStep n := meshStep_nonneg n
  have heq_op : fredholmContOp hκ x -
      fredholmLInfToCont hκ (orthoProjLInf n r hn (unitContToLInf x)) =
      fredholmLInfToCont hκ ((1 - orthoProjUnit n r hn) (unitContToLInf x)) := by
    have hsub : (1 - orthoProjUnit n r hn) (unitContToLInf x) =
        unitContToLInf x - orthoProjUnit n r hn (unitContToLInf x) := rfl
    rw [hsub, map_sub]; rfl
  rw [heq_op, ContinuousMap.norm_le _ (by positivity)]
  intro s
  obtain ⟨i, hi, -⟩ := exists_unique_mem_subIntervalPart hn s.2
  have hK_cont : ContinuousOn (fun t ↦ greensPiecewiseKernel κ₁ κ₂ s.1 t) unitIcc :=
    (continuousOn_greensPiecewiseKernel_of_isGreensKernel hκ).comp
      (continuous_const.prodMk continuous_id).continuousOn fun _ ht ↦ ⟨s.2, ht⟩
  have hae_x : (unitContToLInf x : ℝ → ℝ) =ᵐ[volume.restrict unitIcc] x_ext :=
    unitContToLInf_ae_eq x
  have hsub_eq : ∀ j : Fin n, subOrthoProjFun n r hn j (unitContToLInf x) =
      subOrthoProjFun n r hn j x_ext := fun j ↦ by
    funext t; rw [subOrthoProjFun_def, subOrthoProjFun_def]
    refine Finset.sum_congr rfl fun η _ ↦ ?_
    congr 1; refine intervalIntegral.integral_congr_ae ?_
    rw [← ae_restrict_iff' measurableSet_uIoc, uIoc_of_le (gridPt_lt_succ hn j.1).le]
    filter_upwards [ae_mono (Measure.restrict_mono
      (Ioc_subset_Icc_self.trans (subInterval_subset j)) le_rfl) hae_x] with v hv; rw [hv]
  have hcell (j : Fin n) :
      ∫ t in gridPt n j.1..gridPt n (j.1 + 1),
        greensPiecewiseKernel κ₁ κ₂ s.1 t * ((unitContToLInf x) t -
          subOrthoProjFun n r hn j (unitContToLInf x) t) =
      ∫ t in gridPt n j.1..gridPt n (j.1 + 1),
        greensPiecewiseKernel κ₁ κ₂ s.1 t * (x_ext t - subOrthoProjFun n r hn j x_ext t) := by
    have hle := (gridPt_lt_succ hn j.1).le
    rw [intervalIntegral.integral_of_le hle, intervalIntegral.integral_of_le hle]
    refine setIntegral_congr_ae measurableSet_Ioc ?_
    rw [← ae_restrict_iff' measurableSet_Ioc]
    filter_upwards [ae_mono (Measure.restrict_mono
      (Ioc_subset_Icc_self.trans (subInterval_subset j)) le_rfl) hae_x] with t ht
    rw [ht, hsub_eq j]
  rw [Real.norm_eq_abs, fredholmLInfToCont_sub_orthoProj_eq_sum hκ n hn (unitContToLInf x) s]
  simp_rw [hcell]
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
  have hx_int (j : Fin n) : IntervalIntegrable x_ext volume (gridPt n j.1) (gridPt n (j.1 + 1)) :=
    (hx.continuousOn.mono (subInterval_subset j)).intervalIntegrable_of_Icc
      (gridPt_lt_succ hn j.1).le
  have hdiag_term : |∫ t in gridPt n i.1..gridPt n (i.1 + 1),
      greensPiecewiseKernel κ₁ κ₂ s.1 t * (x_ext t - subOrthoProjFun n r hn i x_ext t)| ≤
      C₁ * C₃ * S_x * (meshStep n) ^ (min (2 * β) (β + 2)) := by
    rw [integral_mul_sub_subOrthoProjFun_eq_const n r hn i
      (hK_cont.mono (subInterval_subset i)) (hx_int i) (greensPiecewiseKernel κ₁ κ₂ s.1 s.1),
      ← Real.norm_eq_abs]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const
      (C := (C₁ * meshStep n) * (C₃ * S_x * (meshStep n) ^ β)) fun t ht ↦ ?_).trans ?_
    · rw [uIoc_of_le (gridPt_lt_succ hn i.1).le] at ht
      have ht_sub : t ∈ subInterval n i := Ioc_subset_Icc_self ht
      have hs_sub : s.1 ∈ subInterval n i := subIntervalPart_subset_subInterval hn i hi
      have hdist_le : |t - s.1| ≤ meshStep n := by
        have ht2 := ht_sub.2; have hs2 := hs_sub.2; rw [gridPt_succ] at ht2 hs2
        rw [abs_le]; constructor <;> linarith [ht_sub.1, ht2, hs_sub.1, hs2]
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul ((abs_greensKernel_sub_diag_le hκ s.2 (subInterval_subset i ht_sub)).trans
          (mul_le_mul_of_nonneg_left hdist_le hC₁))
        ((hC₃ n hn x_ext hx i t ht_sub).trans
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hSx_sub i) hC₃_pos.le)
            (pow_nonneg hh β)))
        (abs_nonneg _) (by positivity)
    · rw [gridPt_succ, add_sub_cancel_left, abs_of_nonneg hh]
      have hpow_diag : (meshStep n) ^ (β + 2) ≤ (meshStep n) ^ (min (2 * β) (β + 2)) :=
        meshStep_pow_le_of_le hn (Nat.min_le_right _ _)
      calc (C₁ * meshStep n) * (C₃ * S_x * (meshStep n) ^ β) * meshStep n
          = C₁ * C₃ * S_x * (meshStep n) ^ (β + 2) := by
            rw [pow_succ, pow_succ]; ring
        _ ≤ C₁ * C₃ * S_x * (meshStep n) ^ (min (2 * β) (β + 2)) := by gcongr
  have hoff_term (j : Fin n) (hj : j ∈ Finset.univ.erase i) :
      |∫ t in gridPt n j.1..gridPt n (j.1 + 1),
        greensPiecewiseKernel κ₁ κ₂ s.1 t * (x_ext t - subOrthoProjFun n r hn j x_ext t)| ≤
      (C₃' * C₁ * C₃ * S_x * (meshStep n) ^ (min (2 * β) (β + 2))) * meshStep n := by
    rw [integral_mul_sub_subOrthoProjFun_eq_sub n r hn j
      (hK_cont.mono (subInterval_subset j)) (hx_int j), ← Real.norm_eq_abs]
    have hle := (gridPt_lt_succ hn j.1).le
    rw [intervalIntegral.integral_of_le hle]
    have hae : ∀ᵐ t ∂volume.restrict (Ioc (gridPt n j.1) (gridPt n (j.1 + 1))),
        ‖(greensPiecewiseKernel κ₁ κ₂ s.1 t -
            subOrthoProjFun n r hn j (fun u ↦ greensPiecewiseKernel κ₁ κ₂ s.1 u) t) *
          (x_ext t - subOrthoProjFun n r hn j x_ext t)‖ ≤
          (C₃' * C₁ * (meshStep n) ^ β) * (C₃ * S_x * (meshStep n) ^ β) := by
      have hne_end : ∀ᵐ t ∂volume.restrict (Ioc (gridPt n j.1) (gridPt n (j.1 + 1))),
          t ≠ gridPt n (j.1 + 1) := by
        rw [ae_restrict_iff' measurableSet_Ioc, ae_iff]
        have hvol : volume ({gridPt n (j.1 + 1)} : Set ℝ) = 0 := measure_singleton _
        exact measure_mono_null (fun _ h ↦ not_ne_iff.mp (Classical.not_imp.mp h).2) hvol
      filter_upwards [ae_restrict_mem measurableSet_Ioc, hne_end] with t ht hne
      have ht_oo : t ∈ Ioo (gridPt n j.1) (gridPt n (j.1 + 1)) :=
        ⟨ht.1, lt_of_le_of_ne ht.2 hne⟩
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul
        (slice_subOrthoProj_le_of_contDiff hβ1 hβ2 hκ.1 hκ.2.1 (Nat.le_succ_of_le hβ2) hC₁
          hbd_k.1 hbd_k.2 hC₃'_pos hC₃' hn (Finset.ne_of_mem_erase hj) hi ht_oo)
        ((hC₃ n hn x_ext hx j t (Ioc_subset_Icc_self ht)).trans
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hSx_sub j) hC₃_pos.le)
            (pow_nonneg hh β)))
        (abs_nonneg _) (by positivity)
    refine (norm_integral_le_of_norm_le
      (integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)) hae).trans ?_
    rw [setIntegral_const, Measure.real, Real.volume_Ioc,
      ENNReal.toReal_ofReal (sub_nonneg.mpr hle), gridPt_succ, add_sub_cancel_left, smul_eq_mul]
    have hpow_le : (meshStep n) ^ (β + β) ≤ (meshStep n) ^ (min (2 * β) (β + 2)) :=
      meshStep_pow_le_of_le hn (by omega)
    calc meshStep n * ((C₃' * C₁ * (meshStep n) ^ β) * (C₃ * S_x * (meshStep n) ^ β))
        = (C₃' * C₁ * C₃ * S_x * (meshStep n) ^ (β + β)) * meshStep n := by
          rw [pow_add]; ring
      _ ≤ (C₃' * C₁ * C₃ * S_x * (meshStep n) ^ (min (2 * β) (β + 2))) * meshStep n := by
          gcongr
  have hoff_sum : |∑ j ∈ Finset.univ.erase i, ∫ t in gridPt n j.1..gridPt n (j.1 + 1),
      greensPiecewiseKernel κ₁ κ₂ s.1 t * (x_ext t - subOrthoProjFun n r hn j x_ext t)| ≤
      C₃' * C₁ * C₃ * S_x * (meshStep n) ^ (min (2 * β) (β + 2)) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum hoff_term).trans ?_)
    rw [Finset.sum_const, nsmul_eq_mul, mul_left_comm]
    exact mul_le_of_le_one_right (by positivity) (card_erase_mul_meshStep_le n hn i)
  exact (abs_add_le _ _).trans ((add_le_add hdiag_term hoff_sum).trans (by
    have hnonneg : 0 ≤ S_x * (meshStep n) ^ (min (2 * β) (β + 2)) := by positivity
    nlinarith))

/-- **Proposition `pro1` (Case `1 ≤ r`):** For a $C^{2r+2}$ Green's kernel (`1 ≤ r`) and
$x \in C^{2r+1}([0, 1])$,
$\|\mathcal{K}(I - P_n)x\|_\infty \le C_5 \|x^{(2r+1)}\|_\infty h^{2r+3}$. -/
theorem exists_fredholmContOp_sub_orthoProj_bound_of_one_le {r : ℕ} (hr : 1 ≤ r)
    {κ₁ κ₂ : ℝ × ℝ → ℝ} (hκ : IsGreensKernel r κ₁ κ₂) :
    ∃ C₅ > 0, ∀ (n : ℕ) (hn : 1 ≤ n) (x : C(unitIcc, ℝ)),
      ContDiffOn ℝ (2 * r + 1) (fun t ↦ x (Set.projIcc 0 1 zero_le_one t)) unitIcc →
      ‖fredholmContOp hκ x - fredholmLInfToCont hκ (orthoProjLInf n r hn (unitContToLInf x))‖ ≤
        C₅ * sSup ((fun s ↦ |iteratedDerivWithin (2 * r + 1)
          (fun t ↦ x (Set.projIcc 0 1 zero_le_one t)) unitIcc s|) '' unitIcc) *
          (meshStep n) ^ (2 * r + 3) := by
  obtain ⟨C, hC, h⟩ := exists_fredholmContOp_sub_orthoProj_bound_of_contDiff_order
    (r := r) (β := 2 * r + 1) (by omega) le_rfl hκ
  refine ⟨C, hC, fun n hn x hx ↦ ?_⟩
  have h1 := h n hn x (by exact_mod_cast hx)
  rwa [show min (2 * (2 * r + 1)) (2 * r + 1 + 2) = 2 * r + 3 by omega] at h1

/-- **Proposition `pro1` ($C^1$ refinement, all `r : ℕ`):** For any $C^{2r+2}$ Green's kernel and
$x \in C^1([0, 1])$, $\|\mathcal{K}(I - P_n)x\|_\infty \le C_6 \|x'\|_\infty h^2$. -/
theorem exists_fredholmContOp_sub_orthoProj_bound_of_contDiffOne {r : ℕ}
    {κ₁ κ₂ : ℝ × ℝ → ℝ} (hκ : IsGreensKernel r κ₁ κ₂) :
    ∃ C₆ > 0, ∀ (n : ℕ) (hn : 1 ≤ n) (x : C(unitIcc, ℝ)),
      ContDiffOn ℝ 1 (fun t ↦ x (Set.projIcc 0 1 zero_le_one t)) unitIcc →
      ‖fredholmContOp hκ x - fredholmLInfToCont hκ (orthoProjLInf n r hn (unitContToLInf x))‖ ≤
        C₆ * sSup ((fun s ↦ |iteratedDerivWithin 1
          (fun t ↦ x (Set.projIcc 0 1 zero_le_one t)) unitIcc s|) '' unitIcc) *
          (meshStep n) ^ 2 := by
  obtain ⟨C, hC, h⟩ := exists_fredholmContOp_sub_orthoProj_bound_of_contDiff_order
    (r := r) (β := 1) le_rfl (by omega) hκ
  refine ⟨C, hC, fun n hn x hx ↦ ?_⟩
  have h1 := h n hn x hx
  rwa [show min (2 * 1) (1 + 2) = 2 by omega] at h1

/-- **Proposition `pro1` ($L^\infty$ operator bound):** $\|\mathcal{K}(I - P_n)\|_{L^\infty} \le
C_6 h^2$ for `1 ≤ r` and $\|\mathcal{K}(I - P_n)\|_{L^\infty} \le C_6 h$ for `r = 0`. -/
theorem exists_fredholmLInfOp_sub_orthoProj_bound {r : ℕ} {κ₁ κ₂ : ℝ × ℝ → ℝ}
    (hκ : IsGreensKernel r κ₁ κ₂) :
    ∃ C₆ > 0, ∀ (n : ℕ) (hn : 1 ≤ n),
      ‖fredholmLInfOp hκ *
        ((1 : UnitLInf →L[ℝ] UnitLInf) -
          (show UnitLInf →L[ℝ] UnitLInf from orthoProjLInf n r hn))‖ ≤
        C₆ * (meshStep n) ^ (if r = 0 then 1 else 2) := by
  let β : ℕ := if r = 0 then 1 else 2
  have hβ1 : 1 ≤ β := by dsimp [β]; split_ifs <;> omega
  have hβ2 : β ≤ 2 * r + 1 := by dsimp [β]; split_ifs <;> omega
  obtain ⟨C₃, hC₃_pos, hC₃⟩ := exists_subOrthoProj_error_const_on_subInterval r β hβ1 hβ2
  let C₁ : ℝ := greensKernelConst r κ₁ κ₂
  have hC₁ : 0 ≤ C₁ := greensKernelConst_nonneg r κ₁ κ₂
  let C₂ : ℝ := 2 * (2 * (r : ℝ) + 1) ^ 2
  have hC₂ : 0 ≤ C₂ := by positivity
  have hbd_k := abs_partialDerivWithin2D_le_greensKernelConst hκ (j := 0) (k := β)
    (by dsimp [β]; split_ifs <;> omega)
  refine ⟨(1 + C₂) * C₁ + C₃ * C₁ + 1, by positivity, fun n hn ↦ ?_⟩
  have hβ_pos : 0 < (meshStep n) ^ β := pow_pos (meshStep_pos hn) β
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u ↦ ?_
  change ‖unitContToLInf (fredholmLInfToCont hκ ((1 - orthoProjUnit n r hn) u))‖ ≤ _
  rw [norm_unitContToLInf, ContinuousMap.norm_le _ (by positivity)]
  intro s
  obtain ⟨i, hi, -⟩ := exists_unique_mem_subIntervalPart hn s.2
  have hK_cont : ContinuousOn (fun t ↦ greensPiecewiseKernel κ₁ κ₂ s.1 t) unitIcc :=
    (continuousOn_greensPiecewiseKernel_of_isGreensKernel hκ).comp
      (continuous_const.prodMk continuous_id).continuousOn fun _ ht ↦ ⟨s.2, ht⟩
  have hu_int (j : Fin n) : IntervalIntegrable (u : ℝ → ℝ) volume
      (gridPt n j.1) (gridPt n (j.1 + 1)) := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (gridPt_lt_succ hn j.1).le, IntegrableOn,
      ← inter_eq_left.mpr (Ioc_subset_Icc_self.trans (subInterval_subset j)),
      ← Measure.restrict_restrict measurableSet_Ioc]
    exact ((Lp.memLp u).integrable (le_top : (1 : ℝ≥0∞) ≤ ⊤)).integrableOn
  have hae_u (j : Fin n) : ∀ᵐ t ∂volume.restrict (Ioc (gridPt n j.1) (gridPt n (j.1 + 1))),
      |u t| ≤ ‖u‖ := by
    have hae0 : ∀ᵐ t ∂volume.restrict unitIcc, ‖u t‖ ≤ ‖u‖ := Lp.ae_norm_le_norm_top u
    have hmono := Measure.restrict_mono
      (Ioc_subset_Icc_self.trans (subInterval_subset j)) le_rfl (μ := volume)
    filter_upwards [ae_mono hmono hae0] with t ht
    simpa [Real.norm_eq_abs] using ht
  rw [Real.norm_eq_abs, fredholmLInfToCont_sub_orthoProj_eq_sum hκ n hn u s,
    ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
  have hdiag_term : |∫ t in gridPt n i.1..gridPt n (i.1 + 1),
      greensPiecewiseKernel κ₁ κ₂ s.1 t * (u t - subOrthoProjFun n r hn i u t)| ≤
      (1 + C₂) * C₁ * ‖u‖ * (meshStep n) ^ β := by
    rw [integral_mul_sub_subOrthoProjFun_eq_const n r hn i
      (hK_cont.mono (subInterval_subset i)) (hu_int i) (greensPiecewiseKernel κ₁ κ₂ s.1 s.1),
      ← Real.norm_eq_abs]
    have hle := (gridPt_lt_succ hn i.1).le
    rw [intervalIntegral.integral_of_le hle]
    have hae : ∀ᵐ t ∂volume.restrict (Ioc (gridPt n i.1) (gridPt n (i.1 + 1))),
        ‖(greensPiecewiseKernel κ₁ κ₂ s.1 t - greensPiecewiseKernel κ₁ κ₂ s.1 s.1) *
          (u t - subOrthoProjFun n r hn i u t)‖ ≤ (C₁ * meshStep n) * ((1 + C₂) * ‖u‖) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc, hae_u i] with t ht htu
      have ht_sub : t ∈ subInterval n i := Ioc_subset_Icc_self ht
      have hs_sub : s.1 ∈ subInterval n i := subIntervalPart_subset_subInterval hn i hi
      have hdist_le : |t - s.1| ≤ meshStep n := by
        have ht2 := ht_sub.2; have hs2 := hs_sub.2; rw [gridPt_succ] at ht2 hs2
        rw [abs_le]; constructor <;> linarith [ht_sub.1, ht2, hs_sub.1, hs2]
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul ((abs_greensKernel_sub_diag_le hκ s.2 (subInterval_subset i ht_sub)).trans
          (mul_le_mul_of_nonneg_left hdist_le hC₁))
        ((abs_sub _ _).trans (by linarith [abs_subOrthoProjFun_le n r hn i u ht_sub]))
        (abs_nonneg _) (mul_nonneg hC₁ (meshStep_nonneg n))
    refine (norm_integral_le_of_norm_le
      (integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)) hae).trans ?_
    rw [setIntegral_const, Measure.real, Real.volume_Ioc,
      ENNReal.toReal_ofReal (sub_nonneg.mpr hle), gridPt_succ, add_sub_cancel_left, smul_eq_mul]
    have hpow2 : (meshStep n) ^ 2 ≤ (meshStep n) ^ β :=
      meshStep_pow_le_of_le hn (by dsimp [β]; split_ifs <;> omega)
    calc meshStep n * ((C₁ * meshStep n) * ((1 + C₂) * ‖u‖))
        = (1 + C₂) * C₁ * ‖u‖ * (meshStep n) ^ 2 := by ring
      _ ≤ (1 + C₂) * C₁ * ‖u‖ * (meshStep n) ^ β := by gcongr
  have hoff_term (j : Fin n) (hj : j ∈ Finset.univ.erase i) :
      |∫ t in gridPt n j.1..gridPt n (j.1 + 1),
        greensPiecewiseKernel κ₁ κ₂ s.1 t * (u t - subOrthoProjFun n r hn j u t)| ≤
      (C₃ * C₁ * ‖u‖ * (meshStep n) ^ β) * meshStep n := by
    rw [integral_mul_sub_subOrthoProjFun_eq_left n r hn j
      (hK_cont.mono (subInterval_subset j)) (hu_int j), ← Real.norm_eq_abs]
    have hle := (gridPt_lt_succ hn j.1).le
    rw [intervalIntegral.integral_of_le hle]
    have hae : ∀ᵐ t ∂volume.restrict (Ioc (gridPt n j.1) (gridPt n (j.1 + 1))),
        ‖(greensPiecewiseKernel κ₁ κ₂ s.1 t -
            subOrthoProjFun n r hn j (fun v ↦ greensPiecewiseKernel κ₁ κ₂ s.1 v) t) * u t‖ ≤
          (C₃ * C₁ * (meshStep n) ^ β) * ‖u‖ := by
      have hne_end : ∀ᵐ t ∂volume.restrict (Ioc (gridPt n j.1) (gridPt n (j.1 + 1))),
          t ≠ gridPt n (j.1 + 1) := by
        rw [ae_restrict_iff' measurableSet_Ioc, ae_iff]
        have hvol : volume ({gridPt n (j.1 + 1)} : Set ℝ) = 0 := measure_singleton _
        exact measure_mono_null (fun _ h ↦ not_ne_iff.mp (Classical.not_imp.mp h).2) hvol
      filter_upwards [ae_restrict_mem measurableSet_Ioc, hae_u j, hne_end] with t ht htu hne
      have ht_oo : t ∈ Ioo (gridPt n j.1) (gridPt n (j.1 + 1)) :=
        ⟨ht.1, lt_of_le_of_ne ht.2 hne⟩
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul
        (slice_subOrthoProj_le_of_contDiff hβ1 hβ2 hκ.1 hκ.2.1 (Nat.le_succ_of_le hβ2) hC₁
          hbd_k.1 hbd_k.2 hC₃_pos hC₃ hn (Finset.ne_of_mem_erase hj) hi ht_oo)
        htu (abs_nonneg _) (by positivity)
    refine (norm_integral_le_of_norm_le
      (integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)) hae).trans_eq ?_
    rw [setIntegral_const, Measure.real, Real.volume_Ioc,
      ENNReal.toReal_ofReal (sub_nonneg.mpr hle), gridPt_succ, add_sub_cancel_left, smul_eq_mul]
    ring
  have hoff_sum : |∑ j ∈ Finset.univ.erase i, ∫ t in gridPt n j.1..gridPt n (j.1 + 1),
      greensPiecewiseKernel κ₁ κ₂ s.1 t * (u t - subOrthoProjFun n r hn j u t)| ≤
      C₃ * C₁ * ‖u‖ * (meshStep n) ^ β := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum hoff_term).trans ?_)
    rw [Finset.sum_const, nsmul_eq_mul, mul_left_comm]
    exact mul_le_of_le_one_right (by positivity) (card_erase_mul_meshStep_le n hn i)
  exact (abs_add_le _ _).trans ((add_le_add hdiag_term hoff_sum).trans (by
    have hnonneg : 0 ≤ ‖u‖ * (meshStep n) ^ β := by positivity
    nlinarith))

/-- **Proposition `pro1` (Combined statement):** Packages the $O(h^{2r+3})$ superconvergence on
$C^{2r+1}([0, 1])$ for `1 ≤ r`, the $O(h^2)$ bound on $C^1([0, 1])$ for all `r : ℕ`, and the
global $L^\infty$ operator norm bound on $\mathcal{K}(I - P_n)$. -/
theorem exists_fredholmContOp_sub_orthoProj_bound {r : ℕ} {κ₁ κ₂ : ℝ × ℝ → ℝ}
    (hκ : IsGreensKernel r κ₁ κ₂) :
    (1 ≤ r → ∃ C₅ > 0, ∀ (n : ℕ) (hn : 1 ≤ n) (x : C(unitIcc, ℝ)),
      ContDiffOn ℝ (2 * r + 1) (fun t ↦ x (Set.projIcc 0 1 zero_le_one t)) unitIcc →
      ‖fredholmContOp hκ x - fredholmLInfToCont hκ (orthoProjLInf n r hn (unitContToLInf x))‖ ≤
        C₅ * sSup ((fun s ↦ |iteratedDerivWithin (2 * r + 1)
          (fun t ↦ x (Set.projIcc 0 1 zero_le_one t)) unitIcc s|) '' unitIcc) *
          (meshStep n) ^ (2 * r + 3)) ∧
    (∃ C₆ > 0,
      (∀ (n : ℕ) (hn : 1 ≤ n) (x : C(unitIcc, ℝ)),
        ContDiffOn ℝ 1 (fun t ↦ x (Set.projIcc 0 1 zero_le_one t)) unitIcc →
        ‖fredholmContOp hκ x - fredholmLInfToCont hκ (orthoProjLInf n r hn (unitContToLInf x))‖ ≤
          C₆ * sSup ((fun s ↦ |iteratedDerivWithin 1
            (fun t ↦ x (Set.projIcc 0 1 zero_le_one t)) unitIcc s|) '' unitIcc) *
            (meshStep n) ^ 2) ∧
      (∀ (n : ℕ) (hn : 1 ≤ n),
        ‖fredholmLInfOp hκ *
          ((1 : UnitLInf →L[ℝ] UnitLInf) -
            (show UnitLInf →L[ℝ] UnitLInf from orthoProjLInf n r hn))‖ ≤
          C₆ * (meshStep n) ^ (if r = 0 then 1 else 2))) := by
  obtain ⟨C_a, hCa, ha⟩ := exists_fredholmContOp_sub_orthoProj_bound_of_contDiffOne hκ
  obtain ⟨C_b, hCb, hb⟩ := exists_fredholmLInfOp_sub_orthoProj_bound hκ
  refine ⟨fun hr ↦ exists_fredholmContOp_sub_orthoProj_bound_of_one_le hr hκ,
    max C_a C_b, lt_of_lt_of_le hCa (le_max_left _ _), fun n hn x hx ↦ ?_, fun n hn ↦ ?_⟩
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (sSup_iteratedDerivWithin_nonneg hx)) (pow_nonneg (meshStep_nonneg n) 2)
      |>.trans' (ha n hn x hx)
  · exact (hb n hn).trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
      (pow_nonneg (meshStep_nonneg n) _))


end Papers.arxiv_2602_16191

end

end
