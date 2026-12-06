module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaoteng Zhang, Xun Wang, Zhijun Shen, Chao
   Yang, "A third-order multi-moment cell-centered Lagrangian scheme for hydrodynamics with an
   accurate 2D nodal solver", arXiv:2605.04660, https://arxiv.org/abs/2605.04660. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.TimeIntegration.RungeKutta
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Limiting Procedures and SSP Runge–Kutta Time Stepping for LMCV

Formalization of the limiting procedures, TBV smoothness indicator, conservative cell-centroid
linear reconstruction, third-order SSP Runge–Kutta time discretization, and Simpson-impedance
CFL step bound from Section 6 of Zhang–Wang–Shen–Yang, *A third-order multi-moment cell-centered
Lagrangian scheme for hydrodynamics with an accurate 2D nodal solver*
(`main.tex`, lines 1803–1910).

## Main declarations

- **TBV smoothness indicator**: `Papers.arxiv_2605_04660.LagrangianMCV.tbvBoundaryVar`,
  `Papers.arxiv_2605_04660.LagrangianMCV.tbvSmoothnessIndicator`,
  `Papers.arxiv_2605_04660.LagrangianMCV.isSmoothCell`,
  `Papers.arxiv_2605_04660.LagrangianMCV.tbvSmoothnessIndicator_well_posed`,
  `Papers.arxiv_2605_04660.LagrangianMCV.tbvSmoothnessIndicator_antitone`,
  `Papers.arxiv_2605_04660.LagrangianMCV.tbvSmoothnessIndicator_smooth_bound`.
- **Michalak–Gooch limiter, MLP, and conservative reconstruction**:
  `Papers.arxiv_2605_04660.LagrangianMCV.michalakGoochLimiter`,
  `Papers.arxiv_2605_04660.LagrangianMCV.continuous_michalakGoochLimiter`,
  `Papers.arxiv_2605_04660.LagrangianMCV.hasDerivAt_michalakGoochLimiter`,
  `Papers.arxiv_2605_04660.LagrangianMCV.contDiff_michalakGoochLimiter`,
  `Papers.arxiv_2605_04660.LagrangianMCV.michalakGoochLimiter_nonneg`,
  `Papers.arxiv_2605_04660.LagrangianMCV.michalakGoochLimiter_le_one`,
  `Papers.arxiv_2605_04660.LagrangianMCV.michalakGoochLimiter_le_self`,
  `Papers.arxiv_2605_04660.LagrangianMCV.michalakGoochLimiter_monotoneOn`,
  `Papers.arxiv_2605_04660.LagrangianMCV.mlpVertexFactor`,
  `Papers.arxiv_2605_04660.LagrangianMCV.mlpCellFactor`,
  `Papers.arxiv_2605_04660.LagrangianMCV.mlpLimitedValue`,
  `Papers.arxiv_2605_04660.LagrangianMCV.mlp_discrete_maximum_principle`,
  `Papers.arxiv_2605_04660.LagrangianMCV.linearConservativeRecon`,
  `Papers.arxiv_2605_04660.LagrangianMCV.integral_linearConservativeRecon_eq`,
  `Papers.arxiv_2605_04660.LagrangianMCV.integral_linearConservativeRecon_euclidean2_eq`,
  `Papers.arxiv_2605_04660.LagrangianMCV.integral_mlpLimited_linearConservativeRecon_eq`.
- **SSP-RK3 time stepping, CFL bound, and witnesses**:
  `Papers.arxiv_2605_04660.LagrangianMCV.lmcvSSPRK3Stage1`,
  `Papers.arxiv_2605_04660.LagrangianMCV.lmcvSSPRK3Stage2`,
  `Papers.arxiv_2605_04660.LagrangianMCV.lmcvSSPRK3`,
  `Papers.arxiv_2605_04660.LagrangianMCV.lmcvSSPRK3_eq_shuOsherStages`,
  `Papers.arxiv_2605_04660.LagrangianMCV.lmcvSSPRK3_strong_stability`,
  `Papers.arxiv_2605_04660.LagrangianMCV.lmcvSSPRK3_butcher_equivalence`,
  `Papers.arxiv_2605_04660.LagrangianMCV.lmcvCFLBound`,
  `Papers.arxiv_2605_04660.LagrangianMCV.lmcvCFLBound_pos`,
  `Papers.arxiv_2605_04660.LagrangianMCV.lmcvCFLBound_const`,
  `Papers.arxiv_2605_04660.LagrangianMCV.mlp_dmp_witness`,
  `Papers.arxiv_2605_04660.LagrangianMCV.lmcvSSPRK3_tvd_witness`.

## Source correspondence

- `main.tex`, Section 6 (lines 1803–1910):
  - Section 6.1 (lines 1806–1866): TBV ratio & indicator (lines 1811–1825: `tbvBoundaryVar`,
    `tbvSmoothnessIndicator`, `isSmoothCell`, `tbvSmoothnessIndicator_well_posed`,
    `tbvSmoothnessIndicator_antitone`, `tbvSmoothnessIndicator_smooth_bound`); centroid linear
    reconstruction (lines 1829–1831: `linearConservativeRecon`,
    `integral_linearConservativeRecon_eq`, `integral_linearConservativeRecon_euclidean2_eq`);
    MLP limiting (lines 1838–1856) & Michalak–Gooch limiter (lines 1859–1862:
    `michalakGoochLimiter`, `mlpVertexFactor`, `mlpCellFactor`, `mlpLimitedValue`,
    `mlp_discrete_maximum_principle`, `mlp_dmp_witness`).
  - Section 6.2 (lines 1867–1895): 3-stage SSP-RK3 (lines 1871–1889:
    `lmcvSSPRK3Stage1`, `lmcvSSPRK3Stage2`, `lmcvSSPRK3`, `lmcvSSPRK3_eq_shuOsherStages`,
    `lmcvSSPRK3_strong_stability`, `lmcvSSPRK3_butcher_equivalence`, `lmcvSSPRK3_tvd_witness`);
    Simpson-impedance CFL condition (lines 1891–1895: `lmcvCFLBound`, `lmcvCFLBound_pos`,
    `lmcvCFLBound_const`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2605_04660

namespace LagrangianMCV

open MeasureTheory

/-! ### Total Boundary Variation Smoothness Indicator -/
section TBVIndicator

/-- Total boundary variation `TBV^i(φ)` over a finite neighbor index set `N`, defined as
`(∑ j ∈ N, edgeJumpAvg j ^ β) / ∑ j ∈ N, avgDiff j ^ β`. -/
noncomputable def tbvBoundaryVar {ι : Type*} (N : Finset ι)
    (edgeJumpAvg avgDiff : ι → ℝ) (β : ℕ) : ℝ :=
  (∑ j ∈ N, edgeJumpAvg j ^ β) / ∑ j ∈ N, avgDiff j ^ β
/-- Definitional unfolding of `tbvBoundaryVar`. -/
lemma tbvBoundaryVar_def {ι : Type*} (N : Finset ι) (edgeJumpAvg avgDiff : ι → ℝ) (β : ℕ) :
    tbvBoundaryVar N edgeJumpAvg avgDiff β =
      (∑ j ∈ N, edgeJumpAvg j ^ β) / ∑ j ∈ N, avgDiff j ^ β := by rfl
/-- Nonnegativity of `tbvBoundaryVar` when each numerator term is nonnegative and the denominator
sum is strictly positive. -/
theorem tbvBoundaryVar_nonneg {ι : Type*} {N : Finset ι} {edgeJumpAvg avgDiff : ι → ℝ} {β : ℕ}
    (hnum : ∀ j ∈ N, 0 ≤ edgeJumpAvg j ^ β) (hden : 0 < ∑ j ∈ N, avgDiff j ^ β) :
    0 ≤ tbvBoundaryVar N edgeJumpAvg avgDiff β :=
  div_nonneg (Finset.sum_nonneg hnum) hden.le
/-- Nonnegativity of `tbvBoundaryVar` for even sensitivity exponent `β` (such as `β = 4`)
and strictly positive denominator sum. -/
theorem tbvBoundaryVar_nonneg_of_even {ι : Type*} {N : Finset ι}
    {edgeJumpAvg avgDiff : ι → ℝ} {β : ℕ} (hβ : Even β) (hden : 0 < ∑ j ∈ N, avgDiff j ^ β) :
    0 ≤ tbvBoundaryVar N edgeJumpAvg avgDiff β :=
  tbvBoundaryVar_nonneg (fun j _ ↦ hβ.pow_nonneg (edgeJumpAvg j)) hden

/-- The TBV smoothness indicator `S^i = (1 - tbv) / max tbv eps`, where `eps > 0` prevents
division by zero. -/
noncomputable def tbvSmoothnessIndicator (tbv eps : ℝ) : ℝ := (1 - tbv) / max tbv eps
/-- Definitional unfolding of `tbvSmoothnessIndicator`. -/
lemma tbvSmoothnessIndicator_def (tbv eps : ℝ) :
    tbvSmoothnessIndicator tbv eps = (1 - tbv) / max tbv eps := by rfl
/-- Evaluation of `tbvSmoothnessIndicator` when `tbv ≤ eps`. -/
lemma tbvSmoothnessIndicator_of_le_eps {tbv eps : ℝ} (h : tbv ≤ eps) :
    tbvSmoothnessIndicator tbv eps = (1 - tbv) / eps := by
  rw [tbvSmoothnessIndicator_def, max_eq_right h]
/-- Evaluation of `tbvSmoothnessIndicator` when `eps ≤ tbv`. -/
lemma tbvSmoothnessIndicator_of_eps_le {tbv eps : ℝ} (h : eps ≤ tbv) :
    tbvSmoothnessIndicator tbv eps = (1 - tbv) / tbv := by
  rw [tbvSmoothnessIndicator_def, max_eq_left h]
/-- At vanishing boundary variation (`tbv = 0`) with `0 < eps`, `tbvSmoothnessIndicator`
attains the smooth peak `eps⁻¹`. -/
@[simp, grind =] lemma tbvSmoothnessIndicator_zero {eps : ℝ} (heps : 0 < eps) :
    tbvSmoothnessIndicator 0 eps = eps⁻¹ := by
  rw [tbvSmoothnessIndicator_of_le_eps heps.le, sub_zero, one_div]
/-- Well-posedness of `tbvSmoothnessIndicator` for `0 < eps` and `0 ≤ tbv`: the denominator
`max tbv eps` is strictly positive (preventing division by zero), and `-1 < S^i ≤ eps⁻¹`. -/
theorem tbvSmoothnessIndicator_well_posed {tbv eps : ℝ} (heps : 0 < eps) (htbv : 0 ≤ tbv) :
    0 < max tbv eps ∧ -1 < tbvSmoothnessIndicator tbv eps ∧
      tbvSmoothnessIndicator tbv eps ≤ eps⁻¹ := by
  have hmax : 0 < max tbv eps := lt_of_lt_of_le heps (le_max_right tbv eps)
  refine ⟨hmax, ?_, ?_⟩
  · rw [tbvSmoothnessIndicator_def, lt_div_iff₀ hmax]
    linarith [le_max_left tbv eps]
  · rw [tbvSmoothnessIndicator_def, ← one_div]
    exact div_le_div₀ zero_le_one (by linarith) heps (le_max_right tbv eps)
/-- Nonnegativity of `tbvSmoothnessIndicator` when `0 < eps` and `tbv ≤ 1`. -/
theorem tbvSmoothnessIndicator_nonneg {tbv eps : ℝ} (heps : 0 < eps) (htbv : tbv ≤ 1) :
    0 ≤ tbvSmoothnessIndicator tbv eps :=
  div_nonneg (sub_nonneg.mpr htbv) (lt_of_lt_of_le heps (le_max_right tbv eps)).le
/-- Positivity of `tbvSmoothnessIndicator` when `0 < eps` and `tbv < 1`. -/
theorem tbvSmoothnessIndicator_pos {tbv eps : ℝ} (heps : 0 < eps) (htbv : tbv < 1) :
    0 < max tbv eps ∧ 0 < tbvSmoothnessIndicator tbv eps := by
  have hmax : 0 < max tbv eps := lt_of_lt_of_le heps (le_max_right tbv eps)
  exact ⟨hmax, div_pos (sub_pos.mpr htbv) hmax⟩
/-- For any fixed `0 < eps`, `tbvSmoothnessIndicator · eps` is antitone on `ℝ`: larger
boundary variation lowers the smoothness indicator. -/
theorem tbvSmoothnessIndicator_antitone {eps : ℝ} (heps : 0 < eps) :
    Antitone (fun tbv ↦ tbvSmoothnessIndicator tbv eps) := by
  intro a b hab
  have ha : 0 < max a eps := lt_of_lt_of_le heps (le_max_right a eps)
  have hb : 0 < max b eps := lt_of_lt_of_le heps (le_max_right b eps)
  dsimp only
  rw [tbvSmoothnessIndicator_def, tbvSmoothnessIndicator_def, div_le_div_iff₀ hb ha]
  rcases le_or_gt a eps with hae | hea <;> rcases le_or_gt b eps with hbe | heb
  · rw [max_eq_right hae, max_eq_right hbe]; nlinarith
  · rw [max_eq_right hae, max_eq_left heb.le]
    nlinarith [mul_le_mul_of_nonneg_right hae (le_trans heps.le heb.le)]
  · exact absurd (hab.trans hbe) (not_le_of_gt hea)
  · rw [max_eq_left hea.le, max_eq_left heb.le]; nlinarith
/-- Antitone discontinuity detection on `ℝ`: `tbv₁ ≤ tbv₂` implies
`tbvSmoothnessIndicator tbv₂ eps ≤ tbvSmoothnessIndicator tbv₁ eps` for `0 < eps`. -/
theorem tbvSmoothnessIndicator_le_of_le {tbv₁ tbv₂ eps : ℝ} (heps : 0 < eps)
    (h12 : tbv₁ ≤ tbv₂) :
    tbvSmoothnessIndicator tbv₂ eps ≤ tbvSmoothnessIndicator tbv₁ eps :=
  tbvSmoothnessIndicator_antitone heps h12
/-- Exact smooth-limit lower bound: when `0 < eps` and `tbv ≤ δ < 1`, the smoothness
indicator is bounded below by the positive value `(1 - δ) / max δ eps`. -/
theorem tbvSmoothnessIndicator_smooth_bound {tbv δ eps : ℝ} (heps : 0 < eps)
    (hδ : tbv ≤ δ) (hδ1 : δ < 1) :
    0 < (1 - δ) / max δ eps ∧ (1 - δ) / max δ eps ≤ tbvSmoothnessIndicator tbv eps :=
  ⟨(tbvSmoothnessIndicator_pos heps hδ1).2, tbvSmoothnessIndicator_le_of_le heps hδ⟩

/-- Cell smoothness classification: a cell is classified as smooth when its smoothness indicator
meets or exceeds the threshold `Sc`. -/
def isSmoothCell (tbv eps Sc : ℝ) : Prop := Sc ≤ tbvSmoothnessIndicator tbv eps
/-- Definitional characterization of `isSmoothCell`. -/
@[simp, grind =] lemma isSmoothCell_iff (tbv eps Sc : ℝ) :
    isSmoothCell tbv eps Sc ↔ Sc ≤ tbvSmoothnessIndicator tbv eps := by rfl
/-- Smoothness classification is monotone downward in `tbv`: if a cell with larger variation
`tbv₂ ≥ tbv₁` is smooth, then a cell with `tbv₁` is smooth as well. -/
theorem isSmoothCell_of_le {tbv₁ tbv₂ eps Sc : ℝ} (heps : 0 < eps)
    (h12 : tbv₁ ≤ tbv₂) (hs : isSmoothCell tbv₂ eps Sc) :
    isSmoothCell tbv₁ eps Sc :=
  hs.trans (tbvSmoothnessIndicator_le_of_le heps h12)
/-- Sufficient smooth-limit criterion: if `0 < eps`, `tbv ≤ δ < 1`, and
`Sc ≤ (1 - δ) / max δ eps`, then the cell is classified as smooth. -/
theorem isSmoothCell_of_smooth_bound {tbv δ eps Sc : ℝ} (heps : 0 < eps)
    (hδ : tbv ≤ δ) (hδ1 : δ < 1) (hSc : Sc ≤ (1 - δ) / max δ eps) :
    isSmoothCell tbv eps Sc :=
  hSc.trans (tbvSmoothnessIndicator_smooth_bound heps hδ hδ1).2

end TBVIndicator

/-! ### Michalak–Gooch Limiter, MLP, and Conservative Linear Reconstruction -/
section MichalakGoochAndMLP

/-- The Michalak–Gooch slope limiter `f_lim(x)`, equal to `-(4 / 27) * x ^ 3 + x` for
`x < 3 / 2` and `1` for `3 / 2 ≤ x`. -/
noncomputable def michalakGoochLimiter (x : ℝ) : ℝ :=
  if x < 3 / 2 then -(4 / 27 : ℝ) * x ^ 3 + x else 1
/-- Definitional unfolding of `michalakGoochLimiter`. -/
lemma michalakGoochLimiter_def (x : ℝ) :
    michalakGoochLimiter x = if x < 3 / 2 then -(4 / 27 : ℝ) * x ^ 3 + x else 1 := by rfl
/-- Evaluation of `michalakGoochLimiter` on `x < 3 / 2`. -/
@[simp, grind =] lemma michalakGoochLimiter_of_lt {x : ℝ} (hx : x < 3 / 2) :
    michalakGoochLimiter x = -(4 / 27 : ℝ) * x ^ 3 + x := by simp [michalakGoochLimiter_def, hx]
/-- Evaluation of `michalakGoochLimiter` on `3 / 2 ≤ x`. -/
@[simp, grind =] lemma michalakGoochLimiter_of_ge {x : ℝ} (hx : 3 / 2 ≤ x) :
    michalakGoochLimiter x = 1 := by simp [michalakGoochLimiter_def, not_lt.mpr hx]

private lemma michalakGoochLimiter_eq_ite_le (x : ℝ) :
    michalakGoochLimiter x = if x ≤ 3 / 2 then -(4 / 27 : ℝ) * x ^ 3 + x else 1 := by
  rcases lt_trichotomy x (3 / 2) with hx | rfl | hx
  · rw [michalakGoochLimiter_of_lt hx, ite_eq_left_iff.mpr fun h ↦ absurd hx.le h]
  · rw [michalakGoochLimiter_of_ge le_rfl, ite_eq_left_iff.mpr fun h ↦ absurd le_rfl h]; norm_num
  · rw [michalakGoochLimiter_of_ge hx.le, ite_eq_right_iff.mpr fun h ↦ absurd h hx.not_ge]

private lemma michalakGoochDeriv_eq_ite_le (x : ℝ) :
    (if x < 3 / 2 then -(4 / 9 : ℝ) * x ^ 2 + 1 else 0) =
      if x ≤ 3 / 2 then -(4 / 9 : ℝ) * x ^ 2 + 1 else 0 := by
  rcases lt_trichotomy x (3 / 2) with hx | rfl | hx
  · simp [hx, hx.le]
  · simp; norm_num
  · simp [hx.not_gt, hx.not_ge]

/-- The Michalak–Gooch limiter is continuous on `ℝ`. -/
theorem continuous_michalakGoochLimiter : Continuous michalakGoochLimiter := by
  rw [show michalakGoochLimiter =
      fun x : ℝ ↦ if x ≤ 3 / 2 then -(4 / 27 : ℝ) * x ^ 3 + x else 1 from
    funext michalakGoochLimiter_eq_ite_le]
  refine continuous_if_le continuous_id continuous_const (by fun_prop) continuousOn_const ?_
  intro x hx; rw [hx]; norm_num
/-- Everywhere differentiability of `michalakGoochLimiter` on `ℝ`, including at `x = 3 / 2`,
with derivative `-(4 / 9) * x ^ 2 + 1` for `x < 3 / 2` and `0` for `3 / 2 ≤ x`. -/
theorem hasDerivAt_michalakGoochLimiter (x : ℝ) :
    HasDerivAt michalakGoochLimiter (if x < 3 / 2 then -(4 / 9 : ℝ) * x ^ 2 + 1 else 0) x := by
  let p : ℝ → ℝ := fun t ↦ -(4 / 27 : ℝ) * t ^ 3 + t
  let p' : ℝ → ℝ := fun t ↦ -(4 / 9 : ℝ) * t ^ 2 + 1
  have hp : ∀ t : ℝ, HasDerivAt p (p' t) t := fun t ↦
    (((hasDerivAt_pow 3 t).const_mul (-(4 / 27 : ℝ))).add (hasDerivAt_id t)).congr_deriv
      (by dsimp [p']; ring)
  rcases lt_trichotomy x (3 / 2) with hx | rfl | hx
  · simp only [hx, ↓reduceIte]
    exact (hp x).congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem (Iio_mem_nhds hx) fun _ hy ↦ michalakGoochLimiter_of_lt hy)
  · simp only [lt_irrefl, ↓reduceIte]
    have hleft : HasDerivWithinAt michalakGoochLimiter 0 (Set.Iic (3 / 2 : ℝ)) (3 / 2) := by
      have h0 : HasDerivWithinAt p 0 (Set.Iic (3 / 2 : ℝ)) (3 / 2) := by
        convert (hp (3 / 2)).hasDerivWithinAt using 1; norm_num [p']
      refine h0.congr (fun y hy ↦ ?_) (by rw [michalakGoochLimiter_of_ge le_rfl]; norm_num [p])
      rcases eq_or_lt_of_le hy with rfl | hylt
      · rw [michalakGoochLimiter_of_ge le_rfl]; norm_num [p]
      · exact michalakGoochLimiter_of_lt hylt
    have hright : HasDerivWithinAt michalakGoochLimiter 0 (Set.Ici (3 / 2 : ℝ)) (3 / 2) :=
      (hasDerivWithinAt_const (3 / 2 : ℝ) (Set.Ici (3 / 2 : ℝ)) (1 : ℝ)).congr
        (fun _ hy ↦ michalakGoochLimiter_of_ge hy) (michalakGoochLimiter_of_ge le_rfl)
    have hunion := hleft.union hright
    rw [Set.Iic_union_Ici] at hunion
    exact hasDerivWithinAt_univ.mp hunion
  · simp only [hx.not_gt, ↓reduceIte]
    exact (hasDerivAt_const x (1 : ℝ)).congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem (Ioi_mem_nhds hx) fun _ hy ↦ michalakGoochLimiter_of_ge hy.le)
/-- Continuity of the derivative of `michalakGoochLimiter` on `ℝ`. -/
theorem continuous_michalakGoochLimiter_deriv :
    Continuous (fun x : ℝ ↦ if x < 3 / 2 then -(4 / 9 : ℝ) * x ^ 2 + 1 else 0) := by
  rw [show (fun x : ℝ ↦ if x < 3 / 2 then -(4 / 9 : ℝ) * x ^ 2 + 1 else 0) =
      fun x : ℝ ↦ if x ≤ 3 / 2 then -(4 / 9 : ℝ) * x ^ 2 + 1 else 0 from
    funext michalakGoochDeriv_eq_ite_le]
  refine continuous_if_le continuous_id continuous_const (by fun_prop) continuousOn_const ?_
  intro x hx; rw [hx]; norm_num
/-- The Michalak–Gooch limiter is `C¹` on `ℝ`. -/
theorem contDiff_michalakGoochLimiter : ContDiff ℝ 1 michalakGoochLimiter :=
  contDiff_one_iff_deriv.mpr
    ⟨fun x ↦ (hasDerivAt_michalakGoochLimiter x).differentiableAt,
      continuous_michalakGoochLimiter_deriv.congr
        fun x ↦ (hasDerivAt_michalakGoochLimiter x).deriv.symm⟩
/-- Nonnegativity of `michalakGoochLimiter` on `[0, ∞)`. -/
theorem michalakGoochLimiter_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ michalakGoochLimiter x := by
  rcases lt_or_ge x (3 / 2) with hlt | hge
  · rw [michalakGoochLimiter_of_lt hlt]
    have hfac : -(4 / 27 : ℝ) * x ^ 3 + x = x * (1 - (4 / 27 : ℝ) * x ^ 2) := by ring
    rw [hfac]; exact mul_nonneg hx (by nlinarith)
  · rw [michalakGoochLimiter_of_ge hge]; norm_num
/-- Upper bound `michalakGoochLimiter x ≤ 1` on `[0, ∞)`. -/
theorem michalakGoochLimiter_le_one {x : ℝ} (hx : 0 ≤ x) : michalakGoochLimiter x ≤ 1 := by
  rcases lt_or_ge x (3 / 2) with hlt | hge
  · rw [michalakGoochLimiter_of_lt hlt]
    have hsq : 0 ≤ (1 / 27 : ℝ) * (2 * x - 3) ^ 2 * (x + 3) := by positivity
    linarith
  · rw [michalakGoochLimiter_of_ge hge]
/-- Linear upper bound `michalakGoochLimiter x ≤ x` on `[0, ∞)`. -/
theorem michalakGoochLimiter_le_self {x : ℝ} (hx : 0 ≤ x) : michalakGoochLimiter x ≤ x := by
  rcases lt_or_ge x (3 / 2) with hlt | hge
  · rw [michalakGoochLimiter_of_lt hlt]
    have hcube : 0 ≤ (4 / 27 : ℝ) * x ^ 3 := by positivity
    linarith
  · rw [michalakGoochLimiter_of_ge hge]; linarith
/-- Monotonicity of `michalakGoochLimiter` on `[0, ∞)`. -/
theorem michalakGoochLimiter_monotoneOn : MonotoneOn michalakGoochLimiter (Set.Ici 0) := by
  refine monotoneOn_of_deriv_nonneg (convex_Ici 0) continuous_michalakGoochLimiter.continuousOn
    (fun x _ ↦ (hasDerivAt_michalakGoochLimiter x).differentiableAt.differentiableWithinAt) ?_
  intro x hx
  have hx0 : 0 ≤ x := interior_subset hx
  rw [(hasDerivAt_michalakGoochLimiter x).deriv]
  split_ifs with hlt
  · nlinarith
  · exact le_rfl
/-- Pointwise monotonicity of `michalakGoochLimiter` on `[0, ∞)`. -/
theorem michalakGoochLimiter_mono {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    michalakGoochLimiter x ≤ michalakGoochLimiter y :=
  michalakGoochLimiter_monotoneOn hx (hx.trans hxy) hxy

/-- Corner MLP limiting factor `λ_r` associated with cell average `φ_avg`, corner value `φ_r`,
and local adjacent-cell extrema `φ_min`, `φ_max`. -/
noncomputable def mlpVertexFactor (φ_avg φ_r φ_min φ_max : ℝ) : ℝ :=
  if 0 < φ_r - φ_avg then michalakGoochLimiter ((φ_max - φ_avg) / (φ_r - φ_avg))
  else if φ_r - φ_avg < 0 then michalakGoochLimiter ((φ_min - φ_avg) / (φ_r - φ_avg))
  else 1
/-- Definitional unfolding of `mlpVertexFactor`. -/
lemma mlpVertexFactor_def (φ_avg φ_r φ_min φ_max : ℝ) :
    mlpVertexFactor φ_avg φ_r φ_min φ_max =
      if 0 < φ_r - φ_avg then michalakGoochLimiter ((φ_max - φ_avg) / (φ_r - φ_avg))
      else if φ_r - φ_avg < 0 then michalakGoochLimiter ((φ_min - φ_avg) / (φ_r - φ_avg))
      else 1 := by rfl
/-- Evaluation of `mlpVertexFactor` when `φ_avg < φ_r`. -/
@[simp, grind =] lemma mlpVertexFactor_of_pos {φ_avg φ_r φ_min φ_max : ℝ} (h : 0 < φ_r - φ_avg) :
    mlpVertexFactor φ_avg φ_r φ_min φ_max =
      michalakGoochLimiter ((φ_max - φ_avg) / (φ_r - φ_avg)) := by simp [mlpVertexFactor_def, h]
/-- Evaluation of `mlpVertexFactor` when `φ_r < φ_avg`. -/
@[simp, grind =] lemma mlpVertexFactor_of_neg {φ_avg φ_r φ_min φ_max : ℝ} (h : φ_r - φ_avg < 0) :
    mlpVertexFactor φ_avg φ_r φ_min φ_max =
      michalakGoochLimiter ((φ_min - φ_avg) / (φ_r - φ_avg)) := by
  simp [mlpVertexFactor_def, h.not_gt, h]
/-- Evaluation of `mlpVertexFactor` when `φ_r = φ_avg`. -/
@[simp, grind =] lemma mlpVertexFactor_of_eq {φ_avg φ_r φ_min φ_max : ℝ} (h : φ_r = φ_avg) :
    mlpVertexFactor φ_avg φ_r φ_min φ_max = 1 := by simp [mlpVertexFactor_def, h]
/-- Range `[0, 1]` of `mlpVertexFactor` when `φ_min ≤ φ_avg ≤ φ_max`. -/
theorem mlpVertexFactor_mem_Icc {φ_avg φ_r φ_min φ_max : ℝ}
    (hmin : φ_min ≤ φ_avg) (hmax : φ_avg ≤ φ_max) :
    0 ≤ mlpVertexFactor φ_avg φ_r φ_min φ_max ∧
      mlpVertexFactor φ_avg φ_r φ_min φ_max ≤ 1 := by
  rcases lt_trichotomy (φ_r - φ_avg) 0 with hneg | hzero | hpos
  · rw [mlpVertexFactor_of_neg hneg]
    have hq : 0 ≤ (φ_min - φ_avg) / (φ_r - φ_avg) :=
      div_nonneg_of_nonpos (sub_nonpos.mpr hmin) hneg.le
    exact ⟨michalakGoochLimiter_nonneg hq, michalakGoochLimiter_le_one hq⟩
  · rw [mlpVertexFactor_of_eq (sub_eq_zero.mp hzero)]; norm_num
  · rw [mlpVertexFactor_of_pos hpos]
    have hq : 0 ≤ (φ_max - φ_avg) / (φ_r - φ_avg) :=
      div_nonneg (sub_nonneg.mpr hmax) hpos.le
    exact ⟨michalakGoochLimiter_nonneg hq, michalakGoochLimiter_le_one hq⟩

/-- Cell-wide MLP limiting factor `λ_MLP = inf' {0, 1, 2, 3} λ_r`. -/
noncomputable def mlpCellFactor (φ_avg : ℝ) (φ_r φ_min φ_max : Fin 4 → ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty fun r : Fin 4 ↦
    mlpVertexFactor φ_avg (φ_r r) (φ_min r) (φ_max r)
/-- Definitional unfolding of `mlpCellFactor`. -/
lemma mlpCellFactor_def (φ_avg : ℝ) (φ_r φ_min φ_max : Fin 4 → ℝ) :
    mlpCellFactor φ_avg φ_r φ_min φ_max =
      Finset.univ.inf' Finset.univ_nonempty fun r : Fin 4 ↦
        mlpVertexFactor φ_avg (φ_r r) (φ_min r) (φ_max r) := by rfl
/-- Each vertex factor upper-bounds `mlpCellFactor`. -/
lemma mlpCellFactor_le (φ_avg : ℝ) (φ_r φ_min φ_max : Fin 4 → ℝ) (r : Fin 4) :
    mlpCellFactor φ_avg φ_r φ_min φ_max ≤
      mlpVertexFactor φ_avg (φ_r r) (φ_min r) (φ_max r) :=
  Finset.inf'_le _ (Finset.mem_univ r)

/-- MLP-limited field value `φ_avg + λ_MLP * (φ_x - φ_avg)`. -/
def mlpLimitedValue (φ_avg lam_mlp φ_x : ℝ) : ℝ := φ_avg + lam_mlp * (φ_x - φ_avg)
/-- Definitional unfolding of `mlpLimitedValue`. -/
lemma mlpLimitedValue_def (φ_avg lam_mlp φ_x : ℝ) :
    mlpLimitedValue φ_avg lam_mlp φ_x = φ_avg + lam_mlp * (φ_x - φ_avg) := by rfl
/-- At `λ_MLP = 0`, MLP limiting reverts to the cell average `φ_avg`. -/
@[simp, grind =] lemma mlpLimitedValue_zero (φ_avg φ_x : ℝ) :
    mlpLimitedValue φ_avg 0 φ_x = φ_avg := by simp [mlpLimitedValue_def]
/-- At `λ_MLP = 1`, MLP limiting preserves `φ_x`. -/
@[simp, grind =] lemma mlpLimitedValue_one (φ_avg φ_x : ℝ) :
    mlpLimitedValue φ_avg 1 φ_x = φ_x := by simp [mlpLimitedValue_def]
/-- At `φ_x = φ_avg`, MLP limiting returns `φ_avg`. -/
@[simp, grind =] lemma mlpLimitedValue_self (φ_avg lam_mlp : ℝ) :
    mlpLimitedValue φ_avg lam_mlp φ_avg = φ_avg := by simp [mlpLimitedValue_def]

/-- **MLP Discrete Maximum Principle (DMP)**: if `φ_min r ≤ φ_avg ≤ φ_max r` at every corner
`r : Fin 4`, then `0 ≤ mlpCellFactor ≤ 1` and `φ_min r ≤ mlpLimitedValue φ_avg λ_MLP (φ_r r)
≤ φ_max r` for every `r : Fin 4`. -/
theorem mlp_discrete_maximum_principle {φ_avg : ℝ} {φ_r φ_min φ_max : Fin 4 → ℝ}
    (hmin : ∀ r : Fin 4, φ_min r ≤ φ_avg) (hmax : ∀ r : Fin 4, φ_avg ≤ φ_max r) :
    let lam_mlp := mlpCellFactor φ_avg φ_r φ_min φ_max
    (0 ≤ lam_mlp ∧ lam_mlp ≤ 1) ∧
      ∀ r : Fin 4, φ_min r ≤ mlpLimitedValue φ_avg lam_mlp (φ_r r) ∧
        mlpLimitedValue φ_avg lam_mlp (φ_r r) ≤ φ_max r := by
  dsimp only
  have h0 : 0 ≤ mlpCellFactor φ_avg φ_r φ_min φ_max :=
    (Finset.le_inf'_iff _ _).mpr fun r _ ↦ (mlpVertexFactor_mem_Icc (hmin r) (hmax r)).1
  have h1 : mlpCellFactor φ_avg φ_r φ_min φ_max ≤ 1 :=
    (mlpCellFactor_le φ_avg φ_r φ_min φ_max 0).trans
      (mlpVertexFactor_mem_Icc (hmin 0) (hmax 0)).2
  refine ⟨⟨h0, h1⟩, fun r ↦ ?_⟩
  rw [mlpLimitedValue_def]
  have hle_r := mlpCellFactor_le φ_avg φ_r φ_min φ_max r
  rcases lt_trichotomy (φ_r r - φ_avg) 0 with hneg | hzero | hpos
  · have hq : 0 ≤ (φ_min r - φ_avg) / (φ_r r - φ_avg) :=
      div_nonneg_of_nonpos (sub_nonpos.mpr (hmin r)) hneg.le
    rw [mlpVertexFactor_of_neg hneg] at hle_r
    have hmul_ge : φ_min r - φ_avg ≤ mlpCellFactor φ_avg φ_r φ_min φ_max * (φ_r r - φ_avg) := by
      have hsub := mul_le_mul_of_nonpos_right
        (hle_r.trans (michalakGoochLimiter_le_self hq)) hneg.le
      rwa [div_mul_cancel₀ _ hneg.ne] at hsub
    exact ⟨by linarith, by linarith [mul_nonpos_of_nonneg_of_nonpos h0 hneg.le, hmax r]⟩
  · rw [hzero, mul_zero, add_zero]; exact ⟨hmin r, hmax r⟩
  · have hq : 0 ≤ (φ_max r - φ_avg) / (φ_r r - φ_avg) :=
      div_nonneg (sub_nonneg.mpr (hmax r)) hpos.le
    rw [mlpVertexFactor_of_pos hpos] at hle_r
    have hmul_le : mlpCellFactor φ_avg φ_r φ_min φ_max * (φ_r r - φ_avg) ≤ φ_max r - φ_avg := by
      have hsub := mul_le_mul_of_nonneg_right
        (hle_r.trans (michalakGoochLimiter_le_self hq)) hpos.le
      rwa [div_mul_cancel₀ _ hpos.ne'] at hsub
    exact ⟨by linarith [mul_nonneg h0 hpos.le, hmin r], by linarith⟩

/-- Cell-centroid conservative linear reconstruction `U_avg + ⟪grad, x - x_b⟫`. -/
def linearConservativeRecon {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (U_avg : ℝ) (grad x x_b : E) : ℝ := U_avg + inner ℝ grad (x - x_b)
/-- Definitional unfolding of `linearConservativeRecon`. -/
lemma linearConservativeRecon_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (U_avg : ℝ) (grad x x_b : E) :
    linearConservativeRecon U_avg grad x x_b = U_avg + inner ℝ grad (x - x_b) := by rfl
/-- Evaluation of `linearConservativeRecon` at the cell centroid `x = x_b`. -/
@[simp, grind =] lemma linearConservativeRecon_centroid {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (U_avg : ℝ) (grad x_b : E) :
    linearConservativeRecon U_avg grad x_b x_b = U_avg := by simp [linearConservativeRecon_def]
/-- Evaluation of `linearConservativeRecon` with zero gradient. -/
@[simp, grind =] lemma linearConservativeRecon_zero_grad {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (U_avg : ℝ) (x x_b : E) :
    linearConservativeRecon U_avg 0 x x_b = U_avg := by simp [linearConservativeRecon_def]
/-- Applying MLP limiting to a centroid-based linear reconstruction produces another
centroid-based linear reconstruction with gradient scaled by `λ_MLP`. -/
lemma mlpLimitedValue_linearConservativeRecon {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (U_avg lam_mlp : ℝ) (grad x x_b : E) :
    mlpLimitedValue U_avg lam_mlp (linearConservativeRecon U_avg grad x x_b) =
      linearConservativeRecon U_avg (lam_mlp • grad) x x_b := by
  simp [mlpLimitedValue_def, linearConservativeRecon_def, real_inner_smul_left]
/-- Exact cell-average conservation of `linearConservativeRecon`: when `x_b` is the volume
centroid `(volume.real ω)⁻¹ • ∫ x in ω, x`, integrating `linearConservativeRecon U_avg grad · x_b`
over `ω` recovers `volume.real ω * U_avg`. -/
theorem integral_linearConservativeRecon_eq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [MeasureSpace E]
    (U_avg : ℝ) (grad x_b : E) {ω : Set E}
    (hω_pos : 0 < volume.real ω) (hω_top : volume ω ≠ ⊤)
    (h_int : IntegrableOn id ω volume) (hx_b : x_b = (volume.real ω)⁻¹ • ∫ x in ω, x) :
    (∫ x in ω, linearConservativeRecon U_avg grad x x_b) = volume.real ω * U_avg := by
  have h_id : IntegrableOn (fun x : E ↦ x) ω volume := h_int
  have hconst_E : IntegrableOn (fun _ : E ↦ x_b) ω volume := integrableOn_const hω_top
  have hconst_R : IntegrableOn (fun _ : E ↦ U_avg) ω volume := integrableOn_const hω_top
  have hdiff_int : IntegrableOn (fun x : E ↦ x - x_b) ω volume := h_id.sub hconst_E
  have hL_int : IntegrableOn (fun x : E ↦ inner ℝ grad (x - x_b)) ω volume :=
    (innerSL ℝ grad).integrable_comp hdiff_int
  have hcomm : (∫ x in ω, inner ℝ grad (x - x_b)) = inner ℝ grad (∫ x in ω, (x - x_b)) := by
    simpa only [innerSL_apply_apply] using (innerSL ℝ grad).integral_comp_comm hdiff_int
  have hdiff_zero : (∫ x in ω, (x - x_b)) = 0 := by
    rw [integral_sub h_id hconst_E, setIntegral_const, hx_b, smul_smul,
      mul_inv_cancel₀ hω_pos.ne', one_smul, sub_self]
  have hlin_zero : (∫ x in ω, inner ℝ grad (x - x_b)) = 0 := by
    rw [hcomm, hdiff_zero, inner_zero_right]
  simp_rw [linearConservativeRecon_def]
  rw [integral_add hconst_R hL_int, hlin_zero, add_zero, setIntegral_const, smul_eq_mul]
/-- Specialization of exact cell-average conservation to 2D Euclidean cells
`ω ⊆ EuclideanSpace ℝ (Fin 2)`. -/
theorem integral_linearConservativeRecon_euclidean2_eq
    (U_avg : ℝ) (grad x_b : EuclideanSpace ℝ (Fin 2)) {ω : Set (EuclideanSpace ℝ (Fin 2))}
    (hω_pos : 0 < volume.real ω) (hω_top : volume ω ≠ ⊤)
    (h_int : IntegrableOn id ω volume) (hx_b : x_b = (volume.real ω)⁻¹ • ∫ x in ω, x) :
    (∫ x in ω, linearConservativeRecon U_avg grad x x_b) = volume.real ω * U_avg :=
  integral_linearConservativeRecon_eq U_avg grad x_b hω_pos hω_top h_int hx_b
/-- Exact cell-average conservation is preserved under MLP limiting of a centroid-based linear
reconstruction. -/
theorem integral_mlpLimited_linearConservativeRecon_eq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [MeasureSpace E]
    (U_avg lam_mlp : ℝ) (grad x_b : E) {ω : Set E}
    (hω_pos : 0 < volume.real ω) (hω_top : volume ω ≠ ⊤)
    (h_int : IntegrableOn id ω volume) (hx_b : x_b = (volume.real ω)⁻¹ • ∫ x in ω, x) :
    (∫ x in ω, mlpLimitedValue U_avg lam_mlp (linearConservativeRecon U_avg grad x x_b)) =
      volume.real ω * U_avg := by
  simp_rw [mlpLimitedValue_linearConservativeRecon]
  exact integral_linearConservativeRecon_eq U_avg (lam_mlp • grad) x_b
    hω_pos hω_top h_int hx_b

end MichalakGoochAndMLP

/-! ### Third-Order SSP Runge–Kutta Time Stepping and CFL Bound -/
section TimeStepping

section SSPRK3

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- Stage 1 of the 3-stage LMCV SSP Runge–Kutta scheme: `y₁ = y₀ + Δt • L y₀`. -/
def lmcvSSPRK3Stage1 (L : V → V) (Δt : ℝ) (y₀ : V) : V := y₀ + Δt • L y₀
/-- Definitional unfolding of `lmcvSSPRK3Stage1`. -/
lemma lmcvSSPRK3Stage1_def (L : V → V) (Δt : ℝ) (y₀ : V) :
    lmcvSSPRK3Stage1 L Δt y₀ = y₀ + Δt • L y₀ := by rfl
/-- Stage 2 of the 3-stage LMCV SSP Runge–Kutta scheme:
`y₂ = (3 / 4) • y₀ + (1 / 4) • (y₁ + Δt • L y₁)`. -/
noncomputable def lmcvSSPRK3Stage2 (L : V → V) (Δt : ℝ) (y₀ : V) : V :=
  let y₁ := lmcvSSPRK3Stage1 L Δt y₀
  (3 / 4 : ℝ) • y₀ + (1 / 4 : ℝ) • (y₁ + Δt • L y₁)
/-- Definitional unfolding of `lmcvSSPRK3Stage2`. -/
lemma lmcvSSPRK3Stage2_def (L : V → V) (Δt : ℝ) (y₀ : V) :
    lmcvSSPRK3Stage2 L Δt y₀ =
      (3 / 4 : ℝ) • y₀ + (1 / 4 : ℝ) •
        (lmcvSSPRK3Stage1 L Δt y₀ + Δt • L (lmcvSSPRK3Stage1 L Δt y₀)) := by rfl
/-- Full 3-stage, 3rd-order LMCV SSP Runge–Kutta update:
- Stage 1: `y₁ = y₀ + Δt • L y₀`
- Stage 2: `y₂ = (3 / 4) • y₀ + (1 / 4) • (y₁ + Δt • L y₁)`
- Stage 3: `y₃ = (1 / 3) • y₀ + (2 / 3) • (y₂ + Δt • L y₂)`. -/
noncomputable def lmcvSSPRK3 (L : V → V) (Δt : ℝ) (y₀ : V) : V :=
  let y₁ := y₀ + Δt • L y₀
  let y₂ := (3 / 4 : ℝ) • y₀ + (1 / 4 : ℝ) • (y₁ + Δt • L y₁)
  (1 / 3 : ℝ) • y₀ + (2 / 3 : ℝ) • (y₂ + Δt • L y₂)
/-- Definitional unfolding of `lmcvSSPRK3`. -/
lemma lmcvSSPRK3_def (L : V → V) (Δt : ℝ) (y₀ : V) :
    lmcvSSPRK3 L Δt y₀ =
      let y₁ := y₀ + Δt • L y₀
      let y₂ := (3 / 4 : ℝ) • y₀ + (1 / 4 : ℝ) • (y₁ + Δt • L y₁)
      (1 / 3 : ℝ) • y₀ + (2 / 3 : ℝ) • (y₂ + Δt • L y₂) := by rfl
/-- Stage-wise expansion of `lmcvSSPRK3` in terms of `lmcvSSPRK3Stage2`. -/
lemma lmcvSSPRK3_eq_stage3 (L : V → V) (Δt : ℝ) (y₀ : V) :
    lmcvSSPRK3 L Δt y₀ =
      (1 / 3 : ℝ) • y₀ + (2 / 3 : ℝ) •
        (lmcvSSPRK3Stage2 L Δt y₀ + Δt • L (lmcvSSPRK3Stage2 L Δt y₀)) := by rfl

private lemma shuOsherRK3Alpha_1_0 : shuOsherRK3Alpha 1 0 = 1 := rfl
private lemma shuOsherRK3Alpha_2_0 : shuOsherRK3Alpha 2 0 = 3 / 4 := rfl
private lemma shuOsherRK3Alpha_2_1 : shuOsherRK3Alpha 2 1 = 1 / 4 := rfl
private lemma shuOsherRK3Alpha_3_0 : shuOsherRK3Alpha 3 0 = 1 / 3 := rfl
private lemma shuOsherRK3Alpha_3_1 : shuOsherRK3Alpha 3 1 = 0 := rfl
private lemma shuOsherRK3Alpha_3_2 : shuOsherRK3Alpha 3 2 = 2 / 3 := rfl
private lemma shuOsherRK3Beta_1_0 : shuOsherRK3Beta 1 0 = 1 := rfl
private lemma shuOsherRK3Beta_2_0 : shuOsherRK3Beta 2 0 = 0 := rfl
private lemma shuOsherRK3Beta_2_1 : shuOsherRK3Beta 2 1 = 1 / 4 := rfl
private lemma shuOsherRK3Beta_3_0 : shuOsherRK3Beta 3 0 = 0 := rfl
private lemma shuOsherRK3Beta_3_1 : shuOsherRK3Beta 3 1 = 0 := rfl
private lemma shuOsherRK3Beta_3_2 : shuOsherRK3Beta 3 2 = 2 / 3 := rfl

/-- Identification of `lmcvSSPRK3Stage1` with stage `1` of `shuOsherStages`. -/
lemma lmcvSSPRK3Stage1_eq_shuOsherStages (L : V → V) (Δt : ℝ) (y₀ : V) :
    lmcvSSPRK3Stage1 L Δt y₀ = shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta L Δt y₀ 1 := by
  rw [shuOsherStages_succ, Fin.sum_univ_one, Fin.val_zero, shuOsherStages_zero,
    shuOsherRK3Alpha_1_0, shuOsherRK3Beta_1_0, lmcvSSPRK3Stage1_def]; module
/-- Identification of `lmcvSSPRK3Stage2` with stage `2` of `shuOsherStages`. -/
lemma lmcvSSPRK3Stage2_eq_shuOsherStages (L : V → V) (Δt : ℝ) (y₀ : V) :
    lmcvSSPRK3Stage2 L Δt y₀ = shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta L Δt y₀ 2 := by
  rw [shuOsherStages_succ, Fin.sum_univ_two, Fin.val_zero, Fin.val_one, shuOsherStages_zero,
    ← lmcvSSPRK3Stage1_eq_shuOsherStages, shuOsherRK3Alpha_2_0, shuOsherRK3Alpha_2_1,
    shuOsherRK3Beta_2_0, shuOsherRK3Beta_2_1, lmcvSSPRK3Stage2_def]; module
/-- Exact equivalence between `lmcvSSPRK3` and the 3-stage Shu–Osher scheme
`shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta`. -/
theorem lmcvSSPRK3_eq_shuOsherStages (L : V → V) (Δt : ℝ) (y₀ : V) :
    lmcvSSPRK3 L Δt y₀ = shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta L Δt y₀ 3 := by
  rw [shuOsherStages_succ, Fin.sum_univ_three, Fin.val_zero, Fin.val_one, Fin.val_two,
    shuOsherStages_zero, ← lmcvSSPRK3Stage2_eq_shuOsherStages, shuOsherRK3Alpha_3_0,
    shuOsherRK3Alpha_3_1, shuOsherRK3Alpha_3_2, shuOsherRK3Beta_3_0, shuOsherRK3Beta_3_1,
    shuOsherRK3Beta_3_2, lmcvSSPRK3_eq_stage3]; module
/-- **Strong Stability Preservation** for `lmcvSSPRK3`: if `J : V → ℝ` is convex on `V` and
every forward-Euler step `E_τ(u) = u + τ • L u` with `0 ≤ τ ≤ τ_FE` satisfies `J (E_τ u) ≤ J u`,
then `lmcvSSPRK3` satisfies `J (lmcvSSPRK3 L Δt y₀) ≤ J y₀` for all `0 ≤ Δt ≤ τ_FE`. -/
theorem lmcvSSPRK3_strong_stability {J : V → ℝ} {L : V → V} {τ_FE Δt : ℝ} (y₀ : V)
    (hJ : ConvexOn ℝ Set.univ J)
    (hFE : ∀ τ ∈ Set.Icc 0 τ_FE, ∀ u : V, J (forwardEulerStep L τ u) ≤ J u)
    (hΔt_nonneg : 0 ≤ Δt) (hΔt_le : Δt ≤ τ_FE) :
    J (lmcvSSPRK3 L Δt y₀) ≤ J y₀ := by
  rw [lmcvSSPRK3_eq_shuOsherStages]
  exact (shuOsherRK3_strong_stability y₀ hJ hFE hΔt_nonneg hΔt_le).2
/-- Stage-wise Butcher-tableau equivalence and third-order accuracy of `lmcvSSPRK3`:
the stage tuple `![y₀, lmcvSSPRK3Stage1 L Δt y₀, lmcvSSPRK3Stage2 L Δt y₀]` solves the stage
system of `shuOsherRK3Tableau`, its Butcher readout equals `lmcvSSPRK3 L Δt y₀`, and
`shuOsherRK3Tableau` satisfies all order-3 Butcher conditions. -/
theorem lmcvSSPRK3_butcher_equivalence (L : V → V) (Δt : ℝ) (y₀ : V) :
    let stages : Fin 3 → V := ![y₀, lmcvSSPRK3Stage1 L Δt y₀, lmcvSSPRK3Stage2 L Δt y₀]
    shuOsherRK3Tableau.IsStageSolution L Δt y₀ stages ∧
      lmcvSSPRK3 L Δt y₀ = shuOsherRK3Tableau.stageOut L Δt y₀ stages ∧
      shuOsherRK3Tableau.IsOrderThree := by
  dsimp only
  have hstages :
      (fun i : Fin 3 ↦ shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta L Δt y₀ i) =
        ![y₀, lmcvSSPRK3Stage1 L Δt y₀, lmcvSSPRK3Stage2 L Δt y₀] := by
    ext i; fin_cases i
    · simp [shuOsherStages_zero]
    · exact (lmcvSSPRK3Stage1_eq_shuOsherStages L Δt y₀).symm
    · exact (lmcvSSPRK3Stage2_eq_shuOsherStages L Δt y₀).symm
  refine ⟨?_, ?_, shuOsherRK3Tableau_isOrderThree⟩
  · rw [← hstages]; exact shuOsherRK3Tableau_isStageSolution L Δt y₀
  · rw [lmcvSSPRK3_eq_shuOsherStages, ← hstages]; exact shuOsherStages_three_eq_stageOut L Δt y₀

end SSPRK3

section CFLBound

/-- Simpson-weighted acoustic-impedance CFL time-step bound for a quadrilateral cell:
`σ_e * m / ∑ r : Fin 4, L_edge r * ((1 / 6) * α_corner r + (2 / 3) * α_mid r +
(1 / 6) * α_corner (r + 1))`. -/
noncomputable def lmcvCFLBound (σ_e m : ℝ) (L_edge α_corner α_mid : Fin 4 → ℝ) : ℝ :=
  σ_e * (m / ∑ r : Fin 4,
    L_edge r * ((1 / 6 : ℝ) * α_corner r + (2 / 3 : ℝ) * α_mid r +
      (1 / 6 : ℝ) * α_corner (r + 1)))
/-- Definitional unfolding of `lmcvCFLBound`. -/
lemma lmcvCFLBound_def (σ_e m : ℝ) (L_edge α_corner α_mid : Fin 4 → ℝ) :
    lmcvCFLBound σ_e m L_edge α_corner α_mid =
      σ_e * (m / ∑ r : Fin 4,
        L_edge r * ((1 / 6 : ℝ) * α_corner r + (2 / 3 : ℝ) * α_mid r +
          (1 / 6 : ℝ) * α_corner (r + 1))) := by rfl
/-- Positivity of the Simpson-impedance CFL step bound under positive CFL coefficient `σ_e`,
cell mass `m`, edge lengths `L_edge`, and acoustic impedances `α_corner` and `α_mid`. -/
theorem lmcvCFLBound_pos {σ_e m : ℝ} {L_edge α_corner α_mid : Fin 4 → ℝ}
    (hσ : 0 < σ_e) (hm : 0 < m) (hL : ∀ r : Fin 4, 0 < L_edge r)
    (hα_c : ∀ r : Fin 4, 0 < α_corner r) (hα_m : ∀ r : Fin 4, 0 < α_mid r) :
    0 < lmcvCFLBound σ_e m L_edge α_corner α_mid := by
  rw [lmcvCFLBound_def]
  have hsum : 0 < ∑ r : Fin 4, L_edge r *
      ((1 / 6 : ℝ) * α_corner r + (2 / 3 : ℝ) * α_mid r + (1 / 6 : ℝ) * α_corner (r + 1)) :=
    Finset.sum_pos (fun r _ ↦ mul_pos (hL r) (by linarith [hα_c r, hα_m r, hα_c (r + 1)]))
      Finset.univ_nonempty
  exact mul_pos hσ (div_pos hm hsum)
/-- Uniform-state reduction of the Simpson-impedance CFL bound: when `L_edge ≡ L` and
`α_corner ≡ α_mid ≡ α`, the Simpson weights `(1 / 6, 2 / 3, 1 / 6)` sum to `1` and
`lmcvCFLBound` simplifies to `σ_e * (m / (4 * L * α))`. -/
theorem lmcvCFLBound_const (σ_e m L α : ℝ) :
    lmcvCFLBound σ_e m (fun _ ↦ L) (fun _ ↦ α) (fun _ ↦ α) = σ_e * (m / (4 * L * α)) := by
  rw [lmcvCFLBound_def, Fin.sum_univ_four]
  ring

end CFLBound

end TimeStepping

/-! ### Non-Degenerate Numerical Witnesses -/
section Witnesses

/-- Concrete non-degenerate MLP Discrete Maximum Principle witness with `φ_avg = 1`,
`φ_r = ![2, 0.5, 1, 1.5]`, `φ_min = ![0, 0.75, 0.5, 0.5]`, and `φ_max = ![1.5, 2, 2, 2]`:
verifies `mlpCellFactor = 13 / 27 ∈ (0, 1)` and corner DMP bounds for every `r : Fin 4`. -/
theorem mlp_dmp_witness :
    let φ_avg : ℝ := 1
    let φ_r : Fin 4 → ℝ := ![2, 1 / 2, 1, 3 / 2]
    let φ_min : Fin 4 → ℝ := ![0, 3 / 4, 1 / 2, 1 / 2]
    let φ_max : Fin 4 → ℝ := ![3 / 2, 2, 2, 2]
    let lam_mlp := mlpCellFactor φ_avg φ_r φ_min φ_max
    lam_mlp = 13 / 27 ∧ 0 < lam_mlp ∧ lam_mlp < 1 ∧
      ∀ r : Fin 4, φ_min r ≤ mlpLimitedValue φ_avg lam_mlp (φ_r r) ∧
        mlpLimitedValue φ_avg lam_mlp (φ_r r) ≤ φ_max r := by
  dsimp only
  have hmin : ∀ r : Fin 4, (![0, 3 / 4, 1 / 2, 1 / 2] : Fin 4 → ℝ) r ≤ 1 := fun r ↦ by
    fin_cases r <;> norm_num
  have hmax : ∀ r : Fin 4, (1 : ℝ) ≤ (![3 / 2, 2, 2, 2] : Fin 4 → ℝ) r := fun r ↦ by
    fin_cases r <;> norm_num
  have h0 : mlpVertexFactor 1 ((![2, 1 / 2, 1, 3 / 2] : Fin 4 → ℝ) 0)
      ((![0, 3 / 4, 1 / 2, 1 / 2] : Fin 4 → ℝ) 0) ((![3 / 2, 2, 2, 2] : Fin 4 → ℝ) 0) =
      13 / 27 := by
    dsimp; rw [mlpVertexFactor_of_pos (by norm_num), michalakGoochLimiter_of_lt (by norm_num)]
    norm_num
  have h1 : mlpVertexFactor 1 ((![2, 1 / 2, 1, 3 / 2] : Fin 4 → ℝ) 1)
      ((![0, 3 / 4, 1 / 2, 1 / 2] : Fin 4 → ℝ) 1) ((![3 / 2, 2, 2, 2] : Fin 4 → ℝ) 1) =
      13 / 27 := by
    dsimp; rw [mlpVertexFactor_of_neg (by norm_num), michalakGoochLimiter_of_lt (by norm_num)]
    norm_num
  have hlam : mlpCellFactor 1 ![2, 1 / 2, 1, 3 / 2]
      ![0, 3 / 4, 1 / 2, 1 / 2] ![3 / 2, 2, 2, 2] = 13 / 27 := by
    refine le_antisymm ((mlpCellFactor_le _ _ _ _ 0).trans_eq h0) ?_
    rw [mlpCellFactor_def, Finset.le_inf'_iff]; intro r _
    fin_cases r
    · exact h0.ge
    · exact h1.ge
    · dsimp; rw [mlpVertexFactor_of_eq rfl]; norm_num
    · dsimp; rw [mlpVertexFactor_of_pos (by norm_num), michalakGoochLimiter_of_ge (by norm_num)]
      norm_num
  refine ⟨hlam, by rw [hlam]; norm_num, by rw [hlam]; norm_num,
    (mlp_discrete_maximum_principle hmin hmax).2⟩

/-- Concrete non-degenerate `lmcvSSPRK3` convex-functional preservation witness for the coupled
two-cell conservative exchange operator `L (a, b) = (b - a, a - b)` on `ℝ × ℝ` with total
variation seminorm `J (a, b) = |a - b|`, forward-Euler CFL bound `τ_FE = 1 / 2`, step
`Δt = 1 / 4`, and initial state `(1, 5)`. -/
theorem lmcvSSPRK3_tvd_witness :
    let L : ℝ × ℝ → ℝ × ℝ := fun u ↦ (u.2 - u.1, u.1 - u.2)
    let J : ℝ × ℝ → ℝ := fun u ↦ |u.1 - u.2|
    lmcvSSPRK3 L (1 / 4) (1, 5) = (43 / 24, 101 / 24) ∧
      J (lmcvSSPRK3 L (1 / 4) (1, 5)) ≤ J (1, 5) := by
  dsimp only
  refine ⟨by rw [lmcvSSPRK3_def]; ext <;> simp <;> norm_num, ?_⟩
  have hJ : ConvexOn ℝ Set.univ (fun u : ℝ × ℝ ↦ |u.1 - u.2|) := by
    refine ⟨convex_univ, fun u _ v _ a b ha hb _ ↦ ?_⟩
    dsimp only
    have hlin : (a • u + b • v).1 - (a • u + b • v).2 = a * (u.1 - u.2) + b * (v.1 - v.2) := by
      simp [Prod.smul_fst, Prod.smul_snd]; ring
    rw [hlin, smul_eq_mul, smul_eq_mul]
    calc |a * (u.1 - u.2) + b * (v.1 - v.2)|
        ≤ |a * (u.1 - u.2)| + |b * (v.1 - v.2)| := abs_add_le _ _
      _ = a * |u.1 - u.2| + b * |v.1 - v.2| := by
        rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
  have hFE : ∀ τ ∈ Set.Icc (0 : ℝ) (1 / 2), ∀ u : ℝ × ℝ,
      |((forwardEulerStep (fun w : ℝ × ℝ ↦ (w.2 - w.1, w.1 - w.2)) τ u).1 -
        (forwardEulerStep (fun w : ℝ × ℝ ↦ (w.2 - w.1, w.1 - w.2)) τ u).2)| ≤ |u.1 - u.2| := by
    intro τ hτ u; rw [forwardEulerStep_apply]
    have hdiff : (u + τ • (u.2 - u.1, u.1 - u.2)).1 -
        (u + τ • (u.2 - u.1, u.1 - u.2)).2 = (1 - 2 * τ) * (u.1 - u.2) := by simp; ring
    rw [hdiff, abs_mul, abs_of_nonneg (by linarith [hτ.2])]
    exact mul_le_of_le_one_left (abs_nonneg _) (by linarith [hτ.1])
  exact lmcvSSPRK3_strong_stability (1, 5) hJ hFE (by norm_num) (by norm_num)

end Witnesses

end LagrangianMCV

end Papers.arxiv_2605_04660

