module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Esteban Leiva, Andrés L. Medaglia, and
Luis F. Zuluaga, "Computational Framework for Bézier Distributions", arXiv:2606.23841 (v1),
https://arxiv.org/abs/2606.23841v1. Original paper copyright (c) 2026 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2606_23841.MonotoneApproximation

/-!
# Degree-3 Non-Monotone Witness for Monotone Approximation and MSE Gap Bounds

Exact analytical evaluation of the uniform approximation constant $\kappa = 12$, minimum
derivative $\tilde{\delta} = 3 / 5$, and PDF Lipschitz ratio $\rho = 5$ on the degree-$3$
non-monotone Bézier distribution `(counterexampleX, counterexampleZ)` from Example 1 and Section
7.3 of Leiva, Medaglia, and Zuluaga
(`arXiv:2606.23841v1`), yielding explicit non-vacuity witnesses for Theorem 1
and Corollary 1.

## Main declarations

- `iteratedDeriv_two_bezierCoord_counterexampleX`,
  `iteratedDeriv_two_bezierCoord_counterexampleZ`,
  `infDerivIcc_counterexampleX`, `supNormIcc_deriv_counterexampleZ`,
  `bezierCurvatureBound_counterexample`, `bezierPdfLipschitzRatio_counterexample`,
  `counterexample_bernsteinSampleCoords_rate`, `counterexample_mse_gap_witness`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2606.23841v1`):
- Example 1 (`main.tex:261-263`) and Section 7.3 (`main.tex:817-838`):
  `infDerivIcc_counterexampleX`, `bezierCurvatureBound_counterexample`,
  `bezierPdfLipschitzRatio_counterexample`, `counterexample_bernsteinSampleCoords_rate`,
  `counterexample_mse_gap_witness`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_23841

open Set

/-! ### Intended-domain non-vacuity witness at degree 3 -/

section CounterexampleWitness

/-- Second derivative $P_x''(t; 3, \mathbf{x}) = \frac{24}{5}(2 t - 1)$ for `counterexampleX`. -/
theorem iteratedDeriv_two_bezierCoord_counterexampleX (t : ℝ) :
    iteratedDeriv 2 (bezierCoord 3 counterexampleX) t = (24 / 5 : ℝ) * (2 * t - 1) := by
  have hderiv : deriv (bezierCoord 3 counterexampleX) =
      fun s : ℝ ↦ 3 * ((8 / 5 : ℝ) * s ^ 2 - (8 / 5 : ℝ) * s + (3 / 5 : ℝ)) :=
    funext deriv_bezierCoord_counterexampleX
  rw [iteratedDeriv_two_bezierCoord, hderiv]
  have hd : HasDerivAt
      (fun s : ℝ ↦ 3 * ((8 / 5 : ℝ) * s ^ 2 - (8 / 5 : ℝ) * s + (3 / 5 : ℝ)))
      ((24 / 5 : ℝ) * (2 * t - 1)) t := by
    have hpoly : HasDerivAt (fun s : ℝ ↦ (8 / 5 : ℝ) * s ^ 2 - (8 / 5 : ℝ) * s + (3 / 5 : ℝ))
        ((8 / 5 : ℝ) * (2 * t) - (8 / 5 : ℝ)) t := by
      simpa using (((hasDerivAt_pow 2 t).const_mul (8 / 5 : ℝ)).sub
        ((hasDerivAt_id t).const_mul (8 / 5 : ℝ))).add_const (3 / 5 : ℝ)
    convert hpoly.const_mul (3 : ℝ) using 1
    ring
  exact hd.deriv

/-- Second derivative $P_z''(t; 3, \mathbf{z}) = 12 (2 t - 1)$ for `counterexampleZ`. -/
theorem iteratedDeriv_two_bezierCoord_counterexampleZ (t : ℝ) :
    iteratedDeriv 2 (bezierCoord 3 counterexampleZ) t = 12 * (2 * t - 1) := by
  have hderiv : deriv (bezierCoord 3 counterexampleZ) = fun s : ℝ ↦ 3 * (2 * s - 1) ^ 2 :=
    funext deriv_bezierCoord_counterexampleZ
  rw [iteratedDeriv_two_bezierCoord, hderiv]
  have hd : HasDerivAt (fun s : ℝ ↦ 3 * (2 * s - 1) ^ 2) (12 * (2 * t - 1)) t := by
    have hlin : HasDerivAt (fun s : ℝ ↦ 2 * s - 1) 2 t := by
      simpa using ((hasDerivAt_id t).const_mul (2 : ℝ)).sub_const (1 : ℝ)
    convert (hlin.pow 2).const_mul (3 : ℝ) using 1
    ring
  exact hd.deriv

/-- Exact minimum first derivative $\tilde{\delta} = 3 / 5$ on `[0, 1]` for `counterexampleX`. -/
theorem infDerivIcc_counterexampleX :
    infDerivIcc (bezierCoord 3 counterexampleX) = 3 / 5 := by
  have hcont : ContinuousOn (deriv (bezierCoord 3 counterexampleX)) (Set.Icc (0 : ℝ) 1) :=
    (continuous_deriv_bezierCoord 3 counterexampleX).continuousOn
  refine le_antisymm ?_ ((le_infDerivIcc_iff hcont).mpr fun t _ ↦ ?_)
  · have hle := infDerivIcc_le_deriv hcont (⟨by norm_num, by norm_num⟩ : (1 / 2 : ℝ) ∈ Set.Icc 0 1)
    rw [deriv_bezierCoord_counterexampleX] at hle
    linarith
  · rw [deriv_bezierCoord_counterexampleX]
    have hsq : 0 ≤ (8 / 5 : ℝ) * (t - 1 / 2) ^ 2 := by positivity
    linarith [show 3 * ((8 / 5 : ℝ) * t ^ 2 - (8 / 5 : ℝ) * t + (3 / 5 : ℝ)) =
      3 * ((8 / 5 : ℝ) * (t - 1 / 2) ^ 2 + 1 / 5) by ring]

/-- Exact maximum PDF numerator $\|P_z'(\cdot; 3, \mathbf{z})\|_\infty = 3$ on `[0, 1]` for
`counterexampleZ`. -/
theorem supNormIcc_deriv_counterexampleZ :
    supNormIcc (deriv (bezierCoord 3 counterexampleZ)) = 3 := by
  have hcont : ContinuousOn (deriv (bezierCoord 3 counterexampleZ)) (Set.Icc (0 : ℝ) 1) :=
    (continuous_deriv_bezierCoord 3 counterexampleZ).continuousOn
  refine le_antisymm ((supNormIcc_le_iff hcont).mpr fun t ht ↦ ?_) ?_
  · rw [deriv_bezierCoord_counterexampleZ, abs_of_nonneg (by positivity)]
    have habs : |2 * t - 1| ≤ 1 := abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
    linarith [show (2 * t - 1) ^ 2 ≤ 1 by simpa using pow_le_pow_left₀ (abs_nonneg _) habs 2]
  · have hge := abs_le_supNormIcc hcont (⟨le_rfl, zero_le_one⟩ : (0 : ℝ) ∈ Set.Icc 0 1)
    rw [deriv_bezierCoord_counterexampleZ] at hge
    norm_num at hge; exact hge

/-- Exact curvature constant $\kappa = 12$ for `(counterexampleX, counterexampleZ)`. -/
theorem bezierCurvatureBound_counterexample :
    bezierCurvatureBound 3 counterexampleX counterexampleZ = 12 := by
  have hcont_x :
      ContinuousOn (iteratedDeriv 2 (bezierCoord 3 counterexampleX)) (Set.Icc (0 : ℝ) 1) :=
    (continuous_iteratedDeriv_two_bezierCoord 3 counterexampleX).continuousOn
  have hcont_z :
      ContinuousOn (iteratedDeriv 2 (bezierCoord 3 counterexampleZ)) (Set.Icc (0 : ℝ) 1) :=
    (continuous_iteratedDeriv_two_bezierCoord 3 counterexampleZ).continuousOn
  have hx_le : supNormIcc (iteratedDeriv 2 (bezierCoord 3 counterexampleX)) ≤ 12 :=
    (supNormIcc_le_iff hcont_x).mpr fun t ht ↦ by
      rw [iteratedDeriv_two_bezierCoord_counterexampleX, abs_mul,
        abs_of_pos (by norm_num : (0 : ℝ) < 24 / 5)]
      have habs : |2 * t - 1| ≤ 1 := abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
      linarith
  have hz_eq : supNormIcc (iteratedDeriv 2 (bezierCoord 3 counterexampleZ)) = 12 := by
    refine le_antisymm ((supNormIcc_le_iff hcont_z).mpr fun t ht ↦ ?_) ?_
    · rw [iteratedDeriv_two_bezierCoord_counterexampleZ, abs_mul,
        abs_of_pos (by norm_num : (0 : ℝ) < 12)]
      have habs : |2 * t - 1| ≤ 1 := abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
      linarith
    · have hge := abs_le_supNormIcc hcont_z (⟨le_rfl, zero_le_one⟩ : (0 : ℝ) ∈ Set.Icc 0 1)
      rw [iteratedDeriv_two_bezierCoord_counterexampleZ] at hge
      norm_num at hge; exact hge
  rw [bezierCurvatureBound_def, hz_eq, max_eq_right hx_le]

/-- Exact PDF Lipschitz ratio $\rho = 5$ for `(counterexampleX, counterexampleZ)`. -/
theorem bezierPdfLipschitzRatio_counterexample :
    bezierPdfLipschitzRatio 3 counterexampleX counterexampleZ = 5 := by
  rw [bezierPdfLipschitzRatio_def, supNormIcc_deriv_counterexampleZ, infDerivIcc_counterexampleX]
  norm_num

/-- Non-vacuous degree-3 instantiation of the uniform $O(1/n)$ monotone approximation theorem on
`(counterexampleX, counterexampleZ) ∈ bezierValidSet 3 0 1 \ bezierMonotoneSet 3 0 1`, yielding
rate $3 / (2 n)$. -/
theorem counterexample_bernsteinSampleCoords_rate {n : ℕ} (hn : 1 ≤ n) :
    (counterexampleX, counterexampleZ) ∈ bezierValidSet 3 0 1 \ bezierMonotoneSet 3 0 1 ∧
      (bernsteinSampleCoords 3 n counterexampleX, bernsteinSampleCoords 3 n counterexampleZ) ∈
          bezierMonotoneSet n 0 1 ∧
      sSup ((fun t ↦
          ‖bezierCurve n (bernsteinSampleCoords 3 n counterexampleX)
              (bernsteinSampleCoords 3 n counterexampleZ) t -
              bezierCurve 3 counterexampleX counterexampleZ t‖) '' Set.Icc (0 : ℝ) 1) ≤
        3 / (2 * (n : ℝ)) := by
  have hce := counterexample_mem_bezierValidSet_diff_bezierMonotoneSet
  have hthm := bernsteinSampleCoords_mem_and_sSup_norm_sub_le hce.1 hn
  rw [bezierCurvatureBound_counterexample] at hthm
  exact ⟨hce, hthm.1, hthm.2.trans_eq (by ring)⟩

/-- Joint intended-domain non-vacuity witness instantiating both the monotone approximation theorem
and the empirical MSE gap bound on `(counterexampleX, counterexampleZ)` and the three-point sample
`![0, 1/2, 1]` on `[0, 1]`, yielding MSE discrepancy at most $18 / n$. -/
theorem counterexample_mse_gap_witness {n : ℕ} (hn : 1 ≤ n) :
    let X : Fin 3 → ℝ := ![0, (1 / 2 : ℝ), 1]
    let p := (bernsteinSampleCoords 3 n counterexampleX, bernsteinSampleCoords 3 n counterexampleZ)
    let t := fun j : Fin 3 ↦ bezierParamInv n p.1 (X j)
    let tTilde := fun j : Fin 3 ↦ bezierParamInv 3 counterexampleX (X j)
    (counterexampleX, counterexampleZ) ∈ bezierValidSet 3 0 1 \ bezierMonotoneSet 3 0 1 ∧
      0 < infDerivIcc (bezierCoord 3 counterexampleX) ∧
      (p, t) ∈ bezierRestrictedMseFeasibleSet 3 n X 0 1 ∧
      ((counterexampleX, counterexampleZ), tTilde) ∈ bezierMseFeasibleSet 3 3 X 0 1 ∧
      |bezierMseObj X n p.2 t - bezierMseObj X 3 counterexampleZ tTilde| ≤ 18 / (n : ℝ) := by
  dsimp only
  have hce := counterexample_mem_bezierValidSet_diff_bezierMonotoneSet
  have hδ : 0 < infDerivIcc (bezierCoord 3 counterexampleX) := by
    rw [infDerivIcc_counterexampleX]; norm_num
  have hX : ∀ j : Fin 3, (![0, (1 / 2 : ℝ), 1] : Fin 3 → ℝ) j ∈ Set.Icc (0 : ℝ) 1 := by
    intro j
    fin_cases j <;> norm_num
  have hcor := abs_bezierMseObj_sub_le_bezierParamInv hce.1 hδ hn hX
  dsimp only at hcor
  rw [bezierPdfLipschitzRatio_counterexample, bezierCurvatureBound_counterexample] at hcor
  have hconst : (1 + (5 : ℝ)) * (12 : ℝ) / (4 * (n : ℝ)) = 18 / (n : ℝ) := by ring
  exact ⟨hce, hδ, hcor.1, hcor.2.1, hcor.2.2.trans_eq hconst⟩

end CounterexampleWitness

end Papers.arxiv_2606_23841
