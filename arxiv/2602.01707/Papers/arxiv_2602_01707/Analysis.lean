module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: K R Tyada, "Curvature Preserving Fractal
   Interpolation Functions: A Hybrid Geometric Approach", arXiv:2602.01707 (v1),
   https://arxiv.org/abs/2602.01707. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_01707.CubicFIF

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Polynomial
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.Algebra.Polynomial

/-!
# Convergence and Curvature-Constrained Scaling Bounds (`arXiv:2602.01707v1`, Section 4)

Formalizes Section 4 of K. R. Tyada, *Curvature Preserving Fractal Interpolation
Functions: A Hybrid Geometric Approach* (`arXiv:2602.01707v1`), under standard Lean axioms:
- Theorem 2 (lines 182--195): `uniform_bound_of_functional_eq`, `cpCubicFIF_uniform_bound`,
  `cpCubicFIF_tendsto_spline_uniformly`, and `not_tendsto_spline_paperTheorem41_counterexample`.
- Theorem 3 (lines 199--230): `paper_second_deriv_functional_eq`,
  `paper_iteratedDerivWithin_two_functional_eq`, `abs_rpow_neg_three_halves_sub_le`,
  `abs_signedCurvature_sub_le`, `abs_unsignedCurvature_sub_le`,
  `cpCubicFIF_deriv_uniform_bound`, `cpCubicFIF_second_deriv_uniform_bound`,
  `isFIFSmoothScale_two_of_le_half_amin_sq`, `cpCubicFIF_curvature_constrained_scaling_bound`,
  `cpCubicFIF_exists_curvature_scaling_bound`, and
  `not_curvature_bound_paperTheorem42_counterexample`.
-/

public section

namespace Papers.arxiv_2602_01707

open Set Dynamics NumericalAnalysis PaperLib.CubicSpline
open scoped NNReal Polynomial Topology

section UniformConvergenceTheorem41

variable {M : ℕ} [NeZero M]

private lemma exists_fifSubMap_preimage {x : Fin (M + 1) → ℝ} (hx : StrictMono x)
    {t₀ : ℝ} (ht₀ : t₀ ∈ Icc (x 0) (x (Fin.last M))) :
    ∃ (s : Fin M) (u : ℝ), u ∈ Icc (x 0) (x (Fin.last M)) ∧ fifSubMap x s u = t₀ := by
  obtain ⟨s, hs⟩ := mem_iUnion.mp ((iUnion_Icc_eq_Icc hx.monotone).symm ▸ ht₀)
  have ha : 0 ≤ fifScaleCoeff x s := (fifScaleCoeff_pos hx s).le
  refine ⟨s, fifSubInvMap x s t₀, ⟨?_, ?_⟩, fifSubMap_fifSubInvMap hx s t₀⟩
  · rw [fifSubInvMap_apply]; linarith [div_nonneg (sub_nonneg.mpr hs.1) ha]
  · exact (show fifSubInvMap x s t₀ ≤ fifSubInvMap x s (x s.succ) by
      rw [fifSubInvMap_apply, fifSubInvMap_apply]
      linarith [div_le_div_of_nonneg_right (by linarith [hs.2] :
        t₀ - x s.castSucc ≤ x s.succ - x s.castSucc) ha]).trans_eq (fifSubInvMap_succ hx s)

private lemma uniform_contraction_max_bound {x : Fin (M + 1) → ℝ} (hx : StrictMono x)
    {α : Fin M → ℝ} (hα : IsRBVerticallyContractive α)
    {F S : ℝ → ℝ} (hF_cont : ContinuousOn F (Icc (x 0) (x (Fin.last M))))
    (hS_cont : ContinuousOn S (Icc (x 0) (x (Fin.last M)))) {E : ℝ}
    (hstep : ∀ s : Fin M, ∀ u ∈ Icc (x 0) (x (Fin.last M)),
      |F (fifSubMap x s u) - S (fifSubMap x s u) - α s * (F u - S u)| ≤ E) :
    ∀ t ∈ Icc (x 0) (x (Fin.last M)), |F t - S t| ≤ E / (1 - (rbMaxScale α : ℝ)) := by
  obtain ⟨t₀, ht₀, hmax⟩ := isCompact_Icc.exists_isMaxOn
    ⟨x 0, left_mem_Icc.mpr (hx.monotone (Fin.zero_le _))⟩ (hF_cont.sub hS_cont).norm
  obtain ⟨s, u, hu, ht₀_eq⟩ := exists_fifSubMap_preimage hx ht₀
  have hmax_u : |F u - S u| ≤ |F t₀ - S t₀| := hmax hu
  have hb1 : |α s * (F u - S u)| ≤ (rbMaxScale α : ℝ) * |F t₀ - S t₀| := by
    rw [abs_mul]
    exact mul_le_mul (abs_le_rbMaxScale α s) hmax_u (abs_nonneg _) (rbMaxScale α).coe_nonneg
  have htri := abs_add_le (α s * (F u - S u))
    (F (fifSubMap x s u) - S (fifSubMap x s u) - α s * (F u - S u))
  have hs := hstep s u hu
  rw [add_sub_cancel, ht₀_eq] at htri; rw [ht₀_eq] at hs
  have ht₀_b : |F t₀ - S t₀| ≤ E / (1 - (rbMaxScale α : ℝ)) :=
    (le_div_iff₀ (sub_pos.mpr (NNReal.coe_lt_one.mpr (rbMaxScale_lt_one hα)))).mpr (by linarith)
  exact fun t ht ↦ (hmax ht).trans ht₀_b

private lemma uniform_sub_bound_of_functional_eq {x : Fin (M + 1) → ℝ} (hx : StrictMono x)
    {α : Fin M → ℝ} (hα : IsRBVerticallyContractive α) {F S B : ℝ → ℝ}
    (hF_cont : ContinuousOn F (Icc (x 0) (x (Fin.last M))))
    (hS_cont : ContinuousOn S (Icc (x 0) (x (Fin.last M))))
    (hF_eq : ∀ s : Fin M, ∀ t ∈ Icc (x 0) (x (Fin.last M)),
      F (fifSubMap x s t) = α s * F t + (S (fifSubMap x s t) - α s * B t))
    {D : ℝ} (hD : ∀ u ∈ Icc (x 0) (x (Fin.last M)), |S u - B u| ≤ D) :
    ∀ t ∈ Icc (x 0) (x (Fin.last M)),
      |F t - S t| ≤ (rbMaxScale α : ℝ) * D / (1 - (rbMaxScale α : ℝ)) := by
  refine uniform_contraction_max_bound hx hα hF_cont hS_cont fun s u hu ↦ ?_
  rw [hF_eq s u hu, show α s * F u + (S (fifSubMap x s u) - α s * B u) - S (fifSubMap x s u) -
    α s * (F u - S u) = α s * (S u - B u) by ring, abs_mul]
  exact mul_le_mul (abs_le_rbMaxScale α s) (hD u hu) (abs_nonneg _) (rbMaxScale α).coe_nonneg

/-- Uniform contraction deviation bound on $I = [x_0, x_M]$ for general affine-vertical FIFs. -/
theorem uniform_bound_of_functional_eq {x : Fin (M + 1) → ℝ} (hx : StrictMono x)
    {lam : Fin M → ℝ} (hlam : IsRBVerticallyContractive lam)
    {F S : ℝ → ℝ} (hF_cont : ContinuousOn F (Icc (x 0) (x (Fin.last M))))
    (hS_cont : ContinuousOn S (Icc (x 0) (x (Fin.last M))))
    {V W : Fin M → ℝ → ℝ}
    (hF_eq : ∀ s : Fin M, ∀ t ∈ Icc (x 0) (x (Fin.last M)),
      F (fifSubMap x s t) = lam s * F t + V s t)
    (hS_eq : ∀ s : Fin M, ∀ t ∈ Icc (x 0) (x (Fin.last M)),
      S (fifSubMap x s t) = W s t)
    {M_S Δ_V : ℝ} (hM_S : ∀ t ∈ Icc (x 0) (x (Fin.last M)), |S t| ≤ M_S)
    (hΔ_V : ∀ s : Fin M, ∀ t ∈ Icc (x 0) (x (Fin.last M)), |V s t - W s t| ≤ Δ_V) :
    ∀ t ∈ Icc (x 0) (x (Fin.last M)),
      |F t - S t| ≤ ((rbMaxScale lam : ℝ) * M_S + Δ_V) / (1 - (rbMaxScale lam : ℝ)) := by
  refine uniform_contraction_max_bound hx hlam hF_cont hS_cont fun s u hu ↦ ?_
  rw [hF_eq s u hu, hS_eq s u hu,
    show lam s * F u + V s u - W s u - lam s * (F u - S u) = lam s * S u + (V s u - W s u) by ring]
  have hb : |lam s * S u| ≤ (rbMaxScale lam : ℝ) * M_S := by
    rw [abs_mul]; exact mul_le_mul (abs_le_rbMaxScale lam s) (hM_S u hu) (abs_nonneg _)
      (rbMaxScale lam).coe_nonneg
  linarith [abs_add_le (lam s * S u) (V s u - W s u), hΔ_V s u hu]

/-- Sharp uniform deviation bound $|F_\lambda(t) - S(t)| \le \frac{\|\lambda\|_\infty}{1 -
\|\lambda\|_\infty} D_0$ for `cpCubicFIF` relative to `clampedCubicSpline` and `cpBasePoly`. -/
theorem cpCubicFIF_uniform_bound {x : Fin (M + 1) → ℝ} (hx : StrictMono x)
    (y : Fin (M + 1) → ℝ) (df₀ dfN : ℝ) {lam : Fin M → ℝ}
    (hlam : IsRBVerticallyContractive lam) {D₀ : ℝ}
    (hD₀ : ∀ u ∈ Icc (x 0) (x (Fin.last M)),
      |clampedCubicSpline x y df₀ dfN u - (cpBasePoly x y df₀ dfN).eval u| ≤ D₀) :
    ∀ t ∈ Icc (x 0) (x (Fin.last M)),
      |cpCubicFIF hx y df₀ dfN hlam t - clampedCubicSpline x y df₀ dfN t| ≤
        (rbMaxScale lam : ℝ) * D₀ / (1 - (rbMaxScale lam : ℝ)) :=
  uniform_sub_bound_of_functional_eq hx hlam (continuousOn_cpCubicFIF hx y df₀ dfN hlam)
    (contDiff_two_clampedCubicSpline
      (Nat.succ_le_of_lt (NeZero.pos M)) hx y df₀ dfN).continuous.continuousOn
    (fun s _ ht ↦ cpCubicFIF_fifSubMap_eq hx y df₀ dfN hlam s ht) hD₀

/-- **Theorem 2 (Uniform Convergence as $\max_s |\lambda_s| \to 0$, lines 182--195)**:
`cpCubicFIF` converges uniformly to `clampedCubicSpline` on $[x_0, x_M]$ as
$\max_s |\lambda_s| \to 0$. -/
theorem cpCubicFIF_tendsto_spline_uniformly {x : Fin (M + 1) → ℝ} (hx : StrictMono x)
    (y : Fin (M + 1) → ℝ) (df₀ dfN : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ (lam : Fin M → ℝ) (hlam : IsRBVerticallyContractive lam),
      (rbMaxScale lam : ℝ) < δ →
        ∀ t ∈ Icc (x 0) (x (Fin.last M)),
          |cpCubicFIF hx y df₀ dfN hlam t - clampedCubicSpline x y df₀ dfN t| < ε := by
  let S := clampedCubicSpline x y df₀ dfN
  have hS_cont : ContinuousOn S (Icc (x 0) (x (Fin.last M))) :=
    (contDiff_two_clampedCubicSpline
      (Nat.succ_le_of_lt (NeZero.pos M)) hx y df₀ dfN).continuous.continuousOn
  obtain ⟨u₀, _, hmax⟩ := isCompact_Icc.exists_isMaxOn
    ⟨x 0, left_mem_Icc.mpr (hx.monotone (Fin.zero_le _))⟩
    (hS_cont.sub (cpBasePoly x y df₀ dfN).continuous.continuousOn).norm
  set D₀ := |S u₀ - (cpBasePoly x y df₀ dfN).eval u₀|
  refine ⟨ε / (ε + D₀ + 1), by positivity, fun lam hlam hδ t ht ↦ ?_⟩
  have hbound : |cpCubicFIF hx y df₀ dfN hlam t - clampedCubicSpline x y df₀ dfN t| ≤
      (rbMaxScale lam : ℝ) * D₀ / (1 - (rbMaxScale lam : ℝ)) :=
    cpCubicFIF_uniform_bound hx y df₀ dfN hlam hmax t ht
  have hr_nn : 0 ≤ (rbMaxScale lam : ℝ) := (rbMaxScale lam).coe_nonneg
  have hmul : (rbMaxScale lam : ℝ) * (ε + D₀ + 1) < ε :=
    (lt_div_iff₀ (by positivity : 0 < ε + D₀ + 1)).mp hδ
  have hden : 0 < 1 - (rbMaxScale lam : ℝ) :=
    sub_pos.mpr (NNReal.coe_lt_one.mpr (rbMaxScale_lt_one hlam))
  exact hbound.trans_lt ((div_lt_iff₀ hden).mpr (by nlinarith))

omit [NeZero M] in
private lemma rbMaxScale_le_of_forall_abs_le {ι : Type*} [Finite ι]
    {α : ι → ℝ} {bound : ℝ} (hb : 0 ≤ bound) (h : ∀ i : ι, |α i| ≤ bound) :
    (rbMaxScale α : ℝ) ≤ bound := by
  rw [rbMaxScale_def]
  exact Subtype.coe_le_coe.mpr (Finset.sup_le (α := ℝ≥0) fun i _ ↦
    (Subtype.mk_le_mk.mpr (h i) : (⟨|α i|, abs_nonneg (α i)⟩ : ℝ≥0) ≤ ⟨bound, hb⟩))

/-- **Theorem 2 Counterexample**: on $[0, 2]$ with $M = 2$ ($2 \le M$,
strictly contractive $a_0 = a_1 = 1/2 < 1$), $x = (0, 1, 2)$, $y = (0, 0, 0)$, and clamped cubic
spline $S(t) = t(t - 1)(t - 2)$ (`clampedCubicSpline x y 2 2`), every contractive
$\lambda \in (-1, 1)^2$ admits a continuous interpolating solution $F_\lambda$ to the literal
Theorem 2 functional equation (`F (L_s t) = lam s * F t + S t + paperCorrectionDelta ...`), yet
every solution satisfies $|F(1/2) - S(1/2)| = 3/8$, refuting uniform convergence as
$\max_s |\lambda_s| \to 0$ even under all standing contraction and interpolation hypotheses. -/
theorem not_tendsto_spline_paperTheorem41_counterexample :
    let x : Fin 3 → ℝ := fun k ↦ (k : ℝ)
    let y : Fin 3 → ℝ := fun _ ↦ 0
    let S := clampedCubicSpline x y 2 2
    let I := Icc (x 0) (x (Fin.last 2))
    (∀ s : Fin 2, |fifScaleCoeff x s| < 1) ∧
    (∀ (lam : Fin 2 → ℝ), IsRBVerticallyContractive lam →
      (∃ F_lam : ℝ → ℝ,
        ContinuousOn F_lam I ∧
        (∀ k : Fin 3, F_lam (x k) = y k) ∧
        (∀ s : Fin 2, ∀ t ∈ I,
          F_lam (fifSubMap x s t) =
            lam s * F_lam t + S t + paperCorrectionDelta x y S lam s t)) ∧
      (∀ F : ℝ → ℝ,
        (∀ s : Fin 2, ∀ t ∈ I,
          F (fifSubMap x s t) = lam s * F t + S t + paperCorrectionDelta x y S lam s t) →
        |F (1 / 2) - S (1 / 2)| = 3 / 8)) ∧
    ¬ (∀ (N : ℕ) [NeZero N], 2 ≤ N →
      ∀ (z w : Fin (N + 1) → ℝ) (df₀ dfN : ℝ), StrictMono z →
        (∀ s : Fin N, |fifScaleCoeff z s| < 1) →
        let R := clampedCubicSpline z w df₀ dfN
        let J := Icc (z 0) (z (Fin.last N))
        ∀ ε > 0, ∃ δ > 0, ∀ lam : Fin N → ℝ, IsRBVerticallyContractive lam →
          (rbMaxScale lam : ℝ) < δ →
          ∀ F : ℝ → ℝ, ContinuousOn F J → (∀ k : Fin (N + 1), F (z k) = w k) →
            (∀ s : Fin N, ∀ t ∈ J,
              F (fifSubMap z s t) = lam s * F t + R t + paperCorrectionDelta z w R lam s t) →
            ∀ t ∈ J, |F t - R t| < ε) := by
  intro x y S I
  have hx : StrictMono x := fun _ _ hij ↦ Nat.cast_lt.mpr hij
  have ha : ∀ s : Fin 2, |fifScaleCoeff x s| < 1 := fun s ↦ by
    fin_cases s <;> norm_num [fifScaleCoeff_apply, x, Fin.last]
  let p : ℝ[X] := Polynomial.X ^ 3 - Polynomial.C 3 * Polynomial.X ^ 2 +
    Polynomial.C 2 * Polynomial.X
  have hp_eval : ∀ t : ℝ, p.eval t = t * (t - 1) * (t - 2) := fun t ↦ by simp [p]; ring
  have hp_deg : p.natDegree ≤ 3 :=
    (Polynomial.natDegree_add_le _ _).trans (max_le
      ((Polynomial.natDegree_sub_le _ _).trans (max_le (by simp)
        ((Polynomial.natDegree_C_mul_le _ _).trans (by simp))))
      ((Polynomial.natDegree_C_mul_le _ _).trans (by simp)))
  have hp_deriv : ∀ t : ℝ, HasDerivAt (fun z ↦ p.eval z) (3 * t ^ 2 - 6 * t + 2) t := fun t ↦ by
    have h1 : HasDerivAt (fun z : ℝ ↦ z ^ 3 - 3 * z ^ 2 + 2 * z) (3 * t ^ 2 - 6 * t + 2) t := by
      convert ((hasDerivAt_pow 3 t).sub ((hasDerivAt_pow 2 t).const_mul 3)).add
        ((hasDerivAt_id' t).const_mul 2) using 1; ring
    exact h1.congr_of_eventuallyEq (Filter.EventuallyEq.of_eq (funext fun z ↦ by simp [p]))
  have hS_fn : clampedCubicSplineFn x (fun t ↦ p.eval t) = S := by
    rw [clampedCubicSplineFn_def,
      show ((fun t ↦ p.eval t) ∘ x) = y from funext fun k ↦ by
        fin_cases k <;> norm_num [hp_eval, x, y],
      show deriv (fun t ↦ p.eval t) (x 0) = 2 by
        rw [(hp_deriv (x 0)).deriv]; norm_num [x],
      show deriv (fun t ↦ p.eval t) (x (Fin.last 2)) = 2 by
        rw [(hp_deriv (x (Fin.last 2))).deriv]; norm_num [x, Fin.last]]
  have hS_eq : ∀ t ∈ I, S t = t * (t - 1) * (t - 2) := fun t ht ↦
    (hS_fn ▸ clampedCubicSplineFn_eqOn_of_natDegree_le_three (by omega) hx hp_deg ht).trans
      (hp_eval t)
  have hS_cont : ContinuousOn S I :=
    (contDiff_two_clampedCubicSpline (by omega) hx y 2 2).continuous.continuousOn
  have hC : ∀ (s : Fin 2) (t : ℝ), paperChordInterp x y s t = 0 := fun s t ↦ by
    simp [paperChordInterp_def, y]
  have h0_mem : (0 : ℝ) ∈ I := by norm_num [I, x, Fin.last]
  have h1_mem : (1 : ℝ) ∈ I := by norm_num [I, x, Fin.last]
  have h2_mem : (2 : ℝ) ∈ I := by norm_num [I, x, Fin.last]
  have hhalf_mem : (1 / 2 : ℝ) ∈ I := by norm_num [I, x, Fin.last]
  have hL0 : ∀ t : ℝ, fifSubMap x 0 t = t / 2 := fun t ↦ by
    simp [fifSubMap_apply, fifShiftCoeff_apply, fifScaleCoeff_apply, x, Fin.last]; ring
  have hL1 : ∀ t : ℝ, fifSubMap x 1 t = t / 2 + 1 := fun t ↦ by
    simp [fifSubMap_apply, fifShiftCoeff_apply, fifScaleCoeff_apply, x, Fin.last]; ring
  have hmain : ∀ (lam : Fin 2 → ℝ), IsRBVerticallyContractive lam →
      (∃ F_lam : ℝ → ℝ,
        ContinuousOn F_lam I ∧
        (∀ k : Fin 3, F_lam (x k) = y k) ∧
        (∀ s : Fin 2, ∀ t ∈ I,
          F_lam (fifSubMap x s t) =
            lam s * F_lam t + S t + paperCorrectionDelta x y S lam s t)) ∧
      (∀ F : ℝ → ℝ,
        (∀ s : Fin 2, ∀ t ∈ I,
          F (fifSubMap x s t) = lam s * F t + S t + paperCorrectionDelta x y S lam s t) →
        |F (1 / 2) - S (1 / 2)| = 3 / 8) := by
    intro lam hlam
    let V : Fin 2 → ℝ → ℝ := fun s t ↦ S t + paperCorrectionDelta x y S lam s t
    have hV_cont : ∀ s : Fin 2, ContinuousOn (V s) I := fun s ↦ by
      have hV_eq : EqOn (V s) (fun t ↦ (2 - lam s) * S t) I := fun t _ ↦ by
        dsimp only [V]; rw [paperCorrectionDelta_def, hC]; ring
      exact (continuousOn_const.mul hS_cont).congr hV_eq
    have hjoin : IsFIFEndpointJoined x y lam V := by
      refine ⟨fun s ↦ ?_, fun s ↦ ?_⟩
      · have hx0 : x 0 = 0 := by norm_num [x]
        simp only [V, y, paperCorrectionDelta_def, hC, hx0, hS_eq 0 h0_mem]; norm_num
      · have hx2 : x (Fin.last 2) = 2 := by norm_num [x, Fin.last]
        simp only [V, y, paperCorrectionDelta_def, hC, hx2, hS_eq 2 h2_mem]; norm_num
    refine ⟨⟨univariateFIF hx hlam hV_cont hjoin,
      continuousOn_univariateFIF hx hlam hV_cont hjoin,
      fun k ↦ univariateFIF_node hx hlam hV_cont hjoin k,
      fun s t ht ↦ by
        have heq := univariateFIF_fifSubMap_eq hx hlam hV_cont hjoin s ht
        simpa only [V, add_assoc] using heq⟩,
      fun F hF ↦ ?_⟩
    have h1m1 : 1 - lam 1 ≠ 0 :=
      (sub_pos.mpr ((le_abs_self (lam 1)).trans_lt (hlam 1))).ne'
    have hF2_eq := hF 1 2 h2_mem
    rw [hL1, paperCorrectionDelta_def, hC, hS_eq 2 h2_mem] at hF2_eq
    have hF2 : F 2 = 0 := by
      have hmul : (1 - lam 1) * F 2 = 0 := by linarith
      exact (mul_eq_zero.mp hmul).resolve_left h1m1
    have hF1_eq := hF 0 2 h2_mem
    rw [hL0, paperCorrectionDelta_def, hC, hS_eq 2 h2_mem, hF2] at hF1_eq
    have hF1 : F 1 = 0 := by norm_num at hF1_eq; exact hF1_eq
    have hFhalf_eq := hF 0 1 h1_mem
    rw [hL0, paperCorrectionDelta_def, hC, hS_eq 1 h1_mem, hF1] at hFhalf_eq
    have hFhalf : F (1 / 2) = 0 := by norm_num at hFhalf_eq; exact hFhalf_eq
    rw [hFhalf, hS_eq (1 / 2) hhalf_mem]; norm_num
  refine ⟨ha, hmain, fun hClaim ↦ ?_⟩
  obtain ⟨δ, hδ, hspec⟩ := hClaim 2 (le_refl 2) x y 2 2 hx ha (1 / 4) (by norm_num)
  have hlam0 : IsRBVerticallyContractive (0 : Fin 2 → ℝ) := fun _ ↦ by norm_num
  obtain ⟨⟨F₀, hF₀_cont, hF₀_node, hF₀_eq⟩, hF₀_gap⟩ := hmain 0 hlam0
  have hlt := hspec 0 hlam0
    ((rbMaxScale_le_of_forall_abs_le le_rfl fun _ ↦ by norm_num).trans_lt hδ)
    F₀ hF₀_cont hF₀_node hF₀_eq (1 / 2) hhalf_mem
  linarith [hF₀_gap F₀ hF₀_eq]

end UniformConvergenceTheorem41

section CurvatureBoundsTheorem42

variable {M : ℕ} [NeZero M]

omit [NeZero M] in
/-- Exact chain-rule second-derivative relation $F''(L_s(t)) a_s^2 = \lambda_s F''(t) +
(2 - \lambda_s) S''(t)$ (line 214 of Section 4). -/
theorem paper_second_deriv_functional_eq (x y : Fin (M + 1) → ℝ) (lam : Fin M → ℝ) (s : Fin M)
    {F S : ℝ → ℝ}
    (hfunc : ∀ u : ℝ, F (fifSubMap x s u) =
      lam s * F u + S u + paperCorrectionDelta x y S lam s u)
    {t : ℝ} (hF1 : Differentiable ℝ F)
    (hF2 : DifferentiableAt ℝ (deriv F) (fifSubMap x s t))
    (hF2_t : DifferentiableAt ℝ (deriv F) t)
    (hS1 : Differentiable ℝ S) (hS2_t : DifferentiableAt ℝ (deriv S) t) :
    deriv (deriv F) (fifSubMap x s t) * fifScaleCoeff x s ^ 2 =
      lam s * deriv (deriv F) t + (2 - lam s) * deriv (deriv S) t := by
  have hd_sub : ∀ u : ℝ, HasDerivAt (fifSubMap x s) (fifScaleCoeff x s) u := fun u ↦ by
    rw [fifSubMap_def]
    simpa using ((hasDerivAt_id u).const_mul (fifScaleCoeff x s)).add_const (fifShiftCoeff x s)
  let c := (y s.succ - y s.castSucc) / (x (Fin.last M) - x 0)
  have hd_chord : ∀ u : ℝ, HasDerivAt (paperChordInterp x y s) c u := fun u ↦ by
    rw [show paperChordInterp x y s = fun z ↦ y s.castSucc + c * (z - x 0) from
      funext (paperChordInterp_def x y s)]
    simpa using (((hasDerivAt_id u).sub_const (x 0)).const_mul c).const_add (y s.castSucc)
  have hfn1_eq : (fun u ↦ deriv F (fifSubMap x s u) * fifScaleCoeff x s) =
      fun u ↦ lam s * deriv F u + (2 - lam s) * deriv S u - (1 - lam s) * c := by
    ext u
    have hlu := (hF1 (fifSubMap x s u)).hasDerivAt.comp u (hd_sub u)
    have hru : HasDerivAt (fun z ↦ lam s * F z + S z + paperCorrectionDelta x y S lam s z)
        (lam s * deriv F u + deriv S u + (1 - lam s) * (deriv S u - c)) u :=
      (((hF1 u).hasDerivAt.const_mul (lam s)).add (hS1 u).hasDerivAt).add
        (((hS1 u).hasDerivAt.sub (hd_chord u)).const_mul (1 - lam s))
    linarith [hlu.unique ((funext hfunc) ▸ hru)]
  have hd2_lhs := (hF2.hasDerivAt.comp t (hd_sub t)).mul_const (fifScaleCoeff x s)
  have hd2_rhs : HasDerivAt
      (fun u ↦ lam s * deriv F u + (2 - lam s) * deriv S u - (1 - lam s) * c)
      (lam s * deriv (deriv F) t + (2 - lam s) * deriv (deriv S) t) t := by
    simpa using ((hF2_t.hasDerivAt.const_mul (lam s)).add
      (hS2_t.hasDerivAt.const_mul (2 - lam s))).sub_const ((1 - lam s) * c)
  rw [sq, ← mul_assoc]; exact hd2_lhs.unique (hfn1_eq ▸ hd2_rhs)

/-- Domain-restricted $C^2(I)$ chain-rule second-derivative functional equation
$D_I^2 F(L_s(t)) a_s^2 = \lambda_s D_I^2 F(t) + (2 - \lambda_s) D_I^2 S(t)$ on $I = [x_0, x_M]$
(Theorem 3, lines 200 and 214). -/
theorem paper_iteratedDerivWithin_two_functional_eq {x : Fin (M + 1) → ℝ} (hx : StrictMono x)
    (y : Fin (M + 1) → ℝ) (lam : Fin M → ℝ) (s : Fin M) {F S : ℝ → ℝ}
    (hF : ContDiffOn ℝ 2 F (Icc (x 0) (x (Fin.last M))))
    (hS : ContDiffOn ℝ 2 S (Icc (x 0) (x (Fin.last M))))
    (hfunc : ∀ u ∈ Icc (x 0) (x (Fin.last M)),
      F (fifSubMap x s u) = lam s * F u + S u + paperCorrectionDelta x y S lam s u)
    {t : ℝ} (ht : t ∈ Icc (x 0) (x (Fin.last M))) :
    let I := Icc (x 0) (x (Fin.last M))
    iteratedDerivWithin 2 F I (fifSubMap x s t) * fifScaleCoeff x s ^ 2 =
      lam s * iteratedDerivWithin 2 F I t + (2 - lam s) * iteratedDerivWithin 2 S I t := by
  intro I
  let J := Ioo (x 0) (x (Fin.last M))
  have hlt : x 0 < x (Fin.last M) := hx (Fin.lt_def.mpr (NeZero.pos M))
  have hu : UniqueDiffOn ℝ I := uniqueDiffOn_Icc hlt
  have hmaps : MapsTo (fifSubMap x s) I I := fun u hu_mem ↦ by
    have hmem : fifSubMap x s u ∈ Icc (x s.castSucc) (x s.succ) :=
      image_fifSubMap_Icc hx s ▸ mem_image_of_mem _ hu_mem
    exact ⟨(hx.monotone (Fin.zero_le _)).trans hmem.1, hmem.2.trans (hx.monotone (Fin.le_last _))⟩
  have hmapsJ : MapsTo (fifSubMap x s) J J := fun u hu_mem ↦ by
    have ha_pos : 0 < fifScaleCoeff x s := fifScaleCoeff_pos hx s
    have hL0 : fifSubMap x s (x 0) < fifSubMap x s u := by
      rw [fifSubMap_apply, fifSubMap_apply]
      linarith [mul_lt_mul_of_pos_left hu_mem.1 ha_pos]
    have hLM : fifSubMap x s u < fifSubMap x s (x (Fin.last M)) := by
      rw [fifSubMap_apply, fifSubMap_apply]
      linarith [mul_lt_mul_of_pos_left hu_mem.2 ha_pos]
    rw [fifSubMap_zero] at hL0
    rw [fifSubMap_last hx s] at hLM
    exact ⟨(hx.monotone (Fin.zero_le _)).trans_lt hL0, hLM.trans_le (hx.monotone (Fin.le_last _))⟩
  have hF2_cont : ContinuousOn (iteratedDerivWithin 2 F I) I :=
    hF.continuousOn_iteratedDerivWithin (m := 2) le_rfl hu
  have hS2_cont : ContinuousOn (iteratedDerivWithin 2 S I) I :=
    hS.continuousOn_iteratedDerivWithin (m := 2) le_rfl hu
  have hLHS_cont : ContinuousOn
      (fun z ↦ iteratedDerivWithin 2 F I (fifSubMap x s z) * fifScaleCoeff x s ^ 2) I :=
    (hF2_cont.comp (continuous_fifSubMap x s).continuousOn hmaps).mul continuousOn_const
  have hRHS_cont : ContinuousOn
      (fun z ↦ lam s * iteratedDerivWithin 2 F I z + (2 - lam s) * iteratedDerivWithin 2 S I z) I :=
    (continuousOn_const.mul hF2_cont).add (continuousOn_const.mul hS2_cont)
  have hFJ : ContDiffOn ℝ 2 F J := hF.mono Ioo_subset_Icc_self
  have hSJ : ContDiffOn ℝ 2 S J := hS.mono Ioo_subset_Icc_self
  have hFJ_diff : DifferentiableOn ℝ F J := hFJ.differentiableOn (by norm_num)
  have hSJ_diff : DifferentiableOn ℝ S J := hSJ.differentiableOn (by norm_num)
  have hFJ_d1_diff : DifferentiableOn ℝ (deriv F) J :=
    (hFJ.deriv_of_isOpen (m := 1) isOpen_Ioo (by norm_num)).differentiableOn (by norm_num)
  have hSJ_d1_diff : DifferentiableOn ℝ (deriv S) J :=
    (hSJ.deriv_of_isOpen (m := 1) isOpen_Ioo (by norm_num)).differentiableOn (by norm_num)
  have hEqJ : EqOn
      (fun z ↦ iteratedDerivWithin 2 F I (fifSubMap x s z) * fifScaleCoeff x s ^ 2)
      (fun z ↦ lam s * iteratedDerivWithin 2 F I z + (2 - lam s) * iteratedDerivWithin 2 S I z)
      J := by
    intro u hu_mem
    dsimp only
    have hIu : I ∈ 𝓝 u := Icc_mem_nhds hu_mem.1 hu_mem.2
    have hILu : I ∈ 𝓝 (fifSubMap x s u) := Icc_mem_nhds (hmapsJ hu_mem).1 (hmapsJ hu_mem).2
    rw [iteratedDerivWithin_eq_iteratedDeriv hu (hF.contDiffAt hILu)
        (hmaps (Ioo_subset_Icc_self hu_mem)),
      iteratedDerivWithin_eq_iteratedDeriv hu (hF.contDiffAt hIu)
        (Ioo_subset_Icc_self hu_mem),
      iteratedDerivWithin_eq_iteratedDeriv hu (hS.contDiffAt hIu)
        (Ioo_subset_Icc_self hu_mem)]
    simp only [iteratedDeriv_succ', iteratedDeriv_zero]
    have hd_sub : ∀ z : ℝ, HasDerivAt (fifSubMap x s) (fifScaleCoeff x s) z := fun z ↦ by
      rw [fifSubMap_def]
      simpa using ((hasDerivAt_id z).const_mul (fifScaleCoeff x s)).add_const (fifShiftCoeff x s)
    let c := (y s.succ - y s.castSucc) / (x (Fin.last M) - x 0)
    have hd_chord : ∀ z : ℝ, HasDerivAt (paperChordInterp x y s) c z := fun z ↦ by
      rw [show paperChordInterp x y s = fun w ↦ y s.castSucc + c * (w - x 0) from
        funext (paperChordInterp_def x y s)]
      simpa using (((hasDerivAt_id z).sub_const (x 0)).const_mul c).const_add (y s.castSucc)
    have hev_fn : (fun z ↦ F (fifSubMap x s z)) =ᶠ[𝓝 u]
        fun z ↦ lam s * F z + S z + paperCorrectionDelta x y S lam s z :=
      Filter.eventually_of_mem hIu hfunc
    have hev_d1 : (fun z ↦ deriv F (fifSubMap x s z) * fifScaleCoeff x s) =ᶠ[𝓝 u]
        fun z ↦ lam s * deriv F z + (2 - lam s) * deriv S z - (1 - lam s) * c := by
      filter_upwards [hev_fn.deriv, isOpen_Ioo.mem_nhds hu_mem,
        (continuous_fifSubMap x s).continuousAt (isOpen_Ioo.mem_nhds (hmapsJ hu_mem))] with
        z hz hzJ hzLJ
      have hFz : DifferentiableAt ℝ F z := hFJ_diff.differentiableAt (isOpen_Ioo.mem_nhds hzJ)
      have hFLz : DifferentiableAt ℝ F (fifSubMap x s z) :=
        hFJ_diff.differentiableAt (isOpen_Ioo.mem_nhds hzLJ)
      have hSz : DifferentiableAt ℝ S z := hSJ_diff.differentiableAt (isOpen_Ioo.mem_nhds hzJ)
      have hlu : deriv (fun w ↦ F (fifSubMap x s w)) z =
          deriv F (fifSubMap x s z) * fifScaleCoeff x s :=
        (hFLz.hasDerivAt.comp z (hd_sub z)).deriv
      have hru : HasDerivAt (fun w ↦ lam s * F w + S w + paperCorrectionDelta x y S lam s w)
          (lam s * deriv F z + deriv S z + (1 - lam s) * (deriv S z - c)) z :=
        ((hFz.hasDerivAt.const_mul (lam s)).add hSz.hasDerivAt).add
          ((hSz.hasDerivAt.sub (hd_chord z)).const_mul (1 - lam s))
      linarith [hz, hlu, hru.deriv]
    have hF2_Lu : DifferentiableAt ℝ (deriv F) (fifSubMap x s u) :=
      hFJ_d1_diff.differentiableAt (isOpen_Ioo.mem_nhds (hmapsJ hu_mem))
    have hF2_u : DifferentiableAt ℝ (deriv F) u :=
      hFJ_d1_diff.differentiableAt (isOpen_Ioo.mem_nhds hu_mem)
    have hS2_u : DifferentiableAt ℝ (deriv S) u :=
      hSJ_d1_diff.differentiableAt (isOpen_Ioo.mem_nhds hu_mem)
    have hd2_lhs : HasDerivAt (fun z ↦ deriv F (fifSubMap x s z) * fifScaleCoeff x s)
        (deriv (deriv F) (fifSubMap x s u) * fifScaleCoeff x s * fifScaleCoeff x s) u :=
      (hF2_Lu.hasDerivAt.comp u (hd_sub u)).mul_const (fifScaleCoeff x s)
    have hd2_rhs : HasDerivAt
        (fun z ↦ lam s * deriv F z + (2 - lam s) * deriv S z - (1 - lam s) * c)
        (lam s * deriv (deriv F) u + (2 - lam s) * deriv (deriv S) u) u := by
      simpa using ((hF2_u.hasDerivAt.const_mul (lam s)).add
        (hS2_u.hasDerivAt.const_mul (2 - lam s))).sub_const ((1 - lam s) * c)
    rw [sq, ← mul_assoc]
    linarith [hev_d1.deriv_eq, hd2_lhs.deriv, hd2_rhs.deriv]
  exact hEqJ.of_subset_closure hLHS_cont hRHS_cont Ioo_subset_Icc_self
    (closure_Ioo hlt.ne).superset ht

/-- Global $\frac{3}{2}$-Lipschitz regularity of $\phi(v) = (1 + v^2)^{-3/2}$ on $\mathbb{R}$. -/
theorem abs_rpow_neg_three_halves_sub_le (v w : ℝ) :
    |(1 + v ^ 2) ^ (-(3 : ℝ) / 2) - (1 + w ^ 2) ^ (-(3 : ℝ) / 2)| ≤ (3 / 2) * |v - w| := by
  let φ : ℝ → ℝ := fun u ↦ (1 + u ^ 2) ^ (-(3 : ℝ) / 2)
  let φ' : ℝ → ℝ := fun u ↦ -3 * u * (1 + u ^ 2) ^ (-(5 : ℝ) / 2)
  have hd : ∀ u ∈ (univ : Set ℝ), HasDerivWithinAt φ (φ' u) univ u := fun u _ ↦ by
    have hu1 : HasDerivAt (fun z : ℝ ↦ 1 + z ^ 2) (2 * u) u := by
      simpa using (hasDerivAt_pow 2 u).const_add (1 : ℝ)
    convert (hu1.rpow_const (p := -(3 : ℝ) / 2) (Or.inl (by positivity))).hasDerivWithinAt
      using 1
    dsimp only [φ']; rw [show -(3 : ℝ) / 2 - 1 = -(5 : ℝ) / 2 by norm_num]; ring
  have hbound : ∀ u ∈ (univ : Set ℝ), ‖φ' u‖ ≤ (3 / 2 : ℝ) := fun u _ ↦ by
    rw [Real.norm_eq_abs]; have hpos : 0 < 1 + u ^ 2 := by positivity
    have hpow_ge : 1 + u ^ 2 ≤ (1 + u ^ 2) ^ ((5 : ℝ) / 2) := by
      simpa using Real.rpow_le_rpow_of_exponent_le (by linarith [sq_nonneg u])
        (by norm_num : (1 : ℝ) ≤ 5 / 2)
    have hinv_le : (1 + u ^ 2) ^ (-(5 : ℝ) / 2) ≤ (1 + u ^ 2)⁻¹ := by
      rw [show -(5 : ℝ) / 2 = -((5 : ℝ) / 2) by ring, Real.rpow_neg hpos.le]
      exact inv_anti₀ hpos hpow_ge
    have habs_u : 2 * |u| ≤ 1 + u ^ 2 := by nlinarith [sq_nonneg (|u| - 1), sq_abs u]
    rw [show φ' u = -3 * u * (1 + u ^ 2) ^ (-(5 : ℝ) / 2) from rfl, abs_mul, abs_mul, abs_neg,
      abs_of_pos (by norm_num : (0 : ℝ) < 3), abs_of_nonneg (Real.rpow_nonneg hpos.le _)]
    refine (mul_le_mul_of_nonneg_left hinv_le (by positivity)).trans ?_
    rw [← div_eq_mul_inv, div_le_div_iff₀ hpos (by norm_num : (0 : ℝ) < 2)]; linarith
  simpa [φ, Real.norm_eq_abs] using
    convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le hd hbound (mem_univ w) (mem_univ v)

/-- Exact signed curvature perturbation inequality. -/
theorem abs_signedCurvature_sub_le (I : Set ℝ) (F S : ℝ → ℝ) (t : ℝ) :
    |signedCurvature I F t - signedCurvature I S t| ≤
      |iteratedDerivWithin 2 F I t - iteratedDerivWithin 2 S I t| +
        (3 / 2) * |iteratedDerivWithin 2 S I t| * |derivWithin F I t - derivWithin S I t| := by
  let v := derivWithin F I t; let w := derivWithin S I t
  let a := iteratedDerivWithin 2 F I t; let b := iteratedDerivWithin 2 S I t
  let φv := (1 + v ^ 2) ^ (-(3 : ℝ) / 2); let φw := (1 + w ^ 2) ^ (-(3 : ℝ) / 2)
  have hneg : -((3 : ℝ) / 2) = -(3 : ℝ) / 2 := by ring
  rw [show signedCurvature I F t = a * φv by
      rw [signedCurvature_def, div_eq_mul_inv, ← Real.rpow_neg (by positivity), hneg],
    show signedCurvature I S t = b * φw by
      rw [signedCurvature_def, div_eq_mul_inv, ← Real.rpow_neg (by positivity), hneg],
    show a * φv - b * φw = (a - b) * φv + b * (φv - φw) by ring]
  have hb1 : |(a - b) * φv| ≤ |a - b| := by
    rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg (by positivity) _)]
    exact mul_le_of_le_one_right (abs_nonneg _)
      (Real.rpow_le_one_of_one_le_of_nonpos (by linarith [sq_nonneg v]) (by norm_num))
  have hb2 : |b * (φv - φw)| ≤ (3 / 2) * |b| * |v - w| := by
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_left (abs_rpow_neg_three_halves_sub_le v w)
      (abs_nonneg b)).trans_eq (by ring)
  exact (abs_add_le _ _).trans (add_le_add hb1 hb2)

/-- Exact unsigned curvature perturbation inequality. -/
theorem abs_unsignedCurvature_sub_le (I : Set ℝ) (F S : ℝ → ℝ) (t : ℝ) :
    |unsignedCurvature I F t - unsignedCurvature I S t| ≤
      |iteratedDerivWithin 2 F I t - iteratedDerivWithin 2 S I t| +
        (3 / 2) * |iteratedDerivWithin 2 S I t| * |derivWithin F I t - derivWithin S I t| :=
  (abs_abs_sub_abs_le_abs_sub _ _).trans (abs_signedCurvature_sub_le I F S t)

private lemma continuousOn_iteratedDerivWithin_spline {x : Fin (M + 1) → ℝ} (hx : StrictMono x)
    (y : Fin (M + 1) → ℝ) (df₀ dfN : ℝ) {k : ℕ} (hk : (k : WithTop ℕ∞) ≤ 2) :
    ContinuousOn (iteratedDerivWithin k (clampedCubicSpline x y df₀ dfN)
      (Icc (x 0) (x (Fin.last M)))) (Icc (x 0) (x (Fin.last M))) :=
  (contDiff_two_clampedCubicSpline (Nat.succ_le_of_lt (NeZero.pos M)) hx y df₀ dfN).contDiffOn
    |>.continuousOn_iteratedDerivWithin hk (uniqueDiffOn_Icc (hx (Fin.lt_def.mpr (NeZero.pos M))))

/-- Uniform first-derivative deviation bound for $C^2$ `cpCubicFIF` relative to `S` on
$[x_0, x_M]$. -/
theorem cpCubicFIF_deriv_uniform_bound {x : Fin (M + 1) → ℝ} (hx : StrictMono x)
    (y : Fin (M + 1) → ℝ) (df₀ dfN : ℝ) {lam : Fin M → ℝ}
    (hlam : IsFIFSmoothScale 2 x lam) {D₁ : ℝ}
    (hD₁ : ∀ u ∈ Icc (x 0) (x (Fin.last M)),
      |derivWithin (clampedCubicSpline x y df₀ dfN) (Icc (x 0) (x (Fin.last M))) u -
        derivWithin (fun z ↦ (cpBasePoly x y df₀ dfN).eval z)
          (Icc (x 0) (x (Fin.last M))) u| ≤ D₁) :
    let α₁ := fifDerivScale x lam 1
    ∀ t ∈ Icc (x 0) (x (Fin.last M)),
      |derivWithin
          (cpCubicFIF hx y df₀ dfN (isRBVerticallyContractive_of_isFIFSmoothScale hx hlam))
          (Icc (x 0) (x (Fin.last M))) t -
        derivWithin (clampedCubicSpline x y df₀ dfN) (Icc (x 0) (x (Fin.last M))) t| ≤
        (rbMaxScale α₁ : ℝ) * D₁ / (1 - (rbMaxScale α₁ : ℝ)) :=
  uniform_sub_bound_of_functional_eq hx
    (isRBVerticallyContractive_fifDerivScale hx hlam (by omega : 1 ≤ 2))
    (continuousOn_derivWithin_cpCubicFIF hx y df₀ dfN hlam)
    (by simpa only [iteratedDerivWithin_one] using
      continuousOn_iteratedDerivWithin_spline hx y df₀ dfN (k := 1) (by norm_num))
    (fun s t ht ↦ by
      rw [fifDerivScale_apply, pow_one]
      exact derivWithin_cpCubicFIF_fifSubMap_eq hx y df₀ dfN hlam s ht) hD₁

/-- Uniform second-derivative deviation bound for $C^2$ `cpCubicFIF` relative to `S` on
$[x_0, x_M]$. -/
theorem cpCubicFIF_second_deriv_uniform_bound {x : Fin (M + 1) → ℝ} (hx : StrictMono x)
    (y : Fin (M + 1) → ℝ) (df₀ dfN : ℝ) {lam : Fin M → ℝ}
    (hlam : IsFIFSmoothScale 2 x lam) {D₂ : ℝ}
    (hD₂ : ∀ u ∈ Icc (x 0) (x (Fin.last M)),
      |iteratedDerivWithin 2 (clampedCubicSpline x y df₀ dfN)
          (Icc (x 0) (x (Fin.last M))) u -
        iteratedDerivWithin 2 (fun z ↦ (cpBasePoly x y df₀ dfN).eval z)
          (Icc (x 0) (x (Fin.last M))) u| ≤ D₂) :
    let α₂ := fifDerivScale x lam 2
    ∀ t ∈ Icc (x 0) (x (Fin.last M)),
      |iteratedDerivWithin 2
          (cpCubicFIF hx y df₀ dfN (isRBVerticallyContractive_of_isFIFSmoothScale hx hlam))
          (Icc (x 0) (x (Fin.last M))) t -
        iteratedDerivWithin 2 (clampedCubicSpline x y df₀ dfN)
          (Icc (x 0) (x (Fin.last M))) t| ≤
        (rbMaxScale α₂ : ℝ) * D₂ / (1 - (rbMaxScale α₂ : ℝ)) :=
  uniform_sub_bound_of_functional_eq hx
    (isRBVerticallyContractive_fifDerivScale hx hlam le_rfl)
    (continuousOn_iteratedDerivWithin_two_cpCubicFIF hx y df₀ dfN hlam)
    (continuousOn_iteratedDerivWithin_spline hx y df₀ dfN (k := 2) le_rfl)
    (fun s t ht ↦ by
      rw [fifDerivScale_apply]
      exact iteratedDerivWithin_two_cpCubicFIF_fifSubMap_eq hx y df₀ dfN hlam s ht) hD₂

/-- Bounding $|\lambda_s| \le \frac{1}{2} a_{\min}^2$ guarantees `IsFIFSmoothScale 2 x lam`. -/
theorem isFIFSmoothScale_two_of_le_half_amin_sq {x : Fin (M + 1) → ℝ} (hx : StrictMono x)
    {lam : Fin M → ℝ}
    (hlam : ∀ s : Fin M,
      |lam s| ≤
        (Finset.univ.inf' Finset.univ_nonempty fun r : Fin M ↦ fifScaleCoeff x r) ^ 2 / 2) :
    IsFIFSmoothScale 2 x lam := by
  let amin := Finset.univ.inf' Finset.univ_nonempty fun r : Fin M ↦ fifScaleCoeff x r
  have hamin_pos : 0 < amin := (Finset.lt_inf'_iff _).mpr fun s _ ↦ fifScaleCoeff_pos hx s
  exact fun s ↦ (hlam s).trans_lt ((half_lt_self (sq_pos_of_pos hamin_pos)).trans_le
    (pow_le_pow_left₀ hamin_pos.le (Finset.inf'_le _ (Finset.mem_univ s)) 2))

private lemma div_one_sub_le_two_mul {r b D : ℝ} (hb0 : 0 ≤ b) (hrb : r ≤ b)
    (hb : b ≤ 1 / 2) (hD : 0 ≤ D) : r * D / (1 - r) ≤ 2 * b * D :=
  (div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_right hrb hD)
    (by norm_num : (0 : ℝ) < 1 / 2) (by linarith)).trans_eq (by ring)

/-- **Theorem 3 (Curvature-Constrained Scaling Factor Bound, lines 199--202)**:
choosing $|\lambda_s| \le \min\bigl(\frac{a_{\min}^2}{2},
\frac{\varepsilon a_{\min}^2}{2(D_2 + \frac{3}{2} C a_{\min} D_1 + 1)}\bigr)$ guarantees
$F_\lambda \in C^2(I)$ and $|\kappa_{F_\lambda}(t) - \kappa_S(t)| \le \varepsilon$,
$||\kappa_{F_\lambda}(t)| - |\kappa_S(t)|| \le \varepsilon$ uniformly on $I = [x_0, x_M]$. -/
theorem cpCubicFIF_curvature_constrained_scaling_bound {x : Fin (M + 1) → ℝ} (hx : StrictMono x)
    (y : Fin (M + 1) → ℝ) (df₀ dfN : ℝ) {ε C D₁ D₂ : ℝ} (hε : 0 < ε)
    (hC : ∀ u ∈ Icc (x 0) (x (Fin.last M)),
      |iteratedDerivWithin 2 (clampedCubicSpline x y df₀ dfN)
        (Icc (x 0) (x (Fin.last M))) u| ≤ C)
    (hD₁ : ∀ u ∈ Icc (x 0) (x (Fin.last M)),
      |derivWithin (clampedCubicSpline x y df₀ dfN) (Icc (x 0) (x (Fin.last M))) u -
        derivWithin (fun z ↦ (cpBasePoly x y df₀ dfN).eval z)
          (Icc (x 0) (x (Fin.last M))) u| ≤ D₁)
    (hD₂ : ∀ u ∈ Icc (x 0) (x (Fin.last M)),
      |iteratedDerivWithin 2 (clampedCubicSpline x y df₀ dfN)
        (Icc (x 0) (x (Fin.last M))) u -
        iteratedDerivWithin 2 (fun z ↦ (cpBasePoly x y df₀ dfN).eval z)
          (Icc (x 0) (x (Fin.last M))) u| ≤ D₂)
    {lam : Fin M → ℝ}
    (hlam_bound : ∀ s : Fin M,
      let amin := Finset.univ.inf' Finset.univ_nonempty fun r : Fin M ↦ fifScaleCoeff x r
      |lam s| ≤
        min (amin ^ 2 / 2) (ε * amin ^ 2 / (2 * (D₂ + (3 / 2) * C * amin * D₁ + 1)))) :
    ∃ hlam : IsFIFSmoothScale 2 x lam,
      let F := cpCubicFIF hx y df₀ dfN (isRBVerticallyContractive_of_isFIFSmoothScale hx hlam)
      ContDiffOn ℝ 2 F (Icc (x 0) (x (Fin.last M))) ∧
      ∀ t ∈ Icc (x 0) (x (Fin.last M)),
        |signedCurvature (Icc (x 0) (x (Fin.last M))) F t -
          signedCurvature (Icc (x 0) (x (Fin.last M))) (clampedCubicSpline x y df₀ dfN) t| ≤ ε ∧
        |unsignedCurvature (Icc (x 0) (x (Fin.last M))) F t -
          unsignedCurvature (Icc (x 0) (x (Fin.last M))) (clampedCubicSpline x y df₀ dfN) t| ≤
            ε := by
  let I := Icc (x 0) (x (Fin.last M)); let S := clampedCubicSpline x y df₀ dfN
  let amin := Finset.univ.inf' Finset.univ_nonempty fun r : Fin M ↦ fifScaleCoeff x r
  have hlt : x 0 < x (Fin.last M) := hx (Fin.lt_def.mpr (NeZero.pos M))
  have h0_mem : x 0 ∈ I := left_mem_Icc.mpr hlt.le
  have hC_nn : 0 ≤ C := (abs_nonneg _).trans (hC (x 0) h0_mem)
  have hD₁_nn : 0 ≤ D₁ := (abs_nonneg _).trans (hD₁ (x 0) h0_mem)
  have hD₂_nn : 0 ≤ D₂ := (abs_nonneg _).trans (hD₂ (x 0) h0_mem)
  have hamin_pos : 0 < amin := (Finset.lt_inf'_iff _).mpr fun s _ ↦ fifScaleCoeff_pos hx s
  have hamin_le : ∀ s : Fin M, amin ≤ fifScaleCoeff x s := fun s ↦
    Finset.inf'_le _ (Finset.mem_univ s)
  have hamin_le_one : amin ≤ 1 := (hamin_le ⟨0, NeZero.pos M⟩).trans (by
    rw [fifScaleCoeff_apply, div_le_one (sub_pos.mpr hlt)]
    exact sub_le_sub (hx.monotone (Fin.le_last _)) (hx.monotone (Fin.zero_le _)))
  have hlam2 : IsFIFSmoothScale 2 x lam :=
    isFIFSmoothScale_two_of_le_half_amin_sq hx fun s ↦ (hlam_bound s).trans (min_le_left _ _)
  refine ⟨hlam2, contDiffOn_two_cpCubicFIF hx y df₀ dfN hlam2, fun t ht ↦ ?_⟩
  let F := cpCubicFIF hx y df₀ dfN (isRBVerticallyContractive_of_isFIFSmoothScale hx hlam2)
  let η := Finset.univ.sup' Finset.univ_nonempty fun s : Fin M ↦ |lam s|
  have hη_nn : 0 ≤ η := (abs_nonneg _).trans
    (Finset.le_sup' (fun s : Fin M ↦ |lam s|) (Finset.mem_univ ⟨0, NeZero.pos M⟩))
  have hη_half : η ≤ amin ^ 2 / 2 :=
    Finset.sup'_le _ _ fun s _ ↦ (hlam_bound s).trans (min_le_left _ _)
  have hη_eps : η ≤ ε * amin ^ 2 / (2 * (D₂ + (3 / 2) * C * amin * D₁ + 1)) :=
    Finset.sup'_le _ _ fun s _ ↦ (hlam_bound s).trans (min_le_right _ _)
  have hr₁_le : (rbMaxScale (fifDerivScale x lam 1) : ℝ) ≤ η / amin :=
    rbMaxScale_le_of_forall_abs_le (div_nonneg hη_nn hamin_pos.le) fun s ↦ by
      rw [fifDerivScale_apply, pow_one, abs_div, abs_of_pos (fifScaleCoeff_pos hx s)]
      exact div_le_div₀ hη_nn (Finset.le_sup' (fun r : Fin M ↦ |lam r|) (Finset.mem_univ s))
        hamin_pos (hamin_le s)
  have hr₂_le : (rbMaxScale (fifDerivScale x lam 2) : ℝ) ≤ η / amin ^ 2 :=
    rbMaxScale_le_of_forall_abs_le (div_nonneg hη_nn (pow_nonneg hamin_pos.le 2)) fun s ↦ by
      rw [fifDerivScale_apply, abs_div, abs_of_pos (pow_pos (fifScaleCoeff_pos hx s) 2)]
      exact div_le_div₀ hη_nn (Finset.le_sup' (fun r : Fin M ↦ |lam r|) (Finset.mem_univ s))
        (pow_pos hamin_pos 2) (pow_le_pow_left₀ hamin_pos.le (hamin_le s) 2)
  have hd1_le := (cpCubicFIF_deriv_uniform_bound hx y df₀ dfN hlam2 hD₁ t ht).trans
    (div_one_sub_le_two_mul (by positivity) hr₁_le
      ((div_le_iff₀ hamin_pos).mpr (by nlinarith)) hD₁_nn)
  have hd2_le := (cpCubicFIF_second_deriv_uniform_bound hx y df₀ dfN hlam2 hD₂ t ht).trans
    (div_one_sub_le_two_mul (by positivity) hr₂_le
      ((div_le_iff₀ (pow_pos hamin_pos 2)).mpr (by linarith)) hD₂_nn)
  let M₀ := D₂ + (3 / 2) * C * amin * D₁
  have hM₀_nn : 0 ≤ M₀ := by positivity
  have hdiv_le : 2 * η / amin ^ 2 ≤ ε / (M₀ + 1) := by
    rw [div_le_div_iff₀ (pow_pos hamin_pos 2) (by positivity)]
    linarith [(le_div_iff₀ (by positivity : 0 < 2 * (M₀ + 1))).mp hη_eps]
  have hterm1 : (3 / 2) * |iteratedDerivWithin 2 S I t| *
      |derivWithin F I t - derivWithin S I t| ≤ (3 / 2) * C * (2 * (η / amin) * D₁) :=
    mul_le_mul (mul_le_mul_of_nonneg_left (hC t ht) (by norm_num)) hd1_le (abs_nonneg _)
      (by positivity)
  have halg : 2 * (η / amin ^ 2) * D₂ + (3 / 2) * C * (2 * (η / amin) * D₁) =
      (2 * η / amin ^ 2) * M₀ := by dsimp only [M₀]; field_simp [hamin_pos.ne']
  have hprod : (2 * η / amin ^ 2) * M₀ ≤ ε :=
    (mul_le_mul_of_nonneg_right hdiv_le hM₀_nn).trans (by
      rw [div_mul_eq_mul_div, mul_div_assoc]
      exact mul_le_of_le_one_right hε.le (div_le_one_of_le₀ (by linarith) (by positivity)))
  have hcomb : |iteratedDerivWithin 2 F I t - iteratedDerivWithin 2 S I t| +
      (3 / 2) * |iteratedDerivWithin 2 S I t| * |derivWithin F I t - derivWithin S I t| ≤ ε := by
    linarith
  exact ⟨(abs_signedCurvature_sub_le I F S t).trans hcomb,
    (abs_unsignedCurvature_sub_le I F S t).trans hcomb⟩

/-- Existential form of **Theorem 3**: for every $\varepsilon > 0$, there
exists $\delta > 0$ such that $|\lambda_s| < \delta$ guarantees $F_\lambda \in C^2([x_0, x_M])$ and
$|\kappa_{F_\lambda}(t) - \kappa_S(t)| \le \varepsilon$,
$||\kappa_{F_\lambda}(t)| - |\kappa_S(t)|| \le \varepsilon$ uniformly on $[x_0, x_M]$. -/
theorem cpCubicFIF_exists_curvature_scaling_bound {x : Fin (M + 1) → ℝ} (hx : StrictMono x)
    (y : Fin (M + 1) → ℝ) (df₀ dfN : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ (lam : Fin M → ℝ), (∀ s : Fin M, |lam s| < δ) →
      ∃ (hlam : IsRBVerticallyContractive lam),
        ContDiffOn ℝ 2 (cpCubicFIF hx y df₀ dfN hlam) (Icc (x 0) (x (Fin.last M))) ∧
        ∀ t ∈ Icc (x 0) (x (Fin.last M)),
          |signedCurvature (Icc (x 0) (x (Fin.last M))) (cpCubicFIF hx y df₀ dfN hlam) t -
            signedCurvature (Icc (x 0) (x (Fin.last M))) (clampedCubicSpline x y df₀ dfN) t| ≤ ε ∧
          |unsignedCurvature (Icc (x 0) (x (Fin.last M))) (cpCubicFIF hx y df₀ dfN hlam) t -
            unsignedCurvature (Icc (x 0) (x (Fin.last M))) (clampedCubicSpline x y df₀ dfN) t| ≤
              ε := by
  let I := Icc (x 0) (x (Fin.last M)); let S := clampedCubicSpline x y df₀ dfN
  let B := fun z ↦ (cpBasePoly x y df₀ dfN).eval z
  have hlt : x 0 < x (Fin.last M) := hx (Fin.lt_def.mpr (NeZero.pos M))
  have hne : I.Nonempty := ⟨x 0, left_mem_Icc.mpr hlt.le⟩
  have hu : UniqueDiffOn ℝ I := uniqueDiffOn_Icc hlt
  have hB_cd : ContDiffOn ℝ 2 B I :=
    ((cpBasePoly x y df₀ dfN).contDiff_aeval (R := ℝ) (𝕜 := ℝ) (n := 2)).contDiffOn
  have hS1 : ContinuousOn (derivWithin S I) I := by
    simpa only [iteratedDerivWithin_one] using
      continuousOn_iteratedDerivWithin_spline hx y df₀ dfN (k := 1) (by norm_num)
  have hB1 : ContinuousOn (derivWithin B I) I := by
    simpa only [iteratedDerivWithin_one] using
      hB_cd.continuousOn_iteratedDerivWithin (m := 1) (by norm_num) hu
  have hS2 := continuousOn_iteratedDerivWithin_spline hx y df₀ dfN (k := 2) le_rfl
  have hB2 := hB_cd.continuousOn_iteratedDerivWithin (m := 2) le_rfl hu
  obtain ⟨uC, _, hC⟩ := isCompact_Icc.exists_isMaxOn hne hS2.norm
  obtain ⟨u₁, _, hD₁⟩ := isCompact_Icc.exists_isMaxOn hne (hS1.sub hB1).norm
  obtain ⟨u₂, _, hD₂⟩ := isCompact_Icc.exists_isMaxOn hne (hS2.sub hB2).norm
  set C := |iteratedDerivWithin 2 S I uC|
  set D₁ := |derivWithin S I u₁ - derivWithin B I u₁|
  set D₂ := |iteratedDerivWithin 2 S I u₂ - iteratedDerivWithin 2 B I u₂|
  let amin := Finset.univ.inf' Finset.univ_nonempty fun r : Fin M ↦ fifScaleCoeff x r
  have hamin_pos : 0 < amin := (Finset.lt_inf'_iff _).mpr fun s _ ↦ fifScaleCoeff_pos hx s
  have hC_nn : 0 ≤ C := abs_nonneg _; have hD₁_nn : 0 ≤ D₁ := abs_nonneg _
  have hD₂_nn : 0 ≤ D₂ := abs_nonneg _
  refine ⟨min (amin ^ 2 / 2) (ε * amin ^ 2 / (2 * (D₂ + (3 / 2) * C * amin * D₁ + 1))),
    by positivity, fun lam hlam ↦ ?_⟩
  obtain ⟨hlam2, hF_cd, hcurv⟩ := cpCubicFIF_curvature_constrained_scaling_bound hx y df₀ dfN hε
    hC hD₁ hD₂ (fun s ↦ (hlam s).le)
  exact ⟨isRBVerticallyContractive_of_isFIFSmoothScale hx hlam2, hF_cd, hcurv⟩

omit [NeZero M] in
private lemma hasDerivAt_piecewise_one {g g' : ℝ → ℝ}
    (hg : ∀ t : ℝ, HasDerivAt g (g' t) t) (hg_eq : g 2 = g 0) (hg'_eq : g' 2 = g' 0) (u : ℝ) :
    HasDerivAt (fun z ↦ if z ≤ 1 then g (2 * z) else g (2 * z - 2))
      (if u ≤ 1 then 2 * g' (2 * u) else 2 * g' (2 * u - 2)) u := by
  have hdL : ∀ z : ℝ, HasDerivAt (fun t ↦ g (2 * t)) (2 * g' (2 * z)) z := fun z ↦ by
    have h1 : HasDerivAt (fun t : ℝ ↦ 2 * t) 2 z := by simpa using (hasDerivAt_id z).const_mul 2
    simpa [Function.comp_def, mul_comm] using (hg (2 * z)).comp z h1
  have hdR : ∀ z : ℝ, HasDerivAt (fun t ↦ g (2 * t - 2)) (2 * g' (2 * z - 2)) z := fun z ↦ by
    have h1 : HasDerivAt (fun t : ℝ ↦ 2 * t - 2) 2 z := by
      simpa using ((hasDerivAt_id z).const_mul 2).sub_const 2
    simpa [Function.comp_def, mul_comm] using (hg (2 * z - 2)).comp z h1
  rcases lt_trichotomy u 1 with hu | rfl | hu
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hu.le h)]
    exact (hdL u).congr_of_eventuallyEq (Filter.eventually_of_mem (Iio_mem_nhds hu) fun z hz ↦
      ite_eq_left_iff.mpr fun h ↦ absurd (le_of_lt hz) h)
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd le_rfl h)]
    have hevL : (fun z : ℝ ↦ if z ≤ 1 then g (2 * z) else g (2 * z - 2)) =ᶠ[𝓝[Iic 1] 1]
        fun z ↦ g (2 * z) := Filter.eventually_of_mem self_mem_nhdsWithin fun z hz ↦
      ite_eq_left_iff.mpr fun h ↦ absurd hz h
    have hIic := (hevL.hasDerivWithinAt_iff (ite_eq_left_iff.mpr fun h ↦ absurd le_rfl h)).mpr
      (hdL 1).hasDerivWithinAt
    have hevR : (fun z : ℝ ↦ if z ≤ 1 then g (2 * z) else g (2 * z - 2)) =ᶠ[𝓝[Ioi 1] 1]
        fun z ↦ g (2 * z - 2) := Filter.eventually_of_mem self_mem_nhdsWithin
      fun z (hz : 1 < z) ↦ ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hz)
    have hdr : HasDerivWithinAt (fun t ↦ g (2 * t - 2)) (2 * g' (2 * 1)) (Ioi 1) 1 := by
      convert (hdR 1).hasDerivWithinAt (s := Ioi 1) using 2; norm_num [hg'_eq]
    have hIci := hasDerivWithinAt_Ioi_iff_Ici.mp ((hevR.hasDerivWithinAt_iff (by
      simp only [ite_eq_left_iff.mpr (fun h ↦ absurd le_rfl h)]; norm_num [hg_eq])).mpr hdr)
    simpa only [Iic_union_Ici, hasDerivWithinAt_univ] using hIic.union hIci
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.mpr hu))]
    exact (hdR u).congr_of_eventuallyEq (Filter.eventually_of_mem (Ioi_mem_nhds hu) fun z hz ↦
      ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hz))

omit [NeZero M] in
private lemma contDiff_two_and_iteratedDerivWithin_Icc {f f' f'' : ℝ → ℝ}
    (hf : ∀ u : ℝ, HasDerivAt f (f' u) u) (hf' : ∀ u : ℝ, HasDerivAt f' (f'' u) u)
    (hf'' : Continuous f'') :
    ContDiff ℝ 2 f ∧
      ∀ t ∈ Icc (0 : ℝ) 2, iteratedDerivWithin 2 f (Icc (0 : ℝ) 2) t = f'' t := by
  have hf'cd : ContDiff ℝ ((0 : ℕ∞) + 1) f' := contDiff_succ_iff_deriv.mpr
    ⟨fun u ↦ (hf' u).differentiableAt, by simp,
      by rw [show deriv f' = f'' from funext fun u ↦ (hf' u).deriv]; exact contDiff_zero.mpr hf''⟩
  have hcd : ContDiff ℝ 2 f := show ContDiff ℝ ((1 : ℕ∞) + 1) f from contDiff_succ_iff_deriv.mpr
    ⟨fun u ↦ (hf u).differentiableAt, by simp,
      by rw [show deriv f = f' from funext fun u ↦ (hf u).deriv]; exact hf'cd⟩
  refine ⟨hcd, fun t ht ↦ ?_⟩
  rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc (by norm_num)) hcd.contDiffAt ht,
    iteratedDeriv_succ, iteratedDeriv_one,
    show deriv f = f' from funext fun z ↦ (hf z).deriv, (hf' t).deriv]

/-- **Theorem 3 Counterexample**: for $M = 2$ on $I = [0, 2]$ with
$x = (0, 1, 2)$, $S(t) = t^2(2 - t)^2 \in C^2(I)$, $\lambda = (0, 0)$, and $F(u) = S(2u)$ on
$[0, 1]$, $F(u) = S(2u - 2)$ on $(1, 2]$, we have $F \in C^2(I)$ and
$F(L_s(t)) = \lambda_s F(t) + S(t)$ on $I$, yet
$|\kappa_F(1) - \kappa_S(1)| = 36$ and $||\kappa_F(1)| - |\kappa_S(1)|| = 28$. -/
theorem not_curvature_bound_paperTheorem42_counterexample :
    let x : Fin 3 → ℝ := fun k ↦ (k : ℝ)
    let S : ℝ → ℝ := fun t ↦ t ^ 2 * (2 - t) ^ 2
    let lam : Fin 2 → ℝ := fun _ ↦ 0
    let F : ℝ → ℝ := fun u ↦ if u ≤ 1 then S (2 * u) else S (2 * u - 2)
    ContDiffOn ℝ 2 S (Icc 0 2) ∧
    ContDiffOn ℝ 2 F (Icc 0 2) ∧
    (∀ s : Fin 2, ∀ t ∈ Icc (x 0) (x (Fin.last 2)), F (fifSubMap x s t) = lam s * F t + S t) ∧
    |signedCurvature (Icc 0 2) F 1 - signedCurvature (Icc 0 2) S 1| = 36 ∧
    |unsignedCurvature (Icc 0 2) F 1 - unsignedCurvature (Icc 0 2) S 1| = 28 ∧
    ¬ (∀ (N : ℕ) [NeZero N] (z : Fin (N + 1) → ℝ), StrictMono z →
      ∀ (G R : ℝ → ℝ),
        ContDiffOn ℝ 2 R (Icc (z 0) (z (Fin.last N))) →
        ContDiffOn ℝ 2 G (Icc (z 0) (z (Fin.last N))) →
        ∀ (μ : Fin N → ℝ),
          (∀ s : Fin N, ∀ t ∈ Icc (z 0) (z (Fin.last N)),
            G (fifSubMap z s t) = μ s * G t + R t) →
          ∀ (K C M₂ ε : ℝ), 0 ≤ K → 0 ≤ C → 0 < M₂ → 0 < ε →
            (∀ t ∈ Icc (z 0) (z (Fin.last N)),
              |derivWithin R (Icc (z 0) (z (Fin.last N))) t| ≤ K) →
            (∀ t ∈ Icc (z 0) (z (Fin.last N)),
              |iteratedDerivWithin 2 R (Icc (z 0) (z (Fin.last N))) t| ≤ C) →
            (∀ t ∈ Icc (z 0) (z (Fin.last N)),
              |iteratedDerivWithin 2 G (Icc (z 0) (z (Fin.last N))) t| ≤ M₂) →
            (∀ s : Fin N, |μ s| ≤ min (fifScaleCoeff z s)
              (min (3 * C / (ε * (1 + K ^ 2) ^ ((3 : ℝ) / 2)))
                (ε * (1 + K ^ 2) ^ ((3 : ℝ) / 2) / M₂))) →
            ∀ t ∈ Icc (z 0) (z (Fin.last N)),
              |unsignedCurvature (Icc (z 0) (z (Fin.last N))) G t -
                unsignedCurvature (Icc (z 0) (z (Fin.last N))) R t| ≤ ε) := by
  intro x S lam F
  let S₁ : ℝ → ℝ := fun t ↦ 8 * t - 12 * t ^ 2 + 4 * t ^ 3
  let S₂ : ℝ → ℝ := fun t ↦ 8 - 24 * t + 12 * t ^ 2
  have hS_deriv : ∀ t : ℝ, HasDerivAt S (S₁ t) t := fun t ↦ by
    have hsub : HasDerivAt (fun z : ℝ ↦ 2 - z) (-1) t := by
      simpa using (hasDerivAt_id t).const_sub 2
    have h2 : HasDerivAt (fun z : ℝ ↦ (2 - z) ^ 2) (-(2 * (2 - t))) t := by
      simpa [Function.comp_def] using (hasDerivAt_pow 2 (2 - t)).comp t hsub
    convert (by simpa using hasDerivAt_pow 2 t : HasDerivAt (fun z : ℝ ↦ z ^ 2) (2 * t) t).mul
      h2 using 1; dsimp only [S₁]; ring
  have hS₁_deriv : ∀ t : ℝ, HasDerivAt S₁ (S₂ t) t := fun t ↦ by
    convert ((by simpa using (hasDerivAt_id t).const_mul 8 : HasDerivAt (fun z : ℝ ↦ 8 * z) 8 t).sub
      (by simpa using (hasDerivAt_pow 2 t).const_mul 12)).add
      (by simpa using (hasDerivAt_pow 3 t).const_mul 4) using 1; dsimp only [S₂]; ring
  let F₁ : ℝ → ℝ := fun u ↦ if u ≤ 1 then 2 * S₁ (2 * u) else 2 * S₁ (2 * u - 2)
  let F₂ : ℝ → ℝ := fun u ↦ if u ≤ 1 then 4 * S₂ (2 * u) else 4 * S₂ (2 * u - 2)
  have hF_deriv : ∀ u : ℝ, HasDerivAt F (F₁ u) u :=
    hasDerivAt_piecewise_one hS_deriv (by norm_num [S]) (by norm_num [S₁])
  have hF₁_deriv : ∀ u : ℝ, HasDerivAt F₁ (F₂ u) u := fun u ↦ by
    have h := hasDerivAt_piecewise_one (fun t ↦ (hS₁_deriv t).const_mul 2)
      (by norm_num [S₁]) (by norm_num [S₂]) u
    rwa [show (if u ≤ 1 then 2 * (2 * S₂ (2 * u)) else 2 * (2 * S₂ (2 * u - 2))) = F₂ u by
      dsimp only [F₂]; split_ifs <;> ring] at h
  have hF₂_cont : Continuous F₂ := by
    have hL : ContinuousOn F₂ (Iic 1) :=
      (by fun_prop : Continuous fun u : ℝ ↦ 4 * S₂ (2 * u)).continuousOn.congr
        fun u hu ↦ ite_eq_left_iff.mpr fun h ↦ absurd hu h
    have hR : ContinuousOn F₂ (Ici 1) :=
      (by fun_prop : Continuous fun u : ℝ ↦ 4 * S₂ (2 * u - 2)).continuousOn.congr
        fun u (hu : 1 ≤ u) ↦ by
          rcases eq_or_lt_of_le hu with rfl | hu_lt
          · norm_num [F₂, S₂]
          · exact ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hu_lt)
    exact continuousOn_univ.mp
      (Iic_union_Ici (a := (1 : ℝ)) ▸ hL.union_of_isClosed hR isClosed_Iic isClosed_Ici)
  obtain ⟨hS_cd, hS2_eq⟩ :=
    contDiff_two_and_iteratedDerivWithin_Icc hS_deriv hS₁_deriv (by fun_prop)
  obtain ⟨hF_cd, hF2_eq⟩ := contDiff_two_and_iteratedDerivWithin_Icc hF_deriv hF₁_deriv hF₂_cont
  have hfunc : ∀ s : Fin 2, ∀ t ∈ Icc (x 0) (x (Fin.last 2)),
      F (fifSubMap x s t) = lam s * F t + S t := fun s t ht ↦ by
    have ht0 : 0 ≤ t := by simpa [x] using ht.1
    have ht2 : t ≤ 2 := by simpa [x, Fin.last] using ht.2
    fin_cases s
    · have hsub : fifSubMap x ⟨0, by decide⟩ t = t / 2 := by
        simp [fifSubMap_apply, fifShiftCoeff_apply, fifScaleCoeff_apply, x, Fin.last]; ring
      rw [hsub]; dsimp only [F, lam]; rw [ite_eq_left_iff.mpr (fun h ↦ by linarith)]; ring_nf
    · have hsub : fifSubMap x ⟨1, by decide⟩ t = t / 2 + 1 := by
        simp [fifSubMap_apply, fifShiftCoeff_apply, fifScaleCoeff_apply, x, Fin.last]; ring
      rw [hsub]; dsimp only [F, lam]
      rcases eq_or_lt_of_le ht0 with rfl | ht_pos
      · norm_num [S]
      · rw [ite_eq_right_iff.mpr (fun h ↦ by linarith)]; ring_nf
  have hu : UniqueDiffOn ℝ (Icc (0 : ℝ) 2) := uniqueDiffOn_Icc (by norm_num)
  have h1_mem : (1 : ℝ) ∈ Icc (0 : ℝ) 2 := by norm_num
  have hks : signedCurvature (Icc (0 : ℝ) 2) S 1 = -4 := by
    simp only [signedCurvature_def, (hS_deriv 1).hasDerivWithinAt.derivWithin (hu 1 h1_mem),
      hS2_eq 1 h1_mem, S₁, S₂]; norm_num
  have hkf : signedCurvature (Icc (0 : ℝ) 2) F 1 = 32 := by
    simp only [signedCurvature_def, (hF_deriv 1).hasDerivWithinAt.derivWithin (hu 1 h1_mem),
      hF2_eq 1 h1_mem, F₁, F₂, S₁, S₂]; norm_num
  have hsigned : |signedCurvature (Icc 0 2) F 1 - signedCurvature (Icc 0 2) S 1| = 36 := by
    rw [hkf, hks]; norm_num
  have hunsigned : |unsignedCurvature (Icc 0 2) F 1 - unsignedCurvature (Icc 0 2) S 1| = 28 := by
    simp only [unsignedCurvature_def, hkf, hks]; norm_num
  refine ⟨hS_cd.contDiffOn, hF_cd.contDiffOn, hfunc, hsigned, hunsigned, fun hClaim ↦ ?_⟩
  have hx : StrictMono x := fun _ _ hij ↦ Nat.cast_lt.mpr hij
  have hx0 : x 0 = 0 := by norm_num [x]
  have hx2 : x (Fin.last 2) = 2 := by norm_num [x, Fin.last]
  have hK : ∀ t ∈ Icc (0 : ℝ) 2, |derivWithin S (Icc (0 : ℝ) 2) t| ≤ 16 := fun t ht ↦ by
    rw [(hS_deriv t).hasDerivWithinAt.derivWithin (hu t ht),
      show S₁ t = -4 * (t * (2 - t)) * (t - 1) by dsimp only [S₁]; ring,
      abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 4),
      abs_of_nonneg (mul_nonneg ht.1 (by linarith [ht.2] : 0 ≤ 2 - t))]
    have h1 : t * (2 - t) ≤ 1 := by nlinarith [sq_nonneg (t - 1)]
    have h2 : |t - 1| ≤ 1 := abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
    nlinarith [mul_nonneg ht.1 (by linarith [ht.2] : 0 ≤ 2 - t), abs_nonneg (t - 1)]
  have hC : ∀ t ∈ Icc (0 : ℝ) 2, |iteratedDerivWithin 2 S (Icc (0 : ℝ) 2) t| ≤ 8 := fun t ht ↦ by
    rw [hS2_eq t ht, show S₂ t = 12 * (t - 1) ^ 2 - 4 by dsimp only [S₂]; ring, abs_le]
    have hsq : (t - 1) ^ 2 ≤ 1 := by nlinarith [ht.1, ht.2]
    constructor <;> nlinarith [sq_nonneg (t - 1)]
  have hM₂ : ∀ t ∈ Icc (0 : ℝ) 2, |iteratedDerivWithin 2 F (Icc (0 : ℝ) 2) t| ≤ 32 :=
    fun t ht ↦ by
      rw [hF2_eq t ht]; dsimp only [F₂]; split_ifs
      · have hsq : (2 * t - 1) ^ 2 ≤ 1 := by nlinarith [ht.1]
        rw [show 4 * S₂ (2 * t) = 48 * (2 * t - 1) ^ 2 - 16 by dsimp only [S₂]; ring, abs_le]
        constructor <;> nlinarith [sq_nonneg (2 * t - 1)]
      · have hsq : (2 * t - 3) ^ 2 ≤ 1 := by nlinarith [ht.2]
        rw [show 4 * S₂ (2 * t - 2) = 48 * (2 * t - 3) ^ 2 - 16 by dsimp only [S₂]; ring, abs_le]
        constructor <;> nlinarith [sq_nonneg (2 * t - 3)]
  have hlam_min : ∀ s : Fin 2, |lam s| ≤ min (fifScaleCoeff x s)
      (min (3 * 8 / (1 * (1 + (16 : ℝ) ^ 2) ^ ((3 : ℝ) / 2)))
        (1 * (1 + (16 : ℝ) ^ 2) ^ ((3 : ℝ) / 2) / 32)) := fun s ↦ by
    rw [show |lam s| = 0 by simp [lam]]
    exact le_min (fifScaleCoeff_pos hx s).le (le_min (by positivity) (by positivity))
  have hbound := hClaim 2 x hx F S (by simpa only [hx0, hx2] using hS_cd.contDiffOn)
    (by simpa only [hx0, hx2] using hF_cd.contDiffOn) lam hfunc 16 8 32 1
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by simpa only [hx0, hx2] using hK) (by simpa only [hx0, hx2] using hC)
    (by simpa only [hx0, hx2] using hM₂) hlam_min 1 (by simpa only [hx0, hx2] using h1_mem)
  simp only [hx0, hx2] at hbound; linarith

end CurvatureBoundsTheorem42

end Papers.arxiv_2602_01707
