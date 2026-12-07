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

public import Papers.arxiv_2602_01707.Analysis

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Topology.Algebra.Polynomial

/-!
# Curvature Stability & Benchmark Instantiations (`arXiv:2602.01707v1`, Sections 4.1 & 5)

Formalizes Section 4.1 (Theorem 4, Curvature Stability, lines 236--277) and Section 5
(Test Cases 1, 2, and 3, lines 285--326) of K. R. Tyada, *Curvature Preserving Fractal
Interpolation Functions: A Hybrid Geometric Approach* (`arXiv:2602.01707v1`), under standard Lean
axioms: `curvature_stability`, `cpCubicFIF_curvature_stability`, `curvature_stability_nonvacuity`,
`intervalIntegrable_curvaturePenalty_cpCubicFIF`, `cpCubicFIF_nonvacuity`,
`testCase1_lowCurvature_exact_zero_deviation`, `testCase2_highCurvature_nonvacuity`, and
`testCase3_noisySine_nonvacuity`.
-/

public section

namespace Papers.arxiv_2602_01707

open Set Dynamics NumericalAnalysis PaperLib.CubicSpline
open scoped NNReal Polynomial Topology

section CurvatureStability

variable {M : ℕ} [NeZero M]

private lemma exists_fifSubMap_preimage_stab {x : Fin (M + 1) → ℝ} (hx : StrictMono x)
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

private lemma uniform_contraction_theta_bound {x : Fin (M + 1) → ℝ} (hx : StrictMono x)
    {α : Fin M → ℝ} {θ E : ℝ} (hθ : θ < 1) (hα : (rbMaxScale α : ℝ) ≤ θ)
    {G F : ℝ → ℝ} (hG_cont : ContinuousOn G (Icc (x 0) (x (Fin.last M))))
    (hF_cont : ContinuousOn F (Icc (x 0) (x (Fin.last M))))
    (hstep : ∀ s : Fin M, ∀ u ∈ Icc (x 0) (x (Fin.last M)),
      |G (fifSubMap x s u) - F (fifSubMap x s u) - α s * (G u - F u)| ≤ E) :
    ∀ t ∈ Icc (x 0) (x (Fin.last M)), |G t - F t| ≤ E / (1 - θ) := by
  obtain ⟨t₀, ht₀, hmax⟩ := isCompact_Icc.exists_isMaxOn
    ⟨x 0, left_mem_Icc.mpr (hx.monotone (Fin.zero_le _))⟩ (hG_cont.sub hF_cont).norm
  obtain ⟨s, u, hu, ht₀_eq⟩ := exists_fifSubMap_preimage_stab hx ht₀
  have hb1 : |α s * (G u - F u)| ≤ θ * |G t₀ - F t₀| := by
    rw [abs_mul]
    exact mul_le_mul ((abs_le_rbMaxScale α s).trans hα) (hmax hu) (abs_nonneg _)
      ((rbMaxScale α).coe_nonneg.trans hα)
  have htri := abs_add_le (α s * (G u - F u))
    (G (fifSubMap x s u) - F (fifSubMap x s u) - α s * (G u - F u))
  have hs := hstep s u hu
  rw [add_sub_cancel, ht₀_eq] at htri; rw [ht₀_eq] at hs
  have ht₀_b : |G t₀ - F t₀| ≤ E / (1 - θ) :=
    (le_div_iff₀ (sub_pos.mpr hθ)).mpr (by linarith)
  exact fun t ht ↦ (hmax ht).trans ht₀_b

omit [NeZero M] in
private lemma rbMaxScale_le_of_abs_le {ι : Type*} [Finite ι]
    {α : ι → ℝ} {bound : ℝ} (hb : 0 ≤ bound) (h : ∀ i : ι, |α i| ≤ bound) :
    (rbMaxScale α : ℝ) ≤ bound := by
  rw [rbMaxScale_def]
  exact Subtype.coe_le_coe.mpr (Finset.sup_le (α := ℝ≥0) fun i _ ↦
    (Subtype.mk_le_mk.mpr (h i) : (⟨|α i|, abs_nonneg (α i)⟩ : ℝ≥0) ≤ ⟨bound, hb⟩))

private lemma exists_smoothScale_neighborhood {x : Fin (M + 1) → ℝ} (hx : StrictMono x)
    {lam : Fin M → ℝ} (hlam : IsFIFSmoothScale 2 x lam) :
    ∃ δ > 0, ∃ θ₁ < 1, ∃ θ₂ < 1, ∀ lamBar : Fin M → ℝ,
      (Finset.univ.sup' Finset.univ_nonempty fun s : Fin M ↦ |lamBar s - lam s|) < δ →
        IsFIFSmoothScale 2 x lamBar ∧
        (rbMaxScale (fifDerivScale x lamBar 1) : ℝ) ≤ θ₁ ∧
        (rbMaxScale (fifDerivScale x lamBar 2) : ℝ) ≤ θ₂ := by
  have hlt : x 0 < x (Fin.last M) := hx (Fin.lt_def.mpr (NeZero.pos M))
  let gap : Fin M → ℝ := fun s ↦ fifScaleCoeff x s ^ 2 - |lam s|
  let δ := (Finset.univ.inf' Finset.univ_nonempty gap) / 2
  have hδ : 0 < δ := half_pos ((Finset.lt_inf'_iff _).mpr fun s _ ↦
    sub_pos.mpr (isFIFSmoothScale_iff.mp hlam s))
  let mid : Fin M → ℝ := fun s ↦ (|lam s| + fifScaleCoeff x s ^ 2) / 2
  let θ₁ := Finset.univ.sup' Finset.univ_nonempty fun s : Fin M ↦ mid s / fifScaleCoeff x s
  let θ₂ := Finset.univ.sup' Finset.univ_nonempty fun s : Fin M ↦ mid s / fifScaleCoeff x s ^ 2
  have hmid_lt : ∀ s : Fin M, mid s < fifScaleCoeff x s ^ 2 := fun s ↦ by
    have hs := isFIFSmoothScale_iff.mp hlam s; dsimp only [mid]; linarith
  have hθ₁ : θ₁ < 1 := (Finset.sup'_lt_iff _).mpr fun s _ ↦ by
    have ha_pos : 0 < fifScaleCoeff x s := fifScaleCoeff_pos hx s
    have ha_le : fifScaleCoeff x s ≤ 1 := by
      rw [fifScaleCoeff_apply, div_le_one (sub_pos.mpr hlt)]
      linarith [hx.monotone (Fin.zero_le s.castSucc), hx.monotone (Fin.le_last s.succ)]
    rw [div_lt_one ha_pos]
    exact (hmid_lt s).trans_le (by nlinarith)
  have hθ₂ : θ₂ < 1 := (Finset.sup'_lt_iff _).mpr fun s _ ↦ by
    rw [div_lt_one (pow_pos (fifScaleCoeff_pos hx s) 2)]; exact hmid_lt s
  refine ⟨δ, hδ, θ₁, hθ₁, θ₂, hθ₂, fun lamBar hd ↦ ?_⟩
  have hbar_le : ∀ s : Fin M, |lamBar s| ≤ mid s := fun s ↦ by
    have hs1 : |lamBar s - lam s| ≤ δ :=
      (Finset.le_sup' (fun r : Fin M ↦ |lamBar r - lam r|) (Finset.mem_univ s)).trans hd.le
    have hs2 : δ ≤ gap s / 2 :=
      div_le_div_of_nonneg_right (Finset.inf'_le gap (Finset.mem_univ s)) (by norm_num)
    have htri : |lamBar s| ≤ |lamBar s - lam s| + |lam s| := by
      simpa using abs_add_le (lamBar s - lam s) (lam s)
    dsimp only [mid, gap] at *; linarith
  let s₀ : Fin M := ⟨0, NeZero.pos M⟩
  refine ⟨fun s ↦ (hbar_le s).trans_lt (hmid_lt s), ?_, ?_⟩
  · refine rbMaxScale_le_of_abs_le
      ((div_nonneg (by dsimp only [mid]; positivity) (fifScaleCoeff_pos hx s₀).le).trans
        (Finset.le_sup' (fun r : Fin M ↦ mid r / fifScaleCoeff x r) (Finset.mem_univ s₀)))
      fun s ↦ ?_
    rw [fifDerivScale_apply, pow_one, abs_div, abs_of_pos (fifScaleCoeff_pos hx s)]
    exact (div_le_div_of_nonneg_right (hbar_le s) (fifScaleCoeff_pos hx s).le).trans
      (Finset.le_sup' (fun r : Fin M ↦ mid r / fifScaleCoeff x r) (Finset.mem_univ s))
  · refine rbMaxScale_le_of_abs_le
      ((div_nonneg (by dsimp only [mid]; positivity)
        (pow_nonneg (fifScaleCoeff_pos hx s₀).le 2)).trans
        (Finset.le_sup' (fun r : Fin M ↦ mid r / fifScaleCoeff x r ^ 2) (Finset.mem_univ s₀)))
      fun s ↦ ?_
    rw [fifDerivScale_apply, abs_div, abs_of_pos (pow_pos (fifScaleCoeff_pos hx s) 2)]
    exact (div_le_div_of_nonneg_right (hbar_le s) (pow_nonneg (fifScaleCoeff_pos hx s).le 2)).trans
      (Finset.le_sup' (fun r : Fin M ↦ mid r / fifScaleCoeff x r ^ 2) (Finset.mem_univ s))

private lemma curvature_stability_core {x : Fin (M + 1) → ℝ} (hx : StrictMono x)
    {lam : Fin M → ℝ} (hlam : IsFIFSmoothScale 2 x lam)
    {F : ℝ → ℝ} (hF_cd : ContDiffOn ℝ 2 F (Icc (x 0) (x (Fin.last M))))
    {K₁ K₂ : ℝ} (hK₁ : 0 ≤ K₁) (hK₂ : 0 ≤ K₂) :
    ∃ δ > 0, ∃ C₁ > 0, ∃ C₂ > 0, ∀ lamBar : Fin M → ℝ,
      let dlam := Finset.univ.sup' Finset.univ_nonempty fun s : Fin M ↦ |lamBar s - lam s|
      dlam < δ →
        ∃ _ : IsFIFSmoothScale 2 x lamBar,
          ∀ FBar : ℝ → ℝ,
            ContDiffOn ℝ 2 FBar (Icc (x 0) (x (Fin.last M))) →
            (∀ s : Fin M, ∀ u ∈ Icc (x 0) (x (Fin.last M)),
              |derivWithin FBar (Icc (x 0) (x (Fin.last M))) (fifSubMap x s u) -
                derivWithin F (Icc (x 0) (x (Fin.last M))) (fifSubMap x s u) -
                fifDerivScale x lamBar 1 s *
                  (derivWithin FBar (Icc (x 0) (x (Fin.last M))) u -
                    derivWithin F (Icc (x 0) (x (Fin.last M))) u)| ≤
                (|lamBar s - lam s| / fifScaleCoeff x s) * K₁) →
            (∀ s : Fin M, ∀ u ∈ Icc (x 0) (x (Fin.last M)),
              |iteratedDerivWithin 2 FBar (Icc (x 0) (x (Fin.last M))) (fifSubMap x s u) -
                iteratedDerivWithin 2 F (Icc (x 0) (x (Fin.last M))) (fifSubMap x s u) -
                fifDerivScale x lamBar 2 s *
                  (iteratedDerivWithin 2 FBar (Icc (x 0) (x (Fin.last M))) u -
                    iteratedDerivWithin 2 F (Icc (x 0) (x (Fin.last M))) u)| ≤
                (|lamBar s - lam s| / fifScaleCoeff x s ^ 2) * K₂) →
            let I := Icc (x 0) (x (Fin.last M))
            ∀ t ∈ I,
              |signedCurvature I F t - signedCurvature I FBar t| ≤ C₁ * dlam + C₂ * dlam ^ 2 ∧
              |unsignedCurvature I F t - unsignedCurvature I FBar t| ≤
                C₁ * dlam + C₂ * dlam ^ 2 := by
  let I := Icc (x 0) (x (Fin.last M))
  have hlt : x 0 < x (Fin.last M) := hx (Fin.lt_def.mpr (NeZero.pos M))
  have hu : UniqueDiffOn ℝ I := uniqueDiffOn_Icc hlt
  have hF1_cont : ContinuousOn (derivWithin F I) I := by
    simpa only [iteratedDerivWithin_one] using
      hF_cd.continuousOn_iteratedDerivWithin (m := 1) (by norm_num) hu
  have hF2_cont : ContinuousOn (iteratedDerivWithin 2 F I) I :=
    hF_cd.continuousOn_iteratedDerivWithin (m := 2) le_rfl hu
  obtain ⟨u₂, _, hM₂_max⟩ :=
    isCompact_Icc.exists_isMaxOn ⟨x 0, left_mem_Icc.mpr hlt.le⟩ hF2_cont.norm
  let M₂ := max 1 |iteratedDerivWithin 2 F I u₂|
  have hM₂_pos : 0 < M₂ := lt_max_of_lt_left zero_lt_one
  let amin := Finset.univ.inf' Finset.univ_nonempty fun s : Fin M ↦ fifScaleCoeff x s
  have hamin_pos : 0 < amin := (Finset.lt_inf'_iff _).mpr fun s _ ↦ fifScaleCoeff_pos hx s
  obtain ⟨δ, hδ, θ₁, hθ₁, θ₂, hθ₂, hnbhd⟩ := exists_smoothScale_neighborhood hx hlam
  let L₁ := K₁ / (amin * (1 - θ₁))
  let L₂ := K₂ / (amin ^ 2 * (1 - θ₂))
  have hL₁_nn : 0 ≤ L₁ := div_nonneg hK₁ (mul_nonneg hamin_pos.le (sub_nonneg.mpr hθ₁.le))
  have hL₂_nn : 0 ≤ L₂ :=
    div_nonneg hK₂ (mul_nonneg (pow_nonneg hamin_pos.le 2) (sub_nonneg.mpr hθ₂.le))
  refine ⟨δ, hδ, L₂ + (3 / 2) * M₂ * L₁ + 1, by positivity, 1, zero_lt_one, fun lamBar hd ↦ ?_⟩
  let dlam := Finset.univ.sup' Finset.univ_nonempty fun s : Fin M ↦ |lamBar s - lam s|
  obtain ⟨hlamBar, hrb₁, hrb₂⟩ := hnbhd lamBar hd
  refine ⟨hlamBar, fun FBar hFBar_cd hstep1 hstep2 t ht ↦ ?_⟩
  have hdlam_nn : 0 ≤ dlam := (abs_nonneg _).trans
    (Finset.le_sup' (fun s : Fin M ↦ |lamBar s - lam s|) (Finset.mem_univ ⟨0, NeZero.pos M⟩))
  have hd1 : |derivWithin FBar I t - derivWithin F I t| ≤ L₁ * dlam :=
    (uniform_contraction_theta_bound hx hθ₁ hrb₁
      (by simpa only [iteratedDerivWithin_one] using
        hFBar_cd.continuousOn_iteratedDerivWithin (m := 1) (by norm_num) hu) hF1_cont
      (fun s u hu_mem ↦ (hstep1 s u hu_mem).trans (mul_le_mul_of_nonneg_right
        (div_le_div₀ hdlam_nn (Finset.le_sup' (fun r : Fin M ↦ |lamBar r - lam r|)
          (Finset.mem_univ s)) hamin_pos (Finset.inf'_le _ (Finset.mem_univ s))) hK₁))
      t ht).trans_eq (by dsimp only [L₁]; field_simp [hamin_pos.ne', (sub_pos.mpr hθ₁).ne'])
  have hd2 : |iteratedDerivWithin 2 FBar I t - iteratedDerivWithin 2 F I t| ≤ L₂ * dlam :=
    (uniform_contraction_theta_bound hx hθ₂ hrb₂
      (hFBar_cd.continuousOn_iteratedDerivWithin (m := 2) le_rfl hu) hF2_cont
      (fun s u hu_mem ↦ (hstep2 s u hu_mem).trans (mul_le_mul_of_nonneg_right
        (div_le_div₀ hdlam_nn (Finset.le_sup' (fun r : Fin M ↦ |lamBar r - lam r|)
          (Finset.mem_univ s)) (pow_pos hamin_pos 2)
          (pow_le_pow_left₀ hamin_pos.le (Finset.inf'_le _ (Finset.mem_univ s)) 2)) hK₂))
      t ht).trans_eq (by dsimp only [L₂]; field_simp [hamin_pos.ne', (sub_pos.mpr hθ₂).ne'])
  have hterm : (3 / 2) * |iteratedDerivWithin 2 F I t| *
      |derivWithin FBar I t - derivWithin F I t| ≤ (3 / 2) * M₂ * (L₁ * dlam) :=
    mul_le_mul (mul_le_mul_of_nonneg_left ((hM₂_max ht).trans (le_max_right _ _)) (by norm_num))
      hd1 (abs_nonneg _) (by positivity)
  have hcurv : |signedCurvature I FBar t - signedCurvature I F t| ≤
      (L₂ + (3 / 2) * M₂ * L₁ + 1) * dlam + 1 * dlam ^ 2 := by
    have hbase := abs_signedCurvature_sub_le I FBar F t; nlinarith [sq_nonneg dlam]
  rw [abs_sub_comm] at hcurv
  exact ⟨hcurv, (abs_abs_sub_abs_le_abs_sub _ _).trans hcurv⟩

private lemma univariateFIF_eq_smooth {x : Fin (M + 1) → ℝ} (hx : StrictMono x)
    {y : Fin (M + 1) → ℝ} {V : Fin M → ℝ → ℝ}
    (hV : ∀ s : Fin M, ContDiffOn ℝ 2 (V s) (Icc (x 0) (x (Fin.last M))))
    {lam : Fin M → ℝ} (hlam : IsFIFSmoothScale 2 x lam)
    (hjoin : IsFIFSmoothJoined 2 x y lam V) :
    univariateFIF hx (isRBVerticallyContractive_of_isFIFSmoothScale hx hlam)
      (fun s ↦ (hV s).continuousOn) hjoin.1 =
      univariateFIF hx (isRBVerticallyContractive_fifDerivScale hx hlam (Nat.zero_le 2))
        (continuousOn_fifDerivVertical hx hV (Nat.zero_le 2))
        (isFIFEndpointJoined_fifDeriv hx hlam hjoin (Nat.zero_le 2)) := by
  congr 1
  · exact (fifDerivScale_zero x lam).symm
  · funext s; exact (fifDerivVertical_zero x V s).symm

omit [NeZero M] in
private lemma perturbation_step_bound {lamBar lam a dBar d W B M_bound : ℝ}
    (ha : 0 < a) (hM : |d - B| ≤ M_bound) :
    |((lamBar / a) * dBar + (W - (lamBar / a) * B)) -
      ((lam / a) * d + (W - (lam / a) * B)) - (lamBar / a) * (dBar - d)| ≤
      (|lamBar - lam| / a) * M_bound := by
  rw [show ((lamBar / a) * dBar + (W - (lamBar / a) * B)) -
      ((lam / a) * d + (W - (lam / a) * B)) - (lamBar / a) * (dBar - d) =
      ((lamBar - lam) / a) * (d - B) by ring, abs_mul, abs_div, abs_of_pos ha]
  exact mul_le_mul_of_nonneg_left hM (by positivity)

/-- **Section 4.1 (`Theorem [Curvature Stability]`, lines 236--277)**: uniform Lipschitz-plus-
quadratic curvature stability on $I = [x_0, x_M]$ for general $C^2$ FIFs. -/
theorem curvature_stability {x : Fin (M + 1) → ℝ} (hx : StrictMono x)
    (y : Fin (M + 1) → ℝ) {V : Fin M → ℝ → ℝ}
    (hV : ∀ s : Fin M, ContDiffOn ℝ 2 (V s) (Icc (x 0) (x (Fin.last M))))
    {lam : Fin M → ℝ} (hlam : IsFIFSmoothScale 2 x lam)
    (hjoin : IsFIFSmoothJoined 2 x y lam V) :
    ∃ δ > 0, ∃ C₁ > 0, ∃ C₂ > 0, ∀ lamBar : Fin M → ℝ,
      let dlam := Finset.univ.sup' Finset.univ_nonempty fun s : Fin M ↦ |lamBar s - lam s|
      dlam < δ →
        ∃ hlamBar : IsFIFSmoothScale 2 x lamBar,
          ∀ hjoinBar : IsFIFSmoothJoined 2 x y lamBar V,
            let I := Icc (x 0) (x (Fin.last M))
            let F := univariateFIF hx (isRBVerticallyContractive_of_isFIFSmoothScale hx hlam)
              (fun s ↦ (hV s).continuousOn) hjoin.1
            let FBar := univariateFIF hx
              (isRBVerticallyContractive_of_isFIFSmoothScale hx hlamBar)
              (fun s ↦ (hV s).continuousOn) hjoinBar.1
            ∀ t ∈ I,
              |signedCurvature I F t - signedCurvature I FBar t| ≤ C₁ * dlam + C₂ * dlam ^ 2 ∧
              |unsignedCurvature I F t - unsignedCurvature I FBar t| ≤
                C₁ * dlam + C₂ * dlam ^ 2 := by
  let I := Icc (x 0) (x (Fin.last M))
  let F := univariateFIF hx (isRBVerticallyContractive_of_isFIFSmoothScale hx hlam)
    (fun s ↦ (hV s).continuousOn) hjoin.1
  have hlt : x 0 < x (Fin.last M) := hx (Fin.lt_def.mpr (NeZero.pos M))
  have hne : I.Nonempty := ⟨x 0, left_mem_Icc.mpr hlt.le⟩
  have hu : UniqueDiffOn ℝ I := uniqueDiffOn_Icc hlt
  have hF_cd : ContDiffOn ℝ 2 F I := by
    dsimp only [F]
    rw [univariateFIF_eq_smooth hx hV hlam hjoin]
    exact contDiffOn_two_univariateFIF hx hlam hV hjoin
  have hF1_cont : ContinuousOn (derivWithin F I) I := by
    simpa only [iteratedDerivWithin_one] using
      hF_cd.continuousOn_iteratedDerivWithin (m := 1) (by norm_num) hu
  have hF2_cont : ContinuousOn (iteratedDerivWithin 2 F I) I :=
    hF_cd.continuousOn_iteratedDerivWithin (m := 2) le_rfl hu
  obtain ⟨u₁, _, hM₁_max⟩ := isCompact_Icc.exists_isMaxOn hne hF1_cont.norm
  obtain ⟨u₂, _, hM₂_max⟩ := isCompact_Icc.exists_isMaxOn hne hF2_cont.norm
  obtain ⟨δ, hδ, C₁, hC₁, C₂, hC₂, hcore⟩ := curvature_stability_core hx hlam hF_cd
    (abs_nonneg (derivWithin F I u₁)) (abs_nonneg (iteratedDerivWithin 2 F I u₂))
  refine ⟨δ, hδ, C₁, hC₁, C₂, hC₂, fun lamBar hd ↦ ?_⟩
  obtain ⟨hlamBar, hstep⟩ := hcore lamBar hd
  refine ⟨hlamBar, fun hjoinBar t ht ↦ ?_⟩
  let FBar := univariateFIF hx (isRBVerticallyContractive_of_isFIFSmoothScale hx hlamBar)
    (fun s ↦ (hV s).continuousOn) hjoinBar.1
  have hFBar_cd : ContDiffOn ℝ 2 FBar I := by
    dsimp only [FBar]
    rw [univariateFIF_eq_smooth hx hV hlamBar hjoinBar]
    exact contDiffOn_two_univariateFIF hx hlamBar hV hjoinBar
  have h1_F := iteratedDerivWithin_univariateFIF_eq hx hlam hV hjoin (m := 1) (by omega)
  have h1_FBar := iteratedDerivWithin_univariateFIF_eq hx hlamBar hV hjoinBar (m := 1) (by omega)
  have h2_F := iteratedDerivWithin_two_univariateFIF_eq hx hlam hV hjoin
  have h2_FBar := iteratedDerivWithin_two_univariateFIF_eq hx hlamBar hV hjoinBar
  have hsub_mem : ∀ (s : Fin M) {u : ℝ}, u ∈ I → fifSubMap x s u ∈ I := fun s {u} hu_mem ↦ by
    have hmem : fifSubMap x s u ∈ Icc (x s.castSucc) (x s.succ) :=
      image_fifSubMap_Icc hx s ▸ mem_image_of_mem _ hu_mem
    exact ⟨(hx.monotone (Fin.zero_le _)).trans hmem.1, hmem.2.trans (hx.monotone (Fin.le_last _))⟩
  refine hstep FBar hFBar_cd (fun s u hu_mem ↦ ?_) (fun s u hu_mem ↦ ?_) t ht
  · have h1u := h1_F hu_mem; have h1L := h1_F (hsub_mem s hu_mem)
    have h2u := h1_FBar hu_mem; have h2L := h1_FBar (hsub_mem s hu_mem)
    rw [← univariateFIF_eq_smooth hx hV hlam hjoin, iteratedDerivWithin_one] at h1u h1L
    rw [← univariateFIF_eq_smooth hx hV hlamBar hjoinBar, iteratedDerivWithin_one] at h2u h2L
    change |derivWithin FBar I (fifSubMap x s u) - derivWithin F I (fifSubMap x s u) -
        fifDerivScale x lamBar 1 s * (derivWithin FBar I u - derivWithin F I u)| ≤ _
    rw [h1L, h2L, univariateFIF_fifSubMap_eq hx _ _ _ s hu_mem,
      univariateFIF_fifSubMap_eq hx _ _ _ s hu_mem, ← h1u, ← h2u]
    simp only [fifDerivScale_apply, fifDerivVertical_apply, pow_one]
    have hM1 : |derivWithin F I u| ≤ |derivWithin F I u₁| := hM₁_max hu_mem
    simpa only [F, FBar, sub_zero, mul_zero] using
      perturbation_step_bound (B := 0) (fifScaleCoeff_pos hx s)
        (by simpa only [sub_zero] using hM1)
  · have h1u := h2_F hu_mem; have h1L := h2_F (hsub_mem s hu_mem)
    have h2u := h2_FBar hu_mem; have h2L := h2_FBar (hsub_mem s hu_mem)
    rw [← univariateFIF_eq_smooth hx hV hlam hjoin] at h1u h1L
    rw [← univariateFIF_eq_smooth hx hV hlamBar hjoinBar] at h2u h2L
    change |iteratedDerivWithin 2 FBar I (fifSubMap x s u) -
        iteratedDerivWithin 2 F I (fifSubMap x s u) -
        fifDerivScale x lamBar 2 s *
          (iteratedDerivWithin 2 FBar I u - iteratedDerivWithin 2 F I u)| ≤ _
    rw [h1L, h2L, univariateFIF_fifSubMap_eq hx _ _ _ s hu_mem,
      univariateFIF_fifSubMap_eq hx _ _ _ s hu_mem, ← h1u, ← h2u]
    simp only [fifDerivScale_apply, fifDerivVertical_apply]
    have hM2 : |iteratedDerivWithin 2 F I u| ≤ |iteratedDerivWithin 2 F I u₂| := hM₂_max hu_mem
    simpa only [F, FBar, sub_zero, mul_zero] using
      perturbation_step_bound (B := 0) (pow_pos (fifScaleCoeff_pos hx s) 2)
        (by simpa only [sub_zero] using hM2)

/-- **Uniform Curvature Stability for `cpCubicFIF`**: uniform Lipschitz-plus-quadratic curvature
stability on $[x_0, x_M]$ for `cpCubicFIF hx y df₀ dfN`. -/
theorem cpCubicFIF_curvature_stability {x : Fin (M + 1) → ℝ} (hx : StrictMono x)
    (y : Fin (M + 1) → ℝ) (df₀ dfN : ℝ) {lam : Fin M → ℝ}
    (hlam : IsFIFSmoothScale 2 x lam) :
    ∃ δ > 0, ∃ C₁ > 0, ∃ C₂ > 0, ∀ lamBar : Fin M → ℝ,
      let dlam := Finset.univ.sup' Finset.univ_nonempty fun s : Fin M ↦ |lamBar s - lam s|
      dlam < δ →
        ∃ hlamBar : IsFIFSmoothScale 2 x lamBar,
          let I := Icc (x 0) (x (Fin.last M))
          let F := cpCubicFIF hx y df₀ dfN (isRBVerticallyContractive_of_isFIFSmoothScale hx hlam)
          let FBar := cpCubicFIF hx y df₀ dfN
            (isRBVerticallyContractive_of_isFIFSmoothScale hx hlamBar)
          ∀ t ∈ I,
            |signedCurvature I F t - signedCurvature I FBar t| ≤ C₁ * dlam + C₂ * dlam ^ 2 ∧
            |unsignedCurvature I F t - unsignedCurvature I FBar t| ≤
              C₁ * dlam + C₂ * dlam ^ 2 := by
  let I := Icc (x 0) (x (Fin.last M))
  let F := cpCubicFIF hx y df₀ dfN (isRBVerticallyContractive_of_isFIFSmoothScale hx hlam)
  let B := fun u ↦ (cpBasePoly x y df₀ dfN).eval u
  have hlt : x 0 < x (Fin.last M) := hx (Fin.lt_def.mpr (NeZero.pos M))
  have hne : I.Nonempty := ⟨x 0, left_mem_Icc.mpr hlt.le⟩
  have hu : UniqueDiffOn ℝ I := uniqueDiffOn_Icc hlt
  have hB_cd : ContDiffOn ℝ 2 B I :=
    ((cpBasePoly x y df₀ dfN).contDiff_aeval (R := ℝ) (𝕜 := ℝ) (n := 2)).contDiffOn
  obtain ⟨u₁, _, hM₁_max⟩ := isCompact_Icc.exists_isMaxOn hne
    ((continuousOn_derivWithin_cpCubicFIF hx y df₀ dfN hlam).sub (by
      simpa only [iteratedDerivWithin_one] using
        hB_cd.continuousOn_iteratedDerivWithin (m := 1) (by norm_num) hu)).norm
  obtain ⟨u₂, _, hM₂_max⟩ := isCompact_Icc.exists_isMaxOn hne
    ((continuousOn_iteratedDerivWithin_two_cpCubicFIF hx y df₀ dfN hlam).sub
      (hB_cd.continuousOn_iteratedDerivWithin (m := 2) le_rfl hu)).norm
  obtain ⟨δ, hδ, C₁, hC₁, C₂, hC₂, hcore⟩ := curvature_stability_core hx hlam
    (contDiffOn_two_cpCubicFIF hx y df₀ dfN hlam)
    (abs_nonneg (derivWithin F I u₁ - derivWithin B I u₁))
    (abs_nonneg (iteratedDerivWithin 2 F I u₂ - iteratedDerivWithin 2 B I u₂))
  refine ⟨δ, hδ, C₁, hC₁, C₂, hC₂, fun lamBar hd ↦ ?_⟩
  obtain ⟨hlamBar, hstep⟩ := hcore lamBar hd
  refine ⟨hlamBar, fun t ht ↦ ?_⟩
  let FBar := cpCubicFIF hx y df₀ dfN (isRBVerticallyContractive_of_isFIFSmoothScale hx hlamBar)
  refine hstep FBar (contDiffOn_two_cpCubicFIF hx y df₀ dfN hlamBar)
    (fun s u hu_mem ↦ ?_) (fun s u hu_mem ↦ ?_) t ht
  · rw [derivWithin_cpCubicFIF_fifSubMap_eq hx y df₀ dfN hlamBar s hu_mem,
      derivWithin_cpCubicFIF_fifSubMap_eq hx y df₀ dfN hlam s hu_mem, fifDerivScale_apply, pow_one]
    exact perturbation_step_bound (fifScaleCoeff_pos hx s) (hM₁_max hu_mem)
  · rw [iteratedDerivWithin_two_cpCubicFIF_fifSubMap_eq hx y df₀ dfN hlamBar s hu_mem,
      iteratedDerivWithin_two_cpCubicFIF_fifSubMap_eq hx y df₀ dfN hlam s hu_mem,
      fifDerivScale_apply]
    exact perturbation_step_bound (pow_pos (fifScaleCoeff_pos hx s) 2) (hM₂_max hu_mem)

omit [NeZero M] in
private lemma derivs_Icc04 (f : ℝ → ℝ) {f' f'' : ℝ → ℝ}
    (hf : ∀ u : ℝ, HasDerivAt f (f' u) u) (hf' : ∀ u : ℝ, HasDerivAt f' (f'' u) u)
    (hf'' : Continuous f'') :
    ContDiffOn ℝ 2 f (Icc (0 : ℝ) 4) ∧
      (∀ t ∈ Icc (0 : ℝ) 4, derivWithin f (Icc (0 : ℝ) 4) t = f' t) ∧
      (∀ t ∈ Icc (0 : ℝ) 4, iteratedDerivWithin 2 f (Icc (0 : ℝ) 4) t = f'' t) := by
  have hf'cd : ContDiff ℝ ((0 : ℕ∞) + 1) f' := contDiff_succ_iff_deriv.mpr
    ⟨fun u ↦ (hf' u).differentiableAt, by simp,
      by rw [show deriv f' = f'' from funext fun u ↦ (hf' u).deriv]; exact contDiff_zero.mpr hf''⟩
  have hcd : ContDiff ℝ 2 f := show ContDiff ℝ ((1 : ℕ∞) + 1) f from contDiff_succ_iff_deriv.mpr
    ⟨fun u ↦ (hf u).differentiableAt, by simp,
      by rw [show deriv f = f' from funext fun u ↦ (hf u).deriv]; exact hf'cd⟩
  have hu : UniqueDiffOn ℝ (Icc (0 : ℝ) 4) := uniqueDiffOn_Icc (by norm_num)
  refine ⟨hcd.contDiffOn, fun t ht ↦ (hf t).hasDerivWithinAt.derivWithin (hu t ht), fun t ht ↦ ?_⟩
  rw [iteratedDerivWithin_eq_iteratedDeriv hu hcd.contDiffAt ht, iteratedDeriv_succ,
    iteratedDeriv_one, show deriv f = f' from funext fun z ↦ (hf z).deriv, (hf' t).deriv]

/-- **Unconditional Non-Vacuity Witness for `curvature_stability`**: explicit $M = 4$ cubic
witness on $x_k = k$, $y = (0, 1, 4, 1, 0)$ with $C^2$ join-up for all $|\bar{\lambda}_s| < 1/16$
and non-zero signed curvature at $\lambda_s = 1/32$. -/
theorem curvature_stability_nonvacuity :
    let x : Fin 5 → ℝ := fun k ↦ (k : ℝ)
    let y : Fin 5 → ℝ := ![0, 1, 4, 1, 0]
    let P₀ : ℝ → ℝ := fun t ↦ t ^ 3 / 64
    let P₁ : ℝ → ℝ := fun t ↦ 1 + 3 / 4 * t + 3 / 16 * t ^ 2 - 3 / 64 * t ^ 3
    let P₂ : ℝ → ℝ := fun t ↦ P₁ (4 - t)
    let P₃ : ℝ → ℝ := fun t ↦ P₀ (4 - t)
    let P : Fin 4 → ℝ → ℝ := ![P₀, P₁, P₂, P₃]
    let lam : Fin 4 → ℝ := fun _ ↦ (1 / 32 : ℝ)
    ∃ (hx : StrictMono x) (hP : ∀ s : Fin 4, ContDiffOn ℝ 2 (P s) (Icc (x 0) (x (Fin.last 4))))
      (hlam : IsFIFSmoothScale 2 x lam) (hjoin : IsFIFSmoothJoined 2 x y lam P),
      (∀ lamBar : Fin 4 → ℝ, (∀ s : Fin 4, |lamBar s| < 1 / 16) →
        IsFIFSmoothScale 2 x lamBar ∧ IsFIFSmoothJoined 2 x y lamBar P) ∧
      signedCurvature (Icc (x 0) (x (Fin.last 4)))
        (univariateFIF hx (isRBVerticallyContractive_of_isFIFSmoothScale hx hlam)
          (fun s ↦ (hP s).continuousOn) hjoin.1) 1 ≠ 0 := by
  intro x y P₀ P₁ P₂ P₃ P lam
  have hx : StrictMono x := fun _ _ hij ↦ Nat.cast_lt.mpr hij
  have hx0 : x 0 = 0 := by norm_num [x]
  have hx4 : x (Fin.last 4) = 4 := by norm_num [x, Fin.last]
  have ha_eq : ∀ s : Fin 4, fifScaleCoeff x s = 1 / 4 := fun s ↦ by
    fin_cases s <;> norm_num [fifScaleCoeff_apply, x, Fin.last]
  let P₀' : ℝ → ℝ := fun t ↦ 3 * t ^ 2 / 64; let P₀'' : ℝ → ℝ := fun t ↦ 6 * t / 64
  let P₁' : ℝ → ℝ := fun t ↦ 3 / 4 + 3 / 8 * t - 9 / 64 * t ^ 2
  let P₁'' : ℝ → ℝ := fun t ↦ 3 / 8 - 9 / 32 * t
  let P₂' : ℝ → ℝ := fun t ↦ -P₁' (4 - t); let P₂'' : ℝ → ℝ := fun t ↦ P₁'' (4 - t)
  let P₃' : ℝ → ℝ := fun t ↦ -P₀' (4 - t); let P₃'' : ℝ → ℝ := fun t ↦ P₀'' (4 - t)
  have hsub4 : ∀ u : ℝ, HasDerivAt (fun z : ℝ ↦ 4 - z) (-1) u := fun u ↦ by
    simpa using (hasDerivAt_id u).const_sub 4
  have hP₀_d : ∀ u : ℝ, HasDerivAt P₀ (P₀' u) u := fun u ↦ by
    simpa [P₀, P₀'] using (hasDerivAt_pow 3 u).div_const (64 : ℝ)
  have hP₀'_d : ∀ u : ℝ, HasDerivAt P₀' (P₀'' u) u := fun u ↦ by
    have h := ((hasDerivAt_pow 2 u).const_mul (3 : ℝ)).div_const (64 : ℝ)
    convert h using 1; dsimp only [P₀'']; ring
  have hP₁_d : ∀ u : ℝ, HasDerivAt P₁ (P₁' u) u := fun u ↦ by
    have h := ((((hasDerivAt_id' u).const_mul (3 / 4 : ℝ)).const_add 1).add
      ((hasDerivAt_pow 2 u).const_mul (3 / 16 : ℝ))).sub
      ((hasDerivAt_pow 3 u).const_mul (3 / 64 : ℝ))
    convert h using 1; dsimp only [P₁']; ring
  have hP₁'_d : ∀ u : ℝ, HasDerivAt P₁' (P₁'' u) u := fun u ↦ by
    have h := (((hasDerivAt_id' u).const_mul (3 / 8 : ℝ)).const_add (3 / 4 : ℝ)).sub
      ((hasDerivAt_pow 2 u).const_mul (9 / 64 : ℝ))
    convert h using 1; dsimp only [P₁'']; ring
  obtain ⟨hP₀_cd, hP₀_1, hP₀_2⟩ := derivs_Icc04 P₀ hP₀_d hP₀'_d (by fun_prop)
  obtain ⟨hP₁_cd, hP₁_1, hP₁_2⟩ := derivs_Icc04 P₁ hP₁_d hP₁'_d (by fun_prop)
  have hP₂_d : ∀ u : ℝ, HasDerivAt P₂ (P₂' u) u := fun u ↦ by
    simpa [P₂, P₂', Function.comp_def] using (hP₁_d (4 - u)).comp u (hsub4 u)
  have hP₂'_d : ∀ u : ℝ, HasDerivAt P₂' (P₂'' u) u := fun u ↦ by
    have h : HasDerivAt (fun x ↦ -P₁' (4 - x)) (-(P₁'' (4 - u) * -1)) u :=
      ((hP₁'_d (4 - u)).comp u (hsub4 u)).neg
    simpa [P₂', P₂''] using h
  have hP₃_d : ∀ u : ℝ, HasDerivAt P₃ (P₃' u) u := fun u ↦ by
    simpa [P₃, P₃', Function.comp_def] using (hP₀_d (4 - u)).comp u (hsub4 u)
  have hP₃'_d : ∀ u : ℝ, HasDerivAt P₃' (P₃'' u) u := fun u ↦ by
    have h : HasDerivAt (fun x ↦ -P₀' (4 - x)) (-(P₀'' (4 - u) * -1)) u :=
      ((hP₀'_d (4 - u)).comp u (hsub4 u)).neg
    simpa [P₃', P₃''] using h
  obtain ⟨hP₂_cd, hP₂_1, hP₂_2⟩ := derivs_Icc04 P₂ hP₂_d hP₂'_d (by fun_prop)
  obtain ⟨hP₃_cd, hP₃_1, hP₃_2⟩ := derivs_Icc04 P₃ hP₃_d hP₃'_d (by fun_prop)
  have hP : ∀ s : Fin 4, ContDiffOn ℝ 2 (P s) (Icc (x 0) (x (Fin.last 4))) := fun s ↦ by
    rw [hx0, hx4]; fin_cases s <;> assumption
  have hall : ∀ μ : Fin 4 → ℝ, (∀ s : Fin 4, |μ s| < 1 / 16) →
      IsFIFSmoothScale 2 x μ ∧ IsFIFSmoothJoined 2 x y μ P := by
    intro μ hμ
    refine ⟨fun s ↦ by rw [ha_eq s]; norm_num; exact hμ s,
      ⟨⟨fun s ↦ by fin_cases s <;> norm_num [P, P₀, P₁, P₂, P₃, x, y],
        fun s ↦ by fin_cases s <;> norm_num [P, P₀, P₁, P₂, P₃, x, y, Fin.last]⟩,
      fun m hm1 hm2 r ↦ ?_⟩⟩
    have h0_mem : (0 : ℝ) ∈ Icc 0 4 := by norm_num
    have h4_mem : (4 : ℝ) ∈ Icc 0 4 := by norm_num
    rcases (by omega : m = 1 ∨ m = 2) with rfl | rfl
    · have hL1 : fifDerivNodeLeft x μ P 1 = 0 := by
        simp only [fifDerivNodeLeft_def, iteratedDerivWithin_one, pow_one, hx0, hx4]
        rw [show P ⟨0, _⟩ = P₀ from rfl, hP₀_1 0 h0_mem]; norm_num [P₀', ha_eq 0]
      have hR1 : fifDerivNodeRight x μ P 1 = 0 := by
        simp only [fifDerivNodeRight_def, iteratedDerivWithin_one, pow_one, hx0, hx4]
        rw [show P ⟨4 - 1, _⟩ = P₃ from rfl, hP₃_1 4 h4_mem]; norm_num [P₃', P₀', ha_eq 3]
      simp only [fifDerivScale_apply, fifDerivVertical_apply, hR1, hL1, mul_zero, zero_add,
        pow_one, iteratedDerivWithin_one, hx0, hx4]
      fin_cases r
      · change derivWithin P₀ (Icc 0 4) 4 / fifScaleCoeff x 0 =
          derivWithin P₁ (Icc 0 4) 0 / fifScaleCoeff x 1
        rw [hP₀_1 4 h4_mem, hP₁_1 0 h0_mem, ha_eq 0, ha_eq 1]; norm_num [P₀', P₁']
      · change derivWithin P₁ (Icc 0 4) 4 / fifScaleCoeff x 1 =
          derivWithin P₂ (Icc 0 4) 0 / fifScaleCoeff x 2
        rw [hP₁_1 4 h4_mem, hP₂_1 0 h0_mem, ha_eq 1, ha_eq 2]; norm_num [P₁', P₂']
      · change derivWithin P₂ (Icc 0 4) 4 / fifScaleCoeff x 2 =
          derivWithin P₃ (Icc 0 4) 0 / fifScaleCoeff x 3
        rw [hP₂_1 4 h4_mem, hP₃_1 0 h0_mem, ha_eq 2, ha_eq 3]; norm_num [P₂', P₃', P₁', P₀']
    · have hL2 : fifDerivNodeLeft x μ P 2 = 0 := by
        simp only [fifDerivNodeLeft_def, hx0, hx4]
        rw [show P ⟨0, _⟩ = P₀ from rfl, hP₀_2 0 h0_mem]; norm_num [P₀'', ha_eq 0]
      have hR2 : fifDerivNodeRight x μ P 2 = 0 := by
        simp only [fifDerivNodeRight_def, hx0, hx4]
        rw [show P ⟨4 - 1, _⟩ = P₃ from rfl, hP₃_2 4 h4_mem]; norm_num [P₃'', P₀'', ha_eq 3]
      simp only [fifDerivScale_apply, fifDerivVertical_apply, hR2, hL2, mul_zero, zero_add,
        hx0, hx4]
      fin_cases r
      · change iteratedDerivWithin 2 P₀ (Icc 0 4) 4 / fifScaleCoeff x 0 ^ 2 =
          iteratedDerivWithin 2 P₁ (Icc 0 4) 0 / fifScaleCoeff x 1 ^ 2
        rw [hP₀_2 4 h4_mem, hP₁_2 0 h0_mem, ha_eq 0, ha_eq 1]; norm_num [P₀'', P₁'']
      · change iteratedDerivWithin 2 P₁ (Icc 0 4) 4 / fifScaleCoeff x 1 ^ 2 =
          iteratedDerivWithin 2 P₂ (Icc 0 4) 0 / fifScaleCoeff x 2 ^ 2
        rw [hP₁_2 4 h4_mem, hP₂_2 0 h0_mem, ha_eq 1, ha_eq 2]; norm_num [P₁'', P₂'']
      · change iteratedDerivWithin 2 P₂ (Icc 0 4) 4 / fifScaleCoeff x 2 ^ 2 =
          iteratedDerivWithin 2 P₃ (Icc 0 4) 0 / fifScaleCoeff x 3 ^ 2
        rw [hP₂_2 4 h4_mem, hP₃_2 0 h0_mem, ha_eq 2, ha_eq 3]; norm_num [P₂'', P₃'', P₁'', P₀'']
  obtain ⟨hlam, hjoin⟩ := hall lam fun _ ↦ by norm_num [lam]
  refine ⟨hx, hP, hlam, hjoin, hall, ?_⟩
  have h1_mem : (1 : ℝ) ∈ Icc (x 0) (x (Fin.last 4)) := by rw [hx0, hx4]; norm_num
  have h4_mem : (4 : ℝ) ∈ Icc (x 0) (x (Fin.last 4)) := by rw [hx0, hx4]; norm_num
  have hsub04 : fifSubMap x 0 4 = 1 := by
    norm_num [fifSubMap_apply, fifShiftCoeff_apply, fifScaleCoeff_apply, x, Fin.last]
  have hsub34 : fifSubMap x 3 4 = 4 := by
    norm_num [fifSubMap_apply, fifShiftCoeff_apply, fifScaleCoeff_apply, x, Fin.last]
  have h2_eq := iteratedDerivWithin_two_univariateFIF_eq hx hlam hP hjoin h1_mem
  have h0_eq := univariateFIF_fifSubMap_eq hx
    (isRBVerticallyContractive_fifDerivScale hx hlam (le_refl 2))
    (continuousOn_fifDerivVertical hx hP (le_refl 2))
    (isFIFEndpointJoined_fifDeriv hx hlam hjoin (le_refl 2)) 0 h4_mem
  have h3_eq := univariateFIF_fifSubMap_eq hx
    (isRBVerticallyContractive_fifDerivScale hx hlam (le_refl 2))
    (continuousOn_fifDerivVertical hx hP (le_refl 2))
    (isFIFEndpointJoined_fifDeriv hx hlam hjoin (le_refl 2)) 3 h4_mem
  rw [hsub34, fifDerivScale_apply, fifDerivVertical_apply, hx0, hx4, ha_eq 3,
    show P 3 = P₃ from rfl, hP₃_2 4 (by norm_num)] at h3_eq
  have hd2_F4 :
      univariateFIF hx (isRBVerticallyContractive_fifDerivScale hx hlam (le_refl 2))
        (continuousOn_fifDerivVertical hx hP (le_refl 2))
        (isFIFEndpointJoined_fifDeriv hx hlam hjoin (le_refl 2)) 4 = 0 := by
    norm_num [lam, P₃'', P₀''] at h3_eq; linarith
  rw [hsub04, hd2_F4, fifDerivScale_apply, fifDerivVertical_apply, hx0, hx4, ha_eq 0,
    show P 0 = P₀ from rfl, hP₀_2 4 (by norm_num)] at h0_eq
  norm_num [lam, P₀''] at h0_eq
  rw [← univariateFIF_eq_smooth hx hP hlam hjoin] at h2_eq
  rw [signedCurvature_def, h2_eq.trans h0_eq]
  exact div_ne_zero (by norm_num) (Real.rpow_pos_of_pos (by positivity) _).ne'

end CurvatureStability

section NumericalBenchmarks

variable {M : ℕ} [NeZero M]

/-- **Section 3.3 / 5 Interval Integrability of Curvature Deviation Penalty**:
for `IsFIFSmoothScale 2 x lam`, $t \mapsto (\kappa_{F_\lambda}(t) - \kappa_S(t))^2$ is interval
integrable on $[x_0, x_M]$. -/
theorem intervalIntegrable_curvaturePenalty_cpCubicFIF {x : Fin (M + 1) → ℝ} (hx : StrictMono x)
    (y : Fin (M + 1) → ℝ) (df₀ dfN : ℝ) {lam : Fin M → ℝ}
    (hlam : IsFIFSmoothScale 2 x lam) :
    let I := Icc (x 0) (x (Fin.last M))
    let F := cpCubicFIF hx y df₀ dfN (isRBVerticallyContractive_of_isFIFSmoothScale hx hlam)
    let S := clampedCubicSpline x y df₀ dfN
    IntervalIntegrable (fun t ↦ (signedCurvature I F t - signedCurvature I S t) ^ 2)
      MeasureTheory.volume (x 0) (x (Fin.last M)) := by
  intro I F S
  have hlt : x 0 < x (Fin.last M) := hx (Fin.lt_def.mpr (NeZero.pos M))
  have hS_cd : ContDiffOn ℝ 2 S I :=
    (contDiff_two_clampedCubicSpline (Nat.succ_le_of_lt (NeZero.pos M)) hx y df₀ dfN).contDiffOn
  have hsq : ContinuousOn (fun t ↦ (signedCurvature I F t - signedCurvature I S t) ^ 2)
      (uIcc (x 0) (x (Fin.last M))) := by
    rw [uIcc_of_le hlt.le]
    exact ((continuousOn_signedCurvature_cpCubicFIF hx y df₀ dfN hlam).sub
      (continuousOn_signedCurvature_of_contDiffOn_two hlt hS_cd)).pow 2
  exact hsq.intervalIntegrable

/-- **Non-Collapse Witness for `cpCubicFIF`**: on $M = 2$, $x_k = k$, $y = (0, 1, 0)$,
$df_0 = df_2 = 0$, $\lambda_s = 1/8$, `cpCubicFIF` is $C^2([0, 2])$, interpolates $y$, and satisfies
$F_\lambda(1/2) \ne S(1/2)$. -/
theorem cpCubicFIF_nonvacuity :
    let x : Fin 3 → ℝ := fun k ↦ (k : ℝ)
    let y : Fin 3 → ℝ := ![0, 1, 0]
    let lam : Fin 2 → ℝ := fun _ ↦ (1 / 8 : ℝ)
    ∃ (hx : StrictMono x) (hlam : IsFIFSmoothScale 2 x lam),
      let F := cpCubicFIF hx y 0 0 (isRBVerticallyContractive_of_isFIFSmoothScale hx hlam)
      ContDiffOn ℝ 2 F (Icc (x 0) (x (Fin.last 2))) ∧
      (∀ k : Fin 3, F (x k) = y k) ∧
      F (1 / 2) ≠ clampedCubicSpline x y 0 0 (1 / 2) := by
  intro x y lam
  have hx : StrictMono x := fun _ _ hij ↦ Nat.cast_lt.mpr hij
  have hx0 : x 0 = 0 := by norm_num [x]
  have hx1 : x ⟨1, by omega⟩ = 1 := by norm_num [x]
  have hx2 : x (Fin.last 2) = 2 := by norm_num [x, Fin.last]
  have hlam : IsFIFSmoothScale 2 x lam := fun s ↦ by
    fin_cases s <;> norm_num [lam, fifScaleCoeff_apply, x, Fin.last]
  refine ⟨hx, hlam, contDiffOn_two_cpCubicFIF hx y 0 0 hlam,
    fun k ↦ cpCubicFIF_node hx y 0 0 _ k, ?_⟩
  let S := clampedCubicSpline x y 0 0
  let I := Icc (x 0) (x (Fin.last 2))
  have hslopes : splineSlopes x y 0 0 = 0 := by
    refine (eq_splineSlopes_of_splineSlopeOperator_eq hx ?_).symm
    ext j; fin_cases j
    norm_num [splineSlopeOperator_apply, splineSlopeRHS_apply, splineSlopeMu_def,
      splineSlopeLambda_def, extendSlopes_def, x, y, Fin.last]
  have hext : extendSlopes 0 0 (splineSlopes x y 0 0) = 0 := by
    ext k; fin_cases k <;> simp [extendSlopes_def, hslopes]
  let qL : ℝ[X] := Polynomial.C 3 * Polynomial.X ^ 2 - Polynomial.C 2 * Polynomial.X ^ 3
  let qR : ℝ[X] := Polynomial.C 1 - Polynomial.C 3 * (Polynomial.X - Polynomial.C 1) ^ 2 +
    Polynomial.C 2 * (Polynomial.X - Polynomial.C 1) ^ 3
  have hS_ev0 : S =ᶠ[𝓝 0] fun t ↦ qL.eval t :=
    Filter.eventually_of_mem (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1)) fun t (ht : t < 1) ↦ by
      dsimp only [S]
      rw [clampedCubicSpline_def,
        piecewiseCubicHermite_eq_panel_zero_of_le (by omega) hx y _ (le_of_lt (hx1 ▸ ht)),
        hext, hermiteCubicPanel_def, hermiteCubicPanelPoly_def]; norm_num [x, y, qL]; ring
  have hS_ev2 : S =ᶠ[𝓝 2] fun t ↦ qR.eval t :=
    Filter.eventually_of_mem (Ioi_mem_nhds (by norm_num : (1 : ℝ) < 2)) fun t (ht : 1 < t) ↦ by
      dsimp only [S]
      rw [clampedCubicSpline_def,
        piecewiseCubicHermite_eq_panel_last_of_ge (by omega) hx y _ (le_of_lt (hx1 ▸ ht)),
        hext, hermiteCubicPanel_def, hermiteCubicPanelPoly_def]; norm_num [x, y, Fin.last, qR]; ring
  have hu : UniqueDiffOn ℝ (Icc (0 : ℝ) 2) := uniqueDiffOn_Icc (by norm_num)
  have hS_cd : ContDiff ℝ 2 S := contDiff_two_clampedCubicSpline (by omega) hx y 0 0
  have hI02 : I = Icc (0 : ℝ) 2 := by rw [← hx0, ← hx2]
  have hS1_0 : derivWithin S I (x 0) = 0 := by
    rw [hx0, hI02]
    exact (((qL.hasDerivAt 0).congr_of_eventuallyEq hS_ev0).hasDerivWithinAt.derivWithin
      (hu 0 (by norm_num))).trans (by simp [qL])
  have hS1_2 : derivWithin S I (x (Fin.last 2)) = 0 := by
    rw [hx2, hI02]
    exact (((qR.hasDerivAt 2).congr_of_eventuallyEq hS_ev2).hasDerivWithinAt.derivWithin
      (hu 2 (by norm_num))).trans (by
        simp [qR, Polynomial.derivative_pow, Polynomial.derivative_sub]; norm_num)
  have hS2_0 : iteratedDerivWithin 2 S I (x 0) = 6 := by
    rw [hx0, hI02, iteratedDerivWithin_eq_iteratedDeriv hu hS_cd.contDiffAt (by norm_num),
      iteratedDeriv_succ, iteratedDeriv_one, (hS_ev0.deriv.trans
        (Filter.EventuallyEq.of_eq (funext fun u ↦ (qL.hasDerivAt u).deriv))).deriv_eq]
    exact (qL.derivative.hasDerivAt 0).deriv.trans (by simp [qL]; norm_num)
  have hS2_2 : iteratedDerivWithin 2 S I (x (Fin.last 2)) = 6 := by
    rw [hx2, hI02, iteratedDerivWithin_eq_iteratedDeriv hu hS_cd.contDiffAt (by norm_num),
      iteratedDeriv_succ, iteratedDeriv_one, (hS_ev2.deriv.trans
        (Filter.EventuallyEq.of_eq (funext fun u ↦ (qR.hasDerivAt u).deriv))).deriv_eq]
    exact (qR.derivative.hasDerivAt 2).deriv.trans (by
      simp [qR, Polynomial.derivative_pow, Polynomial.derivative_sub]; norm_num)
  have hB1 : (cpBasePoly x y 0 0).eval 1 = 3 / 4 := by
    rw [cpBasePoly_def]
    change (quinticHermitePoly (x 0) (x (Fin.last 2)) (y 0) (y (Fin.last 2))
      (derivWithin S I (x 0)) (derivWithin S I (x (Fin.last 2)))
      (iteratedDerivWithin 2 S I (x 0)) (iteratedDerivWithin 2 S I (x (Fin.last 2)))).eval 1 = 3 / 4
    rw [hS1_0, hS1_2, hS2_0, hS2_2, quinticHermitePoly_def]
    norm_num [x, y, Fin.last]
  have h1_mem : (1 : ℝ) ∈ I := by rw [hI02]; norm_num
  have heq := cpCubicFIF_fifSubMap_eq hx y 0 0
    (isRBVerticallyContractive_of_isFIFSmoothScale hx hlam) 0 h1_mem
  have hF1 : cpCubicFIF hx y 0 0 (isRBVerticallyContractive_of_isFIFSmoothScale hx hlam) 1 = 1 := by
    simpa [x, y] using cpCubicFIF_node hx y 0 0
      (isRBVerticallyContractive_of_isFIFSmoothScale hx hlam) 1
  rw [show fifSubMap x 0 1 = 1 / 2 by
      norm_num [fifSubMap_apply, fifShiftCoeff_apply, fifScaleCoeff_apply, x, Fin.last],
    hF1, hB1] at heq
  norm_num [lam] at heq; linarith

/-- **Section 5 Test Case 1 (Low-Curvature Collinear Data, lines 285--298 & Table 1)**:
on $x_k = k$, $y_k = 1 + k/2$ ($M = 4$), $df_0 = df_4 = 1/2$, $S(t) = 1 + t/2$ and $F_\lambda = S$
for every contractive $\lambda$ (including Table 1's $[0.01, 0.011, 0.012, 0.013]$) with zero
curvature deviation and $J(F_\lambda, S) = 0$. -/
theorem testCase1_lowCurvature_exact_zero_deviation :
    let x : Fin 5 → ℝ := fun k ↦ (k : ℝ)
    let y : Fin 5 → ℝ := fun k ↦ 1 + (k : ℝ) / 2
    let S := clampedCubicSpline x y (1 / 2) (1 / 2)
    let I := Icc (x 0) (x (Fin.last 4))
    ∃ hx : StrictMono x,
      (∀ t ∈ I, S t = 1 + t / 2 ∧ |derivWithin S I t| = 1 / 2 ∧
        iteratedDerivWithin 2 S I t = 0 ∧ signedCurvature I S t = 0) ∧
      IsRBVerticallyContractive (![0.01, 0.011, 0.012, 0.013] : Fin 4 → ℝ) ∧
      ∀ (lam : Fin 4 → ℝ) (hlam : IsRBVerticallyContractive lam),
        let F := cpCubicFIF hx y (1 / 2) (1 / 2) hlam
        EqOn F S I ∧
        (∀ t ∈ I,
          |signedCurvature I F t - signedCurvature I S t| = 0 ∧
          |unsignedCurvature I F t - unsignedCurvature I S t| = 0) ∧
        curvaturePenalty x F S = 0 := by
  intro x y S I
  have hx : StrictMono x := fun _ _ hij ↦ Nat.cast_lt.mpr hij
  have hu : UniqueDiffOn ℝ I := uniqueDiffOn_Icc (hx (Fin.lt_def.mpr (by decide)))
  let p : ℝ[X] := Polynomial.C 1 + Polynomial.C (1 / 2 : ℝ) * Polynomial.X
  have hp_eval : ∀ z : ℝ, p.eval z = 1 + z / 2 := fun z ↦ by simp [p]; ring
  have hd_aff : ∀ t : ℝ, HasDerivAt (fun z : ℝ ↦ 1 + z / 2) (1 / 2) t := fun t ↦ by
    simpa [div_eq_mul_inv] using ((hasDerivAt_id t).mul_const (1 / 2 : ℝ)).const_add 1
  have hS_fn : clampedCubicSplineFn x (fun z ↦ p.eval z) = S := by
    rw [clampedCubicSplineFn_def,
      show ((fun z ↦ p.eval z) ∘ x) = y from funext fun k ↦ by simp [hp_eval, x, y],
      show deriv (fun z ↦ p.eval z) (x 0) = 1 / 2 by
        rw [show (fun z ↦ p.eval z) = fun z ↦ 1 + z / 2 from funext hp_eval]
        exact (hd_aff (x 0)).deriv,
      show deriv (fun z ↦ p.eval z) (x (Fin.last 4)) = 1 / 2 by
        rw [show (fun z ↦ p.eval z) = fun z ↦ 1 + z / 2 from funext hp_eval]
        exact (hd_aff (x (Fin.last 4))).deriv]
  have hp_deg : p.natDegree ≤ 3 :=
    (Polynomial.natDegree_add_le _ _).trans
      (max_le (by simp) ((Polynomial.natDegree_C_mul_le _ _).trans (by simp)))
  have hS_eq : EqOn S (fun t ↦ 1 + t / 2) I := fun t ht ↦
    (hS_fn ▸ clampedCubicSplineFn_eqOn_of_natDegree_le_three (by omega) hx hp_deg ht).trans
      (hp_eval t)
  have h1eq : EqOn (derivWithin S I) (fun _ ↦ (1 / 2 : ℝ)) I := fun u hu_mem ↦
    (derivWithin_congr hS_eq (hS_eq hu_mem)).trans
      ((hd_aff u).hasDerivWithinAt.derivWithin (hu u hu_mem))
  have hS_props : ∀ t ∈ I, S t = 1 + t / 2 ∧ |derivWithin S I t| = 1 / 2 ∧
      iteratedDerivWithin 2 S I t = 0 ∧ signedCurvature I S t = 0 := by
    intro t ht
    have hd2 : iteratedDerivWithin 2 S I t = 0 := by
      rw [iteratedDerivWithin_succ', iteratedDerivWithin_one]
      exact (derivWithin_congr h1eq (h1eq ht)).trans
        ((hasDerivAt_const t (1 / 2 : ℝ)).hasDerivWithinAt.derivWithin (hu t ht))
    refine ⟨hS_eq ht, by rw [h1eq ht]; norm_num, hd2, by simp [signedCurvature_def, hd2]⟩
  have hB_eq : ∀ t : ℝ, (cpBasePoly x y (1 / 2) (1 / 2)).eval t = 1 + t / 2 := fun t ↦ by
    have h0_mem : x 0 ∈ I := left_mem_Icc.mpr (hx.monotone (Fin.zero_le _))
    have h4_mem : x (Fin.last 4) ∈ I := right_mem_Icc.mpr (hx.monotone (Fin.zero_le _))
    have h04 : x 0 ≠ x (Fin.last 4) :=
      (hx (show (0 : Fin 5) < Fin.last 4 by decide)).ne
    rw [cpBasePoly_def, show 1 + t / 2 = 1 + (1 / 2 : ℝ) * t by ring]
    convert eval_quinticHermitePoly_affine h04 1 (1 / 2) t
    · norm_num [x, y]
    · norm_num [x, y, Fin.last]
    · exact h1eq h0_mem
    · exact h1eq h4_mem
    · exact (hS_props (x 0) h0_mem).2.2.1
    · exact (hS_props (x (Fin.last 4)) h4_mem).2.2.1
  refine ⟨hx, hS_props, fun s ↦ by fin_cases s <;> norm_num, fun lam hlam ↦ ?_⟩
  dsimp only
  let F := cpCubicFIF hx y (1 / 2) (1 / 2) hlam
  have hFEq : EqOn F S I := fun t ht ↦ by
    have hbound := cpCubicFIF_uniform_bound hx y (1 / 2) (1 / 2) hlam (D₀ := 0)
      (fun u hu ↦ by
        change |S u - (cpBasePoly x y (1 / 2) (1 / 2)).eval u| ≤ 0
        rw [hS_eq hu, hB_eq u]; norm_num) t ht
    simp only [mul_zero, zero_div] at hbound
    exact sub_eq_zero.mp (abs_nonpos_iff.mp hbound)
  have hcurv_eq : ∀ t : ℝ, signedCurvature I F t = signedCurvature I S t := fun t ↦ by
    by_cases ht : t ∈ I
    · simp [signedCurvature_def, derivWithin_congr hFEq (hFEq ht),
        iteratedDerivWithin_congr hFEq ht]
    · have hcl : t ∉ closure I := by rwa [closure_Icc]
      simp [signedCurvature_def, derivWithin_zero_of_notMem_closure hcl,
        iteratedDerivWithin_succ']
  refine ⟨hFEq, fun t _ ↦ ?_, ?_⟩
  · change |signedCurvature I F t - signedCurvature I S t| = 0 ∧
      |unsignedCurvature I F t - unsignedCurvature I S t| = 0
    rw [unsignedCurvature_def, unsignedCurvature_def, hcurv_eq t]
    norm_num
  · rw [curvaturePenalty_def]
    change ∫ t in x 0..x (Fin.last 4), (signedCurvature I F t - signedCurvature I S t) ^ 2 = 0
    simp [hcurv_eq]

/-- **Section 5 Test Case 2 (High-Curvature Sharp-Bend Data, lines 300--312 & Table 1)**:
for $x_k = k$, $y = (0, 2, -1, 2, 0)$ ($M = 4$), instantiates $\lambda_s = 1/5 < 0.303$ and
Table 1's $\lambda = [0.01, 0.011, 0.012, 0.013]$. -/
theorem testCase2_highCurvature_nonvacuity :
    let x : Fin 5 → ℝ := fun k ↦ (k : ℝ)
    let y : Fin 5 → ℝ := ![0, 2, -1, 2, 0]
    let lam₁ : Fin 4 → ℝ := fun _ ↦ (1 / 5 : ℝ)
    let lam₂ : Fin 4 → ℝ := ![0.01, 0.011, 0.012, 0.013]
    ∃ (hx : StrictMono x) (hlam₁ : IsRBVerticallyContractive lam₁)
      (hlam₂ : IsFIFSmoothScale 2 x lam₂),
      (∀ s : Fin 4, lam₁ s < 0.303) ∧
      (let F₁ := cpCubicFIF hx y 0 0 hlam₁
       ContinuousOn F₁ (Icc (x 0) (x (Fin.last 4))) ∧
       (∀ k : Fin 5, F₁ (x k) = y k) ∧
       (∀ s : Fin 4, ∀ t ∈ Icc (x 0) (x (Fin.last 4)),
         F₁ (fifSubMap x s t) = lam₁ s * F₁ t + cpVerticalPerturb x y 0 0 lam₁ s t)) ∧
      (let F₂ := cpCubicFIF hx y 0 0 (isRBVerticallyContractive_of_isFIFSmoothScale hx hlam₂)
       ContDiffOn ℝ 2 F₂ (Icc (x 0) (x (Fin.last 4))) ∧
       (∀ k : Fin 5, F₂ (x k) = y k) ∧
       ContinuousOn (signedCurvature (Icc (x 0) (x (Fin.last 4))) F₂)
         (Icc (x 0) (x (Fin.last 4))) ∧
       IntervalIntegrable
         (fun t ↦ (signedCurvature (Icc (x 0) (x (Fin.last 4))) F₂ t -
           signedCurvature (Icc (x 0) (x (Fin.last 4))) (clampedCubicSpline x y 0 0) t) ^ 2)
         MeasureTheory.volume (x 0) (x (Fin.last 4))) := by
  intro x y lam₁ lam₂
  have hx : StrictMono x := fun _ _ hij ↦ Nat.cast_lt.mpr hij
  have hlam₁ : IsRBVerticallyContractive lam₁ := fun _ ↦ by norm_num [lam₁]
  have hlam₂ : IsFIFSmoothScale 2 x lam₂ := fun s ↦ by
    fin_cases s <;> norm_num [lam₂, fifScaleCoeff_apply, x, Fin.last]
  refine ⟨hx, hlam₁, hlam₂, fun _ ↦ by norm_num [lam₁],
    ⟨continuousOn_cpCubicFIF hx y 0 0 hlam₁, fun k ↦ cpCubicFIF_node hx y 0 0 hlam₁ k,
      fun s _ ht ↦ cpCubicFIF_fifSubMap_eq hx y 0 0 hlam₁ s ht⟩,
    ⟨contDiffOn_two_cpCubicFIF hx y 0 0 hlam₂, fun k ↦ cpCubicFIF_node hx y 0 0 _ k,
      continuousOn_signedCurvature_cpCubicFIF hx y 0 0 hlam₂,
      intervalIntegrable_curvaturePenalty_cpCubicFIF hx y 0 0 hlam₂⟩⟩

/-- **Section 5 Test Case 3 (Uniform-Grid Perturbed Sine Data, lines 314--326 & Table 1)**:
for $x_k = k \cdot h$ ($h > 0$), $y_k = \sin(x_k) + 1/10$, instantiates $\lambda_s = 1/100 < 0.149$
for all $N \ge 1$ and Table 1's $\lambda = [0.01, 0.011, 0.012, 0.013]$ for $N = 4$. -/
theorem testCase3_noisySine_nonvacuity :
    (∀ (N : ℕ) [NeZero N] {h : ℝ}, 0 < h →
      let x : Fin (N + 1) → ℝ := fun k ↦ (k : ℝ) * h
      let y : Fin (N + 1) → ℝ := fun k ↦ Real.sin (x k) + 1 / 10
      let df₀ := Real.cos (x 0)
      let dfN := Real.cos (x (Fin.last N))
      let lam₁ : Fin N → ℝ := fun _ ↦ (1 / 100 : ℝ)
      ∃ (hx : StrictMono x) (hlam₁ : IsRBVerticallyContractive lam₁),
        (∀ s : Fin N, lam₁ s < 0.149) ∧
        let F₁ := cpCubicFIF hx y df₀ dfN hlam₁
        ContinuousOn F₁ (Icc (x 0) (x (Fin.last N))) ∧
        (∀ k : Fin (N + 1), F₁ (x k) = y k) ∧
        (∀ s : Fin N, ∀ t ∈ Icc (x 0) (x (Fin.last N)),
          F₁ (fifSubMap x s t) = lam₁ s * F₁ t + cpVerticalPerturb x y df₀ dfN lam₁ s t)) ∧
    (∀ {h : ℝ}, 0 < h →
      let x4 : Fin 5 → ℝ := fun k ↦ (k : ℝ) * h
      let y4 : Fin 5 → ℝ := fun k ↦ Real.sin (x4 k) + 1 / 10
      let df₀ := Real.cos (x4 0)
      let df₄ := Real.cos (x4 (Fin.last 4))
      let lam₂ : Fin 4 → ℝ := ![0.01, 0.011, 0.012, 0.013]
      ∃ (hx4 : StrictMono x4) (hlam₂ : IsFIFSmoothScale 2 x4 lam₂),
        let F₂ := cpCubicFIF hx4 y4 df₀ df₄
          (isRBVerticallyContractive_of_isFIFSmoothScale hx4 hlam₂)
        ContDiffOn ℝ 2 F₂ (Icc (x4 0) (x4 (Fin.last 4))) ∧
        (∀ k : Fin 5, F₂ (x4 k) = y4 k) ∧
        ContinuousOn (signedCurvature (Icc (x4 0) (x4 (Fin.last 4))) F₂)
          (Icc (x4 0) (x4 (Fin.last 4))) ∧
        IntervalIntegrable
          (fun t ↦ (signedCurvature (Icc (x4 0) (x4 (Fin.last 4))) F₂ t -
            signedCurvature (Icc (x4 0) (x4 (Fin.last 4)))
              (clampedCubicSpline x4 y4 df₀ df₄) t) ^ 2)
          MeasureTheory.volume (x4 0) (x4 (Fin.last 4))) := by
  refine ⟨fun N _ {h} hh ↦ ?_, fun {h} hh ↦ ?_⟩
  · intro x y df₀ dfN lam₁
    have hx : StrictMono x := fun _ _ hij ↦ mul_lt_mul_of_pos_right (Nat.cast_lt.mpr hij) hh
    have hlam₁ : IsRBVerticallyContractive lam₁ := fun _ ↦ by norm_num [lam₁]
    refine ⟨hx, hlam₁, fun _ ↦ by norm_num [lam₁],
      continuousOn_cpCubicFIF hx y df₀ dfN hlam₁, fun k ↦ cpCubicFIF_node hx y df₀ dfN hlam₁ k,
      fun s _ ht ↦ cpCubicFIF_fifSubMap_eq hx y df₀ dfN hlam₁ s ht⟩
  · intro x4 y4 df₀ df₄ lam₂
    have hx4 : StrictMono x4 := fun _ _ hij ↦ mul_lt_mul_of_pos_right (Nat.cast_lt.mpr hij) hh
    have ha4 : ∀ s : Fin 4, fifScaleCoeff x4 s = 1 / 4 := fun s ↦ by
      rw [fifScaleCoeff_apply]
      have hne : h ≠ 0 := hh.ne'
      simp only [x4, Fin.val_succ, Fin.val_castSucc, Fin.val_zero, Fin.val_last,
        Nat.cast_add, Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat]
      field_simp [hne]
      ring
    have hlam₂ : IsFIFSmoothScale 2 x4 lam₂ := fun s ↦ by
      rw [ha4 s]; fin_cases s <;> norm_num [lam₂]
    refine ⟨hx4, hlam₂, contDiffOn_two_cpCubicFIF hx4 y4 df₀ df₄ hlam₂,
      fun k ↦ cpCubicFIF_node hx4 y4 df₀ df₄ _ k,
      continuousOn_signedCurvature_cpCubicFIF hx4 y4 df₀ df₄ hlam₂,
      intervalIntegrable_curvaturePenalty_cpCubicFIF hx4 y4 df₀ df₄ hlam₂⟩

end NumericalBenchmarks

end Papers.arxiv_2602_01707
