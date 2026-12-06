module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lukas Pflug, Michael Stingl, Max Zetzmann,
   "On the Convergence of the Mesh-Free Discretization of a Non-Linear Bond-Based Peridynamic
   Model with a Bond-Breakage Criterion", arXiv:2610.13355, https://arxiv.org/abs/2610.13355.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_13355.DirichletOps
public import Papers.arxiv_2610_13355.SemiDiscreteConv
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.MeasureTheory.Function.EssSup
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Dirichlet Lipschitz Bounds, Well-Posedness, and Discretization Error

This module formalizes Proposition 7.1 (global Lipschitz continuity of the continuous and
semi-discrete homogeneous Dirichlet boundary force operators), existence, uniqueness, and uniform
a-priori bounds for the continuous and semi-discrete peridynamic systems with homogeneous Dirichlet
volume constraints, and Proposition 7.2 ($O(\kappa)$ spatial discretization error of the Dirichlet
force operator) from Lukas Pflug, Michael Stingl, and Max Zetzmann, *On the Convergence of the
Mesh-Free Discretization of a Non-Linear Bond-Based Peridynamic Model with a Bond-Breakage
Criterion* (`arXiv:2610.13355`), verified under standard Lean axioms.

## Main declarations

- Proposition 7.1: `Papers.arxiv_2610_13355.norm_dirichletContForce_sub_le`,
  `Papers.arxiv_2610_13355.lipschitzWith_dirichletContForce`,
  `Papers.arxiv_2610_13355.sum_elemVol_dirichlet_mul_kernel_div_norm_le`,
  `Papers.arxiv_2610_13355.norm_dirichletDiscrForce_sub_le`,
  `Papers.arxiv_2610_13355.lipschitzWith_dirichletDiscrForce`,
  `Papers.arxiv_2610_13355.lipschitzWith_dirichletDiscrForceC0`.
- Continuous & semi-discrete Dirichlet well-posedness and a-priori bounds:
  `Papers.arxiv_2610_13355.dirichletContSumOp`,
  `Papers.arxiv_2610_13355.dirichletDiscrSumOp`,
  `Papers.arxiv_2610_13355.dirichletDiscrSumOpC0`,
  `Papers.arxiv_2610_13355.existsUnique_dirichletContReducedSol`,
  `Papers.arxiv_2610_13355.existsUnique_dirichletContSecondOrderSol`,
  `Papers.arxiv_2610_13355.existsUnique_dirichletSemiDiscreteReducedSol`,
  `Papers.arxiv_2610_13355.existsUnique_dirichletSemiDiscreteSol`,
  `Papers.arxiv_2610_13355.dirichletSemiDiscrete_norm_le`,
  `Papers.arxiv_2610_13355.dirichletSemiDiscrete_norm_sub_le`.
- Proposition 7.2: `Papers.arxiv_2610_13355.dirichletRhsBeta`,
  `Papers.arxiv_2610_13355.dirichletRhsAlphaConst`,
  `Papers.arxiv_2610_13355.dirichletRhsAlpha`,
  `Papers.arxiv_2610_13355.norm_dirichletContForce_sub_embed_le`,
  `Papers.arxiv_2610_13355.norm_dirichletContForce_historyShift_sub_embed_le`,
  `Papers.arxiv_2610_13355.norm_dirichletContSumOp_historyShift_sub_embed_le`.

## Source correspondence

- Proposition 7.1 (Lipschitz bounds for the continuous and discrete Dirichlet forces): Section 7
  (`cnt/Dirichlet.tex`, lines 59–69).
- Continuous and semi-discrete initial-value problems with homogeneous Dirichlet constraints and
  well-posedness (`\label{eqn:conteqdirich}`, `\label{eqn:semidiscrprobldirich}`): Section 7
  (`cnt/Dirichlet.tex`, lines 29–46 and 73).
- Proposition 7.2 (convergence of the discretization of the Dirichlet force): Section 7
  (`cnt/Dirichlet.tex`, lines 75–86).
-/

public section

open MeasureTheory Set Filter Asymptotics
open scoped NNReal ENNReal Topology

namespace Papers.arxiv_2610_13355

/-! ### 1. Proposition 7.1: Global Lipschitz Bounds for the Dirichlet Force -/

section Prop71

private theorem abs_min_sSup_sub_le {α : Type*} (hne : Nonempty α) (f g : α → ℝ) (c B : ℝ)
    (hf : BddAbove (Set.range f)) (hg : BddAbove (Set.range g))
    (hpt : ∀ x, |min (f x) c - min (g x) c| ≤ B) :
    |min (sSup (Set.range f)) c - min (sSup (Set.range g)) c| ≤ B := by
  have hone : ∀ p q : α → ℝ, BddAbove (Set.range p) → BddAbove (Set.range q) →
      (∀ x, min (p x) c ≤ min (q x) c + B) →
      min (sSup (Set.range p)) c ≤ min (sSup (Set.range q)) c + B := fun p q hp hq hpq ↦ by
    by_contra hlt; push Not at hlt
    obtain ⟨_, ⟨x, rfl⟩, hx⟩ := (lt_csSup_iff hp (Set.range_nonempty p)).mp
      (hlt.trans_le (min_le_left _ _))
    have hqx := min_le_min_right c (le_csSup hq ⟨x, rfl⟩)
    have hpx := lt_min hx (hlt.trans_le (min_le_right _ _))
    linarith [hpq x]
  exact abs_sub_le_iff.mpr
    ⟨sub_le_iff_le_add'.mpr (hone f g hf hg fun x ↦ by linarith [(abs_sub_le_iff.mp (hpt x)).1]),
     sub_le_iff_le_add'.mpr (hone g f hg hf fun x ↦ by linarith [(abs_sub_le_iff.mp (hpt x)).2])⟩

/-- Global Lipschitz difference estimate
$\|\mathbf{b}^D(\mathbf{u}) - \mathbf{b}^D(\mathbf{v})\|_{L^\infty(\Omega)^d} \le
L_F \|\mathbf{u} - \mathbf{v}\|_{C^0([-T, 0], L^\infty(\Omega)^d)}$ for the continuous Dirichlet
force operator (Proposition 7.1). -/
theorem norm_dirichletContForce_sub_le {d : ℕ} {Ω Ω_I : Set (EuclideanSpace ℝ (Fin d))}
    (th : StretchThresholds) {δ : ℝ} {ω : ℝ → ℝ} (hω : IsAdmissibleKernel d δ ω) {T : ℝ}
    (hT : 0 < T) (hΩ_meas : MeasurableSet Ω) (hΩI_meas : MeasurableSet Ω_I)
    (u v : C(Set.Icc (-T) (0 : ℝ), SpatialLp d Ω)) :
    ‖dirichletContForce th hω hT hΩ_meas hΩI_meas u -
        dirichletContForce th hω hT hΩ_meas hΩI_meas v‖ ≤
      contLipConst d th ω * ‖u - v‖ := by
  have hRHS_nn : 0 ≤ contLipConst d th ω * ‖u - v‖ :=
    mul_nonneg (contLipConst_nonneg th hω.toIsKernelIntegrable) (norm_nonneg _)
  rcases eq_or_ne d 0 with rfl | hd
  · refine Lp.norm_top_le_of_ae_bound hRHS_nn (Eventually.of_forall fun x ↦ ?_)
    rw [Subsingleton.elim ((dirichletContForce th hω hT hΩ_meas hΩI_meas u -
      dirichletContForce th hω hT hΩ_meas hΩI_meas v) x) 0, norm_zero]; exact hRHS_nn
  · have : NeZero d := ⟨hd⟩
    let uHat := dirichletExtC0 hΩ_meas hΩI_meas T u
    let vHat := dirichletExtC0 hΩ_meas hΩI_meas T v
    have huv_norm : ‖uHat - vHat‖ = ‖u - v‖ := by
      dsimp [uHat, vHat]; rw [← map_sub, norm_dirichletExtC0]
    let Cfac : ℝ := 2 * Real.sqrt d * (constitutiveLipConst th +
      forceScalarMax th * constitutiveLipConst th + 2 * forceScalarMax th / (th.sNeg1 + 1)) *
      ‖u - v‖
    have hCfac_nn : 0 ≤ Cfac := by
      have := constitutiveLipConst_pos th; have := forceScalarMax_pos th
      have := th.sNeg1_add_one_pos; positivity
    have huv0_union : ∀ᵐ y ∂volume.restrict (Ω ∪ Ω_I),
        ‖(contEvalZero uHat : EuclideanSpace ℝ (Fin d) → Fin d → ℝ) y -
          (contEvalZero vHat : EuclideanSpace ℝ (Fin d) → Fin d → ℝ) y‖ ≤ ‖u - v‖ := by
      have hnorm : ‖contEvalZero uHat - contEvalZero vHat‖ ≤ ‖u - v‖ := by
        rw [← contEvalZero_sub, ← huv_norm]; exact norm_contEvalZero_le (uHat - vHat)
      filter_upwards [Lp.coeFn_sub (contEvalZero uHat) (contEvalZero vHat),
        Lp.ae_norm_le_norm_top (contEvalZero uHat - contEvalZero vHat)] with y hsub hle
      rw [← Pi.sub_apply, ← hsub]; exact hle.trans hnorm
    have huv0_left : ∀ᵐ y ∂volume.restrict Ω,
        ‖(contEvalZero uHat : EuclideanSpace ℝ (Fin d) → Fin d → ℝ) y -
          (contEvalZero vHat : EuclideanSpace ℝ (Fin d) → Fin d → ℝ) y‖ ≤ ‖u - v‖ := by
      have hsub := ae_restrict_of_ae (μ := volume.restrict (Ω ∪ Ω_I)) (s := Ω) huv0_union
      rwa [Measure.restrict_restrict hΩ_meas, Set.inter_eq_left.mpr Set.subset_union_left] at hsub
    have huv0_right : ∀ᵐ y ∂volume.restrict Ω_I,
        ‖(contEvalZero uHat : EuclideanSpace ℝ (Fin d) → Fin d → ℝ) y -
          (contEvalZero vHat : EuclideanSpace ℝ (Fin d) → Fin d → ℝ) y‖ ≤ ‖u - v‖ := by
      have hsub := ae_restrict_of_ae (μ := volume.restrict (Ω ∪ Ω_I)) (s := Ω_I) huv0_union
      rwa [Measure.restrict_restrict hΩI_meas, Set.inter_eq_left.mpr Set.subset_union_right] at hsub
    have hhist_left : ∀ᵐ x ∂volume.restrict Ω, ∀ᵐ x' ∂volume.restrict Ω_I, x' ≠ x →
        |jointHistStretch uHat x' x - jointHistStretch vHat x' x| ≤
          2 * Real.sqrt d / ‖x' - x‖ * ‖u - v‖ := by
      have hsub := ae_restrict_of_ae (μ := volume.restrict (Ω ∪ Ω_I)) (s := Ω)
        (abs_min_jointHistStretch_sub_le hT uHat vHat th.neg_one_lt_sPos1.le)
      rw [Measure.restrict_restrict hΩ_meas, Set.inter_eq_left.mpr Set.subset_union_left] at hsub
      refine hsub.mono fun x hx ↦ ?_
      have hsub' := ae_restrict_of_ae (μ := volume.restrict (Ω ∪ Ω_I)) (s := Ω_I) hx
      rw [Measure.restrict_restrict hΩI_meas, Set.inter_eq_left.mpr Set.subset_union_right] at hsub'
      exact hsub'.mono fun x' hx' hne ↦ by have h2 := (hx' hne).2; rwa [huv_norm] at h2
    refine Lp.norm_top_le_of_ae_bound hRHS_nn ?_
    filter_upwards [Lp.coeFn_sub (dirichletContForce th hω hT hΩ_meas hΩI_meas u)
        (dirichletContForce th hω hT hΩ_meas hΩI_meas v),
      dirichletContForce_ae_eq th hω hT hΩ_meas hΩI_meas u,
      dirichletContForce_ae_eq th hω hT hΩ_meas hΩI_meas v,
      integrableOn_dirichletContForceDensity th hω hΩ_meas hΩI_meas u,
      integrableOn_dirichletContForceDensity th hω hΩ_meas hΩI_meas v,
      huv0_left, hhist_left] with x hsub hu_eq hv_eq hu_int hv_int hxu0 hhist
    rw [hsub, Pi.sub_apply, hu_eq, hv_eq, dirichletContForceRaw_def, dirichletContForceRaw_def,
      ← integral_sub hu_int hv_int]
    have hne_ae : ∀ᵐ x' : EuclideanSpace ℝ (Fin d) ∂volume, x' ≠ x := ae_iff.mpr (by simp)
    have hdom_int : Integrable (fun x' : EuclideanSpace ℝ (Fin d) ↦
        Cfac * (ω ‖x' - x‖ / ‖x' - x‖)) := by
      simpa only [Function.comp_def, MeasurableEquiv.coe_addRight, ← sub_eq_add_neg] using
        (((measurePreserving_add_right volume (-x)).integrable_comp_emb
          (MeasurableEquiv.addRight (-x)).measurableEmbedding
          (g := fun ζ : EuclideanSpace ℝ (Fin d) ↦ ω ‖ζ‖ / ‖ζ‖)).mpr hω.integrable).const_mul
          Cfac
    have hptw : ∀ᵐ x' ∂volume.restrict Ω_I,
        ‖contForceDensity th ω uHat x' x - contForceDensity th ω vHat x' x‖ ≤
          Cfac * (ω ‖x' - x‖ / ‖x' - x‖) := by
      filter_upwards [ae_restrict_of_ae hne_ae, huv0_right, hhist] with x' hne hx'u0 hhist_x'
      have hdx : x' - x ≠ 0 := sub_ne_zero.mpr hne
      have hω_nn : 0 ≤ ω ‖x' - x‖ := hω.nonneg ‖x' - x‖ (norm_pos_iff.mpr hdx)
      have hdu_le : ‖((contEvalZero uHat : _ → _) x' - (contEvalZero uHat : _ → _) x) -
          ((contEvalZero vHat : _ → _) x' - (contEvalZero vHat : _ → _) x)‖ ≤ 2 * ‖u - v‖ := by
        rw [show ((contEvalZero uHat : _ → _) x' - (contEvalZero uHat : _ → _) x) -
            ((contEvalZero vHat : _ → _) x' - (contEvalZero vHat : _ → _) x) =
            ((contEvalZero uHat : _ → _) x' - (contEvalZero vHat : _ → _) x') -
              ((contEvalZero uHat : _ → _) x - (contEvalZero vHat : _ → _) x) by abel]
        exact (norm_sub_le _ _).trans (by linarith)
      have hmin_le : |min (jointHistStretch uHat x' x) th.sPos1 -
          min (jointHistStretch vHat x' x) th.sPos1| ≤ 2 * Real.sqrt d / ‖x' - x‖ * ‖u - v‖ := by
        have h1lip : |min (jointHistStretch uHat x' x) th.sPos1 -
            min (jointHistStretch vHat x' x) th.sPos1| ≤
            |jointHistStretch uHat x' x - jointHistStretch vHat x' x| := by
          simpa [Real.dist_eq] using
            (LipschitzWith.id.min (LipschitzWith.const th.sPos1)).dist_le_mul
              (jointHistStretch uHat x' x) (jointHistStretch vHat x' x)
        exact h1lip.trans (hhist_x' hne)
      have hterm := norm_bondForceTerm_sub_le th
        (du₁ := (contEvalZero uHat : _ → _) x' - (contEvalZero uHat : _ → _) x)
        (du₂ := (contEvalZero vHat : _ → _) x' - (contEvalZero vHat : _ → _) x)
        hdx hdx (jointHistStretch uHat x' x) (jointHistStretch vHat x' x)
      rw [sub_self, WithLp.ofLp_zero, norm_zero, mul_zero, add_zero] at hterm
      have hterm' : ‖(forceScalar th (bondStretch (contEvalZero uHat) x' x) *
              damageFunc th (jointHistStretch uHat x' x)) • bondDir (contEvalZero uHat) x' x -
            (forceScalar th (bondStretch (contEvalZero vHat) x' x) *
              damageFunc th (jointHistStretch vHat x' x)) • bondDir (contEvalZero vHat) x' x‖ ≤
            Cfac / ‖x' - x‖ := by
        have := constitutiveLipConst_pos th; have := forceScalarMax_pos th
        have h3 := th.sNeg1_add_one_pos
        rw [bondStretch_def, bondStretch_def, bondDir_def, bondDir_def]
        refine (hterm.trans (add_le_add (add_le_add
          (mul_le_mul_of_nonneg_left hdu_le (by positivity))
          (mul_le_mul_of_nonneg_left hmin_le (by positivity)))
          (mul_le_mul_of_nonneg_left hdu_le (by positivity)))).trans_eq ?_
        dsimp [Cfac]; field_simp [h3.ne', norm_ne_zero_iff.mpr hdx]
      have hfactor : contForceDensity th ω uHat x' x - contForceDensity th ω vHat x' x =
          ω ‖x' - x‖ • ((forceScalar th (bondStretch (contEvalZero uHat) x' x) *
              damageFunc th (jointHistStretch uHat x' x)) • bondDir (contEvalZero uHat) x' x -
            (forceScalar th (bondStretch (contEvalZero vHat) x' x) *
              damageFunc th (jointHistStretch vHat x' x)) • bondDir (contEvalZero vHat) x' x) := by
        simp only [contForceDensity_def, bondForceDensity_def, smul_sub, ← mul_smul]
      rw [hfactor, norm_smul, Real.norm_of_nonneg hω_nn]
      exact (mul_le_mul_of_nonneg_left hterm' hω_nn).trans_eq (by ring)
    refine (norm_integral_le_integral_norm _).trans
      ((integral_mono_ae (hu_int.sub hv_int).norm hdom_int.integrableOn hptw).trans
      ((setIntegral_le_integral hdom_int (hne_ae.mono fun x' hne ↦ mul_nonneg hCfac_nn
        (div_nonneg (hω.nonneg _ (norm_pos_iff.mpr (sub_ne_zero.mpr hne)))
          (norm_nonneg _)))).trans_eq ?_))
    have hint_eq : (∫ x' : EuclideanSpace ℝ (Fin d), ω ‖x' - x‖ / ‖x' - x‖) = kernelConstL d ω := by
      rw [kernelConstL_def]
      simpa only [MeasurableEquiv.coe_addRight, ← sub_eq_add_neg] using
        (measurePreserving_add_right (volume : Measure (EuclideanSpace ℝ (Fin d)))
          (-x)).integral_comp'
          (f := MeasurableEquiv.addRight (-x)) (fun ζ : EuclideanSpace ℝ (Fin d) ↦ ω ‖ζ‖ / ‖ζ‖)
    rw [integral_const_mul, hint_eq, contLipConst_def]; dsimp [Cfac]; ring

/-- Global Lipschitz continuity of the continuous Dirichlet boundary force $\mathbf{b}^D$ on
$C^0([-T, 0], L^\infty(\Omega)^d)$ with Lipschitz constant `contLipConst d th ω`
(Proposition 7.1). -/
theorem lipschitzWith_dirichletContForce {d : ℕ} {Ω Ω_I : Set (EuclideanSpace ℝ (Fin d))}
    (th : StretchThresholds) {δ : ℝ} {ω : ℝ → ℝ} (hω : IsAdmissibleKernel d δ ω) {T : ℝ}
    (hT : 0 < T) (hΩ_meas : MeasurableSet Ω) (hΩI_meas : MeasurableSet Ω_I) :
    LipschitzWith (contLipConst d th ω).toNNReal
      (dirichletContForce th hω hT hΩ_meas hΩI_meas) :=
  LipschitzWith.of_dist_le_mul fun u v ↦ by
    simpa [dist_eq_norm, Real.coe_toNNReal _ (contLipConst_nonneg th hω.toIsKernelIntegrable)] using
      norm_dirichletContForce_sub_le th hω hT hΩ_meas hΩI_meas u v

private theorem scaled_kernel_dir_spec {d : ℕ} {ω : ℝ → ℝ} (hω : IsKernelIntegrable d ω)
    (x : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun y : EuclideanSpace ℝ (Fin d) ↦
        ω ((Real.sqrt d + 1)⁻¹ * ‖y - x‖) / ((Real.sqrt d + 1)⁻¹ * ‖y - x‖)) ∧
      (∫ y : EuclideanSpace ℝ (Fin d),
        ω ((Real.sqrt d + 1)⁻¹ * ‖y - x‖) / ((Real.sqrt d + 1)⁻¹ * ‖y - x‖)) =
        discrKernelBound d ω := by
  let c : ℝ := (Real.sqrt d + 1)⁻¹; have hc : 0 < c := inv_pos.mpr (by positivity)
  have hsmul_eq : (fun y : EuclideanSpace ℝ (Fin d) ↦ ω (c * ‖y‖) / (c * ‖y‖)) =
      fun y ↦ (fun ζ : EuclideanSpace ℝ (Fin d) ↦ ω ‖ζ‖ / ‖ζ‖) (c • y) := by
    ext y; simp only [norm_smul, Real.norm_of_nonneg hc.le]
  have h1 : Integrable (fun y : EuclideanSpace ℝ (Fin d) ↦ ω (c * ‖y‖) / (c * ‖y‖)) := by
    rw [hsmul_eq]; exact (integrable_comp_smul_iff (μ := volume)
      (f := fun ζ : EuclideanSpace ℝ (Fin d) ↦ ω ‖ζ‖ / ‖ζ‖) hc.ne').mpr hω.integrable
  refine ⟨?_, ?_⟩
  · simpa only [Function.comp_def, MeasurableEquiv.coe_addRight, ← sub_eq_add_neg] using
      ((measurePreserving_add_right volume (-x)).integrable_comp_emb
        (MeasurableEquiv.addRight (-x)).measurableEmbedding
        (g := fun y : EuclideanSpace ℝ (Fin d) ↦ ω (c * ‖y‖) / (c * ‖y‖))).mpr h1
  · have htr : (∫ y : EuclideanSpace ℝ (Fin d), ω (c * ‖y - x‖) / (c * ‖y - x‖)) =
        ∫ y : EuclideanSpace ℝ (Fin d), ω (c * ‖y‖) / (c * ‖y‖) := by
      simpa only [MeasurableEquiv.coe_addRight, ← sub_eq_add_neg] using
        (measurePreserving_add_right (volume : Measure (EuclideanSpace ℝ (Fin d)))
          (-x)).integral_comp'
          (f := MeasurableEquiv.addRight (-x)) (fun y ↦ ω (c * ‖y‖) / (c * ‖y‖))
    have hsc :
        (∫ y : EuclideanSpace ℝ (Fin d), (fun ζ : EuclideanSpace ℝ (Fin d) ↦ ω ‖ζ‖ / ‖ζ‖) (c • y)) =
        (c ^ Module.finrank ℝ (EuclideanSpace ℝ (Fin d)))⁻¹ •
          ∫ y : EuclideanSpace ℝ (Fin d), ω ‖y‖ / ‖y‖ := by
      have h0 := Measure.integral_comp_smul (volume : Measure (EuclideanSpace ℝ (Fin d)))
        (fun ζ : EuclideanSpace ℝ (Fin d) ↦ ω ‖ζ‖ / ‖ζ‖) c
      rwa [abs_of_pos (inv_pos.mpr (pow_pos hc _))] at h0
    rw [htr, hsmul_eq, hsc, finrank_euclideanSpace_fin, inv_pow, inv_inv, smul_eq_mul,
      discrKernelBound_def, kernelConstL_def]

private theorem gridElem_dir_kernel_div_norm_ae_le {d : ℕ} {δ : ℝ} {ω : ℝ → ℝ}
    (hω : IsMonotoneKernel d δ ω) {Ω Ω_I : Set (EuclideanSpace ℝ (Fin d))}
    (hΩI_meas : MeasurableSet Ω_I) {κ : ℝ} (hκ : 0 < κ) {o : EuclideanSpace ℝ (Fin d)}
    {i j : Fin d → ℤ} (hne : j ≠ i) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ gridElem Ω κ o i) :
    (∀ᵐ x' ∂volume.restrict (gridElem Ω_I κ o j),
      (Real.sqrt d + 1) * (ω ‖gridCenter κ o j - gridCenter κ o i‖ / ‖x' - x‖) ≤
        ω ((Real.sqrt d + 1)⁻¹ * ‖x' - x‖) / ((Real.sqrt d + 1)⁻¹ * ‖x' - x‖)) ∧
      IntegrableOn (fun x' ↦
        (Real.sqrt d + 1) * (ω ‖gridCenter κ o j - gridCenter κ o i‖ / ‖x' - x‖))
        (gridElem Ω_I κ o j) volume := by
  let a : ℝ := Real.sqrt d + 1; have ha : 0 < a := by positivity
  let r := ‖gridCenter κ o j - gridCenter κ o i‖
  have hr_pos : 0 < r := hκ.trans_le (norm_gridCenter_ge_of_ne hκ o hne.symm)
  have hpt : ∀ᵐ x' ∂volume.restrict (gridElem Ω_I κ o j),
      a * (ω r / ‖x' - x‖) ≤ ω (a⁻¹ * ‖x' - x‖) / (a⁻¹ * ‖x' - x‖) := by
    filter_upwards [ae_restrict_mem (measurableSet_gridElem hΩI_meas κ o j)] with x' hx'
    have hdist_pos : 0 < ‖x' - x‖ := norm_sub_pos_iff.mpr fun h ↦
      Set.disjoint_left.mp (pairwise_disjoint_gridCube hκ o hne.symm)
        (gridElem_def Ω κ o i ▸ hx).2 (h ▸ (gridElem_def Ω_I κ o j ▸ hx').2)
    calc a * (ω r / ‖x' - x‖) = ω r / (a⁻¹ * ‖x' - x‖) := by field_simp [ha.ne', hdist_pos.ne']
      _ ≤ _ := div_le_div_of_nonneg_right (hω.antitoneOn (mul_pos (inv_pos.mpr ha) hdist_pos) hr_pos
        ((inv_mul_le_iff₀ ha).mpr (norm_sub_le_add_sqrt_mul_gridCenter hκ hne.symm
          (gridElem_def Ω κ o i ▸ hx).2 (gridElem_def Ω_I κ o j ▸ hx').2)))
        (mul_nonneg (inv_nonneg.mpr ha.le) hdist_pos.le)
  refine ⟨hpt, (scaled_kernel_dir_spec hω.toIsKernelIntegrable x).1.integrableOn.mono'
    (measurable_const.mul (measurable_const.div
      (continuous_id.sub continuous_const).norm.measurable)).aestronglyMeasurable
    (hpt.mono fun _ hx' ↦ by rwa [Real.norm_of_nonneg
      (mul_nonneg ha.le (div_nonneg (hω.nonneg _ hr_pos) (norm_nonneg _)))])⟩

private theorem elemVol_dir_div_norm_le_setIntegral {d : ℕ}
    {Ω Ω_I : Set (EuclideanSpace ℝ (Fin d))} (hΩI_meas : MeasurableSet Ω_I) {κ : ℝ}
    (hκ : 0 < κ) {o : EuclideanSpace ℝ (Fin d)} {i j : Fin d → ℤ} (hne : j ≠ i)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ gridElem Ω κ o i) {c : ℝ} (hc : 0 ≤ c)
    (hint : IntegrableOn (fun x' ↦ (Real.sqrt d + 1) * (c / ‖x' - x‖))
      (gridElem Ω_I κ o j) volume) :
    elemVol Ω_I κ o j * (c / ‖gridCenter κ o j - gridCenter κ o i‖) ≤
      (Real.sqrt d + 1) * ∫ x' in gridElem Ω_I κ o j, c / ‖x' - x‖ := by
  let a : ℝ := Real.sqrt d + 1; have ha : 0 < a := by positivity
  rw [show elemVol Ω_I κ o j * (c / ‖gridCenter κ o j - gridCenter κ o i‖) =
      ∫ _ in gridElem Ω_I κ o j, c / ‖gridCenter κ o j - gridCenter κ o i‖ by
      rw [setIntegral_const, smul_eq_mul, ← elemVol_def], ← integral_const_mul]
  refine setIntegral_mono_ae_restrict
    (integrableOn_const (hs := volume_gridElem_ne_top Ω_I κ o j) (hC := ENNReal.coe_ne_top)) hint ?_
  filter_upwards [ae_restrict_mem (measurableSet_gridElem hΩI_meas κ o j)] with x' hx'
  have hdist_pos : 0 < ‖x' - x‖ := norm_sub_pos_iff.mpr fun h ↦
    Set.disjoint_left.mp (pairwise_disjoint_gridCube hκ o hne.symm)
      (gridElem_def Ω κ o i ▸ hx).2 (h ▸ (gridElem_def Ω_I κ o j ▸ hx').2)
  exact (div_le_div_of_nonneg_left hc (div_pos hdist_pos ha) ((div_le_iff₀' ha).mpr
    (norm_sub_le_add_sqrt_mul_gridCenter hκ hne.symm (gridElem_def Ω κ o i ▸ hx).2
      (gridElem_def Ω_I κ o j ▸ hx').2))).trans_eq
    (by dsimp [a]; field_simp [ha.ne', hdist_pos.ne'])

private theorem sum_filter_ne_activeIndex {d : ℕ} {M : Type*} [AddCommMonoid M]
    {Ω_I : Set (EuclideanSpace ℝ (Fin d))} (hΩI_bdd : Bornology.IsBounded Ω_I) {κ : ℝ}
    (hκ : 0 < κ) (o : EuclideanSpace ℝ (Fin d)) (i : Fin d → ℤ) (f : (Fin d → ℤ) → M) :
    (∑ j ∈ Finset.univ.filter (fun j : ActiveIndex hΩI_bdd hκ o ↦ j.1 ≠ i), f j.1) =
      ∑ j ∈ (activeFinset hΩI_bdd hκ o).erase i, f j :=
  Finset.sum_bij (fun j _ ↦ j.1)
    (fun j hj ↦ Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp hj).2, j.2⟩)
    (fun _ _ _ _ h ↦ Subtype.ext h) (fun j hj ↦
      let ⟨hne, hmem⟩ := Finset.mem_erase.mp hj
      ⟨⟨j, hmem⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩, rfl⟩) (fun _ _ ↦ rfl)

private theorem sum_setIntegral_dirichlet_kernel_div_norm_mul_le {d : ℕ} {δ : ℝ} {ω : ℝ → ℝ}
    (hω : IsMonotoneKernel d δ ω) {Ω Ω_I : Set (EuclideanSpace ℝ (Fin d))}
    (hΩI_meas : MeasurableSet Ω_I) (hΩ_bdd : Bornology.IsBounded Ω)
    (hΩI_bdd : Bornology.IsBounded Ω_I) {κ : ℝ} (hκ : 0 < κ) (o : EuclideanSpace ℝ (Fin d))
    (i : ActiveIndex hΩ_bdd hκ o) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ gridElem Ω κ o i.1) :
    0 ≤ ∑ j ∈ Finset.univ.filter (fun j : ActiveIndex hΩI_bdd hκ o ↦ j.1 ≠ i.1),
        ∫ x' in gridElem Ω_I κ o j.1, ω ‖gridCenter κ o j.1 - gridCenter κ o i.1‖ / ‖x' - x‖ ∧
      (Real.sqrt d + 1) * ∑ j ∈ Finset.univ.filter (fun j : ActiveIndex hΩI_bdd hκ o ↦ j.1 ≠ i.1),
            ∫ x' in gridElem Ω_I κ o j.1, ω ‖gridCenter κ o j.1 - gridCenter κ o i.1‖ / ‖x' - x‖ ≤
        discrKernelBound d ω := by
  let a : ℝ := Real.sqrt d + 1; have ha : 0 < a := by positivity
  let g : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ ω (a⁻¹ * ‖y - x‖) / (a⁻¹ * ‖y - x‖)
  obtain ⟨hg_int, hg_eq⟩ := scaled_kernel_dir_spec hω.toIsKernelIntegrable x
  have hg_nn : ∀ y, 0 ≤ g y := fun y ↦ if hy : y = x then by simp [g, hy] else
    div_nonneg (hω.nonneg _ (mul_pos (inv_pos.mpr ha) (norm_sub_pos_iff.mpr hy)))
      (mul_nonneg (inv_nonneg.mpr ha.le) (norm_nonneg _))
  have hterm : ∀ j ∈ Finset.univ.filter (fun j : ActiveIndex hΩI_bdd hκ o ↦ j.1 ≠ i.1),
      0 ≤ (∫ x' in gridElem Ω_I κ o j.1, ω ‖gridCenter κ o j.1 - gridCenter κ o i.1‖ / ‖x' - x‖) ∧
        a * (∫ x' in gridElem Ω_I κ o j.1,
          ω ‖gridCenter κ o j.1 - gridCenter κ o i.1‖ / ‖x' - x‖) ≤
          ∫ x' in gridElem Ω_I κ o j.1, g x' := fun j hj ↦ by
    have hne : j.1 ≠ i.1 := (Finset.mem_filter.mp hj).2
    obtain ⟨hpt, hint⟩ := gridElem_dir_kernel_div_norm_ae_le hω hΩI_meas hκ hne hx
    refine ⟨setIntegral_nonneg (measurableSet_gridElem hΩI_meas κ o j.1) fun _ _ ↦ div_nonneg
      (hω.nonneg _ (hκ.trans_le (norm_gridCenter_ge_of_ne hκ o hne.symm))) (norm_nonneg _), ?_⟩
    rw [← integral_const_mul]; exact setIntegral_mono_ae_restrict hint hg_int.integrableOn hpt
  refine ⟨Finset.sum_nonneg fun j hj ↦ (hterm j hj).1, ?_⟩; rw [Finset.mul_sum]
  refine (Finset.sum_le_sum fun j hj ↦ (hterm j hj).2).trans ?_
  rw [sum_filter_ne_activeIndex hΩI_bdd hκ o i.1 (fun j ↦ ∫ x' in gridElem Ω_I κ o j, g x'),
    ← integral_biUnion_finset _ (fun j _ ↦ measurableSet_gridElem hΩI_meas κ o j)
      (fun j _ k _ hjk ↦ pairwise_disjoint_gridElem Ω_I hκ o hjk) (fun _ _ ↦ hg_int.integrableOn)]
  exact (setIntegral_le_integral hg_int (Filter.Eventually.of_forall hg_nn)).trans_eq hg_eq

/-- Uniform discrete volume-weighted kernel sum bound over active Dirichlet boundary cells
$\hat{I}^\kappa$ by $\mathcal{L}_{\mathrm{discr}}$, independent of $\kappa > 0$, $\Omega$, and
$\Omega_I$. -/
theorem sum_elemVol_dirichlet_mul_kernel_div_norm_le {d : ℕ} {δ : ℝ} {ω : ℝ → ℝ}
    (hω : IsMonotoneKernel d δ ω) {Ω Ω_I : Set (EuclideanSpace ℝ (Fin d))}
    (hΩI_meas : MeasurableSet Ω_I) (hΩ_bdd : Bornology.IsBounded Ω)
    (hΩI_bdd : Bornology.IsBounded Ω_I) {κ : ℝ} (hκ : 0 < κ) (o : EuclideanSpace ℝ (Fin d))
    (i : ActiveIndex hΩ_bdd hκ o) :
    0 ≤ ∑ j ∈ Finset.univ.filter (fun j : ActiveIndex hΩI_bdd hκ o ↦ j.1 ≠ i.1),
        elemVol Ω_I κ o j.1 * (ω ‖gridCenter κ o j.1 - gridCenter κ o i.1‖ /
            ‖gridCenter κ o j.1 - gridCenter κ o i.1‖) ∧
      ∑ j ∈ Finset.univ.filter (fun j : ActiveIndex hΩI_bdd hκ o ↦ j.1 ≠ i.1),
          elemVol Ω_I κ o j.1 * (ω ‖gridCenter κ o j.1 - gridCenter κ o i.1‖ /
              ‖gridCenter κ o j.1 - gridCenter κ o i.1‖) ≤
        discrKernelBound d ω := by
  obtain ⟨x, hx⟩ := nonempty_gridElem_of_activeIndex i
  refine ⟨Finset.sum_nonneg fun j hj ↦ ?_,
    ((Finset.sum_le_sum fun j hj ↦ ?_).trans_eq (Finset.mul_sum _ _ _).symm).trans
      (sum_setIntegral_dirichlet_kernel_div_norm_mul_le hω hΩI_meas hΩ_bdd hΩI_bdd hκ o i hx).2⟩
  · have hr_pos := hκ.trans_le (norm_gridCenter_ge_of_ne hκ o (Finset.mem_filter.mp hj).2.symm)
    exact mul_nonneg (elemVol_nonneg Ω_I κ o j.1) (div_nonneg (hω.nonneg _ hr_pos) hr_pos.le)
  · have hne : j.1 ≠ i.1 := (Finset.mem_filter.mp hj).2
    exact elemVol_dir_div_norm_le_setIntegral hΩI_meas hκ hne hx
      (hω.nonneg _ (hκ.trans_le (norm_gridCenter_ge_of_ne hκ o hne.symm)))
      (gridElem_dir_kernel_div_norm_ae_le hω hΩI_meas hκ hne hx).2

/-- Global Lipschitz difference estimate
$\|\vec{\mathbf{b}}^D_\kappa(\vec{\mathbf{u}}) -
\vec{\mathbf{b}}^D_\kappa(\vec{\mathbf{v}})\|_\infty
\le L_{\vec{F}} \|\vec{\mathbf{u}} - \vec{\mathbf{v}}\|_{L^\infty_{\mathrm{ptw}}}$ for the
discrete Dirichlet force with constant independent of $\kappa > 0$ (Proposition 7.1). -/
theorem norm_dirichletDiscrForce_sub_le {d : ℕ} {T δ κ : ℝ} (hT : 0 ≤ T)
    (th : StretchThresholds) {ω : ℝ → ℝ} (hω : IsMonotoneKernel d δ ω)
    {Ω Ω_I : Set (EuclideanSpace ℝ (Fin d))} (hΩI_meas : MeasurableSet Ω_I)
    (hΩ_bdd : Bornology.IsBounded Ω) (hΩI_bdd : Bornology.IsBounded Ω_I) (hκ : 0 < κ)
    (o : EuclideanSpace ℝ (Fin d))
    (u v : LinftyPtw (Set.Icc (-T) (0 : ℝ)) (DiscrSpace hΩ_bdd hκ o)) :
    ‖dirichletDiscrForce hT th ω hΩ_bdd hΩI_bdd hκ o u -
        dirichletDiscrForce hT th ω hΩ_bdd hΩI_bdd hκ o v‖ ≤
      discrLipConst d th (discrKernelBound d ω) * ‖u - v‖ := by
  let t₀ : Set.Icc (-T) (0 : ℝ) := ⟨0, neg_nonpos.mpr hT, le_rfl⟩
  have hℓ := constitutiveLipConst_pos th; have hg := forceScalarMax_pos th
  have hs1 := th.sNeg1_add_one_pos; have hL_nn := discrKernelBound_nonneg d hω.toIsKernelIntegrable
  let K0 : ℝ := 2 * Real.sqrt d * (constitutiveLipConst th +
    constitutiveLipConst th * forceScalarMax th + 2 * forceScalarMax th / (th.sNeg1 + 1))
  have hK0_nn : 0 ≤ K0 * ‖u - v‖ := by positivity
  refine (pi_norm_le_iff_of_nonneg
    (mul_nonneg (discrLipConst_nonneg d th hL_nn) (norm_nonneg _))).mpr fun i ↦ ?_
  let φ (a : LinftyPtw (Set.Icc (-T) (0 : ℝ)) (DiscrSpace hΩ_bdd hκ o))
      (j : ActiveIndex hΩI_bdd hκ o) : Fin d → ℝ :=
    (forceScalar th (discrDirichletStretch (a t₀) i j) *
      damageFunc th (discrDirichletSupStretch a i j)) • discrDirichletDir (a t₀) i j
  let ψ (a : LinftyPtw (Set.Icc (-T) (0 : ℝ)) (DiscrSpace hΩ_bdd hκ o))
      (j : ActiveIndex hΩI_bdd hκ o) : Fin d → ℝ :=
    elemVol Ω_I κ o j.1 • dirichletDiscrBondForce hT th ω a i j
  have hdu_le : ∀ s : Set.Icc (-T) (0 : ℝ), ‖(0 - u s i) - (0 - v s i)‖ ≤ 2 * ‖u - v‖ := fun s ↦ by
    rw [show (0 - u s i) - (0 - v s i) = -(u s i - v s i) by ext m; simp; ring, norm_neg]
    have hle : ‖u s i - v s i‖ ≤ ‖u - v‖ :=
      (norm_le_pi_norm ((u - v) s) i).trans (LinftyPtw.norm_apply_le (u - v) s)
    linarith [norm_nonneg (u s i - v s i)]
  let S := Finset.univ.filter (fun j : ActiveIndex hΩI_bdd hκ o ↦ j.1 ≠ i.1)
  have hterm : ∀ j ∈ S, ‖ψ u j - ψ v j‖ ≤ (K0 * ‖u - v‖) * (elemVol Ω_I κ o j.1 *
      (ω ‖gridCenter κ o j.1 - gridCenter κ o i.1‖ /
        ‖gridCenter κ o j.1 - gridCenter κ o i.1‖)) := by
    intro j hj; have hne : j.1 ≠ i.1 := (Finset.mem_filter.mp hj).2
    let dx := gridCenter κ o j.1 - gridCenter κ o i.1
    have hdx_pos : 0 < ‖dx‖ := hκ.trans_le (norm_gridCenter_ge_of_ne hκ o hne.symm)
    have hdx : dx ≠ 0 := norm_ne_zero_iff.mp hdx_pos.ne'
    have hsup_diff : |min (discrDirichletSupStretch u i j) th.sPos1 -
        min (discrDirichletSupStretch v i j) th.sPos1| ≤ Real.sqrt d / ‖dx‖ * (2 * ‖u - v‖) := by
      rw [discrDirichletSupStretch_def, discrDirichletSupStretch_def]
      refine abs_min_sSup_sub_le ⟨t₀⟩ (fun s ↦ discrDirichletStretch (u s) i j)
        (fun s ↦ discrDirichletStretch (v s) i j) th.sPos1 _
        (bddAbove_range_discrDirichletStretch u i j) (bddAbove_range_discrDirichletStretch v i j)
        fun s ↦ ?_
      have h1 := abs_min_vecStretch_sub_le (du₁ := 0 - u s i) (du₂ := 0 - v s i)
        hdx hdx th.neg_one_lt_sPos1.le
      simp only [sub_self, WithLp.ofLp_zero, norm_zero, mul_zero, add_zero] at h1
      rw [discrDirichletStretch_def, discrDirichletStretch_def]
      exact h1.trans (mul_le_mul_of_nonneg_left (hdu_le s) (by positivity))
    have hbf := norm_bondForceTerm_sub_le th (du₁ := 0 - u t₀ i) (du₂ := 0 - v t₀ i)
      hdx hdx (discrDirichletSupStretch u i j) (discrDirichletSupStretch v i j)
    simp only [sub_self, WithLp.ofLp_zero, norm_zero, mul_zero, add_zero] at hbf
    have hbf' : ‖φ u j - φ v j‖ ≤ (K0 * ‖u - v‖) / ‖dx‖ := by
      dsimp [φ]; rw [discrDirichletStretch_def, discrDirichletStretch_def,
        discrDirichletDir_def, discrDirichletDir_def]
      refine (hbf.trans (add_le_add (add_le_add
        (mul_le_mul_of_nonneg_left (hdu_le t₀) (by positivity))
        (mul_le_mul_of_nonneg_left hsup_diff (by positivity)))
        (mul_le_mul_of_nonneg_left (hdu_le t₀) (by positivity)))).trans_eq ?_
      dsimp [K0]; field_simp [hdx_pos.ne', hs1.ne']
    have hw_nn := mul_nonneg (elemVol_nonneg Ω_I κ o j.1) (hω.nonneg _ hdx_pos)
    have hfac : ψ u j - ψ v j = (elemVol Ω_I κ o j.1 * ω ‖dx‖) • (φ u j - φ v j) := by
      ext m; simp only [ψ, φ, dirichletDiscrBondForce_def, Pi.sub_apply, Pi.smul_apply,
        smul_eq_mul, dx]; ring
    rw [hfac, norm_smul, Real.norm_of_nonneg hw_nn]
    exact (mul_le_mul_of_nonneg_left hbf' hw_nn).trans_eq (by ring)
  rw [Pi.sub_apply, dirichletDiscrForce_apply, dirichletDiscrForce_apply, ← Finset.sum_sub_distrib]
  exact ((norm_sum_le _ _).trans (Finset.sum_le_sum hterm)).trans <|
    ((Finset.mul_sum _ _ _).symm.le.trans (mul_le_mul_of_nonneg_left
      (sum_elemVol_dirichlet_mul_kernel_div_norm_le hω hΩI_meas hΩ_bdd hΩI_bdd hκ o i).2
      hK0_nn)).trans_eq (by rw [discrLipConst_def]; dsimp [K0]; ring)

/-- Bundled `LipschitzWith` witness for `dirichletDiscrForce` (Proposition 7.1). -/
theorem lipschitzWith_dirichletDiscrForce {d : ℕ} {T δ κ : ℝ} (hT : 0 ≤ T)
    (th : StretchThresholds) {ω : ℝ → ℝ} (hω : IsMonotoneKernel d δ ω)
    {Ω Ω_I : Set (EuclideanSpace ℝ (Fin d))} (hΩI_meas : MeasurableSet Ω_I)
    (hΩ_bdd : Bornology.IsBounded Ω) (hΩI_bdd : Bornology.IsBounded Ω_I) (hκ : 0 < κ)
    (o : EuclideanSpace ℝ (Fin d)) :
    LipschitzWith ⟨discrLipConst d th (discrKernelBound d ω),
        discrLipConst_nonneg d th (discrKernelBound_nonneg d hω.toIsKernelIntegrable)⟩
      (dirichletDiscrForce hT th ω hΩ_bdd hΩI_bdd hκ o) :=
  lipschitzWith_iff_dist_le_mul.mpr fun u v ↦ by
    rw [dist_eq_norm, dist_eq_norm]
    exact norm_dirichletDiscrForce_sub_le hT th hω hΩI_meas hΩ_bdd hΩI_bdd hκ o u v

/-- Bundled `LipschitzWith` witness for `dirichletDiscrForceC0` (Proposition 7.1). -/
theorem lipschitzWith_dirichletDiscrForceC0 {d : ℕ} {T δ κ : ℝ} (hT : 0 ≤ T)
    (th : StretchThresholds) {ω : ℝ → ℝ} (hω : IsMonotoneKernel d δ ω)
    {Ω Ω_I : Set (EuclideanSpace ℝ (Fin d))} (hΩI_meas : MeasurableSet Ω_I)
    (hΩ_bdd : Bornology.IsBounded Ω) (hΩI_bdd : Bornology.IsBounded Ω_I) (hκ : 0 < κ)
    (o : EuclideanSpace ℝ (Fin d)) :
    LipschitzWith ⟨discrLipConst d th (discrKernelBound d ω),
        discrLipConst_nonneg d th (discrKernelBound_nonneg d hω.toIsKernelIntegrable)⟩
      (dirichletDiscrForceC0 hT th ω hΩ_bdd hΩI_bdd hκ o) :=
  lipschitzWith_iff_dist_le_mul.mpr fun u v ↦ by
    rw [dist_eq_norm, dist_eq_norm, dirichletDiscrForceC0_def, dirichletDiscrForceC0_def]
    refine (norm_dirichletDiscrForce_sub_le hT th hω hΩI_meas hΩ_bdd hΩI_bdd hκ o _ _).trans_eq ?_
    rw [← map_sub, LinftyPtw.norm_ofContinuousMapCLM]; rfl

end Prop71

/-! ### 2. Continuous and Semi-Discrete Well-Posedness with Dirichlet Boundary Conditions -/

section WellPosednessDirichlet

/-- Combined continuous internal + Dirichlet boundary force operator
$F(\mathbf{u}) + \mathbf{b}^D(\mathbf{u})$ on $C^0([-T, 0], L^\infty(\Omega)^d)$. -/
noncomputable def dirichletContSumOp {d : ℕ} {Ω Ω_I : Set (EuclideanSpace ℝ (Fin d))}
    (th : StretchThresholds) {δ : ℝ} {ω : ℝ → ℝ} (hω : IsAdmissibleKernel d δ ω) {T : ℝ}
    (hT : 0 < T) (hΩ_meas : MeasurableSet Ω) (hΩI_meas : MeasurableSet Ω_I)
    (u : C(Set.Icc (-T) (0 : ℝ), SpatialLp d Ω)) : SpatialLp d Ω :=
  contOperator th hω hT Ω u + dirichletContForce th hω hT hΩ_meas hΩI_meas u
/-- Explicit unfolding formula for `dirichletContSumOp`. -/
theorem dirichletContSumOp_def {d : ℕ} {Ω Ω_I : Set (EuclideanSpace ℝ (Fin d))}
    (th : StretchThresholds) {δ : ℝ} {ω : ℝ → ℝ} (hω : IsAdmissibleKernel d δ ω) {T : ℝ}
    (hT : 0 < T) (hΩ_meas : MeasurableSet Ω) (hΩI_meas : MeasurableSet Ω_I)
    (u : C(Set.Icc (-T) (0 : ℝ), SpatialLp d Ω)) :
    dirichletContSumOp th hω hT hΩ_meas hΩI_meas u =
      contOperator th hω hT Ω u + dirichletContForce th hω hT hΩ_meas hΩI_meas u := by rfl
/-- At the zero trajectory, `dirichletContSumOp` vanishes. -/
@[simp] theorem dirichletContSumOp_zero {d : ℕ} {Ω Ω_I : Set (EuclideanSpace ℝ (Fin d))}
    (th : StretchThresholds) {δ : ℝ} {ω : ℝ → ℝ} (hω : IsAdmissibleKernel d δ ω) {T : ℝ}
    (hT : 0 < T) (hΩ_meas : MeasurableSet Ω) (hΩI_meas : MeasurableSet Ω_I) :
    dirichletContSumOp th hω hT hΩ_meas hΩI_meas 0 = 0 := by simp [dirichletContSumOp]
/-- Global Lipschitz bound for `dirichletContSumOp` with constant $2 L_F$. -/
theorem norm_dirichletContSumOp_sub_le {d : ℕ} {Ω Ω_I : Set (EuclideanSpace ℝ (Fin d))}
    (th : StretchThresholds) {δ : ℝ} {ω : ℝ → ℝ} (hω : IsAdmissibleKernel d δ ω) {T : ℝ}
    (hT : 0 < T) (hΩ_meas : MeasurableSet Ω) (hΩI_meas : MeasurableSet Ω_I)
    (u v : C(Set.Icc (-T) (0 : ℝ), SpatialLp d Ω)) :
    ‖dirichletContSumOp th hω hT hΩ_meas hΩI_meas u -
        dirichletContSumOp th hω hT hΩ_meas hΩI_meas v‖ ≤
      (2 * contLipConst d th ω) * ‖u - v‖ := by
  rw [dirichletContSumOp_def, dirichletContSumOp_def, add_sub_add_comm]
  refine (norm_add_le _ _).trans ((add_le_add (norm_contOperator_sub_le th hω hT u v)
    (norm_dirichletContForce_sub_le th hω hT hΩ_meas hΩI_meas u v)).trans_eq (by ring))
/-- Bundled `LipschitzWith` witness for `dirichletContSumOp`. -/
theorem lipschitzWith_dirichletContSumOp {d : ℕ} {Ω Ω_I : Set (EuclideanSpace ℝ (Fin d))}
    (th : StretchThresholds) {δ : ℝ} {ω : ℝ → ℝ} (hω : IsAdmissibleKernel d δ ω) {T : ℝ}
    (hT : 0 < T) (hΩ_meas : MeasurableSet Ω) (hΩI_meas : MeasurableSet Ω_I) :
    LipschitzWith ((contLipConst d th ω).toNNReal + (contLipConst d th ω).toNNReal)
      (dirichletContSumOp th hω hT hΩ_meas hΩI_meas) :=
  (lipschitzWith_contOperator th hω hT Ω).add
    (lipschitzWith_dirichletContForce th hω hT hΩ_meas hΩI_meas)

/-- Existence and uniqueness of the order-reduced solution
$U \in C^1([0, T], L^\infty(\Omega)^d \times L^\infty(\Omega)^d)$ to the continuous peridynamic
initial-value problem with homogeneous Dirichlet boundary conditions. -/
theorem existsUnique_dirichletContReducedSol {d : ℕ}
    (Ω Ω_I : Set (EuclideanSpace ℝ (Fin d))) (th : StretchThresholds) {δ : ℝ} {ω : ℝ → ℝ}
    (hω : IsAdmissibleKernel d δ ω) {T : ℝ} (hT : 0 < T) {ρ : ℝ} (hρ : 0 < ρ)
    (hΩ_meas : MeasurableSet Ω) (hΩI_meas : MeasurableSet Ω_I)
    (b : C(Set.Icc (0 : ℝ) T, SpatialLp d Ω)) (u₀ v₀ : SpatialLp d Ω) :
    ∃! U : C1Space T (SpatialLp d Ω × SpatialLp d Ω),
      IsReducedMemorySol hT.le ρ (dirichletContSumOp th hω hT hΩ_meas hΩI_meas) b u₀ v₀ U :=
  existsUnique_reducedMemorySol hT hρ
    (lipschitzWith_dirichletContSumOp th hω hT hΩ_meas hΩI_meas) b u₀ v₀

/-- Well-posedness of the continuous second-order peridynamic system with homogeneous Dirichlet
boundary conditions: unique solution $\mathbf{u} \in C^2([0, T], L^\infty(\Omega)^d)$. -/
theorem existsUnique_dirichletContSecondOrderSol {d : ℕ}
    (Ω Ω_I : Set (EuclideanSpace ℝ (Fin d))) (th : StretchThresholds) {δ : ℝ} {ω : ℝ → ℝ}
    (hω : IsAdmissibleKernel d δ ω) {T : ℝ} (hT : 0 < T) {ρ : ℝ} (hρ : 0 < ρ)
    (hΩ_meas : MeasurableSet Ω) (hΩI_meas : MeasurableSet Ω_I)
    (b : C(Set.Icc (0 : ℝ) T, SpatialLp d Ω)) (u₀ v₀ : SpatialLp d Ω) :
    ∃! u : C2Space T (SpatialLp d Ω),
      IsSecondOrderMemorySol hT.le ρ (dirichletContSumOp th hω hT hΩ_meas hΩI_meas) b u₀ v₀ u :=
  existsUnique_secondOrderMemorySol hT hρ
    (lipschitzWith_dirichletContSumOp th hω hT hΩ_meas hΩI_meas) b u₀ v₀

/-- Combined discrete internal + Dirichlet boundary force operator
$\vec{F}_\kappa(\vec{\mathbf{u}}) + \vec{\mathbf{b}}^D_\kappa(\vec{\mathbf{u}})$ on
$L^\infty_{\mathrm{ptw}}([-T, 0], (\mathbb{R}^d)^{I^\kappa})$. -/
noncomputable def dirichletDiscrSumOp {d : ℕ} {T : ℝ} (hT : 0 ≤ T) (th : StretchThresholds)
    (ω : ℝ → ℝ) {Ω Ω_I : Set (EuclideanSpace ℝ (Fin d))} (hΩ_bdd : Bornology.IsBounded Ω)
    (hΩI_bdd : Bornology.IsBounded Ω_I) {κ : ℝ} (hκ : 0 < κ) (o : EuclideanSpace ℝ (Fin d))
    (u : LinftyPtw (Set.Icc (-T) (0 : ℝ)) (DiscrSpace hΩ_bdd hκ o)) : DiscrSpace hΩ_bdd hκ o :=
  discrOperator hT th ω hΩ_bdd hκ o u + dirichletDiscrForce hT th ω hΩ_bdd hΩI_bdd hκ o u
/-- Explicit unfolding formula for `dirichletDiscrSumOp`. -/
theorem dirichletDiscrSumOp_def {d : ℕ} {T : ℝ} (hT : 0 ≤ T) (th : StretchThresholds)
    (ω : ℝ → ℝ) {Ω Ω_I : Set (EuclideanSpace ℝ (Fin d))} (hΩ_bdd : Bornology.IsBounded Ω)
    (hΩI_bdd : Bornology.IsBounded Ω_I) {κ : ℝ} (hκ : 0 < κ) (o : EuclideanSpace ℝ (Fin d))
    (u : LinftyPtw (Set.Icc (-T) (0 : ℝ)) (DiscrSpace hΩ_bdd hκ o)) :
    dirichletDiscrSumOp hT th ω hΩ_bdd hΩI_bdd hκ o u =
      discrOperator hT th ω hΩ_bdd hκ o u + dirichletDiscrForce hT th ω hΩ_bdd hΩI_bdd hκ o u := by
  rfl
/-- Restriction of `dirichletDiscrSumOp` to $C^0([-T, 0], (\mathbb{R}^d)^{I^\kappa})$. -/
noncomputable def dirichletDiscrSumOpC0 {d : ℕ} {T : ℝ} (hT : 0 ≤ T) (th : StretchThresholds)
    (ω : ℝ → ℝ) {Ω Ω_I : Set (EuclideanSpace ℝ (Fin d))} (hΩ_bdd : Bornology.IsBounded Ω)
    (hΩI_bdd : Bornology.IsBounded Ω_I) {κ : ℝ} (hκ : 0 < κ) (o : EuclideanSpace ℝ (Fin d))
    (u : C(Set.Icc (-T) (0 : ℝ), DiscrSpace hΩ_bdd hκ o)) : DiscrSpace hΩ_bdd hκ o :=
  dirichletDiscrSumOp hT th ω hΩ_bdd hΩI_bdd hκ o (LinftyPtw.ofContinuousMapCLM u)
/-- Explicit unfolding formula for `dirichletDiscrSumOpC0`. -/
theorem dirichletDiscrSumOpC0_def {d : ℕ} {T : ℝ} (hT : 0 ≤ T) (th : StretchThresholds)
    (ω : ℝ → ℝ) {Ω Ω_I : Set (EuclideanSpace ℝ (Fin d))} (hΩ_bdd : Bornology.IsBounded Ω)
    (hΩI_bdd : Bornology.IsBounded Ω_I) {κ : ℝ} (hκ : 0 < κ) (o : EuclideanSpace ℝ (Fin d))
    (u : C(Set.Icc (-T) (0 : ℝ), DiscrSpace hΩ_bdd hκ o)) :
    dirichletDiscrSumOpC0 hT th ω hΩ_bdd hΩI_bdd hκ o u = discrOperatorC0 hT th ω hΩ_bdd hκ o u +
        dirichletDiscrForceC0 hT th ω hΩ_bdd hΩI_bdd hκ o u := by
  rw [dirichletDiscrSumOpC0, dirichletDiscrSumOp_def, discrOperatorC0_def,
    dirichletDiscrForceC0_def]
/-- At the zero history, `dirichletDiscrSumOp` vanishes. -/
@[simp] theorem dirichletDiscrSumOp_zero {d : ℕ} {T : ℝ} (hT : 0 ≤ T) (th : StretchThresholds)
    (ω : ℝ → ℝ) {Ω Ω_I : Set (EuclideanSpace ℝ (Fin d))} (hΩ_bdd : Bornology.IsBounded Ω)
    (hΩI_bdd : Bornology.IsBounded Ω_I) {κ : ℝ} (hκ : 0 < κ) (o : EuclideanSpace ℝ (Fin d)) :
    dirichletDiscrSumOp hT th ω hΩ_bdd hΩI_bdd hκ o 0 = 0 := by simp [dirichletDiscrSumOp]
/-- At the zero continuous history, `dirichletDiscrSumOpC0` vanishes. -/
@[simp] theorem dirichletDiscrSumOpC0_zero {d : ℕ} {T : ℝ} (hT : 0 ≤ T) (th : StretchThresholds)
    (ω : ℝ → ℝ) {Ω Ω_I : Set (EuclideanSpace ℝ (Fin d))} (hΩ_bdd : Bornology.IsBounded Ω)
    (hΩI_bdd : Bornology.IsBounded Ω_I) {κ : ℝ} (hκ : 0 < κ) (o : EuclideanSpace ℝ (Fin d)) :
    dirichletDiscrSumOpC0 hT th ω hΩ_bdd hΩI_bdd hκ o 0 = 0 := by
  rw [dirichletDiscrSumOpC0_def, discrOperatorC0_def, map_zero, discrOperator_zero,
    dirichletDiscrForceC0_zero, add_zero]
/-- Global Lipschitz difference estimate for `dirichletDiscrSumOp`. -/
theorem norm_dirichletDiscrSumOp_sub_le {d : ℕ} {T δ κ : ℝ} (hT : 0 ≤ T)
    (th : StretchThresholds) {ω : ℝ → ℝ} (hω : IsMonotoneKernel d δ ω)
    {Ω Ω_I : Set (EuclideanSpace ℝ (Fin d))} (hΩ_meas : MeasurableSet Ω)
    (hΩI_meas : MeasurableSet Ω_I) (hΩ_bdd : Bornology.IsBounded Ω)
    (hΩI_bdd : Bornology.IsBounded Ω_I) (hκ : 0 < κ) (o : EuclideanSpace ℝ (Fin d))
    (u v : LinftyPtw (Set.Icc (-T) (0 : ℝ)) (DiscrSpace hΩ_bdd hκ o)) :
    ‖dirichletDiscrSumOp hT th ω hΩ_bdd hΩI_bdd hκ o u -
        dirichletDiscrSumOp hT th ω hΩ_bdd hΩI_bdd hκ o v‖ ≤
      (2 * discrLipConst d th (discrKernelBound d ω)) * ‖u - v‖ := by
  rw [dirichletDiscrSumOp_def, dirichletDiscrSumOp_def, add_sub_add_comm]
  refine (norm_add_le _ _).trans ((add_le_add
    (norm_discrOperator_sub_le hT th hω hΩ_meas hΩ_bdd hκ o u v)
    (norm_dirichletDiscrForce_sub_le hT th hω hΩI_meas hΩ_bdd hΩI_bdd hκ o u v)).trans_eq (by ring))
/-- Bundled `LipschitzWith` witness for `dirichletDiscrSumOp`. -/
theorem lipschitzWith_dirichletDiscrSumOp {d : ℕ} {T δ κ : ℝ} (hT : 0 ≤ T)
    (th : StretchThresholds) {ω : ℝ → ℝ} (hω : IsMonotoneKernel d δ ω)
    {Ω Ω_I : Set (EuclideanSpace ℝ (Fin d))} (hΩ_meas : MeasurableSet Ω)
    (hΩI_meas : MeasurableSet Ω_I) (hΩ_bdd : Bornology.IsBounded Ω)
    (hΩI_bdd : Bornology.IsBounded Ω_I) (hκ : 0 < κ) (o : EuclideanSpace ℝ (Fin d)) :
    LipschitzWith ⟨2 * discrLipConst d th (discrKernelBound d ω), mul_nonneg zero_le_two
        (discrLipConst_nonneg d th (discrKernelBound_nonneg d hω.toIsKernelIntegrable))⟩
      (dirichletDiscrSumOp hT th ω hΩ_bdd hΩI_bdd hκ o) :=
  lipschitzWith_iff_dist_le_mul.mpr fun u v ↦ by
    rw [dist_eq_norm, dist_eq_norm]
    exact norm_dirichletDiscrSumOp_sub_le hT th hω hΩ_meas hΩI_meas hΩ_bdd hΩI_bdd hκ o u v
/-- Bundled `LipschitzWith` witness for `dirichletDiscrSumOpC0`. -/
theorem lipschitzWith_dirichletDiscrSumOpC0 {d : ℕ} {T δ κ : ℝ} (hT : 0 ≤ T)
    (th : StretchThresholds) {ω : ℝ → ℝ} (hω : IsMonotoneKernel d δ ω)
    {Ω Ω_I : Set (EuclideanSpace ℝ (Fin d))} (hΩ_meas : MeasurableSet Ω)
    (hΩI_meas : MeasurableSet Ω_I) (hΩ_bdd : Bornology.IsBounded Ω)
    (hΩI_bdd : Bornology.IsBounded Ω_I) (hκ : 0 < κ) (o : EuclideanSpace ℝ (Fin d)) :
    LipschitzWith ⟨2 * discrLipConst d th (discrKernelBound d ω), mul_nonneg zero_le_two
        (discrLipConst_nonneg d th (discrKernelBound_nonneg d hω.toIsKernelIntegrable))⟩
      (dirichletDiscrSumOpC0 hT th ω hΩ_bdd hΩI_bdd hκ o) :=
  lipschitzWith_iff_dist_le_mul.mpr fun u v ↦ by
    rw [dist_eq_norm, dist_eq_norm, dirichletDiscrSumOpC0, dirichletDiscrSumOpC0]
    refine (norm_dirichletDiscrSumOp_sub_le hT th hω hΩ_meas hΩI_meas hΩ_bdd hΩI_bdd hκ o
      _ _).trans_eq ?_
    rw [← map_sub, LinftyPtw.norm_ofContinuousMapCLM]; rfl

/-- Existence and uniqueness of a $C^1$ solution to the order-reduced semi-discrete problem
with homogeneous Dirichlet boundary conditions. -/
theorem existsUnique_dirichletSemiDiscreteReducedSol {d : ℕ} {T δ κ : ℝ} (hT : 0 < T)
    {ρ : ℝ} (hρ : 0 < ρ) (th : StretchThresholds) {ω : ℝ → ℝ}
    (hω : IsMonotoneKernel d δ ω) {Ω Ω_I : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ_meas : MeasurableSet Ω) (hΩI_meas : MeasurableSet Ω_I)
    (hΩ_bdd : Bornology.IsBounded Ω) (hΩI_bdd : Bornology.IsBounded Ω_I) (hκ : 0 < κ)
    (o : EuclideanSpace ℝ (Fin d)) (b : C(Set.Icc (0 : ℝ) T, DiscrSpace hΩ_bdd hκ o))
    (u₀ v₀ : DiscrSpace hΩ_bdd hκ o) :
    ∃! U : C1Space T (DiscrSpace hΩ_bdd hκ o × DiscrSpace hΩ_bdd hκ o), IsReducedMemorySol hT.le ρ
        (dirichletDiscrSumOpC0 hT.le th ω hΩ_bdd hΩI_bdd hκ o) b u₀ v₀ U :=
  existsUnique_reducedMemorySol hT hρ
    (lipschitzWith_dirichletDiscrSumOpC0 hT.le th hω hΩ_meas hΩI_meas hΩ_bdd hΩI_bdd hκ o) b u₀ v₀

/-- Existence and uniqueness of a $C^2$ solution to the second-order semi-discrete system
with homogeneous Dirichlet boundary conditions. -/
theorem existsUnique_dirichletSemiDiscreteSol {d : ℕ} {T δ κ : ℝ} (hT : 0 < T)
    {ρ : ℝ} (hρ : 0 < ρ) (th : StretchThresholds) {ω : ℝ → ℝ}
    (hω : IsMonotoneKernel d δ ω) {Ω Ω_I : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ_meas : MeasurableSet Ω) (hΩI_meas : MeasurableSet Ω_I)
    (hΩ_bdd : Bornology.IsBounded Ω) (hΩI_bdd : Bornology.IsBounded Ω_I) (hκ : 0 < κ)
    (o : EuclideanSpace ℝ (Fin d)) (b : C(Set.Icc (0 : ℝ) T, DiscrSpace hΩ_bdd hκ o))
    (u₀ v₀ : DiscrSpace hΩ_bdd hκ o) :
    ∃! u : C2Space T (DiscrSpace hΩ_bdd hκ o), IsSecondOrderMemorySol hT.le ρ
        (dirichletDiscrSumOpC0 hT.le th ω hΩ_bdd hΩI_bdd hκ o) b u₀ v₀ u :=
  existsUnique_secondOrderMemorySol hT hρ
    (lipschitzWith_dirichletDiscrSumOpC0 hT.le th hω hΩ_meas hΩI_meas hΩ_bdd hΩI_bdd hκ o) b u₀ v₀

/-- Uniform a-priori $C^0$ bound for unit-density semi-discrete solutions with homogeneous
Dirichlet boundary conditions across mesh refinements. -/
theorem dirichletSemiDiscrete_norm_le {d : ℕ} {T δ : ℝ} (hT : 0 < T)
    (th : StretchThresholds) {ω : ℝ → ℝ} (hω : IsMonotoneKernel d δ ω)
    {Ω Ω_I : Set (EuclideanSpace ℝ (Fin d))} (hΩ_meas : MeasurableSet Ω)
    (hΩI_meas : MeasurableSet Ω_I) (hΩ_bdd : Bornology.IsBounded Ω)
    (hΩI_bdd : Bornology.IsBounded Ω_I) {κ_seq : ℕ → ℝ} (hκ_seq : ∀ n, 0 < κ_seq n)
    (o_seq : ℕ → EuclideanSpace ℝ (Fin d)) (u₀ v₀ : ∀ n, DiscrSpace hΩ_bdd (hκ_seq n) (o_seq n))
    (b : ∀ n, C(Set.Icc (0 : ℝ) T, DiscrSpace hΩ_bdd (hκ_seq n) (o_seq n)))
    (hbdd : BddAbove (Set.range fun n : ℕ ↦ ‖u₀ n‖ + ‖v₀ n‖ + ‖b n‖)) (U : ∀ n, C1Space T
      (DiscrSpace hΩ_bdd (hκ_seq n) (o_seq n) × DiscrSpace hΩ_bdd (hκ_seq n) (o_seq n)))
    (hU : ∀ n, IsReducedMemorySol hT.le 1
      (dirichletDiscrSumOpC0 hT.le th ω hΩ_bdd hΩI_bdd (hκ_seq n) (o_seq n))
      (b n) (u₀ n) (v₀ n) (U n))
    (n : ℕ) (t : Set.Icc (0 : ℝ) T) :
    ‖U n t‖ ≤ semiDiscreteInputSup hΩ_bdd hκ_seq o_seq u₀ v₀ b * (1 + T) *
      Real.exp (max 1 (2 * discrLipConst d th (discrKernelBound d ω)) * T) := by
  rw [semiDiscreteInputSup_def]
  exact (hU n).norm_le hT (lipschitzWith_dirichletDiscrSumOpC0 hT.le th hω hΩ_meas hΩI_meas
    hΩ_bdd hΩI_bdd (hκ_seq n) (o_seq n)) (dirichletDiscrSumOpC0_zero hT.le th ω hΩ_bdd hΩI_bdd
    (hκ_seq n) (o_seq n)) (le_csSup hbdd ⟨n, rfl⟩) t

/-- Uniform time-Lipschitz bound for unit-density semi-discrete solutions with homogeneous
Dirichlet boundary conditions across mesh refinements. -/
theorem dirichletSemiDiscrete_norm_sub_le {d : ℕ} {T δ : ℝ} (hT : 0 < T)
    (th : StretchThresholds) {ω : ℝ → ℝ} (hω : IsMonotoneKernel d δ ω)
    {Ω Ω_I : Set (EuclideanSpace ℝ (Fin d))} (hΩ_meas : MeasurableSet Ω)
    (hΩI_meas : MeasurableSet Ω_I) (hΩ_bdd : Bornology.IsBounded Ω)
    (hΩI_bdd : Bornology.IsBounded Ω_I) {κ_seq : ℕ → ℝ} (hκ_seq : ∀ n, 0 < κ_seq n)
    (o_seq : ℕ → EuclideanSpace ℝ (Fin d)) (u₀ v₀ : ∀ n, DiscrSpace hΩ_bdd (hκ_seq n) (o_seq n))
    (b : ∀ n, C(Set.Icc (0 : ℝ) T, DiscrSpace hΩ_bdd (hκ_seq n) (o_seq n)))
    (hbdd : BddAbove (Set.range fun n : ℕ ↦ ‖u₀ n‖ + ‖v₀ n‖ + ‖b n‖)) (U : ∀ n, C1Space T
      (DiscrSpace hΩ_bdd (hκ_seq n) (o_seq n) × DiscrSpace hΩ_bdd (hκ_seq n) (o_seq n)))
    (hU : ∀ n, IsReducedMemorySol hT.le 1
      (dirichletDiscrSumOpC0 hT.le th ω hΩ_bdd hΩI_bdd (hκ_seq n) (o_seq n))
      (b n) (u₀ n) (v₀ n) (U n))
    (n : ℕ) (t t' : Set.Icc (0 : ℝ) T) :
    ‖U n t - U n t'‖ ≤ (max 1 (2 * discrLipConst d th (discrKernelBound d ω)) *
          (semiDiscreteInputSup hΩ_bdd hκ_seq o_seq u₀ v₀ b * (1 + T) *
            Real.exp (max 1 (2 * discrLipConst d th (discrKernelBound d ω)) * T)) +
        semiDiscreteInputSup hΩ_bdd hκ_seq o_seq u₀ v₀ b) * |t.1 - t'.1| := by
  rw [semiDiscreteInputSup_def]
  exact (hU n).norm_sub_le hT (lipschitzWith_dirichletDiscrSumOpC0 hT.le th hω hΩ_meas hΩI_meas
    hΩ_bdd hΩI_bdd (hκ_seq n) (o_seq n)) (dirichletDiscrSumOpC0_zero hT.le th ω hΩ_bdd hΩI_bdd
    (hκ_seq n) (o_seq n)) (le_csSup hbdd ⟨n, rfl⟩) t t'

end WellPosednessDirichlet

/-! ### 3. Proposition 7.2: Convergence of the Discretization of the Dirichlet Force -/

section Prop72

/-- Lipschitz feedback constant $\beta^D = L_F$ in the semi-discrete Dirichlet force error bound
(Proposition 7.2). -/
noncomputable def dirichletRhsBeta (d : ℕ) (th : StretchThresholds) (ω : ℝ → ℝ) : ℝ :=
  contLipConst d th ω
/-- Explicit formula for `dirichletRhsBeta`. -/
theorem dirichletRhsBeta_def (d : ℕ) (th : StretchThresholds) (ω : ℝ → ℝ) :
    dirichletRhsBeta d th ω = contLipConst d th ω := by rfl
/-- Non-negativity of `dirichletRhsBeta` for any integrable kernel $\omega$. -/
theorem dirichletRhsBeta_nonneg {d : ℕ} (th : StretchThresholds) {ω : ℝ → ℝ}
    (hω : IsKernelIntegrable d ω) : 0 ≤ dirichletRhsBeta d th ω :=
  contLipConst_nonneg th hω

/-- Linear-in-$\kappa$ constant $C_\alpha^D$ in the Dirichlet force discretization error bound
(Proposition 7.2). -/
noncomputable def dirichletRhsAlphaConst (d : ℕ) (th : StretchThresholds) (ω : ℝ → ℝ) : ℝ :=
  forceScalarMax th * discrWeightErrConst d ω +
    (2 * forceScalarMax th * Real.sqrt d + (constitutiveLipConst th * Real.sqrt d * (th.sPos1 + 2) +
      forceScalarMax th * constitutiveLipConst th * Real.sqrt d * (th.sPos1 + 2) +
      forceScalarMax th * (2 * Real.sqrt d / (th.sNeg1 + 1)))) * kernelConstL d ω
/-- Explicit formula for `dirichletRhsAlphaConst`. -/
theorem dirichletRhsAlphaConst_def (d : ℕ) (th : StretchThresholds) (ω : ℝ → ℝ) :
    dirichletRhsAlphaConst d th ω = forceScalarMax th * discrWeightErrConst d ω +
      (2 * forceScalarMax th * Real.sqrt d + (constitutiveLipConst th * Real.sqrt d *
        (th.sPos1 + 2) + forceScalarMax th * constitutiveLipConst th * Real.sqrt d *
        (th.sPos1 + 2) + forceScalarMax th * (2 * Real.sqrt d / (th.sNeg1 + 1)))) *
        kernelConstL d ω := by rfl
/-- Non-negativity of `dirichletRhsAlphaConst` for any integrable kernel $\omega$. -/
theorem dirichletRhsAlphaConst_nonneg {d : ℕ} (th : StretchThresholds) {ω : ℝ → ℝ}
    (hω : IsKernelIntegrable d ω) : 0 ≤ dirichletRhsAlphaConst d th ω := by
  have := constitutiveLipConst_pos th; have := forceScalarMax_pos th
  have := th.sNeg1_add_one_pos; have := th.sPos1_add_two_pos; have := kernelConstL_nonneg hω
  have := discrWeightErrConst_nonneg d hω; dsimp [dirichletRhsAlphaConst]; positivity

/-- Spatial consistency term $\alpha_\kappa^D = C_\alpha^D \kappa$ in Proposition 7.2. -/
noncomputable def dirichletRhsAlpha (d : ℕ) (th : StretchThresholds) (ω : ℝ → ℝ) (κ : ℝ) : ℝ :=
  dirichletRhsAlphaConst d th ω * κ
/-- Explicit formula for `dirichletRhsAlpha`. -/
theorem dirichletRhsAlpha_def (d : ℕ) (th : StretchThresholds) (ω : ℝ → ℝ) (κ : ℝ) :
    dirichletRhsAlpha d th ω κ = dirichletRhsAlphaConst d th ω * κ := by rfl
/-- Non-negativity of `dirichletRhsAlpha d th ω κ` for $\kappa \ge 0$. -/
theorem dirichletRhsAlpha_nonneg {d : ℕ} (th : StretchThresholds) {ω : ℝ → ℝ}
    (hω : IsKernelIntegrable d ω) {κ : ℝ} (hκ : 0 ≤ κ) : 0 ≤ dirichletRhsAlpha d th ω κ :=
  mul_nonneg (dirichletRhsAlphaConst_nonneg th hω) hκ
/-- Vanishing $\alpha_\kappa^D \to 0$ as $\kappa \to 0^+$ (Proposition 7.2). -/
theorem tendsto_dirichletRhsAlpha (d : ℕ) (th : StretchThresholds) (ω : ℝ → ℝ) :
    Tendsto (dirichletRhsAlpha d th ω) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  rw [funext (dirichletRhsAlpha_def d th ω)]
  exact ((continuous_const.mul continuous_id).tendsto 0).mono_left nhdsWithin_le_nhds |>.trans_eq
    (by simp)
/-- Linear asymptotic rate $\alpha_\kappa^D = O(\kappa)$ as $\kappa \to 0^+$ (Proposition 7.2). -/
theorem isBigO_dirichletRhsAlpha (d : ℕ) (th : StretchThresholds) (ω : ℝ → ℝ) :
    dirichletRhsAlpha d th ω =O[nhdsWithin 0 (Set.Ioi 0)] id := by
  rw [funext (dirichletRhsAlpha_def d th ω)]; exact (isBigO_refl id _).const_mul_left _

private theorem sum_setIntegral_dirichlet_abs_kernel_sub_le {d : ℕ} (hd : 2 ≤ d) {δ : ℝ}
    {ω : ℝ → ℝ} (hω : IsMonotoneKernel d δ ω) {Ω Ω_I : Set (EuclideanSpace ℝ (Fin d))}
    (hΩI_meas : MeasurableSet Ω_I) (hΩ_bdd : Bornology.IsBounded Ω)
    (hΩI_bdd : Bornology.IsBounded Ω_I) {κ : ℝ} (hκ : 0 < κ) (o : EuclideanSpace ℝ (Fin d))
    (i : ActiveIndex hΩ_bdd hκ o) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ gridElem Ω κ o i.1) :
    ∑ j ∈ Finset.univ.filter (fun j : ActiveIndex hΩI_bdd hκ o ↦ j.1 ≠ i.1),
        ∫ x' in gridElem Ω_I κ o j.1, |ω ‖gridCenter κ o j.1 - gridCenter κ o i.1‖ - ω ‖x' - x‖| ≤
      discrWeightErr d ω κ := by
  have : NeZero d := ⟨by omega⟩; set s := Real.sqrt d * κ
  have hs_pos : 0 < s := mul_pos (Real.sqrt_pos.mpr (by positivity)) hκ
  set Ext : Set (EuclideanSpace ℝ (Fin d)) := {x' | 2 * s ≤ ‖x' - x‖}
  set Int : Set (EuclideanSpace ℝ (Fin d)) := Metric.ball x (2 * s)
  have hExt_meas : MeasurableSet Ext := measurableSet_Ici.preimage
    (continuous_norm.comp (continuous_id.sub continuous_const)).measurable
  have hshell_spec : IntegrableOn (fun x' ↦ ω (‖x' - x‖ - s) - ω (‖x' - x‖ + s)) Ext ∧
      (∫ x' in Ext, ω (‖x' - x‖ - s) - ω (‖x' - x‖ + s)) ≤
        3 * (2 : ℝ) ^ (d - 1) * s * kernelConstL d ω := by
    let Sh : Set (EuclideanSpace ℝ (Fin d)) := {ζ | 2 * s ≤ ‖ζ‖}
    have hSh : MeasurableSet Sh := measurableSet_Ici.preimage continuous_norm.measurable
    have hExt_eq : Ext = (fun x' : EuclideanSpace ℝ (Fin d) ↦ x' - x) ⁻¹' Sh := rfl
    have hind : ((fun x' : EuclideanSpace ℝ (Fin d) ↦ x' - x) ⁻¹' Sh).indicator
        (fun x' ↦ ω (‖x' - x‖ - s) - ω (‖x' - x‖ + s)) =
        fun x' ↦ (Sh.indicator fun ζ ↦ ω (‖ζ‖ - s) - ω (‖ζ‖ + s)) (x' - x) := by
      ext x'; by_cases hx' : x' - x ∈ Sh <;> simp [hx']
    refine ⟨?_, ?_⟩
    · rw [hExt_eq, ← integrable_indicator_iff (hSh.preimage (measurable_sub_const x)), hind]
      simpa only [Function.comp_def, MeasurableEquiv.coe_addRight, ← sub_eq_add_neg] using
        ((measurePreserving_add_right volume (-x)).integrable_comp_emb
          (MeasurableEquiv.addRight (-x)).measurableEmbedding
          (g := Sh.indicator fun ζ ↦ ω (‖ζ‖ - s) - ω (‖ζ‖ + s))).mpr
          ((integrable_indicator_iff hSh).mpr (integrableOn_shell_kernel_sub hd hω hs_pos))
    · rw [hExt_eq, ← integral_indicator (hSh.preimage (measurable_sub_const x)), hind]
      have hcomp : (∫ x', (Sh.indicator fun ζ ↦ ω (‖ζ‖ - s) - ω (‖ζ‖ + s)) (x' - x)) =
          ∫ ζ, Sh.indicator (fun ζ ↦ ω (‖ζ‖ - s) - ω (‖ζ‖ + s)) ζ := by
        simpa only [MeasurableEquiv.coe_addRight, ← sub_eq_add_neg] using
          (measurePreserving_add_right (volume : Measure (EuclideanSpace ℝ (Fin d)))
            (-x)).integral_comp'
            (f := MeasurableEquiv.addRight (-x)) (Sh.indicator fun ζ ↦ ω (‖ζ‖ - s) - ω (‖ζ‖ + s))
      rw [hcomp, integral_indicator hSh]; exact setIntegral_shell_kernel_sub_le hd hω hs_pos
  obtain ⟨hshell_int, hshell_le⟩ := hshell_spec
  have hball_int := integrableOn_ball_center_kernel hω.toIsKernelIntegrable x (2 * s)
  let S := Finset.univ.filter (fun j : ActiveIndex hΩI_bdd hκ o ↦ j.1 ≠ i.1)
  have hj_le : ∀ j ∈ S, (∫ x' in gridElem Ω_I κ o j.1,
        |ω ‖gridCenter κ o j.1 - gridCenter κ o i.1‖ - ω ‖x' - x‖|) ≤
      (∫ x' in gridElem Ω_I κ o j.1 ∩ Ext, ω (‖x' - x‖ - s) - ω (‖x' - x‖ + s)) +
        ((∫ x' in gridElem Ω_I κ o j.1 ∩ Int, ω ‖x' - x‖) + (2 * s) *
          ∫ x' in gridElem Ω_I κ o j.1,
            ω ‖gridCenter κ o j.1 - gridCenter κ o i.1‖ / ‖x' - x‖) := by
    intro j hj; have hne : j.1 ≠ i.1 := (Finset.mem_filter.mp hj).2
    have hOj_meas := measurableSet_gridElem hΩI_meas κ o j.1
    set l := ‖gridCenter κ o j.1 - gridCenter κ o i.1‖
    have hl_pos : 0 < l := hκ.trans_le (norm_gridCenter_ge_of_ne hκ o hne.symm)
    have hωl_nn := hω.nonneg l hl_pos
    have hfg_meas : Measurable (fun x' : EuclideanSpace ℝ (Fin d) ↦ |ω l - ω ‖x' - x‖|) :=
      continuous_abs.measurable.comp (measurable_const.sub (hω.measurable.comp
        (continuous_norm.comp (continuous_id.sub continuous_const)).measurable))
    have hExt_pt : ∀ᵐ x' ∂volume.restrict (gridElem Ω_I κ o j.1 ∩ Ext),
        |ω l - ω ‖x' - x‖| ≤ ω (‖x' - x‖ - s) - ω (‖x' - x‖ + s) := by
      filter_upwards [ae_restrict_mem (hOj_meas.inter hExt_meas)] with x' ⟨hx', hxExt⟩
      have hdist_le : |l - ‖x' - x‖| ≤ s :=
        (abs_norm_sub_norm_le _ _).trans ((by rw [show (gridCenter κ o j.1 - gridCenter κ o i.1) -
          (x' - x) = WithLp.toLp 2 (WithLp.ofLp (gridCenter κ o j.1 - gridCenter κ o i.1 - x' +
            x)) by ext m; simp; ring] :
          ‖(gridCenter κ o j.1 - gridCenter κ o i.1) - (x' - x)‖ =
            ‖WithLp.toLp 2 (WithLp.ofLp (gridCenter κ o j.1 - gridCenter κ o i.1 - x' + x))‖) ▸
          (norm_toLp_le _).trans (mul_le_mul_of_nonneg_left (norm_ofLp_gridCenter_sub_le hκ
            (gridElem_def Ω κ o i.1 ▸ hx).2 (gridElem_def Ω_I κ o j.1 ▸ hx').2)
            (Real.sqrt_nonneg d)))
      exact hω.abs_sub_le_shell hs_pos hxExt hdist_le
    have hfg_Ext : IntegrableOn (fun x' ↦ |ω l - ω ‖x' - x‖|) (gridElem Ω_I κ o j.1 ∩ Ext) :=
      (hshell_int.mono_set Set.inter_subset_right).mono' hfg_meas.aestronglyMeasurable.restrict
        (hExt_pt.mono fun _ h ↦ by rwa [Real.norm_eq_abs, abs_abs])
    have hdiv_int : IntegrableOn (fun x' ↦ (2 * s) * (ω l / ‖x' - x‖))
        (gridElem Ω_I κ o j.1 ∩ Int) :=
      IntegrableOn.congr_fun (((integrableOn_ball_inv_norm hd x (2 * s)).mono_set
        Set.inter_subset_right).const_mul (ω l) |>.const_mul (2 * s))
        (fun _ _ ↦ by simp only [div_eq_mul_inv, mul_assoc]) (hOj_meas.inter measurableSet_ball)
    have hinv_full : IntegrableOn (fun x' ↦ (2 * s) * (ω l / ‖x' - x‖))
        (gridElem Ω_I κ o j.1) :=
      IntegrableOn.congr_fun (((integrableOn_ball_inv_norm hd x (Real.sqrt d * κ + l + 1)).mono_set
        fun y hy ↦ by
          rw [Metric.mem_ball, dist_eq_norm]
          linarith [norm_sub_le_sqrt_mul_add_gridCenter hκ (gridElem_def Ω κ o i.1 ▸ hx).2
            (gridElem_def Ω_I κ o j.1 ▸ hy).2]).const_mul (ω l) |>.const_mul (2 * s))
        (fun _ _ ↦ by simp only [div_eq_mul_inv, mul_assoc]) hOj_meas
    have hInt_pt : ∀ᵐ x' ∂volume.restrict (gridElem Ω_I κ o j.1 ∩ Int),
        |ω l - ω ‖x' - x‖| ≤ ω ‖x' - x‖ + (2 * s) * (ω l / ‖x' - x‖) := by
      filter_upwards [ae_restrict_mem (hOj_meas.inter measurableSet_ball)] with x' ⟨hx', hxInt⟩
      have hdist_pos : 0 < ‖x' - x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr fun h ↦
        Set.disjoint_left.mp (pairwise_disjoint_gridCube hκ o hne.symm)
          (gridElem_def Ω κ o i.1 ▸ hx).2 (h ▸ (gridElem_def Ω_I κ o j.1 ▸ hx').2))
      have hdist_lt : ‖x' - x‖ < 2 * s := by simpa [Int, Metric.mem_ball, dist_eq_norm] using hxInt
      have hωl_le : ω l ≤ (2 * s) * (ω l / ‖x' - x‖) := by
        rw [div_eq_mul_inv, mul_left_comm]
        exact le_mul_of_one_le_right hωl_nn ((one_le_div hdist_pos).mpr hdist_lt.le)
      exact (abs_sub _ _).trans (by
        rw [abs_of_nonneg hωl_nn, abs_of_nonneg (hω.nonneg _ hdist_pos)]; linarith)
    have hfg_Int : IntegrableOn (fun x' ↦ |ω l - ω ‖x' - x‖|) (gridElem Ω_I κ o j.1 ∩ Int) :=
      ((hball_int.mono_set Set.inter_subset_right).add hdiv_int).mono'
        hfg_meas.aestronglyMeasurable.restrict
        (hInt_pt.mono fun _ h ↦ by simpa [Real.norm_eq_abs, abs_abs] using h)
    have hInt_sdiff : gridElem Ω_I κ o j.1 \ Int = gridElem Ω_I κ o j.1 ∩ Ext := by
      rw [Set.sdiff_eq]; ext y; simp [Int, Ext, Metric.mem_ball, dist_eq_norm]
    have hfg_full : IntegrableOn (fun x' ↦ |ω l - ω ‖x' - x‖|) (gridElem Ω_I κ o j.1) := by
      rw [← Set.inter_union_sdiff (gridElem Ω_I κ o j.1) Int, hInt_sdiff]
      exact hfg_Int.union hfg_Ext
    have hsplit_j := (integral_inter_add_sdiff (s := gridElem Ω_I κ o j.1) (t := Int)
      measurableSet_ball hfg_full).symm
    rw [hInt_sdiff] at hsplit_j
    have hExt_le := integral_mono_ae hfg_Ext (hshell_int.mono_set Set.inter_subset_right) hExt_pt
    have h1 := (integral_mono_ae hfg_Int ((hball_int.mono_set Set.inter_subset_right).add hdiv_int)
      hInt_pt).trans_eq (integral_add (hball_int.mono_set Set.inter_subset_right) hdiv_int)
    have h2 : (∫ x' in gridElem Ω_I κ o j.1 ∩ Int, (2 * s) * (ω l / ‖x' - x‖)) ≤
        (2 * s) * ∫ x' in gridElem Ω_I κ o j.1, ω l / ‖x' - x‖ := by
      rw [← integral_const_mul]
      exact setIntegral_mono_set hinv_full (Eventually.of_forall fun _ ↦
        mul_nonneg (by positivity) (div_nonneg hωl_nn (norm_nonneg _)))
        Set.inter_subset_left.eventuallySubset
    linarith
  have hsum_sub : ∀ (A : Set (EuclideanSpace ℝ (Fin d))) (f : EuclideanSpace ℝ (Fin d) → ℝ),
      MeasurableSet A → IntegrableOn f A → (∀ᵐ x' ∂volume.restrict A, 0 ≤ f x') →
      (∑ j ∈ S, ∫ x' in gridElem Ω_I κ o j.1 ∩ A, f x') ≤ ∫ x' in A, f x' := by
    intro A f hA hf hf_nn
    rw [sum_filter_ne_activeIndex hΩI_bdd hκ o i.1
        (fun j ↦ ∫ x' in gridElem Ω_I κ o j ∩ A, f x'),
      ← integral_biUnion_finset _ (fun j _ ↦ (measurableSet_gridElem hΩI_meas κ o j).inter hA)
        (fun j _ k _ hjk ↦ (pairwise_disjoint_gridElem Ω_I hκ o hjk).mono
          Set.inter_subset_left Set.inter_subset_left)
        (fun _ _ ↦ hf.mono_set Set.inter_subset_right)]
    exact setIntegral_mono_set hf hf_nn
      (Eventually.of_forall (Set.iUnion₂_subset fun _ _ ↦ Set.inter_subset_right))
  have hsum_Ext := (hsum_sub Ext _ hExt_meas hshell_int (by
    filter_upwards [ae_restrict_mem hExt_meas] with x' (hxExt : 2 * s ≤ ‖x' - x‖)
    exact sub_nonneg.mpr (hω.antitoneOn (mem_Ioi.mpr (by linarith))
      (mem_Ioi.mpr (by linarith)) (by linarith)))).trans hshell_le
  have hsum_Int := (hsum_sub Int _ measurableSet_ball hball_int (by
    filter_upwards [ae_restrict_of_ae (ae_iff.mpr (by simp) : ∀ᵐ x' ∂volume, x' ≠ x)] with _ hx'
    exact hω.nonneg _ (norm_pos_iff.mpr (sub_ne_zero.mpr hx')))).trans
    (setIntegral_ball_center_kernel_le hω.toIsKernelIntegrable x (by positivity))
  have hsum_div : (∑ j ∈ S,
      ∫ x' in gridElem Ω_I κ o j.1, ω ‖gridCenter κ o j.1 - gridCenter κ o i.1‖ / ‖x' - x‖) ≤
      discrKernelBound d ω := by
    have hmul :=
      sum_setIntegral_dirichlet_kernel_div_norm_mul_le hω hΩI_meas hΩ_bdd hΩI_bdd hκ o i hx
    exact (le_mul_of_one_le_left hmul.1 (by linarith [Real.sqrt_nonneg d])).trans hmul.2
  have h_pt : (∑ j ∈ S, ∫ x' in gridElem Ω_I κ o j.1,
        |ω ‖gridCenter κ o j.1 - gridCenter κ o i.1‖ - ω ‖x' - x‖|) ≤
      (∑ j ∈ S, ∫ x' in gridElem Ω_I κ o j.1 ∩ Ext, ω (‖x' - x‖ - s) - ω (‖x' - x‖ + s)) +
        ((∑ j ∈ S, ∫ x' in gridElem Ω_I κ o j.1 ∩ Int, ω ‖x' - x‖) + (2 * s) *
          ∑ j ∈ S, ∫ x' in gridElem Ω_I κ o j.1,
            ω ‖gridCenter κ o j.1 - gridCenter κ o i.1‖ / ‖x' - x‖) := by
    refine (Finset.sum_le_sum hj_le).trans_eq ?_; simp only [Finset.sum_add_distrib]
    rw [← Finset.mul_sum]
  refine h_pt.trans ((add_le_add hsum_Ext (add_le_add hsum_Int
    (mul_le_mul_of_nonneg_left hsum_div (by positivity)))).trans ?_)
  have hdb := discrKernelBound_nonneg d hω.toIsKernelIntegrable
  rw [discrWeightErr_def, discrWeightErrConst_def]; dsimp [s]
  nlinarith [mul_nonneg (Real.sqrt_nonneg d) hκ.le, hdb]

private theorem abs_min_jointHistStretch_sub_dirichlet_le {T : ℝ} (hT : 0 < T) {d : ℕ}
    {Ω Ω_I : Set (EuclideanSpace ℝ (Fin d))} (hΩ_meas : MeasurableSet Ω)
    (hΩI_meas : MeasurableSet Ω_I) (hdisj : Disjoint Ω Ω_I) (th : StretchThresholds)
    (u : C(Set.Icc (-T) (0 : ℝ), SpatialLp d Ω))
    {hΩ_bdd : Bornology.IsBounded Ω} {hΩI_bdd : Bornology.IsBounded Ω_I}
    {κ : ℝ} {hκ : 0 < κ} {o : EuclideanSpace ℝ (Fin d)}
    (u_vec : C(Set.Icc (-T) (0 : ℝ), DiscrSpace hΩ_bdd hκ o))
    {i : ActiveIndex hΩ_bdd hκ o} {j : ActiveIndex hΩI_bdd hκ o} (hne : j.1 ≠ i.1) :
    ∀ᵐ x ∂volume.restrict (gridElem Ω κ o i.1), ∀ᵐ x' ∂volume.restrict (gridElem Ω_I κ o j.1),
        |min (jointHistStretch (dirichletExtC0 hΩ_meas hΩI_meas T u) x' x) th.sPos1 -
            min (discrDirichletSupStretch (LinftyPtw.ofContinuousMapCLM u_vec) i j) th.sPos1| ≤
          (Real.sqrt d / ‖x' - x‖) * (2 * ‖embedOpC0Hist hΩ_meas hΩ_bdd hκ o T u_vec - u‖ +
              (th.sPos1 + 2) *
                ‖WithLp.ofLp (gridCenter κ o j.1 - gridCenter κ o i.1 - x' + x)‖) := by
  let uHat := dirichletExtC0 hΩ_meas hΩI_meas T u
  let v := dirichletExtC0 hΩ_meas hΩI_meas T (embedOpC0Hist hΩ_meas hΩ_bdd hκ o T u_vec)
  have huv_norm : ‖v - uHat‖ = ‖embedOpC0Hist hΩ_meas hΩ_bdd hκ o T u_vec - u‖ := by
    dsimp [v, uHat]; rw [← map_sub, norm_dirichletExtC0]
  let S_Ω : Set ↥(Ω ∪ Ω_I) := Subtype.val ⁻¹' Ω
  let K0 : DiscrSpace hΩ_bdd hκ o →L[ℝ] LinftyPtw ↥(Ω ∪ Ω_I) (Fin d → ℝ) :=
    LinearMap.mkContinuous
      { toFun := fun w ↦ ⟨S_Ω.indicator (fun y ↦ discrPiecewise w y.1), by
          rw [show S_Ω.indicator (fun y ↦ discrPiecewise w y.1) = S_Ω.indicator
              (∑ i : ActiveIndex hΩ_bdd hκ o, (Subtype.val ⁻¹' gridElem Ω κ o i.1 :
                Set ↥(Ω ∪ Ω_I)).indicator (fun _ ↦ w i)) by
            ext x m; by_cases hx : x ∈ S_Ω
            · simp only [Set.indicator_of_mem hx, discrPiecewise_def, Finset.sum_apply]
              refine Finset.sum_congr rfl fun (i : ActiveIndex hΩ_bdd hκ o) _ ↦ ?_
              by_cases hxi : x.1 ∈ gridElem Ω κ o i.1 <;>
                simp [Set.indicator, hxi, show (x ∈ Subtype.val ⁻¹' gridElem Ω κ o i.1) =
                  (x.1 ∈ gridElem Ω κ o i.1) from rfl]
            · simp [Set.indicator_of_notMem hx]]
          exact (Finset.stronglyMeasurable_sum Finset.univ fun (i : ActiveIndex hΩ_bdd hκ o) _ ↦
            StronglyMeasurable.indicator (stronglyMeasurable_const (b := w i))
              ((measurableSet_gridElem hΩ_meas κ o i.1).preimage measurable_subtype_coe)).indicator
            (hΩ_meas.preimage measurable_subtype_coe),
          ⟨‖w‖₊, by
            rintro _ ⟨x, rfl⟩; dsimp only; by_cases hxΩ : x ∈ S_Ω
            · rw [Set.indicator_of_mem hxΩ]
              by_cases hex : ∃ i : ActiveIndex hΩ_bdd hκ o, x.1 ∈ gridElem Ω κ o i.1
              · obtain ⟨i, hi⟩ := hex; rw [discrPiecewise_of_mem w hi]
                exact NNReal.coe_le_coe.mp (norm_le_pi_norm w i)
              · push Not at hex; rw [discrPiecewise_of_notMem w hex, nnNorm_zero]; exact zero_le
            · rw [Set.indicator_of_notMem hxΩ, nnNorm_zero]; exact zero_le⟩⟩
        map_add' := fun u v ↦ LinftyPtw.ext fun x ↦ by
          change S_Ω.indicator (fun y ↦ discrPiecewise (u + v) y.1) x =
            S_Ω.indicator (fun y ↦ discrPiecewise u y.1) x +
              S_Ω.indicator (fun y ↦ discrPiecewise v y.1) x
          by_cases hxΩ : x ∈ S_Ω <;> simp only [Set.indicator_of_mem, Set.indicator_of_notMem,
            hxΩ, not_false_eq_true, zero_add]
          simp only [discrPiecewise_def, Pi.add_apply]; rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun i _ ↦
            congrFun (Set.indicator_add' (gridElem Ω κ o i.1) (fun _ ↦ u i) (fun _ ↦ v i)) x.1
        map_smul' := fun c u ↦ LinftyPtw.ext fun x ↦ by
          change S_Ω.indicator (fun y ↦ discrPiecewise (c • u) y.1) x =
            c • S_Ω.indicator (fun y ↦ discrPiecewise u y.1) x
          by_cases hxΩ : x ∈ S_Ω <;> simp only [Set.indicator_of_mem, Set.indicator_of_notMem,
            hxΩ, not_false_eq_true, smul_zero]
          simp only [discrPiecewise_def, Pi.smul_apply]; rw [Finset.smul_sum]
          exact Finset.sum_congr rfl fun i _ ↦
            Set.indicator_const_smul_apply (gridElem Ω κ o i.1) c (fun _ ↦ u i) x.1 }
      1 fun u ↦ by
        rw [one_mul]; refine LinftyPtw.norm_le (norm_nonneg u) fun x ↦ ?_
        change ‖S_Ω.indicator (fun y ↦ discrPiecewise u y.1) x‖ ≤ ‖u‖
        by_cases hxΩ : x ∈ S_Ω
        · rw [Set.indicator_of_mem hxΩ]
          by_cases hex : ∃ i : ActiveIndex hΩ_bdd hκ o, x.1 ∈ gridElem Ω κ o i.1
          · obtain ⟨i, hi⟩ := hex
            exact (congrArg norm (discrPiecewise_of_mem u hi)).trans_le (norm_le_pi_norm u i)
          · push Not at hex; rw [discrPiecewise_of_notMem u hex, norm_zero]; exact norm_nonneg u
        · rw [Set.indicator_of_notMem hxΩ, norm_zero]; exact norm_nonneg u
  have hK0 : ∀ w x, K0 w x = S_Ω.indicator (fun y ↦ discrPiecewise w y.1) x :=
    fun _ _ ↦ LinftyPtw.mk_apply _ _ _ _
  let u_ptw : C(Set.Icc (-T) (0 : ℝ), LinftyPtw ↥(Ω ∪ Ω_I) (Fin d → ℝ)) :=
    (⟨K0, K0.continuous⟩ : C(_, _)).comp u_vec
  have hv_eq : v =
      (⟨LinftyPtw.iotaRestrictCLM (hΩ_meas.union hΩI_meas) volume,
        (LinftyPtw.iotaRestrictCLM (hΩ_meas.union hΩI_meas) volume).continuous⟩ :
        C(LinftyPtw ↥(Ω ∪ Ω_I) (Fin d → ℝ), SpatialLp d (Ω ∪ Ω_I))).comp u_ptw := by
    refine ContinuousMap.ext fun s ↦ Lp.ext ?_
    rw [show ((v s : SpatialLp d (Ω ∪ Ω_I)) : EuclideanSpace ℝ (Fin d) → Fin d → ℝ) =
        (dirichletExtCLM hΩ_meas hΩI_meas (embedOp hΩ_meas hΩ_bdd hκ o (u_vec s)) :
          EuclideanSpace ℝ (Fin d) → Fin d → ℝ) by
        dsimp [v]; rw [dirichletExtC0_apply, embedOpC0Hist_apply]]
    refine (dirichletExtCLM_ae_eq_union hΩ_meas hΩI_meas
      (embedOp hΩ_meas hΩ_bdd hκ o (u_vec s))).trans ?_
    have h_ind : Ω.indicator (embedOp hΩ_meas hΩ_bdd hκ o (u_vec s) :
        EuclideanSpace ℝ (Fin d) → Fin d → ℝ) =ᵐ[volume.restrict (Ω ∪ Ω_I)]
        Ω.indicator (discrPiecewise (u_vec s)) := by
      have hK := (ae_restrict_iff' hΩ_meas).mp (embedOp_ae_eq hΩ_meas hΩ_bdd hκ o (u_vec s))
      refine (ae_restrict_iff' (hΩ_meas.union hΩI_meas)).mpr ?_
      filter_upwards [hK] with x hxK _
      by_cases hxΩ : x ∈ Ω <;> simp [Set.indicator_of_mem, Set.indicator_of_notMem, hxΩ, hxK,
        discrPiecewise_def]
    refine h_ind.trans ?_
    filter_upwards [LinftyPtw.iotaRestrictCLM_ae_mem_eq (hΩ_meas.union hΩI_meas) volume
      (K0 (u_vec s)), ae_restrict_mem (hΩ_meas.union hΩI_meas)] with x hx hmem
    change Ω.indicator (discrPiecewise (u_vec s)) x =
      (LinftyPtw.iotaRestrictCLM (hΩ_meas.union hΩI_meas) volume (K0 (u_vec s)) :
        EuclideanSpace ℝ (Fin d) → Fin d → ℝ) x
    rw [hx hmem, hK0]
    by_cases hxΩ : x ∈ Ω <;> simp [Set.indicator_of_mem, Set.indicator_of_notMem, hxΩ, S_Ω]
  have hr_i : volume.restrict (gridElem Ω κ o i.1) ≤ volume.restrict (Ω ∪ Ω_I) :=
    Measure.restrict_mono ((gridElem_def Ω κ o i.1 ▸ Set.inter_subset_left).trans
      Set.subset_union_left) le_rfl
  have hr_j : volume.restrict (gridElem Ω_I κ o j.1) ≤ volume.restrict (Ω ∪ Ω_I) :=
    Measure.restrict_mono ((gridElem_def Ω_I κ o j.1 ▸ Set.inter_subset_left).trans
      Set.subset_union_right) le_rfl
  have huv_ptw : ∀ᵐ y ∂volume.restrict (Ω ∪ Ω_I), ∀ᵐ s ∂μTime T,
      ‖jointRepPtw T uHat (s, y) - jointRepPtw T v (s, y)‖ ≤ ‖v - uHat‖ := by
    have h1 := ((jointRepCLM_ae_eq_jointRepPtw T uHat).sub
      (jointRepCLM_ae_eq_jointRepPtw T v)).symm.trans
      ((Lp.coeFn_sub (jointRepCLM T d (Ω ∪ Ω_I) uHat) (jointRepCLM T d (Ω ∪ Ω_I) v)).symm.trans
        ((map_sub (jointRepCLM T d (Ω ∪ Ω_I)) uHat v) ▸
          jointRepCLM_ae_eq_jointRepPtw T (uHat - v)))
    refine (Measure.ae_ae_of_ae_prod
      (Measure.measurePreserving_swap.quasiMeasurePreserving.ae_eq_comp h1)).mono fun y hy ↦
      hy.mono fun s hs ↦ ?_
    change jointRepPtw T uHat (s, y) - jointRepPtw T v (s, y) =
      jointRepPtw T (uHat - v) (s, y) at hs
    exact hs ▸ (norm_jointRepPtw_apply_le T (uHat - v) (s, y)).trans_eq (norm_sub_rev uHat v)
  have h1_all := abs_min_jointHistStretch_sub_le hT uHat v th.neg_one_lt_sPos1.le
  have h2_all := jointHistStretch_of_continuous_ptw hT (hΩ_meas.union hΩI_meas) u_ptw hv_eq
  filter_upwards [ae_restrict_mem (measurableSet_gridElem hΩ_meas κ o i.1),
    MeasureTheory.ae_mono hr_i h1_all, MeasureTheory.ae_mono hr_i h2_all,
    MeasureTheory.ae_mono hr_i huv_ptw] with x hx h1x h2x hux
  filter_upwards [ae_restrict_mem (measurableSet_gridElem hΩI_meas κ o j.1),
    MeasureTheory.ae_mono hr_j h1x, MeasureTheory.ae_mono hr_j h2x,
    MeasureTheory.ae_mono hr_j huv_ptw] with x' hx' h1x' h2x' hux'
  have hne_pt : x' ≠ x := fun h ↦
    Set.disjoint_left.mp (pairwise_disjoint_gridCube hκ o hne.symm)
      (gridElem_def Ω κ o i.1 ▸ hx).2 (h ▸ (gridElem_def Ω_I κ o j.1 ▸ hx').2)
  have hdx_c : x' - x ≠ 0 := sub_ne_zero.mpr hne_pt
  have hdx_d : gridCenter κ o j.1 - gridCenter κ o i.1 ≠ 0 :=
    norm_ne_zero_iff.mp (hκ.trans_le (norm_gridCenter_ge_of_ne hκ o hne.symm)).ne'
  have hpart1 : |min (jointHistStretch uHat x' x) th.sPos1 -
      min (jointHistStretch v x' x) th.sPos1| ≤ (Real.sqrt d / ‖x' - x‖) * (2 * ‖v - uHat‖) := by
    have := neZero_μTime hT; have : (ae (μTime T)).NeBot := ae_neBot.mpr (NeZero.ne _)
    refine (h1x' hne_pt).1.trans (essSup_le_of_ae_le _ ?_
      (isCoboundedUnder_le_of_eventually_le (ae (μTime T))
        (Eventually.of_forall fun _ ↦ abs_nonneg _)))
    filter_upwards [hux, hux'] with s hs hs'
    have hdu : ‖(jointRepPtw T uHat (s, x') - jointRepPtw T uHat (s, x)) -
        (jointRepPtw T v (s, x') - jointRepPtw T v (s, x))‖ ≤ 2 * ‖v - uHat‖ := by
      rw [show (jointRepPtw T uHat (s, x') - jointRepPtw T uHat (s, x)) -
          (jointRepPtw T v (s, x') - jointRepPtw T v (s, x)) =
          (jointRepPtw T uHat (s, x') - jointRepPtw T v (s, x')) -
            (jointRepPtw T uHat (s, x) - jointRepPtw T v (s, x)) by abel]
      exact (norm_sub_le _ _).trans (by linarith)
    have hm := abs_min_vecStretch_sub_le
      (du₁ := jointRepPtw T uHat (s, x') - jointRepPtw T uHat (s, x))
      (du₂ := jointRepPtw T v (s, x') - jointRepPtw T v (s, x))
      hdx_c hdx_c th.neg_one_lt_sPos1.le
    rw [sub_self, WithLp.ofLp_zero, norm_zero, mul_zero, add_zero,
      ← bondStretch_def (fun y ↦ jointRepPtw T uHat (s, y)) x' x,
      ← bondStretch_def (fun y ↦ jointRepPtw T v (s, y)) x' x] at hm
    exact hm.trans (mul_le_mul_of_nonneg_left hdu (by positivity))
  have hpart2 : |min (jointHistStretch v x' x) th.sPos1 -
      min (discrDirichletSupStretch (LinftyPtw.ofContinuousMapCLM u_vec) i j) th.sPos1| ≤
      (Real.sqrt d / ‖x' - x‖) * ((th.sPos1 + 2) *
        ‖WithLp.ofLp (gridCenter κ o j.1 - gridCenter κ o i.1 - x' + x)‖) := by
    rw [h2x' hne_pt, discrDirichletSupStretch_def]; simp_rw [LinftyPtw.ofContinuousMapCLM_apply]
    let f : Set.Icc (-T) (0 : ℝ) → ℝ := fun s ↦
      bondStretch (LinftyPtw.extZeroCLM (hΩ_meas.union hΩI_meas) (u_ptw s)) x' x
    let g : Set.Icc (-T) (0 : ℝ) → ℝ := fun s ↦ discrDirichletStretch (u_vec s) i j
    let s₀ : Set.Icc (-T) (0 : ℝ) := ⟨0, neg_nonpos.mpr hT.le, le_rfl⟩
    have hf_bdd : BddAbove (Set.range f) := ⟨Real.sqrt d / ‖x' - x‖ * (2 * ‖u_ptw‖), by
      rintro _ ⟨s, rfl⟩; dsimp [f]
      have h := abs_vecStretch_sub_le (du₁ := 0)
        (du₂ := LinftyPtw.extZeroCLM (hΩ_meas.union hΩI_meas) (u_ptw s) x' -
          LinftyPtw.extZeroCLM (hΩ_meas.union hΩI_meas) (u_ptw s) x) hdx_c hdx_c
      rw [vecStretch_zero_left hdx_c, zero_sub, abs_neg, sub_self, WithLp.ofLp_zero, norm_zero,
        mul_zero, add_zero, zero_sub, norm_neg, ← bondStretch_def] at h
      have hle : ∀ y, ‖LinftyPtw.extZeroCLM (hΩ_meas.union hΩI_meas) (u_ptw s) y‖ ≤ ‖u_ptw‖ :=
        fun y ↦ (LinftyPtw.norm_apply_le _ y).trans <|
          (LinftyPtw.norm_extZeroCLM (hΩ_meas.union hΩI_meas) (u_ptw s)).le.trans
            (u_ptw.norm_coe_le_norm s)
      exact ((le_abs_self _).trans h).trans
        (mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (by linarith [hle x', hle x]))
          (by positivity))⟩
    have hg_bdd : BddAbove (Set.range g) := by
      simpa only [g, LinftyPtw.ofContinuousMapCLM_apply] using
        bddAbove_range_discrDirichletStretch (LinftyPtw.ofContinuousMapCLM u_vec) i j
    refine abs_min_sSup_sub_le ⟨s₀⟩ f g th.sPos1 _ hf_bdd hg_bdd fun s ↦ ?_
    have hxΩ : x ∈ Ω := (gridElem_def Ω κ o i.1 ▸ hx).1
    have hx'I : x' ∈ Ω_I := (gridElem_def Ω_I κ o j.1 ▸ hx').1
    have hfx : LinftyPtw.extZeroCLM (hΩ_meas.union hΩI_meas) (u_ptw s) x = u_vec s i := by
      rw [LinftyPtw.extZeroCLM_apply_of_mem (hΩ_meas.union hΩI_meas) _ (Set.subset_union_left hxΩ),
        show u_ptw s = K0 (u_vec s) from rfl, hK0, Set.indicator_of_mem
          (show (⟨x, Set.subset_union_left hxΩ⟩ : ↥(Ω ∪ Ω_I)) ∈ S_Ω from hxΩ)]
      exact discrPiecewise_of_mem (u_vec s) hx
    have hfx' : LinftyPtw.extZeroCLM (hΩ_meas.union hΩI_meas) (u_ptw s) x' = 0 := by
      rw [LinftyPtw.extZeroCLM_apply_of_mem (hΩ_meas.union hΩI_meas) _
        (Set.subset_union_right hx'I), show u_ptw s = K0 (u_vec s) from rfl, hK0]
      exact Set.indicator_of_notMem (Set.disjoint_right.mp hdisj hx'I :
        (⟨x', Set.subset_union_right hx'I⟩ : ↥(Ω ∪ Ω_I)) ∉ S_Ω) _
    have hm := abs_min_vecStretch_sub_le (du₁ := 0 - u_vec s i) (du₂ := 0 - u_vec s i)
      hdx_d hdx_c th.neg_one_lt_sPos1.le
    rw [sub_self, norm_zero, zero_add, show (gridCenter κ o j.1 - gridCenter κ o i.1) -
      (x' - x) = gridCenter κ o j.1 - gridCenter κ o i.1 - x' + x by abel] at hm
    rw [show f s = vecStretch (0 - u_vec s i) (x' - x) by
        dsimp [f]; rw [bondStretch_def, hfx, hfx'],
      show g s = discrDirichletStretch (u_vec s) i j from rfl, discrDirichletStretch_def,
      abs_sub_comm]
    exact hm
  exact (abs_sub_le _ _ _).trans ((add_le_add hpart1 hpart2).trans_eq (by rw [huv_norm]; ring))

/-- Discretization error bound for the Dirichlet force on memory trajectories in
$C^0([-T, 0], \cdot)$ for $d \ge 2$ and $\kappa > 0$ (Proposition 7.2). -/
theorem norm_dirichletContForce_sub_embed_le {d : ℕ} (hd : 2 ≤ d) (th : StretchThresholds)
    {δ : ℝ} {ω : ℝ → ℝ} (hω : IsConvergentKernel d δ ω) {T : ℝ} (hT : 0 < T)
    {Ω Ω_I : Set (EuclideanSpace ℝ (Fin d))} (hΩ_meas : MeasurableSet Ω)
    (hΩI_meas : MeasurableSet Ω_I) (hΩ_bdd : Bornology.IsBounded Ω)
    (hΩI_bdd : Bornology.IsBounded Ω_I) (hdisj : Disjoint Ω Ω_I) {κ : ℝ} (hκ : 0 < κ)
    (o : EuclideanSpace ℝ (Fin d)) (u : C(Set.Icc (-T) (0 : ℝ), SpatialLp d Ω))
    (u_vec : C(Set.Icc (-T) (0 : ℝ), DiscrSpace hΩ_bdd hκ o)) :
    ‖dirichletContForce th hω.toIsAdmissibleKernel hT hΩ_meas hΩI_meas u -
        embedOp hΩ_meas hΩ_bdd hκ o
          (dirichletDiscrForceC0 hT.le th ω hΩ_bdd hΩI_bdd hκ o u_vec)‖ ≤
      dirichletRhsBeta d th ω * ‖embedOpC0Hist hΩ_meas hΩ_bdd hκ o T u_vec - u‖ +
        dirichletRhsAlpha d th ω κ := by
  have : NeZero d := ⟨by omega⟩; have := constitutiveLipConst_pos th
  have := forceScalarMax_pos th; have := th.sNeg1_add_one_pos; have := th.sPos1_add_two_pos
  let uHat := dirichletExtC0 hΩ_meas hΩI_meas T u
  let v₀ := u_vec ⟨0, neg_nonpos.mpr hT.le, le_rfl⟩
  let u₀ := contEvalZero u; let uHat₀ := contEvalZero uHat
  let E := ‖embedOpC0Hist hΩ_meas hΩ_bdd hκ o T u_vec - u‖
  let b_disc := dirichletDiscrForceC0 hT.le th ω hΩ_bdd hΩI_bdd hκ o u_vec
  let RHS := dirichletRhsBeta d th ω * E + dirichletRhsAlpha d th ω κ
  have hRHS_nn : 0 ≤ RHS := add_nonneg
    (mul_nonneg (dirichletRhsBeta_nonneg th hω.toIsKernelIntegrable) (norm_nonneg _))
    (dirichletRhsAlpha_nonneg th hω.toIsKernelIntegrable hκ.le)
  have huv0_ae : ∀ᵐ y ∂volume.restrict Ω,
      ‖(embedOp hΩ_meas hΩ_bdd hκ o v₀ : _ → _) y - (u₀ : _ → _) y‖ ≤ E := by
    have heq : embedOp hΩ_meas hΩ_bdd hκ o v₀ - u₀ =
        contEvalZero (embedOpC0Hist hΩ_meas hΩ_bdd hκ o T u_vec - u) := by
      rw [contEvalZero_sub, contEvalZero_of_nonneg hT.le, embedOpC0Hist_apply]
    filter_upwards [Lp.coeFn_sub (embedOp hΩ_meas hΩ_bdd hκ o v₀) u₀,
      Lp.ae_norm_le_norm_top (embedOp hΩ_meas hΩ_bdd hκ o v₀ - u₀)] with y hsub hle
    rw [← Pi.sub_apply, ← hsub]; exact hle.trans (heq ▸ norm_contEvalZero_le _)
  have huHat_left : (uHat₀ : EuclideanSpace ℝ (Fin d) → Fin d → ℝ) =ᵐ[volume.restrict Ω] u₀ := by
    dsimp [uHat₀, uHat, u₀]; rw [contEvalZero_dirichletExtC0]
    exact dirichletExtCLM_ae_eq_left hΩ_meas hΩI_meas (contEvalZero u)
  have huHat_right :
      (uHat₀ : EuclideanSpace ℝ (Fin d) → Fin d → ℝ) =ᵐ[volume.restrict Ω_I] 0 := by
    dsimp [uHat₀, uHat]; rw [contEvalZero_dirichletExtC0]
    exact dirichletExtCLM_ae_zero_right hΩ_meas hΩI_meas hdisj (contEvalZero u)
  have hUI_ae : (⋃ j : ActiveIndex hΩI_bdd hκ o, gridElem Ω_I κ o j.1) =ᵐ[volume] Ω_I := by
    have hm := (ae_restrict_iff' hΩI_meas).mp (ae_mem_activeFinset_of_mem hΩI_meas hΩI_bdd hκ o)
    refine ae_eq_set.mpr ⟨by rw [Set.sdiff_eq_empty.mpr (Set.iUnion_subset fun
      (j : ActiveIndex hΩI_bdd hκ o) ↦ gridElem_def Ω_I κ o j.1 ▸ Set.inter_subset_left),
      measure_empty], ?_⟩
    rw [ae_iff] at hm; convert hm using 2; ext x; simp
  classical
  have hcell : ∀ i : ActiveIndex hΩ_bdd hκ o, ∀ᵐ x ∂volume.restrict (gridElem Ω κ o i.1),
      ‖(dirichletContForce th hω.toIsAdmissibleKernel hT hΩ_meas hΩI_meas u : _ → _) x -
        (embedOp hΩ_meas hΩ_bdd hκ o b_disc : _ → _) x‖ ≤ RHS := by
    intro i
    have hr_i := Measure.restrict_mono (gridElem_def Ω κ o i.1 ▸ Set.inter_subset_left)
      (le_rfl : volume ≤ volume)
    filter_upwards [ae_restrict_mem (measurableSet_gridElem hΩ_meas κ o i.1),
      MeasureTheory.ae_mono hr_i
        (dirichletContForce_ae_eq th hω.toIsAdmissibleKernel hT hΩ_meas hΩI_meas u),
      MeasureTheory.ae_mono hr_i
        (integrableOn_dirichletContForceDensity th hω.toIsAdmissibleKernel hΩ_meas hΩI_meas u),
      MeasureTheory.ae_mono hr_i huv0_ae, MeasureTheory.ae_mono hr_i huHat_left,
      embedOp_ae_mem_gridElem hΩ_meas hΩ_bdd hκ o v₀ i,
      embedOp_ae_mem_gridElem hΩ_meas hΩ_bdd hκ o b_disc i,
      ae_all_iff.mpr fun j : ActiveIndex hΩI_bdd hκ o ↦ ae_all_iff.mpr fun (hne : j.1 ≠ i.1) ↦
        abs_min_jointHistStretch_sub_dirichlet_le hT hΩ_meas hΩI_meas hdisj th u u_vec
          (i := i) (j := j) hne]
      with x hx hcont_eq hcont_int hx_E hxuHat hx_v₀ hx_F hj_hist
    let f_d (j : ActiveIndex hΩI_bdd hκ o) : Fin d → ℝ :=
      (forceScalar th (discrDirichletStretch v₀ i j) *
        damageFunc th (discrDirichletSupStretch (LinftyPtw.ofContinuousMapCLM u_vec) i j)) •
        discrDirichletDir v₀ i j
    let S := Finset.univ.filter (fun j : ActiveIndex hΩI_bdd hκ o ↦ j.1 ≠ i.1)
    let diagTerm : Fin d → ℝ := if hi : i.1 ∈ activeFinset hΩI_bdd hκ o then
      ∫ x' in gridElem Ω_I κ o i.1, contForceDensity th ω uHat x' x else 0
    have hdiag_norm : ‖diagTerm‖ ≤ 2 * forceScalarMax th * Real.sqrt d * kernelConstL d ω * κ := by
      dsimp [diagTerm]; split_ifs with hi
      · have hpos : 0 < Real.sqrt d * κ :=
          mul_pos (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (NeZero.pos d))) hκ
        have hsub : gridElem Ω_I κ o i.1 ⊆ Metric.ball x (2 * Real.sqrt d * κ) := fun x' hx' ↦ by
          rw [Metric.mem_ball, dist_eq_norm]
          have := norm_sub_le_sqrt_mul_add_gridCenter hκ (gridElem_def Ω κ o i.1 ▸ hx).2
            (gridElem_def Ω_I κ o i.1 ▸ hx').2
          rw [sub_self, norm_zero, add_zero] at this; linarith
        have hint : IntegrableOn (fun x' ↦ forceScalarMax th * ω ‖x' - x‖)
            (Metric.ball x (2 * Real.sqrt d * κ)) :=
          (integrableOn_ball_center_kernel hω.toIsKernelIntegrable x _).const_mul
            (forceScalarMax th)
        have hne : ∀ᵐ x' : EuclideanSpace ℝ (Fin d) ∂volume, x' ≠ x := ae_iff.mpr (by simp)
        refine (norm_integral_le_integral_norm _).trans (((integral_mono_ae
          (hcont_int.mono_set (gridElem_def Ω_I κ o i.1 ▸ Set.inter_subset_left)).norm
          (hint.mono_set hsub) ((ae_restrict_of_ae hne).mono fun x' hne' ↦
            (norm_contForceDensity_le_of_ne th hω.toIsKernelIntegrable uHat hne').trans_eq
              (mul_comm _ _))).trans
          (setIntegral_mono_set hint (ae_restrict_of_ae (hne.mono fun _ h ↦ mul_nonneg
            (forceScalarMax_pos th).le (hω.nonneg _ (norm_pos_iff.mpr (sub_ne_zero.mpr h)))))
            hsub.eventuallySubset)).trans ?_)
        rw [integral_const_mul]; exact (mul_le_mul_of_nonneg_left (setIntegral_ball_center_kernel_le
          hω.toIsKernelIntegrable x (by linarith)) (forceScalarMax_pos th).le).trans_eq (by ring)
      · have := kernelConstL_nonneg hω.toIsKernelIntegrable; rw [norm_zero]; positivity
    have hmp : MeasurePreserving (fun x' : EuclideanSpace ℝ (Fin d) ↦ x' - x) volume volume := by
      simpa only [sub_eq_add_neg] using MeasureTheory.measurePreserving_add_right volume (-x)
    have hint_full : Integrable (fun x' : EuclideanSpace ℝ (Fin d) ↦ ω ‖x' - x‖ / ‖x' - x‖) := by
      simpa only [Function.comp_def, MeasurableEquiv.coe_addRight, ← sub_eq_add_neg] using
        (hmp.integrable_comp_emb (MeasurableEquiv.addRight (-x)).measurableEmbedding
          (g := fun ζ : EuclideanSpace ℝ (Fin d) ↦ ω ‖ζ‖ / ‖ζ‖)).mpr hω.integrable
    have hsum_div : (∑ j ∈ S,
        ∫ x' in gridElem Ω_I κ o j.1, ω ‖x' - x‖ / ‖x' - x‖) ≤ kernelConstL d ω := by
      rw [sum_filter_ne_activeIndex hΩI_bdd hκ o i.1
          (fun j ↦ ∫ x' in gridElem Ω_I κ o j, ω ‖x' - x‖ / ‖x' - x‖),
        ← integral_biUnion_finset _ (fun j _ ↦ measurableSet_gridElem hΩI_meas κ o j)
        (fun j _ k _ hjk ↦ pairwise_disjoint_gridElem Ω_I hκ o hjk)
        (fun _ _ ↦ hint_full.integrableOn)]
      refine (setIntegral_le_integral hint_full ((ae_iff.mpr (by simp) : ∀ᵐ x' :
          EuclideanSpace ℝ (Fin d) ∂volume, x' ≠ x).mono fun x' hx' ↦ div_nonneg (hω.nonneg _
          (norm_pos_iff.mpr (sub_ne_zero.mpr hx'))) (norm_nonneg _))).trans_eq ?_
      rw [kernelConstL_def]; exact hmp.integral_comp
        (Homeomorph.subRight x).measurableEmbedding (fun ζ ↦ ω ‖ζ‖ / ‖ζ‖)
    have hcont_split : (∫ x' in Ω_I, contForceDensity th ω uHat x' x) =
        diagTerm + ∑ j ∈ S, ∫ x' in gridElem Ω_I κ o j.1, contForceDensity th ω uHat x' x := by
      rw [setIntegral_congr_set hUI_ae.symm, show
        (⋃ j : ActiveIndex hΩI_bdd hκ o, gridElem Ω_I κ o j.1) =
          ⋃ j ∈ (Finset.univ : Finset (ActiveIndex hΩI_bdd hκ o)), gridElem Ω_I κ o j.1 by simp,
        integral_biUnion_finset Finset.univ (fun j _ ↦ measurableSet_gridElem hΩI_meas κ o j.1)
          (fun j _ k _ hjk ↦ pairwise_disjoint_gridElem Ω_I hκ o fun h ↦ hjk (Subtype.ext h))
          (fun j _ ↦ hcont_int.mono_set (gridElem_def Ω_I κ o j.1 ▸ Set.inter_subset_left))]
      by_cases hi : i.1 ∈ activeFinset hΩI_bdd hκ o
      · let i' : ActiveIndex hΩI_bdd hκ o := ⟨i.1, hi⟩
        have hS_eq : S = Finset.univ.erase i' := by ext j; simp [S, i', Subtype.ext_iff]
        have hdiag_eq : diagTerm = ∫ x' in gridElem Ω_I κ o i'.1, contForceDensity th ω uHat x' x :=
          by dsimp [diagTerm]; split_ifs; rfl
        rw [hS_eq, ← Finset.add_sum_erase _ _ (Finset.mem_univ i'), hdiag_eq]
      · have hS_eq : S = Finset.univ := by
          ext j; simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨fun _ ↦ trivial, fun _ hji ↦ hi (hji ▸ j.2)⟩
        have hdiag_eq : diagTerm = 0 := by dsimp [diagTerm]; split_ifs; rfl
        rw [hdiag_eq, zero_add, hS_eq]
    have hdisc_split : b_disc i = ∑ j ∈ S,
        ∫ _ in gridElem Ω_I κ o j.1, (ω ‖gridCenter κ o j.1 - gridCenter κ o i.1‖ • f_d j) := by
      dsimp [b_disc]; rw [dirichletDiscrForceC0_def, dirichletDiscrForce_apply]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [setIntegral_const, ← elemVol_def]; congr 1
      rw [dirichletDiscrBondForce_def]; simp only [LinftyPtw.ofContinuousMapCLM_apply, f_d, v₀]
      rw [smul_smul, mul_assoc]
    have hdiff_eq :
        (dirichletContForce th hω.toIsAdmissibleKernel hT hΩ_meas hΩI_meas u : _ → _) x -
          (embedOp hΩ_meas hΩ_bdd hκ o b_disc : _ → _) x =
        diagTerm + ∑ j ∈ S, ∫ x' in gridElem Ω_I κ o j.1, (contForceDensity th ω uHat x' x -
            ω ‖gridCenter κ o j.1 - gridCenter κ o i.1‖ • f_d j) := by
      rw [hcont_eq, hx_F, dirichletContForceRaw_def, hcont_split, hdisc_split, add_sub_assoc,
        ← Finset.sum_sub_distrib]
      congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
      exact (integral_sub (hcont_int.mono_set (gridElem_def Ω_I κ o j.1 ▸ Set.inter_subset_left))
        (integrableOn_const (hs := volume_gridElem_ne_top Ω_I κ o j.1)
          (hC := ENNReal.coe_ne_top))).symm
    have hx_E' : ‖v₀ i - (contEvalZero u : _ → _) x‖ ≤ E :=
      (congrArg (fun z ↦ ‖z - (contEvalZero u : _ → _) x‖) hx_v₀.symm).trans_le hx_E
    let C_E := 2 * Real.sqrt d * (constitutiveLipConst th +
      forceScalarMax th * constitutiveLipConst th + 2 * forceScalarMax th / (th.sNeg1 + 1))
    let C_κ := constitutiveLipConst th * Real.sqrt d * (th.sPos1 + 2) +
      forceScalarMax th * constitutiveLipConst th * Real.sqrt d * (th.sPos1 + 2) +
      forceScalarMax th * (2 * Real.sqrt d / (th.sNeg1 + 1))
    have hj_cell : ∀ j ∈ S, ‖∫ x' in gridElem Ω_I κ o j.1,
        (contForceDensity th ω uHat x' x - ω ‖gridCenter κ o j.1 - gridCenter κ o i.1‖ • f_d j)‖ ≤
        forceScalarMax th * (∫ x' in gridElem Ω_I κ o j.1,
          |ω ‖gridCenter κ o j.1 - gridCenter κ o i.1‖ - ω ‖x' - x‖|) +
        (C_E * E + C_κ * κ) * (∫ x' in gridElem Ω_I κ o j.1, ω ‖x' - x‖ / ‖x' - x‖) := by
      intro j hj; have hne : j.1 ≠ i.1 := (Finset.mem_filter.mp hj).2
      have hdx_d : gridCenter κ o j.1 - gridCenter κ o i.1 ≠ 0 :=
        norm_ne_zero_iff.mp (hκ.trans_le (norm_gridCenter_ge_of_ne hκ o hne.symm)).ne'
      have hint_W : IntegrableOn (fun x' ↦
          |ω ‖gridCenter κ o j.1 - gridCenter κ o i.1‖ - ω ‖x' - x‖|) (gridElem Ω_I κ o j.1) :=
        ((integrableOn_const (hs := volume_gridElem_ne_top Ω_I κ o j.1) (hC := ENNReal.coe_ne_top
          (r := ‖ω ‖gridCenter κ o j.1 - gridCenter κ o i.1‖‖₊))).sub
          ((integrableOn_ball_center_kernel hω.toIsKernelIntegrable x
            (Real.sqrt d * κ + ‖gridCenter κ o j.1 - gridCenter κ o i.1‖ + 1)).mono_set
            fun y hy ↦ by
              rw [Metric.mem_ball, dist_eq_norm]
              linarith [norm_sub_le_sqrt_mul_add_gridCenter hκ (gridElem_def Ω κ o i.1 ▸ hx).2
                (gridElem_def Ω_I κ o j.1 ▸ hy).2])).norm
      have hfd_norm : ‖f_d j‖ ≤ forceScalarMax th := by
        rw [norm_smul, Real.norm_eq_abs, abs_mul, mul_assoc]
        exact (mul_le_mul_of_nonneg_left ((mul_le_mul (abs_damageFunc_le_one th _)
          (discrDirichletDir_def v₀ i j ▸ norm_vecDir_le_one _ _)
            (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)) (abs_nonneg _)).trans
          (by simpa using abs_forceScalar_le th _)
      refine (norm_integral_le_integral_norm _).trans ((integral_mono_ae ((hcont_int.mono_set
        (gridElem_def Ω_I κ o j.1 ▸ Set.inter_subset_left) |>.sub (integrableOn_const
        (hs := volume_gridElem_ne_top Ω_I κ o j.1) (hC := ENNReal.coe_ne_top))).norm)
        ((hint_W.const_mul (forceScalarMax th)).add
          (hint_full.integrableOn.const_mul (C_E * E + C_κ * κ))) ?_).trans_eq ?_)
      · filter_upwards [ae_restrict_mem (measurableSet_gridElem hΩI_meas κ o j.1),
          MeasureTheory.ae_mono (Measure.restrict_mono (gridElem_def Ω_I κ o j.1 ▸
            Set.inter_subset_left) le_rfl) huHat_right, hj_hist j hne] with x' hx' hx'uHat hmin_x'
        have hdx_c : x' - x ≠ 0 := sub_ne_zero.mpr fun h ↦
          Set.disjoint_left.mp (pairwise_disjoint_gridCube hκ o hne.symm)
            (gridElem_def Ω κ o i.1 ▸ hx).2 (h ▸ (gridElem_def Ω_I κ o j.1 ▸ hx').2)
        have hdx_pos : 0 < ‖x' - x‖ := norm_pos_iff.mpr hdx_c
        let f_c : Fin d → ℝ := (forceScalar th (bondStretch uHat₀ x' x) *
          damageFunc th (jointHistStretch uHat x' x)) • bondDir uHat₀ x' x
        have hdecomp : contForceDensity th ω uHat x' x -
            ω ‖gridCenter κ o j.1 - gridCenter κ o i.1‖ • f_d j =
            (ω ‖x' - x‖ - ω ‖gridCenter κ o j.1 - gridCenter κ o i.1‖) • f_d j +
              ω ‖x' - x‖ • (f_c - f_d j) := by
          rw [show contForceDensity th ω uHat x' x = ω ‖x' - x‖ • f_c by
            simp only [contForceDensity_def, bondForceDensity_def, f_c, uHat₀, mul_smul],
            sub_smul, smul_sub]; abel
        have hdu : ‖((uHat₀ : _ → _) x' - (uHat₀ : _ → _) x) - (0 - v₀ i)‖ ≤ 2 * E := by
          rw [show (uHat₀ : _ → _) x' = 0 from hx'uHat, hxuHat,
            show (0 - (u₀ : _ → _) x) - (0 - v₀ i) = v₀ i - (u₀ : _ → _) x by ext m; simp; ring]
          linarith [norm_nonneg (v₀ i - (u₀ : _ → _) x)]
        have hgeom' := norm_ofLp_gridCenter_sub_le hκ (gridElem_def Ω κ o i.1 ▸ hx).2
          (gridElem_def Ω_I κ o j.1 ▸ hx').2
        have hgeom : ‖WithLp.ofLp ((x' - x) - (gridCenter κ o j.1 - gridCenter κ o i.1))‖ ≤ κ := by
          rw [← norm_neg]; convert hgeom' using 2; ext m; simp; ring
        have hbf := norm_bondForceTerm_sub_le th (du₁ := (uHat₀ : _ → _) x' - (uHat₀ : _ → _) x)
          (du₂ := 0 - v₀ i) hdx_c hdx_d (jointHistStretch uHat x' x)
          (discrDirichletSupStretch (LinftyPtw.ofContinuousMapCLM u_vec) i j)
        simp only [← bondStretch_def, ← discrDirichletStretch_def, ← bondDir_def,
          ← discrDirichletDir_def] at hbf
        have hbf' : ‖f_c - f_d j‖ ≤ (C_E * E + C_κ * κ) / ‖x' - x‖ := by
          have hmin := hmin_x'.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl
            (mul_le_mul_of_nonneg_left hgeom' th.sPos1_add_two_pos.le)) (by positivity))
          refine (hbf.trans (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (add_le_add hdu
            (mul_le_mul_of_nonneg_left hgeom th.sPos1_add_two_pos.le)) (by positivity))
            (mul_le_mul_of_nonneg_left hmin (by positivity)))
            (mul_le_mul_of_nonneg_left (add_le_add hdu hgeom) (by positivity)))).trans_eq ?_
          dsimp [C_E, C_κ]; field_simp [hdx_pos.ne', th.sNeg1_add_one_pos.ne']; ring
        refine (hdecomp ▸ norm_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [norm_smul, Real.norm_eq_abs, abs_sub_comm]
          exact (mul_le_mul_of_nonneg_left hfd_norm (abs_nonneg _)).trans_eq (mul_comm _ _)
        · rw [norm_smul, Real.norm_of_nonneg (hω.nonneg _ hdx_pos)]
          exact (mul_le_mul_of_nonneg_left hbf' (hω.nonneg _ hdx_pos)).trans_eq (by ring)
      · simp only [Pi.add_apply, integral_add (hint_W.const_mul _)
          (hint_full.integrableOn.const_mul _), integral_const_mul]
    rw [hdiff_eq]
    refine (norm_add_le _ _).trans ((add_le_add hdiag_norm ((norm_sum_le _ _).trans
      ((Finset.sum_le_sum hj_cell).trans (by
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
        exact add_le_add (mul_le_mul_of_nonneg_left
            (sum_setIntegral_dirichlet_abs_kernel_sub_le hd hω.toIsMonotoneKernel hΩI_meas
              hΩ_bdd hΩI_bdd hκ o i hx) (forceScalarMax_pos th).le)
          (mul_le_mul_of_nonneg_left hsum_div (by positivity)))))).trans_eq ?_)
    dsimp [RHS, E, C_E, C_κ]
    rw [dirichletRhsBeta_def, dirichletRhsAlpha_def, dirichletRhsAlphaConst, contLipConst_def,
      discrWeightErr_def]; ring
  refine Lp.norm_top_le_of_ae_bound hRHS_nn ?_
  filter_upwards [Lp.coeFn_sub
      (dirichletContForce th hω.toIsAdmissibleKernel hT hΩ_meas hΩI_meas u)
      (embedOp hΩ_meas hΩ_bdd hκ o b_disc),
    ae_mem_activeFinset_of_mem hΩ_meas hΩ_bdd hκ o,
    ae_restrict_of_ae (ae_all_iff.mpr fun i ↦ (ae_restrict_iff'
      (measurableSet_gridElem hΩ_meas κ o i.1)).mp (hcell i))] with x hsub ⟨i, hxi⟩ hle
  rw [hsub, Pi.sub_apply]; exact hle i hxi

/-- History-shifted semi-discrete Dirichlet force error bound for all $t \in [0, T]$
(Proposition 7.2). -/
theorem norm_dirichletContForce_historyShift_sub_embed_le {d : ℕ} (hd : 2 ≤ d)
    (th : StretchThresholds) {δ : ℝ} {ω : ℝ → ℝ} (hω : IsConvergentKernel d δ ω) {T : ℝ}
    (hT : 0 < T) {Ω Ω_I : Set (EuclideanSpace ℝ (Fin d))} (hΩ_meas : MeasurableSet Ω)
    (hΩI_meas : MeasurableSet Ω_I) (hΩ_bdd : Bornology.IsBounded Ω)
    (hΩI_bdd : Bornology.IsBounded Ω_I) (hdisj : Disjoint Ω Ω_I) {κ : ℝ} (hκ : 0 < κ)
    (o : EuclideanSpace ℝ (Fin d)) (u : C(Set.Icc (0 : ℝ) T, SpatialLp d Ω))
    (u_vec : C(Set.Icc (0 : ℝ) T, DiscrSpace hΩ_bdd hκ o)) (t : Set.Icc (0 : ℝ) T) :
    ‖dirichletContForce th hω.toIsAdmissibleKernel hT hΩ_meas hΩI_meas (historyShift u t) -
        embedOp hΩ_meas hΩ_bdd hκ o
          (dirichletDiscrForceC0 hT.le th ω hΩ_bdd hΩI_bdd hκ o (historyShift u_vec t))‖ ≤
      dirichletRhsBeta d th ω * sSup ((fun s : Set.Icc (0 : ℝ) T ↦
        ‖u s - embedOp hΩ_meas hΩ_bdd hκ o (u_vec s)‖) '' {s | s.1 ≤ t.1}) +
        dirichletRhsAlpha d th ω κ :=
  (norm_dirichletContForce_sub_embed_le hd th hω hT hΩ_meas hΩI_meas hΩ_bdd hΩI_bdd hdisj hκ o
    (historyShift u t) (historyShift u_vec t)).trans (add_le_add (mul_le_mul_of_nonneg_left
      (norm_historyShift_embed_sub_le hΩ_meas hΩ_bdd hκ o u u_vec t)
      (dirichletRhsBeta_nonneg th hω.toIsKernelIntegrable)) le_rfl)

/-- Combined history-shifted semi-discrete error bound for the total force operator
$F + \mathbf{b}^D$ vs $\vec{F}_\kappa + \vec{\mathbf{b}}^D_\kappa$ for all $t \in [0, T]$. -/
theorem norm_dirichletContSumOp_historyShift_sub_embed_le {d : ℕ} (hd : 2 ≤ d)
    (th : StretchThresholds) {δ : ℝ} {ω : ℝ → ℝ} (hω : IsConvergentKernel d δ ω) {T : ℝ}
    (hT : 0 < T) {Ω Ω_I : Set (EuclideanSpace ℝ (Fin d))} (hΩ_meas : MeasurableSet Ω)
    (hΩI_meas : MeasurableSet Ω_I) (hΩ_bdd : Bornology.IsBounded Ω)
    (hΩI_bdd : Bornology.IsBounded Ω_I) (hdisj : Disjoint Ω Ω_I) {κ : ℝ} (hκ : 0 < κ)
    (o : EuclideanSpace ℝ (Fin d)) (u : C(Set.Icc (0 : ℝ) T, SpatialLp d Ω))
    (u_vec : C(Set.Icc (0 : ℝ) T, DiscrSpace hΩ_bdd hκ o)) (t : Set.Icc (0 : ℝ) T) :
    ‖dirichletContSumOp th hω.toIsAdmissibleKernel hT hΩ_meas hΩI_meas (historyShift u t) -
        embedOp hΩ_meas hΩ_bdd hκ o
          (dirichletDiscrSumOpC0 hT.le th ω hΩ_bdd hΩI_bdd hκ o (historyShift u_vec t))‖ ≤
      (discrRhsBeta d th ω + dirichletRhsBeta d th ω) * sSup ((fun s : Set.Icc (0 : ℝ) T ↦
            ‖u s - embedOp hΩ_meas hΩ_bdd hκ o (u_vec s)‖) '' {s | s.1 ≤ t.1}) +
        (discrRhsAlpha d th ω κ + dirichletRhsAlpha d th ω κ) := by
  rw [dirichletContSumOp_def, dirichletDiscrSumOpC0_def, map_add, add_sub_add_comm,
    discrOperatorC0_def]
  exact (norm_add_le _ _).trans ((add_le_add
    (norm_contOperator_historyShift_sub_embed_le hd th hω hT hΩ_meas hΩ_bdd hκ o u u_vec t)
    (norm_dirichletContForce_historyShift_sub_embed_le hd th hω hT hΩ_meas hΩI_meas
      hΩ_bdd hΩI_bdd hdisj hκ o u u_vec t)).trans_eq (by ring))

end Prop72

end Papers.arxiv_2610_13355
