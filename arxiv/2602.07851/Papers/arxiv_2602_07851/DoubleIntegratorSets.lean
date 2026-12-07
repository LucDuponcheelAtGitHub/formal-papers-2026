module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Regina S. Burachik, Bethany I. Caldwell, C.
   Yalçın Kaya, Walaa M. Moursi, "Best Approximation Optimal Control for Infeasible Double
   Integrator and Douglas--Rachford Algorithm", arXiv:2602.07851v2,
   https://arxiv.org/abs/2602.07851v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Euclidean.MedialAxis
public import Papers.arxiv_2602_07851.LinearBestApprox
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Papers.arxiv_2602_07851.LinearBangBang
import PaperLib.Analysis.ODE.Caratheodory
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Order.Interval.Set.ProjIcc
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import TauCeti.Order.Interval.Set.ProjIcc

/-!
# Double-Integrator Constraint Sets and Closed-Form Hilbert Projections for `(PDI)`

Constraint sets $\mathcal{A}$ (`diDynamicsSet`) and $\mathcal{B}$ (`diBoxSet`) for the double
integrator optimal control problem `(PDI)` from Section 3 (lines 339–374) and
their closed-form Hilbert nearest-point projections (eqs. (47)–(48),
lines 807–829) from Section 4.1 of Burachik--Caldwell--Kaya--Moursi
(*Best Approximation Optimal Control for Infeasible Double Integrator and Douglas--Rachford
Algorithm*, `arXiv:2602.07851v2`).

In Section 3, `(PDI)` is explicitly instantiated as a special case of Section 2's general linear
control setting (`controlAffineSet` and `controlBoxSet` on `L2Control 1`) with
`diA = !![0, 1; 0, 0]`, `diB = !![0; 1]`, affine boundary map `diBoundaryMap`, and box
`[diALo a, diAHi a] = [-a, a]`, transported into the scalar control space
`Lp ℝ 2 (volume.restrict (Icc 0 1))` along the canonical isometric linear equivalence
`l2ControlOneEquiv`.

## Main declarations

* `Papers.arxiv_2602_07851.diA`, `Papers.arxiv_2602_07851.diB`,
  `Papers.arxiv_2602_07851.diBoundaryMap`, `Papers.arxiv_2602_07851.diALo`,
  `Papers.arxiv_2602_07851.diAHi`, `Papers.arxiv_2602_07851.l2ControlOneEquiv`,
  `Papers.arxiv_2602_07851.diKalmanRank_eq_two`
* `Papers.arxiv_2602_07851.diDynamicsSet`,
  `Papers.arxiv_2602_07851.mem_diDynamicsSet_iff_controlAffineSet`,
  `Papers.arxiv_2602_07851.mem_diDynamicsSet_iff`,
  `Papers.arxiv_2602_07851.mem_diDynamicsSet_iff_integrals`,
  `Papers.arxiv_2602_07851.convex_diDynamicsSet`,
  `Papers.arxiv_2602_07851.isClosed_diDynamicsSet`,
  `Papers.arxiv_2602_07851.nonempty_diDynamicsSet`
* `Papers.arxiv_2602_07851.diBoxSet`,
  `Papers.arxiv_2602_07851.mem_diBoxSet_iff_controlBoxSet`,
  `Papers.arxiv_2602_07851.mem_diBoxSet_iff`,
  `Papers.arxiv_2602_07851.convex_diBoxSet`,
  `Papers.arxiv_2602_07851.isClosed_diBoxSet`,
  `Papers.arxiv_2602_07851.nonempty_diBoxSet`,
  `Papers.arxiv_2602_07851.isBestApproxPair_di_iff`,
  `Papers.arxiv_2602_07851.diBestApprox_bangBang_of_lti_rank`
* `Papers.arxiv_2602_07851.diProjACoeff1`, `Papers.arxiv_2602_07851.diProjACoeff2`,
  `Papers.arxiv_2602_07851.nearestPointProj_diDynamicsSet_ae_eq`,
  `Papers.arxiv_2602_07851.nearestPointProj_diBoxSet_ae_eq`

## Source correspondence

* `infeasible_DI.tex`:
  * Section 3, `(PDI)`: instantiation of `controlAffineSet` and `controlBoxSet`
    with `diA`, `diB`, Kalman rank 2, and convexity, closedness, and nonemptiness.
  * Section 4.1, eqs. (47)–(48): `diProjACoeff1`,
    `diProjACoeff2`, `nearestPointProj_diDynamicsSet_ae_eq`, `nearestPointProj_diBoxSet_ae_eq`.
-/

public section

open Filter MeasureTheory Set
open scoped InnerProductSpace Matrix Topology

namespace Papers.arxiv_2602_07851

section ConstraintSets

private lemma isFiniteMeasure_restrict_Icc : IsFiniteMeasure (volume.restrict (Icc (0 : ℝ) 1)) :=
  isFiniteMeasure_restrict.mpr measure_Icc_lt_top.ne

private lemma integrableOn_Icc_of_lp (u : Lp ℝ 2 (volume.restrict (Icc (0 : ℝ) 1))) :
    IntegrableOn u (Icc (0 : ℝ) 1) :=
  have : IsFiniteMeasure (volume.restrict (Icc (0 : ℝ) 1)) := isFiniteMeasure_restrict_Icc
  (Lp.memLp u).integrable fact_one_le_two_ennreal.elim

private lemma intervalIntegrable_of_lp (u : Lp ℝ 2 (volume.restrict (Icc (0 : ℝ) 1))) :
    IntervalIntegrable u volume 0 1 :=
  (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mpr (integrableOn_Icc_of_lp u)

private lemma intervalIntegrable_one_sub_mul_of_lp
    (u : Lp ℝ 2 (volume.restrict (Icc (0 : ℝ) 1))) :
    IntervalIntegrable (fun t ↦ (1 - t) * u t) volume 0 1 :=
  (intervalIntegrable_of_lp u).continuousOn_mul (by fun_prop)

private lemma ae_Ioc_of_ae_Icc {P : ℝ → Prop}
    (h : ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) 1), P t) :
    ∀ᵐ t, t ∈ uIoc (0 : ℝ) 1 → P t := by
  rw [uIoc_of_le zero_le_one, ← ae_restrict_iff' measurableSet_Ioc]
  rwa [Measure.restrict_congr_set Ioc_ae_eq_Icc]

private lemma integral_Icc_eq_intervalIntegral {f : ℝ → ℝ} :
    ∫ t, f t ∂volume.restrict (Icc (0 : ℝ) 1) = ∫ t in (0 : ℝ)..1, f t := by
  rw [intervalIntegral.integral_of_le zero_le_one, Measure.restrict_congr_set Ioc_ae_eq_Icc]

private lemma memLp_of_continuousOn_Icc_real {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 1)) :
    MemLp f 2 (volume.restrict (Icc (0 : ℝ) 1)) := by
  have : IsFiniteMeasure (volume.restrict (Icc (0 : ℝ) 1)) := isFiniteMeasure_restrict_Icc
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  refine MemLp.of_bound (hf.aestronglyMeasurable measurableSet_Icc) (max M 0) ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  exact (hM t ht).trans (le_max_left M 0)

private lemma intervalIntegral_toLp_eq {f : ℝ → ℝ}
    (hf : MemLp f 2 (volume.restrict (Icc (0 : ℝ) 1))) :
    (∫ t in (0 : ℝ)..1, (hf.toLp f : ℝ → ℝ) t) = ∫ t in (0 : ℝ)..1, f t :=
  intervalIntegral.integral_congr_ae (ae_Ioc_of_ae_Icc hf.coeFn_toLp)

private lemma intervalIntegral_one_sub_mul_toLp_eq {f : ℝ → ℝ}
    (hf : MemLp f 2 (volume.restrict (Icc (0 : ℝ) 1))) :
    (∫ t in (0 : ℝ)..1, (1 - t) * (hf.toLp f : ℝ → ℝ) t) =
      ∫ t in (0 : ℝ)..1, (1 - t) * f t := by
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [ae_Ioc_of_ae_Icc hf.coeFn_toLp] with t ht hm; rw [ht hm]

private lemma integral_affine_zero_one (c₁ c₂ : ℝ) :
    (∫ t in (0 : ℝ)..1, (c₁ * t + c₂)) = c₁ / 2 + c₂ := by
  have hp : ∀ t, HasDerivAt (fun x : ℝ ↦ c₁ / 2 * x ^ 2 + c₂ * x) (c₁ * t + c₂) t := fun t ↦ by
    have hd := ((hasDerivAt_pow 2 t).const_mul (c₁ / 2)).add ((hasDerivAt_id' t).const_mul c₂)
    convert hd using 1; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hp t)
    (by apply Continuous.intervalIntegrable; fun_prop)]
  norm_num

private lemma integral_one_sub_mul_affine_zero_one (c₁ c₂ : ℝ) :
    (∫ t in (0 : ℝ)..1, (1 - t) * (c₁ * t + c₂)) = c₁ / 6 + c₂ / 2 := by
  have hrew : (fun t : ℝ ↦ (1 - t) * (c₁ * t + c₂)) =
      fun t : ℝ ↦ c₁ * t + c₂ - c₁ * t ^ 2 - c₂ * t := by ext t; ring
  rw [hrew]
  have hp : ∀ t, HasDerivAt (fun x : ℝ ↦ c₁ / 2 * x ^ 2 + c₂ * x - c₁ / 3 * x ^ 3 - c₂ / 2 * x ^ 2)
      (c₁ * t + c₂ - c₁ * t ^ 2 - c₂ * t) t := fun t ↦ by
    have hd := ((((hasDerivAt_pow 2 t).const_mul (c₁ / 2)).add
      ((hasDerivAt_id' t).const_mul c₂)).sub ((hasDerivAt_pow 3 t).const_mul (c₁ / 3))).sub
      ((hasDerivAt_pow 2 t).const_mul (c₂ / 2))
    convert hd using 1; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hp t)
    (by apply Continuous.intervalIntegrable; fun_prop)]
  norm_num; ring

/-! ### Double-Integrator Instantiation of Section 2 General Linear Control Sets -/

/-- State matrix `A = !![0, 1; 0, 0]` for the double integrator `(PDI)` (Section 3). -/
@[expose] def diA : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 0, 0]

/-- Definitional unfolding of `diA`. -/
lemma diA_def : diA = !![(0 : ℝ), 1; 0, 0] := rfl

/-- Input matrix `B = !![0; 1]` for the double integrator `(PDI)` (Section 3). -/
@[expose] def diB : Matrix (Fin 2) (Fin 1) ℝ := !![0; 1]

/-- Definitional unfolding of `diB`. -/
lemma diB_def : diB = !![(0 : ℝ); 1] := rfl

/-- Affine boundary map `(x₀, x₁) ↦ (x₀(0) - s₀, x₁(0) - sf, x₀(1) - v₀, x₁(1) - vf)` for
Problem `(PDI)`. -/
noncomputable def diBoundaryMap (s₀ sf v₀ vf : ℝ) :
    (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) →ᵃ[ℝ] EuclideanSpace ℝ (Fin 4) where
  toFun p := WithLp.toLp 2 ![p.1 0 - s₀, p.2 0 - sf, p.1 1 - v₀, p.2 1 - vf]
  linear :=
    { toFun := fun p ↦ WithLp.toLp 2 ![p.1 0, p.2 0, p.1 1, p.2 1]
      map_add' := fun p q ↦ by ext i; fin_cases i <;> simp
      map_smul' := fun c p ↦ by ext i; fin_cases i <;> simp }
  map_vadd' := fun p v ↦ by
    ext i
    fin_cases i <;> simp [add_sub_assoc]

/-- Evaluation formula for `diBoundaryMap`. -/
lemma diBoundaryMap_apply (s₀ sf v₀ vf : ℝ)
    (p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :
    diBoundaryMap s₀ sf v₀ vf p =
      WithLp.toLp 2 ![p.1 0 - s₀, p.2 0 - sf, p.1 1 - v₀, p.2 1 - vf] := by
  simp [diBoundaryMap]

/-- Lower box bound `-a` in `ℝ¹` for `(PDI)`. -/
noncomputable def diALo (a : ℝ) : ℝ → EuclideanSpace ℝ (Fin 1) :=
  fun _ ↦ WithLp.toLp 2 fun _ ↦ -a

/-- Upper box bound `a` in `ℝ¹` for `(PDI)`. -/
noncomputable def diAHi (a : ℝ) : ℝ → EuclideanSpace ℝ (Fin 1) :=
  fun _ ↦ WithLp.toLp 2 fun _ ↦ a

@[simp] lemma diALo_apply (a t : ℝ) (i : Fin 1) : diALo a t i = -a := by
  simp [diALo]

@[simp] lemma diAHi_apply (a t : ℝ) (i : Fin 1) : diAHi a t i = a := by
  simp [diAHi]

lemma continuousOn_diALo (a : ℝ) : ContinuousOn (diALo a) (Icc 0 1) := continuousOn_const

lemma continuousOn_diAHi (a : ℝ) : ContinuousOn (diAHi a) (Icc 0 1) := continuousOn_const

lemma diBoundaryMap_eq_zero_iff (s₀ sf v₀ vf : ℝ)
    (x₀ x₁ : EuclideanSpace ℝ (Fin 2)) :
    diBoundaryMap s₀ sf v₀ vf (x₀, x₁) = 0 ↔
      x₀ 0 = s₀ ∧ x₁ 0 = sf ∧ x₀ 1 = v₀ ∧ x₁ 1 = vf := by
  simp only [diBoundaryMap, AffineMap.coe_mk, PiLp.ext_iff, PiLp.zero_apply]
  constructor
  · intro h
    refine ⟨sub_eq_zero.mp ?_, sub_eq_zero.mp ?_, sub_eq_zero.mp ?_, sub_eq_zero.mp ?_⟩
    · simpa using h 0
    · simpa using h 1
    · simpa using h 2
    · simpa using h 3
  · rintro ⟨h0, h1, h2, h3⟩ i
    fin_cases i <;> simp [h0, h1, h2, h3]

/-- Kalman controllability matrix `[b | A b]` of `(diA, diB)` has full rank `2` (Section 3,
line 355). -/
theorem diKalmanRank_eq_two : (kalmanColMatrix diA (matrixColVec diB 0)).rank = 2 := by
  let M : Matrix (Fin 2) (Fin 2) ℝ := kalmanColMatrix diA (matrixColVec diB 0)
  have hM : M = !![0, 1; 1, 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [M, kalmanColMatrix_apply, diA, diB, matrixColVec_def, Matrix.mulVec, dotProduct]
  have hdet : M.det ≠ 0 := by rw [hM]; norm_num [Matrix.det_fin_two]
  have hunit : IsUnit M := (Matrix.isUnit_iff_isUnit_det M).mpr (Ne.isUnit hdet)
  have hmul : M * M⁻¹ = 1 :=
    Matrix.mul_nonsing_inv M ((Matrix.isUnit_iff_isUnit_det M).mp hunit)
  have hrange : LinearMap.range M.mulVecLin = ⊤ := by
    rw [eq_top_iff]
    intro y _
    refine ⟨M⁻¹ *ᵥ y, ?_⟩
    change M *ᵥ (M⁻¹ *ᵥ y) = y
    rw [Matrix.mulVec_mulVec, hmul, Matrix.one_mulVec]
  change Module.finrank ℝ (LinearMap.range M.mulVecLin) = 2
  rw [hrange, finrank_top, Module.finrank_fintype_fun_eq_card, Fintype.card_fin]

private noncomputable def euclOneToRealCLM : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ :=
  EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)

private noncomputable def realToEuclOneCLM : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ WithLp.toLp 2 fun _ : Fin 1 ↦ x
      map_add' := fun x y ↦ by ext i; simp
      map_smul' := fun c x ↦ by ext i; simp }

private noncomputable def l2ControlOneEquivAux :
    Lp (EuclideanSpace ℝ (Fin 1)) 2 (volume.restrict (Icc (0 : ℝ) 1)) ≃ₗᵢ[ℝ]
      Lp ℝ 2 (volume.restrict (Icc (0 : ℝ) 1)) where
  toFun u := euclOneToRealCLM.compLpL (p := 2) (μ := volume.restrict (Icc (0 : ℝ) 1)) u
  invFun v := realToEuclOneCLM.compLp v
  map_add' u₁ u₂ :=
    (euclOneToRealCLM.compLpL (p := 2) (μ := volume.restrict (Icc (0 : ℝ) 1))).map_add u₁ u₂
  map_smul' c u :=
    (euclOneToRealCLM.compLpL (p := 2) (μ := volume.restrict (Icc (0 : ℝ) 1))).map_smul c u
  left_inv u := by
    refine Lp.ext ?_
    filter_upwards [realToEuclOneCLM.coeFn_compLp' (euclOneToRealCLM.compLp u),
      euclOneToRealCLM.coeFn_compLp' u] with t h1 h2
    change (realToEuclOneCLM.compLp (euclOneToRealCLM.compLp u) :
      ℝ → EuclideanSpace ℝ (Fin 1)) t = u t
    rw [h1, h2]
    ext i
    rw [Fin.eq_zero i]
    rfl
  right_inv v := by
    refine Lp.ext ?_
    filter_upwards [euclOneToRealCLM.coeFn_compLp' (realToEuclOneCLM.compLp v),
      realToEuclOneCLM.coeFn_compLp' v] with t h1 h2
    change (euclOneToRealCLM.compLp (realToEuclOneCLM.compLp v) : ℝ → ℝ) t = v t
    rw [h1, h2]
    rfl
  norm_map' u := by
    have hsq : ‖euclOneToRealCLM.compLp u‖ ^ 2 = ‖u‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, L2.inner_def, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [euclOneToRealCLM.coeFn_compLp' u] with t ht
      rw [ht]
      have hnorm : ‖(u t : EuclideanSpace ℝ (Fin 1))‖ ^ 2 = (u t 0) ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_one]
        simp [Real.norm_eq_abs]
      rw [real_inner_self_eq_norm_sq (u t : EuclideanSpace ℝ (Fin 1)), hnorm]
      simp [euclOneToRealCLM]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- Canonical isometric linear equivalence `L2Control 1 ≃ₗᵢ[ℝ] Lp ℝ 2 (volume.restrict (Icc 0 1))`
identifying `ℝ¹`-valued controls with scalar `L²([0, 1]; ℝ)` controls. -/
noncomputable def l2ControlOneEquiv :
    L2Control 1 ≃ₗᵢ[ℝ] Lp ℝ 2 (volume.restrict (Icc (0 : ℝ) 1)) :=
  l2ControlOneEquivAux

lemma l2ControlOneEquiv_ae_eq (u : L2Control 1) :
    (l2ControlOneEquiv u) =ᵐ[volume.restrict (Icc (0 : ℝ) 1)] fun t ↦ u t 0 :=
  euclOneToRealCLM.coeFn_compLp' u

lemma l2ControlOneEquiv_symm_ae_eq (v : Lp ℝ 2 (volume.restrict (Icc (0 : ℝ) 1))) :
    (l2ControlOneEquiv.symm v) =ᵐ[volume.restrict (Icc (0 : ℝ) 1)]
      fun t ↦ WithLp.toLp 2 fun _ : Fin 1 ↦ v t :=
  realToEuclOneCLM.coeFn_compLp' v

/-- The affine dynamics constraint set `diDynamicsSet s₀ sf v₀ vf` in
`Lp ℝ 2 (volume.restrict (Set.Icc (0 : ℝ) 1))`, obtained by instantiating `controlAffineSet`
on `L2Control 1` with `(diA, diB, diBoundaryMap s₀ sf v₀ vf)` and transporting along
`l2ControlOneEquiv`. -/
noncomputable def diDynamicsSet (s₀ sf v₀ vf : ℝ) :
    Set (Lp ℝ 2 (volume.restrict (Icc (0 : ℝ) 1))) :=
  l2ControlOneEquiv ''
    controlAffineSet (fun _ ↦ diA) (fun _ ↦ diB) (diBoundaryMap s₀ sf v₀ vf)

/-- Definitional unfolding of `diDynamicsSet` as the `l2ControlOneEquiv`-image of the
Section 2 `controlAffineSet` instantiation. -/
lemma diDynamicsSet_def (s₀ sf v₀ vf : ℝ) :
    diDynamicsSet s₀ sf v₀ vf =
      l2ControlOneEquiv ''
        controlAffineSet (fun _ ↦ diA) (fun _ ↦ diB) (diBoundaryMap s₀ sf v₀ vf) := by
  simp [diDynamicsSet]

/-- Membership characterization of `diDynamicsSet` in terms of `controlAffineSet` on
`L2Control 1`. -/
lemma mem_diDynamicsSet_iff_controlAffineSet {s₀ sf v₀ vf : ℝ}
    {u : Lp ℝ 2 (volume.restrict (Icc (0 : ℝ) 1))} :
    u ∈ diDynamicsSet s₀ sf v₀ vf ↔
      l2ControlOneEquiv.symm u ∈
        controlAffineSet (fun _ ↦ diA) (fun _ ↦ diB) (diBoundaryMap s₀ sf v₀ vf) := by
  constructor
  · rintro ⟨w, hw, rfl⟩
    simpa only [LinearIsometryEquiv.symm_apply_apply] using hw
  · intro h
    exact ⟨l2ControlOneEquiv.symm u, h, l2ControlOneEquiv.apply_symm_apply u⟩

private lemma di_lin_apply (x u : EuclideanSpace ℝ (Fin 2)) (w : EuclideanSpace ℝ (Fin 1)) :
    u = diA.toEuclideanLin x + diB.toEuclideanLin w ↔ u 0 = x 1 ∧ u 1 = w 0 := by
  rw [PiLp.ext_iff, Fin.forall_fin_two]
  simp [diA, diB, Matrix.toEuclideanLin, Matrix.mulVec, dotProduct]

/-- Membership characterization of `diDynamicsSet` via scalar Carathéodory trajectories
`(x₁, x₂)` solving `x₁' = x₂`, `x₂' = u` a.e. -/
@[grind =]
lemma mem_diDynamicsSet_iff {s₀ sf v₀ vf : ℝ}
    {u : Lp ℝ 2 (volume.restrict (Icc (0 : ℝ) 1))} :
    u ∈ diDynamicsSet s₀ sf v₀ vf ↔
      ∃ x₁ x₂ : ℝ → ℝ,
        AbsolutelyContinuousOnInterval x₁ 0 1 ∧
        AbsolutelyContinuousOnInterval x₂ 0 1 ∧
        (∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) 1), HasDerivAt x₁ (x₂ t) t) ∧
        (∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) 1), HasDerivAt x₂ (u t) t) ∧
        x₁ 0 = s₀ ∧ x₁ 1 = sf ∧ x₂ 0 = v₀ ∧ x₂ 1 = vf := by
  rw [mem_diDynamicsSet_iff_controlAffineSet, mem_controlAffineSet_iff]
  constructor
  · rintro ⟨x, hode, hbc⟩
    refine ⟨fun t ↦ x t 0, fun t ↦ x t 1, ?_, ?_, ?_, ?_, ?_⟩
    · have hlip : LipschitzWith 1 (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) :=
        LipschitzWith.of_dist_le_mul fun v₁ v₂ ↦ by
          rw [NNReal.coe_one, one_mul, Real.dist_eq, dist_eq_norm]
          exact (Real.norm_eq_abs _).symm.trans_le (PiLp.norm_apply_le (v₁ - v₂) 0)
      exact hlip.comp_absolutelyContinuousOnInterval x.absolutelyContinuousOnInterval
    · have hlip : LipschitzWith 1 (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) :=
        LipschitzWith.of_dist_le_mul fun v₁ v₂ ↦ by
          rw [NNReal.coe_one, one_mul, Real.dist_eq, dist_eq_norm]
          exact (Real.norm_eq_abs _).symm.trans_le (PiLp.norm_apply_le (v₁ - v₂) 1)
      exact hlip.comp_absolutelyContinuousOnInterval x.absolutelyContinuousOnInterval
    · filter_upwards [x.ae_hasDerivAt, hode] with t hdt hot
      have hcoord := ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt.comp_hasDerivAt t
        hdt)
      rw [di_lin_apply] at hot
      exact hcoord.congr_deriv (by simp [hot.1])
    · filter_upwards [x.ae_hasDerivAt, hode, l2ControlOneEquiv_symm_ae_eq u] with t hdt hot hsym
      have hcoord := ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt.comp_hasDerivAt t
        hdt)
      rw [di_lin_apply] at hot
      have hu_eq : (l2ControlOneEquiv.symm u) t 0 = u t := by
        have := congrArg (fun f : EuclideanSpace ℝ (Fin 1) ↦ f 0) hsym
        simpa using this
      exact hcoord.congr_deriv (by simp [hot.2, hu_eq])
    · exact (diBoundaryMap_eq_zero_iff s₀ sf v₀ vf (x 0) (x 1)).mp hbc
  · rintro ⟨x₁, x₂, hx₁_ac, hx₂_ac, hd₁, hd₂, h10, h11, h20, h21⟩
    let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
    let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 (1 : ℝ)
    let xFun : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ x₁ t • e₀ + x₂ t • e₁
    let dFun : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ x₂ t • e₀ + u t • e₁
    have hxFun_coord : ∀ t (i : Fin 2), xFun t i = if i = 0 then x₁ t else x₂ t := fun t i ↦ by
      fin_cases i <;> simp [xFun, e₀, e₁]
    have hdFun_coord : ∀ t (i : Fin 2), dFun t i = if i = 0 then x₂ t else u t := fun t i ↦ by
      fin_cases i <;> simp [dFun, e₀, e₁]
    have hsmul0 : LipschitzWith (Real.toNNReal ‖e₀‖) (fun c : ℝ ↦ c • e₀) :=
      LipschitzWith.of_dist_le_mul fun c₁ c₂ ↦ by
        rw [Real.coe_toNNReal _ (norm_nonneg _), Real.dist_eq, dist_eq_norm, ← sub_smul,
          norm_smul, Real.norm_eq_abs, mul_comm]
    have hsmul1 : LipschitzWith (Real.toNNReal ‖e₁‖) (fun c : ℝ ↦ c • e₁) :=
      LipschitzWith.of_dist_le_mul fun c₁ c₂ ↦ by
        rw [Real.coe_toNNReal _ (norm_nonneg _), Real.dist_eq, dist_eq_norm, ← sub_smul,
          norm_smul, Real.norm_eq_abs, mul_comm]
    have hxFun_ac : AbsolutelyContinuousOnInterval xFun 0 1 :=
      (hsmul0.comp_absolutelyContinuousOnInterval hx₁_ac).add
        (hsmul1.comp_absolutelyContinuousOnInterval hx₂_ac)
    have hdFun_ae : ∀ᵐ t ∂unitIntervalMeasure, HasDerivAt xFun (dFun t) t := by
      filter_upwards [hd₁, hd₂] with t h1 h2
      exact (h1.smul_const e₀).add (h2.smul_const e₁)
    have hderiv_ae : deriv xFun =ᵐ[unitIntervalMeasure] dFun := by
      filter_upwards [hdFun_ae] with t ht
      exact ht.deriv
    have hx₂_cont : ContinuousOn x₂ (Icc 0 1) := by
      simpa [uIcc_of_le zero_le_one] using hx₂_ac.continuousOn
    have hx₂_memLp : MemLp x₂ 2 unitIntervalMeasure := memLp_of_continuousOn_Icc_real hx₂_cont
    have hx₂_vec : MemLp (fun t ↦ x₂ t • e₀) 2 unitIntervalMeasure :=
      (ContinuousLinearMap.toSpanSingleton ℝ e₀).comp_memLp' hx₂_memLp
    have hu_vec : MemLp (fun t ↦ u t • e₁) 2 unitIntervalMeasure :=
      (ContinuousLinearMap.toSpanSingleton ℝ e₁).comp_memLp
        (u : Lp ℝ 2 unitIntervalMeasure)
    have hdFun_memLp : MemLp dFun 2 unitIntervalMeasure := hx₂_vec.add hu_vec
    have hdx_memLp : MemLp (deriv xFun) 2 unitIntervalMeasure :=
      (memLp_congr_ae hderiv_ae.symm).mp hdFun_memLp
    obtain ⟨x, hx_eqOn, hx_deriv⟩ :=
      exists_sobolevW12_of_absolutelyContinuousOnInterval hxFun_ac hdx_memLp
    refine ⟨x, ?_, ?_⟩
    · filter_upwards [hx_deriv, hderiv_ae, ae_restrict_mem measurableSet_Icc,
        l2ControlOneEquiv_symm_ae_eq u] with t hxd hda ht hsym
      have hxt : x t = xFun t := hx_eqOn ht
      rw [hxd, hda, di_lin_apply]
      have hu_eq : (l2ControlOneEquiv.symm u) t 0 = u t := by
        have := congrArg (fun f : EuclideanSpace ℝ (Fin 1) ↦ f 0) hsym
        simpa using this
      rw [hdFun_coord t 0, hdFun_coord t 1, hxt, hxFun_coord t 1, hu_eq]
      exact ⟨rfl, rfl⟩
    · rw [diBoundaryMap_eq_zero_iff]
      have hx0 := hx_eqOn (left_mem_Icc.mpr zero_le_one)
      have hx1 := hx_eqOn (right_mem_Icc.mpr zero_le_one)
      simp only [hx0, hx1, hxFun_coord]
      exact ⟨h10, h11, h20, h21⟩

private lemma ac_one_sub : AbsolutelyContinuousOnInterval (fun t : ℝ ↦ 1 - t) 0 1 := by
  have h : LipschitzWith 1 (fun t : ℝ ↦ 1 - t) := LipschitzWith.of_dist_le_mul fun x y ↦ by
    rw [Real.dist_eq, Real.dist_eq, show (1 - x) - (1 - y) = -(x - y) by ring, abs_neg,
      NNReal.coe_one, one_mul]
  exact h.lipschitzOnWith.absolutelyContinuousOnInterval

private lemma ae_hasDerivAt_one_sub :
    ∀ᵐ t : ℝ, t ∈ uIoc (0 : ℝ) 1 → HasDerivAt (fun τ : ℝ ↦ 1 - τ) (-1) t :=
  ae_of_all _ fun t _ ↦ by simpa using (hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id' t)

/-- Integral moment characterization of `diDynamicsSet`. -/
theorem mem_diDynamicsSet_iff_integrals {s₀ sf v₀ vf : ℝ}
    {u : Lp ℝ 2 (volume.restrict (Icc (0 : ℝ) 1))} :
    u ∈ diDynamicsSet s₀ sf v₀ vf ↔
      (∫ t in (0 : ℝ)..1, u t = vf - v₀) ∧
        (∫ t in (0 : ℝ)..1, (1 - t) * u t = sf - s₀ - v₀) := by
  rw [mem_diDynamicsSet_iff]
  have hu_int : IntegrableOn u (Icc (0 : ℝ) 1) := integrableOn_Icc_of_lp u
  constructor
  · rintro ⟨x₁, x₂, hx₁, hx₂, hd₁, hd₂, h10, h11, h20, h21⟩
    have hx₂_eq :=
      (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
        zero_le_one hu_int).mp ⟨hx₂, hd₂⟩
    have hfirst : ∫ t in (0 : ℝ)..1, u t = vf - v₀ := by
      have h := hx₂_eq 1 ⟨zero_le_one, le_rfl⟩; linarith
    have hx₂_int : IntegrableOn x₂ (Icc (0 : ℝ) 1) := by
      have hc := hx₂.continuousOn; rw [uIcc_of_le zero_le_one] at hc; exact hc.integrableOn_Icc
    have hx₁_eq :=
      (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
        zero_le_one hx₂_int).mp ⟨hx₁, hd₁⟩
    have hx₁_int : ∫ t in (0 : ℝ)..1, x₂ t = sf - s₀ := by
      have h := hx₁_eq 1 ⟨zero_le_one, le_rfl⟩; linarith
    have hibp := ac_one_sub.integral_mul_deriv_eq_deriv_mul_of_ae_hasDerivAt hx₂
      ae_hasDerivAt_one_sub (ae_Ioc_of_ae_Icc hd₂)
    have hneg : ∫ t in (0 : ℝ)..1, (-1 : ℝ) * x₂ t = -(sf - s₀) := by
      rw [intervalIntegral.integral_const_mul, hx₁_int]; ring
    exact ⟨hfirst, by linarith⟩
  · rintro ⟨h1, h2⟩
    let x₂ : ℝ → ℝ := fun t ↦ v₀ + ∫ τ in (0 : ℝ)..t, u τ
    have hx₂_prop :=
      (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
        (x := x₂) zero_le_one hu_int).mpr fun t _ ↦ by simp [x₂]
    have hx₂_int : IntegrableOn x₂ (Icc (0 : ℝ) 1) := by
      have hc := hx₂_prop.1.continuousOn; rw [uIcc_of_le zero_le_one] at hc
      exact hc.integrableOn_Icc
    let x₁ : ℝ → ℝ := fun t ↦ s₀ + ∫ τ in (0 : ℝ)..t, x₂ τ
    have hx₁_prop :=
      (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
        (x := x₁) zero_le_one hx₂_int).mpr fun t _ ↦ by simp [x₁]
    have hibp := ac_one_sub.integral_mul_deriv_eq_deriv_mul_of_ae_hasDerivAt hx₂_prop.1
      ae_hasDerivAt_one_sub (ae_Ioc_of_ae_Icc hx₂_prop.2)
    have hneg : ∫ t in (0 : ℝ)..1, (-1 : ℝ) * x₂ t = -(∫ t in (0 : ℝ)..1, x₂ t) := by
      rw [intervalIntegral.integral_const_mul]; ring
    exact ⟨x₁, x₂, hx₁_prop.1, hx₂_prop.1, hx₁_prop.2, hx₂_prop.2, by simp [x₁],
      by dsimp only [x₁]; linarith [show x₂ 0 = v₀ by simp [x₂], show x₂ 1 = vf by simp [x₂, h1]],
      by simp [x₂], by simp [x₂, h1]⟩

private lemma toLp_mem_diDynamicsSet_of_integrals {s₀ sf v₀ vf : ℝ} {f : ℝ → ℝ}
    (hf : MemLp f 2 (volume.restrict (Icc (0 : ℝ) 1)))
    (h1 : ∫ t in (0 : ℝ)..1, f t = vf - v₀)
    (h2 : ∫ t in (0 : ℝ)..1, (1 - t) * f t = sf - s₀ - v₀) :
    hf.toLp f ∈ diDynamicsSet s₀ sf v₀ vf := by
  rw [mem_diDynamicsSet_iff_integrals, intervalIntegral_toLp_eq,
    intervalIntegral_one_sub_mul_toLp_eq]
  exact ⟨h1, h2⟩

/-- `diDynamicsSet s₀ sf v₀ vf` is convex (transported from `convex_controlAffineSet`). -/
theorem convex_diDynamicsSet (s₀ sf v₀ vf : ℝ) :
    Convex ℝ (diDynamicsSet s₀ sf v₀ vf) :=
  (convex_controlAffineSet (fun _ ↦ diA) (fun _ ↦ diB) (diBoundaryMap s₀ sf v₀ vf)).linear_image
    l2ControlOneEquiv.toLinearMap

/-- `diDynamicsSet s₀ sf v₀ vf` is closed (transported from `isClosed_controlAffineSet`). -/
theorem isClosed_diDynamicsSet (s₀ sf v₀ vf : ℝ) :
    IsClosed (diDynamicsSet s₀ sf v₀ vf) := by
  have hpre : diDynamicsSet s₀ sf v₀ vf =
      l2ControlOneEquiv.symm ⁻¹'
        controlAffineSet (fun _ ↦ diA) (fun _ ↦ diB) (diBoundaryMap s₀ sf v₀ vf) := by
    ext u
    exact mem_diDynamicsSet_iff_controlAffineSet
  rw [hpre]
  exact (isClosed_controlAffineSet continuousOn_const continuousOn_const
    (diBoundaryMap s₀ sf v₀ vf)).preimage l2ControlOneEquiv.symm.continuous

/-- `diDynamicsSet s₀ sf v₀ vf` is nonempty for all boundary data. -/
theorem nonempty_diDynamicsSet (s₀ sf v₀ vf : ℝ) : (diDynamicsSet s₀ sf v₀ vf).Nonempty := by
  let α : ℝ := 6 * (v₀ + vf) - 12 * (sf - s₀)
  let β : ℝ := 6 * (sf - s₀) - 4 * v₀ - 2 * vf
  refine ⟨_, toLp_mem_diDynamicsSet_of_integrals
    (memLp_of_continuousOn_Icc_real
      (by fun_prop : ContinuousOn (fun t : ℝ ↦ α * t + β) (Icc 0 1))) ?_ ?_⟩
  · rw [integral_affine_zero_one]; dsimp only [α, β]; ring
  · rw [integral_one_sub_mul_affine_zero_one]; dsimp only [α, β]; ring

/-- The $L^2$ box constraint set `diBoxSet a` for Problem `(PDI)`, obtained by instantiating
`controlBoxSet` on `L2Control 1` with bounds `[diALo a, diAHi a]` (`[-a, a]`) and transporting
along `l2ControlOneEquiv`. -/
noncomputable def diBoxSet (a : ℝ) : Set (Lp ℝ 2 (volume.restrict (Icc (0 : ℝ) 1))) :=
  l2ControlOneEquiv '' controlBoxSet (diALo a) (diAHi a)

/-- Definitional unfolding of `diBoxSet` as the `l2ControlOneEquiv`-image of `controlBoxSet`. -/
lemma diBoxSet_def (a : ℝ) :
    diBoxSet a = l2ControlOneEquiv '' controlBoxSet (diALo a) (diAHi a) := by
  simp [diBoxSet]

/-- Membership characterization of `diBoxSet` in terms of `controlBoxSet` on `L2Control 1`. -/
lemma mem_diBoxSet_iff_controlBoxSet {a : ℝ}
    {u : Lp ℝ 2 (volume.restrict (Icc (0 : ℝ) 1))} :
    u ∈ diBoxSet a ↔ l2ControlOneEquiv.symm u ∈ controlBoxSet (diALo a) (diAHi a) := by
  constructor
  · rintro ⟨w, hw, rfl⟩
    simpa only [LinearIsometryEquiv.symm_apply_apply] using hw
  · intro h
    exact ⟨l2ControlOneEquiv.symm u, h, l2ControlOneEquiv.apply_symm_apply u⟩

/-- Membership characterization of `diBoxSet`. -/
@[simp, grind =]
lemma mem_diBoxSet_iff {a : ℝ} {u : Lp ℝ 2 (volume.restrict (Icc (0 : ℝ) 1))} :
    u ∈ diBoxSet a ↔ ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) 1), |u t| ≤ a := by
  rw [mem_diBoxSet_iff_controlBoxSet, mem_controlBoxSet_iff]
  change (∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) 1),
    ∀ i : Fin 1, diALo a t i ≤ (l2ControlOneEquiv.symm u) t i ∧
      (l2ControlOneEquiv.symm u) t i ≤ diAHi a t i) ↔ _
  constructor
  · intro h
    filter_upwards [h, l2ControlOneEquiv_symm_ae_eq u] with t ht hsym
    have h0 := ht 0
    have hu_eq : (l2ControlOneEquiv.symm u) t 0 = u t := by
      have := congrArg (fun f : EuclideanSpace ℝ (Fin 1) ↦ f 0) hsym
      simpa using this
    rw [hu_eq, diALo_apply, diAHi_apply] at h0
    exact abs_le.mpr h0
  · intro h
    filter_upwards [h, l2ControlOneEquiv_symm_ae_eq u] with t ht hsym i
    rw [Fin.eq_zero i]
    have hu_eq : (l2ControlOneEquiv.symm u) t 0 = u t := by
      have := congrArg (fun f : EuclideanSpace ℝ (Fin 1) ↦ f 0) hsym
      simpa using this
    rw [hu_eq, diALo_apply, diAHi_apply]
    exact abs_le.mp ht

/-- `diBoxSet a` is convex (transported from `convex_controlBoxSet`). -/
theorem convex_diBoxSet (a : ℝ) : Convex ℝ (diBoxSet a) :=
  (convex_controlBoxSet (diALo a) (diAHi a)).linear_image l2ControlOneEquiv.toLinearMap

/-- `diBoxSet a` is closed (transported from `isClosed_controlBoxSet`). -/
theorem isClosed_diBoxSet (a : ℝ) : IsClosed (diBoxSet a) := by
  have hpre : diBoxSet a = l2ControlOneEquiv.symm ⁻¹' controlBoxSet (diALo a) (diAHi a) := by
    ext u
    exact mem_diBoxSet_iff_controlBoxSet
  rw [hpre]
  exact (isClosed_controlBoxSet (diALo a) (diAHi a)).preimage l2ControlOneEquiv.symm.continuous

/-- `diBoxSet a` is nonempty whenever `0 ≤ a` (transported from `nonempty_controlBoxSet`). -/
theorem nonempty_diBoxSet {a : ℝ} (ha : 0 ≤ a) : (diBoxSet a).Nonempty := by
  have hne : (controlBoxSet (diALo a) (diAHi a)).Nonempty :=
    nonempty_controlBoxSet (continuousOn_diALo a)
      (fun t _ i ↦ by rw [diALo_apply, diAHi_apply]; linarith)
  obtain ⟨u, hu⟩ := hne
  exact ⟨l2ControlOneEquiv u, u, hu, rfl⟩

/-- Isometric equivalence between `IsBestApproxPair` on the Section 2 `L2Control 1` instantiation
and `IsBestApproxPair` on `(diDynamicsSet s₀ sf v₀ vf, diBoxSet a)`. -/
theorem isBestApproxPair_di_iff {s₀ sf v₀ vf a : ℝ} (uA uB : L2Control 1) :
    IsBestApproxPair (diDynamicsSet s₀ sf v₀ vf) (diBoxSet a)
        (l2ControlOneEquiv uA) (l2ControlOneEquiv uB) ↔
      IsBestApproxPair (controlAffineSet (fun _ ↦ diA) (fun _ ↦ diB) (diBoundaryMap s₀ sf v₀ vf))
        (controlBoxSet (diALo a) (diAHi a)) uA uB := by
  have hnorm : ∀ x y : L2Control 1, ‖l2ControlOneEquiv x - l2ControlOneEquiv y‖ = ‖x - y‖ :=
    fun x y ↦ by rw [← map_sub, l2ControlOneEquiv.norm_map]
  simp only [isBestApproxPair_iff, mem_diDynamicsSet_iff_controlAffineSet,
    mem_diBoxSet_iff_controlBoxSet, LinearIsometryEquiv.symm_apply_apply]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ⟨fun h wA hwA wB hwB ↦ ?_,
    fun h wA hwA wB hwB ↦ ?_⟩
  · simpa only [hnorm] using
      h (l2ControlOneEquiv wA) (by simpa using hwA) (l2ControlOneEquiv wB) (by simpa using hwB)
  · have h' := h (l2ControlOneEquiv.symm wA) hwA (l2ControlOneEquiv.symm wB) hwB
    rw [← hnorm (l2ControlOneEquiv.symm wA) (l2ControlOneEquiv.symm wB),
      l2ControlOneEquiv.apply_symm_apply, l2ControlOneEquiv.apply_symm_apply, ← hnorm uA uB] at h'
    exact h'

/-- Direct deduction from Theorem 1 (`bestApprox_bangBang_of_lti_rank`) and `diKalmanRank_eq_two`:
whenever `(PDI)` is infeasible (`diDynamicsSet ∩ diBoxSet = ∅`), any best approximation pair
`(uA, uB)` admits constants `c₁, c₂ : ℝ` such that `uA - uB =ᵐ c₁ * t + c₂` and
`uB =ᵐ if 0 ≤ c₁ * t + c₂ then a else -a` (Section 3, eq. (16)). -/
theorem diBestApprox_bangBang_of_lti_rank {s₀ sf v₀ vf a : ℝ}
    (hdisj : diDynamicsSet s₀ sf v₀ vf ∩ diBoxSet a = ∅)
    {uA uB : Lp ℝ 2 (volume.restrict (Icc (0 : ℝ) 1))}
    (hbest : IsBestApproxPair (diDynamicsSet s₀ sf v₀ vf) (diBoxSet a) uA uB) :
    ∃ c₁ c₂ : ℝ,
      (uA - uB =ᵐ[volume.restrict (Icc (0 : ℝ) 1)] fun t ↦ c₁ * t + c₂) ∧
      (∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) 1),
        uB t = if 0 ≤ c₁ * t + c₂ then a else -a) := by
  let uA1 : L2Control 1 := l2ControlOneEquiv.symm uA
  let uB1 : L2Control 1 := l2ControlOneEquiv.symm uB
  have hbest1 : IsBestApproxPair
      (controlAffineSet (fun _ ↦ diA) (fun _ ↦ diB) (diBoundaryMap s₀ sf v₀ vf))
      (controlBoxSet (diALo a) (diAHi a)) uA1 uB1 := by
    rw [← isBestApproxPair_di_iff]
    simpa [uA1, uB1] using hbest
  have hdisj1 :
      controlAffineSet (fun _ ↦ diA) (fun _ ↦ diB) (diBoundaryMap s₀ sf v₀ vf) ∩
        controlBoxSet (diALo a) (diAHi a) = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    rintro w ⟨hwA, hwB⟩
    have hmem : l2ControlOneEquiv w ∈ diDynamicsSet s₀ sf v₀ vf ∩ diBoxSet a :=
      ⟨⟨w, hwA, rfl⟩, ⟨w, hwB, rfl⟩⟩
    rw [hdisj] at hmem
    exact hmem
  obtain ⟨lam, _, _, hlam_deriv, _, _, hgap_ae, hbb_ae⟩ :=
    bestApprox_bangBang_of_lti_rank diA diB (diBoundaryMap s₀ sf v₀ vf)
      (continuousOn_diALo a) (continuousOn_diAHi a) hdisj1 hbest1 0 diKalmanRank_eq_two
  have hlam0_const : ∀ t ∈ Icc (0 : ℝ) 1, lam t 0 = lam 0 0 := by
    have hd0 : ∀ t ∈ Icc (0 : ℝ) 1,
        HasDerivWithinAt (fun s ↦ lam s 0) 0 (Icc 0 1) t := fun t ht ↦ by
      have hc := ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt.comp_hasDerivWithinAt t
        (hlam_deriv t ht))
      refine hc.congr_deriv ?_
      change (-(diAᵀ.toEuclideanLin (lam t))) 0 = 0
      simp [diA, Matrix.toEuclideanLin, Matrix.mulVec, dotProduct]
    intro t ht
    exact Convex.is_const_of_fderivWithin_eq_zero (convex_Icc (0 : ℝ) 1)
      (fun s hs ↦ (hd0 s hs).differentiableWithinAt)
      (fun s hs ↦ by
        have huniq := uniqueDiffOn_Icc zero_lt_one s hs
        rw [(hd0 s hs).hasFDerivWithinAt.fderivWithin huniq]
        ext; simp)
      (left_mem_Icc.mpr zero_le_one) ht |>.symm
  have hlam1_aff : ∀ t ∈ Icc (0 : ℝ) 1, lam t 1 = -(lam 0 0) * t + lam 0 1 := by
    let g : ℝ → ℝ := fun s ↦ lam s 1 + lam 0 0 * s
    have hgd : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt g 0 (Icc 0 1) t := fun t ht ↦ by
      have hc := ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt.comp_hasDerivWithinAt t
        (hlam_deriv t ht))
      have hc' : HasDerivWithinAt (fun s ↦ lam s 1) (-lam 0 0) (Icc 0 1) t := by
        refine hc.congr_deriv ?_
        change (-(diAᵀ.toEuclideanLin (lam t))) 1 = -lam 0 0
        simp [diA, Matrix.toEuclideanLin, Matrix.mulVec, dotProduct, hlam0_const t ht]
      have hlin : HasDerivWithinAt (fun s ↦ lam 0 0 * s) (lam 0 0) (Icc 0 1) t :=
        ((hasDerivWithinAt_id t (Icc 0 1)).const_mul (lam 0 0)).congr_deriv (by ring)
      convert hc'.add hlin using 1; ring
    intro t ht
    have hg_eq : g t = g 0 :=
      (Convex.is_const_of_fderivWithin_eq_zero (convex_Icc (0 : ℝ) 1)
        (fun s hs ↦ (hgd s hs).differentiableWithinAt)
        (fun s hs ↦ by
          have huniq := uniqueDiffOn_Icc zero_lt_one s hs
          rw [(hgd s hs).hasFDerivWithinAt.fderivWithin huniq]
          ext; simp)
        (left_mem_Icc.mpr zero_le_one) ht).symm
    dsimp only [g] at hg_eq
    linarith
  refine ⟨lam 0 0, -(lam 0 1), ?_, ?_⟩
  · filter_upwards [ae_restrict_mem measurableSet_Icc, hgap_ae,
      l2ControlOneEquiv_symm_ae_eq uA, l2ControlOneEquiv_symm_ae_eq uB,
      Lp.coeFn_sub uA uB, Lp.coeFn_sub uA1 uB1] with t ht hgt hsymA hsymB hsub hsub1
    have hA_eq : uA1 t 0 = uA t := by
      have := congrArg (fun f : EuclideanSpace ℝ (Fin 1) ↦ f 0) hsymA
      simpa [uA1] using this
    have hB_eq : uB1 t 0 = uB t := by
      have := congrArg (fun f : EuclideanSpace ℝ (Fin 1) ↦ f 0) hsymB
      simpa [uB1] using this
    have h1 : (uA1 - uB1) t 0 = -(diBᵀ.toEuclideanLin (lam t)) 0 :=
      congrArg (fun f : EuclideanSpace ℝ (Fin 1) ↦ f 0) hgt
    rw [hsub1, Pi.sub_apply, PiLp.sub_apply, hA_eq, hB_eq] at h1
    rw [hsub, Pi.sub_apply, h1]
    simp [diB, Matrix.toEuclideanLin, Matrix.mulVec, dotProduct, hlam1_aff t ht]
    ring
  · filter_upwards [ae_restrict_mem measurableSet_Icc, hbb_ae,
      l2ControlOneEquiv_symm_ae_eq uB] with t ht hbb hsymB
    have hB_eq : uB1 t 0 = uB t := by
      have := congrArg (fun f : EuclideanSpace ℝ (Fin 1) ↦ f 0) hsymB
      simpa [uB1] using this
    rw [← hB_eq, hbb]
    have hv_eq : -(diBᵀ.toEuclideanLin (lam t)) 0 = lam 0 0 * t + -(lam 0 1) := by
      simp [diB, Matrix.toEuclideanLin, Matrix.mulVec, dotProduct, hlam1_aff t ht]
      ring
    rw [hv_eq, diAHi_apply, diALo_apply]

/-- First affine-gap coefficient `c₁` in the closed-form projection onto `diDynamicsSet`. -/
noncomputable def diProjACoeff1 (s₀ sf v₀ vf : ℝ)
    (u : Lp ℝ 2 (volume.restrict (Icc (0 : ℝ) 1))) : ℝ :=
  12 * (s₀ + v₀ - sf + ∫ τ in (0 : ℝ)..1, (1 - τ) * u τ) -
    6 * (v₀ - vf + ∫ τ in (0 : ℝ)..1, u τ)

/-- Definitional unfolding of `diProjACoeff1`. -/
lemma diProjACoeff1_def (s₀ sf v₀ vf : ℝ) (u : Lp ℝ 2 (volume.restrict (Icc (0 : ℝ) 1))) :
    diProjACoeff1 s₀ sf v₀ vf u =
      12 * (s₀ + v₀ - sf + ∫ τ in (0 : ℝ)..1, (1 - τ) * u τ) -
        6 * (v₀ - vf + ∫ τ in (0 : ℝ)..1, u τ) := by
  simp [diProjACoeff1]

/-- Evaluation formula for `diProjACoeff1`. -/
@[simp, grind =]
lemma diProjACoeff1_apply (s₀ sf v₀ vf : ℝ) (u : Lp ℝ 2 (volume.restrict (Icc (0 : ℝ) 1))) :
    diProjACoeff1 s₀ sf v₀ vf u =
      12 * (s₀ + v₀ - sf + ∫ τ in (0 : ℝ)..1, (1 - τ) * u τ) -
        6 * (v₀ - vf + ∫ τ in (0 : ℝ)..1, u τ) := by
  simp [diProjACoeff1]

/-- Second affine-gap coefficient `c₂` in the closed-form projection onto `diDynamicsSet`. -/
noncomputable def diProjACoeff2 (s₀ sf v₀ vf : ℝ)
    (u : Lp ℝ 2 (volume.restrict (Icc (0 : ℝ) 1))) : ℝ :=
  -6 * (s₀ + v₀ - sf + ∫ τ in (0 : ℝ)..1, (1 - τ) * u τ) +
    2 * (v₀ - vf + ∫ τ in (0 : ℝ)..1, u τ)

/-- Definitional unfolding of `diProjACoeff2`. -/
lemma diProjACoeff2_def (s₀ sf v₀ vf : ℝ) (u : Lp ℝ 2 (volume.restrict (Icc (0 : ℝ) 1))) :
    diProjACoeff2 s₀ sf v₀ vf u =
      -6 * (s₀ + v₀ - sf + ∫ τ in (0 : ℝ)..1, (1 - τ) * u τ) +
        2 * (v₀ - vf + ∫ τ in (0 : ℝ)..1, u τ) := by
  simp [diProjACoeff2]

/-- Evaluation formula for `diProjACoeff2`. -/
@[simp, grind =]
lemma diProjACoeff2_apply (s₀ sf v₀ vf : ℝ) (u : Lp ℝ 2 (volume.restrict (Icc (0 : ℝ) 1))) :
    diProjACoeff2 s₀ sf v₀ vf u =
      -6 * (s₀ + v₀ - sf + ∫ τ in (0 : ℝ)..1, (1 - τ) * u τ) +
        2 * (v₀ - vf + ∫ τ in (0 : ℝ)..1, u τ) := by
  simp [diProjACoeff2]

private lemma inner_affine_sub_eq_zero_of_mem_diDynamicsSet {s₀ sf v₀ vf c₁ c₂ : ℝ}
    {v p q : Lp ℝ 2 (volume.restrict (Icc (0 : ℝ) 1))}
    (hp : p ∈ diDynamicsSet s₀ sf v₀ vf) (hq : q ∈ diDynamicsSet s₀ sf v₀ vf)
    (hv : v =ᵐ[volume.restrict (Icc (0 : ℝ) 1)] fun t ↦ c₁ * t + c₂) :
    ⟪v, q - p⟫_ℝ = 0 := by
  rw [mem_diDynamicsSet_iff_integrals] at hq hp
  have hq₁ : ∫ t in (0 : ℝ)..1, (q - p : Lp ℝ 2 (volume.restrict (Icc (0 : ℝ) 1))) t = 0 := by
    calc ∫ t in (0 : ℝ)..1, (q - p : Lp ℝ 2 (volume.restrict (Icc (0 : ℝ) 1))) t
      _ = ∫ t in (0 : ℝ)..1, (q t - p t) := intervalIntegral.integral_congr_ae
          (ae_Ioc_of_ae_Icc (Lp.coeFn_sub q p))
      _ = 0 := by rw [intervalIntegral.integral_sub (intervalIntegrable_of_lp q)
          (intervalIntegrable_of_lp p), hq.1, hp.1, sub_self]
  have hq₂ : ∫ t in (0 : ℝ)..1,
      (1 - t) * (q - p : Lp ℝ 2 (volume.restrict (Icc (0 : ℝ) 1))) t = 0 := by
    calc ∫ t in (0 : ℝ)..1, (1 - t) * (q - p : Lp ℝ 2 (volume.restrict (Icc (0 : ℝ) 1))) t
      _ = ∫ t in (0 : ℝ)..1, ((1 - t) * q t - (1 - t) * p t) := by
          refine intervalIntegral.integral_congr_ae ?_
          filter_upwards [ae_Ioc_of_ae_Icc (Lp.coeFn_sub q p)] with t ht hmem
          rw [ht hmem, Pi.sub_apply]; ring
      _ = 0 := by rw [intervalIntegral.integral_sub (intervalIntegrable_one_sub_mul_of_lp q)
          (intervalIntegrable_one_sub_mul_of_lp p), hq.2, hp.2, sub_self]
  have hqt : ∫ t in (0 : ℝ)..1,
      t * (q - p : Lp ℝ 2 (volume.restrict (Icc (0 : ℝ) 1))) t = 0 := by
    have hsub : (fun t : ℝ ↦ t * (q - p : Lp ℝ 2 (volume.restrict (Icc (0 : ℝ) 1))) t) =
        fun t : ℝ ↦ (q - p : Lp ℝ 2 (volume.restrict (Icc (0 : ℝ) 1))) t -
          (1 - t) * (q - p : Lp ℝ 2 (volume.restrict (Icc (0 : ℝ) 1))) t := by ext t; ring
    rw [hsub, intervalIntegral.integral_sub (intervalIntegrable_of_lp (q - p))
      (intervalIntegrable_one_sub_mul_of_lp (q - p)), hq₁, hq₂, sub_zero]
  rw [L2.inner_def, integral_Icc_eq_intervalIntegral]
  have hint_eq : (∫ t in (0 : ℝ)..1, ⟪v t, (q - p) t⟫_ℝ) =
      c₁ * (∫ t in (0 : ℝ)..1, t * (q - p : Lp ℝ 2 (volume.restrict (Icc (0 : ℝ) 1))) t) +
        c₂ * (∫ t in (0 : ℝ)..1, (q - p : Lp ℝ 2 (volume.restrict (Icc (0 : ℝ) 1))) t) := by
    rw [← intervalIntegral.integral_const_mul c₁, ← intervalIntegral.integral_const_mul c₂,
      ← intervalIntegral.integral_add
        ((intervalIntegrable_of_lp (q - p)).continuousOn_mul (by fun_prop) |>.const_mul c₁)
        ((intervalIntegrable_of_lp (q - p)).const_mul c₂)]
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [ae_Ioc_of_ae_Icc hv] with t ht hmem
    rw [RCLike.inner_apply, conj_trivial, ht hmem]; ring
  rw [hint_eq, hqt, hq₁, mul_zero, mul_zero, add_zero]

/-- Closed-form Hilbert nearest-point projection onto `diDynamicsSet s₀ sf v₀ vf`
(eq. (47)). -/
theorem nearestPointProj_diDynamicsSet_ae_eq (s₀ sf v₀ vf : ℝ)
    (u : Lp ℝ 2 (volume.restrict (Icc (0 : ℝ) 1))) :
    Metric.nearestPointProj (diDynamicsSet s₀ sf v₀ vf) u =ᵐ[
        volume.restrict (Icc (0 : ℝ) 1)]
      fun t ↦ u t + diProjACoeff1 s₀ sf v₀ vf u * t + diProjACoeff2 s₀ sf v₀ vf u := by
  let c₁ := diProjACoeff1 s₀ sf v₀ vf u
  let c₂ := diProjACoeff2 s₀ sf v₀ vf u
  have haff_memLp := memLp_of_continuousOn_Icc_real
    (by fun_prop : ContinuousOn (fun t : ℝ ↦ c₁ * t + c₂) (Icc 0 1))
  let affLp := haff_memLp.toLp fun t ↦ c₁ * t + c₂
  let p := u + affLp
  have hp_ae : p =ᵐ[volume.restrict (Icc (0 : ℝ) 1)] fun t ↦ u t + c₁ * t + c₂ := by
    filter_upwards [Lp.coeFn_add u affLp, haff_memLp.coeFn_toLp] with t hadd hto
    dsimp only [p]; rw [hadd, Pi.add_apply, hto]; ring
  have hp_mem : p ∈ diDynamicsSet s₀ sf v₀ vf := by
    rw [mem_diDynamicsSet_iff_integrals]
    have hi₁ : (∫ t in (0 : ℝ)..1, (p : ℝ → ℝ) t) =
        (∫ t in (0 : ℝ)..1, u t) + (∫ t in (0 : ℝ)..1, (c₁ * t + c₂)) := by
      rw [← intervalIntegral.integral_add (intervalIntegrable_of_lp u)
        (by apply Continuous.intervalIntegrable; fun_prop)]
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [ae_Ioc_of_ae_Icc hp_ae] with t ht hmem; rw [ht hmem]; ring
    have hi₂ : (∫ t in (0 : ℝ)..1, (1 - t) * (p : ℝ → ℝ) t) =
        (∫ t in (0 : ℝ)..1, (1 - t) * u t) + (∫ t in (0 : ℝ)..1, (1 - t) * (c₁ * t + c₂)) := by
      rw [← intervalIntegral.integral_add (intervalIntegrable_one_sub_mul_of_lp u)
        (by apply Continuous.intervalIntegrable; fun_prop)]
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [ae_Ioc_of_ae_Icc hp_ae] with t ht hmem; rw [ht hmem]; ring
    rw [hi₁, hi₂, integral_affine_zero_one, integral_one_sub_mul_affine_zero_one]
    dsimp only [c₁, c₂]
    rw [diProjACoeff1_apply, diProjACoeff2_apply]
    constructor <;> ring
  have hup_ae : u - p =ᵐ[volume.restrict (Icc (0 : ℝ) 1)] fun t ↦ (-c₁) * t + (-c₂) := by
    have hsub : u - p = -affLp := by dsimp only [p]; abel
    filter_upwards [Lp.coeFn_neg affLp, haff_memLp.coeFn_toLp] with t hneg hto
    rw [hsub, hneg, Pi.neg_apply, hto]; ring
  have hp_proj : p ∈ Metric.metricProjSet (diDynamicsSet s₀ sf v₀ vf) u := by
    rw [Metric.mem_metricProjSet_iff_inner_le_zero (convex_diDynamicsSet s₀ sf v₀ vf)]
    exact ⟨hp_mem, fun q hq ↦ (inner_affine_sub_eq_zero_of_mem_diDynamicsSet hp_mem hq hup_ae).le⟩
  have hunp : u ∈ Metric.unpSet (diDynamicsSet s₀ sf v₀ vf) := by
    rw [Metric.unpSet_eq_univ_of_isClosed_convex (nonempty_diDynamicsSet s₀ sf v₀ vf)
      (isClosed_diDynamicsSet s₀ sf v₀ vf) (convex_diDynamicsSet s₀ sf v₀ vf)]
    trivial
  rw [← Metric.eq_nearestPointProj_of_mem_unpSet hunp hp_proj]
  exact hp_ae

/-- Closed-form Hilbert nearest-point projection onto `diBoxSet a` for `0 ≤ a`
(eq. (48)). -/
theorem nearestPointProj_diBoxSet_ae_eq {a : ℝ} (ha : 0 ≤ a)
    (u : Lp ℝ 2 (volume.restrict (Icc (0 : ℝ) 1))) :
    Metric.nearestPointProj (diBoxSet a) u =ᵐ[volume.restrict (Icc (0 : ℝ) 1)]
      fun t ↦ if a ≤ u t then a else if u t ≤ -a then -a else u t := by
  have ha2 : -a ≤ a := by linarith
  let pFun : ℝ → ℝ := fun t ↦ (Set.projIcc (-a) a ha2 (u t) : ℝ)
  have hpFun_eq : ∀ t, pFun t = if a ≤ u t then a else if u t ≤ -a then -a else u t := fun t ↦ by
    dsimp only [pFun]; split_ifs with h1 h2
    · exact congrArg Subtype.val (Set.projIcc_of_right_le ha2 h1)
    · exact congrArg Subtype.val (Set.projIcc_of_le_left ha2 h2)
    · exact congrArg Subtype.val (Set.projIcc_of_mem ha2 ⟨(not_le.mp h2).le, (not_le.mp h1).le⟩)
  have hpFun_bound : ∀ t, |pFun t| ≤ a := fun t ↦
    abs_le.mpr (Set.projIcc (-a) a ha2 (u t)).property
  have hpFun_memLp : MemLp pFun 2 (volume.restrict (Icc (0 : ℝ) 1)) :=
    have : IsFiniteMeasure (volume.restrict (Icc (0 : ℝ) 1)) := isFiniteMeasure_restrict_Icc
    MemLp.of_bound (continuous_projIcc.subtype_val.comp_aestronglyMeasurable
      (Lp.aestronglyMeasurable u)) a (ae_of_all _ hpFun_bound)
  let p := hpFun_memLp.toLp pFun
  have hp_ae : p =ᵐ[volume.restrict (Icc (0 : ℝ) 1)] pFun := hpFun_memLp.coeFn_toLp
  have hp_mem : p ∈ diBoxSet a := by
    rw [mem_diBoxSet_iff]; filter_upwards [hp_ae] with t ht; rw [ht]; exact hpFun_bound t
  have hp_proj : p ∈ Metric.metricProjSet (diBoxSet a) u := by
    rw [Metric.mem_metricProjSet_iff_inner_le_zero (convex_diBoxSet a)]
    refine ⟨hp_mem, fun q hq ↦ ?_⟩
    rw [L2.inner_def]
    refine integral_nonpos_of_ae ?_
    filter_upwards [hp_ae, mem_diBoxSet_iff.mp hq, Lp.coeFn_sub u p, Lp.coeFn_sub q p] with
      t ht hqt hup hqp
    change ⟪(u - p) t, (q - p) t⟫_ℝ ≤ 0
    rw [hup, hqp, Pi.sub_apply, Pi.sub_apply, ht, RCLike.inner_apply, conj_trivial]
    have hq_icc : q t ∈ Icc (-a) a := abs_le.mp hqt
    dsimp only [pFun]
    rcases le_total (u t) (-a) with hle | hge
    · rw [congrArg Subtype.val (Set.projIcc_of_le_left ha2 hle)]
      exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hq_icc.1) (sub_nonpos.mpr hle)
    · rcases le_total (u t) a with hle2 | hge2
      · rw [congrArg Subtype.val (Set.projIcc_of_mem ha2 ⟨hge, hle2⟩), sub_self, mul_zero]
      · rw [congrArg Subtype.val (Set.projIcc_of_right_le ha2 hge2)]
        exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hq_icc.2) (sub_nonneg.mpr hge2)
  have hunp : u ∈ Metric.unpSet (diBoxSet a) := by
    rw [Metric.unpSet_eq_univ_of_isClosed_convex (nonempty_diBoxSet ha)
      (isClosed_diBoxSet a) (convex_diBoxSet a)]
    trivial
  rw [← Metric.eq_nearestPointProj_of_mem_unpSet hunp hp_proj]
  filter_upwards [hp_ae] with t ht; rw [ht, hpFun_eq]

end ConstraintSets

end Papers.arxiv_2602_07851
