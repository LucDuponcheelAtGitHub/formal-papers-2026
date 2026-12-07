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

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Papers.arxiv_2602_07851.LinearBestApprox

import PaperLib.Analysis.ODE.AnalyticSystem
import PaperLib.Analysis.ODE.Caratheodory
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Analytic.IsolatedZeros

/-!
# Gap Vector Formula and Bang--Bang Best Approximation Control (Theorem 1 & Corollary 1)

Formalization of Theorem 1 (eqs. (12)–(13), lines 292–305), Corollary 1
(eq. (14), lines 308–317), and the time-invariant Kalman rank bang--bang specialization
(line 332) of Burachik--Caldwell--Kaya--Moursi (*Best Approximation Optimal Control for Infeasible
Double Integrator and Douglas--Rachford Algorithm*, `arXiv:2602.07851v2`):

1. `exists_adjoint_gap_eq_of_isBestApproxPair`: adjoint representation `v(t) = -B(t)ᵀ λ(t)` with
   `λ'(t) = -A(t)ᵀ λ(t)` and transversality conditions, plus nonvanishing of `λ` on `[0, 1]`
   whenever `A_set ∩ B_set = ∅`.
2. `ae_bangBang_of_gap_ne_zero_ae`: pointwise bang--bang characterization on any coordinate `i`
   whose gap component `v_i(t)` is nonzero almost everywhere.
3. `bestApprox_bangBang_of_analytic_controllable` and `bestApprox_bangBang_of_lti_rank`: full
   bang--bang theorem under real-analytic `(A, B)` and componentwise controllability (or the
   Kalman rank condition in the time-invariant case), together with
   `counterexample_thm1_contDiff_not_bangBang` proving that `ContDiff ℝ (⊤ : ℕ∞)` ($C^\infty$)
   regularity alone is insufficient even under componentwise controllability on every subinterval.
4. `bestApprox_affineControl_ae_eq`: Corollary 1 formula `u_{A,i}(t) = aHi_i(t) + v_i(t)` or
   `aLo_i(t) + v_i(t)` a.e.

## Main declarations

* `Papers.arxiv_2602_07851.exists_adjoint_gap_eq_of_isBestApproxPair`
* `Papers.arxiv_2602_07851.ae_bangBang_of_gap_ne_zero_ae`
* `Papers.arxiv_2602_07851.bestApprox_bangBang_of_analytic_controllable`
* `Papers.arxiv_2602_07851.bestApprox_bangBang_of_lti_rank`
* `Papers.arxiv_2602_07851.counterexample_thm1_contDiff_not_bangBang`
* `Papers.arxiv_2602_07851.bestApprox_affineControl_ae_eq`

## Source correspondence

* `infeasible_DI.tex`, Section 2.4 (lines 291–333): Theorem 1 (eqs. (12)–(13)),
  Corollary 1 (eq. (14)), and the time-invariant Kalman rank criterion.
-/

public section

open Filter MeasureTheory Set Topology
open scoped ENNReal InnerProductSpace Matrix

namespace Papers.arxiv_2602_07851

section GapAndBangBang

private lemma analyticAt_finset_sum {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {ι : Type*} (s : Finset ι) (f : ι → E → F) {x : E}
    (hf : ∀ i ∈ s, AnalyticAt ℝ (f i) x) :
    AnalyticAt ℝ (fun y ↦ ∑ i ∈ s, f i y) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    convert analyticAt_const (v := (0 : F)) using 1
    ext y; simp
  | @insert a s ha ih =>
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    convert h1.add h2 using 1
    ext y; simp [Finset.sum_insert ha]

private lemma clm_adjoint_neg {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    (T : E →L[ℝ] F) : (-T).adjoint = -T.adjoint := by
  ext x
  apply ext_inner_right ℝ
  intro y
  simp [ContinuousLinearMap.adjoint_inner_left]

private lemma clm_adjoint_one {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] : (1 : E →L[ℝ] E).adjoint = 1 := by
  ext x
  apply ext_inner_right ℝ
  intro y
  simp [ContinuousLinearMap.adjoint_inner_left]

private lemma starProjection_adjoint {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (K : Submodule ℝ E) [K.HasOrthogonalProjection] :
    K.starProjection.adjoint = K.starProjection := by
  ext x
  apply ext_inner_right ℝ
  intro y
  rw [ContinuousLinearMap.adjoint_inner_left]
  exact (Submodule.inner_starProjection_left_eq_right K x y).symm

private lemma adjoint_eq_zero_of_point {n : ℕ} {A : ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hA : ContinuousOn A (Icc 0 1)) {lam : ℝ → EuclideanSpace ℝ (Fin n)}
    (hlam_cont : ContinuousOn lam (Icc 0 1))
    (hlam_deriv : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt lam (-((A t)ᵀ.toEuclideanLin (lam t))) (Icc 0 1) t)
    {t₀ : ℝ} (ht₀ : t₀ ∈ Icc (0 : ℝ) 1) (hzero : lam t₀ = 0) :
    ∀ t ∈ Icc (0 : ℝ) 1, lam t = 0 := by
  have hA_cont : Continuous (fun t ↦ projMatrixOp A t) := continuous_projMatrixOp hA
  have hAnorm : IntegrableOn (fun t ↦ ‖projMatrixOp A t‖) (Icc 0 1) :=
    hA_cont.norm.continuousOn.integrableOn_Icc
  have hint : ∀ t ∈ Icc (0 : ℝ) 1,
      lam t = lam 1 + ∫ s in t..1, (projMatrixOp A s).adjoint (lam s) := by
    intro t ht
    have hrhs_cont :
        ContinuousOn (fun s ↦ -((projMatrixOp A s).adjoint (lam s))) (Icc 0 1) :=
      ((ContinuousLinearMap.adjoint.continuous.comp_continuousOn hA_cont.continuousOn).clm_apply
        hlam_cont).neg
    have hftc := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le ht.2
      (hlam_cont.mono (Icc_subset_Icc_left ht.1))
      (fun s hs ↦ by
        have hs' : s ∈ Icc (0 : ℝ) 1 :=
          (Ioo_subset_Icc_self.trans (Icc_subset_Icc_left ht.1)) hs
        have hd := ((hlam_deriv s hs').mono
          ((Ioo_subset_Ioo_left hs.1.le).trans
            (Ioo_subset_Icc_self.trans (Icc_subset_Icc_left ht.1)))).mono_of_mem_nhdsWithin
            (Ioo_mem_nhdsGT hs.2)
        refine hd.congr_deriv ?_
        rw [projMatrixOp_eq_on A hs', adjoint_matrixCLM, matrixCLM_apply])
      ((hrhs_cont.mono (Icc_subset_Icc_left ht.1)).intervalIntegrable_of_Icc ht.2)
    have hneg : (∫ s in t..1, -((projMatrixOp A s).adjoint (lam s))) =
        -∫ s in t..1, (projMatrixOp A s).adjoint (lam s) := intervalIntegral.integral_neg
    rw [hneg] at hftc
    exact eq_add_of_sub_eq' (by rw [← neg_sub (lam 1) (lam t), ← hftc, neg_neg])
  exact ODE.eqOn_zero_of_backwardAdjoint_eq_zero zero_le_one hA_cont.aestronglyMeasurable
    hAnorm hlam_cont hint ht₀ hzero

/-- **Theorem 1, Part 1 (eq. (12))**: for any continuous `(A, B)` on `[0, 1]` and any
best approximation pair `(uA, uB)`, there exists an adjoint trajectory `λ` solving
`λ'(t) = -A(t)ᵀ λ(t)` on `[0, 1]` with transversality `λ(0) = φ₁† ζ`, `λ(1) = -φ₂† ζ` such
that `uA - uB =ᵐ -B(t)ᵀ λ(t)` on `[0, 1]`. Moreover, if `A_set ∩ B_set = ∅`, then `λ` never
vanishes on `[0, 1]`. -/
theorem exists_adjoint_gap_eq_of_isBestApproxPair {n m r : ℕ}
    {A : ℝ → Matrix (Fin n) (Fin n) ℝ} {B : ℝ → Matrix (Fin n) (Fin m) ℝ}
    (hA : ContinuousOn A (Icc 0 1)) (hB : ContinuousOn B (Icc 0 1))
    (φ : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) →ᵃ[ℝ]
      EuclideanSpace ℝ (Fin r))
    {aLo aHi : ℝ → EuclideanSpace ℝ (Fin m)} {uA uB : L2Control m}
    (hbest : IsBestApproxPair (controlAffineSet A B φ) (controlBoxSet aLo aHi) uA uB) :
    ∃ (lam : ℝ → EuclideanSpace ℝ (Fin n)) (ζ : EuclideanSpace ℝ (Fin r)),
      ContinuousOn lam (Icc 0 1) ∧
      (∀ t ∈ Icc (0 : ℝ) 1,
        HasDerivWithinAt lam (-((A t)ᵀ.toEuclideanLin (lam t))) (Icc 0 1) t) ∧
      lam 0 = (φ.linear.comp (LinearMap.inl ℝ _ _)).toContinuousLinearMap.adjoint ζ ∧
      lam 1 = -(φ.linear.comp (LinearMap.inr ℝ _ _)).toContinuousLinearMap.adjoint ζ ∧
      (uA - uB =ᵐ[unitIntervalMeasure] fun t ↦ -((B t)ᵀ.toEuclideanLin (lam t))) ∧
      (controlAffineSet A B φ ∩ controlBoxSet aLo aHi = ∅ → ∀ t ∈ Icc (0 : ℝ) 1, lam t ≠ 0) := by
  let maps := affineBoundaryMaps hA hB φ
  let M := maps.1
  let φ₁ := maps.2.1
  let φ₂ := maps.2.2
  let Q : EuclideanSpace ℝ (Fin r) →L[ℝ] EuclideanSpace ℝ (Fin r) :=
    (LinearMap.range M.toLinearMap)ᗮ.starProjection
  let F : L2Control m →L[ℝ] EuclideanSpace ℝ (Fin r) :=
    Q ∘L φ₂ ∘L terminalForcedMap hA hB
  have hker_iff : ∀ w : L2Control m, uA + w ∈ controlAffineSet A B φ ↔ w ∈ F.ker := by
    intro w
    have hw_iff := mem_controlAffineSet_iff_linear_range hA hB φ (uA + w)
    dsimp only at hw_iff
    have huA_mem : maps.2.2 (terminalForcedMap hA hB uA) + φ (0, 0) ∈
        LinearMap.range M.toLinearMap := by
      have h0 := mem_controlAffineSet_iff_linear_range hA hB φ uA
      dsimp only at h0
      exact h0.mp (isBestApproxPair_iff.mp hbest).1
    rw [hw_iff, map_add, map_add, add_right_comm]
    have hker_Q : LinearMap.ker Q.toLinearMap = LinearMap.range M.toLinearMap := by
      ext z
      rw [LinearMap.mem_ker]
      change (LinearMap.range M.toLinearMap)ᗮ.starProjection z = 0 ↔
        z ∈ LinearMap.range M.toLinearMap
      rw [Submodule.starProjection_orthogonal, sub_apply,
        ContinuousLinearMap.id_apply, sub_eq_zero, eq_comm, Submodule.starProjection_eq_self_iff]
    change (maps.2.2 (terminalForcedMap hA hB uA) + φ (0, 0)) +
        maps.2.2 (terminalForcedMap hA hB w) ∈ LinearMap.range M.toLinearMap ↔
      Q (maps.2.2 (terminalForcedMap hA hB w)) = 0
    rw [Submodule.add_mem_iff_right _ huA_mem, ← hker_Q, LinearMap.mem_ker]
    rfl
  have hv_orth : uA - uB ∈ F.kerᗮ := by
    intro w hw
    have h1 : uA + w ∈ controlAffineSet A B φ := (hker_iff w).mpr hw
    have h2 : uA - w ∈ controlAffineSet A B φ := by
      rw [sub_eq_add_neg]
      exact (hker_iff (-w)).mpr (F.ker.neg_mem hw)
    have hi1 := inner_sub_le_zero_of_isBestApproxPair_left
      (convex_controlAffineSet A B φ) hbest h1
    have hi2 := inner_sub_le_zero_of_isBestApproxPair_left
      (convex_controlAffineSet A B φ) hbest h2
    rw [add_sub_cancel_left] at hi1
    rw [sub_sub_cancel_left, inner_neg_right] at hi2
    rw [← neg_sub uA uB, inner_neg_left, real_inner_comm] at hi1 hi2
    linarith
  have hF_closed : F.kerᗮ = F.adjoint.range := by
    rw [ContinuousLinearMap.orthogonal_ker]
    exact (F.adjoint.range.isClosed_of_finiteDimensional).submodule_topologicalClosure_eq
  rw [hF_closed] at hv_orth
  obtain ⟨ξ, hξ⟩ := hv_orth
  let ζ : EuclideanSpace ℝ (Fin r) := Q ξ
  let η : EuclideanSpace ℝ (Fin n) := -(φ₂.adjoint ζ)
  let lam : ℝ → EuclideanSpace ℝ (Fin n) := fun t ↦ (statePropagator A 1 t).adjoint η
  have hlam_deriv_all : ∀ t : ℝ, HasDerivAt lam (-((projMatrixOp A t).adjoint (lam t))) t := by
    intro t
    have hprop := hasDerivAt_statePropagator_right hA 1 t
    have hadj : HasDerivAt (fun s ↦ (statePropagator A 1 s).adjoint)
        (-((projMatrixOp A t).adjoint ∘L (statePropagator A 1 t).adjoint)) t := by
      let adjL := (ContinuousLinearMap.adjoint (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin n))
        (F := EuclideanSpace ℝ (Fin n))).toContinuousLinearEquiv
      have hd := adjL.hasFDerivAt.comp_hasDerivAt t hprop
      refine hd.congr_deriv ?_
      change (-(statePropagator A 1 t ∘L projMatrixOp A t)).adjoint = _
      rw [clm_adjoint_neg, ContinuousLinearMap.adjoint_comp]
    simpa [lam] using hadj.clm_apply (hasDerivAt_const t η)
  have hlam_cont : ContinuousOn lam (Icc 0 1) :=
    (continuous_iff_continuousAt.mpr fun t ↦ (hlam_deriv_all t).continuousAt).continuousOn
  have hlam_deriv : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt lam (-((A t)ᵀ.toEuclideanLin (lam t))) (Icc 0 1) t := by
    intro t ht
    have hd := (hlam_deriv_all t).hasDerivWithinAt (s := Icc 0 1)
    rwa [projMatrixOp_eq_on A ht, adjoint_matrixCLM, matrixCLM_apply] at hd
  have hM_ker : M.adjoint ζ = 0 := by
    have hQ_mem : ζ ∈ (LinearMap.range M.toLinearMap)ᗮ := Submodule.starProjection_apply_mem _ _
    change ζ ∈ (M.range)ᗮ at hQ_mem
    rwa [ContinuousLinearMap.orthogonal_range] at hQ_mem
  have htrans0 : lam 0 = φ₁.adjoint ζ := by
    have hM_adj : M.adjoint = φ₁.adjoint + (statePropagator A 1 0).adjoint ∘L φ₂.adjoint := by
      change (φ₁ + φ₂ ∘L statePropagator A 1 0).adjoint = _
      rw [ContinuousLinearMap.adjoint.map_add, ContinuousLinearMap.adjoint_comp]
    rw [hM_adj] at hM_ker
    have hsum : φ₁.adjoint ζ + (statePropagator A 1 0).adjoint (φ₂.adjoint ζ) = 0 := hM_ker
    dsimp only [lam, η]
    rw [map_neg]
    exact neg_eq_iff_add_eq_zero.mpr (by rw [add_comm]; exact hsum)
  have htrans1 : lam 1 = -(φ₂.adjoint ζ) := by
    dsimp only [lam, η]
    rw [statePropagator_self hA 1, clm_adjoint_one, one_apply_eq_self]
  have hgap_ae :
      uA - uB =ᵐ[unitIntervalMeasure] fun t ↦ -((B t)ᵀ.toEuclideanLin (lam t)) := by
    have hQ_adj : Q.adjoint = Q := starProjection_adjoint _
    have hF_adj : F.adjoint ξ = -((terminalForcedMap hA hB).adjoint η) := by
      change (Q ∘L φ₂ ∘L terminalForcedMap hA hB).adjoint ξ = _
      rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, hQ_adj]
      dsimp only [η, ζ]
      rw [map_neg, neg_neg]
    have hξ' : uA - uB = -((terminalForcedMap hA hB).adjoint η) := hξ.symm.trans hF_adj
    have hadj_ae := adjoint_terminalForcedMap_apply hA hB η
    filter_upwards [Lp.coeFn_neg ((terminalForcedMap hA hB).adjoint η), hadj_ae]
      with t ht_neg ht_adj
    rw [hξ', ht_neg, Pi.neg_apply, ht_adj]
  refine ⟨lam, ζ, hlam_cont, hlam_deriv, htrans0, htrans1, hgap_ae, ?_⟩
  intro hdisj t ht hlam_t
  have hlam0 := adjoint_eq_zero_of_point hA hlam_cont hlam_deriv ht hlam_t
  have hzero_gap : uA - uB = 0 := by
    refine Lp.ext ?_
    filter_upwards [hgap_ae, ae_restrict_mem measurableSet_Icc,
      Lp.coeFn_zero (EuclideanSpace ℝ (Fin m)) 2 unitIntervalMeasure] with s hs_eq hs hs0
    rw [hs_eq, hlam0 s hs, map_zero, neg_zero, hs0]
    rfl
  have hu_eq : uA = uB := sub_eq_zero.mp hzero_gap
  have hbest' := isBestApproxPair_iff.mp hbest
  have hinter : uB ∈ controlAffineSet A B φ ∩ controlBoxSet aLo aHi :=
    ⟨hu_eq ▸ hbest'.1, hbest'.2.1⟩
  rw [hdisj] at hinter
  exact hinter

/-- Pointwise bang--bang characterization on any coordinate `i` (eq. (13)): whenever
`v t i ≠ 0` for a.e. `t ∈ [0, 1]`, `uB t i` equals `aHi t i` where `0 ≤ v t i` and `aLo t i`
where `v t i < 0`. -/
theorem ae_bangBang_of_gap_ne_zero_ae {m : ℕ} {A_set : Set (L2Control m)}
    {aLo aHi : ℝ → EuclideanSpace ℝ (Fin m)}
    (haLo : ContinuousOn aLo (Icc 0 1)) (haHi : ContinuousOn aHi (Icc 0 1))
    {uA uB : L2Control m} {v : ℝ → EuclideanSpace ℝ (Fin m)}
    (hbest : IsBestApproxPair A_set (controlBoxSet aLo aHi) uA uB)
    (hv : uA - uB =ᵐ[unitIntervalMeasure] v)
    (i : Fin m) (hne : ∀ᵐ t ∂unitIntervalMeasure, v t i ≠ 0) :
    ∀ᵐ t ∂unitIntervalMeasure,
      uB t i = if 0 ≤ v t i then aHi t i else aLo t i := by
  have hv_m : AEStronglyMeasurable v unitIntervalMeasure :=
    (Lp.aestronglyMeasurable (uA - uB)).congr hv
  have hv_i : AEStronglyMeasurable (fun t ↦ v t i) unitIntervalMeasure :=
    (PiLp.continuous_apply 2 (fun _ : Fin m ↦ ℝ) i).comp_aestronglyMeasurable hv_m
  let vi' : ℝ → ℝ := hv_i.mk (fun t ↦ v t i)
  have hvi_ae : (fun t ↦ v t i) =ᵐ[unitIntervalMeasure] vi' := hv_i.ae_eq_mk
  have haLo_i : AEStronglyMeasurable (fun t ↦ aLo t i) unitIntervalMeasure :=
    ((PiLp.continuous_apply 2 (fun _ : Fin m ↦ ℝ) i).comp_continuousOn haLo).aestronglyMeasurable
      measurableSet_Icc
  have haHi_i : AEStronglyMeasurable (fun t ↦ aHi t i) unitIntervalMeasure :=
    ((PiLp.continuous_apply 2 (fun _ : Fin m ↦ ℝ) i).comp_continuousOn haHi).aestronglyMeasurable
      measurableSet_Icc
  let S : Set ℝ := {t | 0 ≤ vi' t}
  have hS : MeasurableSet S := measurableSet_le measurable_const hv_i.measurable_mk
  let gi : ℝ → ℝ := S.piecewise (fun t ↦ aHi t i) (fun t ↦ aLo t i)
  have hgi_meas : AEStronglyMeasurable gi unitIntervalMeasure :=
    AEStronglyMeasurable.piecewise hS.nullMeasurableSet haHi_i.restrict haLo_i.restrict
  let wFun' : ℝ → EuclideanSpace ℝ (Fin m) := fun t ↦
    WithLp.toLp 2 fun j ↦ if j = i then gi t else uB t j
  have hwFun'_meas : AEStronglyMeasurable wFun' unitIntervalMeasure := by
    have huB_i : AEStronglyMeasurable (fun t ↦ uB t i) unitIntervalMeasure :=
      (PiLp.continuous_apply 2 (fun _ : Fin m ↦ ℝ) i).comp_aestronglyMeasurable
        (Lp.aestronglyMeasurable uB)
    have hsum_eq : wFun' = fun t ↦
        (uB t : EuclideanSpace ℝ (Fin m)) + (gi t - uB t i) • EuclideanSpace.single i (1 : ℝ) := by
      ext t k
      by_cases hki : k = i
      · subst hki; simp [wFun']
      · simp [wFun', hki]
    rw [hsum_eq]
    exact (Lp.aestronglyMeasurable uB).add
      ((hgi_meas.sub huB_i).smul_const (EuclideanSpace.single i (1 : ℝ)))
  have hw_memLp : MemLp wFun' 2 unitIntervalMeasure := by
    obtain ⟨MLo, hMLo⟩ := isCompact_Icc.exists_bound_of_continuousOn haLo.norm
    obtain ⟨MHi, hMHi⟩ := isCompact_Icc.exists_bound_of_continuousOn haHi.norm
    let M : ℝ := max (max MLo MHi) 0
    have ha_memLp : MemLp (fun _ : ℝ ↦ M) 2 unitIntervalMeasure :=
      memLp_const M
    refine (ha_memLp.add (Lp.memLp uB).norm).mono' hwFun'_meas ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    have hgi_le : |gi t| ≤ M := by
      dsimp only [gi, Set.piecewise]
      split_ifs
      · have hHi_le : ‖aHi t‖ ≤ MHi := by simpa [Real.norm_eq_abs] using hMHi t ht
        exact (Real.norm_eq_abs (aHi t i)).symm.trans_le
          ((PiLp.norm_apply_le (aHi t) i).trans
            (hHi_le.trans ((le_max_right _ _).trans (le_max_left _ _))))
      · have hLo_le : ‖aLo t‖ ≤ MLo := by simpa [Real.norm_eq_abs] using hMLo t ht
        exact (Real.norm_eq_abs (aLo t i)).symm.trans_le
          ((PiLp.norm_apply_le (aLo t) i).trans
            (hLo_le.trans ((le_max_left _ _).trans (le_max_left _ _))))
    have hnorm_le : ‖wFun' t‖ ≤ |gi t| + ‖uB t‖ := by
      have h1 : wFun' t = (WithLp.toLp 2 fun j ↦ if j = i then gi t else 0) +
          (WithLp.toLp 2 fun j ↦ if j = i then 0 else uB t j) := by
        ext j; by_cases hji : j = i <;> simp [wFun', hji]
      rw [h1]
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [EuclideanSpace.norm_eq, Real.sqrt_le_iff]
        refine ⟨abs_nonneg _, ?_⟩
        rw [Finset.sum_eq_single i (fun j _ hji ↦ by simp [hji])
          (fun hi ↦ absurd (Finset.mem_univ i) hi)]
        simp [Real.norm_eq_abs]
      · rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
        refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun j _ ↦ ?_)
        by_cases hji : j = i
        · subst hji; simp [sq_nonneg]
        · simp [hji]
    simp only [Pi.add_apply]
    linarith
  let w : L2Control m := hw_memLp.toLp wFun'
  have hw_ae : w =ᵐ[unitIntervalMeasure] fun t ↦
      WithLp.toLp 2 fun j ↦ if j = i then (if 0 ≤ v t i then aHi t i else aLo t i) else uB t j := by
    filter_upwards [hw_memLp.coeFn_toLp, hvi_ae] with t hto hvi
    rw [hto]
    ext j
    by_cases hji : j = i
    · subst hji
      simp [wFun', gi, Set.piecewise, S, hvi]
    · simp [wFun', hji]
  have huB_box : ∀ᵐ t ∂unitIntervalMeasure, ∀ j : Fin m, aLo t j ≤ uB t j ∧ uB t j ≤ aHi t j :=
    mem_controlBoxSet_iff.mp (isBestApproxPair_iff.mp hbest).2.1
  have hw_box : w ∈ controlBoxSet aLo aHi := by
    rw [mem_controlBoxSet_iff]
    filter_upwards [hw_ae, huB_box] with t hwt hub j
    rw [hwt]
    by_cases hji : j = i
    · subst hji
      have hle : aLo t j ≤ aHi t j := (hub j).1.trans (hub j).2
      simp only [↓reduceIte]
      split_ifs
      · exact ⟨hle, le_rfl⟩
      · exact ⟨le_rfl, hle⟩
    · simp only [hji, ↓reduceIte]
      exact hub j
  have hinner_le : ⟪uA - uB, w - uB⟫_ℝ ≤ 0 :=
    inner_sub_le_zero_of_isBestApproxPair_right (convex_controlBoxSet aLo aHi) hbest hw_box
  have hpt_nonneg : ∀ᵐ t ∂unitIntervalMeasure, 0 ≤ ⟪(uA - uB) t, (w - uB) t⟫_ℝ := by
    filter_upwards [hv, hw_ae, huB_box, Lp.coeFn_sub w uB] with t hvt hwt hub hsub
    rw [hvt, hsub, Pi.sub_apply, hwt, EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    simp only [star_trivial]
    rw [Finset.sum_eq_single i
      (fun j _ hji ↦ by simp [hji])
      (fun hi ↦ absurd (Finset.mem_univ i) hi)]
    simp only [↓reduceIte, PiLp.sub_apply]
    by_cases hv0 : 0 ≤ v t i
    · simp only [hv0, ↓reduceIte]
      exact mul_nonneg (sub_nonneg.mpr (hub i).2) hv0
    · simp only [hv0, ↓reduceIte]
      exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (hub i).1) (not_le.mp hv0).le
  have hint_nonneg : 0 ≤ ∫ t, ⟪(uA - uB) t, (w - uB) t⟫_ℝ ∂unitIntervalMeasure :=
    integral_nonneg_of_ae hpt_nonneg
  have hint_eq : ∫ t, ⟪(uA - uB) t, (w - uB) t⟫_ℝ ∂unitIntervalMeasure = 0 := by
    rw [← L2.inner_def]
    exact le_antisymm hinner_le hint_nonneg
  have hintegrable : Integrable (fun t ↦ ⟪(uA - uB) t, (w - uB) t⟫_ℝ) unitIntervalMeasure :=
    L2.integrable_inner (uA - uB) (w - uB)
  have hae_zero := (integral_eq_zero_iff_of_nonneg_ae hpt_nonneg hintegrable).mp hint_eq
  filter_upwards [hae_zero, hv, hw_ae, Lp.coeFn_sub w uB, hne] with t h0 hvt hwt hsub hne_t
  rw [hvt, hsub, Pi.sub_apply, hwt, EuclideanSpace.inner_eq_star_dotProduct, dotProduct] at h0
  simp only [star_trivial] at h0
  rw [Finset.sum_eq_single i
    (fun j _ hji ↦ by simp [hji])
    (fun hi ↦ absurd (Finset.mem_univ i) hi)] at h0
  simp only [↓reduceIte, PiLp.sub_apply] at h0
  rcases mul_eq_zero.mp h0 with hdiff | hv_zero
  · exact (sub_eq_zero.mp hdiff).symm
  · exact absurd hv_zero hne_t

/-- **Theorem 1 (eq. (13))**: when `A` and `B` are entrywise
real-analytic on `[0, 1]`, `A_set ∩ B_set = ∅`, and `(A, b_i)` is componentwise controllable on
every `[t₀, t₁] ⊂ [0, 1]` with `t₀ < t₁`, the optimal box control component `u_{B,i}` is of
bang--bang type a.e. -/
theorem bestApprox_bangBang_of_analytic_controllable {n m r : ℕ}
    {A : ℝ → Matrix (Fin n) (Fin n) ℝ} {B : ℝ → Matrix (Fin n) (Fin m) ℝ}
    (hA_an : ∀ j k, AnalyticOnNhd ℝ (fun t ↦ A t j k) (Icc 0 1))
    (hB_an : ∀ j k, AnalyticOnNhd ℝ (fun t ↦ B t j k) (Icc 0 1))
    (φ : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) →ᵃ[ℝ]
      EuclideanSpace ℝ (Fin r))
    {aLo aHi : ℝ → EuclideanSpace ℝ (Fin m)}
    (haLo : ContinuousOn aLo (Icc 0 1)) (haHi : ContinuousOn aHi (Icc 0 1))
    (hdisj : controlAffineSet A B φ ∩ controlBoxSet aLo aHi = ∅)
    {uA uB : L2Control m}
    (hbest : IsBestApproxPair (controlAffineSet A B φ) (controlBoxSet aLo aHi) uA uB)
    (i : Fin m)
    (hctrl : ∀ t₀ t₁ : ℝ, t₀ ∈ Icc (0 : ℝ) 1 → t₁ ∈ Icc (0 : ℝ) 1 → t₀ < t₁ →
      IsComponentwiseControllableOn A (fun t ↦ matrixColVec (B t) i) t₀ t₁) :
    ∃ (lam : ℝ → EuclideanSpace ℝ (Fin n)) (ζ : EuclideanSpace ℝ (Fin r)),
      ContinuousOn lam (Icc 0 1) ∧
      (∀ t ∈ Icc (0 : ℝ) 1,
        HasDerivWithinAt lam (-((A t)ᵀ.toEuclideanLin (lam t))) (Icc 0 1) t) ∧
      lam 0 = (φ.linear.comp (LinearMap.inl ℝ _ _)).toContinuousLinearMap.adjoint ζ ∧
      lam 1 = -(φ.linear.comp (LinearMap.inr ℝ _ _)).toContinuousLinearMap.adjoint ζ ∧
      (uA - uB =ᵐ[unitIntervalMeasure] fun t ↦ -((B t)ᵀ.toEuclideanLin (lam t))) ∧
      (∀ᵐ t ∂unitIntervalMeasure,
        uB t i = if 0 ≤ -((B t)ᵀ.toEuclideanLin (lam t)) i then aHi t i else aLo t i) := by
  have hA_cont : ContinuousOn A (Icc 0 1) :=
    continuousOn_pi.mpr fun j ↦ continuousOn_pi.mpr fun k ↦ (hA_an j k).continuousOn
  have hB_cont : ContinuousOn B (Icc 0 1) :=
    continuousOn_pi.mpr fun j ↦ continuousOn_pi.mpr fun k ↦ (hB_an j k).continuousOn
  obtain ⟨lam, ζ, hlam_cont, hlam_deriv, htrans0, htrans1, hgap_ae, hne_lam⟩ :=
    exists_adjoint_gap_eq_of_isBestApproxPair hA_cont hB_cont φ hbest
  let toLpE := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n ↦ ℝ)).symm.toContinuousLinearMap
  let P : ℝ × EuclideanSpace ℝ (Fin n) → ℝ × EuclideanSpace ℝ (Fin n) := fun p ↦
    (1, toLpE fun j ↦ -∑ k : Fin n, A p.1 k j * p.2 k)
  let Z : ℝ → ℝ × EuclideanSpace ℝ (Fin n) := fun t ↦ (t, lam t)
  have hP_an : ∀ t ∈ Icc (0 : ℝ) 1, AnalyticAt ℝ P (Z t) := by
    intro t ht
    have hP_eq : P = fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦
        (1, ∑ j : Fin n, (-∑ k : Fin n, A p.1 k j * p.2 k) • EuclideanSpace.single j (1 : ℝ)) := by
      funext p
      refine Prod.ext rfl ?_
      ext j
      simp [P, toLpE, Pi.single_apply]
    rw [hP_eq]
    refine analyticAt_const.prod (analyticAt_finset_sum Finset.univ _ fun j _ ↦ ?_)
    have hcoeff : AnalyticAt ℝ (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦
        -∑ k : Fin n, A p.1 k j * p.2 k) (Z t) := by
      refine (analyticAt_finset_sum Finset.univ _ fun k _ ↦ ?_).neg
      have hA_kj : AnalyticAt ℝ ((fun s ↦ A s k j) ∘ Prod.fst) (Z t) :=
        (hA_an k j t ht).comp analyticAt_fst
      have hy_k : AnalyticAt ℝ (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ p.2 k) (Z t) :=
        ((EuclideanSpace.proj k : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).analyticAt _).comp
          analyticAt_snd
      exact hA_kj.mul hy_k
    exact hcoeff.smul analyticAt_const
  have hZ_cont : ContinuousOn Z (Icc 0 1) := continuousOn_id.prodMk hlam_cont
  have hZ_ode : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt Z (P (Z t)) (Icc 0 1) t := by
    intro t ht
    have hlam' : HasDerivWithinAt lam
        (toLpE fun j ↦ -∑ k : Fin n, A t k j * lam t k) (Icc 0 1) t := by
      refine (hlam_deriv t ht).congr_deriv ?_
      ext j
      simp [toLpE, Matrix.toEuclideanLin, Matrix.mulVec, dotProduct]
    exact (hasDerivWithinAt_id t (Icc 0 1)).prodMk hlam'
  obtain ⟨ε, hε, Z_ext, hZ_an, hZ_eq, _⟩ :=
    ODE.exists_analyticOnNhd_Ioo_sub_add_of_hasDerivWithinAt_Icc zero_lt_one hZ_cont hZ_ode hP_an
  let lam_ext : ℝ → EuclideanSpace ℝ (Fin n) := fun t ↦ (Z_ext t).2
  let g : ℝ → ℝ := fun t ↦ -∑ j : Fin n, B t j i * lam_ext t j
  have hg_an : AnalyticOnNhd ℝ g (Icc 0 1) := by
    intro t ht
    have ht_open : t ∈ Ioo (0 - ε) (1 + ε) := ⟨by linarith [ht.1, hε], by linarith [ht.2, hε]⟩
    have hlam_at : AnalyticAt ℝ lam_ext t := analyticAt_snd.comp (hZ_an t ht_open)
    refine (analyticAt_finset_sum Finset.univ _ fun j _ ↦ ?_).neg
    have hlam_j : AnalyticAt ℝ (fun s ↦ lam_ext s j) t :=
      ((EuclideanSpace.proj j : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).analyticAt _).comp hlam_at
    exact (hB_an j i t ht).mul hlam_j
  have hg_eq : ∀ t ∈ Icc (0 : ℝ) 1, g t = -((B t)ᵀ.toEuclideanLin (lam t)) i := by
    intro t ht
    have hlt : lam_ext t = lam t := congrArg Prod.snd (hZ_eq ht)
    simp [g, hlt, Matrix.toEuclideanLin, Matrix.mulVec, dotProduct]
  have hex_nz : ∃ t₀ ∈ Icc (0 : ℝ) 1, g t₀ ≠ 0 := by
    by_contra hall
    push Not at hall
    have horth : ∀ t ∈ Icc (0 : ℝ) 1, ⟪matrixColVec (B t) i, lam t⟫_ℝ = 0 := by
      intro t ht
      have h0 := hall t ht
      rw [hg_eq t ht] at h0
      have hinner : ⟪matrixColVec (B t) i, lam t⟫_ℝ = ((B t)ᵀ.toEuclideanLin (lam t)) i := by
        rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, matrixColVec_def]
        simp [Matrix.toEuclideanLin, Matrix.mulVec, dotProduct, mul_comm]
      linarith
    have hlam0 := eq_zero_of_inner_col_adjoint_eq_zero zero_le_one
      (hctrl 0 1 (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one) zero_lt_one)
      hlam_deriv horth
    exact hne_lam hdisj 0 (left_mem_Icc.mpr zero_le_one) hlam0
  obtain ⟨t₀, ht₀, hgt₀⟩ := hex_nz
  have hfin : {t ∈ Icc (0 : ℝ) 1 | g t = 0}.Finite :=
    hg_an.finite_setOf_mem_and_eq_zero_of_isCompact isPreconnected_Icc ht₀ hgt₀
      isCompact_Icc Subset.rfl
  have hmeas_zero : unitIntervalMeasure {t | -((B t)ᵀ.toEuclideanLin (lam t)) i = 0} = 0 := by
    rw [unitIntervalMeasure_def, Measure.restrict_apply' measurableSet_Icc]
    refine measure_mono_null ?_ (hfin.measure_zero volume)
    rintro t ⟨ht_eq, ht_icc⟩
    exact ⟨ht_icc, by rw [hg_eq t ht_icc]; exact ht_eq⟩
  have hne_ae : ∀ᵐ t ∂unitIntervalMeasure, -((B t)ᵀ.toEuclideanLin (lam t)) i ≠ 0 :=
    ae_iff.mpr (by simpa using hmeas_zero)
  exact ⟨lam, ζ, hlam_cont, hlam_deriv, htrans0, htrans1, hgap_ae,
    ae_bangBang_of_gap_ne_zero_ae haLo haHi hbest hgap_ae i hne_ae⟩

/-- Time-invariant Kalman rank specialization of Theorem 1 (line 332): if `A` and `B` are
constant matrices and `rank [b_i | A b_i | ... | A^{n-1} b_i] = n`, then `u_{B,i}` is of
bang--bang type a.e. -/
theorem bestApprox_bangBang_of_lti_rank {n m r : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (φ : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) →ᵃ[ℝ]
      EuclideanSpace ℝ (Fin r))
    {aLo aHi : ℝ → EuclideanSpace ℝ (Fin m)}
    (haLo : ContinuousOn aLo (Icc 0 1)) (haHi : ContinuousOn aHi (Icc 0 1))
    (hdisj : controlAffineSet (fun _ ↦ A) (fun _ ↦ B) φ ∩ controlBoxSet aLo aHi = ∅)
    {uA uB : L2Control m}
    (hbest : IsBestApproxPair
      (controlAffineSet (fun _ ↦ A) (fun _ ↦ B) φ) (controlBoxSet aLo aHi) uA uB)
    (i : Fin m) (hrank : (kalmanColMatrix A (matrixColVec B i)).rank = n) :
    ∃ (lam : ℝ → EuclideanSpace ℝ (Fin n)) (ζ : EuclideanSpace ℝ (Fin r)),
      ContinuousOn lam (Icc 0 1) ∧
      (∀ t ∈ Icc (0 : ℝ) 1,
        HasDerivWithinAt lam (-(Aᵀ.toEuclideanLin (lam t))) (Icc 0 1) t) ∧
      lam 0 = (φ.linear.comp (LinearMap.inl ℝ
        (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))).toContinuousLinearMap.adjoint ζ ∧
      lam 1 = -(φ.linear.comp (LinearMap.inr ℝ
        (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))).toContinuousLinearMap.adjoint ζ ∧
      (uA - uB =ᵐ[unitIntervalMeasure] fun t ↦ -(Bᵀ.toEuclideanLin (lam t))) ∧
      (∀ᵐ t ∂unitIntervalMeasure,
        uB t i = if 0 ≤ -(Bᵀ.toEuclideanLin (lam t)) i then aHi t i else aLo t i) := by
  exact bestApprox_bangBang_of_analytic_controllable
    (fun j k t _ ↦ analyticAt_const (v := A j k) (x := t))
    (fun j k t _ ↦ analyticAt_const (v := B j k) (x := t))
    φ haLo haHi hdisj hbest i
    (fun _ _ _ _ ht ↦ isComponentwiseControllableOn_const_of_rank_eq hrank ht)

/-- **Corollary 1 (eq. (14))**: given the bang--bang representation of `u_{B,i}` and
`v = uA - uB`, the best approximation control `u_{A,i}` in `controlAffineSet` satisfies
`u_{A,i}(t) = aHi_i(t) + v_i(t)` when `v_i(t) ≥ 0` and `aLo_i(t) + v_i(t)` when `v_i(t) < 0`
for a.e. `t ∈ [0, 1]`. -/
theorem bestApprox_affineControl_ae_eq {m : ℕ}
    {aLo aHi : ℝ → EuclideanSpace ℝ (Fin m)} {uA uB : L2Control m}
    {v : ℝ → EuclideanSpace ℝ (Fin m)} (hv : uA - uB =ᵐ[unitIntervalMeasure] v)
    (i : Fin m)
    (huB : ∀ᵐ t ∂unitIntervalMeasure, uB t i = if 0 ≤ v t i then aHi t i else aLo t i) :
    ∀ᵐ t ∂unitIntervalMeasure,
      uA t i = if 0 ≤ v t i then aHi t i + v t i else aLo t i + v t i := by
  filter_upwards [hv, huB, Lp.coeFn_sub uA uB] with t hvt hub hsub
  have huA_i : uA t i = uB t i + v t i := by
    have h1 : (uA - uB) t i = v t i := congrFun (congrArg WithLp.ofLp hvt) i
    rw [hsub, Pi.sub_apply, PiLp.sub_apply] at h1
    linarith
  rw [huA_i, hub]
  split_ifs <;> ring

private noncomputable def smoothUnitBump (s : ℝ) : ℝ :=
  expNegInvGlue s * expNegInvGlue (1 - s)

private lemma smoothUnitBump_contDiff : ContDiff ℝ (⊤ : ℕ∞) smoothUnitBump :=
  expNegInvGlue.contDiff.mul
    (expNegInvGlue.contDiff.comp (contDiff_const.sub contDiff_id))

private lemma smoothUnitBump_nonneg (s : ℝ) : 0 ≤ smoothUnitBump s :=
  mul_nonneg (expNegInvGlue.nonneg s) (expNegInvGlue.nonneg (1 - s))

private lemma smoothUnitBump_pos {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) : 0 < smoothUnitBump s :=
  mul_pos (expNegInvGlue.pos_of_pos hs0) (expNegInvGlue.pos_of_pos (sub_pos.mpr hs1))

private lemma smoothUnitBump_eq_zero_of_notMem {s : ℝ} (hs : s ∉ Ioo (0 : ℝ) 1) :
    smoothUnitBump s = 0 := by
  rw [mem_Ioo, not_and_or, not_lt, not_lt] at hs
  rcases hs with hs0 | hs1
  · simp [smoothUnitBump, expNegInvGlue.zero_of_nonpos hs0]
  · simp [smoothUnitBump, expNegInvGlue.zero_of_nonpos (sub_nonpos.mpr hs1)]

private lemma smoothUnitBump_iteratedDeriv_bound (j : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℝ, ‖iteratedDeriv j smoothUnitBump s‖ ≤ C := by
  have hcont : Continuous (iteratedDeriv j smoothUnitBump) :=
    smoothUnitBump_contDiff.continuous_iteratedDeriv j (mod_cast le_top)
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hcont.norm.continuousOn (s := Icc (0 : ℝ) 1))
  refine ⟨max M 0, le_max_right M 0, fun s ↦ ?_⟩
  by_cases hs : s ∈ Icc (0 : ℝ) 1
  · exact (by simpa using hM s hs : ‖iteratedDeriv j smoothUnitBump s‖ ≤ M).trans
      (le_max_left M 0)
  · rw [mem_Icc, not_and_or, not_le, not_le] at hs
    have hev : smoothUnitBump =ᶠ[𝓝 s] fun _ ↦ (0 : ℝ) := by
      rcases hs with hs0 | hs1
      · refine Filter.Eventually.mono (Iio_mem_nhds hs0) fun y hy ↦ ?_
        exact smoothUnitBump_eq_zero_of_notMem fun hmem ↦ (lt_asymm hy hmem.1)
      · refine Filter.Eventually.mono (Ioi_mem_nhds hs1) fun y hy ↦ ?_
        exact smoothUnitBump_eq_zero_of_notMem fun hmem ↦ (lt_asymm hmem.2 hy)
    rw [hev.iteratedDeriv_eq j, iteratedDeriv_fun_const_zero, norm_zero]
    exact le_max_right M 0

/-- **Sharpness of Real-Analyticity in Theorem 1**: weakening real-analyticity
(`AnalyticOnNhd ℝ`) to infinite differentiability (`ContDiff ℝ (⊤ : ℕ∞)`) makes Theorem 1 false
even for `n = m = 1`, `A = 0`, `B(t) = [[b(t)]]` with `b ∈ C^∞(ℝ)` controllable on every
nontrivial subinterval `[t₀, t₁] ⊂ [0, 1]`. Taking `b ≥ 0` positive on a dense union of small
open intervals around all rationals of total measure `≤ 1 / 2` and identically zero on the
complementary positive-measure set `K ⊂ [0, 1]`, and taking `φ(x₀, x₁) = (x₀, x₁ - 2 ∫₀¹ b)` with
box `[-1, 1]`, yields an infeasible problem whose best approximation pair `(uA*, uB*)` has
`uB* = 0` on `K` (non-bang-bang on a set of measure `≥ 1 / 2`), violating eq. (13) for every
adjoint trajectory `λ`. -/
theorem counterexample_thm1_contDiff_not_bangBang :
    ∃ (A : ℝ → Matrix (Fin 1) (Fin 1) ℝ) (B : ℝ → Matrix (Fin 1) (Fin 1) ℝ)
      (φ : (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) →ᵃ[ℝ]
        EuclideanSpace ℝ (Fin 2))
      (aLo aHi : ℝ → EuclideanSpace ℝ (Fin 1)) (uA uB : L2Control 1),
      (∀ j k, ContDiff ℝ (⊤ : ℕ∞) (fun t ↦ A t j k)) ∧
      (∀ j k, ContDiff ℝ (⊤ : ℕ∞) (fun t ↦ B t j k)) ∧
      ContinuousOn aLo (Icc 0 1) ∧ ContinuousOn aHi (Icc 0 1) ∧
      controlAffineSet A B φ ∩ controlBoxSet aLo aHi = ∅ ∧
      IsBestApproxPair (controlAffineSet A B φ) (controlBoxSet aLo aHi) uA uB ∧
      (∀ t₀ t₁ : ℝ, t₀ ∈ Icc (0 : ℝ) 1 → t₁ ∈ Icc (0 : ℝ) 1 → t₀ < t₁ →
        IsComponentwiseControllableOn A (fun t ↦ matrixColVec (B t) 0) t₀ t₁) ∧
      ¬ ∃ (lam : ℝ → EuclideanSpace ℝ (Fin 1)) (ζ : EuclideanSpace ℝ (Fin 2)),
          ContinuousOn lam (Icc 0 1) ∧
          (∀ t ∈ Icc (0 : ℝ) 1,
            HasDerivWithinAt lam (-((A t)ᵀ.toEuclideanLin (lam t))) (Icc 0 1) t) ∧
          lam 0 = (φ.linear.comp (LinearMap.inl ℝ _ _)).toContinuousLinearMap.adjoint ζ ∧
          lam 1 = -(φ.linear.comp (LinearMap.inr ℝ _ _)).toContinuousLinearMap.adjoint ζ ∧
          (uA - uB =ᵐ[unitIntervalMeasure] fun t ↦ -((B t)ᵀ.toEuclideanLin (lam t))) ∧
          (∀ᵐ t ∂unitIntervalMeasure,
            uB t 0 = if 0 ≤ -((B t)ᵀ.toEuclideanLin (lam t)) 0 then aHi t 0 else aLo t 0) := by
  classical
  let q : ℕ → ℚ := fun k ↦ (Encodable.decode (α := ℚ) k).getD 0
  let c : ℕ → ℝ := fun k ↦ (q k : ℝ)
  let r : ℕ → ℝ := fun k ↦ (1 / 8 : ℝ) * (1 / 2 : ℝ) ^ k
  let scale : ℕ → ℝ := fun k ↦ (2 : ℝ) ^ (k + 2)
  let eps : ℕ → ℝ := fun k ↦ (1 / 2 : ℝ) ^ (k * (k + 3))
  let term : ℕ → ℝ → ℝ := fun k t ↦ eps k * smoothUnitBump (scale k * (t - (c k - r k)))
  let b : ℝ → ℝ := fun t ↦ ∑' k : ℕ, term k t
  have hr_pos : ∀ k : ℕ, 0 < r k := fun k ↦ by dsimp only [r]; positivity
  have hscale_pos : ∀ k : ℕ, 0 < scale k := fun k ↦ by dsimp only [scale]; positivity
  have hscale_r : ∀ k : ℕ, scale k * (2 * r k) = 1 := fun k ↦ by
    dsimp only [scale, r]
    rw [pow_add]
    ring_nf
    simp
  have hterm_smooth : ∀ k : ℕ, ContDiff ℝ (⊤ : ℕ∞) (term k) := fun k ↦ by
    dsimp only [term]
    exact contDiff_const.mul
      (smoothUnitBump_contDiff.comp (contDiff_const.mul (contDiff_id.sub contDiff_const)))
  have hterm_bound : ∀ (j : ℕ) (k : ℕ) (t : ℝ),
      j ≤ k → ‖iteratedFDeriv ℝ j (term k) t‖ ≤
        Classical.choose (smoothUnitBump_iteratedDeriv_bound j) * (1 / 2 : ℝ) ^ k := by
    intro j k t hjk
    have hC := Classical.choose_spec (smoothUnitBump_iteratedDeriv_bound j)
    let C : ℝ := Classical.choose (smoothUnitBump_iteratedDeriv_bound j)
    let d : ℝ := -(scale k * (c k - r k))
    have hfun : term k = fun x ↦ eps k * ((fun y ↦ smoothUnitBump (y + d)) (scale k * x)) := by
      ext x
      dsimp only [term, d]
      congr 2
      ring
    have hshift : ContDiff ℝ j (fun y ↦ smoothUnitBump (y + d)) :=
      (smoothUnitBump_contDiff.of_le (mod_cast le_top)).comp (contDiff_id.add contDiff_const)
    have hderiv_eq : iteratedDeriv j (term k) t =
        eps k * ((scale k) ^ j * iteratedDeriv j smoothUnitBump (scale k * t + d)) := by
      rw [hfun, iteratedDeriv_const_mul_field, iteratedDeriv_comp_const_mul hshift (scale k),
        iteratedDeriv_comp_add_const]
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, hderiv_eq, norm_mul, norm_mul]
    have hnorm_eps : ‖eps k‖ = eps k := Real.norm_of_nonneg (by dsimp only [eps]; positivity)
    have hnorm_sc : ‖(scale k) ^ j‖ = (scale k) ^ j :=
      Real.norm_of_nonneg (pow_nonneg (hscale_pos k).le j)
    rw [hnorm_eps, hnorm_sc]
    have hpow_le : eps k * (scale k) ^ j ≤ (1 / 2 : ℝ) ^ k := by
      have hexp : (k + 2) * j + k ≤ k * (k + 3) := by nlinarith
      have hsub : k ≤ k * (k + 3) - (k + 2) * j := Nat.le_sub_of_add_le' hexp
      have hsplit : k * (k + 3) = (k + 2) * j + (k * (k + 3) - (k + 2) * j) :=
        (Nat.add_sub_cancel' (by nlinarith)).symm
      have hpow : (1 / 2 : ℝ) ^ (k * (k + 3)) =
          (1 / 2 : ℝ) ^ ((k + 2) * j) * (1 / 2 : ℝ) ^ (k * (k + 3) - (k + 2) * j) := by
        conv_lhs => rw [hsplit, pow_add]
      calc
        eps k * (scale k) ^ j
          = (1 / 2 : ℝ) ^ ((k + 2) * j) * (1 / 2 : ℝ) ^ (k * (k + 3) - (k + 2) * j) *
              (2 : ℝ) ^ ((k + 2) * j) := by
                dsimp only [eps, scale]
                rw [hpow, ← pow_mul]
        _ = ((1 / 2 : ℝ) * 2) ^ ((k + 2) * j) * (1 / 2 : ℝ) ^ (k * (k + 3) - (k + 2) * j) := by
                rw [mul_pow]
                ring
        _ = (1 / 2 : ℝ) ^ (k * (k + 3) - (k + 2) * j) := by norm_num
        _ ≤ (1 / 2 : ℝ) ^ k := pow_le_pow_of_le_one (by norm_num) (by norm_num) hsub
    calc
      eps k * ((scale k) ^ j * ‖iteratedDeriv j smoothUnitBump (scale k * t + d)‖)
        = (eps k * (scale k) ^ j) * ‖iteratedDeriv j smoothUnitBump (scale k * t + d)‖ := by ring
      _ ≤ (1 / 2 : ℝ) ^ k * C :=
          mul_le_mul hpow_le (hC.2 _) (norm_nonneg _) (by positivity)
      _ = C * (1 / 2 : ℝ) ^ k := by ring
  have hhalf : Summable (fun k : ℕ ↦ (1 / 2 : ℝ) ^ k) :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have hb_smooth : ContDiff ℝ (⊤ : ℕ∞) b := by
    dsimp only [b]
    refine contDiff_tsum_of_eventually (N := (⊤ : ℕ∞)) (v := fun j k ↦
        Classical.choose (smoothUnitBump_iteratedDeriv_bound j) * (1 / 2 : ℝ) ^ k)
      hterm_smooth ?_ ?_
    · intro j _
      exact Summable.mul_left _ hhalf
    · intro j _
      refine Filter.eventually_cofinite.mpr ?_
      refine (Finset.range j).finite_toSet.subset ?_
      intro k hk
      rw [Finset.mem_coe, Finset.mem_range]
      by_contra hge
      exact hk fun t ↦ hterm_bound j k t (not_lt.mp hge)
  have hb_summable : ∀ t : ℝ, Summable (fun k ↦ term k t) := fun t ↦ by
    have hC0 := Classical.choose_spec (smoothUnitBump_iteratedDeriv_bound 0)
    let C0 : ℝ := Classical.choose (smoothUnitBump_iteratedDeriv_bound 0)
    have hsum : Summable (fun k : ℕ ↦ C0 * (1 / 2 : ℝ) ^ k) := Summable.mul_left C0 hhalf
    refine Summable.of_nonneg_of_le
      (fun k ↦ mul_nonneg (by dsimp only [eps]; positivity) (smoothUnitBump_nonneg _))
      (fun k ↦ ?_) hsum
    have h0 := hterm_bound 0 k t (Nat.zero_le k)
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_zero, Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg (by dsimp only [eps]; positivity) (smoothUnitBump_nonneg _))] at h0
    exact h0
  have hb_nonneg : ∀ t : ℝ, 0 ≤ b t := fun t ↦
    tsum_nonneg fun k ↦ mul_nonneg (by dsimp only [eps]; positivity) (smoothUnitBump_nonneg _)
  have hb_pos_between : ∀ {t₀ t₁ : ℝ}, t₀ < t₁ → ∃ s ∈ Ioo t₀ t₁, 0 < b s := by
    intro t₀ t₁ hlt
    obtain ⟨r₀, hr0, hr1⟩ := exists_rat_btwn hlt
    let k : ℕ := Encodable.encode r₀
    have hck : c k = (r₀ : ℝ) := by simp [c, q, k]
    refine ⟨c k, ⟨by rwa [hck], by rwa [hck]⟩, ?_⟩
    have harg : scale k * (c k - (c k - r k)) = 1 / 2 := by
      have h2 : scale k * (2 * r k) = 1 := hscale_r k
      linarith
    have hterm_pos : 0 < term k (c k) := by
      dsimp only [term]
      rw [harg]
      exact mul_pos (by dsimp only [eps]; positivity)
        (smoothUnitBump_pos (by norm_num) (by norm_num))
    exact lt_of_lt_of_le hterm_pos
      ((hb_summable (c k)).le_tsum k fun j _ ↦
        mul_nonneg (by dsimp only [eps]; positivity) (smoothUnitBump_nonneg _))
  let U : Set ℝ := ⋃ k : ℕ, Ioo (c k - r k) (c k + r k)
  let K : Set ℝ := Icc (0 : ℝ) 1 \ U
  have hK_meas : MeasurableSet K :=
    measurableSet_Icc.diff (MeasurableSet.iUnion fun _ ↦ measurableSet_Ioo)
  have hK_sub : K ⊆ Icc (0 : ℝ) 1 := sdiff_subset
  have hb_zero_on_K : ∀ t ∈ K, b t = 0 := by
    intro t ht
    have hnotU : t ∉ U := ht.2
    have hterm0 : ∀ k : ℕ, term k t = 0 := fun k ↦ by
      have hnotIoo : t ∉ Ioo (c k - r k) (c k + r k) := fun h ↦ hnotU (mem_iUnion.mpr ⟨k, h⟩)
      have harg_not : scale k * (t - (c k - r k)) ∉ Ioo (0 : ℝ) 1 := by
        intro harg
        apply hnotIoo
        have h1 : c k - r k < t := by
          nlinarith [harg.1, hscale_pos k]
        have h2 : t < c k + r k := by
          have hsr := hscale_r k
          nlinarith [harg.2, hscale_pos k]
        exact ⟨h1, h2⟩
      simp [term, smoothUnitBump_eq_zero_of_notMem harg_not]
    simp [b, hterm0]
  have hvolU_le : volume U ≤ (1 / 2 : ℝ≥0∞) := by
    have h2_inv : ENNReal.ofReal (1 / 2 : ℝ) = (2⁻¹ : ℝ≥0∞) := by
      rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num)]
      norm_num
    have h4_inv : ENNReal.ofReal (1 / 4 : ℝ) = (4⁻¹ : ℝ≥0∞) := by
      rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num)]
      norm_num
    calc
      volume U ≤ ∑' k : ℕ, volume (Ioo (c k - r k) (c k + r k)) := measure_iUnion_le _
      _ = ∑' k : ℕ, ENNReal.ofReal ((1 / 4 : ℝ) * (1 / 2 : ℝ) ^ k) := by
          refine tsum_congr fun k ↦ ?_
          rw [Real.volume_Ioo]
          congr 1
          dsimp only [r]
          ring
      _ = ∑' k : ℕ, (4⁻¹ : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) ^ k := by
          refine tsum_congr fun k ↦ ?_
          rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_pow (by norm_num), h4_inv, h2_inv]
      _ = (4⁻¹ : ℝ≥0∞) * (∑' k : ℕ, (2⁻¹ : ℝ≥0∞) ^ k) := ENNReal.tsum_mul_left
      _ = (4⁻¹ : ℝ≥0∞) * 2 := by rw [ENNReal.tsum_geometric_two]
      _ = (1 / 2 : ℝ≥0∞) := by
          conv_lhs =>
            rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num, ← h4_inv,
              ← ENNReal.ofReal_mul (by norm_num), show (1 / 4 : ℝ) * 2 = 1 / 2 by norm_num, h2_inv]
          rw [one_div]
  have hvolK_pos : 0 < volume K := by
    have hcov : Icc (0 : ℝ) 1 ⊆ K ∪ U := by
      intro t ht
      by_cases htU : t ∈ U
      · exact Or.inr htU
      · exact Or.inl ⟨ht, htU⟩
    have hle : (1 : ℝ≥0∞) ≤ volume K + (1 / 2 : ℝ≥0∞) := by
      calc
        (1 : ℝ≥0∞) = volume (Icc (0 : ℝ) 1) := by rw [Real.volume_Icc]; norm_num
        _ ≤ volume (K ∪ U) := measure_mono hcov
        _ ≤ volume K + volume U := measure_union_le K U
        _ ≤ volume K + (1 / 2 : ℝ≥0∞) := add_le_add_right hvolU_le (volume K)
    by_contra h0
    rw [not_lt, nonpos_iff_eq_zero] at h0
    rw [h0, zero_add] at hle
    norm_num at hle
  let I₁ : ℝ := ∫ t in (0 : ℝ)..1, b t
  let I₂ : ℝ := ∫ t in (0 : ℝ)..1, (b t) ^ 2
  have hI₁_pos : 0 < I₁ := by
    obtain ⟨s, hs, hbs⟩ := hb_pos_between zero_lt_one
    exact intervalIntegral.integral_pos zero_lt_one hb_smooth.continuous.continuousOn
      (fun t _ ↦ hb_nonneg t) ⟨s, Ioo_subset_Icc_self hs, hbs⟩
  have hI₂_pos : 0 < I₂ := by
    obtain ⟨s, hs, hbs⟩ := hb_pos_between zero_lt_one
    exact intervalIntegral.integral_pos zero_lt_one
      (hb_smooth.continuous.pow 2).continuousOn (fun t _ ↦ sq_nonneg (b t))
      ⟨s, Ioo_subset_Icc_self hs, sq_pos_of_pos hbs⟩
  let A : ℝ → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 0
  let B : ℝ → Matrix (Fin 1) (Fin 1) ℝ := fun t ↦ Matrix.of fun _ _ ↦ b t
  let φ : (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) →ᵃ[ℝ]
      EuclideanSpace ℝ (Fin 2) :=
    { toFun := fun p ↦ WithLp.toLp 2 ![p.1 0, p.2 0 - 2 * I₁]
      linear :=
        { toFun := fun p ↦ WithLp.toLp 2 ![p.1 0, p.2 0]
          map_add' := fun p q ↦ by ext i; fin_cases i <;> simp
          map_smul' := fun c p ↦ by ext i; fin_cases i <;> simp }
      map_vadd' := fun p v ↦ by
        ext i; fin_cases i <;> simp [add_sub_assoc] }
  let aLo : ℝ → EuclideanSpace ℝ (Fin 1) := fun _ ↦ WithLp.toLp 2 fun _ ↦ -1
  let aHi : ℝ → EuclideanSpace ℝ (Fin 1) := fun _ ↦ WithLp.toLp 2 fun _ ↦ 1
  let uBFun : ℝ → EuclideanSpace ℝ (Fin 1) :=
    fun t ↦ WithLp.toLp 2 fun _ ↦ if t ∈ K then (0 : ℝ) else 1
  let cStar : ℝ := I₁ / I₂
  let dFun : ℝ → EuclideanSpace ℝ (Fin 1) :=
    fun t ↦ WithLp.toLp 2 fun _ ↦ cStar * b t
  have huBFun_meas : AEStronglyMeasurable uBFun unitIntervalMeasure := by
    let e0 : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ ↦ (1 : ℝ)
    have hEq : uBFun = K.piecewise (fun _ ↦ (0 : EuclideanSpace ℝ (Fin 1))) (fun _ ↦ e0) := by
      ext t i
      by_cases ht : t ∈ K
      · simp [uBFun, ht]
      · simp [uBFun, e0, ht]
    rw [hEq]
    exact AEStronglyMeasurable.piecewise hK_meas.nullMeasurableSet
      aestronglyMeasurable_const aestronglyMeasurable_const
  have huBFun_memLp : MemLp uBFun 2 unitIntervalMeasure := by
    have : IsFiniteMeasure unitIntervalMeasure :=
      isFiniteMeasure_restrict.mpr measure_Icc_lt_top.ne
    refine MemLp.of_bound huBFun_meas 1 (ae_of_all _ fun t ↦ ?_)
    rw [PiLp.norm_eq_of_L2, Fin.sum_univ_one]
    simp only [uBFun, Real.norm_eq_abs]
    split_ifs <;> norm_num
  have hdFun_memLp : MemLp dFun 2 unitIntervalMeasure := by
    have hcont : Continuous dFun :=
      (PiLp.continuous_toLp 2 (fun _ : Fin 1 ↦ ℝ)).comp
        (continuous_pi fun _ ↦ continuous_const.mul hb_smooth.continuous)
    exact memLp_of_continuousOn_Icc hcont.continuousOn
  let uB : L2Control 1 := huBFun_memLp.toLp uBFun
  let dLp : L2Control 1 := hdFun_memLp.toLp dFun
  let uA : L2Control 1 := uB + dLp
  have huB_ae : uB =ᵐ[unitIntervalMeasure] uBFun := huBFun_memLp.coeFn_toLp
  have hdLp_ae : dLp =ᵐ[unitIntervalMeasure] dFun := hdFun_memLp.coeFn_toLp
  have huAB_ae : uA - uB =ᵐ[unitIntervalMeasure] dFun := by
    have hsub : uA - uB = dLp := by simp [uA]
    rwa [hsub]
  have huA_ae : uA =ᵐ[unitIntervalMeasure] fun t ↦ uBFun t + dFun t := by
    filter_upwards [Lp.coeFn_add uB dLp, huB_ae, hdLp_ae] with t hadd hbt hdt
    rw [show uA = uB + dLp from rfl, hadd, Pi.add_apply, hbt, hdt]
  have hbuB_ae : (fun t ↦ b t * uBFun t 0) = b := by
    ext t
    simp only [uBFun]
    split_ifs with ht
    · rw [hb_zero_on_K t ht, zero_mul]
    · ring
  have huA_mem : uA ∈ controlAffineSet A B φ := by
    have hprod_cont : Continuous (fun t ↦ b t * (uBFun t 0 + dFun t 0)) := by
      have hrew : (fun t ↦ b t * (uBFun t 0 + dFun t 0)) =
          fun t ↦ b t + cStar * (b t) ^ 2 := by
        ext t
        have h1 : b t * uBFun t 0 = b t := congrFun hbuB_ae t
        have h2 : b t * dFun t 0 = cStar * (b t) ^ 2 := by
          simp [dFun]; ring
        rw [mul_add, h1, h2]
      rw [hrew]
      exact hb_smooth.continuous.add (continuous_const.mul (hb_smooth.continuous.pow 2))
    let gFun : ℝ → EuclideanSpace ℝ (Fin 1) :=
      fun t ↦ WithLp.toLp 2 fun _ ↦ b t * (uBFun t 0 + dFun t 0)
    have hgFun_cont : Continuous gFun :=
      (PiLp.continuous_toLp 2 (fun _ : Fin 1 ↦ ℝ)).comp (continuous_pi fun _ ↦ hprod_cont)
    let xFun : ℝ → EuclideanSpace ℝ (Fin 1) := fun t ↦ ∫ s in (0 : ℝ)..t, gFun s
    have hxFun_ac : AbsolutelyContinuousOnInterval xFun 0 1 := by
      have hlip_bound : ∃ M : ℝ, 0 ≤ M ∧ ∀ s ∈ Icc (0 : ℝ) 1, ‖gFun s‖ ≤ M := by
        obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hgFun_cont.norm.continuousOn
        refine ⟨max M 0, le_max_right M 0, fun s hs ↦ ?_⟩
        have hs' : ‖gFun s‖ ≤ M := by simpa only [norm_norm] using hM s hs
        exact hs'.trans (le_max_left M 0)
      obtain ⟨M, hM0, hM⟩ := hlip_bound
      have hlip : LipschitzOnWith (Real.toNNReal M) xFun (Icc (0 : ℝ) 1) := by
        refine LipschitzOnWith.of_dist_le_mul fun s hs t ht ↦ ?_
        rw [Real.coe_toNNReal M hM0, dist_eq_norm, Real.dist_eq]
        rw [show xFun s - xFun t = ∫ r in t..s, gFun r by
          dsimp only [xFun]
          exact (eq_sub_iff_add_eq'.mpr (intervalIntegral.integral_add_adjacent_intervals
            (hgFun_cont.intervalIntegrable 0 t) (hgFun_cont.intervalIntegrable t s))).symm]
        refine intervalIntegral.norm_integral_le_of_norm_le_const fun r hr ↦ hM r ?_
        have hru : r ∈ uIcc t s := Set.Ioc_subset_Icc_self hr
        exact ⟨(le_min ht.1 hs.1).trans hru.1, hru.2.trans (max_le ht.2 hs.2)⟩
      have hlip' : LipschitzOnWith (Real.toNNReal M) xFun (uIcc (0 : ℝ) 1) := by
        simpa [uIcc_of_le zero_le_one] using hlip
      exact hlip'.absolutelyContinuousOnInterval
    have hxFun_deriv : ∀ t : ℝ, HasDerivAt xFun (gFun t) t := fun t ↦
      intervalIntegral.integral_hasDerivAt_right (hgFun_cont.intervalIntegrable 0 t)
        (hgFun_cont.stronglyMeasurableAtFilter volume (𝓝 t)) hgFun_cont.continuousAt
    have hderiv_memLp : MemLp (deriv xFun) 2 unitIntervalMeasure := by
      have hderiv_eq : deriv xFun = gFun := funext fun t ↦ (hxFun_deriv t).deriv
      rw [hderiv_eq]
      exact memLp_of_continuousOn_Icc hgFun_cont.continuousOn
    obtain ⟨x, hx_eqOn, hx_deriv⟩ :=
      exists_sobolevW12_of_absolutelyContinuousOnInterval hxFun_ac hderiv_memLp
    rw [mem_controlAffineSet_iff]
    refine ⟨x, ?_, ?_⟩
    · filter_upwards [hx_deriv, ae_restrict_mem measurableSet_Icc, huA_ae] with t hdt ht huat
      have hxt : x t = xFun t := hx_eqOn ht
      rw [hdt, (hxFun_deriv t).deriv]
      ext i
      rw [Fin.eq_zero i]
      have hua0 : uA t 0 = uBFun t 0 + dFun t 0 := congrArg (fun v ↦ v 0) huat
      simp [gFun, A, B, Matrix.toEuclideanLin, Matrix.mulVec, dotProduct, hua0]
    · have hx0 : x 0 = xFun 0 := hx_eqOn (left_mem_Icc.mpr zero_le_one)
      have hx1 : x 1 = xFun 1 := hx_eqOn (right_mem_Icc.mpr zero_le_one)
      have hx00 : x 0 0 = 0 := by rw [hx0]; simp [xFun]
      have hx10 : x 1 0 = 2 * I₁ := by
        rw [hx1]
        dsimp only [xFun]
        have hproj := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).intervalIntegral_comp_comm
          (hgFun_cont.intervalIntegrable (μ := volume) 0 1)
        change (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)) (∫ s in (0 : ℝ)..1, gFun s) = 2 * I₁
        rw [← hproj]
        have hsum : (fun s : ℝ ↦ (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)) (gFun s)) =
            fun s ↦ b s + cStar * (b s) ^ 2 := by
          ext s
          have h1 : b s * uBFun s 0 = b s := congrFun hbuB_ae s
          have h2 : b s * dFun s 0 = cStar * (b s) ^ 2 := by simp [dFun]; ring
          change b s * (uBFun s 0 + dFun s 0) = b s + cStar * (b s) ^ 2
          rw [mul_add, h1, h2]
        rw [hsum, intervalIntegral.integral_add (hb_smooth.continuous.intervalIntegrable 0 1)
          ((by fun_prop : Continuous fun s : ℝ ↦ cStar * b s ^ 2).intervalIntegrable 0 1),
          intervalIntegral.integral_const_mul]
        change I₁ + cStar * I₂ = 2 * I₁
        dsimp only [cStar]
        rw [div_mul_cancel₀ _ hI₂_pos.ne']
        ring
      ext i
      fin_cases i
      · change x 0 0 = 0
        exact hx00
      · change x 1 0 - 2 * I₁ = 0
        rw [hx10, sub_self]
  have huB_mem : uB ∈ controlBoxSet aLo aHi := by
    rw [mem_controlBoxSet_iff]
    filter_upwards [huB_ae] with t hbt i
    rw [Fin.eq_zero i]
    have h0 : uB t 0 = uBFun t 0 := congrArg (fun v ↦ v 0) hbt
    rw [h0]
    simp only [uBFun, aLo, aHi]
    split_ifs <;> norm_num
  have hdisj : controlAffineSet A B φ ∩ controlBoxSet aLo aHi = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    rintro w ⟨hwA, hw_box⟩
    rw [mem_controlAffineSet_iff] at hwA
    rw [mem_controlBoxSet_iff] at hw_box
    rcases hwA with ⟨x, hx_ode, hx_bc⟩
    have hx_bc' : x 0 0 = 0 ∧ x 1 0 = 2 * I₁ := by
      have h0 : φ (x 0, x 1) 0 = 0 := by rw [hx_bc]; rfl
      have h1 : φ (x 0, x 1) 1 = 0 := by rw [hx_bc]; rfl
      simp only [φ, AffineMap.coe_mk, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one] at h0 h1
      exact ⟨h0, sub_eq_zero.mp h1⟩
    have hdiff_eq : x 1 0 - x 0 0 = ∫ t in (0 : ℝ)..1, x.derivLp t 0 := by
      have hx0_ac : AbsolutelyContinuousOnInterval (fun t ↦ x t 0) 0 1 := by
        have hlip : LipschitzWith 1 (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) :=
          LipschitzWith.of_dist_le_mul fun v₁ v₂ ↦ by
            rw [NNReal.coe_one, one_mul, Real.dist_eq, dist_eq_norm]
            exact (Real.norm_eq_abs _).symm.trans_le (PiLp.norm_apply_le (v₁ - v₂) 0)
        exact hlip.comp_absolutelyContinuousOnInterval x.absolutelyContinuousOnInterval
      have hx0_deriv : ∀ᵐ t ∂unitIntervalMeasure, HasDerivAt (fun s ↦ x s 0) (x.derivLp t 0) t := by
        filter_upwards [x.ae_hasDerivAt] with t hdt
        exact ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).hasFDerivAt.comp_hasDerivAt t hdt)
      have hx0_int : IntegrableOn (fun t ↦ x.derivLp t 0) (Icc (0 : ℝ) 1) := by
        rw [IntegrableOn, ← unitIntervalMeasure_def]
        exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).integrable_comp
          ((Lp.memLp x.derivLp).integrable one_le_two)
      have heq := (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
        zero_le_one hx0_int).mp ⟨hx0_ac, hx0_deriv⟩
      have h1 := heq 1 (right_mem_Icc.mpr zero_le_one)
      linarith
    have hint_le : (∫ t in (0 : ℝ)..1, x.derivLp t 0) ≤ I₁ := by
      have hint_eq : (∫ t in (0 : ℝ)..1, x.derivLp t 0) = ∫ t in (0 : ℝ)..1, b t * w t 0 := by
        refine intervalIntegral.integral_congr_ae ?_
        rw [uIoc_of_le zero_le_one, ← ae_restrict_iff' measurableSet_Ioc,
          Measure.restrict_congr_set Ioc_ae_eq_Icc]
        filter_upwards [hx_ode] with t ht
        have ht0 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) ht
        simpa [A, B, Matrix.toEuclideanLin, Matrix.mulVec, dotProduct] using ht0
      rw [hint_eq]
      have hint_bw : IntervalIntegrable (fun t ↦ b t * w t 0) volume 0 1 := by
        rw [intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one]
        have hode_int : IntegrableOn (fun t ↦ x.derivLp t 0) (Icc (0 : ℝ) 1) := by
          rw [IntegrableOn, ← unitIntervalMeasure_def]
          exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).integrable_comp
            ((Lp.memLp x.derivLp).integrable one_le_two)
        refine hode_int.congr_fun_ae ?_
        filter_upwards [hx_ode] with t ht
        have ht0 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) ht
        simpa [A, B, Matrix.toEuclideanLin, Matrix.mulVec, dotProduct] using ht0
      refine intervalIntegral.integral_mono_ae_restrict zero_le_one hint_bw
        (hb_smooth.continuous.intervalIntegrable 0 1) ?_
      filter_upwards [hw_box, ae_restrict_mem measurableSet_Icc] with t hwt _
      have hw0 := (hwt 0).2
      simp only [aHi] at hw0
      exact mul_le_of_le_one_right (hb_nonneg t) hw0
    linarith [hx_bc'.1, hx_bc'.2, hI₁_pos]
  have hbest : IsBestApproxPair (controlAffineSet A B φ) (controlBoxSet aLo aHi) uA uB := by
    rw [isBestApproxPair_iff]
    refine ⟨huA_mem, huB_mem, fun wA hwA wB hwB ↦ ?_⟩
    rw [mem_controlAffineSet_iff] at hwA
    rw [mem_controlBoxSet_iff] at hwB
    obtain ⟨x, hx_ode, hx_bc⟩ := hwA
    have hx_bc' : x 0 0 = 0 ∧ x 1 0 = 2 * I₁ := by
      have h0 : φ (x 0, x 1) 0 = 0 := by rw [hx_bc]; rfl
      have h1 : φ (x 0, x 1) 1 = 0 := by rw [hx_bc]; rfl
      simp only [φ, AffineMap.coe_mk, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one] at h0 h1
      exact ⟨h0, sub_eq_zero.mp h1⟩
    have hwA_int : (∫ t in (0 : ℝ)..1, b t * wA t 0) = 2 * I₁ := by
      have hdiff_eq : x 1 0 - x 0 0 = ∫ t in (0 : ℝ)..1, x.derivLp t 0 := by
        have hx0_ac : AbsolutelyContinuousOnInterval (fun t ↦ x t 0) 0 1 := by
          have hlip : LipschitzWith 1 (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) :=
            LipschitzWith.of_dist_le_mul fun v₁ v₂ ↦ by
              rw [NNReal.coe_one, one_mul, Real.dist_eq, dist_eq_norm]
              exact (Real.norm_eq_abs _).symm.trans_le (PiLp.norm_apply_le (v₁ - v₂) 0)
          exact hlip.comp_absolutelyContinuousOnInterval x.absolutelyContinuousOnInterval
        have hx0_deriv : ∀ᵐ t ∂unitIntervalMeasure,
            HasDerivAt (fun s ↦ x s 0) (x.derivLp t 0) t := by
          filter_upwards [x.ae_hasDerivAt] with t hdt
          exact ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).hasFDerivAt.comp_hasDerivAt t hdt)
        have hx0_int : IntegrableOn (fun t ↦ x.derivLp t 0) (Icc (0 : ℝ) 1) := by
          rw [IntegrableOn, ← unitIntervalMeasure_def]
          exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).integrable_comp
            ((Lp.memLp x.derivLp).integrable one_le_two)
        have heq :=
          (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
            zero_le_one hx0_int).mp ⟨hx0_ac, hx0_deriv⟩
        have h1 := heq 1 (right_mem_Icc.mpr zero_le_one)
        linarith
      have hint_eq : (∫ t in (0 : ℝ)..1, x.derivLp t 0) = ∫ t in (0 : ℝ)..1, b t * wA t 0 := by
        refine intervalIntegral.integral_congr_ae ?_
        rw [uIoc_of_le zero_le_one, ← ae_restrict_iff' measurableSet_Ioc,
          Measure.restrict_congr_set Ioc_ae_eq_Icc]
        filter_upwards [hx_ode] with t ht
        have ht0 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) ht
        simpa [A, B, Matrix.toEuclideanLin, Matrix.mulVec, dotProduct] using ht0
      linarith [hx_bc'.1, hx_bc'.2, hdiff_eq, hint_eq]
    have hwB_le : (∫ t in (0 : ℝ)..1, b t * wB t 0) ≤ I₁ := by
      have : IsFiniteMeasure unitIntervalMeasure :=
        isFiniteMeasure_restrict.mpr measure_Icc_lt_top.ne
      have hint_bw : IntervalIntegrable (fun t ↦ b t * wB t 0) volume 0 1 := by
        rw [intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one]
        have hbm : IntegrableOn (fun t ↦ ‖wB t‖) (Icc (0 : ℝ) 1) := by
          rw [IntegrableOn, ← unitIntervalMeasure_def]
          exact (Lp.memLp wB).norm.integrable one_le_two
        obtain ⟨Mb, hMb⟩ := isCompact_Icc.exists_bound_of_continuousOn
          (hb_smooth.continuous.norm.continuousOn (s := Icc (0 : ℝ) 1))
        refine (hbm.const_mul (max Mb 0)).mono' ?_ ?_
        · have hb_m : AEStronglyMeasurable b unitIntervalMeasure :=
            hb_smooth.continuous.aestronglyMeasurable
          have hw0_m : AEStronglyMeasurable (fun t ↦ wB t 0) unitIntervalMeasure :=
            (PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).comp_aestronglyMeasurable
              (Lp.aestronglyMeasurable wB)
          exact hb_m.mul hw0_m
        · filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
          have h1 : ‖b t‖ ≤ max Mb 0 :=
            (by simpa only [norm_norm] using hMb t ht : ‖b t‖ ≤ Mb).trans (le_max_left Mb 0)
          have h2 : ‖wB t 0‖ ≤ ‖wB t‖ := PiLp.norm_apply_le (wB t) 0
          rw [Real.norm_eq_abs, abs_mul, ← Real.norm_eq_abs (b t), ← Real.norm_eq_abs (wB t 0)]
          exact mul_le_mul h1 h2 (norm_nonneg _) (le_max_right Mb 0)
      refine intervalIntegral.integral_mono_ae_restrict zero_le_one hint_bw
        (hb_smooth.continuous.intervalIntegrable 0 1) ?_
      filter_upwards [hwB, ae_restrict_mem measurableSet_Icc] with t hwt _
      have hw0 := (hwt 0).2
      simp only [aHi] at hw0
      exact mul_le_of_le_one_right (hb_nonneg t) hw0
    have hinner_eq : ⟪uA - uB, wA - wB⟫_ℝ =
        cStar * ((∫ t in (0 : ℝ)..1, b t * wA t 0) - ∫ t in (0 : ℝ)..1, b t * wB t 0) := by
      have : IsFiniteMeasure unitIntervalMeasure :=
        isFiniteMeasure_restrict.mpr measure_Icc_lt_top.ne
      have hint_wA : IntervalIntegrable (fun t ↦ b t * wA t 0) volume 0 1 := by
        rw [intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one]
        have hode_int : IntegrableOn (fun t ↦ x.derivLp t 0) (Icc (0 : ℝ) 1) := by
          rw [IntegrableOn, ← unitIntervalMeasure_def]
          exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).integrable_comp
            ((Lp.memLp x.derivLp).integrable one_le_two)
        refine hode_int.congr_fun_ae ?_
        filter_upwards [hx_ode] with t ht
        have ht0 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) ht
        simpa [A, B, Matrix.toEuclideanLin, Matrix.mulVec, dotProduct] using ht0
      have hint_wB : IntervalIntegrable (fun t ↦ b t * wB t 0) volume 0 1 := by
        rw [intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one]
        have hbm : IntegrableOn (fun t ↦ ‖wB t‖) (Icc (0 : ℝ) 1) := by
          rw [IntegrableOn, ← unitIntervalMeasure_def]
          exact (Lp.memLp wB).norm.integrable one_le_two
        obtain ⟨Mb, hMb⟩ := isCompact_Icc.exists_bound_of_continuousOn
          (hb_smooth.continuous.norm.continuousOn (s := Icc (0 : ℝ) 1))
        refine (hbm.const_mul (max Mb 0)).mono' ?_ ?_
        · exact hb_smooth.continuous.aestronglyMeasurable.mul
            ((PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).comp_aestronglyMeasurable
              (Lp.aestronglyMeasurable wB))
        · filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
          have h1 : ‖b t‖ ≤ max Mb 0 :=
            (by simpa only [norm_norm] using hMb t ht : ‖b t‖ ≤ Mb).trans (le_max_left Mb 0)
          have h2 : ‖wB t 0‖ ≤ ‖wB t‖ := PiLp.norm_apply_le (wB t) 0
          rw [Real.norm_eq_abs, abs_mul, ← Real.norm_eq_abs (b t), ← Real.norm_eq_abs (wB t 0)]
          exact mul_le_mul h1 h2 (norm_nonneg _) (le_max_right Mb 0)
      rw [l2Control_inner_eq_intervalIntegral,
        ← intervalIntegral.integral_sub hint_wA hint_wB, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr_ae ?_
      rw [uIoc_of_le zero_le_one, ← ae_restrict_iff' measurableSet_Ioc,
        Measure.restrict_congr_set Ioc_ae_eq_Icc]
      filter_upwards [huAB_ae, Lp.coeFn_sub wA wB] with t ht hsub
      rw [ht, hsub, Pi.sub_apply, EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
      simp [dFun]
      ring
    have hnorm_sq : ‖uA - uB‖ ^ 2 = cStar * I₁ := by
      rw [l2Control_norm_sq_eq_intervalIntegral]
      have heq : (∫ t in (0 : ℝ)..1, ‖(uA - uB) t‖ ^ 2) = cStar ^ 2 * I₂ := by
        calc
          ∫ t in (0 : ℝ)..1, ‖(uA - uB) t‖ ^ 2
            = ∫ t in (0 : ℝ)..1, cStar ^ 2 * (b t) ^ 2 := by
                refine intervalIntegral.integral_congr_ae ?_
                rw [uIoc_of_le zero_le_one, ← ae_restrict_iff' measurableSet_Ioc,
                  Measure.restrict_congr_set Ioc_ae_eq_Icc]
                filter_upwards [huAB_ae] with t ht
                rw [ht, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_one]
                simp [dFun, Real.norm_eq_abs, mul_pow, sq_abs]
          _ = cStar ^ 2 * I₂ := intervalIntegral.integral_const_mul _ _
      rw [heq]
      dsimp only [cStar]
      rw [sq, mul_assoc, div_mul_cancel₀ _ hI₂_pos.ne']
    have hcStar_nonneg : 0 ≤ cStar := div_nonneg hI₁_pos.le hI₂_pos.le
    have hinner_ge : ‖uA - uB‖ ^ 2 ≤ ⟪uA - uB, wA - wB⟫_ℝ := by
      rw [hnorm_sq, hinner_eq, hwA_int]
      exact mul_le_mul_of_nonneg_left (by linarith) hcStar_nonneg
    have hsq_nonneg : 0 ≤ ‖(wA - wB) - (uA - uB)‖ ^ 2 := sq_nonneg _
    rw [norm_sub_sq_real] at hsq_nonneg
    linarith [real_inner_comm (wA - wB) (uA - uB)]
  have hctrl : ∀ t₀ t₁ : ℝ, t₀ ∈ Icc (0 : ℝ) 1 → t₁ ∈ Icc (0 : ℝ) 1 → t₀ < t₁ →
      IsComponentwiseControllableOn A (fun t ↦ matrixColVec (B t) 0) t₀ t₁ := by
    intro t₀ t₁ _ _ ht
    rw [isComponentwiseControllableOn_def]
    intro x₀
    obtain ⟨s, hs, hbs⟩ := hb_pos_between ht
    let J : ℝ := ∫ r in t₀..t₁, (b r) ^ 2
    have hJ_pos : 0 < J :=
      intervalIntegral.integral_pos ht (hb_smooth.continuous.pow 2).continuousOn
        (fun r _ ↦ sq_nonneg (b r)) ⟨s, Ioo_subset_Icc_self hs, sq_pos_of_pos hbs⟩
    let k₀ : ℝ := -(x₀ 0) / J
    let w : ℝ → ℝ := fun t ↦ k₀ * b t
    let x : ℝ → EuclideanSpace ℝ (Fin 1) :=
      fun t ↦ WithLp.toLp 2 fun _ ↦ x₀ 0 + k₀ * ∫ r in t₀..t, (b r) ^ 2
    refine ⟨w, x, (continuous_const.mul hb_smooth.continuous).continuousOn, ?_, ?_, ?_, ?_⟩
    · refine (PiLp.continuous_toLp 2 (fun _ : Fin 1 ↦ ℝ)).comp_continuousOn ?_
      refine continuousOn_pi.mpr fun _ ↦ continuousOn_const.add (continuousOn_const.mul ?_)
      rw [← uIcc_of_le ht.le]
      exact intervalIntegral.continuousOn_primitive_interval
        (hb_smooth.continuous.pow 2).continuousOn.integrableOn_uIcc
    · ext i; rw [Fin.eq_zero i]; simp [x]
    · ext i
      rw [Fin.eq_zero i]
      dsimp only [x, k₀, J]
      simp only [PiLp.zero_apply]
      rw [div_mul_cancel₀ _ hJ_pos.ne']
      ring
    · intro t _
      have hint_d : HasDerivAt (fun r ↦ x₀ 0 + k₀ * ∫ s in t₀..r, (b s) ^ 2)
          (k₀ * (b t) ^ 2) t := by
        have hd := intervalIntegral.integral_hasDerivAt_right
          ((hb_smooth.continuous.pow 2).intervalIntegrable t₀ t)
          ((hb_smooth.continuous.pow 2).stronglyMeasurableAtFilter volume (𝓝 t))
          (hb_smooth.continuous.pow 2).continuousAt
        simpa using (hd.const_mul k₀).const_add (x₀ 0)
      let e0 : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ ↦ (1 : ℝ)
      have hvec : HasDerivWithinAt (fun r ↦ (x₀ 0 + k₀ * ∫ s in t₀..r, (b s) ^ 2) • e0)
          ((k₀ * (b t) ^ 2) • e0) (Icc t₀ t₁) t :=
        ((ContinuousLinearMap.toSpanSingleton ℝ e0).hasFDerivAt.comp_hasDerivWithinAt t
          hint_d.hasDerivWithinAt)
      have hx_eq_smul : x = fun r ↦ (x₀ 0 + k₀ * ∫ s in t₀..r, (b s) ^ 2) • e0 := by
        ext r i
        rw [Fin.eq_zero i]
        simp [x, e0]
      rw [hx_eq_smul]
      refine hvec.congr_deriv ?_
      ext i
      rw [Fin.eq_zero i]
      simp [A, B, w, e0, Matrix.toEuclideanLin]
      ring
  refine ⟨A, B, φ, aLo, aHi, uA, uB, fun _ _ ↦ contDiff_const, fun _ _ ↦ hb_smooth,
    continuousOn_const, continuousOn_const, hdisj, hbest, hctrl, ?_⟩
  rintro ⟨lam, ζ, _, _, _, _, hgap_ae, hbb_ae⟩
  have hK_unit : unitIntervalMeasure K ≠ 0 := by
    rw [unitIntervalMeasure_def, Measure.restrict_apply hK_meas,
      inter_eq_self_of_subset_left hK_sub]
    exact hvolK_pos.ne'
  have hbad_ae : ∀ᵐ t ∂unitIntervalMeasure, t ∈ K → (0 : ℝ) = 1 := by
    filter_upwards [huB_ae, hbb_ae] with t hbt hbb htK
    have hu0 : uB t 0 = 0 := by
      have := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) hbt
      simpa [uBFun, htK] using this
    have hv0 : -((B t)ᵀ.toEuclideanLin (lam t)) 0 = 0 := by
      simp [B, hb_zero_on_K t htK, Matrix.toEuclideanLin, Matrix.mulVec, dotProduct]
    have hbb0 := hbb
    rw [hu0, hv0] at hbb0
    simp only [le_refl, ↓reduceIte, aHi] at hbb0
    exact hbb0
  have hmem_nonempty : (K ∩ {t | t ∈ K → (0 : ℝ) = 1}).Nonempty := by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty] at hempty
    have hsub : K ⊆ {t | ¬(t ∈ K → (0 : ℝ) = 1)} := by
      intro t ht hcont
      exact Set.notMem_empty t (hempty ▸ ⟨ht, hcont⟩)
    have h0 : unitIntervalMeasure K = 0 :=
      measure_mono_null hsub (ae_iff.mp hbad_ae)
    exact hK_unit h0
  obtain ⟨t, htK, h01⟩ := hmem_nonempty
  have hcontra := h01 htK
  norm_num at hcontra

end GapAndBangBang

end Papers.arxiv_2602_07851
